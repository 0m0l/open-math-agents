import OMAStatements.S_mo_289656
import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Algebra.Field.TransferInstance
import Mathlib.LinearAlgebra.Pi
import Mathlib.CategoryTheory.Abelian.Ext

/-!
# Finite-Dimensional Algebras, Fitting Lemma, Radical, Duality, and Injective Hulls

Clean-room foundational module for `mo-289656`.
-/

namespace MO289656.FinDimAlg

open CategoryTheory CategoryTheory.Limits OMA.S_mo_289656
open scoped Classical

universe u v

/-! ## Section 1: Universe reduction for the base field -/

section SmallBaseField

/-- Subfield `K_u := range (algebraMap K A)` inside a nontrivial `K`-algebra `A : Type u`. -/
def SmallField (K : Type v) [Field K] (A : Type u) [Ring A] [Algebra K A] : Type u :=
  Set.range (algebraMap K A)

noncomputable def smallFieldEquiv (K : Type v) [Field K] (A : Type u) [Ring A]
    [Algebra K A] [Nontrivial A] : SmallField K A ≃ K :=
  (Equiv.ofBijective (fun c => (⟨algebraMap K A c, c, rfl⟩ : SmallField K A))
    ⟨fun _ _ h => (algebraMap K A).injective (congrArg Subtype.val h),
     fun ⟨_, c, hc⟩ => ⟨c, Subtype.ext hc⟩⟩).symm

noncomputable def smallFieldField (K : Type v) [Field K] (A : Type u) [Ring A]
    [Algebra K A] [Nontrivial A] : Field (SmallField K A) :=
  (smallFieldEquiv K A).field

noncomputable def smallFieldRingEquiv (K : Type v) [Field K] (A : Type u) [Ring A]
    [Algebra K A] [Nontrivial A] :
    letI : Field (SmallField K A) := smallFieldField K A
    SmallField K A ≃+* K := by
  letI : Field (SmallField K A) := smallFieldField K A
  let e := smallFieldEquiv K A
  exact
    { toEquiv := e
      map_mul' := fun x y => by
        change e (e.symm (e x * e y)) = e x * e y
        exact e.apply_symm_apply _
      map_add' := fun x y => by
        change e (e.symm (e x + e y)) = e x + e y
        exact e.apply_symm_apply _ }

noncomputable def smallFieldAlgebra (K : Type v) [Field K] (A : Type u) [Ring A]
    [Algebra K A] [Nontrivial A] :
    letI : Field (SmallField K A) := smallFieldField K A
    Algebra (SmallField K A) A := by
  letI : Field (SmallField K A) := smallFieldField K A
  let e := smallFieldRingEquiv K A
  exact ((algebraMap K A).comp e.toRingHom).toAlgebra' fun c a => Algebra.commutes (e c) a

lemma smallField_finiteDimensional (K : Type v) [Field K] (A : Type u) [Ring A]
    [Algebra K A] [FiniteDimensional K A] [Nontrivial A] :
    letI : Field (SmallField K A) := smallFieldField K A
    letI : Algebra (SmallField K A) A := smallFieldAlgebra K A
    FiniteDimensional (SmallField K A) A := by
  letI : Field (SmallField K A) := smallFieldField K A
  letI : Algebra (SmallField K A) A := smallFieldAlgebra K A
  let e := smallFieldRingEquiv K A
  rcases Module.Finite.fg_top (R := K) (M := A) with ⟨s, hs⟩
  refine ⟨⟨s, ?_⟩⟩
  rw [eq_top_iff]
  intro a _
  have ha : a ∈ Submodule.span K (s : Set A) := by rw [hs]; trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
  · intro x hx; exact Submodule.subset_span hx
  · exact Submodule.zero_mem _
  · intro x y _ _ hx hy; exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    have hsm : c • x = (e.symm c) • x := by
      rw [Algebra.smul_def, Algebra.smul_def]
      change algebraMap K A c * x = algebraMap K A (e (e.symm c)) * x
      rw [e.apply_symm_apply]
    rw [hsm]
    exact Submodule.smul_mem _ (e.symm c) hx

end SmallBaseField

/-! ## Section 2: Basic categorical and `K`-dimension lemmas in `ModuleCat.{u} A` -/

section BasicCat

variable {A : Type u} [Ring A]

lemma hom_eq_apply {M N : ModuleCat.{u} A} {f g : M ⟶ N} (h : f = g) (x : M) :
    f.hom x = g.hom x := by rw [h]

lemma hom_comp_apply {M N P : ModuleCat.{u} A} (f : M ⟶ N) (g : N ⟶ P) (x : M) :
    (f ≫ g).hom x = g.hom (f.hom x) := rfl

lemma shortExact_iff {S : ShortComplex (ModuleCat.{u} A)} :
    S.ShortExact ↔
      Function.Injective S.f.hom ∧ Function.Surjective S.g.hom ∧
        ∀ x : S.X₂, S.g.hom x = 0 → ∃ y : S.X₁, S.f.hom y = x := by
  constructor
  · intro hS
    exact ⟨(ModuleCat.mono_iff_injective S.f).1 hS.mono_f,
      (ModuleCat.epi_iff_surjective S.g).1 hS.epi_g,
      (ShortComplex.moduleCat_exact_iff S).1 hS.exact⟩
  · rintro ⟨hf, hg, hex⟩
    exact
      { exact := (ShortComplex.moduleCat_exact_iff S).2 hex
        mono_f := (ModuleCat.mono_iff_injective S.f).2 hf
        epi_g := (ModuleCat.epi_iff_surjective S.g).2 hg }

/-- View an `A`-module as a `K`-vector space via `algebraMap K A`. -/
def kMod (K : Type u) [Field K] [Algebra K A] (M : ModuleCat.{u} A) : Module K M :=
  Module.compHom M (algebraMap K A)

lemma kMod_scalarTower (K : Type u) [Field K] [Algebra K A] (M : ModuleCat.{u} A) :
    @IsScalarTower K A M _ _ (kMod K M).toSMul := by
  letI : Module K M := kMod K M
  exact ⟨fun c a x => by
    change (c • a) • x = algebraMap K A c • (a • x)
    rw [Algebra.smul_def, mul_smul]⟩

/-- Any `A`-linear morphism is `K`-linear for `kMod`. -/
def homToKLinear (K : Type u) [Field K] [Algebra K A] {M N : ModuleCat.{u} A} (f : M ⟶ N) :
    @LinearMap K K _ _ (RingHom.id K) M N _ _ (kMod K M) (kMod K N) := by
  letI : Module K M := kMod K M
  letI : Module K N := kMod K N
  exact
    { toFun := f.hom
      map_add' := map_add f.hom
      map_smul' := fun c x => by
        change f.hom (algebraMap K A c • x) = algebraMap K A c • f.hom x
        exact map_smul f.hom (algebraMap K A c) x }

/-- `K`-dimension of an object in `ModuleCat.{u} A`. -/
noncomputable def finrankK (K : Type u) [Field K] [Algebra K A] (M : ModuleCat.{u} A) : ℕ :=
  @Module.finrank K M _ _ (kMod K M)

lemma finiteDimensionalK_of_moduleFinite (K : Type u) [Field K] [Algebra K A] [FiniteDimensional K A]
    (M : ModuleCat.{u} A) [Module.Finite A M] :
    @FiniteDimensional K M _ _ (kMod K M) := by
  letI : Module K M := kMod K M
  have : IsScalarTower K A M := kMod_scalarTower K M
  exact Module.Finite.trans A M

lemma moduleFinite_of_finiteDimensionalK (K : Type u) [Field K] [Algebra K A] (M : ModuleCat.{u} A)
    (hM : @FiniteDimensional K M _ _ (kMod K M)) : Module.Finite A M := by
  letI : Module K M := kMod K M
  have : IsScalarTower K A M := kMod_scalarTower K M
  exact Module.Finite.of_restrictScalars_finite K A M

lemma moduleFinite_of_epi (K : Type u) [Field K] [Algebra K A] [FiniteDimensional K A]
    {M N : ModuleCat.{u} A} (p : M ⟶ N) [Epi p] [Module.Finite A M] : Module.Finite A N := by
  have : @FiniteDimensional K M _ _ (kMod K M) := finiteDimensionalK_of_moduleFinite K M
  letI : Module K M := kMod K M
  letI : Module K N := kMod K N
  have hsurj : Function.Surjective (homToKLinear K p) := (ModuleCat.epi_iff_surjective p).1 inferInstance
  exact moduleFinite_of_finiteDimensionalK K N (Module.Finite.of_surjective (homToKLinear K p) hsurj)

lemma moduleFinite_of_mono (K : Type u) [Field K] [Algebra K A] [FiniteDimensional K A]
    {M N : ModuleCat.{u} A} (i : M ⟶ N) [Mono i] [Module.Finite A N] : Module.Finite A M := by
  have : @FiniteDimensional K N _ _ (kMod K N) := finiteDimensionalK_of_moduleFinite K N
  letI : Module K M := kMod K M
  letI : Module K N := kMod K N
  have hinj : Function.Injective (homToKLinear K i) := (ModuleCat.mono_iff_injective i).1 inferInstance
  let e : M ≃ₗ[K] LinearMap.range (homToKLinear K i) := LinearEquiv.ofInjective (homToKLinear K i) hinj
  exact moduleFinite_of_finiteDimensionalK K M (Module.Finite.equiv e.symm)

lemma moduleFinite_of_iso (K : Type u) [Field K] [Algebra K A] [FiniteDimensional K A]
    {M N : ModuleCat.{u} A} (e : M ≅ N) [Module.Finite A M] : Module.Finite A N :=
  moduleFinite_of_epi K e.hom

lemma moduleFinite_of_shortExact_mid (K : Type u) [Field K] [Algebra K A] [FiniteDimensional K A]
    {S : ShortComplex (ModuleCat.{u} A)} (hS : S.ShortExact)
    [Module.Finite A S.X₁] [Module.Finite A S.X₃] :
    Module.Finite A S.X₂ := by
  have : @FiniteDimensional K S.X₁ _ _ (kMod K S.X₁) := finiteDimensionalK_of_moduleFinite K S.X₁
  have : @FiniteDimensional K S.X₃ _ _ (kMod K S.X₃) := finiteDimensionalK_of_moduleFinite K S.X₃
  letI : Module K S.X₁ := kMod K S.X₁
  letI : Module K S.X₂ := kMod K S.X₂
  letI : Module K S.X₃ := kMod K S.X₃
  have hfg1 : (LinearMap.ker (homToKLinear K S.g)).FG := by
    have hker : LinearMap.ker (homToKLinear K S.g) = LinearMap.range (homToKLinear K S.f) := by
      ext x
      simp only [LinearMap.mem_ker, LinearMap.mem_range, homToKLinear, LinearMap.coe_mk, AddHom.coe_mk]
      constructor
      · exact (shortExact_iff.1 hS).2.2 x
      · rintro ⟨y, rfl⟩; exact hom_eq_apply S.zero y
    rw [hker, LinearMap.range_eq_map]
    exact (Module.Finite.fg_top (R := K) (M := S.X₁)).map (homToKLinear K S.f)
  have : Module.Finite K (LinearMap.ker (homToKLinear K S.g)) := Module.Finite.iff_fg.2 hfg1
  have : Module.Finite K (S.X₂ ⧸ LinearMap.ker (homToKLinear K S.g)) := by
    let e := (homToKLinear K S.g).quotKerEquivOfSurjective (shortExact_iff.1 hS).2.1
    exact Module.Finite.equiv e.symm
  exact moduleFinite_of_finiteDimensionalK K S.X₂
    (Module.Finite.of_submodule_quotient (LinearMap.ker (homToKLinear K S.g)))

lemma finrankK_eq_zero_iff (K : Type u) [Field K] [Algebra K A] [FiniteDimensional K A]
    (M : ModuleCat.{u} A) [Module.Finite A M] :
    finrankK K M = 0 ↔ Subsingleton M := by
  have : @FiniteDimensional K M _ _ (kMod K M) := finiteDimensionalK_of_moduleFinite K M
  letI : Module K M := kMod K M
  exact Module.finrank_zero_iff

lemma finrankK_pos_iff (K : Type u) [Field K] [Algebra K A] [FiniteDimensional K A]
    (M : ModuleCat.{u} A) [Module.Finite A M] :
    0 < finrankK K M ↔ Nontrivial M := by
  have : @FiniteDimensional K M _ _ (kMod K M) := finiteDimensionalK_of_moduleFinite K M
  letI : Module K M := kMod K M
  exact Module.finrank_pos_iff

lemma finrankK_iso_eq (K : Type u) [Field K] [Algebra K A] {M N : ModuleCat.{u} A} (e : M ≅ N) :
    finrankK K M = finrankK K N := by
  letI : Module K M := kMod K M
  letI : Module K N := kMod K N
  let le : M ≃ₗ[K] N :=
    { homToKLinear K e.hom with
      invFun := e.inv.hom
      left_inv := fun x => hom_eq_apply e.hom_inv_id x
      right_inv := fun y => hom_eq_apply e.inv_hom_id y }
  exact le.finrank_eq

lemma finrankK_shortExact (K : Type u) [Field K] [Algebra K A] [FiniteDimensional K A]
    {S : ShortComplex (ModuleCat.{u} A)} (hS : S.ShortExact) [Module.Finite A S.X₂] :
    finrankK K S.X₂ = finrankK K S.X₁ + finrankK K S.X₃ := by
  have : Mono S.f := hS.mono_f
  have : Epi S.g := hS.epi_g
  have : Module.Finite A S.X₁ := moduleFinite_of_mono K S.f
  have : Module.Finite A S.X₃ := moduleFinite_of_epi K S.g
  have : @FiniteDimensional K S.X₁ _ _ (kMod K S.X₁) := finiteDimensionalK_of_moduleFinite K S.X₁
  have : @FiniteDimensional K S.X₂ _ _ (kMod K S.X₂) := finiteDimensionalK_of_moduleFinite K S.X₂
  have : @FiniteDimensional K S.X₃ _ _ (kMod K S.X₃) := finiteDimensionalK_of_moduleFinite K S.X₃
  letI : Module K S.X₁ := kMod K S.X₁
  letI : Module K S.X₂ := kMod K S.X₂
  letI : Module K S.X₃ := kMod K S.X₃
  have hker : LinearMap.ker (homToKLinear K S.g) = LinearMap.range (homToKLinear K S.f) := by
    ext x
    simp only [LinearMap.mem_ker, LinearMap.mem_range, homToKLinear, LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · exact (shortExact_iff.1 hS).2.2 x
    · rintro ⟨y, rfl⟩; exact hom_eq_apply S.zero y
  have hrk := LinearMap.finrank_range_add_finrank_ker (homToKLinear K S.g)
  have hrange_g : LinearMap.range (homToKLinear K S.g) = ⊤ :=
    LinearMap.range_eq_top.2 (shortExact_iff.1 hS).2.1
  have hdim_range_g : Module.finrank K (LinearMap.range (homToKLinear K S.g)) = Module.finrank K S.X₃ := by
    rw [hrange_g, finrank_top]
  have hdim_ker_g : Module.finrank K (LinearMap.ker (homToKLinear K S.g)) = Module.finrank K S.X₁ := by
    rw [hker]
    exact (LinearEquiv.ofInjective (homToKLinear K S.f) (shortExact_iff.1 hS).1).finrank_eq.symm
  change Module.finrank K S.X₂ = Module.finrank K S.X₁ + Module.finrank K S.X₃
  omega

lemma finrankK_mono_le (K : Type u) [Field K] [Algebra K A] [FiniteDimensional K A]
    {M N : ModuleCat.{u} A} (i : M ⟶ N) [Mono i] [Module.Finite A N] :
    finrankK K M ≤ finrankK K N := by
  have : Module.Finite A M := moduleFinite_of_mono K i
  have : @FiniteDimensional K M _ _ (kMod K M) := finiteDimensionalK_of_moduleFinite K M
  have : @FiniteDimensional K N _ _ (kMod K N) := finiteDimensionalK_of_moduleFinite K N
  letI : Module K M := kMod K M
  letI : Module K N := kMod K N
  exact LinearMap.finrank_le_finrank_of_injective (R := K) (f := homToKLinear K i)
    ((ModuleCat.mono_iff_injective i).1 inferInstance)

lemma finrankK_epi_le (K : Type u) [Field K] [Algebra K A] [FiniteDimensional K A]
    {M N : ModuleCat.{u} A} (p : M ⟶ N) [Epi p] [Module.Finite A M] :
    finrankK K N ≤ finrankK K M := by
  have : Module.Finite A N := moduleFinite_of_epi K p
  have : @FiniteDimensional K M _ _ (kMod K M) := finiteDimensionalK_of_moduleFinite K M
  have : @FiniteDimensional K N _ _ (kMod K N) := finiteDimensionalK_of_moduleFinite K N
  letI : Module K M := kMod K M
  letI : Module K N := kMod K N
  have hrk := LinearMap.finrank_range_add_finrank_ker (homToKLinear K p)
  have htop : LinearMap.range (homToKLinear K p) = ⊤ :=
    LinearMap.range_eq_top.2 ((ModuleCat.epi_iff_surjective p).1 inferInstance)
  rw [htop, finrank_top] at hrk
  change Module.finrank K N ≤ Module.finrank K M
  omega

lemma isIso_of_mono_of_finrankK_ge (K : Type u) [Field K] [Algebra K A] [FiniteDimensional K A]
    {M N : ModuleCat.{u} A} (f : M ⟶ N) [Mono f] [Module.Finite A N]
    (h : finrankK K N ≤ finrankK K M) : IsIso f := by
  have : Module.Finite A M := moduleFinite_of_mono K f
  have : @FiniteDimensional K M _ _ (kMod K M) := finiteDimensionalK_of_moduleFinite K M
  have : @FiniteDimensional K N _ _ (kMod K N) := finiteDimensionalK_of_moduleFinite K N
  letI : Module K M := kMod K M
  letI : Module K N := kMod K N
  have hinj : Function.Injective (homToKLinear K f) := (ModuleCat.mono_iff_injective f).1 inferInstance
  have hdim : Module.finrank K M = Module.finrank K N := le_antisymm (finrankK_mono_le K f) h
  have hsurj : Function.Surjective (homToKLinear K f) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj
  have : Epi f := (ModuleCat.epi_iff_surjective f).2 hsurj
  exact isIso_of_mono_of_epi f

lemma isIso_of_epi_of_finrankK_ge (K : Type u) [Field K] [Algebra K A] [FiniteDimensional K A]
    {M N : ModuleCat.{u} A} (f : M ⟶ N) [Epi f] [Module.Finite A M]
    (h : finrankK K M ≤ finrankK K N) : IsIso f := by
  have : Module.Finite A N := moduleFinite_of_epi K f
  have : @FiniteDimensional K M _ _ (kMod K M) := finiteDimensionalK_of_moduleFinite K M
  have : @FiniteDimensional K N _ _ (kMod K N) := finiteDimensionalK_of_moduleFinite K N
  letI : Module K M := kMod K M
  letI : Module K N := kMod K N
  have hsurj : Function.Surjective (homToKLinear K f) := (ModuleCat.epi_iff_surjective f).1 inferInstance
  have hdim : Module.finrank K M = Module.finrank K N := le_antisymm h (finrankK_epi_le K f)
  have hinj : Function.Injective (homToKLinear K f) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).2 hsurj
  have : Mono f := (ModuleCat.mono_iff_injective f).2 hinj
  exact isIso_of_mono_of_epi f

lemma isArtinianRing_of_finDim (K : Type u) [Field K] [Algebra K A] [FiniteDimensional K A] :
    IsArtinianRing A :=
  isArtinian_of_tower K (inferInstance : IsArtinian K A)

lemma exists_jacobson_pow_eq_zero (K : Type u) [Field K] [Algebra K A] [FiniteDimensional K A] :
    ∃ m : ℕ, (Ideal.jacobson (⊥ : Ideal A)) ^ m = 0 := by
  have : IsArtinianRing A := isArtinianRing_of_finDim K
  exact IsArtinianRing.isNilpotent_jacobson_bot

/-! ### Explicit direct sums, submodules, quotients, and retracts in `ModuleCat.{u} A` -/

abbrev prodObj (M N : ModuleCat.{u} A) : ModuleCat.{u} A := ModuleCat.of A (M × N)

def prodInl (M N : ModuleCat.{u} A) : M ⟶ prodObj M N :=
  ModuleCat.ofHom (LinearMap.inl A M N)

def prodInr (M N : ModuleCat.{u} A) : N ⟶ prodObj M N :=
  ModuleCat.ofHom (LinearMap.inr A M N)

def prodFst (M N : ModuleCat.{u} A) : prodObj M N ⟶ M :=
  ModuleCat.ofHom (LinearMap.fst A M N)

def prodSnd (M N : ModuleCat.{u} A) : prodObj M N ⟶ N :=
  ModuleCat.ofHom (LinearMap.snd A M N)

def prodLift {X M N : ModuleCat.{u} A} (f : X ⟶ M) (g : X ⟶ N) : X ⟶ prodObj M N :=
  ModuleCat.ofHom (f.hom.prod g.hom)

def prodDesc {M N Y : ModuleCat.{u} A} (f : M ⟶ Y) (g : N ⟶ Y) : prodObj M N ⟶ Y :=
  ModuleCat.ofHom (f.hom.coprod g.hom)

lemma prodObj_finite (M N : ModuleCat.{u} A) [Module.Finite A M] [Module.Finite A N] :
    Module.Finite A (prodObj M N) :=
  Module.Finite.prod

lemma prodObj_shortExact (M N : ModuleCat.{u} A) :
    (ShortComplex.mk (prodInl M N) (prodSnd M N) (by ext x; rfl)).ShortExact := by
  rw [shortExact_iff]
  refine ⟨fun x y h => congrArg Prod.fst h, fun y => ⟨(0, y), rfl⟩, ?_⟩
  intro ⟨x, y⟩ hy
  change y = 0 at hy
  exact ⟨x, Prod.ext rfl hy.symm⟩

lemma finrankK_prodObj (K : Type u) [Field K] [Algebra K A] [FiniteDimensional K A]
    (M N : ModuleCat.{u} A) [Module.Finite A M] [Module.Finite A N] :
    finrankK K (prodObj M N) = finrankK K M + finrankK K N := by
  have : Module.Finite A (prodObj M N) := prodObj_finite M N
  exact finrankK_shortExact K (prodObj_shortExact M N)

lemma projective_of_retract {P Q : ModuleCat.{u} A} [Projective P]
    (i : Q ⟶ P) (r : P ⟶ Q) (hir : i ≫ r = 𝟙 Q) : Projective Q := by
  refine ⟨fun {E X} f p hp => ?_⟩
  refine ⟨i ≫ Projective.factorThru (r ≫ f) p, ?_⟩
  rw [Category.assoc, Projective.factorThru_comp, ← Category.assoc, hir, Category.id_comp]

lemma injective_of_retract {I J : ModuleCat.{u} A} [Injective I]
    (i : J ⟶ I) (r : I ⟶ J) (hir : i ≫ r = 𝟙 J) : Injective J := by
  refine ⟨fun {X Y} f g hg => ?_⟩
  refine ⟨Injective.factorThru (f ≫ i) g ≫ r, ?_⟩
  rw [← Category.assoc, Injective.comp_factorThru, Category.assoc, hir, Category.comp_id]

lemma projective_prodObj {M N : ModuleCat.{u} A} [Projective M] [Projective N] :
    Projective (prodObj M N) := by
  refine ⟨fun {E X} f p hp => ?_⟩
  refine ⟨prodDesc (Projective.factorThru (prodInl M N ≫ f) p)
      (Projective.factorThru (prodInr M N ≫ f) p), ?_⟩
  apply ModuleCat.hom_ext; apply LinearMap.ext; rintro ⟨m, n⟩
  change p.hom ((Projective.factorThru (prodInl M N ≫ f) p).hom m +
      (Projective.factorThru (prodInr M N ≫ f) p).hom n) = f.hom (m, n)
  rw [map_add]
  have h1 := hom_eq_apply (Projective.factorThru_comp (prodInl M N ≫ f) p) m
  have h2 := hom_eq_apply (Projective.factorThru_comp (prodInr M N ≫ f) p) n
  change p.hom ((Projective.factorThru (prodInl M N ≫ f) p).hom m) = f.hom (m, 0) at h1
  change p.hom ((Projective.factorThru (prodInr M N ≫ f) p).hom n) = f.hom (0, n) at h2
  rw [h1, h2, ← map_add]
  congr 1; apply Prod.ext <;> simp

lemma injective_prodObj {M N : ModuleCat.{u} A} [Injective M] [Injective N] :
    Injective (prodObj M N) := by
  refine ⟨fun {X Y} f g hg => ?_⟩
  refine ⟨prodLift (Injective.factorThru (f ≫ prodFst M N) g)
      (Injective.factorThru (f ≫ prodSnd M N) g), ?_⟩
  ext x
  · exact hom_eq_apply (Injective.comp_factorThru (f ≫ prodFst M N) g) x
  · exact hom_eq_apply (Injective.comp_factorThru (f ≫ prodSnd M N) g) x

lemma projective_fin_free (r : ℕ) : Projective (ModuleCat.of A (Fin r → A)) :=
  ModuleCat.projective_of_free (Pi.basisFun A (Fin r))

lemma exists_finite_free_surj (M : ModuleCat.{u} A) [Module.Finite A M] :
    ∃ (r : ℕ) (p : ModuleCat.of A (Fin r → A) ⟶ M), Epi p := by
  rcases Module.Finite.fg_top (R := A) (M := M) with ⟨s, hs⟩
  let r := Fintype.card s
  let e : Fin r ≃ s := (Fintype.equivFin s).symm
  let p_lin : (Fin r → A) →ₗ[A] M :=
    { toFun := fun c => ∑ i : Fin r, c i • (e i).1
      map_add' := fun c₁ c₂ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum] }
  refine ⟨r, ModuleCat.ofHom p_lin, (ModuleCat.epi_iff_surjective _).2 ?_⟩
  intro m
  have hm : m ∈ Submodule.span A (s : Set M) := by rw [hs]; trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
  · intro x hx
    refine ⟨Pi.single (e.symm ⟨x, hx⟩) 1, ?_⟩
    simp only [ModuleCat.hom_ofHom, p_lin, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single (e.symm ⟨x, hx⟩)]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · exact ⟨0, map_zero p_lin⟩
  · rintro x y _ _ ⟨cx, hcx⟩ ⟨cy, hcy⟩
    exact ⟨cx + cy, by rw [map_add, hcx, hcy]⟩
  · rintro a x _ ⟨cx, hcx⟩
    exact ⟨a • cx, by rw [map_smul, hcx]⟩

lemma shortExact_of_sub {M : ModuleCat.{u} A} (N : Submodule A M) :
    (ShortComplex.mk
      (ModuleCat.ofHom N.subtype : ModuleCat.of A N ⟶ M)
      (ModuleCat.ofHom N.mkQ : M ⟶ ModuleCat.of A (M ⧸ N))
      (by ext ⟨x, hx⟩; exact (Submodule.Quotient.mk_eq_zero N).2 hx)).ShortExact := by
  rw [shortExact_iff]
  refine ⟨Subtype.val_injective, Submodule.Quotient.mk_surjective N, ?_⟩
  intro x hx
  have hmem : x ∈ N := (Submodule.Quotient.mk_eq_zero N).1 hx
  exact ⟨⟨x, hmem⟩, rfl⟩

lemma shortExact_of_mono {M N : ModuleCat.{u} A} (f : M ⟶ N) [Mono f] :
    (ShortComplex.mk f
      (ModuleCat.ofHom (LinearMap.range f.hom).mkQ : N ⟶ ModuleCat.of A (N ⧸ LinearMap.range f.hom))
      (by ext x; exact (Submodule.Quotient.mk_eq_zero _).2 ⟨x, rfl⟩)).ShortExact := by
  rw [shortExact_iff]
  refine ⟨(ModuleCat.mono_iff_injective f).1 inferInstance, Submodule.Quotient.mk_surjective _, ?_⟩
  intro y hy
  exact (Submodule.Quotient.mk_eq_zero _).1 hy

lemma shortExact_of_epi {M N : ModuleCat.{u} A} (g : M ⟶ N) [Epi g] :
    (ShortComplex.mk
      (ModuleCat.ofHom (LinearMap.ker g.hom).subtype : ModuleCat.of A (LinearMap.ker g.hom) ⟶ M)
      g
      (by ext ⟨x, hx⟩; exact hx)).ShortExact := by
  rw [shortExact_iff]
  refine ⟨Subtype.val_injective, (ModuleCat.epi_iff_surjective g).1 inferInstance, ?_⟩
  intro x hx
  exact ⟨⟨x, hx⟩, rfl⟩

lemma shortExact_split_iff {S : ShortComplex (ModuleCat.{u} A)} (hS : S.ShortExact) :
    IsSplitMono S.f ↔ IsSplitEpi S.g := by
  constructor
  · rintro ⟨⟨r, hr⟩⟩
    have hker : ∀ y : S.X₃, ∃ x : S.X₂, S.g.hom x = y ∧ r.hom x = 0 := by
      intro y
      rcases (shortExact_iff.1 hS).2.1 y with ⟨x, hx⟩
      refine ⟨x - S.f.hom (r.hom x), ?_, ?_⟩
      · rw [map_sub, hx, show S.g.hom (S.f.hom (r.hom x)) = 0 from hom_eq_apply S.zero (r.hom x), sub_zero]
      · rw [map_sub, show r.hom (S.f.hom (r.hom x)) = r.hom x from hom_eq_apply hr (r.hom x), sub_self]
    choose s_fun hs_g hs_r using hker
    have hs_uniq : ∀ (x₁ x₂ : S.X₂), S.g.hom x₁ = S.g.hom x₂ → r.hom x₁ = r.hom x₂ → x₁ = x₂ := by
      intro x₁ x₂ hg hr'
      have hsub_g : S.g.hom (x₁ - x₂) = 0 := by rw [map_sub, hg, sub_self]
      rcases (shortExact_iff.1 hS).2.2 (x₁ - x₂) hsub_g with ⟨z, hz⟩
      have hz0 : z = 0 := by
        have h1 : r.hom (S.f.hom z) = z := hom_eq_apply hr z
        rw [hz, map_sub, hr', sub_self] at h1
        exact h1.symm
      rw [hz0, map_zero] at hz
      exact sub_eq_zero.1 hz.symm
    let s : S.X₃ ⟶ S.X₂ := ModuleCat.ofHom
      { toFun := s_fun
        map_add' := fun y₁ y₂ => hs_uniq _ _
          (by rw [map_add, hs_g, hs_g, hs_g])
          (by rw [map_add, hs_r, hs_r, hs_r, add_zero])
        map_smul' := fun a y => hs_uniq _ _
          (by rw [map_smul, hs_g, hs_g]; rfl)
          (by rw [map_smul, hs_r, hs_r, smul_zero]) }
    exact ⟨⟨s, by ext y; exact hs_g y⟩⟩
  · rintro ⟨⟨s, hs⟩⟩
    have hker : ∀ x : S.X₂, ∃ z : S.X₁, S.f.hom z = x - s.hom (S.g.hom x) := by
      intro x
      refine (shortExact_iff.1 hS).2.2 _ ?_
      rw [map_sub, show S.g.hom (s.hom (S.g.hom x)) = S.g.hom x from hom_eq_apply hs (S.g.hom x), sub_self]
    choose r_fun hr_eq using hker
    have hfinj := (shortExact_iff.1 hS).1
    let r : S.X₂ ⟶ S.X₁ := ModuleCat.ofHom
      { toFun := r_fun
        map_add' := fun x₁ x₂ => hfinj (by
          rw [map_add, hr_eq, hr_eq, hr_eq, map_add, map_add]; abel)
        map_smul' := fun a x => hfinj (by
          rw [map_smul, hr_eq, hr_eq, map_smul, map_smul, smul_sub]; rfl) }
    refine ⟨⟨r, ?_⟩⟩
    ext z
    apply hfinj
    change S.f.hom (r_fun (S.f.hom z)) = S.f.hom z
    rw [hr_eq, show S.g.hom (S.f.hom z) = 0 from hom_eq_apply S.zero z, map_zero, sub_zero]

lemma iso_prodObj_of_split {S : ShortComplex (ModuleCat.{u} A)} (hS : S.ShortExact)
    (r : S.X₂ ⟶ S.X₁) (hr : S.f ≫ r = 𝟙 S.X₁) :
    Nonempty (S.X₂ ≅ prodObj S.X₁ S.X₃) := by
  have hse : IsSplitEpi S.g := (shortExact_split_iff hS).1 ⟨⟨r, hr⟩⟩
  rcases hse with ⟨⟨s, hs⟩⟩
  let s' : S.X₃ ⟶ S.X₂ := s - s ≫ r ≫ S.f
  have hs'_g : s' ≫ S.g = 𝟙 S.X₃ := by
    simp only [s', Preadditive.sub_comp, Category.assoc, S.zero, comp_zero, sub_zero, hs]
  have hs'_r : s' ≫ r = 0 := by
    simp only [s', Preadditive.sub_comp, Category.assoc, hr, Category.comp_id, sub_self]
  refine ⟨{
    hom := prodLift r S.g
    inv := prodDesc S.f s'
    hom_inv_id := by
      ext x
      change S.f.hom (r.hom x) + s'.hom (S.g.hom x) = x
      have hg : S.g.hom (x - S.f.hom (r.hom x) - s'.hom (S.g.hom x)) = 0 := by
        rw [map_sub, map_sub,
          show S.g.hom (S.f.hom (r.hom x)) = 0 from hom_eq_apply S.zero (r.hom x),
          show S.g.hom (s'.hom (S.g.hom x)) = S.g.hom x from hom_eq_apply hs'_g (S.g.hom x),
          sub_zero, sub_self]
      rcases (shortExact_iff.1 hS).2.2 _ hg with ⟨z, hz⟩
      have hz0 : z = 0 := by
        have h1 : r.hom (S.f.hom z) = z := hom_eq_apply hr z
        rw [hz, map_sub, map_sub,
          show r.hom (S.f.hom (r.hom x)) = r.hom x from hom_eq_apply hr (r.hom x),
          show r.hom (s'.hom (S.g.hom x)) = 0 from hom_eq_apply hs'_r (S.g.hom x),
          sub_self, sub_zero] at h1
        exact h1.symm
      rw [hz0, map_zero] at hz
      have h2 := sub_eq_zero.1 hz.symm
      have h3 : x - S.f.hom (r.hom x) = s'.hom (S.g.hom x) := h2
      rw [← h3]; abel
    inv_hom_id := by
      apply ModuleCat.hom_ext; apply LinearMap.ext; rintro ⟨a, b⟩; apply Prod.ext
      · change r.hom (S.f.hom a + s'.hom b) = a
        rw [map_add, show r.hom (S.f.hom a) = a from hom_eq_apply hr a,
          show r.hom (s'.hom b) = 0 from hom_eq_apply hs'_r b, add_zero]
      · change S.g.hom (S.f.hom a + s'.hom b) = b
        rw [map_add, show S.g.hom (S.f.hom a) = 0 from hom_eq_apply S.zero a,
          show S.g.hom (s'.hom b) = b from hom_eq_apply hs'_g b, zero_add] }⟩

end BasicCat

/-! ## Section 3: Indecomposability, Fitting's Lemma, and Jacobson Radical of Projectives -/

section FittingAndRadical

variable {A : Type u} [Ring A]

/-- A module is indecomposable if it is nonzero and admits no nontrivial direct-sum splitting. -/
def IsIndecomposable (M : ModuleCat.{u} A) : Prop :=
  Nontrivial M ∧ ∀ (M₁ M₂ : ModuleCat.{u} A),
    Nonempty (M ≅ prodObj M₁ M₂) → Subsingleton M₁ ∨ Subsingleton M₂

lemma isIndecomposable_of_iso {M N : ModuleCat.{u} A} (e : M ≅ N) (hM : IsIndecomposable M) :
    IsIndecomposable N := by
  refine ⟨?_, fun M₁ M₂ ⟨e'⟩ => hM.2 M₁ M₂ ⟨e ≪≫ e'⟩⟩
  rcases hM.1 with ⟨x, y, hxy⟩
  exact ⟨e.hom.hom x, e.hom.hom y, fun h => hxy ((ModuleCat.mono_iff_injective e.hom).1 inferInstance h)⟩

/-- Fitting's Lemma: for any endomorphism `f` of a finite-dimensional `A`-module `M`,
`M ≅ ker (f^d) × range (f^d)` where `d = finrankK K M`. -/
lemma fitting_decomp (K : Type u) [Field K] [Algebra K A] [FiniteDimensional K A]
    {M : ModuleCat.{u} A} [Module.Finite A M] (f : M ⟶ M) :
    let d := finrankK K M
    let fd : M →ₗ[A] M := f.hom ^ d
    Nonempty (M ≅ prodObj (ModuleCat.of A (LinearMap.ker fd)) (ModuleCat.of A (LinearMap.range fd))) := by
  intro d fd
  have : @FiniteDimensional K M _ _ (kMod K M) := finiteDimensionalK_of_moduleFinite K M
  letI : Module K M := kMod K M
  let fk : M →ₗ[K] M := homToKLinear K f
  have hpow : ∀ k (x : M), (f.hom ^ k) x = (fk ^ k) x := by
    intro k; induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih]; rfl
  have hstab : ∀ k, d ≤ k → LinearMap.range (fk ^ (k + 1)) = LinearMap.range (fk ^ k) := by
    have hex : ∃ m ≤ d, LinearMap.range (fk ^ (m + 1)) = LinearMap.range (fk ^ m) := by
      by_contra hno
      push Not at hno
      have hstrict : ∀ m ≤ d, Module.finrank K (LinearMap.range (fk ^ (m + 1))) + 1 ≤
          Module.finrank K (LinearMap.range (fk ^ m)) := by
        intro m hm
        have hle : LinearMap.range (fk ^ (m + 1)) ≤ LinearMap.range (fk ^ m) := by
          rintro _ ⟨x, rfl⟩
          exact ⟨fk x, by rw [pow_succ]; rfl⟩
        have hlt : LinearMap.range (fk ^ (m + 1)) < LinearMap.range (fk ^ m) :=
          lt_of_le_of_ne hle (hno m hm)
        exact Submodule.finrank_lt_finrank_of_lt hlt
      have hbound : ∀ m ≤ d + 1, Module.finrank K (LinearMap.range (fk ^ m)) + m ≤ d := by
        intro m
        induction m with
        | zero =>
          intro _
          have htop : LinearMap.range (fk ^ 0) = ⊤ := by
            rw [pow_zero]; exact LinearMap.range_eq_top.2 fun x => ⟨x, rfl⟩
          rw [htop, finrank_top]; exact Nat.le_refl d
        | succ m ih =>
          intro hm
          have h1 := ih (by omega)
          have h2 := hstrict m (by omega)
          omega
      have hbad := hbound (d + 1) le_rfl
      omega
    rcases hex with ⟨m, hmd, hm⟩
    have hge : ∀ j, LinearMap.range (fk ^ (m + j + 1)) = LinearMap.range (fk ^ (m + j)) := by
      intro j; induction j with
      | zero => simpa using hm
      | succ j ih =>
        ext y
        constructor
        · rintro ⟨x, rfl⟩; exact ⟨fk x, by rw [pow_succ]; rfl⟩
        · rintro ⟨x, rfl⟩
          rw [show m + (j + 1) = (m + j) + 1 by omega]
          have hmem' : (fk ^ (m + j)) x ∈ LinearMap.range (fk ^ (m + j + 1)) := by rw [ih]; exact ⟨x, rfl⟩
          rcases hmem' with ⟨z, hz⟩
          refine ⟨z, ?_⟩
          rw [pow_succ' fk (m + j + 1), Module.End.mul_apply, hz, ← Module.End.mul_apply, ← pow_succ']
    intro k hdk
    have hk : k = m + (k - m) := by omega
    rw [hk]
    exact hge (k - m)
  have h2d : LinearMap.range (fk ^ (d + d)) = LinearMap.range (fk ^ d) := by
    suffices ∀ j, LinearMap.range (fk ^ (d + j)) = LinearMap.range (fk ^ d) from this d
    intro j; induction j with
    | zero => simp
    | succ j ih => rw [← add_assoc, hstab (d + j) (by omega), ih]
  have hdisj : LinearMap.ker fd ⊓ LinearMap.range fd = ⊥ := by
    rw [eq_bot_iff]
    rintro y ⟨hy_ker, ⟨x, rfl⟩⟩
    have hker_sub : LinearMap.ker (fk ^ (d + d)) = LinearMap.ker (fk ^ d) := by
      have hle : LinearMap.ker (fk ^ d) ≤ LinearMap.ker (fk ^ (d + d)) := by
        intro z hz
        simp only [LinearMap.mem_ker] at hz ⊢
        rw [pow_add, Module.End.mul_apply, hz, map_zero]
      have hdim_eq : Module.finrank K (LinearMap.ker (fk ^ (d + d))) =
          Module.finrank K (LinearMap.ker (fk ^ d)) := by
        have h1 := LinearMap.finrank_range_add_finrank_ker (fk ^ (d + d))
        have h2 := LinearMap.finrank_range_add_finrank_ker (fk ^ d)
        rw [h2d] at h1; omega
      exact (Submodule.eq_of_le_of_finrank_eq hle hdim_eq.symm).symm
    have h0 : (fk ^ (d + d)) x = 0 := by
      rw [pow_add, Module.End.mul_apply, ← hpow, ← hpow]
      exact hy_ker
    have hx_ker : x ∈ LinearMap.ker (fk ^ d) := by rw [← hker_sub]; exact h0
    change fd x = 0
    rw [hpow]; exact hx_ker
  have hsup : LinearMap.ker fd ⊔ LinearMap.range fd = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hmem : (fk ^ d) x ∈ LinearMap.range (fk ^ (d + d)) := by rw [h2d]; exact ⟨x, rfl⟩
    rcases hmem with ⟨z, hz⟩
    have hker_m : x - fd z ∈ LinearMap.ker fd := by
      change fd (x - fd z) = 0
      rw [map_sub, hpow, hpow, hpow, ← Module.End.mul_apply, ← pow_add, hz, sub_self]
    have hsum : x = (x - fd z) + fd z := by abel
    rw [hsum]
    exact Submodule.add_mem_sup hker_m ⟨z, rfl⟩
  let inv_lin : (LinearMap.ker fd × LinearMap.range fd) →ₗ[A] M :=
    (LinearMap.ker fd).subtype.coprod (LinearMap.range fd).subtype
  have hbij : Function.Bijective inv_lin := by
    constructor
    · intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
      have h1 : (a₁.1 - a₂.1) = (b₂.1 - b₁.1) := by
        change a₁.1 + b₁.1 = a₂.1 + b₂.1 at h
        exact sub_eq_sub_iff_add_eq_add.2 (by rw [add_comm b₂.1, ← h, add_comm])
      have hmem : a₁.1 - a₂.1 ∈ LinearMap.ker fd ⊓ LinearMap.range fd :=
        ⟨Submodule.sub_mem _ a₁.2 a₂.2, by rw [h1]; exact Submodule.sub_mem _ b₂.2 b₁.2⟩
      rw [hdisj] at hmem
      have ha : a₁ = a₂ := Subtype.ext (sub_eq_zero.1 hmem)
      have hb : b₁ = b₂ := Subtype.ext (sub_eq_zero.1 (h1.symm.trans hmem)).symm
      exact Prod.ext ha hb
    · intro x
      have hx : x ∈ LinearMap.ker fd ⊔ LinearMap.range fd := by rw [hsup]; trivial
      rcases Submodule.mem_sup.1 hx with ⟨a, ha, b, hb, hab⟩
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), hab⟩
  let e : (LinearMap.ker fd × LinearMap.range fd) ≃ₗ[A] M := LinearEquiv.ofBijective inv_lin hbij
  exact ⟨(e.toModuleIso).symm⟩

/-- Every endomorphism of a finite-dimensional indecomposable module is either an isomorphism or nilpotent. -/
lemma indecomp_end_isIso_or_nilpotent (K : Type u) [Field K] [Algebra K A] [FiniteDimensional K A]
    {M : ModuleCat.{u} A} [Module.Finite A M] (hM : IsIndecomposable M) (f : M ⟶ M) :
    IsIso f ∨ ∃ k : ℕ, f.hom ^ k = 0 := by
  let d := finrankK K M
  let fd : M →ₗ[A] M := f.hom ^ d
  rcases fitting_decomp K f with ⟨e⟩
  rcases hM.2 _ _ ⟨e⟩ with hker0 | hran0
  · left
    have hfd_inj : Function.Injective fd := by
      intro x y hxy
      have h0 : x - y ∈ LinearMap.ker fd := by change fd (x - y) = 0; rw [map_sub, hxy, sub_self]
      have hsub : (⟨x - y, h0⟩ : LinearMap.ker fd) = 0 := Subsingleton.elim _ _
      exact sub_eq_zero.1 (congrArg Subtype.val hsub)
    have hf_inj : Function.Injective f.hom := by
      cases hd : d with
      | zero =>
        exfalso
        have : Subsingleton M := (finrankK_eq_zero_iff K M).1 hd
        rcases hM.1 with ⟨x, y, hxy⟩
        exact hxy (Subsingleton.elim x y)
      | succ d' =>
        intro x y hxy
        apply hfd_inj
        dsimp only [fd]
        rw [hd, pow_succ, Module.End.mul_apply, Module.End.mul_apply, hxy]
    have : Mono f := (ModuleCat.mono_iff_injective f).2 hf_inj
    exact isIso_of_mono_of_finrankK_ge K f le_rfl
  · right
    refine ⟨d, ?_⟩
    ext x
    have hsub : (⟨fd x, ⟨x, rfl⟩⟩ : LinearMap.range fd) = 0 := Subsingleton.elim _ _
    exact congrArg Subtype.val hsub

/-- Local endomorphism ring: if `f + g = 𝟙 M` on a f.g. indecomposable module `M`,
then `IsIso f ∨ IsIso g`. -/
lemma indecomp_end_local (K : Type u) [Field K] [Algebra K A] [FiniteDimensional K A]
    {M : ModuleCat.{u} A} [Module.Finite A M] (hM : IsIndecomposable M)
    {f g : M ⟶ M} (hfg : f + g = 𝟙 M) :
    IsIso f ∨ IsIso g := by
  rcases indecomp_end_isIso_or_nilpotent K hM f with hf | ⟨k, hk⟩
  · exact Or.inl hf
  · right
    let inv_lin : M →ₗ[A] M := ∑ i ∈ Finset.range k, f.hom ^ i
    have hg_eq : g.hom = 1 - f.hom := by
      have h1 : f.hom + g.hom = 1 := congrArg (fun φ => φ.hom) hfg
      exact eq_sub_of_add_eq' h1
    have hmul : g.hom * inv_lin = 1 := by
      rw [hg_eq, sub_mul, one_mul]
      have hgeom : f.hom * inv_lin = ∑ i ∈ Finset.range k, f.hom ^ (i + 1) := by
        simp only [inv_lin, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_; rw [pow_succ']
      rw [hgeom]
      have htel : ∀ n : ℕ, (∑ i ∈ Finset.range n, f.hom ^ i) - (∑ i ∈ Finset.range n, f.hom ^ (i + 1)) =
          1 - f.hom ^ n := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ]
          have h0 : (∑ i ∈ Finset.range n, f.hom ^ i + f.hom ^ n) -
              (∑ i ∈ Finset.range n, f.hom ^ (i + 1) + f.hom ^ (n + 1)) =
              ((∑ i ∈ Finset.range n, f.hom ^ i) - (∑ i ∈ Finset.range n, f.hom ^ (i + 1))) +
              (f.hom ^ n - f.hom ^ (n + 1)) := by abel
          rw [h0, ih]; abel
      change (∑ i ∈ Finset.range k, f.hom ^ i) - (∑ i ∈ Finset.range k, f.hom ^ (i + 1)) = 1
      rw [htel k, hk, sub_zero]
    have hmul' : inv_lin * g.hom = 1 := by
      have hcomm : g.hom * inv_lin = inv_lin * g.hom := by
        rw [hg_eq, sub_mul, mul_sub, one_mul, mul_one]
        congr 1
        simp only [inv_lin, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => (Commute.pow_self f.hom i).eq.symm
      rw [← hcomm, hmul]
    exact ⟨⟨ModuleCat.ofHom inv_lin, ModuleCat.hom_ext hmul', ModuleCat.hom_ext hmul⟩⟩

/-- Finite product of a family of objects in `ModuleCat.{u} A`. -/
abbrev piObj {r : ℕ} (F : Fin r → ModuleCat.{u} A) : ModuleCat.{u} A :=
  ModuleCat.of A (∀ j : Fin r, F j)

def piProj {r : ℕ} (F : Fin r → ModuleCat.{u} A) (j : Fin r) : piObj F ⟶ F j :=
  ModuleCat.ofHom (LinearMap.proj j)

def piSingle {r : ℕ} (F : Fin r → ModuleCat.{u} A) (j : Fin r) : F j ⟶ piObj F :=
  ModuleCat.ofHom (LinearMap.single A (fun i => (F i : Type u)) j)

lemma piObj_finite {r : ℕ} (F : Fin r → ModuleCat.{u} A) [∀ j, Module.Finite A (F j)] :
    Module.Finite A (piObj F) :=
  inferInstanceAs (Module.Finite A (∀ j : Fin r, F j))

lemma piObj_sum_id {r : ℕ} (F : Fin r → ModuleCat.{u} A) :
    ∑ j : Fin r, piProj F j ≫ piSingle F j = 𝟙 (piObj F) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext j
  rw [ModuleCat.hom_sum, LinearMap.sum_apply, Finset.sum_apply]
  change (∑ i : Fin r, Pi.single i (x i) j) = x j
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij; exact Pi.single_eq_of_ne (Ne.symm hij) _
  · intro h; exact (h (Finset.mem_univ j)).elim

/-- Every finite-dimensional `A`-module decomposes into a finite direct sum of indecomposables. -/
lemma exists_indecomp_decomp (K : Type u) [Field K] [Algebra K A] [FiniteDimensional K A]
    (M : ModuleCat.{u} A) [Module.Finite A M] :
    ∃ (r : ℕ) (F : Fin r → ModuleCat.{u} A),
      (∀ j, Module.Finite A (F j) ∧ IsIndecomposable (F j)) ∧ Nonempty (M ≅ piObj F) := by
  suffices ∀ d (M : ModuleCat.{u} A), Module.Finite A M → finrankK K M ≤ d →
      ∃ (r : ℕ) (F : Fin r → ModuleCat.{u} A),
        (∀ j, Module.Finite A (F j) ∧ IsIndecomposable (F j)) ∧ Nonempty (M ≅ piObj F) by
    exact this (finrankK K M) M inferInstance le_rfl
  intro d
  induction d with
  | zero =>
    intro M hM hd
    have : Subsingleton M := (finrankK_eq_zero_iff K M).1 (Nat.le_zero.1 hd)
    refine ⟨0, Fin.elim0, fun j => j.elim0, ⟨{
      hom := 0, inv := 0
      hom_inv_id := by ext x; exact Subsingleton.elim _ _
      inv_hom_id := by apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; funext j; exact j.elim0 }⟩⟩
  | succ d ih =>
    intro M hM hd
    by_cases hsub : Subsingleton M
    · refine ⟨0, Fin.elim0, fun j => j.elim0, ⟨{
        hom := 0, inv := 0
        hom_inv_id := by ext x; exact Subsingleton.elim _ _
        inv_hom_id := by apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; funext j; exact j.elim0 }⟩⟩
    · have hnt : Nontrivial M := not_subsingleton_iff_nontrivial.1 hsub
      by_cases hind : IsIndecomposable M
      · refine ⟨1, fun _ => M, fun _ => ⟨hM, hind⟩, ⟨{
          hom := ModuleCat.ofHom { toFun := fun x _ => x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
          inv := ModuleCat.ofHom { toFun := fun f => f 0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
          hom_inv_id := by ext x; rfl
          inv_hom_id := by apply ModuleCat.hom_ext; apply LinearMap.ext; intro f; funext i; fin_cases i; rfl }⟩⟩
      · have hsplit : ∃ M₁ M₂ : ModuleCat.{u} A, Nonempty (M ≅ prodObj M₁ M₂) ∧ Nontrivial M₁ ∧ Nontrivial M₂ := by
          unfold IsIndecomposable at hind
          push Not at hind
          exact hind hnt
        rcases hsplit with ⟨M₁, M₂, ⟨e⟩, hnt1, hnt2⟩
        have : Module.Finite A (prodObj M₁ M₂) := moduleFinite_of_iso K e
        have : Epi (prodFst M₁ M₂) := (ModuleCat.epi_iff_surjective _).2 fun m => ⟨(m, 0), rfl⟩
        have : Epi (prodSnd M₁ M₂) := (ModuleCat.epi_iff_surjective _).2 fun n => ⟨(0, n), rfl⟩
        have : Module.Finite A M₁ := moduleFinite_of_epi K (prodFst M₁ M₂)
        have : Module.Finite A M₂ := moduleFinite_of_epi K (prodSnd M₁ M₂)
        have hsum : finrankK K M = finrankK K M₁ + finrankK K M₂ := by
          rw [finrankK_iso_eq K e, finrankK_prodObj K]
        have hpos1 : 0 < finrankK K M₁ := (finrankK_pos_iff K M₁).2 hnt1
        have hpos2 : 0 < finrankK K M₂ := (finrankK_pos_iff K M₂).2 hnt2
        rcases ih M₁ inferInstance (by omega) with ⟨r₁, F₁, hF₁, ⟨e₁⟩⟩
        rcases ih M₂ inferInstance (by omega) with ⟨r₂, F₂, hF₂, ⟨e₂⟩⟩
        let G : Fin r₁ ⊕ Fin r₂ → ModuleCat.{u} A := Sum.elim F₁ F₂
        let F : Fin (r₁ + r₂) → ModuleCat.{u} A := fun i => G (finSumFinEquiv.symm i)
        have hF : ∀ j, Module.Finite A (F j) ∧ IsIndecomposable (F j) := fun j =>
          Sum.casesOn (motive := fun s => Module.Finite A (G s) ∧ IsIndecomposable (G s))
            (finSumFinEquiv.symm j) hF₁ hF₂
        let eSum : prodObj (piObj F₁) (piObj F₂) ≅
            ModuleCat.of A (∀ s : Fin r₁ ⊕ Fin r₂, G s) :=
          { hom := ModuleCat.ofHom
              { toFun := fun p s => Sum.casesOn (motive := fun s => (G s : Type u)) s p.1 p.2
                map_add' := fun _ _ => funext fun s => by cases s <;> rfl
                map_smul' := fun _ _ => funext fun s => by cases s <;> rfl }
            inv := ModuleCat.ofHom
              { toFun := fun f => (fun a => f (Sum.inl a), fun b => f (Sum.inr b))
                map_add' := fun _ _ => rfl
                map_smul' := fun _ _ => rfl }
            hom_inv_id := by apply ModuleCat.hom_ext; apply LinearMap.ext; rintro ⟨_, _⟩; rfl
            inv_hom_id := by apply ModuleCat.hom_ext; apply LinearMap.ext; intro f; funext s; cases s <;> rfl }
        let ePi : ModuleCat.of A (∀ s : Fin r₁ ⊕ Fin r₂, G s) ≅ piObj F :=
          (LinearEquiv.piCongrLeft' A (fun s : Fin r₁ ⊕ Fin r₂ => (G s : Type u))
            finSumFinEquiv).toModuleIso
        let eprod : prodObj (piObj F₁) (piObj F₂) ≅ piObj F := eSum ≪≫ ePi
        let e12 : prodObj M₁ M₂ ≅ prodObj (piObj F₁) (piObj F₂) :=
          { hom := prodLift (prodFst M₁ M₂ ≫ e₁.hom) (prodSnd M₁ M₂ ≫ e₂.hom)
            inv := prodLift (prodFst _ _ ≫ e₁.inv) (prodSnd _ _ ≫ e₂.inv)
            hom_inv_id := by
              apply ModuleCat.hom_ext; apply LinearMap.ext; intro ⟨a, b⟩
              apply Prod.ext
              · exact hom_eq_apply e₁.hom_inv_id a
              · exact hom_eq_apply e₂.hom_inv_id b
            inv_hom_id := by
              apply ModuleCat.hom_ext; apply LinearMap.ext; intro ⟨a, b⟩
              apply Prod.ext
              · exact hom_eq_apply e₁.inv_hom_id a
              · exact hom_eq_apply e₂.inv_hom_id b }
        exact ⟨r₁ + r₂, F, hF, ⟨e ≪≫ e12 ≪≫ eprod⟩⟩

lemma exists_indecomp_proj_decomp (K : Type u) [Field K] [Algebra K A] [FiniteDimensional K A]
    (Q : ModuleCat.{u} A) [Module.Finite A Q] [Projective Q] :
    ∃ (r : ℕ) (F : Fin r → ModuleCat.{u} A),
      (∀ j, Module.Finite A (F j) ∧ Projective (F j) ∧ IsIndecomposable (F j)) ∧
        Nonempty (Q ≅ piObj F) := by
  rcases exists_indecomp_decomp K Q with ⟨r, F, hF, ⟨e⟩⟩
  refine ⟨r, F, fun j => ⟨(hF j).1, ?_, (hF j).2⟩, ⟨e⟩⟩
  have : Projective (piObj F) := Projective.of_iso e inferInstance
  exact projective_of_retract (piSingle F j) (piProj F j) (by ext x; simp [piSingle, piProj])

/-- Every non-isomorphism between finite-dimensional indecomposable projectives maps into
`J • ⊤`, where `J = Ideal.jacobson (⊥ : Ideal A)`. -/
lemma non_iso_indecomp_proj_mem_jacobson (K : Type u) [Field K] [Algebra K A] [FiniteDimensional K A]
    {P Q : ModuleCat.{u} A}
    [Module.Finite A P] [Projective P] (hP : IsIndecomposable P)
    [Module.Finite A Q] [Projective Q] (hQ : IsIndecomposable Q)
    (h : P ⟶ Q) (hni : ¬ IsIso h) :
    ∀ x : P, h.hom x ∈ (Ideal.jacobson (⊥ : Ideal A)) • (⊤ : Submodule A Q) := by
  have hnsurj : ¬ Function.Surjective h.hom := by
    intro hsurj
    have : Epi h := (ModuleCat.epi_iff_surjective h).2 hsurj
    let s : Q ⟶ P := Projective.factorThru (𝟙 Q) h
    have hs : s ≫ h = 𝟙 Q := Projective.factorThru_comp (𝟙 Q) h
    have hse := shortExact_of_epi h
    have : IsSplitEpi h := ⟨⟨s, hs⟩⟩
    rcases (shortExact_split_iff hse).2 inferInstance with ⟨⟨r, hr⟩⟩
    rcases iso_prodObj_of_split hse r hr with ⟨e⟩
    rcases hP.2 _ _ ⟨e⟩ with hker0 | hQ0
    · have hinj : Function.Injective h.hom := by
        intro x y hxy
        have h0 : x - y ∈ LinearMap.ker h.hom := by change h.hom (x - y) = 0; rw [map_sub, hxy, sub_self]
        have hsub : (⟨x - y, h0⟩ : LinearMap.ker h.hom) = 0 := Subsingleton.elim _ _
        exact sub_eq_zero.1 (congrArg Subtype.val hsub)
      have : Mono h := (ModuleCat.mono_iff_injective h).2 hinj
      exact hni (isIso_of_mono_of_epi h)
    · rcases hQ.1 with ⟨a, b, hab⟩
      exact hab (Subsingleton.elim a b)
  have hprop : LinearMap.range h.hom ≠ ⊤ := fun htop => hnsurj (LinearMap.range_eq_top.1 htop)
  have hsup_prop : ∀ N₁ N₂ : Submodule A Q, N₁ ≠ ⊤ → N₂ ≠ ⊤ → N₁ ⊔ N₂ ≠ ⊤ := by
    intro N₁ N₂ h1 h2 htop
    let p : prodObj (ModuleCat.of A N₁) (ModuleCat.of A N₂) ⟶ Q :=
      ModuleCat.ofHom (N₁.subtype.coprod N₂.subtype)
    have hp_surj : Function.Surjective p.hom := by
      intro q
      have hq : q ∈ N₁ ⊔ N₂ := by rw [htop]; trivial
      rcases Submodule.mem_sup.1 hq with ⟨x, hx, y, hy, hxy⟩
      exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), hxy⟩
    have : Epi p := (ModuleCat.epi_iff_surjective p).2 hp_surj
    let s : Q ⟶ prodObj (ModuleCat.of A N₁) (ModuleCat.of A N₂) := Projective.factorThru (𝟙 Q) p
    have hs : s ≫ p = 𝟙 Q := Projective.factorThru_comp (𝟙 Q) p
    let f₁ : Q ⟶ Q := s ≫ prodFst _ _ ≫ ModuleCat.ofHom N₁.subtype
    let f₂ : Q ⟶ Q := s ≫ prodSnd _ _ ≫ ModuleCat.ofHom N₂.subtype
    have hsum : f₁ + f₂ = 𝟙 Q := by
      ext q; exact hom_eq_apply hs q
    rcases indecomp_end_local K hQ hsum with h1iso | h2iso
    · apply h1; rw [eq_top_iff]; intro q _
      have hsurj1 : Function.Surjective f₁.hom := (ModuleCat.epi_iff_surjective f₁).1 inferInstance
      rcases hsurj1 q with ⟨z, rfl⟩
      exact ((s.hom z).1).2
    · apply h2; rw [eq_top_iff]; intro q _
      have hsurj2 : Function.Surjective f₂.hom := (ModuleCat.epi_iff_surjective f₂).1 inferInstance
      rcases hsurj2 q with ⟨z, rfl⟩
      exact ((s.hom z).2).2
  have : @FiniteDimensional K Q _ _ (kMod K Q) := finiteDimensionalK_of_moduleFinite K Q
  letI : Module K Q := kMod K Q
  have : IsScalarTower K A Q := kMod_scalarTower K Q
  have hex_max : ∃ Nmax : Submodule A Q, Nmax ≠ ⊤ ∧ ∀ N : Submodule A Q, N ≠ ⊤ → N ≤ Nmax := by
    let S : Set ℕ := {d | ∃ N : Submodule A Q, N ≠ ⊤ ∧ Module.finrank K (N.restrictScalars K) = d}
    have hSne : S.Nonempty := ⟨0, ⊥, fun hbot => by
      rcases hQ.1 with ⟨a, b, hab⟩
      have ha : a ∈ (⊥ : Submodule A Q) := by rw [hbot]; trivial
      have hb : b ∈ (⊥ : Submodule A Q) := by rw [hbot]; trivial
      exact hab (ha.trans hb.symm), finrank_bot K Q⟩
    have hSbdd : BddAbove S := ⟨Module.finrank K Q, by
      rintro d ⟨N, _, rfl⟩; exact Submodule.finrank_le (N.restrictScalars K)⟩
    let dmax := sSup S
    have hdmax : dmax ∈ S := Nat.sSup_mem hSne hSbdd
    rcases hdmax with ⟨Nmax, hNmax_ne, hNmax_dim⟩
    refine ⟨Nmax, hNmax_ne, fun N hN => ?_⟩
    have hsup_ne : Nmax ⊔ N ≠ ⊤ := hsup_prop Nmax N hNmax_ne hN
    have hle_dim : Module.finrank K ((Nmax ⊔ N).restrictScalars K) ≤ dmax :=
      le_csSup hSbdd ⟨Nmax ⊔ N, hsup_ne, rfl⟩
    have heq_k : Nmax.restrictScalars K = (Nmax ⊔ N).restrictScalars K :=
      Submodule.eq_of_le_of_finrank_eq (fun x hx => Submodule.mem_sup_left hx)
        (le_antisymm (Submodule.finrank_mono (fun x hx => Submodule.mem_sup_left hx)) (by omega))
    intro x hx
    have : x ∈ (Nmax ⊔ N).restrictScalars K := Submodule.mem_sup_right hx
    rw [← heq_k] at this
    exact this
  rcases hex_max with ⟨Nmax, hNmax_ne, hNmax_top⟩
  have hex_q0 : ∃ q₀ : Q, q₀ ∉ Nmax := by
    by_contra hall; push Not at hall
    exact hNmax_ne (eq_top_iff.2 fun x _ => hall x)
  rcases hex_q0 with ⟨q₀, hq₀⟩
  let ev : ModuleCat.of A A ⟶ Q := ModuleCat.ofHom
    { toFun := fun a => a • q₀
      map_add' := fun a b => add_smul a b q₀
      map_smul' := fun a b => mul_smul a b q₀ }
  have hev_surj : Function.Surjective ev.hom := by
    by_contra hns
    have hne : LinearMap.range ev.hom ≠ ⊤ := fun ht => hns (LinearMap.range_eq_top.1 ht)
    have hle := hNmax_top _ hne
    exact hq₀ (hle ⟨1, one_smul A q₀⟩)
  have : Epi ev := (ModuleCat.epi_iff_surjective ev).2 hev_surj
  let sec : Q ⟶ ModuleCat.of A A := Projective.factorThru (𝟙 Q) ev
  have hsec : sec ≫ ev = 𝟙 Q := Projective.factorThru_comp (𝟙 Q) ev
  have hsec_jac : ∀ x ∈ Nmax, sec.hom x ∈ Ideal.jacobson (⊥ : Ideal A) := by
    intro x hx
    rw [Ideal.jacobson, Submodule.mem_sInf]
    rintro I ⟨_, hImax⟩
    let preI : Submodule A Q := I.comap sec.hom
    by_cases hpre : preI = ⊤
    · have : x ∈ preI := by rw [hpre]; trivial
      exact this
    · have hle : preI ≤ Nmax := hNmax_top preI hpre
      have hmax_pre : ∀ L : Submodule A Q, preI < L → L = ⊤ := by
        intro L hL
        have hI_lt : I < I ⊔ L.map sec.hom := by
          refine lt_of_le_of_ne le_sup_left fun heq => ?_
          rcases SetLike.exists_of_lt hL with ⟨y, hyL, hypre⟩
          have : sec.hom y ∈ I := by
            rw [heq]; exact Submodule.mem_sup_right ⟨y, hyL, rfl⟩
          exact hypre this
        rw [eq_top_iff]
        intro q _
        have hsq : sec.hom q ∈ I ⊔ L.map sec.hom := by rw [hImax.1.2 _ hI_lt]; trivial
        rcases Submodule.mem_sup.1 hsq with ⟨u, huI, _, ⟨w, hwL, rfl⟩, huw⟩
        have hev_sec : ∀ z : Q, ev.hom (sec.hom z) = z := fun z => hom_eq_apply hsec z
        have hq_eq : q = ev.hom u + w := by
          have h1 := congrArg ev.hom huw
          rw [map_add, hev_sec, hev_sec] at h1
          exact h1.symm
        have hu_mem : ev.hom u ∈ preI := by
          change sec.hom (ev.hom u) ∈ I
          have : sec.hom (ev.hom u) = sec.hom q - sec.hom w := by
            rw [← map_sub]; congr 1; rw [hq_eq]; abel
          rw [this, ← huw, add_sub_cancel_right]
          exact huI
        rw [hq_eq]
        exact Submodule.add_mem L (hL.le hu_mem) hwL
      have hpre_eq : preI = Nmax := by
        by_contra hne
        exact hNmax_ne (hmax_pre Nmax (lt_of_le_of_ne hle hne))
      rw [← hpre_eq] at hx
      exact hx
  intro x
  have hmem : h.hom x ∈ Nmax := hNmax_top _ hprop ⟨x, rfl⟩
  have hjac : sec.hom (h.hom x) ∈ Ideal.jacobson (⊥ : Ideal A) := hsec_jac _ hmem
  have heq : h.hom x = sec.hom (h.hom x) • q₀ := (hom_eq_apply hsec (h.hom x)).symm
  rw [heq]
  exact Submodule.smul_mem_smul hjac trivial

/-- Any `A`-linear map sending `P` into `J • ⊤` sends `(J ^ k) • ⊤` into `(J ^ (k + 1)) • ⊤`. -/
lemma map_jacobson_pow_smul {P Q : ModuleCat.{u} A} (h : P ⟶ Q) (J : Ideal A)
    (h1 : ∀ x : P, h.hom x ∈ J • (⊤ : Submodule A Q)) (k : ℕ) :
    ∀ x : P, x ∈ (J ^ k) • (⊤ : Submodule A P) → h.hom x ∈ (J ^ (k + 1)) • (⊤ : Submodule A Q) := by
  intro x hx
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro a ha y _
    rw [map_smul]
    have hy : h.hom y ∈ J • (⊤ : Submodule A Q) := h1 y
    refine Submodule.smul_induction_on hy ?_ ?_
    · intro b hb z _
      rw [← mul_smul]
      have hab : a * b ∈ J ^ (k + 1) := by rw [Submodule.pow_succ]; exact Ideal.mul_mem_mul ha hb
      exact Submodule.smul_mem_smul hab trivial
    · intro u v hu hv; rw [smul_add]; exact Submodule.add_mem _ hu hv
  · intro u v hu hv; rw [map_add]; exact Submodule.add_mem _ hu hv

/-! ## Section 4: Minimal Projective Covers -/

/-- Every finitely generated `A`-module has a minimal projective cover: a finite projective `P`
mapping onto `M` such that no nonzero direct summand of `P` lies in `ker p`. -/
lemma exists_min_proj_cover (K : Type u) [Field K] [Algebra K A] [FiniteDimensional K A]
    (M : ModuleCat.{u} A) [Module.Finite A M] :
    ∃ (P : ModuleCat.{u} A) (p : P ⟶ M),
      Module.Finite A P ∧ Projective P ∧ Epi p ∧
        ∀ (Q : ModuleCat.{u} A) (i : Q ⟶ P) (r : P ⟶ Q),
          i ≫ r = 𝟙 Q → i ≫ p = 0 → Subsingleton Q := by
  let S : Set ℕ := {d | ∃ (P : ModuleCat.{u} A) (p : P ⟶ M),
    Module.Finite A P ∧ Projective P ∧ Epi p ∧ finrankK K P = d}
  have hSne : S.Nonempty := by
    rcases exists_finite_free_surj M with ⟨r, p, hp⟩
    exact ⟨finrankK K (ModuleCat.of A (Fin r → A)), ModuleCat.of A (Fin r → A), p,
      inferInstance, projective_fin_free r, hp, rfl⟩
  let dmin := Nat.find hSne
  rcases Nat.find_spec hSne with ⟨P, p, hPfin, hPproj, hPepi, hPdim⟩
  refine ⟨P, p, hPfin, hPproj, hPepi, fun Q i r hir hip => ?_⟩
  have : IsSplitMono i := ⟨⟨r, hir⟩⟩
  have : IsSplitEpi r := ⟨⟨i, hir⟩⟩
  have hse_r := shortExact_of_epi r
  rcases (shortExact_split_iff hse_r).2 inferInstance with ⟨⟨t, ht⟩⟩
  let K' : ModuleCat.{u} A := ModuleCat.of A (LinearMap.ker r.hom)
  let j : K' ⟶ P := ModuleCat.ofHom (LinearMap.ker r.hom).subtype
  have : Module.Finite A K' := moduleFinite_of_mono K j
  have : Projective K' := projective_of_retract j t ht
  have hjp_epi : Epi (j ≫ p) := by
    rw [ModuleCat.epi_iff_surjective]
    intro m
    rcases (ModuleCat.epi_iff_surjective p).1 hPepi m with ⟨x, rfl⟩
    have hx : x - i.hom (r.hom x) ∈ LinearMap.ker r.hom := by
      change r.hom (x - i.hom (r.hom x)) = 0
      rw [map_sub, show r.hom (i.hom (r.hom x)) = r.hom x from hom_eq_apply hir (r.hom x), sub_self]
    refine ⟨⟨x - i.hom (r.hom x), hx⟩, ?_⟩
    change p.hom (x - i.hom (r.hom x)) = p.hom x
    rw [map_sub, show p.hom (i.hom (r.hom x)) = 0 from hom_eq_apply hip (r.hom x), sub_zero]
  have hmin_le : dmin ≤ finrankK K K' := Nat.find_min' hSne ⟨K', j ≫ p, inferInstance, inferInstance, hjp_epi, rfl⟩
  have hsum : finrankK K P = finrankK K K' + finrankK K Q := finrankK_shortExact K hse_r
  have hQ0 : finrankK K Q = 0 := by omega
  have : Module.Finite A Q := moduleFinite_of_epi K r
  exact (finrankK_eq_zero_iff K Q).1 hQ0

end FittingAndRadical

/-! ## Section 5: `K`-Duality in Universe `u`, Injectivity of `D(A_A)`, and Essential Injective Hulls -/

section DualityAndInjectiveHulls

variable {A : Type u} [Ring A]

/-- Clean `K`-dual structure for left `A`-modules (avoids `Module K` instance diamonds). -/
structure KDual (K : Type u) [Field K] [Algebra K A] (M : ModuleCat.{u} A) : Type u where
  toFun : M → K
  map_add' : ∀ x y, toFun (x + y) = toFun x + toFun y
  map_smul' : ∀ (c : K) (x : M), toFun (algebraMap K A c • x) = c * toFun x

namespace KDual

variable {K : Type u} [Field K] [Algebra K A] {M : ModuleCat.{u} A}

lemma ext {φ ψ : KDual K M} (h : ∀ x, φ.toFun x = ψ.toFun x) : φ = ψ := by
  cases φ; cases ψ; congr; exact funext h

lemma map_zero (φ : KDual K M) : φ.toFun 0 = 0 := by
  have h := φ.map_smul' 0 0
  rw [_root_.map_zero, zero_smul, zero_mul] at h
  exact h

instance : AddCommGroup (KDual K M) where
  add φ ψ := ⟨fun x => φ.toFun x + ψ.toFun x,
    fun x y => by rw [φ.map_add', ψ.map_add']; ring,
    fun c x => by rw [φ.map_smul', ψ.map_smul', mul_add]⟩
  zero := ⟨fun _ => 0, fun _ _ => by simp, fun _ _ => by simp⟩
  neg φ := ⟨fun x => -φ.toFun x,
    fun x y => by rw [φ.map_add', neg_add],
    fun c x => by rw [φ.map_smul', mul_neg]⟩
  add_assoc a b c := ext fun x => add_assoc _ _ _
  zero_add a := ext fun x => zero_add _
  add_zero a := ext fun x => add_zero _
  nsmul n φ := ⟨fun x => (n : K) * φ.toFun x,
    fun x y => by rw [φ.map_add', mul_add],
    fun c x => by rw [φ.map_smul']; ring⟩
  nsmul_zero φ := ext fun x => by change ((0 : ℕ) : K) * φ.toFun x = 0; simp
  nsmul_succ n φ := ext fun x => by
    change ((n + 1 : ℕ) : K) * φ.toFun x = (n : K) * φ.toFun x + φ.toFun x; push_cast; ring
  zsmul z φ := ⟨fun x => (z : K) * φ.toFun x,
    fun x y => by rw [φ.map_add', mul_add],
    fun c x => by rw [φ.map_smul']; ring⟩
  zsmul_zero' φ := ext fun x => by change ((0 : ℤ) : K) * φ.toFun x = 0; simp
  zsmul_succ' n φ := ext fun x => by
    change ((Int.ofNat n.succ : ℤ) : K) * φ.toFun x = ((Int.ofNat n : ℤ) : K) * φ.toFun x + φ.toFun x
    simp only [Int.ofNat_eq_natCast]; push_cast; ring
  zsmul_neg' n φ := ext fun x => by
    change ((Int.negSucc n : ℤ) : K) * φ.toFun x = -(((Int.ofNat n.succ : ℤ) : K) * φ.toFun x)
    simp only [Int.ofNat_eq_natCast]; push_cast; ring
  neg_add_cancel a := ext fun x => neg_add_cancel _
  add_comm a b := ext fun x => add_comm _ _

instance : Module Aᵐᵒᵖ (KDual K M) where
  smul a φ := ⟨fun m => φ.toFun (a.unop • m),
    fun x y => by rw [smul_add, φ.map_add'],
    fun c x => by
      rw [← mul_smul, ← Algebra.commutes, mul_smul, φ.map_smul']⟩
  one_smul φ := ext fun m => by change φ.toFun ((1 : A) • m) = _; rw [one_smul]
  mul_smul a b φ := ext fun m => by
    change φ.toFun ((b.unop * a.unop) • m) = φ.toFun (b.unop • (a.unop • m)); rw [mul_smul]
  smul_zero _ := ext fun _ => rfl
  smul_add _ _ _ := ext fun _ => rfl
  add_smul a b φ := ext fun m => by
    change φ.toFun ((a.unop + b.unop) • m) = _; rw [add_smul, φ.map_add']; rfl
  zero_smul φ := ext fun m => by
    change φ.toFun ((0 : A) • m) = 0; rw [zero_smul, φ.map_zero]

end KDual

/-- `K`-dual functor on objects `ModuleCat.{u} A → ModuleCat.{u} Aᵐᵒᵖ`. -/
abbrev kDual (K : Type u) [Field K] [Algebra K A] (M : ModuleCat.{u} A) : ModuleCat.{u} Aᵐᵒᵖ :=
  ModuleCat.of Aᵐᵒᵖ (KDual K M)

/-- `K`-dual on morphisms `M ⟶ N` → `kDual N ⟶ kDual M`. -/
def kDualMap (K : Type u) [Field K] [Algebra K A] {M N : ModuleCat.{u} A} (f : M ⟶ N) :
    kDual K N ⟶ kDual K M :=
  ModuleCat.ofHom
    { toFun := fun φ => ⟨fun m => φ.toFun (f.hom m),
        fun x y => by rw [map_add, φ.map_add'],
        fun c x => by rw [map_smul, φ.map_smul']⟩
      map_add' := fun _ _ => KDual.ext fun _ => rfl
      map_smul' := fun a φ => KDual.ext fun m => by
        change φ.toFun (a.unop • f.hom m) = φ.toFun (f.hom (a.unop • m))
        rw [map_smul] }

/-- Clean `K`-dual structure for right `A`-modules (`ModuleCat.{u} Aᵐᵒᵖ`). -/
structure KDualOp (K : Type u) [Field K] [Algebra K A] (N : ModuleCat.{u} Aᵐᵒᵖ) : Type u where
  toFun : N → K
  map_add' : ∀ x y, toFun (x + y) = toFun x + toFun y
  map_smul' : ∀ (c : K) (x : N), toFun (MulOpposite.op (algebraMap K A c) • x) = c * toFun x

namespace KDualOp

variable {K : Type u} [Field K] [Algebra K A] {N : ModuleCat.{u} Aᵐᵒᵖ}

lemma ext {φ ψ : KDualOp K N} (h : ∀ x, φ.toFun x = ψ.toFun x) : φ = ψ := by
  cases φ; cases ψ; congr; exact funext h

lemma map_zero (φ : KDualOp K N) : φ.toFun 0 = 0 := by
  have h := φ.map_smul' 0 0
  rw [_root_.map_zero, MulOpposite.op_zero, zero_smul, zero_mul] at h
  exact h

instance : AddCommGroup (KDualOp K N) where
  add φ ψ := ⟨fun x => φ.toFun x + ψ.toFun x,
    fun x y => by rw [φ.map_add', ψ.map_add']; ring,
    fun c x => by rw [φ.map_smul', ψ.map_smul', mul_add]⟩
  zero := ⟨fun _ => 0, fun _ _ => by simp, fun _ _ => by simp⟩
  neg φ := ⟨fun x => -φ.toFun x,
    fun x y => by rw [φ.map_add', neg_add],
    fun c x => by rw [φ.map_smul', mul_neg]⟩
  add_assoc a b c := ext fun x => add_assoc _ _ _
  zero_add a := ext fun x => zero_add _
  add_zero a := ext fun x => add_zero _
  nsmul n φ := ⟨fun x => (n : K) * φ.toFun x,
    fun x y => by rw [φ.map_add', mul_add],
    fun c x => by rw [φ.map_smul']; ring⟩
  nsmul_zero φ := ext fun x => by change ((0 : ℕ) : K) * φ.toFun x = 0; simp
  nsmul_succ n φ := ext fun x => by
    change ((n + 1 : ℕ) : K) * φ.toFun x = (n : K) * φ.toFun x + φ.toFun x; push_cast; ring
  zsmul z φ := ⟨fun x => (z : K) * φ.toFun x,
    fun x y => by rw [φ.map_add', mul_add],
    fun c x => by rw [φ.map_smul']; ring⟩
  zsmul_zero' φ := ext fun x => by change ((0 : ℤ) : K) * φ.toFun x = 0; simp
  zsmul_succ' n φ := ext fun x => by
    change ((Int.ofNat n.succ : ℤ) : K) * φ.toFun x = ((Int.ofNat n : ℤ) : K) * φ.toFun x + φ.toFun x
    simp only [Int.ofNat_eq_natCast]; push_cast; ring
  zsmul_neg' n φ := ext fun x => by
    change ((Int.negSucc n : ℤ) : K) * φ.toFun x = -(((Int.ofNat n.succ : ℤ) : K) * φ.toFun x)
    simp only [Int.ofNat_eq_natCast]; push_cast; ring
  neg_add_cancel a := ext fun x => neg_add_cancel _
  add_comm a b := ext fun x => add_comm _ _

instance : Module A (KDualOp K N) where
  smul a φ := ⟨fun n => φ.toFun (MulOpposite.op a • n),
    fun x y => by rw [smul_add, φ.map_add'],
    fun c x => by
      rw [← mul_smul]
      have hcomm : MulOpposite.op a * MulOpposite.op (algebraMap K A c) =
          MulOpposite.op (algebraMap K A c) * MulOpposite.op a := by
        rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, Algebra.commutes]
      rw [hcomm, mul_smul, φ.map_smul']⟩
  one_smul φ := ext fun n => by change φ.toFun ((1 : Aᵐᵒᵖ) • n) = _; rw [one_smul]
  mul_smul a b φ := ext fun n => by
    change φ.toFun ((MulOpposite.op b * MulOpposite.op a) • n) = _; rw [mul_smul]; rfl
  smul_zero _ := ext fun _ => rfl
  smul_add _ _ _ := ext fun _ => rfl
  add_smul a b φ := ext fun n => by
    change φ.toFun ((MulOpposite.op a + MulOpposite.op b) • n) = _; rw [add_smul, φ.map_add']; rfl
  zero_smul φ := ext fun n => by
    change φ.toFun ((0 : Aᵐᵒᵖ) • n) = 0; rw [zero_smul, φ.map_zero]

end KDualOp

/-- `K`-dual functor on objects `ModuleCat.{u} Aᵐᵒᵖ → ModuleCat.{u} A`. -/
abbrev kDualOp (K : Type u) [Field K] [Algebra K A] (N : ModuleCat.{u} Aᵐᵒᵖ) : ModuleCat.{u} A :=
  ModuleCat.of A (KDualOp K N)

/-- `K`-dual on morphisms in `ModuleCat.{u} Aᵐᵒᵖ`. -/
def kDualOpMap (K : Type u) [Field K] [Algebra K A] {M N : ModuleCat.{u} Aᵐᵒᵖ} (f : M ⟶ N) :
    kDualOp K N ⟶ kDualOp K M :=
  ModuleCat.ofHom
    { toFun := fun φ => ⟨fun m => φ.toFun (f.hom m),
        fun x y => by rw [map_add, φ.map_add'],
        fun c x => by rw [map_smul, φ.map_smul']⟩
      map_add' := fun _ _ => KDualOp.ext fun _ => rfl
      map_smul' := fun a φ => KDualOp.ext fun m => by
        change φ.toFun (MulOpposite.op a • f.hom m) = φ.toFun (f.hom (MulOpposite.op a • m))
        rw [map_smul] }

/-- `K`-linear equivalence `kDual K M ≃ₗ[K] (M →ₗ[K] K)` (for `kMod`). -/
def kDualEquivLinearMap (K : Type u) [Field K] [Algebra K A] (M : ModuleCat.{u} A) :
    letI : Module K M := kMod K M
    letI : Module K (kDual K M) := kMod K (A := Aᵐᵒᵖ) (kDual K M)
    kDual K M ≃ₗ[K] (M →ₗ[K] K) := by
  letI : Module K M := kMod K M
  letI : Module K (kDual K M) := kMod K (A := Aᵐᵒᵖ) (kDual K M)
  exact
    { toFun := fun φ => ⟨⟨φ.toFun, φ.map_add'⟩, φ.map_smul'⟩
      invFun := fun f => ⟨f.toFun, f.map_add', f.map_smul'⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun c φ => by
        ext m
        change φ.toFun (algebraMap K A c • m) = c * φ.toFun m
        exact φ.map_smul' c m }

/-- `K`-linear equivalence `kDualOp K N ≃ₗ[K] (N →ₗ[K] K)` (for `kMod`). -/
def kDualOpEquivLinearMap (K : Type u) [Field K] [Algebra K A] (N : ModuleCat.{u} Aᵐᵒᵖ) :
    letI : Module K N := kMod K (A := Aᵐᵒᵖ) N
    letI : Module K (kDualOp K N) := kMod K (kDualOp K N)
    kDualOp K N ≃ₗ[K] (N →ₗ[K] K) := by
  letI : Module K N := kMod K (A := Aᵐᵒᵖ) N
  letI : Module K (kDualOp K N) := kMod K (kDualOp K N)
  exact
    { toFun := fun φ => ⟨⟨φ.toFun, φ.map_add'⟩, φ.map_smul'⟩
      invFun := fun f => ⟨f.toFun, f.map_add', f.map_smul'⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun c φ => by
        ext n
        change φ.toFun (MulOpposite.op (algebraMap K A c) • n) = c * φ.toFun n
        exact φ.map_smul' c n }

lemma kDual_finite (K : Type u) [Field K] [Algebra K A] [FiniteDimensional K A]
    (M : ModuleCat.{u} A) [Module.Finite A M] :
    Module.Finite Aᵐᵒᵖ (kDual K M) := by
  have : @FiniteDimensional K M _ _ (kMod K M) := finiteDimensionalK_of_moduleFinite K M
  letI : Module K M := kMod K M
  letI : Module K (kDual K M) := kMod K (A := Aᵐᵒᵖ) (kDual K M)
  have hfin : FiniteDimensional K (kDual K M) :=
    Module.Finite.equiv (kDualEquivLinearMap K M).symm
  exact moduleFinite_of_finiteDimensionalK K (A := Aᵐᵒᵖ) (kDual K M) hfin

lemma kDualOp_finite (K : Type u) [Field K] [Algebra K A] [FiniteDimensional K A]
    (N : ModuleCat.{u} Aᵐᵒᵖ) [Module.Finite Aᵐᵒᵖ N] :
    Module.Finite A (kDualOp K N) := by
  have : @FiniteDimensional K N _ _ (kMod K (A := Aᵐᵒᵖ) N) :=
    finiteDimensionalK_of_moduleFinite K (A := Aᵐᵒᵖ) N
  letI : Module K N := kMod K (A := Aᵐᵒᵖ) N
  letI : Module K (kDualOp K N) := kMod K (kDualOp K N)
  have hfin : FiniteDimensional K (kDualOp K N) :=
    Module.Finite.equiv (kDualOpEquivLinearMap K N).symm
  exact moduleFinite_of_finiteDimensionalK K (kDualOp K N) hfin

lemma finrankK_kDual (K : Type u) [Field K] [Algebra K A] [FiniteDimensional K A]
    (M : ModuleCat.{u} A) [Module.Finite A M] :
    finrankK K (A := Aᵐᵒᵖ) (kDual K M) = finrankK K M := by
  have : @FiniteDimensional K M _ _ (kMod K M) := finiteDimensionalK_of_moduleFinite K M
  letI : Module K M := kMod K M
  letI : Module K (kDual K M) := kMod K (A := Aᵐᵒᵖ) (kDual K M)
  change Module.finrank K (kDual K M) = Module.finrank K M
  rw [(kDualEquivLinearMap K M).finrank_eq]
  exact Subspace.dual_finrank_eq

lemma finrankK_kDualOp (K : Type u) [Field K] [Algebra K A] [FiniteDimensional K A]
    (N : ModuleCat.{u} Aᵐᵒᵖ) [Module.Finite Aᵐᵒᵖ N] :
    finrankK K (kDualOp K N) = finrankK K (A := Aᵐᵒᵖ) N := by
  have : @FiniteDimensional K N _ _ (kMod K (A := Aᵐᵒᵖ) N) :=
    finiteDimensionalK_of_moduleFinite K (A := Aᵐᵒᵖ) N
  letI : Module K N := kMod K (A := Aᵐᵒᵖ) N
  letI : Module K (kDualOp K N) := kMod K (kDualOp K N)
  change Module.finrank K (kDualOp K N) = Module.finrank K N
  rw [(kDualOpEquivLinearMap K N).finrank_eq]
  exact Subspace.dual_finrank_eq

lemma kDualOpMap_mono_of_epi (K : Type u) [Field K] [Algebra K A]
    {M N : ModuleCat.{u} Aᵐᵒᵖ} (p : M ⟶ N) [Epi p] :
    Mono (kDualOpMap K p) := by
  rw [ModuleCat.mono_iff_injective]
  intro φ ψ h
  apply KDualOp.ext
  intro n
  rcases (ModuleCat.epi_iff_surjective p).1 inferInstance n with ⟨m, rfl⟩
  exact congrArg (fun f : KDualOp K M => f.toFun m) h

lemma kDualMap_mono_of_epi (K : Type u) [Field K] [Algebra K A]
    {M N : ModuleCat.{u} A} (p : M ⟶ N) [Epi p] :
    Mono (kDualMap K p) := by
  rw [ModuleCat.mono_iff_injective]
  intro φ ψ h
  apply KDual.ext
  intro n
  rcases (ModuleCat.epi_iff_surjective p).1 inferInstance n with ⟨m, rfl⟩
  exact congrArg (fun f : KDual K M => f.toFun m) h

/-- Canonical double-dual evaluation morphism `M ⟶ kDualOp (kDual M)`. -/
def kDualEval (K : Type u) [Field K] [Algebra K A] (M : ModuleCat.{u} A) :
    M ⟶ kDualOp K (kDual K M) :=
  ModuleCat.ofHom
    { toFun := fun m => ⟨fun φ => φ.toFun m,
        fun _ _ => rfl,
        fun c φ => φ.map_smul' c m⟩
      map_add' := fun x y => KDualOp.ext fun φ => φ.map_add' x y
      map_smul' := fun _ _ => KDualOp.ext fun _ => rfl }

lemma kDualEval_mono (K : Type u) [Field K] [Algebra K A] (M : ModuleCat.{u} A) :
    Mono (kDualEval K M) := by
  rw [ModuleCat.mono_iff_injective]
  intro x y h
  letI : Module K M := kMod K M
  by_contra hxy
  have hsub : x - y ≠ 0 := sub_ne_zero.2 hxy
  let e := LinearEquiv.toSpanNonzeroSingleton K M (x - y) hsub
  rcases LinearMap.exists_extend
      (LinearMap.toSpanSingleton K K (1 : K) ∘ₗ e.symm.toLinearMap) with ⟨φ, hφ⟩
  let φd : KDual K M := ⟨φ.toFun, φ.map_add', φ.map_smul'⟩
  have h1 : φ (x - y) = 1 := by
    have he := congrArg (fun f => f (e 1)) hφ
    change φ (e 1).1 = (LinearMap.toSpanSingleton K K (1 : K)) (e.symm (e 1)) at he
    rw [e.symm_apply_apply] at he
    have he1 : (e 1).1 = x - y := by simp [e]
    rw [he1] at he
    simpa using he
  have h0 : φ x = φ y := congrArg (fun f : KDualOp K (kDual K M) => f.toFun φd) h
  rw [map_sub, h0, sub_self] at h1
  exact zero_ne_one h1

lemma kDualEval_isIso (K : Type u) [Field K] [Algebra K A] [FiniteDimensional K A]
    (M : ModuleCat.{u} A) [Module.Finite A M] :
    IsIso (kDualEval K M) := by
  have : Mono (kDualEval K M) := kDualEval_mono K M
  have : Module.Finite Aᵐᵒᵖ (kDual K M) := kDual_finite K M
  have : Module.Finite A (kDualOp K (kDual K M)) := kDualOp_finite K (kDual K M)
  have hdim : finrankK K (kDualOp K (kDual K M)) = finrankK K M := by
    rw [finrankK_kDualOp K, finrankK_kDual K]
  exact isIso_of_mono_of_finrankK_ge K (kDualEval K M) hdim.le

/-- The `K`-dual `D(A_A) = kDualOp (Aᵐᵒᵖ)` is an injective left `A`-module (for ALL `X ↪ Y`). -/
lemma injective_kDualOp_reg (K : Type u) [Field K] [Algebra K A] :
    Injective (kDualOp K (ModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ)) := by
  refine ⟨fun {X Y} f g hg => ?_⟩
  letI : Module K X := kMod K X
  letI : Module K Y := kMod K Y
  have hginj : Function.Injective (homToKLinear K g) := (ModuleCat.mono_iff_injective g).1 hg
  let l0_sub : LinearMap.range (homToKLinear K g) →ₗ[K] K :=
    { toFun := fun y => (f.hom ((LinearEquiv.ofInjective (homToKLinear K g) hginj).symm y)).toFun (1 : Aᵐᵒᵖ)
      map_add' := fun y₁ y₂ => by rw [map_add, map_add]; rfl
      map_smul' := fun c y => by
        rw [map_smul]
        change (f.hom (algebraMap K A c • _)).toFun (1 : Aᵐᵒᵖ) = c * _
        rw [map_smul]
        exact (f.hom _).map_smul' c (1 : Aᵐᵒᵖ) }
  rcases LinearMap.exists_extend l0_sub with ⟨l, hl⟩
  let ext_lin : Y →ₗ[A] kDualOp K (ModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ) :=
    { toFun := fun y =>
        ⟨fun a => l (a.unop • y),
         fun a b => by change l ((a.unop + b.unop) • y) = _; rw [add_smul, map_add],
         fun c a => by
           change l ((a.unop * algebraMap K A c) • y) = c * l (a.unop • y)
           rw [← Algebra.commutes, mul_smul]
           exact l.map_smul c (a.unop • y)⟩
      map_add' := fun y₁ y₂ => KDualOp.ext fun a => by
        change l (a.unop • (y₁ + y₂)) = _; rw [smul_add, map_add]; rfl
      map_smul' := fun b y => KDualOp.ext fun a => by
        change l (a.unop • (b • y)) = l ((a.unop * b) • y); rw [mul_smul] }
  refine ⟨ModuleCat.ofHom ext_lin, ?_⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext; intro x; apply KDualOp.ext; intro a
  change l (a.unop • g.hom x) = (f.hom x).toFun a
  have hmem : a.unop • g.hom x = (homToKLinear K g) (a.unop • x) := (map_smul g.hom a.unop x).symm
  have hl_eq : l ((homToKLinear K g) (a.unop • x)) = (f.hom (a.unop • x)).toFun (1 : Aᵐᵒᵖ) := by
    have h1 := congrArg (fun φ => φ ⟨(homToKLinear K g) (a.unop • x), ⟨a.unop • x, rfl⟩⟩) hl
    change l ((homToKLinear K g) (a.unop • x)) =
      (f.hom ((LinearEquiv.ofInjective (homToKLinear K g) hginj).symm
        (LinearEquiv.ofInjective (homToKLinear K g) hginj (a.unop • x)))).toFun (1 : Aᵐᵒᵖ) at h1
    rw [LinearEquiv.symm_apply_apply] at h1
    exact h1
  rw [hmem, hl_eq, map_smul]
  change (f.hom x).toFun (MulOpposite.op a.unop • (1 : Aᵐᵒᵖ)) = (f.hom x).toFun a
  simp

/-- `kDualOp` of a finite free right `A`-module is injective in `ModuleCat.{u} A`. -/
lemma injective_kDualOp_fin_free (K : Type u) [Field K] [Algebra K A] (r : ℕ) :
    Injective (kDualOp K (ModuleCat.of Aᵐᵒᵖ (Fin r → Aᵐᵒᵖ))) := by
  induction r with
  | zero =>
    refine ⟨fun {X Y} f g _ => ⟨0, ?_⟩⟩
    apply ModuleCat.hom_ext
    apply LinearMap.ext; intro x; apply KDualOp.ext; intro a
    have ha : a = 0 := by ext i; exact i.elim0
    rw [ha]; exact ((f.hom x).map_zero).symm
  | succ r ih =>
    have : Injective (kDualOp K (ModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ)) := injective_kDualOp_reg K
    have : Injective (kDualOp K (ModuleCat.of Aᵐᵒᵖ (Fin r → Aᵐᵒᵖ))) := ih
    have : Injective (prodObj (kDualOp K (ModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ))
        (kDualOp K (ModuleCat.of Aᵐᵒᵖ (Fin r → Aᵐᵒᵖ)))) := injective_prodObj
    let iso : kDualOp K (ModuleCat.of Aᵐᵒᵖ (Fin (r + 1) → Aᵐᵒᵖ)) ≅
        prodObj (kDualOp K (ModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ))
          (kDualOp K (ModuleCat.of Aᵐᵒᵖ (Fin r → Aᵐᵒᵖ))) :=
      { hom := ModuleCat.ofHom
          { toFun := fun φ =>
              (⟨fun a => φ.toFun (Fin.cons (α := fun _ => Aᵐᵒᵖ) a 0),
                fun a b => by
                  have : Fin.cons (α := fun _ => Aᵐᵒᵖ) (a + b) (0 : Fin r → Aᵐᵒᵖ) =
                      Fin.cons (α := fun _ => Aᵐᵒᵖ) a 0 + Fin.cons (α := fun _ => Aᵐᵒᵖ) b 0 := by
                    ext i; refine Fin.cases rfl (fun j => by simp) i
                  rw [this, φ.map_add'],
                fun c a => by
                  have : Fin.cons (α := fun _ => Aᵐᵒᵖ) (MulOpposite.op (algebraMap K A c) * a) (0 : Fin r → Aᵐᵒᵖ) =
                      MulOpposite.op (algebraMap K A c) • Fin.cons (α := fun _ => Aᵐᵒᵖ) a 0 := by
                    ext i; refine Fin.cases rfl (fun j => by simp) i
                  change φ.toFun (Fin.cons (α := fun _ => Aᵐᵒᵖ) (MulOpposite.op (algebraMap K A c) * a) 0) = _
                  rw [this, φ.map_smul']⟩,
               ⟨fun v => φ.toFun (Fin.cons (α := fun _ => Aᵐᵒᵖ) 0 v),
                fun u v => by
                  have : Fin.cons (α := fun _ => Aᵐᵒᵖ) (0 : Aᵐᵒᵖ) (u + v) =
                      Fin.cons (α := fun _ => Aᵐᵒᵖ) 0 u + Fin.cons (α := fun _ => Aᵐᵒᵖ) 0 v := by
                    ext i; refine Fin.cases (by simp) (fun j => rfl) i
                  rw [this, φ.map_add'],
                fun c v => by
                  have : Fin.cons (α := fun _ => Aᵐᵒᵖ) (0 : Aᵐᵒᵖ) (MulOpposite.op (algebraMap K A c) • v) =
                      MulOpposite.op (algebraMap K A c) • Fin.cons (α := fun _ => Aᵐᵒᵖ) 0 v := by
                    ext i; refine Fin.cases (by simp) (fun j => rfl) i
                  change φ.toFun (Fin.cons (α := fun _ => Aᵐᵒᵖ) 0 (MulOpposite.op (algebraMap K A c) • v)) = _
                  rw [this, φ.map_smul']⟩)
            map_add' := fun _ _ => rfl
            map_smul' := fun a φ => by
              apply Prod.ext
              · apply KDualOp.ext; intro x
                change φ.toFun (MulOpposite.op a • Fin.cons (α := fun _ => Aᵐᵒᵖ) x 0) =
                  φ.toFun (Fin.cons (α := fun _ => Aᵐᵒᵖ) (MulOpposite.op a * x) 0)
                congr 1; ext i; refine Fin.cases rfl (fun j => by simp) i
              · apply KDualOp.ext; intro v
                change φ.toFun (MulOpposite.op a • Fin.cons (α := fun _ => Aᵐᵒᵖ) 0 v) =
                  φ.toFun (Fin.cons (α := fun _ => Aᵐᵒᵖ) 0 (MulOpposite.op a • v))
                congr 1; ext i; refine Fin.cases (by simp) (fun j => rfl) i }
        inv := ModuleCat.ofHom
          { toFun := fun p =>
              ⟨fun w => p.1.toFun (w 0) + p.2.toFun (fun j => w j.succ),
               fun u v => by
                 rw [Pi.add_apply, p.1.map_add', show (fun j : Fin r => (u + v) j.succ) =
                   (fun j => u j.succ) + (fun j => v j.succ) from rfl, p.2.map_add']; ring,
               fun c w => by
                 change p.1.toFun (MulOpposite.op (algebraMap K A c) • w 0) +
                   p.2.toFun (MulOpposite.op (algebraMap K A c) • fun j => w j.succ) = _
                 rw [p.1.map_smul', p.2.map_smul', mul_add]⟩
            map_add' := fun p q => KDualOp.ext fun w => by
              change (p.1.toFun (w 0) + q.1.toFun (w 0)) +
                (p.2.toFun (fun j => w j.succ) + q.2.toFun (fun j => w j.succ)) =
                (p.1.toFun (w 0) + p.2.toFun (fun j => w j.succ)) +
                (q.1.toFun (w 0) + q.2.toFun (fun j => w j.succ))
              ring
            map_smul' := fun _ _ => KDualOp.ext fun _ => rfl }
        hom_inv_id := by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro φ; apply KDualOp.ext; intro w
          change φ.toFun (Fin.cons (α := fun _ => Aᵐᵒᵖ) (w 0) 0) +
            φ.toFun (Fin.cons (α := fun _ => Aᵐᵒᵖ) 0 (fun j => w j.succ)) = φ.toFun w
          rw [← φ.map_add']; congr 1; ext i; refine Fin.cases (by simp) (fun j => by simp) i
        inv_hom_id := by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro ⟨p₁, p₂⟩
          apply Prod.ext
          · apply KDualOp.ext; intro a; change p₁.toFun a + p₂.toFun 0 = p₁.toFun a; rw [p₂.map_zero, add_zero]
          · apply KDualOp.ext; intro v; change p₁.toFun 0 + p₂.toFun v = p₂.toFun v; rw [p₁.map_zero, zero_add] }
    exact Injective.of_iso iso.symm inferInstance

/-- Every finite-dimensional `A`-module embeds into a finite-dimensional injective module. -/
lemma exists_injective_embedding (K : Type u) [Field K] [Algebra K A] [FiniteDimensional K A]
    (M : ModuleCat.{u} A) [Module.Finite A M] :
    ∃ (J : ModuleCat.{u} A) (f : M ⟶ J), Module.Finite A J ∧ Injective J ∧ Mono f := by
  have : Module.Finite Aᵐᵒᵖ (kDual K M) := kDual_finite K M
  rcases exists_finite_free_surj (kDual K M) with ⟨r, p, hp⟩
  have : Epi p := hp
  have : Mono (kDualOpMap K p) := kDualOpMap_mono_of_epi K p
  have : Mono (kDualEval K M) := kDualEval_mono K M
  refine ⟨kDualOp K (ModuleCat.of Aᵐᵒᵖ (Fin r → Aᵐᵒᵖ)),
    kDualEval K M ≫ kDualOpMap K p,
    kDualOp_finite K _, injective_kDualOp_fin_free K r, mono_comp _ _⟩

/-- Essential monomorphism predicate matching `OMA.S_mo_289656.IsCosyzygy`. -/
def IsEssential {M I : ModuleCat.{u} A} (f : M ⟶ I) : Prop :=
  Mono f ∧ ∀ (T : ModuleCat.{u} A) (k : I ⟶ T), Mono (f ≫ k) → Mono k

lemma isEssential_iff_inter_eq_bot {M I : ModuleCat.{u} A} (f : M ⟶ I) :
    IsEssential f ↔ Mono f ∧ ∀ N : Submodule A I, LinearMap.range f.hom ⊓ N = ⊥ → N = ⊥ := by
  constructor
  · rintro ⟨hmono, hess⟩
    refine ⟨hmono, fun N hN => ?_⟩
    let q : I ⟶ ModuleCat.of A (I ⧸ N) := ModuleCat.ofHom N.mkQ
    have hfq : Mono (f ≫ q) := by
      rw [ModuleCat.mono_iff_injective]
      intro x y hxy
      have hsub : f.hom (x - y) ∈ N := by
        rw [map_sub]
        exact (Submodule.Quotient.mk_eq_zero N).1 (by
          change q.hom (f.hom x - f.hom y) = 0; rw [map_sub, sub_eq_zero]; exact hxy)
      have h0 : f.hom (x - y) ∈ LinearMap.range f.hom ⊓ N := ⟨⟨x - y, rfl⟩, hsub⟩
      rw [hN] at h0
      exact sub_eq_zero.1 ((ModuleCat.mono_iff_injective f).1 hmono (h0.trans (map_zero f.hom).symm))
    have hq_inj : Function.Injective q.hom := (ModuleCat.mono_iff_injective q).1 (hess _ q hfq)
    rw [eq_bot_iff]
    intro x hx
    exact hq_inj ((Submodule.Quotient.mk_eq_zero N).2 hx |>.trans (map_zero q.hom).symm)
  · rintro ⟨hmono, hinter⟩
    refine ⟨hmono, fun T k hfk => ?_⟩
    rw [ModuleCat.mono_iff_injective]
    have hker : LinearMap.ker k.hom = ⊥ := by
      apply hinter (LinearMap.ker k.hom)
      rw [eq_bot_iff]
      rintro y ⟨⟨x, rfl⟩, hk⟩
      have hx0 : x = 0 := (ModuleCat.mono_iff_injective (f ≫ k)).1 hfk (by
        change k.hom (f.hom x) = k.hom (f.hom 0); rw [map_zero, map_zero]; exact hk)
      rw [hx0, map_zero]; rfl
    exact LinearMap.ker_eq_bot.1 hker

/-- Every finite-dimensional `A`-module has an essential injective envelope `0 → M → I → Q → 0`. -/
lemma exists_injective_hull (K : Type u) [Field K] [Algebra K A] [FiniteDimensional K A]
    (M : ModuleCat.{u} A) [Module.Finite A M] :
    ∃ (I Q : ModuleCat.{u} A) (f : M ⟶ I) (g : I ⟶ Q) (h : f ≫ g = 0),
      Module.Finite A I ∧ Injective I ∧ (ShortComplex.mk f g h).ShortExact ∧ IsEssential f := by
  rcases exists_injective_embedding K M with ⟨J, f, hJfin, hJinj, hfm⟩
  have : @FiniteDimensional K J _ _ (kMod K J) := finiteDimensionalK_of_moduleFinite K J
  letI : Module K J := kMod K J
  have : IsScalarTower K A J := kMod_scalarTower K J
  let S : Set ℕ := {d | ∃ U : Submodule A J, LinearMap.range f.hom ⊓ U = ⊥ ∧
    Module.finrank K (U.restrictScalars K) = d}
  have hSne : S.Nonempty := ⟨0, ⊥, inf_bot_eq _, finrank_bot K J⟩
  have hSbdd : BddAbove S := ⟨Module.finrank K J, by rintro d ⟨U, _, rfl⟩; exact Submodule.finrank_le _⟩
  rcases Nat.sSup_mem hSne hSbdd with ⟨U, hUdisj, hUdim⟩
  let I : ModuleCat.{u} A := ModuleCat.of A (J ⧸ U)
  let q : J ⟶ I := ModuleCat.ofHom U.mkQ
  let f' : M ⟶ I := f ≫ q
  have hf'_mono : Mono f' := by
    rw [ModuleCat.mono_iff_injective]
    intro x y hxy
    have hmem : f.hom (x - y) ∈ U := by
      rw [map_sub]
      exact (Submodule.Quotient.mk_eq_zero U).1 (by
        change q.hom (f.hom x - f.hom y) = 0; rw [map_sub, sub_eq_zero]; exact hxy)
    have h0 : f.hom (x - y) ∈ LinearMap.range f.hom ⊓ U := ⟨⟨x - y, rfl⟩, hmem⟩
    rw [hUdisj] at h0
    exact sub_eq_zero.1 ((ModuleCat.mono_iff_injective f).1 hfm (h0.trans (map_zero f.hom).symm))
  have hf'_ess : IsEssential f' := by
    rw [isEssential_iff_inter_eq_bot]
    refine ⟨hf'_mono, fun N hN => ?_⟩
    let U' : Submodule A J := N.comap q.hom
    have hUU' : U ≤ U' := fun u hu => by
      change Submodule.Quotient.mk u ∈ N; rw [(Submodule.Quotient.mk_eq_zero U).2 hu]; exact N.zero_mem
    have hU'disj : LinearMap.range f.hom ⊓ U' = ⊥ := by
      rw [eq_bot_iff]
      rintro y ⟨⟨x, rfl⟩, hy⟩
      have hqy : q.hom (f.hom x) ∈ LinearMap.range f'.hom ⊓ N := ⟨⟨x, rfl⟩, hy⟩
      rw [hN] at hqy
      have hfxU : f.hom x ∈ U := (Submodule.Quotient.mk_eq_zero U).1 hqy
      have h0 : f.hom x ∈ LinearMap.range f.hom ⊓ U := ⟨⟨x, rfl⟩, hfxU⟩
      rw [hUdisj] at h0; exact h0
    have hdim_le : Module.finrank K (U'.restrictScalars K) ≤ sSup S :=
      le_csSup hSbdd ⟨U', hU'disj, rfl⟩
    have hUeq : U.restrictScalars K = U'.restrictScalars K :=
      Submodule.eq_of_le_of_finrank_eq hUU'
        (le_antisymm (Submodule.finrank_mono hUU') (by omega))
    rw [eq_bot_iff]
    intro z hz
    rcases Submodule.Quotient.mk_surjective U z with ⟨x, rfl⟩
    have hxU' : x ∈ U'.restrictScalars K := hz
    rw [← hUeq] at hxU'
    exact (Submodule.Quotient.mk_eq_zero U).2 hxU'
  let s : I ⟶ J := Injective.factorThru f f'
  have hs : f' ≫ s = f := Injective.comp_factorThru f f'
  have hsq_mono : Mono (s ≫ q) := by
    apply hf'_ess.2 I (s ≫ q)
    rw [← Category.assoc, hs]
    exact hf'_mono
  have : Epi q := (ModuleCat.epi_iff_surjective q).2 (Submodule.Quotient.mk_surjective U)
  have : Module.Finite A I := moduleFinite_of_epi K (p := q)
  have : IsIso (s ≫ q) := isIso_of_mono_of_finrankK_ge K (s ≫ q) le_rfl
  have : Injective I := injective_of_retract s (q ≫ inv (s ≫ q))
    (by rw [← Category.assoc, IsIso.hom_inv_id])
  have hse := shortExact_of_mono f'
  exact ⟨I, ModuleCat.of A (I ⧸ LinearMap.range f'.hom), f',
    ModuleCat.ofHom (LinearMap.range f'.hom).mkQ,
    by ext x; exact (Submodule.Quotient.mk_eq_zero _).2 ⟨x, rfl⟩,
    inferInstance, inferInstance, hse, hf'_ess⟩

/-- Any essential injective hull `I` of `M` splits off as a direct summand of any injective `J`
receiving a monomorphism from `M`. -/
lemma injective_hull_retract {M I J : ModuleCat.{u} A}
    [Injective I] [Injective J]
    {f : M ⟶ I} (hf : IsEssential f) {g : M ⟶ J} (hg : Mono g) :
    ∃ (ι : I ⟶ J) (π : J ⟶ I), f ≫ ι = g ∧ ι ≫ π = 𝟙 I := by
  have : Mono f := hf.1
  let ι : I ⟶ J := Injective.factorThru g f
  have hι : f ≫ ι = g := Injective.comp_factorThru g f
  have : Mono ι := hf.2 J ι (by rw [hι]; exact hg)
  let π : J ⟶ I := Injective.factorThru (𝟙 I) ι
  exact ⟨ι, π, hι, Injective.comp_factorThru (𝟙 I) ι⟩

/-- Any two essential injective hulls of `M` are isomorphic compatibly with `M`. -/
lemma injective_hull_iso {M I₁ I₂ : ModuleCat.{u} A}
    [Injective I₁] [Injective I₂]
    {f₁ : M ⟶ I₁} (hf₁ : IsEssential f₁) {f₂ : M ⟶ I₂} (hf₂ : IsEssential f₂) :
    ∃ e : I₁ ≅ I₂, f₁ ≫ e.hom = f₂ := by
  have : Mono f₁ := hf₁.1
  have : Mono f₂ := hf₂.1
  rcases injective_hull_retract hf₁ hf₂.1 with ⟨ι, π, hι, hιπ⟩
  have hπ_mono : Mono π := by
    apply hf₂.2 I₁ π
    rw [← hι, Category.assoc, hιπ, Category.comp_id]
    exact hf₁.1
  have : IsSplitEpi π := ⟨⟨ι, hιπ⟩⟩
  have : IsIso π := isIso_of_mono_of_epi π
  have hι_eq : ι = inv π := by
    rw [← Category.comp_id ι, ← IsIso.hom_inv_id (f := π), ← Category.assoc, hιπ, Category.id_comp]
  have : IsIso ι := by rw [hι_eq]; infer_instance
  exact ⟨asIso ι, hι⟩

/-- Essential extensions are closed under finite products `piObj`. -/
lemma isEssential_piObj {r : ℕ} {M I : Fin r → ModuleCat.{u} A}
    (f : ∀ j, M j ⟶ I j) (hf : ∀ j, IsEssential (f j)) :
    IsEssential (ModuleCat.ofHom
      { toFun := fun (x : ∀ j, M j) j => (f j).hom (x j)
        map_add' := fun x y => by ext j; exact map_add (f j).hom _ _
        map_smul' := fun a x => by ext j; exact map_smul (f j).hom a _ } : piObj M ⟶ piObj I) := by
  let F : piObj M ⟶ piObj I := ModuleCat.ofHom
    { toFun := fun (x : ∀ j, M j) j => (f j).hom (x j)
      map_add' := fun x y => by ext j; exact map_add (f j).hom _ _
      map_smul' := fun a x => by ext j; exact map_smul (f j).hom a _ }
  have hFmono : Mono F := by
    rw [ModuleCat.mono_iff_injective]
    intro x y hxy
    ext j
    exact (ModuleCat.mono_iff_injective (f j)).1 (hf j).1 (congrFun hxy j)
  rw [isEssential_iff_inter_eq_bot]
  refine ⟨hFmono, fun N hN => ?_⟩
  rw [eq_bot_iff]
  intro x hxN
  by_contra hx0
  let bad (y : piObj I) : ℕ := (Finset.univ.filter fun j => y j ∉ LinearMap.range (f j).hom).card
  let S : Set ℕ := {c | ∃ y ∈ N, y ≠ 0 ∧ bad y = c}
  have hSne : S.Nonempty := ⟨bad x, x, hxN, hx0, rfl⟩
  rcases Nat.find_spec hSne with ⟨y, hyN, hy0, hybad⟩
  by_cases h0 : bad y = 0
  · have hall : ∀ j, y j ∈ LinearMap.range (f j).hom := by
      intro j
      by_contra hnj
      have hmem : j ∈ Finset.univ.filter (fun j => y j ∉ LinearMap.range (f j).hom) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ j, hnj⟩
      have : 0 < bad y := Finset.card_pos.2 ⟨j, hmem⟩
      omega
    choose z hz using hall
    have hyF : y ∈ LinearMap.range F.hom := ⟨z, by ext j; exact hz j⟩
    have hybot : y ∈ LinearMap.range F.hom ⊓ N := ⟨hyF, hyN⟩
    rw [hN] at hybot
    exact hy0 hybot
  · have hpos : 0 < bad y := Nat.pos_of_ne_zero h0
    rcases Finset.card_pos.1 hpos with ⟨j₀, hj₀⟩
    have hnj₀ : y j₀ ∉ LinearMap.range (f j₀).hom := (Finset.mem_filter.1 hj₀).2
    have hyj₀_ne : y j₀ ≠ 0 := fun h => hnj₀ (by rw [h]; exact Submodule.zero_mem _)
    have hspan_ne : Submodule.span A ({y j₀} : Set (I j₀)) ≠ ⊥ := by
      intro hbot
      have : y j₀ ∈ (⊥ : Submodule A (I j₀)) := by rw [← hbot]; exact Submodule.subset_span rfl
      exact hyj₀_ne this
    have hinter_ne : LinearMap.range (f j₀).hom ⊓ Submodule.span A ({y j₀} : Set (I j₀)) ≠ ⊥ := by
      intro hbot
      exact hspan_ne (((isEssential_iff_inter_eq_bot (f j₀)).1 (hf j₀)).2 _ hbot)
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hinter_ne with ⟨w, ⟨hwF, hwS⟩, hw0⟩
    rcases Submodule.mem_span_singleton.1 hwS with ⟨a, rfl⟩
    let y' : piObj I := a • y
    have hy'N : y' ∈ N := N.smul_mem a hyN
    have hy'0 : y' ≠ 0 := fun h => hw0 (congrFun h j₀)
    have hsub : (Finset.univ.filter fun j => y' j ∉ LinearMap.range (f j).hom) ⊂
        (Finset.univ.filter fun j => y j ∉ LinearMap.range (f j).hom) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun j hj => ?_, fun heq => ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        intro hmj
        exact hj (Submodule.smul_mem _ a hmj)
      · have : j₀ ∈ Finset.univ.filter (fun j => y' j ∉ LinearMap.range (f j).hom) := by
          rw [heq]; exact hj₀
        exact (Finset.mem_filter.1 this).2 hwF
    have hlt : bad y' < bad y := Finset.card_lt_card hsub
    have hge : Nat.find hSne ≤ bad y' := Nat.find_min' hSne ⟨y', hy'N, hy'0, rfl⟩
    omega

/-- Every nonzero finite-dimensional `A`-module contains a simple submodule. -/
lemma exists_simple_submodule (K : Type u) [Field K] [Algebra K A] [FiniteDimensional K A]
    (M : ModuleCat.{u} A) [Module.Finite A M] [Nontrivial M] :
    ∃ S : Submodule A M, IsSimpleModule A S := by
  have : @FiniteDimensional K M _ _ (kMod K M) := finiteDimensionalK_of_moduleFinite K M
  letI : Module K M := kMod K M
  have : IsScalarTower K A M := kMod_scalarTower K M
  let T : Set ℕ := {d | ∃ S : Submodule A M, S ≠ ⊥ ∧ Module.finrank K (S.restrictScalars K) = d}
  have hTne : T.Nonempty := ⟨Module.finrank K M, ⊤, fun h => by
    rcases (inferInstance : Nontrivial M) with ⟨x, y, hxy⟩
    have hx : x ∈ (⊥ : Submodule A M) := by rw [← h]; trivial
    have hy : y ∈ (⊥ : Submodule A M) := by rw [← h]; trivial
    exact hxy (hx.trans hy.symm), finrank_top K M⟩
  rcases Nat.find_spec hTne with ⟨S, hSne, hSdim⟩
  haveI hntS : Nontrivial (Submodule A S) := ⟨⟨⊥, ⊤, fun hbot => by
    apply hSne
    rw [eq_bot_iff]; intro x hx
    have : (⟨x, hx⟩ : S) = 0 := by
      have h1 : (⟨x, hx⟩ : S) ∈ (⊥ : Submodule A S) := by rw [hbot]; trivial
      exact h1
    exact congrArg Subtype.val this⟩⟩
  refine ⟨S, (isSimpleModule_iff A S).2 ⟨fun L => ?_⟩⟩
  by_cases hL : L = ⊥
  · exact Or.inl hL
  · right
    let L' : Submodule A M := L.map S.subtype
    have hL'ne : L' ≠ ⊥ := by
      intro hbot; apply hL; rw [eq_bot_iff]
      intro x hx
      have : x.1 ∈ L' := ⟨x, hx, rfl⟩
      rw [hbot] at this
      exact Subtype.ext this
    have hL'le : L' ≤ S := by rintro _ ⟨x, _, rfl⟩; exact x.2
    have hmin : Nat.find hTne ≤ Module.finrank K (L'.restrictScalars K) :=
      Nat.find_min' hTne ⟨L', hL'ne, rfl⟩
    have heq_k : L'.restrictScalars K = S.restrictScalars K :=
      Submodule.eq_of_le_of_finrank_eq hL'le
        (le_antisymm (Submodule.finrank_mono hL'le) (by omega))
    rw [eq_top_iff]
    intro x _
    have hx : x.1 ∈ L'.restrictScalars K := by rw [heq_k]; exact x.2
    rcases hx with ⟨y, hyL, hyx⟩
    rwa [show x = y from Subtype.ext hyx.symm]

/-- A nonzero morphism from a simple module is a monomorphism. -/
lemma mono_of_ne_zero_of_simple {S M : ModuleCat.{u} A} [IsSimpleModule A S]
    (f : S ⟶ M) (hf : f ≠ 0) : Mono f := by
  rw [ModuleCat.mono_iff_injective, ← LinearMap.ker_eq_bot]
  rcases ((isSimpleModule_iff A S).1 inferInstance).eq_bot_or_eq_top (LinearMap.ker f.hom) with hbot | htop
  · exact hbot
  · exfalso; apply hf; ext x
    have : x ∈ LinearMap.ker f.hom := by rw [htop]; trivial
    exact this

end DualityAndInjectiveHulls

end MO289656.FinDimAlg

/-!
# Auslander–Bridger Bridge for `n`-Torsionfree Modules

Clean-room module for `mo-289656`:
- `Abelian.Ext` dimension-shifting and surjectivity criteria.
- `leftDual` / `rightDual` functoriality, left-exactness, and reflexivity of f.g. projectives.
- Lemma A (`isNTorsionfree_one_iff_embeds_proj`): `IsNTorsionfree 1 M ↔ M` embeds in a f.g. projective.
- Lemma B (`isKSyzygy_of_isNTorsionfree`): `IsNTorsionfree n M → IsKSyzygy n M`.
-/

namespace MO289656.TorsionFree

open CategoryTheory CategoryTheory.Limits OMA.S_mo_289656 MO289656.FinDimAlg
open scoped Classical

universe u

/-! ## Section 1: Generic `Abelian.Ext` Shifting and Surjectivity Criteria -/

section ExtTools

variable {R : Type u} [Ring R]

lemma ext1_subsingleton_iff_surj {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact)
    [Projective S.X₂] (Y : ModuleCat.{u} R) :
    Subsingleton (Abelian.Ext.{u} S.X₃ Y 1) ↔
      ∀ α : S.X₁ ⟶ Y, ∃ β : S.X₂ ⟶ Y, S.f ≫ β = α := by
  constructor
  · intro hsub α
    have h0 : hS.extClass.comp (Abelian.Ext.mk₀ α) (add_zero 1) = 0 := Subsingleton.elim _ _
    rcases Abelian.Ext.contravariant_sequence_exact₁ hS Y (Abelian.Ext.mk₀ α) (add_zero 1) h0 with ⟨x₂, hx₂⟩
    refine ⟨Abelian.Ext.homEquiv₀ x₂, ?_⟩
    apply (Abelian.Ext.mk₀_bijective S.X₁ Y).1
    rw [← Abelian.Ext.mk₀_comp_mk₀,
      show Abelian.Ext.mk₀ (Abelian.Ext.homEquiv₀ x₂) = x₂ from by
        rw [← Abelian.Ext.homEquiv₀_symm_apply, Equiv.symm_apply_apply]]
    exact hx₂
  · intro hsurj
    refine subsingleton_iff_forall_eq 0 |>.2 fun x₃ => ?_
    haveI : Subsingleton (Abelian.Ext.{u} S.X₂ Y 1) := Abelian.Ext.subsingleton_of_projective S.X₂ Y 0
    have hg0 : (Abelian.Ext.mk₀ S.g).comp x₃ (zero_add 1) = 0 := Subsingleton.elim _ _
    rcases Abelian.Ext.contravariant_sequence_exact₃ hS Y x₃ hg0 (n₀ := 0) (add_zero 1) with ⟨x₁, hx₁⟩
    rcases hsurj (Abelian.Ext.homEquiv₀ x₁) with ⟨β, hβ⟩
    have hx1_eq : x₁ = (Abelian.Ext.mk₀ S.f).comp (Abelian.Ext.mk₀ β) (zero_add 0) := by
      rw [Abelian.Ext.mk₀_comp_mk₀, hβ, ← Abelian.Ext.homEquiv₀_symm_apply, Equiv.symm_apply_apply]
    rw [← hx₁, hx1_eq]
    have hassoc := Abelian.Ext.comp_assoc hS.extClass (Abelian.Ext.mk₀ S.f) (Abelian.Ext.mk₀ β)
      (add_zero 1) (zero_add 0) rfl
    rw [← hassoc, hS.extClass_comp, Abelian.Ext.zero_comp]

lemma ext_succ_subsingleton_iff {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact)
    [Projective S.X₂] (Y : ModuleCat.{u} R) {d : ℕ} (hd : 0 < d) :
    Subsingleton (Abelian.Ext.{u} S.X₃ Y (d + 1)) ↔ Subsingleton (Abelian.Ext.{u} S.X₁ Y d) := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  constructor
  · intro hsub
    refine subsingleton_iff_forall_eq 0 |>.2 fun x₁ => ?_
    have h0 : hS.extClass.comp x₁ (add_comm 1 (d' + 1)) = 0 := Subsingleton.elim _ _
    rcases Abelian.Ext.contravariant_sequence_exact₁ hS Y x₁ (add_comm 1 (d' + 1)) h0 with ⟨x₂, hx₂⟩
    haveI : Subsingleton (Abelian.Ext.{u} S.X₂ Y (d' + 1)) :=
      Abelian.Ext.subsingleton_of_projective S.X₂ Y d'
    have hx2_0 : x₂ = 0 := Subsingleton.elim _ _
    rw [← hx₂, hx2_0, Abelian.Ext.comp_zero]
  · intro hsub
    refine subsingleton_iff_forall_eq 0 |>.2 fun x₃ => ?_
    haveI : Subsingleton (Abelian.Ext.{u} S.X₂ Y (d' + 2)) :=
      Abelian.Ext.subsingleton_of_projective S.X₂ Y (d' + 1)
    have hg0 : (Abelian.Ext.mk₀ S.g).comp x₃ (zero_add (d' + 2)) = 0 := Subsingleton.elim _ _
    rcases Abelian.Ext.contravariant_sequence_exact₃ hS Y x₃ hg0 (n₀ := d' + 1) (add_comm 1 (d' + 1)) with ⟨x₁, hx₁⟩
    have hx1_0 : x₁ = 0 := Subsingleton.elim _ _
    rw [← hx₁, hx1_0, Abelian.Ext.comp_zero]

end ExtTools

/-! ## Section 2: Opposite-Regular Module, `leftDual`, `rightDual`, and Reflexivity -/

section DualityBridge

variable {A : Type u} [Ring A]

/-- The right regular module `A_A` as an object of `ModuleCat.{u} Aᵐᵒᵖ` is isomorphic to `Aᵐᵒᵖ`. -/
def opRegIso : ModuleCat.of Aᵐᵒᵖ A ≅ ModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ where
  hom := ModuleCat.ofHom
    { toFun := MulOpposite.op
      map_add' := fun _ _ => rfl
      map_smul' := fun a b => by
        change MulOpposite.op (b * a.unop) = a * MulOpposite.op b
        rw [MulOpposite.op_mul, MulOpposite.op_unop] }
  inv := ModuleCat.ofHom
    { toFun := MulOpposite.unop
      map_add' := fun _ _ => rfl
      map_smul' := fun a b => by
        change (a * b).unop = b.unop * a.unop
        rw [MulOpposite.unop_mul] }
  hom_inv_id := by apply ModuleCat.hom_ext; apply LinearMap.ext; intro _; rfl
  inv_hom_id := by apply ModuleCat.hom_ext; apply LinearMap.ext; intro _; rfl

/-- Finite free right module `Fin r → A` is isomorphic to `Fin r → Aᵐᵒᵖ`. -/
def opFinFreeIso (r : ℕ) :
    ModuleCat.of Aᵐᵒᵖ (Fin r → A) ≅ ModuleCat.of Aᵐᵒᵖ (Fin r → Aᵐᵒᵖ) where
  hom := ModuleCat.ofHom
    { toFun := fun v i => MulOpposite.op (v i)
      map_add' := fun _ _ => rfl
      map_smul' := fun a v => funext fun i => by
        change MulOpposite.op (v i * a.unop) = a * MulOpposite.op (v i)
        rw [MulOpposite.op_mul, MulOpposite.op_unop] }
  inv := ModuleCat.ofHom
    { toFun := fun w i => (w i).unop
      map_add' := fun _ _ => rfl
      map_smul' := fun a w => funext fun i => by
        change (a * w i).unop = (w i).unop * a.unop
        rw [MulOpposite.unop_mul] }
  hom_inv_id := by apply ModuleCat.hom_ext; apply LinearMap.ext; intro _; rfl
  inv_hom_id := by apply ModuleCat.hom_ext; apply LinearMap.ext; intro _; rfl

lemma projective_op_fin_free (r : ℕ) : Projective (ModuleCat.of Aᵐᵒᵖ (Fin r → A)) :=
  Projective.of_iso (opFinFreeIso r).symm (projective_fin_free (A := Aᵐᵒᵖ) r)

lemma finite_op_fin_free (r : ℕ) : Module.Finite Aᵐᵒᵖ (ModuleCat.of Aᵐᵒᵖ (Fin r → A)) := by
  have h : Module.Finite Aᵐᵒᵖ (ModuleCat.of Aᵐᵒᵖ (Fin r → Aᵐᵒᵖ)) := inferInstance
  exact Module.Finite.equiv (opFinFreeIso r).symm.toLinearEquiv

lemma exists_op_finite_free_surj (N : ModuleCat.{u} Aᵐᵒᵖ) [Module.Finite Aᵐᵒᵖ N] :
    ∃ (r : ℕ) (p : ModuleCat.of Aᵐᵒᵖ (Fin r → A) ⟶ N), Epi p := by
  rcases exists_finite_free_surj N with ⟨r, p, hp⟩
  exact ⟨r, (opFinFreeIso r).hom ≫ p, epi_comp _ _⟩

/-- Left dual `Hom_{Aᵐᵒᵖ}(N, A_A)` as a left `A`-module. -/
abbrev leftDual (N : ModuleCat.{u} Aᵐᵒᵖ) : ModuleCat.{u} A :=
  ModuleCat.of A (N →ₗ[Aᵐᵒᵖ] ModuleCat.of Aᵐᵒᵖ A)

/-- Contravariant action of `leftDual` on morphisms. -/
def leftDualMap {M N : ModuleCat.{u} Aᵐᵒᵖ} (f : M ⟶ N) : leftDual N ⟶ leftDual M :=
  ModuleCat.ofHom
    { toFun := fun g : N →ₗ[Aᵐᵒᵖ] ModuleCat.of Aᵐᵒᵖ A => g.comp f.hom
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

lemma rightDualMap_id (M : ModuleCat.{u} A) : rightDualMap (𝟙 M) = 𝟙 (rightDual M) := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro φ; exact LinearMap.ext fun _ => rfl

lemma rightDualMap_comp {M N P : ModuleCat.{u} A} (f : M ⟶ N) (g : N ⟶ P) :
    rightDualMap (f ≫ g) = rightDualMap g ≫ rightDualMap f := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro φ; exact LinearMap.ext fun _ => rfl

lemma leftDualMap_id (N : ModuleCat.{u} Aᵐᵒᵖ) : leftDualMap (𝟙 N) = 𝟙 (leftDual N) := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro ψ; exact LinearMap.ext fun _ => rfl

lemma leftDualMap_comp {M N P : ModuleCat.{u} Aᵐᵒᵖ} (f : M ⟶ N) (g : N ⟶ P) :
    leftDualMap (f ≫ g) = leftDualMap g ≫ leftDualMap f := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro ψ; exact LinearMap.ext fun _ => rfl

lemma rightDualMap_mono_of_epi {M N : ModuleCat.{u} A} (g : M ⟶ N) [Epi g] :
    Mono (rightDualMap g) := by
  rw [ModuleCat.mono_iff_injective]
  have hsurj := (ModuleCat.epi_iff_surjective g).1 inferInstance
  intro φ₁ φ₂ h
  apply LinearMap.ext
  intro y
  rcases hsurj y with ⟨x, rfl⟩
  exact LinearMap.congr_fun h x

lemma leftDualMap_mono_of_epi {M N : ModuleCat.{u} Aᵐᵒᵖ} (g : M ⟶ N) [Epi g] :
    Mono (leftDualMap g) := by
  rw [ModuleCat.mono_iff_injective]
  have hsurj := (ModuleCat.epi_iff_surjective g).1 inferInstance
  intro ψ₁ ψ₂ h
  apply LinearMap.ext
  intro y
  rcases hsurj y with ⟨x, rfl⟩
  exact LinearMap.congr_fun h x

/-- `rightDual` is left-exact on right-exact sequences `M₁ → M₂ ↠ M₃ → 0`. -/
lemma rightDual_exact_of_rightExact {M₁ M₂ M₃ : ModuleCat.{u} A}
    (f : M₁ ⟶ M₂) (g : M₂ ⟶ M₃) (h : f ≫ g = 0) [Epi g]
    (hex : (ShortComplex.mk f g h).Exact) :
    (ShortComplex.mk (rightDualMap g) (rightDualMap f)
      (by
        rw [← rightDualMap_comp, h]
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro (φ : M₃ →ₗ[A] A); apply LinearMap.ext; intro x
        change φ (0 : M₃) = 0; exact map_zero φ)).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro (φ : M₂ →ₗ[A] A) hφ
  have hsurj := (ModuleCat.epi_iff_surjective g).1 inferInstance
  have hker : ∀ x : M₂, g.hom x = 0 → φ x = 0 := by
    intro x hx
    rcases (ShortComplex.moduleCat_exact_iff _).1 hex x hx with ⟨w, rfl⟩
    exact LinearMap.congr_fun hφ w
  let ψ : M₃ →ₗ[A] A :=
    { toFun := fun z => φ (Classical.choose (hsurj z))
      map_add' := fun z₁ z₂ => by
        have h1 := Classical.choose_spec (hsurj (z₁ + z₂))
        have h2 := Classical.choose_spec (hsurj z₁)
        have h3 := Classical.choose_spec (hsurj z₂)
        have hd : g.hom (Classical.choose (hsurj (z₁ + z₂)) -
            (Classical.choose (hsurj z₁) + Classical.choose (hsurj z₂))) = 0 := by
          rw [map_sub, map_add, h1, h2, h3, sub_self]
        have hz := hker _ hd
        rw [map_sub, map_add, sub_eq_zero] at hz
        exact hz
      map_smul' := fun a z => by
        have h1 := Classical.choose_spec (hsurj (a • z))
        have h2 := Classical.choose_spec (hsurj z)
        have hd : g.hom (Classical.choose (hsurj (a • z)) - a • Classical.choose (hsurj z)) = 0 := by
          rw [map_sub, map_smul, h1, h2, sub_self]
        have hz := hker _ hd
        rw [map_sub, map_smul, sub_eq_zero] at hz
        exact hz }
  refine ⟨ψ, ?_⟩
  apply LinearMap.ext; intro x
  change φ (Classical.choose (hsurj (g.hom x))) = φ x
  have hd : g.hom (Classical.choose (hsurj (g.hom x)) - x) = 0 := by
    rw [map_sub, Classical.choose_spec (hsurj (g.hom x)), sub_self]
  have hz := hker _ hd
  rwa [map_sub, sub_eq_zero] at hz

/-- `leftDual` is left-exact on right-exact sequences `N₁ → N₂ ↠ N₃ → 0` in `ModuleCat Aᵐᵒᵖ`. -/
lemma leftDual_exact_of_rightExact {N₁ N₂ N₃ : ModuleCat.{u} Aᵐᵒᵖ}
    (f : N₁ ⟶ N₂) (g : N₂ ⟶ N₃) (h : f ≫ g = 0) [Epi g]
    (hex : (ShortComplex.mk f g h).Exact) :
    (ShortComplex.mk (leftDualMap g) (leftDualMap f)
      (by
        rw [← leftDualMap_comp, h]
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro ψ; apply LinearMap.ext; intro x
        change ψ (0 : N₃) = 0; exact map_zero ψ)).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro φ hφ
  have hsurj := (ModuleCat.epi_iff_surjective g).1 inferInstance
  have hker : ∀ x : N₂, g.hom x = 0 → φ x = 0 := by
    intro x hx
    rcases (ShortComplex.moduleCat_exact_iff _).1 hex x hx with ⟨w, rfl⟩
    exact LinearMap.congr_fun hφ w
  let ψ : N₃ →ₗ[Aᵐᵒᵖ] ModuleCat.of Aᵐᵒᵖ A :=
    { toFun := fun z => φ (Classical.choose (hsurj z))
      map_add' := fun z₁ z₂ => by
        have h1 := Classical.choose_spec (hsurj (z₁ + z₂))
        have h2 := Classical.choose_spec (hsurj z₁)
        have h3 := Classical.choose_spec (hsurj z₂)
        have hd : g.hom (Classical.choose (hsurj (z₁ + z₂)) -
            (Classical.choose (hsurj z₁) + Classical.choose (hsurj z₂))) = 0 := by
          rw [map_sub, map_add, h1, h2, h3, sub_self]
        have hz := hker _ hd
        rw [map_sub, map_add, sub_eq_zero] at hz
        exact hz
      map_smul' := fun a z => by
        have h1 := Classical.choose_spec (hsurj (a • z))
        have h2 := Classical.choose_spec (hsurj z)
        have hd : g.hom (Classical.choose (hsurj (a • z)) - a • Classical.choose (hsurj z)) = 0 := by
          rw [map_sub, map_smul, h1, h2, sub_self]
        have hz := hker _ hd
        rw [map_sub, map_smul, sub_eq_zero] at hz
        exact hz }
  refine ⟨ψ, ?_⟩
  ext x
  change φ (Classical.choose (hsurj (g.hom x))) = φ x
  have hd : g.hom (Classical.choose (hsurj (g.hom x)) - x) = 0 := by
    rw [map_sub, Classical.choose_spec (hsurj (g.hom x)), sub_self]
  have hz := hker _ hd
  rwa [map_sub, sub_eq_zero] at hz

/-- `rightDual (Fin r → A) ≅ Fin r → A` in `ModuleCat Aᵐᵒᵖ`. -/
def rightDualFinFreeIso (r : ℕ) :
    rightDual (ModuleCat.of A (Fin r → A)) ≅ ModuleCat.of Aᵐᵒᵖ (Fin r → A) where
  hom := ModuleCat.ofHom
    { toFun := fun φ i => φ (Pi.single i 1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  inv := ModuleCat.ofHom
    { toFun := fun v =>
        { toFun := fun x => ∑ i : Fin r, x i * v i
          map_add' := fun x y => by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
          map_smul' := fun a x => by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
      map_add' := fun v w => LinearMap.ext fun x => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply,
          mul_add, Finset.sum_add_distrib]
      map_smul' := fun a v => LinearMap.ext fun x => by
        change ∑ i : Fin r, x i * (v i * a.unop) = (∑ i : Fin r, x i * v i) * a.unop
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm }
  hom_inv_id := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro (φ : (Fin r → A) →ₗ[A] A); apply LinearMap.ext; intro x
    change ∑ i : Fin r, x i * φ (Pi.single i 1) = φ x
    have h1 : ∀ i : Fin r, x i * φ (Pi.single i 1) = φ (Pi.single i (x i)) := fun i => by
      rw [← smul_eq_mul, ← map_smul]; congr 1
      ext j; by_cases h : j = i
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]
    simp_rw [h1, ← map_sum]
    congr 1; ext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hij; exact Pi.single_eq_of_ne (Ne.symm hij) _
    · intro h; exact (h (Finset.mem_univ j)).elim
  inv_hom_id := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro v; funext j
    change ∑ i : Fin r, (Pi.single j (1 : A) : Fin r → A) i * v i = v j
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [Pi.single_eq_of_ne hij]
    · intro h; exact (h (Finset.mem_univ j)).elim

/-- `leftDual (Fin r → A) ≅ Fin r → A` in `ModuleCat A`. -/
def leftDualFinFreeIso (r : ℕ) :
    leftDual (ModuleCat.of Aᵐᵒᵖ (Fin r → A)) ≅ ModuleCat.of A (Fin r → A) where
  hom := ModuleCat.ofHom
    { toFun := fun ψ i => ψ (Pi.single i 1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  inv := ModuleCat.ofHom
    { toFun := fun w =>
        { toFun := fun y => ∑ i : Fin r, w i * y i
          map_add' := fun x y => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun a y => by
            change ∑ i : Fin r, w i * (y i * a.unop) = (∑ i : Fin r, w i * y i) * a.unop
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm }
      map_add' := fun w₁ w₂ => LinearMap.ext fun y => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply,
          add_mul, Finset.sum_add_distrib]
      map_smul' := fun a w => LinearMap.ext fun y => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
  hom_inv_id := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro ψ; apply LinearMap.ext; intro y
    change ∑ i : Fin r, ψ (Pi.single i 1) * y i = ψ y
    have h1 : ∀ i : Fin r, ψ (Pi.single i 1) * y i = ψ (Pi.single i (y i)) := fun i => by
      have hsm : ψ (Pi.single i 1) * y i = MulOpposite.op (y i) • ψ (Pi.single i 1) := rfl
      rw [hsm, ← map_smul]; congr 1
      ext j
      change (Pi.single i (1 : A) : Fin r → A) j * y i = (Pi.single i (y i) : Fin r → A) j
      by_cases h : j = i
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]
    simp_rw [h1, ← map_sum]
    congr 1; ext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hij; exact Pi.single_eq_of_ne (Ne.symm hij) _
    · intro h; exact (h (Finset.mem_univ j)).elim
  inv_hom_id := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro w; funext j
    change ∑ i : Fin r, w i * (Pi.single j (1 : A) : Fin r → A) i = w j
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [Pi.single_eq_of_ne hij]
    · intro h; exact (h (Finset.mem_univ j)).elim

lemma finiteDimensional_op (K : Type u) [Field K] [Algebra K A] [FiniteDimensional K A] :
    FiniteDimensional K Aᵐᵒᵖ :=
  Module.Finite.equiv (MulOpposite.opLinearEquiv K)

lemma rightDual_finite (K : Type u) [Field K] [Algebra K A] [FiniteDimensional K A]
    (M : ModuleCat.{u} A) [Module.Finite A M] :
    Module.Finite Aᵐᵒᵖ (rightDual M) := by
  haveI : FiniteDimensional K Aᵐᵒᵖ := finiteDimensional_op K
  rcases exists_finite_free_surj M with ⟨r, p, hp⟩
  haveI : Mono (rightDualMap p) := rightDualMap_mono_of_epi p
  haveI : Module.Finite Aᵐᵒᵖ (ModuleCat.of Aᵐᵒᵖ (Fin r → A)) := finite_op_fin_free r
  haveI : Module.Finite Aᵐᵒᵖ (rightDual (ModuleCat.of A (Fin r → A))) :=
    Module.Finite.equiv (rightDualFinFreeIso r).symm.toLinearEquiv
  exact moduleFinite_of_mono K (rightDualMap p)

lemma leftDual_finite (K : Type u) [Field K] [Algebra K A] [FiniteDimensional K A]
    (N : ModuleCat.{u} Aᵐᵒᵖ) [Module.Finite Aᵐᵒᵖ N] :
    Module.Finite A (leftDual N) := by
  rcases exists_op_finite_free_surj N with ⟨r, p, hp⟩
  haveI : Mono (leftDualMap p) := leftDualMap_mono_of_epi p
  haveI : Module.Finite A (leftDual (ModuleCat.of Aᵐᵒᵖ (Fin r → A))) :=
    Module.Finite.equiv (leftDualFinFreeIso r).symm.toLinearEquiv
  exact moduleFinite_of_mono K (leftDualMap p)

lemma rightDual_projective {P : ModuleCat.{u} A} [Module.Finite A P] [Projective P] :
    Projective (rightDual P) := by
  rcases exists_finite_free_surj P with ⟨r, p, hp⟩
  let s : P ⟶ ModuleCat.of A (Fin r → A) := Projective.factorThru (𝟙 P) p
  have hsp : s ≫ p = 𝟙 P := Projective.factorThru_comp (𝟙 P) p
  haveI : Projective (rightDual (ModuleCat.of A (Fin r → A))) :=
    Projective.of_iso (rightDualFinFreeIso r).symm (projective_op_fin_free r)
  exact projective_of_retract (rightDualMap p) (rightDualMap s)
    (by rw [← rightDualMap_comp, hsp, rightDualMap_id])

lemma leftDual_projective {R : ModuleCat.{u} Aᵐᵒᵖ} [Module.Finite Aᵐᵒᵖ R] [Projective R] :
    Projective (leftDual R) := by
  rcases exists_op_finite_free_surj R with ⟨r, p, hp⟩
  let s : R ⟶ ModuleCat.of Aᵐᵒᵖ (Fin r → A) := Projective.factorThru (𝟙 R) p
  have hsp : s ≫ p = 𝟙 R := Projective.factorThru_comp (𝟙 R) p
  haveI : Projective (leftDual (ModuleCat.of Aᵐᵒᵖ (Fin r → A))) :=
    Projective.of_iso (leftDualFinFreeIso r).symm (projective_fin_free r)
  exact projective_of_retract (leftDualMap p) (leftDualMap s)
    (by rw [← leftDualMap_comp, hsp, leftDualMap_id])

/-- Canonical double-dual evaluation map `M ⟶ leftDual (rightDual M)`. -/
def evalLeft (M : ModuleCat.{u} A) : M ⟶ leftDual (rightDual M) :=
  ModuleCat.ofHom
    { toFun := fun x =>
        { toFun := fun (φ : M →ₗ[A] A) => φ x
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      map_add' := fun x y => LinearMap.ext fun (φ : M →ₗ[A] A) => map_add φ x y
      map_smul' := fun a x => LinearMap.ext fun (φ : M →ₗ[A] A) => map_smul φ a x }

lemma evalLeft_naturality {M N : ModuleCat.{u} A} (f : M ⟶ N) :
    evalLeft M ≫ leftDualMap (rightDualMap f) = f ≫ evalLeft N := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; apply LinearMap.ext; intro φ; rfl

lemma evalLeft_isIso_fin_free (r : ℕ) :
    IsIso (evalLeft (ModuleCat.of A (Fin r → A))) := by
  let invHom : leftDual (rightDual (ModuleCat.of A (Fin r → A))) ⟶ ModuleCat.of A (Fin r → A) :=
    ModuleCat.ofHom
      { toFun := fun Φ i => Φ (LinearMap.proj (R := A) (φ := fun _ : Fin r => A) i)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  refine ⟨⟨invHom, ?_, ?_⟩⟩
  · apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; funext i; rfl
  · apply ModuleCat.hom_ext; apply LinearMap.ext; intro Φ; apply LinearMap.ext; intro (φ : (Fin r → A) →ₗ[A] A)
    let ei : Fin r → rightDual (ModuleCat.of A (Fin r → A)) :=
      fun i => LinearMap.proj (R := A) (φ := fun _ : Fin r => A) i
    change φ (fun i => Φ (ei i)) = Φ φ
    have hφ : (φ : rightDual (ModuleCat.of A (Fin r → A))) =
        ∑ i : Fin r, MulOpposite.op (φ (Pi.single i 1)) • ei i := by
      apply LinearMap.ext; intro x
      change φ x = (∑ i : Fin r, MulOpposite.op (φ (Pi.single i 1)) •
        LinearMap.proj (R := A) (φ := fun _ : Fin r => A) i) x
      rw [LinearMap.sum_apply]
      have h1 : ∀ i : Fin r, (MulOpposite.op (φ (Pi.single i 1)) •
          LinearMap.proj (R := A) (φ := fun _ : Fin r => A) i) x = φ (Pi.single i (x i)) := fun i => by
        change x i * φ (Pi.single i 1) = φ (Pi.single i (x i))
        rw [← smul_eq_mul, ← map_smul]; congr 1
        ext j; by_cases h : j = i
        · subst h; simp
        · simp [Pi.single_eq_of_ne h]
      simp_rw [h1, ← map_sum]
      congr 1; ext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro i _ hij; exact Pi.single_eq_of_ne (Ne.symm hij) _
      · intro h; exact (h (Finset.mem_univ j)).elim
    conv_rhs => rw [hφ]
    rw [map_sum]
    have h2 : ∀ i : Fin r, Φ (MulOpposite.op (φ (Pi.single i 1)) • ei i) =
        φ (Pi.single i (Φ (ei i))) := fun i => by
      rw [map_smul]
      change Φ (ei i) * φ (Pi.single i 1) = _
      rw [← smul_eq_mul, ← map_smul]; congr 1
      ext j; by_cases h : j = i
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]
    simp_rw [h2, ← map_sum]
    congr 1; ext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hij; exact Pi.single_eq_of_ne (Ne.symm hij) _
    · intro h; exact (h (Finset.mem_univ j)).elim

lemma evalLeft_isIso_of_projective (P : ModuleCat.{u} A) [Module.Finite A P] [Projective P] :
    IsIso (evalLeft P) := by
  rcases exists_finite_free_surj P with ⟨r, p, hp⟩
  let s : P ⟶ ModuleCat.of A (Fin r → A) := Projective.factorThru (𝟙 P) p
  have hsp : s ≫ p = 𝟙 P := Projective.factorThru_comp (𝟙 P) p
  haveI : IsIso (evalLeft (ModuleCat.of A (Fin r → A))) := evalLeft_isIso_fin_free r
  let eF := asIso (evalLeft (ModuleCat.of A (Fin r → A)))
  refine ⟨⟨leftDualMap (rightDualMap s) ≫ eF.inv ≫ p, ?_, ?_⟩⟩
  · rw [← Category.assoc, ← Category.assoc, evalLeft_naturality, Category.assoc,
      Category.assoc s, ← Category.assoc (evalLeft (ModuleCat.of A (Fin r → A))),
      show evalLeft (ModuleCat.of A (Fin r → A)) ≫ eF.inv = 𝟙 _ from eF.hom_inv_id,
      Category.id_comp, hsp]
  · rw [Category.assoc, Category.assoc, ← evalLeft_naturality p,
      ← Category.assoc eF.inv, show eF.inv ≫ evalLeft (ModuleCat.of A (Fin r → A)) = 𝟙 _ from eF.inv_hom_id,
      Category.id_comp, ← leftDualMap_comp, ← rightDualMap_comp, hsp, rightDualMap_id, leftDualMap_id]

lemma evalLeft_mono_of_embeds_proj {M Q : ModuleCat.{u} A} [Module.Finite A Q] [Projective Q]
    (ι : M ⟶ Q) [Mono ι] : Mono (evalLeft M) := by
  haveI : IsIso (evalLeft Q) := evalLeft_isIso_of_projective Q
  have h : evalLeft M ≫ leftDualMap (rightDualMap ι) = ι ≫ evalLeft Q := evalLeft_naturality ι
  haveI : Mono (ι ≫ evalLeft Q) := mono_comp ι (evalLeft Q)
  rw [← h] at this
  exact mono_of_mono (evalLeft M) (leftDualMap (rightDualMap ι))

end DualityBridge

/-! ## Section 3: Lemma A (`1`-Torsionfree ↔ Embeds in a F.G. Projective) -/

section TorsionFreeBridge

variable {A : Type u} [Ring A]

/-- Factorization of a projective presentation dual into two short exact sequences in `mod Aᵐᵒᵖ`. -/
private lemma presentation_dual_shortExacts
    {P₁ P₀ M : ModuleCat.{u} A} (f : P₁ ⟶ P₀) (g : P₀ ⟶ M) (h : f ≫ g = 0)
    [Epi g] (hex : (ShortComplex.mk f g h).Exact) :
    let Tr := cokernel (rightDualMap f)
    let π := cokernel.π (rightDualMap f)
    let I := ModuleCat.of Aᵐᵒᵖ (LinearMap.ker π.hom)
    let ιI : I ⟶ rightDual P₁ := ModuleCat.ofHom (LinearMap.ker π.hom).subtype
    let qI : rightDual P₀ ⟶ I :=
      ModuleCat.ofHom
        { toFun := fun φ => ⟨(rightDualMap f).hom φ, by
            change π.hom ((rightDualMap f).hom φ) = 0
            exact hom_eq_apply (cokernel.condition (rightDualMap f)) φ⟩
          map_add' := fun x y => Subtype.ext (map_add _ x y)
          map_smul' := fun a x => Subtype.ext (map_smul _ a x) }
    qI ≫ ιI = rightDualMap f ∧
    (ShortComplex.mk ιI π (by apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; exact x.2)).ShortExact ∧
    (ShortComplex.mk (rightDualMap g) qI (by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro (φ : M →ₗ[A] A); apply Subtype.ext
      change ((rightDualMap g ≫ rightDualMap f).hom φ) = 0
      rw [← rightDualMap_comp, h]; apply LinearMap.ext; intro x; change φ 0 = 0; exact map_zero φ)).ShortExact := by
  intro Tr π I ιI qI
  have hfac : qI ≫ ιI = rightDualMap f := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro φ; rfl
  have hSE1 : (ShortComplex.mk ιI π (by apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; exact x.2)).ShortExact :=
    shortExact_of_epi π
  haveI : Mono (rightDualMap g) := rightDualMap_mono_of_epi g
  have hqI_epi : Epi qI := by
    rw [ModuleCat.epi_iff_surjective]
    intro ⟨y, hy⟩
    have hexπ : (ShortComplex.mk (rightDualMap f) π (cokernel.condition (rightDualMap f))).Exact :=
      ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel (rightDualMap f))
    rcases (ShortComplex.moduleCat_exact_iff _).1 hexπ y hy with ⟨φ, hφ⟩
    exact ⟨φ, Subtype.ext hφ⟩
  have hSE2 : (ShortComplex.mk (rightDualMap g) qI (by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro (φ : M →ₗ[A] A); apply Subtype.ext
      change ((rightDualMap g ≫ rightDualMap f).hom φ) = 0
      rw [← rightDualMap_comp, h]; apply LinearMap.ext; intro x; change φ 0 = 0; exact map_zero φ)).ShortExact := by
    rw [shortExact_iff]
    refine ⟨(ModuleCat.mono_iff_injective _).1 inferInstance,
      (ModuleCat.epi_iff_surjective _).1 hqI_epi, ?_⟩
    intro φ hφ
    have hφ' : (rightDualMap f).hom φ = 0 := congrArg Subtype.val hφ
    exact (ShortComplex.moduleCat_exact_iff _).1 (rightDual_exact_of_rightExact f g h hex) φ hφ'
  exact ⟨hfac, hSE1, hSE2⟩

/-- Core characterization of `Ext¹(Tr M, A) = 0` for any finite projective presentation. -/
lemma ext1_tr_subsingleton_iff_evalLeft_mono
    {P₁ P₀ M : ModuleCat.{u} A} [Module.Finite A P₁] [Module.Finite A P₀]
    [Projective P₁] [Projective P₀]
    (f : P₁ ⟶ P₀) (g : P₀ ⟶ M) (h : f ≫ g = 0) [Epi g]
    (hex : (ShortComplex.mk f g h).Exact) :
    Subsingleton (Abelian.Ext.{u} (cokernel (rightDualMap f)) (ModuleCat.of Aᵐᵒᵖ A) 1) ↔
      Mono (evalLeft M) := by
  rcases presentation_dual_shortExacts f g h hex with ⟨hfac, hSE1, hSE2⟩
  set π := cokernel.π (rightDualMap f)
  set I := ModuleCat.of Aᵐᵒᵖ (LinearMap.ker π.hom)
  set ιI : I ⟶ rightDual P₁ := ModuleCat.ofHom (LinearMap.ker π.hom).subtype
  set qI : rightDual P₀ ⟶ I :=
    ModuleCat.ofHom
      { toFun := fun φ => ⟨(rightDualMap f).hom φ, hom_eq_apply (cokernel.condition (rightDualMap f)) φ⟩
        map_add' := fun x y => Subtype.ext (map_add _ x y)
        map_smul' := fun a x => Subtype.ext (map_smul _ a x) }
  haveI : Projective (rightDual P₁) := rightDual_projective
  haveI : IsIso (evalLeft P₁) := evalLeft_isIso_of_projective P₁
  haveI : IsIso (evalLeft P₀) := evalLeft_isIso_of_projective P₀
  let eP₁ := asIso (evalLeft P₁)
  let eP₀ := asIso (evalLeft P₀)
  haveI : Epi qI := hSE2.epi_g
  haveI : Mono (leftDualMap qI) := leftDualMap_mono_of_epi qI
  have hLD_ex := leftDual_exact_of_rightExact (rightDualMap g) qI _ hSE2.exact
  rw [ext1_subsingleton_iff_surj hSE1 (ModuleCat.of Aᵐᵒᵖ A)]
  constructor
  · intro hsurj
    rw [ModuleCat.mono_iff_injective, ← LinearMap.ker_eq_bot, eq_bot_iff]
    intro m hm
    have hsurjg := (ModuleCat.epi_iff_surjective g).1 inferInstance
    rcases hsurjg m with ⟨x₀, rfl⟩
    have hker : (leftDualMap (rightDualMap g)).hom ((evalLeft P₀).hom x₀) = 0 := by
      have hnat := hom_eq_apply (evalLeft_naturality g) x₀
      change (leftDualMap (rightDualMap g)).hom ((evalLeft P₀).hom x₀) = (evalLeft M).hom (g.hom x₀) at hnat
      rw [hnat]; exact hm
    rcases (ShortComplex.moduleCat_exact_iff _).1 hLD_ex ((evalLeft P₀).hom x₀) hker with ⟨α, hα⟩
    rcases hsurj (ModuleCat.ofHom α) with ⟨β, hβ⟩
    let x₁ : P₁ := eP₁.inv.hom β.hom
    have hx1 : (evalLeft P₁).hom x₁ = β.hom := hom_eq_apply eP₁.inv_hom_id β.hom
    have hfx : (evalLeft P₀).hom (f.hom x₁) = (evalLeft P₀).hom x₀ := by
      have hnat := hom_eq_apply (evalLeft_naturality f) x₁
      change (leftDualMap (rightDualMap f)).hom ((evalLeft P₁).hom x₁) = (evalLeft P₀).hom (f.hom x₁) at hnat
      have hfac_ap : (leftDualMap (rightDualMap f)).hom β.hom =
          (leftDualMap qI).hom ((leftDualMap ιI).hom β.hom) := by
        rw [← hom_comp_apply, ← leftDualMap_comp, hfac]
      rw [← hnat, hx1, hfac_ap]
      have hβ' : (leftDualMap ιI).hom β.hom = α := by
        ext z; exact hom_eq_apply hβ z
      rw [hβ', hα]
    have hfx0 : f.hom x₁ = x₀ := (ModuleCat.mono_iff_injective (evalLeft P₀)).1 inferInstance hfx
    rw [← hfx0]; exact hom_eq_apply h x₁
  · intro hmono α
    have hker : (leftDualMap (rightDualMap g)).hom ((leftDualMap qI).hom α.hom) = 0 := by
      rw [← hom_comp_apply, ← leftDualMap_comp]
      apply LinearMap.ext; intro (φ : M →ₗ[A] A)
      change α.hom ((rightDualMap g ≫ qI).hom φ) = 0
      have h0 : (rightDualMap g ≫ qI).hom φ = 0 := by
        apply Subtype.ext
        change (rightDualMap g ≫ rightDualMap f).hom φ = 0
        rw [← rightDualMap_comp, h]
        exact LinearMap.ext fun _ => map_zero φ
      rw [h0, map_zero]
    let x₀ : P₀ := eP₀.inv.hom ((leftDualMap qI).hom α.hom)
    have hx₀ : (evalLeft P₀).hom x₀ = (leftDualMap qI).hom α.hom :=
      hom_eq_apply eP₀.inv_hom_id ((leftDualMap qI).hom α.hom)
    have hgx₀ : g.hom x₀ = 0 := by
      have hev : (evalLeft M).hom (g.hom x₀) = 0 := by
        have hnat := hom_eq_apply (evalLeft_naturality g) x₀
        change (leftDualMap (rightDualMap g)).hom ((evalLeft P₀).hom x₀) = (evalLeft M).hom (g.hom x₀) at hnat
        rw [← hnat, hx₀]; exact hker
      exact (ModuleCat.mono_iff_injective (evalLeft M)).1 hmono (by rw [hev, map_zero])
    rcases (ShortComplex.moduleCat_exact_iff _).1 hex x₀ hgx₀ with ⟨x₁, hx₁⟩
    let β : rightDual P₁ ⟶ ModuleCat.of Aᵐᵒᵖ A := ModuleCat.ofHom ((evalLeft P₁).hom x₁)
    refine ⟨β, ?_⟩
    have heq : (leftDualMap qI).hom ((leftDualMap ιI).hom β.hom) = (leftDualMap qI).hom α.hom := by
      rw [← hom_comp_apply, ← leftDualMap_comp, hfac]
      change (leftDualMap (rightDualMap f)).hom ((evalLeft P₁).hom x₁) = _
      have hnat := hom_eq_apply (evalLeft_naturality f) x₁
      change (leftDualMap (rightDualMap f)).hom ((evalLeft P₁).hom x₁) = (evalLeft P₀).hom (f.hom x₁) at hnat
      rw [hnat, hx₁, hx₀]
    have hαeq : (leftDualMap ιI).hom β.hom = α.hom :=
      (ModuleCat.mono_iff_injective (leftDualMap qI)).1 inferInstance heq
    apply ModuleCat.hom_ext; exact hαeq

/-- **Lemma A:** A finitely generated `A`-module is `1`-torsionfree iff it embeds into a f.g. projective. -/
lemma isNTorsionfree_one_iff_embeds_proj (K : Type u) [Field K] [Algebra K A] [FiniteDimensional K A]
    (M : ModuleCat.{u} A) [Module.Finite A M] :
    IsNTorsionfree 1 M ↔
      ∃ (Q : ModuleCat.{u} A) (ι : M ⟶ Q), Module.Finite A Q ∧ Projective Q ∧ Mono ι := by
  constructor
  · rintro ⟨P₁, P₀, f, g, h, hfin1, hfin0, hproj1, hproj0, hepi, hex, hext⟩
    haveI : Mono (evalLeft M) :=
      (ext1_tr_subsingleton_iff_evalLeft_mono f g h hex).1 (hext 1 (by omega) le_rfl)
    haveI : Module.Finite Aᵐᵒᵖ (rightDual M) := rightDual_finite K M
    rcases exists_op_finite_free_surj (rightDual M) with ⟨r, p, hp⟩
    haveI : Mono (leftDualMap p) := leftDualMap_mono_of_epi p
    haveI : Projective (leftDual (ModuleCat.of Aᵐᵒᵖ (Fin r → A))) :=
      Projective.of_iso (leftDualFinFreeIso r).symm (projective_fin_free r)
    haveI : Module.Finite A (leftDual (ModuleCat.of Aᵐᵒᵖ (Fin r → A))) :=
      Module.Finite.equiv (leftDualFinFreeIso r).symm.toLinearEquiv
    exact ⟨leftDual (ModuleCat.of Aᵐᵒᵖ (Fin r → A)), evalLeft M ≫ leftDualMap p,
      inferInstance, inferInstance, mono_comp _ _⟩
  · rintro ⟨Q, ι, hfinQ, hprojQ, hmonoι⟩
    haveI : Mono (evalLeft M) := evalLeft_mono_of_embeds_proj ι
    rcases exists_finite_free_surj M with ⟨r₀, g, hg⟩
    let K₀ := ModuleCat.of A (LinearMap.ker g.hom)
    let j₀ : K₀ ⟶ ModuleCat.of A (Fin r₀ → A) := ModuleCat.ofHom (LinearMap.ker g.hom).subtype
    haveI : Mono j₀ := (ModuleCat.mono_iff_injective j₀).2 Subtype.val_injective
    haveI : Module.Finite A K₀ := moduleFinite_of_mono K j₀
    rcases exists_finite_free_surj K₀ with ⟨r₁, p₁, hp₁⟩
    let f : ModuleCat.of A (Fin r₁ → A) ⟶ ModuleCat.of A (Fin r₀ → A) := p₁ ≫ j₀
    have hfg : f ≫ g = 0 := by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; exact (p₁.hom x).2
    have hex : (ShortComplex.mk f g hfg).Exact := by
      rw [ShortComplex.moduleCat_exact_iff]
      intro x hx
      rcases (ModuleCat.epi_iff_surjective p₁).1 hp₁ ⟨x, hx⟩ with ⟨y, hy⟩
      exact ⟨y, congrArg Subtype.val hy⟩
    refine ⟨ModuleCat.of A (Fin r₁ → A), ModuleCat.of A (Fin r₀ → A), f, g, hfg,
      inferInstance, inferInstance, projective_fin_free r₁, projective_fin_free r₀, hg, hex, ?_⟩
    intro i hi1 hi2
    have hi : i = 1 := by omega
    subst hi
    exact (ext1_tr_subsingleton_iff_evalLeft_mono f g hfg hex).2 inferInstance

/-! ## Section 4: `k`-Syzygy Predicate and Lemma B (`IsNTorsionfree n M → IsKSyzygy n M`) -/

/-- `M` admits a `k`-step exact coresolution by finitely generated projectives. -/
def IsKSyzygy : ℕ → ModuleCat.{u} A → Prop
  | 0, _ => True
  | k + 1, M =>
      ∃ (Q L : ModuleCat.{u} A) (ι : M ⟶ Q) (π : Q ⟶ L) (h : ι ≫ π = 0),
        Module.Finite A Q ∧ Projective Q ∧ Module.Finite A L ∧
        (ShortComplex.mk ι π h).ShortExact ∧ IsKSyzygy k L

lemma isKSyzygy_of_iso {k : ℕ} {M M' : ModuleCat.{u} A} (e : M ≅ M') :
    IsKSyzygy k M' → IsKSyzygy k M := by
  cases k with
  | zero => intro _; trivial
  | succ k =>
    rintro ⟨Q, L, ι, π, h, hfinQ, hprojQ, hfinL, hSE, hL⟩
    refine ⟨Q, L, e.hom ≫ ι, π, by rw [Category.assoc, h, comp_zero], hfinQ, hprojQ, hfinL, ?_, hL⟩
    haveI : Mono ι := hSE.mono_f
    rw [shortExact_iff]
    refine ⟨(ModuleCat.mono_iff_injective (e.hom ≫ ι)).1 (mono_comp e.hom ι),
      (ModuleCat.epi_iff_surjective π).1 hSE.epi_g, ?_⟩
    intro x hx
    rcases (ShortComplex.moduleCat_exact_iff _).1 hSE.exact x hx with ⟨y, rfl⟩
    exact ⟨e.inv.hom y, by
      change ι.hom (e.hom.hom (e.inv.hom y)) = ι.hom y
      rw [← hom_comp_apply e.inv e.hom, e.inv_hom_id]; rfl⟩

/-- For `k ≥ 2` and f.g. `N : mod Aᵐᵒᵖ`, `Ext^i(N, A) = 0` (`1 ≤ i ≤ k - 2`) implies `IsKSyzygy k (leftDual N)`. -/
lemma isKSyzygy_leftDual (K : Type u) [Field K] [Algebra K A] [FiniteDimensional K A] :
    ∀ (k : ℕ), 2 ≤ k → ∀ (N : ModuleCat.{u} Aᵐᵒᵖ) [Module.Finite Aᵐᵒᵖ N],
      (∀ i : ℕ, 0 < i → i ≤ k - 2 → Subsingleton (Abelian.Ext.{u} N (ModuleCat.of Aᵐᵒᵖ A) i)) →
      IsKSyzygy k (leftDual N) := by
  haveI : FiniteDimensional K Aᵐᵒᵖ := finiteDimensional_op K
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
    intro hk N hfinN hext
    rcases exists_op_finite_free_surj N with ⟨r₀, p₀, hp₀⟩
    let K₀ := ModuleCat.of Aᵐᵒᵖ (LinearMap.ker p₀.hom)
    let j₀ : K₀ ⟶ ModuleCat.of Aᵐᵒᵖ (Fin r₀ → A) := ModuleCat.ofHom (LinearMap.ker p₀.hom).subtype
    have hSE0 : (ShortComplex.mk j₀ p₀ (by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; exact x.2)).ShortExact :=
      shortExact_of_epi p₀
    haveI : Mono j₀ := hSE0.mono_f
    haveI : Module.Finite Aᵐᵒᵖ (ModuleCat.of Aᵐᵒᵖ (Fin r₀ → A)) := finite_op_fin_free r₀
    haveI : Projective (ModuleCat.of Aᵐᵒᵖ (Fin r₀ → A)) := projective_op_fin_free r₀
    haveI : Module.Finite Aᵐᵒᵖ K₀ := moduleFinite_of_mono K j₀
    haveI : Module.Finite A (leftDual (ModuleCat.of Aᵐᵒᵖ (Fin r₀ → A))) :=
      Module.Finite.equiv (leftDualFinFreeIso r₀).symm.toLinearEquiv
    haveI : Projective (leftDual (ModuleCat.of Aᵐᵒᵖ (Fin r₀ → A))) :=
      Projective.of_iso (leftDualFinFreeIso r₀).symm (projective_fin_free r₀)
    haveI : Mono (leftDualMap p₀) := leftDualMap_mono_of_epi p₀
    have hexLD := leftDual_exact_of_rightExact j₀ p₀ _ hSE0.exact
    by_cases hk2 : k = 1
    · subst hk2
      let L := ModuleCat.of A (LinearMap.range (leftDualMap j₀).hom)
      let π : leftDual (ModuleCat.of Aᵐᵒᵖ (Fin r₀ → A)) ⟶ L :=
        ModuleCat.ofHom (LinearMap.rangeRestrict (leftDualMap j₀).hom)
      let incl : L ⟶ leftDual K₀ := ModuleCat.ofHom (LinearMap.range (leftDualMap j₀).hom).subtype
      haveI : Mono incl := (ModuleCat.mono_iff_injective incl).2 Subtype.val_injective
      have hEpiπ : Epi π := (ModuleCat.epi_iff_surjective π).2 fun ⟨y, x, hx⟩ => ⟨x, Subtype.ext hx⟩
      haveI : Module.Finite A L := moduleFinite_of_epi K π
      have hSE_L : (ShortComplex.mk (leftDualMap p₀) π (by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro ψ; apply Subtype.ext
          change (leftDualMap j₀).hom ((leftDualMap p₀).hom ψ) = 0
          rw [← hom_comp_apply, ← leftDualMap_comp]
          ext x; change ψ (p₀.hom x.1) = 0; rw [x.2, map_zero])).ShortExact := by
        rw [shortExact_iff]
        refine ⟨(ModuleCat.mono_iff_injective _).1 inferInstance,
          (ModuleCat.epi_iff_surjective _).1 hEpiπ, ?_⟩
        intro φ hφ
        have hφ' : (leftDualMap j₀).hom φ = 0 := congrArg Subtype.val hφ
        exact (ShortComplex.moduleCat_exact_iff _).1 hexLD φ hφ'
      rcases exists_op_finite_free_surj K₀ with ⟨r₁, p₁, hp₁⟩
      haveI : Mono (leftDualMap p₁) := leftDualMap_mono_of_epi p₁
      let ιL : L ⟶ leftDual (ModuleCat.of Aᵐᵒᵖ (Fin r₁ → A)) := incl ≫ leftDualMap p₁
      haveI : Mono ιL := mono_comp incl (leftDualMap p₁)
      haveI : Module.Finite A (leftDual (ModuleCat.of Aᵐᵒᵖ (Fin r₁ → A))) :=
        Module.Finite.equiv (leftDualFinFreeIso r₁).symm.toLinearEquiv
      haveI : Projective (leftDual (ModuleCat.of Aᵐᵒᵖ (Fin r₁ → A))) :=
        Projective.of_iso (leftDualFinFreeIso r₁).symm (projective_fin_free r₁)
      let Q₂ := ModuleCat.of A ((leftDual (ModuleCat.of Aᵐᵒᵖ (Fin r₁ → A))) ⧸ LinearMap.range ιL.hom)
      let π₂ : leftDual (ModuleCat.of Aᵐᵒᵖ (Fin r₁ → A)) ⟶ Q₂ :=
        ModuleCat.ofHom (LinearMap.range ιL.hom).mkQ
      have hSE_L2 : (ShortComplex.mk ιL π₂ (by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
          exact (Submodule.Quotient.mk_eq_zero _).2 ⟨x, rfl⟩)).ShortExact :=
        shortExact_of_mono ιL
      haveI : Epi π₂ := hSE_L2.epi_g
      haveI : Module.Finite A Q₂ := moduleFinite_of_epi K π₂
      refine ⟨leftDual (ModuleCat.of Aᵐᵒᵖ (Fin r₀ → A)), L, leftDualMap p₀, π, _,
        inferInstance, inferInstance, inferInstance, hSE_L, ?_⟩
      exact ⟨leftDual (ModuleCat.of Aᵐᵒᵖ (Fin r₁ → A)), Q₂, ιL, π₂, _,
        inferInstance, inferInstance, inferInstance, hSE_L2, trivial⟩
    · have hkge2 : 2 ≤ k := by omega
      have hExt1 : Subsingleton (Abelian.Ext.{u} N (ModuleCat.of Aᵐᵒᵖ A) 1) :=
        hext 1 (by omega) (by omega)
      have hsurj : Epi (leftDualMap j₀) := by
        rw [ModuleCat.epi_iff_surjective]
        intro α
        rcases (ext1_subsingleton_iff_surj hSE0 (ModuleCat.of Aᵐᵒᵖ A)).1 hExt1 (ModuleCat.ofHom α) with ⟨β, hβ⟩
        exact ⟨β.hom, by ext x; exact hom_eq_apply hβ x⟩
      have hSE_LD : (ShortComplex.mk (leftDualMap p₀) (leftDualMap j₀) (by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro ψ; ext x
          change ψ (p₀.hom x.1) = 0; rw [x.2, map_zero])).ShortExact := by
        rw [shortExact_iff]
        exact ⟨(ModuleCat.mono_iff_injective _).1 inferInstance,
          (ModuleCat.epi_iff_surjective _).1 hsurj,
          (ShortComplex.moduleCat_exact_iff _).1 hexLD⟩
      haveI : Module.Finite A (leftDual K₀) := leftDual_finite K K₀
      have hK0_ext : ∀ i : ℕ, 0 < i → i ≤ k - 2 →
          Subsingleton (Abelian.Ext.{u} K₀ (ModuleCat.of Aᵐᵒᵖ A) i) := fun i hi1 hi2 =>
        (ext_succ_subsingleton_iff hSE0 (ModuleCat.of Aᵐᵒᵖ A) hi1).1 (hext (i + 1) (by omega) (by omega))
      exact ⟨leftDual (ModuleCat.of Aᵐᵒᵖ (Fin r₀ → A)), leftDual K₀, leftDualMap p₀, leftDualMap j₀, _,
        inferInstance, inferInstance, inferInstance, hSE_LD, ih hkge2 K₀ hK0_ext⟩

/-- **Lemma B:** Every `n`-torsionfree finitely generated module is an `n`-syzygy (`IsKSyzygy n M`). -/
lemma isKSyzygy_of_isNTorsionfree (K : Type u) [Field K] [Algebra K A] [FiniteDimensional K A]
    {n : ℕ} {M : ModuleCat.{u} A} [Module.Finite A M] (h : IsNTorsionfree n M) :
    IsKSyzygy n M := by
  rcases n with _ | n
  · trivial
  · rcases n with _ | n
    · have h1 : IsNTorsionfree 1 M := h
      rcases (isNTorsionfree_one_iff_embeds_proj K M).1 h1 with ⟨Q, ι, hfinQ, hprojQ, hmonoι⟩
      let L := ModuleCat.of A (Q ⧸ LinearMap.range ι.hom)
      let π : Q ⟶ L := ModuleCat.ofHom (LinearMap.range ι.hom).mkQ
      have hSE : (ShortComplex.mk ι π (by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
          exact (Submodule.Quotient.mk_eq_zero _).2 ⟨x, rfl⟩)).ShortExact :=
        shortExact_of_mono ι
      haveI : Epi π := hSE.epi_g
      haveI : Module.Finite A L := moduleFinite_of_epi K π
      exact ⟨Q, L, ι, π, _, hfinQ, hprojQ, inferInstance, hSE, trivial⟩
    · rcases h with ⟨P₁, P₀, f, g, hfg, hfin1, hfin0, hproj1, hproj0, hepi, hex, hext⟩
      rcases presentation_dual_shortExacts f g hfg hex with ⟨hfac, hSE1, hSE2⟩
      haveI : Projective (rightDual P₁) := rightDual_projective
      haveI : Projective (rightDual P₀) := rightDual_projective
      haveI : IsIso (evalLeft P₀) := evalLeft_isIso_of_projective P₀
      haveI : Mono (evalLeft M) :=
        (ext1_tr_subsingleton_iff_evalLeft_mono f g hfg hex).1 (hext 1 (by omega) (by omega))
      have hExt1_I : Subsingleton (Abelian.Ext.{u} (ModuleCat.of Aᵐᵒᵖ (LinearMap.ker (cokernel.π (rightDualMap f)).hom))
          (ModuleCat.of Aᵐᵒᵖ A) 1) :=
        (ext_succ_subsingleton_iff hSE1 (ModuleCat.of Aᵐᵒᵖ A) (by omega)).1 (hext 2 (by omega) (by omega))
      have hEpi_ev : Epi (evalLeft M) := by
        rw [ModuleCat.epi_iff_surjective]
        intro γ
        rcases (ext1_subsingleton_iff_surj hSE2 (ModuleCat.of Aᵐᵒᵖ A)).1 hExt1_I (ModuleCat.ofHom γ) with ⟨δ, hδ⟩
        let eP₀ := asIso (evalLeft P₀)
        refine ⟨g.hom (eP₀.inv.hom δ.hom), ?_⟩
        have hnat := hom_eq_apply (evalLeft_naturality g) (eP₀.inv.hom δ.hom)
        change (leftDualMap (rightDualMap g)).hom ((evalLeft P₀).hom (eP₀.inv.hom δ.hom)) =
          (evalLeft M).hom (g.hom (eP₀.inv.hom δ.hom)) at hnat
        have hinv : (evalLeft P₀).hom (eP₀.inv.hom δ.hom) = δ.hom := by
          change (eP₀.inv ≫ eP₀.hom).hom δ.hom = δ.hom
          rw [eP₀.inv_hom_id]; rfl
        rw [← hnat, hinv]
        apply LinearMap.ext; intro φ; exact hom_eq_apply hδ φ
      haveI : IsIso (evalLeft M) := isIso_of_mono_of_epi (evalLeft M)
      haveI : Module.Finite Aᵐᵒᵖ (rightDual M) := rightDual_finite K M
      have hMstar_ext : ∀ i : ℕ, 0 < i → i ≤ (n + 2) - 2 →
          Subsingleton (Abelian.Ext.{u} (rightDual M) (ModuleCat.of Aᵐᵒᵖ A) i) := fun i hi1 hi2 => by
        have h1 := (ext_succ_subsingleton_iff hSE1 (ModuleCat.of Aᵐᵒᵖ A) (d := i + 1) (by omega)).1
          (hext (i + 2) (by omega) (by omega))
        exact (ext_succ_subsingleton_iff hSE2 (ModuleCat.of Aᵐᵒᵖ A) hi1).1 h1
      have hks : IsKSyzygy (n + 2) (leftDual (rightDual M)) :=
        isKSyzygy_leftDual K (n + 2) (by omega) (rightDual M) hMstar_ext
      exact isKSyzygy_of_iso (asIso (evalLeft M)) hks

end TorsionFreeBridge

end MO289656.TorsionFree

/-!
# Existence of Almost Split Sequences Starting at Non-Injective Indecomposable Projectives

Clean-room module for `mo-289656`:
- `evalRight` and `dualBack`: reflexivity between f.g. projectives in `mod Aᵐᵒᵖ` and `mod A`.
- Dual-basis pairing `pair R M : (leftDual R ⟶ M) ≃ₗ[K] ((M ⟶ kDualOp K R) →ₗ[K] K)`.
- Exactness of `kDualOp` on right-exact sequences.
- Indecomposability of `Tr(D(P)) = coker(leftDualMap q)` for a minimal projective presentation of `kDual K P`.
- Pushout construction of `0 → P → X → Tr(D(P)) → 0` and proof of `IsAlmostSplit`.
-/

namespace MO289656.ARExistence

open CategoryTheory CategoryTheory.Limits OMA.S_mo_289656 MO289656.FinDimAlg MO289656.TorsionFree
open scoped Classical

universe u

variable {A : Type u} [Ring A]

/-! ## Section 1: Reflexivity `evalRight` and `dualBack` for F.G. Projectives in `mod Aᵐᵒᵖ` -/

section EvalRight

/-- Canonical evaluation `R ⟶ rightDual (leftDual R)` for `R : ModuleCat.{u} Aᵐᵒᵖ`. -/
def evalRight (R : ModuleCat.{u} Aᵐᵒᵖ) : R ⟶ rightDual (leftDual R) :=
  ModuleCat.ofHom
    { toFun := fun x =>
        { toFun := fun ψ => ψ x
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      map_add' := fun x y => LinearMap.ext fun ψ => map_add ψ x y
      map_smul' := fun a x => LinearMap.ext fun ψ => map_smul ψ a x }

lemma evalRight_naturality {R₁ R₂ : ModuleCat.{u} Aᵐᵒᵖ} (h : R₁ ⟶ R₂) :
    evalRight R₁ ≫ rightDualMap (leftDualMap h) = h ≫ evalRight R₂ := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; apply LinearMap.ext; intro ψ; rfl

lemma evalRight_isIso_fin_free (r : ℕ) :
    IsIso (evalRight (ModuleCat.of Aᵐᵒᵖ (Fin r → A))) := by
  let invHom : rightDual (leftDual (ModuleCat.of Aᵐᵒᵖ (Fin r → A))) ⟶
      ModuleCat.of Aᵐᵒᵖ (Fin r → A) :=
    ModuleCat.ofHom
      { toFun := fun (Φ : leftDual (ModuleCat.of Aᵐᵒᵖ (Fin r → A)) →ₗ[A] A) i =>
          Φ (LinearMap.proj (R := Aᵐᵒᵖ) (φ := fun _ : Fin r => (ModuleCat.of Aᵐᵒᵖ A : Type u)) i)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  refine ⟨⟨invHom, ?_, ?_⟩⟩
  · apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; funext i; rfl
  · apply ModuleCat.hom_ext; apply LinearMap.ext
    intro (Φ : leftDual (ModuleCat.of Aᵐᵒᵖ (Fin r → A)) →ₗ[A] A)
    apply LinearMap.ext; intro ψ
    let ei : Fin r → leftDual (ModuleCat.of Aᵐᵒᵖ (Fin r → A)) :=
      fun i => LinearMap.proj (R := Aᵐᵒᵖ) (φ := fun _ : Fin r => (ModuleCat.of Aᵐᵒᵖ A : Type u)) i
    change ψ (fun i => Φ (ei i)) = Φ ψ
    have hψ : ψ = ∑ i : Fin r, ψ (Pi.single i 1) • ei i := by
      apply LinearMap.ext; intro y
      rw [LinearMap.sum_apply]
      have h1 : ∀ i : Fin r, (ψ (Pi.single i 1) • ei i) y = ψ (Pi.single i (y i)) := fun i => by
        change ψ (Pi.single i 1) * y i = ψ (Pi.single i (y i))
        have hsm : ψ (Pi.single i 1) * y i = MulOpposite.op (y i) • ψ (Pi.single i 1) := rfl
        rw [hsm, ← map_smul]; congr 1; ext j
        change (Pi.single i (1 : A) : Fin r → A) j * y i = (Pi.single i (y i) : Fin r → A) j
        by_cases h : j = i
        · subst h; simp
        · simp [Pi.single_eq_of_ne h]
      simp_rw [h1, ← map_sum]
      congr 1; ext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro i _ hij; exact Pi.single_eq_of_ne (Ne.symm hij) _
      · intro h; exact (h (Finset.mem_univ j)).elim
    conv_rhs => rw [hψ]
    rw [map_sum]
    have h2 : ∀ i : Fin r, Φ (ψ (Pi.single i 1) • ei i) = ψ (Pi.single i (Φ (ei i))) := fun i => by
      rw [map_smul]
      change ψ (Pi.single i 1) * Φ (ei i) = ψ (Pi.single i (Φ (ei i)))
      have hsm : ψ (Pi.single i 1) * Φ (ei i) = MulOpposite.op (Φ (ei i)) • ψ (Pi.single i 1) := rfl
      rw [hsm, ← map_smul]; congr 1; ext j
      change (Pi.single i (1 : A) : Fin r → A) j * Φ (ei i) = (Pi.single i (Φ (ei i)) : Fin r → A) j
      by_cases h : j = i
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]
    simp_rw [h2, ← map_sum]
    congr 1; ext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hij; exact Pi.single_eq_of_ne (Ne.symm hij) _
    · intro h; exact (h (Finset.mem_univ j)).elim

lemma evalRight_isIso_of_projective (R : ModuleCat.{u} Aᵐᵒᵖ)
    [Module.Finite Aᵐᵒᵖ R] [Projective R] : IsIso (evalRight R) := by
  rcases exists_op_finite_free_surj R with ⟨r, p, hp⟩
  let s : R ⟶ ModuleCat.of Aᵐᵒᵖ (Fin r → A) := Projective.factorThru (𝟙 R) p
  have hsp : s ≫ p = 𝟙 R := Projective.factorThru_comp (𝟙 R) p
  haveI : IsIso (evalRight (ModuleCat.of Aᵐᵒᵖ (Fin r → A))) := evalRight_isIso_fin_free r
  let eF := asIso (evalRight (ModuleCat.of Aᵐᵒᵖ (Fin r → A)))
  refine ⟨⟨rightDualMap (leftDualMap s) ≫ eF.inv ≫ p, ?_, ?_⟩⟩
  · rw [← Category.assoc, ← Category.assoc, evalRight_naturality, Category.assoc,
      Category.assoc s, ← Category.assoc (evalRight (ModuleCat.of Aᵐᵒᵖ (Fin r → A))),
      show evalRight (ModuleCat.of Aᵐᵒᵖ (Fin r → A)) ≫ eF.inv = 𝟙 _ from eF.hom_inv_id,
      Category.id_comp, hsp]
  · rw [Category.assoc, Category.assoc, ← evalRight_naturality p,
      ← Category.assoc eF.inv,
      show eF.inv ≫ evalRight (ModuleCat.of Aᵐᵒᵖ (Fin r → A)) = 𝟙 _ from eF.inv_hom_id,
      Category.id_comp, ← rightDualMap_comp, ← leftDualMap_comp, hsp, leftDualMap_id, rightDualMap_id]

/-- Contravariant equivalence inverse to `leftDualMap` on f.g. projectives in `mod Aᵐᵒᵖ`. -/
noncomputable def dualBack {R₀ R₁ : ModuleCat.{u} Aᵐᵒᵖ}
    [Module.Finite Aᵐᵒᵖ R₀] [Projective R₀] [Module.Finite Aᵐᵒᵖ R₁] [Projective R₁]
    (f : leftDual R₁ ⟶ leftDual R₀) : R₀ ⟶ R₁ :=
  haveI : IsIso (evalRight R₁) := evalRight_isIso_of_projective R₁
  evalRight R₀ ≫ rightDualMap f ≫ (asIso (evalRight R₁)).inv

lemma dualBack_leftDualMap {R₀ R₁ : ModuleCat.{u} Aᵐᵒᵖ}
    [Module.Finite Aᵐᵒᵖ R₀] [Projective R₀] [Module.Finite Aᵐᵒᵖ R₁] [Projective R₁]
    (h : R₀ ⟶ R₁) : dualBack (leftDualMap h) = h := by
  haveI : IsIso (evalRight R₁) := evalRight_isIso_of_projective R₁
  unfold dualBack
  rw [← Category.assoc, evalRight_naturality, Category.assoc,
    show evalRight R₁ ≫ (asIso (evalRight R₁)).inv = 𝟙 R₁ from (asIso (evalRight R₁)).hom_inv_id,
    Category.comp_id]

lemma leftDualMap_dualBack {R₀ R₁ : ModuleCat.{u} Aᵐᵒᵖ}
    [Module.Finite Aᵐᵒᵖ R₀] [Projective R₀] [Module.Finite Aᵐᵒᵖ R₁] [Projective R₁]
    (f : leftDual R₁ ⟶ leftDual R₀) : leftDualMap (dualBack f) = f := by
  haveI : IsIso (evalRight R₁) := evalRight_isIso_of_projective R₁
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro ψ; apply LinearMap.ext; intro x
  change ψ ((dualBack f).hom x) = (f.hom ψ) x
  have h1 : (evalRight R₁).hom ((dualBack f).hom x) = (rightDualMap f).hom ((evalRight R₀).hom x) := by
    unfold dualBack
    rw [← hom_comp_apply, Category.assoc, Category.assoc,
      show (asIso (evalRight R₁)).inv ≫ evalRight R₁ = 𝟙 _ from (asIso (evalRight R₁)).inv_hom_id,
      Category.comp_id]
    rfl
  exact LinearMap.congr_fun h1 ψ

lemma dualBack_id (R : ModuleCat.{u} Aᵐᵒᵖ) [Module.Finite Aᵐᵒᵖ R] [Projective R] :
    dualBack (𝟙 (leftDual R)) = 𝟙 R := by
  rw [← leftDualMap_id, dualBack_leftDualMap]

lemma dualBack_zero {R₀ R₁ : ModuleCat.{u} Aᵐᵒᵖ}
    [Module.Finite Aᵐᵒᵖ R₀] [Projective R₀] [Module.Finite Aᵐᵒᵖ R₁] [Projective R₁] :
    dualBack (0 : leftDual R₁ ⟶ leftDual R₀) = 0 := by
  haveI : IsIso (evalRight R₁) := evalRight_isIso_of_projective R₁
  unfold dualBack
  have h0 : rightDualMap (0 : leftDual R₁ ⟶ leftDual R₀) = 0 := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro (φ : leftDual R₀ →ₗ[A] A)
    apply LinearMap.ext; intro ψ; exact map_zero φ
  rw [h0, zero_comp, comp_zero]

lemma dualBack_comp {R₀ R₁ R₂ : ModuleCat.{u} Aᵐᵒᵖ}
    [Module.Finite Aᵐᵒᵖ R₀] [Projective R₀] [Module.Finite Aᵐᵒᵖ R₁] [Projective R₁]
    [Module.Finite Aᵐᵒᵖ R₂] [Projective R₂]
    (f : leftDual R₂ ⟶ leftDual R₁) (g : leftDual R₁ ⟶ leftDual R₀) :
    dualBack (f ≫ g) = dualBack g ≫ dualBack f := by
  haveI : IsIso (evalRight R₁) := evalRight_isIso_of_projective R₁
  haveI : IsIso (evalRight R₂) := evalRight_isIso_of_projective R₂
  unfold dualBack
  rw [rightDualMap_comp]
  have hcancel : (asIso (evalRight R₁)).inv ≫ evalRight R₁ = 𝟙 _ := (asIso (evalRight R₁)).inv_hom_id
  simp only [Category.assoc]
  rw [← Category.assoc (asIso (evalRight R₁)).inv (evalRight R₁), hcancel, Category.id_comp]

lemma dualBack_add {R₀ R₁ : ModuleCat.{u} Aᵐᵒᵖ}
    [Module.Finite Aᵐᵒᵖ R₀] [Projective R₀] [Module.Finite Aᵐᵒᵖ R₁] [Projective R₁]
    (f g : leftDual R₁ ⟶ leftDual R₀) :
    dualBack (f + g) = dualBack f + dualBack g := by
  haveI : IsIso (evalRight R₁) := evalRight_isIso_of_projective R₁
  unfold dualBack
  have hadd : rightDualMap (f + g) = rightDualMap f + rightDualMap g := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro (φ : leftDual R₀ →ₗ[A] A)
    apply LinearMap.ext; intro ψ; exact map_add φ _ _
  rw [hadd, Preadditive.add_comp, Preadditive.comp_add]

lemma dualBack_sub {R₀ R₁ : ModuleCat.{u} Aᵐᵒᵖ}
    [Module.Finite Aᵐᵒᵖ R₀] [Projective R₀] [Module.Finite Aᵐᵒᵖ R₁] [Projective R₁]
    (f g : leftDual R₁ ⟶ leftDual R₀) :
    dualBack (f - g) = dualBack f - dualBack g := by
  haveI : IsIso (evalRight R₁) := evalRight_isIso_of_projective R₁
  unfold dualBack
  have hsub : rightDualMap (f - g) = rightDualMap f - rightDualMap g := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro (φ : leftDual R₀ →ₗ[A] A)
    apply LinearMap.ext; intro ψ; exact map_sub φ _ _
  rw [hsub, Preadditive.sub_comp, Preadditive.comp_sub]

end EvalRight

/-! ## Section 2: Exactness of `kDualOp` and the Dual-Basis Natural Isomorphism -/

section DualBasisPairing

variable (K : Type u) [Field K] [Algebra K A]

/-- `K`-module structure on `M ⟶ N` via `algebraMap K A`. -/
def homKMod (M N : ModuleCat.{u} A) : Module K (M ⟶ N) where
  smul c f := ModuleCat.ofHom
    { toFun := fun x => algebraMap K A c • f.hom x
      map_add' := fun x y => by rw [map_add, smul_add]
      map_smul' := fun a x => by
        rw [map_smul, ← mul_smul, Algebra.commutes, mul_smul]; rfl }
  one_smul f := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    change algebraMap K A 1 • f.hom x = f.hom x; rw [map_one, one_smul]
  mul_smul c d f := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    change algebraMap K A (c * d) • f.hom x = algebraMap K A c • (algebraMap K A d • f.hom x)
    rw [map_mul, mul_smul]
  smul_zero c := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    change algebraMap K A c • (0 : N) = 0; exact smul_zero _
  smul_add c f g := by apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; exact smul_add _ _ _
  add_smul c d f := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    change algebraMap K A (c + d) • f.hom x = algebraMap K A c • f.hom x + algebraMap K A d • f.hom x
    rw [map_add, add_smul]
  zero_smul f := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    change algebraMap K A 0 • f.hom x = 0; rw [map_zero, zero_smul]

lemma finiteDimensional_hom [FiniteDimensional K A] (M N : ModuleCat.{u} A)
    [Module.Finite A M] [Module.Finite A N] :
    @FiniteDimensional K (M ⟶ N) _ _ (homKMod K M N) := by
  letI : Module K (M ⟶ N) := homKMod K M N
  letI : Module K M := kMod K M
  letI : Module K N := kMod K N
  have : FiniteDimensional K M := finiteDimensionalK_of_moduleFinite K M
  have : FiniteDimensional K N := finiteDimensionalK_of_moduleFinite K N
  let incl : (M ⟶ N) →ₗ[K] (M →ₗ[K] N) :=
    { toFun := fun f => homToKLinear K f
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective incl := fun f g h => by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; exact LinearMap.congr_fun h x
  exact Module.Finite.of_injective incl hinj

/-- `kDualOp K` is exact on right-exact sequences `N₁ → N₂ ↠ N₃ → 0` in `mod Aᵐᵒᵖ`. -/
lemma kDualOp_exact_of_rightExact {N₁ N₂ N₃ : ModuleCat.{u} Aᵐᵒᵖ}
    (f : N₁ ⟶ N₂) (g : N₂ ⟶ N₃) (h : f ≫ g = 0) [Epi g]
    (hex : (ShortComplex.mk f g h).Exact) :
    (ShortComplex.mk (kDualOpMap K g) (kDualOpMap K f)
      (by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro φ; apply KDualOp.ext; intro x
        change φ.toFun ((f ≫ g).hom x) = 0
        rw [h]; exact φ.map_zero)).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro φ hφ
  have hsurj := (ModuleCat.epi_iff_surjective g).1 inferInstance
  have hker : ∀ x : N₂, g.hom x = 0 → φ.toFun x = 0 := by
    intro x hx
    rcases (ShortComplex.moduleCat_exact_iff _).1 hex x hx with ⟨w, rfl⟩
    exact congrArg (fun ψ : KDualOp K N₁ => ψ.toFun w) hφ
  let ψ : KDualOp K N₃ :=
    { toFun := fun z => φ.toFun (Classical.choose (hsurj z))
      map_add' := fun z₁ z₂ => by
        have hd : g.hom (Classical.choose (hsurj (z₁ + z₂)) -
            (Classical.choose (hsurj z₁) + Classical.choose (hsurj z₂))) = 0 := by
          rw [map_sub, map_add, Classical.choose_spec (hsurj _),
            Classical.choose_spec (hsurj _), Classical.choose_spec (hsurj _), sub_self]
        have hz := hker _ hd
        have hsub : ∀ u v : N₂, φ.toFun (u - v) = φ.toFun u - φ.toFun v := fun u v => by
          have h1 := φ.map_add' (u - v) v
          rw [sub_add_cancel] at h1
          exact eq_sub_of_add_eq h1.symm
        rw [hsub, φ.map_add', sub_eq_zero] at hz
        exact hz
      map_smul' := fun c z => by
        have hd : g.hom (Classical.choose (hsurj (MulOpposite.op (algebraMap K A c) • z)) -
            MulOpposite.op (algebraMap K A c) • Classical.choose (hsurj z)) = 0 := by
          rw [map_sub, map_smul, Classical.choose_spec (hsurj _),
            Classical.choose_spec (hsurj _), sub_self]
        have hz := hker _ hd
        have hsub : ∀ u v : N₂, φ.toFun (u - v) = φ.toFun u - φ.toFun v := fun u v => by
          have h1 := φ.map_add' (u - v) v
          rw [sub_add_cancel] at h1
          exact eq_sub_of_add_eq h1.symm
        rw [hsub, φ.map_smul', sub_eq_zero] at hz
        exact hz }
  refine ⟨ψ, KDualOp.ext fun x => ?_⟩
  change φ.toFun (Classical.choose (hsurj (g.hom x))) = φ.toFun x
  have hd : g.hom (Classical.choose (hsurj (g.hom x)) - x) = 0 := by
    rw [map_sub, Classical.choose_spec (hsurj (g.hom x)), sub_self]
  have hz := hker _ hd
  have h1 := φ.map_add' (Classical.choose (hsurj (g.hom x)) - x) x
  rw [sub_add_cancel, hz, zero_add] at h1
  exact h1

/-- Dual basis data for a finitely generated projective right `A`-module `R`. -/
structure DualBasis (R : ModuleCat.{u} Aᵐᵒᵖ) where
  rank : ℕ
  b : Fin rank → R
  bStar : Fin rank → leftDual R
  repro : ∀ x : R, ∑ i : Fin rank, MulOpposite.op (bStar i x) • b i = x

/-- Every finitely generated projective `R : ModuleCat.{u} Aᵐᵒᵖ` has a finite dual basis. -/
noncomputable def mkDualBasis (R : ModuleCat.{u} Aᵐᵒᵖ)
    [Module.Finite Aᵐᵒᵖ R] [Projective R] : DualBasis R := by
  have hex := exists_op_finite_free_surj R
  let r := Classical.choose hex
  let p := Classical.choose (Classical.choose_spec hex)
  haveI : Epi p := Classical.choose_spec (Classical.choose_spec hex)
  let s : R ⟶ ModuleCat.of Aᵐᵒᵖ (Fin r → A) := Projective.factorThru (𝟙 R) p
  have hsp : s ≫ p = 𝟙 R := Projective.factorThru_comp (𝟙 R) p
  exact
    { rank := r
      b := fun i => p.hom (Pi.single i (1 : A))
      bStar := fun i =>
        (LinearMap.proj (R := Aᵐᵒᵖ) (φ := fun _ : Fin r => (ModuleCat.of Aᵐᵒᵖ A : Type u)) i).comp s.hom
      repro := fun x => by
        have h1 : ∀ i : Fin r, MulOpposite.op ((s.hom x) i) • p.hom (Pi.single i (1 : A)) =
            p.hom (Pi.single i ((s.hom x) i)) := fun i => by
          rw [← map_smul]; congr 1; ext j
          change (Pi.single i (1 : A) : Fin r → A) j * (s.hom x) i =
            (Pi.single i ((s.hom x) i) : Fin r → A) j
          by_cases h : j = i
          · subst h; simp
          · simp [Pi.single_eq_of_ne h]
        change ∑ i : Fin r, MulOpposite.op ((s.hom x) i) • p.hom (Pi.single i (1 : A)) = x
        simp_rw [h1, ← map_sum]
        have hsum : (∑ i : Fin r, (Pi.single i ((s.hom x) i) : Fin r → A)) = s.hom x := by
          ext j; rw [Finset.sum_apply, Finset.sum_eq_single j]
          · simp
          · intro i _ hij; exact Pi.single_eq_of_ne (Ne.symm hij) _
          · intro h; exact (h (Finset.mem_univ j)).elim
        rw [hsum]
        exact hom_eq_apply hsp x }

lemma dualBasis_expand_dual {R : ModuleCat.{u} Aᵐᵒᵖ} (db : DualBasis R) (ψ : leftDual R) :
    ψ = ∑ i : Fin db.rank, ψ (db.b i) • db.bStar i := by
  apply LinearMap.ext; intro x
  rw [LinearMap.sum_apply]
  have h1 : ∀ i : Fin db.rank, (ψ (db.b i) • db.bStar i) x =
      ψ (MulOpposite.op (db.bStar i x) • db.b i) := fun i => by
    rw [map_smul]; rfl
  simp_rw [h1, ← map_sum, db.repro x]

/-- The canonical dual-basis pairing `Hom_A(leftDual R, M) × Hom_A(M, kDualOp K R) → K`. -/
def dbPair {R : ModuleCat.{u} Aᵐᵒᵖ} (db : DualBasis R) {M : ModuleCat.{u} A}
    (u : leftDual R ⟶ M) (v : M ⟶ kDualOp K R) : K :=
  ∑ i : Fin db.rank, (v.hom (u.hom (db.bStar i))).toFun (db.b i)

lemma dbPair_natural_R {R₀ R₁ : ModuleCat.{u} Aᵐᵒᵖ} (db₀ : DualBasis R₀) (db₁ : DualBasis R₁)
    (h : R₁ ⟶ R₀) {M : ModuleCat.{u} A}
    (u : leftDual R₁ ⟶ M) (v : M ⟶ kDualOp K R₀) :
    dbPair K db₀ (leftDualMap h ≫ u) v = dbPair K db₁ u (v ≫ kDualOpMap K h) := by
  unfold dbPair
  have hexp : ∀ i : Fin db₀.rank,
      (leftDualMap h).hom (db₀.bStar i) =
        ∑ j : Fin db₁.rank, db₀.bStar i (h.hom (db₁.b j)) • db₁.bStar j := fun i =>
    dualBasis_expand_dual db₁ ((leftDualMap h).hom (db₀.bStar i))
  have hL : ∀ i : Fin db₀.rank,
      (v.hom ((leftDualMap h ≫ u).hom (db₀.bStar i))).toFun (db₀.b i) =
        ∑ j : Fin db₁.rank,
          (v.hom (u.hom (db₁.bStar j))).toFun
            (MulOpposite.op (db₀.bStar i (h.hom (db₁.b j))) • db₀.b i) := fun i => by
    rw [hom_comp_apply, hexp i, map_sum, map_sum]
    have hsum : ∀ (s : Finset (Fin db₁.rank)) (f : Fin db₁.rank → KDualOp K R₀) (x : R₀),
        (∑ j ∈ s, f j).toFun x = ∑ j ∈ s, (f j).toFun x := fun s f x => by
      induction s using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact congrArg (fun t => (f a).toFun x + t) ih
    rw [hsum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_smul]; rfl
  simp_rw [hL]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hadd : ∀ (s : Finset (Fin db₀.rank)) (f : Fin db₀.rank → R₀) (φ : KDualOp K R₀),
      φ.toFun (∑ i ∈ s, f i) = ∑ i ∈ s, φ.toFun (f i) := fun s f φ => by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact φ.map_zero
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, φ.map_add', ih]
  rw [← hadd, db₀.repro (h.hom (db₁.b j))]; rfl

lemma dbPair_natural_M {R : ModuleCat.{u} Aᵐᵒᵖ} (db : DualBasis R) {M M' : ModuleCat.{u} A}
    (u : leftDual R ⟶ M) (t : M ⟶ M') (v : M' ⟶ kDualOp K R) :
    dbPair K db (u ≫ t) v = dbPair K db u (t ≫ v) := rfl

/-- `dbPair` as a `K`-linear map `Hom_A(leftDual R, M) →ₗ[K] (Hom_A(M, kDualOp K R) →ₗ[K] K)`. -/
def dbPairLin {R : ModuleCat.{u} Aᵐᵒᵖ} (db : DualBasis R) (M : ModuleCat.{u} A) :
    @LinearMap K K _ _ (RingHom.id K) (leftDual R ⟶ M)
      (@LinearMap K K _ _ (RingHom.id K) (M ⟶ kDualOp K R) K _ _ (homKMod K M (kDualOp K R)) _)
      _ _ (homKMod K (leftDual R) M) _ :=
  letI : Module K (leftDual R ⟶ M) := homKMod K (leftDual R) M
  letI : Module K (M ⟶ kDualOp K R) := homKMod K M (kDualOp K R)
  { toFun := fun u =>
      { toFun := fun v => dbPair K db u v
        map_add' := fun v₁ v₂ => by
          unfold dbPair; rw [← Finset.sum_add_distrib]; rfl
        map_smul' := fun c v => by
          unfold dbPair; rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          exact (v.hom (u.hom (db.bStar i))).map_smul' c (db.b i) }
    map_add' := fun u₁ u₂ => by
      apply LinearMap.ext; intro v
      change dbPair K db (u₁ + u₂) v = dbPair K db u₁ v + dbPair K db u₂ v
      unfold dbPair; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (v.hom (u₁.hom (db.bStar i) + u₂.hom (db.bStar i))).toFun (db.b i) = _
      rw [map_add]; rfl
    map_smul' := fun c u => by
      apply LinearMap.ext; intro v
      change dbPair K db (c • u) v = c * dbPair K db u v
      unfold dbPair; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (v.hom (algebraMap K A c • u.hom (db.bStar i))).toFun (db.b i) = _
      rw [map_smul]
      exact (v.hom (u.hom (db.bStar i))).map_smul' c (db.b i) }

lemma dbPair_left_nondeg {R : ModuleCat.{u} Aᵐᵒᵖ} (db : DualBasis R) {M : ModuleCat.{u} A}
    (u : leftDual R ⟶ M) (h0 : ∀ v : M ⟶ kDualOp K R, dbPair K db u v = 0) : u = 0 := by
  letI : Module K M := kMod K M
  have hstar : ∀ j : Fin db.rank, u.hom (db.bStar j) = 0 := fun j => by
    by_contra hne
    let e := LinearEquiv.toSpanNonzeroSingleton K M (u.hom (db.bStar j)) hne
    rcases LinearMap.exists_extend
        (LinearMap.toSpanSingleton K K (1 : K) ∘ₗ e.symm.toLinearMap) with ⟨l, hl⟩
    have hl1 : l (u.hom (db.bStar j)) = 1 := by
      have he := congrArg (fun f => f (e 1)) hl
      change l (e 1).1 = (LinearMap.toSpanSingleton K K (1 : K)) (e.symm (e 1)) at he
      rw [e.symm_apply_apply] at he
      have he1 : (e 1).1 = u.hom (db.bStar j) := by simp [e]
      rw [he1] at he; simpa using he
    let v : M ⟶ kDualOp K R := ModuleCat.ofHom
      { toFun := fun m =>
          ⟨fun x => l ((db.bStar j x) • m),
           fun x y => by rw [map_add, add_smul, map_add],
           fun c x => by
             rw [(db.bStar j).map_smul]
             change l ((db.bStar j x * algebraMap K A c) • m) = c * l ((db.bStar j x) • m)
             rw [← Algebra.commutes, mul_smul]
             exact l.map_smul c ((db.bStar j x) • m)⟩
        map_add' := fun m₁ m₂ => KDualOp.ext fun x => by
          change l ((db.bStar j x) • (m₁ + m₂)) = _; rw [smul_add, map_add]; rfl
        map_smul' := fun a m => KDualOp.ext fun x => by
          change l ((db.bStar j x) • (a • m)) = l ((db.bStar j (MulOpposite.op a • x)) • m)
          rw [(db.bStar j).map_smul, ← mul_smul]; rfl }
    have hv0 := h0 v
    unfold dbPair at hv0
    have hcalc : (∑ i : Fin db.rank, (v.hom (u.hom (db.bStar i))).toFun (db.b i)) =
        l (u.hom (db.bStar j)) := by
      change (∑ i : Fin db.rank, l ((db.bStar j (db.b i)) • u.hom (db.bStar i))) = _
      have h1 : ∀ i : Fin db.rank, (db.bStar j (db.b i)) • u.hom (db.bStar i) =
          u.hom ((db.bStar j (db.b i)) • db.bStar i) := fun i => (map_smul u.hom _ _).symm
      simp_rw [h1]
      rw [← map_sum, ← map_sum]
      congr 2
      exact (dualBasis_expand_dual db (db.bStar j)).symm
    rw [hcalc, hl1] at hv0
    exact one_ne_zero hv0
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro ψ
  rw [dualBasis_expand_dual db ψ, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul, hstar i, smul_zero]

lemma dbPair_right_nondeg {R : ModuleCat.{u} Aᵐᵒᵖ} (db : DualBasis R) {M : ModuleCat.{u} A}
    (v : M ⟶ kDualOp K R) (h0 : ∀ u : leftDual R ⟶ M, dbPair K db u v = 0) : v = 0 := by
  have hb : ∀ (m : M) (j : Fin db.rank), (v.hom m).toFun (db.b j) = 0 := fun m j => by
    let u : leftDual R ⟶ M := ModuleCat.ofHom
      { toFun := fun ψ => (ψ (db.b j)) • m
        map_add' := fun ψ₁ ψ₂ => by rw [LinearMap.add_apply, add_smul]
        map_smul' := fun a ψ => by
          change (a * ψ (db.b j)) • m = a • ((ψ (db.b j)) • m); rw [mul_smul] }
    have hu0 := h0 u
    unfold dbPair at hu0
    have hcalc : (∑ i : Fin db.rank, (v.hom (u.hom (db.bStar i))).toFun (db.b i)) =
        (v.hom m).toFun (db.b j) := by
      have h1 : ∀ i : Fin db.rank, (v.hom (u.hom (db.bStar i))).toFun (db.b i) =
          (v.hom m).toFun (MulOpposite.op (db.bStar i (db.b j)) • db.b i) := fun i => by
        change (v.hom ((db.bStar i (db.b j)) • m)).toFun (db.b i) = _
        rw [map_smul]; rfl
      simp_rw [h1]
      have hadd : ∀ (s : Finset (Fin db.rank)) (f : Fin db.rank → R) (φ : KDualOp K R),
          φ.toFun (∑ i ∈ s, f i) = ∑ i ∈ s, φ.toFun (f i) := fun s f φ => by
        induction s using Finset.induction_on with
        | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact φ.map_zero
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, φ.map_add', ih]
      rw [← hadd, db.repro (db.b j)]
    rw [hcalc] at hu0
    exact hu0
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro m; apply KDualOp.ext; intro x
  rw [← db.repro x]
  have hadd : ∀ (s : Finset (Fin db.rank)) (f : Fin db.rank → R) (φ : KDualOp K R),
      φ.toFun (∑ i ∈ s, f i) = ∑ i ∈ s, φ.toFun (f i) := fun s f φ => by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact φ.map_zero
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, φ.map_add', ih]
  rw [hadd]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hsm : (v.hom m).toFun (MulOpposite.op (db.bStar j x) • db.b j) =
      (v.hom ((db.bStar j x) • m)).toFun (db.b j) := by rw [map_smul]; rfl
  rw [hsm, hb ((db.bStar j x) • m) j]

lemma dbPairLin_bijective [FiniteDimensional K A] {R : ModuleCat.{u} Aᵐᵒᵖ}
    [Module.Finite Aᵐᵒᵖ R] (db : DualBasis R) (M : ModuleCat.{u} A) [Module.Finite A M] :
    Function.Bijective (dbPairLin K db M) := by
  letI : Module K (leftDual R ⟶ M) := homKMod K (leftDual R) M
  letI : Module K (M ⟶ kDualOp K R) := homKMod K M (kDualOp K R)
  haveI : Module.Finite A (leftDual R) := leftDual_finite K R
  haveI : Module.Finite A (kDualOp K R) := kDualOp_finite K R
  haveI : FiniteDimensional K (leftDual R ⟶ M) := finiteDimensional_hom K (leftDual R) M
  haveI : FiniteDimensional K (M ⟶ kDualOp K R) := finiteDimensional_hom K M (kDualOp K R)
  have hinjL : Function.Injective (dbPairLin K db M) := fun u₁ u₂ h => by
    apply sub_eq_zero.1
    refine dbPair_left_nondeg K db (u₁ - u₂) fun v => ?_
    have h1 := LinearMap.congr_fun (show dbPairLin K db M (u₁ - u₂) = 0 by rw [map_sub, h, sub_self]) v
    exact h1
  let dualFlip : (M ⟶ kDualOp K R) →ₗ[K] ((leftDual R ⟶ M) →ₗ[K] K) :=
    { toFun := fun v =>
        { toFun := fun u => dbPair K db u v
          map_add' := fun u₁ u₂ => by
            have := LinearMap.congr_fun ((dbPairLin K db M).map_add u₁ u₂) v; exact this
          map_smul' := fun c u => by
            have := LinearMap.congr_fun ((dbPairLin K db M).map_smul c u) v; exact this }
      map_add' := fun v₁ v₂ => LinearMap.ext fun u => (dbPairLin K db M u).map_add v₁ v₂
      map_smul' := fun c v => LinearMap.ext fun u => (dbPairLin K db M u).map_smul c v }
  have hinjR : Function.Injective dualFlip := fun v₁ v₂ h => by
    apply sub_eq_zero.1
    refine dbPair_right_nondeg K db (v₁ - v₂) fun u => ?_
    have h1 := LinearMap.congr_fun (show dualFlip (v₁ - v₂) = 0 by rw [map_sub, h, sub_self]) u
    exact h1
  have hle1 : Module.finrank K (leftDual R ⟶ M) ≤ Module.finrank K ((M ⟶ kDualOp K R) →ₗ[K] K) :=
    LinearMap.finrank_le_finrank_of_injective hinjL
  have hle2 : Module.finrank K (M ⟶ kDualOp K R) ≤ Module.finrank K ((leftDual R ⟶ M) →ₗ[K] K) :=
    LinearMap.finrank_le_finrank_of_injective hinjR
  rw [Subspace.dual_finrank_eq] at hle1 hle2
  have heq : Module.finrank K (leftDual R ⟶ M) = Module.finrank K ((M ⟶ kDualOp K R) →ₗ[K] K) := by
    rw [Subspace.dual_finrank_eq]; exact le_antisymm hle1 hle2
  exact ⟨hinjL, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).1 hinjL⟩

end DualBasisPairing

/-! ## Section 3: Indecomposability of `Tr(D(P))` -/

section TrIndecomp

variable (K : Type u) [Field K] [Algebra K A] [FiniteDimensional K A]

lemma isIndecomposable_kDual {P : ModuleCat.{u} A} [Module.Finite A P]
    (hP : IsIndecomposable P) : IsIndecomposable (kDual K P) := by
  haveI : Module.Finite Aᵐᵒᵖ (kDual K P) := kDual_finite K P
  haveI : FiniteDimensional K Aᵐᵒᵖ := finiteDimensional_op K
  refine ⟨?_, ?_⟩
  · have hpos : 0 < finrankK K (kDual K P) := by
      rw [finrankK_kDual K]; exact (finrankK_pos_iff K P).2 hP.1
    exact (finrankK_pos_iff K (kDual K P)).1 hpos
  · intro N₁ N₂ ⟨e⟩
    by_contra hboth
    push Not at hboth
    have hnt1 : Nontrivial N₁ := hboth.1
    have hnt2 : Nontrivial N₂ := hboth.2
    haveI : Module.Finite Aᵐᵒᵖ (prodObj N₁ N₂) := moduleFinite_of_iso K e
    haveI : Epi (prodFst N₁ N₂) := (ModuleCat.epi_iff_surjective _).2 fun x => ⟨(x, 0), rfl⟩
    haveI : Epi (prodSnd N₁ N₂) := (ModuleCat.epi_iff_surjective _).2 fun y => ⟨(0, y), rfl⟩
    haveI : Module.Finite Aᵐᵒᵖ N₁ := moduleFinite_of_epi K (prodFst N₁ N₂)
    haveI : Module.Finite Aᵐᵒᵖ N₂ := moduleFinite_of_epi K (prodSnd N₁ N₂)
    haveI : IsIso (kDualEval K P) := kDualEval_isIso K P
    let eD : kDualOp K (prodObj N₁ N₂) ≅ prodObj (kDualOp K N₁) (kDualOp K N₂) :=
      { hom := prodLift (kDualOpMap K (prodInl N₁ N₂)) (kDualOpMap K (prodInr N₁ N₂))
        inv := ModuleCat.ofHom
          { toFun := fun p =>
              ⟨fun xy => p.1.toFun xy.1 + p.2.toFun xy.2,
               fun a b => by
                 change p.1.toFun (a.1 + b.1) + p.2.toFun (a.2 + b.2) = _
                 rw [p.1.map_add', p.2.map_add']; ring,
               fun c a => by
                 change p.1.toFun (MulOpposite.op (algebraMap K A c) • a.1) +
                   p.2.toFun (MulOpposite.op (algebraMap K A c) • a.2) = _
                 rw [p.1.map_smul', p.2.map_smul', mul_add]⟩
            map_add' := fun p q => KDualOp.ext fun xy => by
              change (p.1.toFun xy.1 + q.1.toFun xy.1) + (p.2.toFun xy.2 + q.2.toFun xy.2) =
                (p.1.toFun xy.1 + p.2.toFun xy.2) + (q.1.toFun xy.1 + q.2.toFun xy.2); ring
            map_smul' := fun _ _ => KDualOp.ext fun _ => rfl }
        hom_inv_id := by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro φ; apply KDualOp.ext; intro ⟨a, b⟩
          change φ.toFun (a, 0) + φ.toFun (0, b) = φ.toFun (a, b)
          rw [← φ.map_add']; congr 1; apply Prod.ext <;> simp
        inv_hom_id := by
          apply ModuleCat.hom_ext; apply LinearMap.ext; rintro ⟨p₁, p₂⟩; apply Prod.ext
          · apply KDualOp.ext; intro a; change p₁.toFun a + p₂.toFun 0 = p₁.toFun a; rw [p₂.map_zero, add_zero]
          · apply KDualOp.ext; intro b; change p₁.toFun 0 + p₂.toFun b = p₂.toFun b; rw [p₁.map_zero, zero_add] }
    let eOp : kDualOp K (kDual K P) ≅ kDualOp K (prodObj N₁ N₂) :=
      { hom := kDualOpMap K e.inv
        inv := kDualOpMap K e.hom
        hom_inv_id := by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro φ; apply KDualOp.ext; intro x
          change φ.toFun ((e.hom ≫ e.inv).hom x) = φ.toFun x; rw [e.hom_inv_id]; rfl
        inv_hom_id := by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro φ; apply KDualOp.ext; intro x
          change φ.toFun ((e.inv ≫ e.hom).hom x) = φ.toFun x; rw [e.inv_hom_id]; rfl }
    haveI : Module.Finite A (kDualOp K N₁) := kDualOp_finite K N₁
    haveI : Module.Finite A (kDualOp K N₂) := kDualOp_finite K N₂
    have hntD1 : Nontrivial (kDualOp K N₁) :=
      (finrankK_pos_iff K (kDualOp K N₁)).1 (by rw [finrankK_kDualOp K]; exact (finrankK_pos_iff K N₁).2 hnt1)
    have hntD2 : Nontrivial (kDualOp K N₂) :=
      (finrankK_pos_iff K (kDualOp K N₂)).1 (by rw [finrankK_kDualOp K]; exact (finrankK_pos_iff K N₂).2 hnt2)
    rcases hP.2 (kDualOp K N₁) (kDualOp K N₂) ⟨asIso (kDualEval K P) ≪≫ eOp ≪≫ eD⟩ with hsub1 | hsub2
    · exact not_subsingleton_iff_nontrivial.2 hntD1 hsub1
    · exact not_subsingleton_iff_nontrivial.2 hntD2 hsub2

lemma not_projective_kDual_of_not_injective {P : ModuleCat.{u} A} [Module.Finite A P]
    (hnotInj : ¬ Injective P) : ¬ Projective (kDual K P) := by
  intro hproj
  haveI : Module.Finite Aᵐᵒᵖ (kDual K P) := kDual_finite K P
  rcases exists_finite_free_surj (kDual K P) with ⟨r, p, hp⟩
  let s : kDual K P ⟶ ModuleCat.of Aᵐᵒᵖ (Fin r → Aᵐᵒᵖ) := Projective.factorThru (𝟙 (kDual K P)) p
  have hsp : s ≫ p = 𝟙 (kDual K P) := Projective.factorThru_comp (𝟙 (kDual K P)) p
  haveI : Injective (kDualOp K (ModuleCat.of Aᵐᵒᵖ (Fin r → Aᵐᵒᵖ))) := injective_kDualOp_fin_free K r
  have hret : kDualOpMap K p ≫ kDualOpMap K s = 𝟙 (kDualOp K (kDual K P)) := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro φ; apply KDualOp.ext; intro x
    change φ.toFun ((s ≫ p).hom x) = φ.toFun x; rw [hsp]; rfl
  haveI : Injective (kDualOp K (kDual K P)) := injective_of_retract (kDualOpMap K p) (kDualOpMap K s) hret
  haveI : IsIso (kDualEval K P) := kDualEval_isIso K P
  exact hnotInj (Injective.of_iso (asIso (kDualEval K P)).symm inferInstance)

/-- Indecomposability of `Z = coker(leftDualMap q)` for a minimal projective presentation
`R₁ -q→ R₀ -p₀→ N → 0` of an indecomposable non-projective `N : mod Aᵐᵒᵖ`. -/
lemma isIndecomposable_tr (K : Type u) [Field K] [Algebra K A] [FiniteDimensional K A]
    {N R₀ R₁ : ModuleCat.{u} Aᵐᵒᵖ}
    [Module.Finite Aᵐᵒᵖ N] [Module.Finite Aᵐᵒᵖ R₀] [Module.Finite Aᵐᵒᵖ R₁]
    [Projective R₀] [Projective R₁]
    (hN_ind : IsIndecomposable N) (hN_notProj : ¬ Projective N)
    (p₀ : R₀ ⟶ N) [Epi p₀]
    (hmin0 : ∀ (Q : ModuleCat.{u} Aᵐᵒᵖ) (i : Q ⟶ R₀) (r : R₀ ⟶ Q),
      i ≫ r = 𝟙 Q → i ≫ p₀ = 0 → Subsingleton Q)
    (p₁ : R₁ ⟶ ModuleCat.of Aᵐᵒᵖ (LinearMap.ker p₀.hom)) [Epi p₁]
    (hmin1 : ∀ (Q : ModuleCat.{u} Aᵐᵒᵖ) (i : Q ⟶ R₁) (r : R₁ ⟶ Q),
      i ≫ r = 𝟙 Q → i ≫ p₁ = 0 → Subsingleton Q) :
    let j₀ : ModuleCat.of Aᵐᵒᵖ (LinearMap.ker p₀.hom) ⟶ R₀ :=
      ModuleCat.ofHom (LinearMap.ker p₀.hom).subtype
    let q : R₁ ⟶ R₀ := p₁ ≫ j₀
    let Z := ModuleCat.of A (leftDual R₁ ⧸ LinearMap.range (leftDualMap q).hom)
    IsIndecomposable Z := by
  intro j₀ q Z
  haveI : FiniteDimensional K Aᵐᵒᵖ := finiteDimensional_op K
  haveI : Module.Finite A (leftDual R₀) := leftDual_finite K R₀
  haveI : Module.Finite A (leftDual R₁) := leftDual_finite K R₁
  haveI : Projective (leftDual R₀) := leftDual_projective
  haveI : Projective (leftDual R₁) := leftDual_projective
  let πZ : leftDual R₁ ⟶ Z := ModuleCat.ofHom (LinearMap.range (leftDualMap q).hom).mkQ
  have hEpiZ : Epi πZ := (ModuleCat.epi_iff_surjective πZ).2 (Submodule.Quotient.mk_surjective _)
  haveI : Module.Finite A Z := moduleFinite_of_epi K πZ
  have hqp0 : q ≫ p₀ = 0 := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; exact (p₁.hom x).2
  have hqπZ : leftDualMap q ≫ πZ = 0 := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨x, rfl⟩
  have hSE0 : (ShortComplex.mk j₀ p₀ (by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; exact x.2)).ShortExact :=
    shortExact_of_epi p₀
  haveI : Mono j₀ := hSE0.mono_f
  have hex_q : (ShortComplex.mk q p₀ hqp0).Exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    rcases (ModuleCat.epi_iff_surjective p₁).1 inferInstance ⟨x, hx⟩ with ⟨y, hy⟩
    exact ⟨y, congrArg Subtype.val hy⟩
  -- Step 1: `Nontrivial Z`.
  have hntZ : Nontrivial Z := by
    by_contra hsub
    haveI : Subsingleton Z := not_nontrivial_iff_subsingleton.1 hsub
    have hsurj : Epi (leftDualMap q) := by
      rw [ModuleCat.epi_iff_surjective]
      intro y
      have h0 : πZ.hom y = 0 := Subsingleton.elim _ _
      exact (Submodule.Quotient.mk_eq_zero _).1 h0
    let s : leftDual R₁ ⟶ leftDual R₀ := Projective.factorThru (𝟙 (leftDual R₁)) (leftDualMap q)
    have hsq : s ≫ leftDualMap q = 𝟙 (leftDual R₁) :=
      Projective.factorThru_comp (𝟙 (leftDual R₁)) (leftDualMap q)
    let r : R₀ ⟶ R₁ := dualBack s
    have hqr : q ≫ r = 𝟙 R₁ := by
      rw [← dualBack_leftDualMap q, ← dualBack_comp, hsq, dualBack_id]
    have hsubR1 : Subsingleton R₁ := hmin0 R₁ q r hqr hqp0
    have hp0_mono : Mono p₀ := by
      rw [ModuleCat.mono_iff_injective, ← LinearMap.ker_eq_bot, eq_bot_iff]
      intro x hx
      rcases (ShortComplex.moduleCat_exact_iff _).1 hex_q x hx with ⟨y, rfl⟩
      rw [show y = 0 from Subsingleton.elim _ _, map_zero]; rfl
    haveI : IsIso p₀ := isIso_of_mono_of_epi p₀
    exact hN_notProj (Projective.of_iso (asIso p₀) inferInstance)
  -- Step 2: `Z` has no nonzero projective direct summand.
  have no_proj_summand : ∀ (Z₁ Z₂ : ModuleCat.{u} A), Nonempty (Z ≅ prodObj Z₁ Z₂) →
      Projective Z₁ → Subsingleton Z₁ := by
    intro Z₁ Z₂ ⟨eZ⟩ hproj1
    let pZ1 : Z ⟶ Z₁ := eZ.hom ≫ prodFst Z₁ Z₂
    let iZ1 : Z₁ ⟶ Z := prodInl Z₁ Z₂ ≫ eZ.inv
    have hip : iZ1 ≫ pZ1 = 𝟙 Z₁ := by
      dsimp only [iZ1, pZ1]; rw [Category.assoc, ← Category.assoc eZ.inv, eZ.inv_hom_id, Category.id_comp]; rfl
    have hEpi1 : Epi (πZ ≫ pZ1) := by
      haveI : Epi pZ1 := (ModuleCat.epi_iff_surjective pZ1).2 fun z => ⟨iZ1.hom z, hom_eq_apply hip z⟩
      exact epi_comp πZ pZ1
    let σ : Z₁ ⟶ leftDual R₁ := Projective.factorThru (𝟙 Z₁) (πZ ≫ pZ1)
    have hσ : σ ≫ πZ ≫ pZ1 = 𝟙 Z₁ := Projective.factorThru_comp (𝟙 Z₁) (πZ ≫ pZ1)
    let idemp : leftDual R₁ ⟶ leftDual R₁ := (πZ ≫ pZ1) ≫ σ
    have hidemp : idemp ≫ idemp = idemp := by
      dsimp only [idemp]; rw [Category.assoc, ← Category.assoc σ, hσ, Category.id_comp]
    have hq_idemp : leftDualMap q ≫ idemp = 0 := by
      dsimp only [idemp]; rw [← Category.assoc, ← Category.assoc, hqπZ, zero_comp, zero_comp]
    let eR1 : R₁ ⟶ R₁ := dualBack idemp
    have heR1 : eR1 ≫ eR1 = eR1 := by rw [← dualBack_comp, hidemp]
    have heR1_q : eR1 ≫ q = 0 := by
      rw [← dualBack_leftDualMap q, ← dualBack_comp, hq_idemp, dualBack_zero]
    have heR1_p1 : eR1 ≫ p₁ = 0 := by
      have h1 : (eR1 ≫ p₁) ≫ j₀ = 0 ≫ j₀ := by rw [Category.assoc, zero_comp]; exact heR1_q
      exact cancel_mono j₀ |>.1 h1
    let ImE := ModuleCat.of Aᵐᵒᵖ (LinearMap.range eR1.hom)
    let iIm : ImE ⟶ R₁ := ModuleCat.ofHom (LinearMap.range eR1.hom).subtype
    let rIm : R₁ ⟶ ImE := ModuleCat.ofHom (LinearMap.rangeRestrict eR1.hom)
    have hirIm : iIm ≫ rIm = 𝟙 ImE := by
      apply ModuleCat.hom_ext; apply LinearMap.ext; rintro ⟨_, ⟨w, rfl⟩⟩; apply Subtype.ext
      exact hom_eq_apply heR1 w
    have hiIm_p1 : iIm ≫ p₁ = 0 := by
      apply ModuleCat.hom_ext; apply LinearMap.ext; rintro ⟨_, ⟨w, rfl⟩⟩
      exact hom_eq_apply heR1_p1 w
    have hsubIm : Subsingleton ImE := hmin1 ImE iIm rIm hirIm hiIm_p1
    have heR1_zero : eR1 = 0 := by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro w
      have h0 : (⟨eR1.hom w, ⟨w, rfl⟩⟩ : LinearMap.range eR1.hom) = ⟨0, ⟨0, map_zero _⟩⟩ :=
        Subsingleton.elim _ _
      exact congrArg Subtype.val h0
    have hidemp_zero : idemp = 0 := by
      rw [← leftDualMap_dualBack idemp, show dualBack idemp = 0 from heR1_zero]
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro ψ; apply LinearMap.ext; intro x; exact map_zero ψ
    have hid1_zero : 𝟙 Z₁ = 0 := calc
      𝟙 Z₁ = (σ ≫ πZ ≫ pZ1) ≫ (σ ≫ πZ ≫ pZ1) := by rw [hσ, Category.comp_id]
      _ = σ ≫ idemp ≫ (πZ ≫ pZ1) := by dsimp only [idemp]; simp only [Category.assoc]
      _ = 0 := by rw [hidemp_zero, zero_comp, comp_zero]
    refine ⟨fun x y => ?_⟩
    have hx : x = 0 := hom_eq_apply hid1_zero x
    have hy : y = 0 := hom_eq_apply hid1_zero y
    rw [hx, hy]
  -- Step 3: Prove `IsIndecomposable Z`.
  refine ⟨hntZ, fun Z₁ Z₂ ⟨eZ⟩ => ?_⟩
  by_contra hboth
  push Not at hboth
  have hnt1 : Nontrivial Z₁ := hboth.1
  have hnt2 : Nontrivial Z₂ := hboth.2
  let e₁ : Z ⟶ Z := eZ.hom ≫ prodFst Z₁ Z₂ ≫ prodInl Z₁ Z₂ ≫ eZ.inv
  let e₂ : Z ⟶ Z := eZ.hom ≫ prodSnd Z₁ Z₂ ≫ prodInr Z₁ Z₂ ≫ eZ.inv
  have he12_sum : e₁ + e₂ = 𝟙 Z := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro z
    have h1 : (e₁ + e₂).hom z = eZ.inv.hom ((eZ.hom.hom z).1, (eZ.hom.hom z).2) := by
      change eZ.inv.hom ((eZ.hom.hom z).1, 0) + eZ.inv.hom (0, (eZ.hom.hom z).2) = _
      rw [← map_add]; congr 1; apply Prod.ext <;> simp
    rw [h1, Prod.mk.eta]; exact hom_eq_apply eZ.hom_inv_id z
  have he21 : e₂ ≫ e₁ = 0 := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro z
    have hcancel : (eZ.inv ≫ eZ.hom).hom (0, (eZ.hom.hom z).2) = (0, (eZ.hom.hom z).2) :=
      hom_eq_apply eZ.inv_hom_id _
    change eZ.inv.hom (((eZ.inv ≫ eZ.hom).hom (0, (eZ.hom.hom z).2)).1, 0) = 0
    rw [hcancel]; exact map_zero _
  have he12 : e₁ ≫ e₂ = 0 := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro z
    have hcancel : (eZ.inv ≫ eZ.hom).hom ((eZ.hom.hom z).1, 0) = ((eZ.hom.hom z).1, 0) :=
      hom_eq_apply eZ.inv_hom_id _
    change eZ.inv.hom (0, ((eZ.inv ≫ eZ.hom).hom ((eZ.hom.hom z).1, 0)).2) = 0
    rw [hcancel]; exact map_zero _
  -- Helper: lift any `e : Z ⟶ Z` to `(a, b)` on `leftDual R₀ → leftDual R₁ ↠ Z` and dualize to `φ : N ⟶ N`.
  let liftEnd : (e : Z ⟶ Z) →
      ∃ (a : leftDual R₁ ⟶ leftDual R₁) (b : leftDual R₀ ⟶ leftDual R₀) (φ : N ⟶ N),
        a ≫ πZ = πZ ≫ e ∧ b ≫ leftDualMap q = leftDualMap q ≫ a ∧
        dualBack b ≫ p₀ = p₀ ≫ φ := fun e => by
    let a : leftDual R₁ ⟶ leftDual R₁ := Projective.factorThru (πZ ≫ e) πZ
    have ha : a ≫ πZ = πZ ≫ e := Projective.factorThru_comp (πZ ≫ e) πZ
    let L := ModuleCat.of A (LinearMap.range (leftDualMap q).hom)
    let qL : leftDual R₀ ⟶ L := ModuleCat.ofHom (LinearMap.rangeRestrict (leftDualMap q).hom)
    have hEpiqL : Epi qL := (ModuleCat.epi_iff_surjective qL).2 fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩
    let mapToL : leftDual R₀ ⟶ L := ModuleCat.ofHom
      { toFun := fun x => ⟨(leftDualMap q ≫ a).hom x, by
          have h0 : πZ.hom ((leftDualMap q ≫ a).hom x) = 0 := by
            rw [← hom_comp_apply, Category.assoc, ha, ← Category.assoc, hqπZ, zero_comp]; rfl
          exact (Submodule.Quotient.mk_eq_zero _).1 h0⟩
        map_add' := fun x y => Subtype.ext (map_add _ x y)
        map_smul' := fun r x => Subtype.ext (map_smul _ r x) }
    let b : leftDual R₀ ⟶ leftDual R₀ := Projective.factorThru mapToL qL
    have hb : b ≫ leftDualMap q = leftDualMap q ≫ a := by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
      have h1 := hom_eq_apply (Projective.factorThru_comp mapToL qL) x
      exact congrArg Subtype.val h1
    have hq_bstar : q ≫ dualBack b = dualBack a ≫ q := by
      rw [← dualBack_leftDualMap q, ← dualBack_comp, ← dualBack_comp, hb]
    have hsurj0 := (ModuleCat.epi_iff_surjective p₀).1 inferInstance
    have hker0 : ∀ x : R₀, p₀.hom x = 0 → p₀.hom ((dualBack b).hom x) = 0 := fun x hx => by
      rcases (ShortComplex.moduleCat_exact_iff _).1 hex_q x hx with ⟨y, rfl⟩
      change p₀.hom ((q ≫ dualBack b).hom y) = 0
      rw [hq_bstar]
      exact hom_eq_apply hqp0 ((dualBack a).hom y)
    let φ : N ⟶ N := ModuleCat.ofHom
      { toFun := fun z => p₀.hom ((dualBack b).hom (Classical.choose (hsurj0 z)))
        map_add' := fun z₁ z₂ => by
          have hd : p₀.hom (Classical.choose (hsurj0 (z₁ + z₂)) -
              (Classical.choose (hsurj0 z₁) + Classical.choose (hsurj0 z₂))) = 0 := by
            rw [map_sub, map_add, Classical.choose_spec (hsurj0 _),
              Classical.choose_spec (hsurj0 _), Classical.choose_spec (hsurj0 _), sub_self]
          have hz := hker0 _ hd
          rw [map_sub, map_add, map_sub, map_add, sub_eq_zero] at hz; exact hz
        map_smul' := fun r z => by
          have hd : p₀.hom (Classical.choose (hsurj0 (r • z)) - r • Classical.choose (hsurj0 z)) = 0 := by
            rw [map_sub, map_smul, Classical.choose_spec (hsurj0 _),
              Classical.choose_spec (hsurj0 _), sub_self]
          have hz := hker0 _ hd
          rw [map_sub, map_smul, map_sub, map_smul, sub_eq_zero] at hz; exact hz }
    have hφ : dualBack b ≫ p₀ = p₀ ≫ φ := by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
      change p₀.hom ((dualBack b).hom x) = p₀.hom ((dualBack b).hom (Classical.choose (hsurj0 (p₀.hom x))))
      have hd : p₀.hom (x - Classical.choose (hsurj0 (p₀.hom x))) = 0 := by
        rw [map_sub, Classical.choose_spec (hsurj0 (p₀.hom x)), sub_self]
      have hz := hker0 _ hd
      rw [map_sub, map_sub, sub_eq_zero] at hz; exact hz
    exact ⟨a, b, φ, ha, hb, hφ⟩
  rcases liftEnd e₁ with ⟨a₁, b₁, φ₁, ha₁, hb₁, hφ₁⟩
  rcases liftEnd e₂ with ⟨a₂, b₂, φ₂, ha₂, hb₂, hφ₂⟩
  -- Show `𝟙 N - (φ₁ + φ₂)` factors through `R₀`, hence is not an iso.
  have hdiff_notIso : ¬ IsIso (𝟙 N - (φ₁ + φ₂)) := by
    intro hiso
    let L := ModuleCat.of A (LinearMap.range (leftDualMap q).hom)
    let qL : leftDual R₀ ⟶ L := ModuleCat.ofHom (LinearMap.rangeRestrict (leftDualMap q).hom)
    have hEpiqL : Epi qL := (ModuleCat.epi_iff_surjective qL).2 fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩
    let d_toL : leftDual R₁ ⟶ L := ModuleCat.ofHom
      { toFun := fun x => ⟨(𝟙 (leftDual R₁) - (a₁ + a₂)).hom x, by
          have h0 : πZ.hom ((𝟙 (leftDual R₁) - (a₁ + a₂)).hom x) = 0 := by
            change πZ.hom (x - (a₁.hom x + a₂.hom x)) = 0
            rw [map_sub, map_add]
            change πZ.hom x - ((a₁ ≫ πZ).hom x + (a₂ ≫ πZ).hom x) = 0
            rw [ha₁, ha₂]
            change πZ.hom x - (e₁.hom (πZ.hom x) + e₂.hom (πZ.hom x)) = 0
            have hsum : e₁.hom (πZ.hom x) + e₂.hom (πZ.hom x) = πZ.hom x := by
              change (e₁ + e₂).hom (πZ.hom x) = πZ.hom x; rw [he12_sum]; rfl
            rw [hsum, sub_self]
          exact (Submodule.Quotient.mk_eq_zero _).1 h0⟩
        map_add' := fun x y => Subtype.ext (map_add _ x y)
        map_smul' := fun r x => Subtype.ext (map_smul _ r x) }
    let h_hom : leftDual R₁ ⟶ leftDual R₀ := Projective.factorThru d_toL qL
    have hh : h_hom ≫ leftDualMap q = 𝟙 (leftDual R₁) - (a₁ + a₂) := by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
      exact congrArg Subtype.val (hom_eq_apply (Projective.factorThru_comp d_toL qL) x)
    let t : leftDual R₀ ⟶ leftDual R₀ := 𝟙 (leftDual R₀) - (b₁ + b₂) - leftDualMap q ≫ h_hom
    have htq : t ≫ leftDualMap q = 0 := by
      dsimp only [t]
      rw [Preadditive.sub_comp, Preadditive.sub_comp, Preadditive.add_comp,
        Category.id_comp, Category.assoc, hh, hb₁, hb₂, Preadditive.comp_sub, Preadditive.comp_add,
        Category.comp_id]
      abel
    have hqt : q ≫ dualBack t = 0 := by
      rw [← dualBack_leftDualMap q, ← dualBack_comp, htq, dualBack_zero]
    have hsurj0 := (ModuleCat.epi_iff_surjective p₀).1 inferInstance
    have hker0 : ∀ x : R₀, p₀.hom x = 0 → (dualBack t).hom x = 0 := fun x hx => by
      rcases (ShortComplex.moduleCat_exact_iff _).1 hex_q x hx with ⟨y, rfl⟩
      exact hom_eq_apply hqt y
    let σ : N ⟶ R₀ := ModuleCat.ofHom
      { toFun := fun z => (dualBack t).hom (Classical.choose (hsurj0 z))
        map_add' := fun z₁ z₂ => by
          have hd : p₀.hom (Classical.choose (hsurj0 (z₁ + z₂)) -
              (Classical.choose (hsurj0 z₁) + Classical.choose (hsurj0 z₂))) = 0 := by
            rw [map_sub, map_add, Classical.choose_spec (hsurj0 _),
              Classical.choose_spec (hsurj0 _), Classical.choose_spec (hsurj0 _), sub_self]
          have hz := hker0 _ hd
          rw [map_sub, map_add, sub_eq_zero] at hz; exact hz
        map_smul' := fun r z => by
          have hd : p₀.hom (Classical.choose (hsurj0 (r • z)) - r • Classical.choose (hsurj0 z)) = 0 := by
            rw [map_sub, map_smul, Classical.choose_spec (hsurj0 _),
              Classical.choose_spec (hsurj0 _), sub_self]
          have hz := hker0 _ hd
          rw [map_sub, map_smul, sub_eq_zero] at hz; exact hz }
    have hσ : p₀ ≫ σ = dualBack t := by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
      change (dualBack t).hom (Classical.choose (hsurj0 (p₀.hom x))) = (dualBack t).hom x
      have hd : p₀.hom (Classical.choose (hsurj0 (p₀.hom x)) - x) = 0 := by
        rw [map_sub, Classical.choose_spec (hsurj0 (p₀.hom x)), sub_self]
      have hz := hker0 _ hd
      rw [map_sub, sub_eq_zero] at hz; exact hz
    have hfac : σ ≫ p₀ = 𝟙 N - (φ₁ + φ₂) := by
      apply cancel_epi p₀ |>.1
      rw [← Category.assoc, hσ]
      have ht_eq : dualBack t = 𝟙 R₀ - (dualBack b₁ + dualBack b₂) - dualBack h_hom ≫ q := by
        dsimp only [t]
        rw [dualBack_sub, dualBack_sub, dualBack_add, dualBack_id, dualBack_comp, dualBack_leftDualMap]
      rw [ht_eq, Preadditive.sub_comp, Preadditive.sub_comp, Preadditive.add_comp, Category.id_comp,
        Category.assoc, hqp0, comp_zero, sub_zero, hφ₁, hφ₂,
        Preadditive.comp_sub, Preadditive.comp_add, Category.comp_id]
    have hret : (asIso (𝟙 N - (φ₁ + φ₂))).inv ≫ σ ≫ p₀ = 𝟙 N := by
      rw [hfac]; exact (asIso (𝟙 N - (φ₁ + φ₂))).inv_hom_id
    exact hN_notProj (projective_of_retract ((asIso (𝟙 N - (φ₁ + φ₂))).inv ≫ σ) p₀
      (by rw [Category.assoc]; exact hret))
  -- By locality of `End(N)`, at least one of `φ₁` or `φ₂` is an isomorphism.
  have hsum_iso : IsIso (φ₁ + φ₂) := by
    rcases indecomp_end_local K hN_ind (f := 𝟙 N - (φ₁ + φ₂)) (g := φ₁ + φ₂)
      (sub_add_cancel (𝟙 N) (φ₁ + φ₂)) with h1 | h2
    · exact (hdiff_notIso h1).elim
    · exact h2
  have h1_or_2 : IsIso φ₁ ∨ IsIso φ₂ := by
    let u := (asIso (φ₁ + φ₂)).inv
    have hsumu : (φ₁ ≫ u) + (φ₂ ≫ u) = 𝟙 N := by
      rw [← Preadditive.add_comp]; exact (asIso (φ₁ + φ₂)).hom_inv_id
    rcases indecomp_end_local K hN_ind hsumu with h1 | h2
    · left
      have h1' : φ₁ = (φ₁ ≫ u) ≫ (φ₁ + φ₂) := by
        rw [Category.assoc, show u ≫ (φ₁ + φ₂) = 𝟙 N from (asIso (φ₁ + φ₂)).inv_hom_id, Category.comp_id]
      rw [h1']; infer_instance
    · right
      have h2' : φ₂ = (φ₂ ≫ u) ≫ (φ₁ + φ₂) := by
        rw [Category.assoc, show u ≫ (φ₁ + φ₂) = 𝟙 N from (asIso (φ₁ + φ₂)).inv_hom_id, Category.comp_id]
      rw [h2']; infer_instance
  -- Helper: if `φ` lifted from `e` is an iso and `e' ≫ e = 0`, then `e'` factors through `πZ`.
  have factor_of_iso : ∀ (e e' : Z ⟶ Z) (a : leftDual R₁ ⟶ leftDual R₁)
      (b : leftDual R₀ ⟶ leftDual R₀) (φ : N ⟶ N),
      e' ≫ e = 0 → a ≫ πZ = πZ ≫ e → b ≫ leftDualMap q = leftDualMap q ≫ a →
      dualBack b ≫ p₀ = p₀ ≫ φ → IsIso φ →
      ∃ ρ : Z ⟶ leftDual R₁, e' = ((-e') ≫ ρ) ≫ πZ := by
    intro e e' a b φ hee' ha hb hφ hiso
    let ψ : N ⟶ N := (asIso φ).inv
    have hψφ : ψ ≫ φ = 𝟙 N := (asIso φ).inv_hom_id
    let dStar : R₀ ⟶ R₀ := Projective.factorThru (p₀ ≫ ψ) p₀
    have hdStar : dStar ≫ p₀ = p₀ ≫ ψ := Projective.factorThru_comp (p₀ ≫ ψ) p₀
    let K0 := ModuleCat.of Aᵐᵒᵖ (LinearMap.ker p₀.hom)
    let qd_toK : R₁ ⟶ K0 := ModuleCat.ofHom
      { toFun := fun x => ⟨(q ≫ dStar).hom x, by
          change p₀.hom ((q ≫ dStar).hom x) = 0
          rw [← hom_comp_apply, Category.assoc, hdStar, ← Category.assoc, hqp0, zero_comp]; rfl⟩
        map_add' := fun x y => Subtype.ext (map_add _ x y)
        map_smul' := fun r x => Subtype.ext (map_smul _ r x) }
    let cStar : R₁ ⟶ R₁ := Projective.factorThru qd_toK p₁
    have hcStar : cStar ≫ q = q ≫ dStar := by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
      have h1 := hom_eq_apply (Projective.factorThru_comp qd_toK p₁) x
      exact congrArg Subtype.val h1
    let diffR0_toK : R₀ ⟶ K0 := ModuleCat.ofHom
      { toFun := fun x => ⟨(dStar ≫ dualBack b - 𝟙 R₀).hom x, by
          change p₀.hom ((dStar ≫ dualBack b - 𝟙 R₀).hom x) = 0
          rw [← hom_comp_apply, Preadditive.sub_comp, Category.assoc, hφ, ← Category.assoc, hdStar,
            Category.assoc, hψφ, Category.comp_id, Category.id_comp, sub_self]; rfl⟩
        map_add' := fun x y => Subtype.ext (map_add _ x y)
        map_smul' := fun r x => Subtype.ext (map_smul _ r x) }
    let kStar : R₀ ⟶ R₁ := Projective.factorThru diffR0_toK p₁
    have hkStar : kStar ≫ q = dStar ≫ dualBack b - 𝟙 R₀ := by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
      exact congrArg Subtype.val (hom_eq_apply (Projective.factorThru_comp diffR0_toK p₁) x)
    let δStar : R₁ ⟶ R₁ := cStar ≫ dualBack a - 𝟙 R₁ - q ≫ kStar
    have hδStar_q : δStar ≫ q = 0 := by
      dsimp only [δStar]
      have hqa : dualBack a ≫ q = q ≫ dualBack b := by
        rw [← dualBack_leftDualMap q, ← dualBack_comp, ← dualBack_comp, hb]
      rw [Preadditive.sub_comp, Preadditive.sub_comp, Category.assoc cStar, hqa,
        ← Category.assoc cStar, hcStar, Category.id_comp, Category.assoc q kStar q, hkStar,
        Preadditive.comp_sub, Category.comp_id, Category.assoc]
      abel
    let c : leftDual R₁ ⟶ leftDual R₁ := leftDualMap cStar
    let d : leftDual R₀ ⟶ leftDual R₀ := leftDualMap dStar
    let k : leftDual R₁ ⟶ leftDual R₀ := leftDualMap kStar
    let δ : leftDual R₁ ⟶ leftDual R₁ := leftDualMap δStar
    have hcd : d ≫ leftDualMap q = leftDualMap q ≫ c := by
      dsimp only [c, d]; rw [← leftDualMap_comp, ← leftDualMap_comp, hcStar]
    have hsurjZ := (ModuleCat.epi_iff_surjective πZ).1 hEpiZ
    have hkerZ_c : ∀ x : leftDual R₁, πZ.hom x = 0 → πZ.hom (c.hom x) = 0 := fun x hx => by
      rcases (Submodule.Quotient.mk_eq_zero _).1 hx with ⟨y, rfl⟩
      change πZ.hom ((leftDualMap q ≫ c).hom y) = 0
      rw [← hcd, hom_comp_apply]
      exact (Submodule.Quotient.mk_eq_zero _).2 ⟨d.hom y, rfl⟩
    let fZ : Z ⟶ Z := ModuleCat.ofHom
      { toFun := fun z => πZ.hom (c.hom (Classical.choose (hsurjZ z)))
        map_add' := fun z₁ z₂ => by
          have hd : πZ.hom (Classical.choose (hsurjZ (z₁ + z₂)) -
              (Classical.choose (hsurjZ z₁) + Classical.choose (hsurjZ z₂))) = 0 := by
            rw [map_sub, map_add, Classical.choose_spec (hsurjZ _),
              Classical.choose_spec (hsurjZ _), Classical.choose_spec (hsurjZ _), sub_self]
          have hz := hkerZ_c _ hd
          rw [map_sub, map_add, map_sub, map_add, sub_eq_zero] at hz; exact hz
        map_smul' := fun r z => by
          have hd : πZ.hom (Classical.choose (hsurjZ (r • z)) - r • Classical.choose (hsurjZ z)) = 0 := by
            rw [map_sub, map_smul, Classical.choose_spec (hsurjZ _),
              Classical.choose_spec (hsurjZ _), sub_self]
          have hz := hkerZ_c _ hd
          rw [map_sub, map_smul, map_sub, map_smul, sub_eq_zero] at hz; exact hz }
    have hfZ : c ≫ πZ = πZ ≫ fZ := by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
      change πZ.hom (c.hom x) = πZ.hom (c.hom (Classical.choose (hsurjZ (πZ.hom x))))
      have hd : πZ.hom (x - Classical.choose (hsurjZ (πZ.hom x))) = 0 := by
        rw [map_sub, Classical.choose_spec (hsurjZ (πZ.hom x)), sub_self]
      have hz := hkerZ_c _ hd
      rw [map_sub, map_sub, sub_eq_zero] at hz; exact hz
    have hqδ : leftDualMap q ≫ δ = 0 := by
      dsimp only [δ]; rw [← leftDualMap_comp, hδStar_q]
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro ψ; apply LinearMap.ext; intro x; exact map_zero ψ
    have hkerZ_δ : ∀ x : leftDual R₁, πZ.hom x = 0 → δ.hom x = 0 := fun x hx => by
      rcases (Submodule.Quotient.mk_eq_zero _).1 hx with ⟨y, rfl⟩
      exact hom_eq_apply hqδ y
    let ρ : Z ⟶ leftDual R₁ := ModuleCat.ofHom
      { toFun := fun z => δ.hom (Classical.choose (hsurjZ z))
        map_add' := fun z₁ z₂ => by
          have hd : πZ.hom (Classical.choose (hsurjZ (z₁ + z₂)) -
              (Classical.choose (hsurjZ z₁) + Classical.choose (hsurjZ z₂))) = 0 := by
            rw [map_sub, map_add, Classical.choose_spec (hsurjZ _),
              Classical.choose_spec (hsurjZ _), Classical.choose_spec (hsurjZ _), sub_self]
          have hz := hkerZ_δ _ hd
          rw [map_sub, map_add, sub_eq_zero] at hz; exact hz
        map_smul' := fun r z => by
          have hd : πZ.hom (Classical.choose (hsurjZ (r • z)) - r • Classical.choose (hsurjZ z)) = 0 := by
            rw [map_sub, map_smul, Classical.choose_spec (hsurjZ _),
              Classical.choose_spec (hsurjZ _), sub_self]
          have hz := hkerZ_δ _ hd
          rw [map_sub, map_smul, sub_eq_zero] at hz; exact hz }
    have hρ : πZ ≫ ρ = δ := by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
      change δ.hom (Classical.choose (hsurjZ (πZ.hom x))) = δ.hom x
      have hd : πZ.hom (Classical.choose (hsurjZ (πZ.hom x)) - x) = 0 := by
        rw [map_sub, Classical.choose_spec (hsurjZ (πZ.hom x)), sub_self]
      have hz := hkerZ_δ _ hd
      rw [map_sub, sub_eq_zero] at hz; exact hz
    have hδ_eq : δ = a ≫ c - 𝟙 (leftDual R₁) - k ≫ leftDualMap q := by
      have hld_sub : ∀ {M₁ M₂ : ModuleCat.{u} Aᵐᵒᵖ} (u v : M₁ ⟶ M₂),
          leftDualMap (u - v) = leftDualMap u - leftDualMap v := fun u v => by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro ψ; apply LinearMap.ext; intro x
        exact map_sub ψ _ _
      dsimp only [δ, δStar, c, k]
      rw [hld_sub, hld_sub, leftDualMap_comp, leftDualMap_comp, leftDualMap_id, leftDualMap_dualBack]
    have hρπ : ρ ≫ πZ = e ≫ fZ - 𝟙 Z := by
      apply cancel_epi πZ |>.1
      rw [← Category.assoc, hρ, hδ_eq, Preadditive.sub_comp, Preadditive.sub_comp,
        Category.assoc a, hfZ, ← Category.assoc a, ha, Category.id_comp, Category.assoc k,
        hqπZ, comp_zero, sub_zero, Preadditive.comp_sub, Category.comp_id, Category.assoc]
    refine ⟨ρ, ?_⟩
    rw [Category.assoc (-e') ρ πZ, hρπ, Preadditive.neg_comp, Preadditive.comp_sub,
      ← Category.assoc, hee', zero_comp, Category.comp_id, zero_sub, neg_neg]
  rcases h1_or_2 with hiso1 | hiso2
  · rcases factor_of_iso e₁ e₂ a₁ b₁ φ₁ he21 ha₁ hb₁ hφ₁ hiso1 with ⟨ρ, hρ⟩
    let iZ2 : Z₂ ⟶ Z := prodInr Z₁ Z₂ ≫ eZ.inv
    let pZ2 : Z ⟶ Z₂ := eZ.hom ≫ prodSnd Z₁ Z₂
    have hret : (iZ2 ≫ ((-e₂) ≫ ρ)) ≫ (πZ ≫ pZ2) = 𝟙 Z₂ := by
      rw [Category.assoc, ← Category.assoc ((-e₂) ≫ ρ), ← hρ]
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro z₂
      have hcancel : (eZ.inv ≫ eZ.hom).hom (0, z₂) = (0, z₂) := hom_eq_apply eZ.inv_hom_id _
      change ((eZ.inv ≫ eZ.hom).hom (0, ((eZ.inv ≫ eZ.hom).hom (0, z₂)).2)).2 = z₂
      rw [hcancel, hcancel]
    haveI : Projective Z₂ := projective_of_retract (iZ2 ≫ ((-e₂) ≫ ρ)) (πZ ≫ pZ2) hret
    let eSwap : prodObj Z₁ Z₂ ≅ prodObj Z₂ Z₁ :=
      { hom := prodLift (prodSnd Z₁ Z₂) (prodFst Z₁ Z₂)
        inv := prodLift (prodSnd Z₂ Z₁) (prodFst Z₂ Z₁)
        hom_inv_id := by apply ModuleCat.hom_ext; apply LinearMap.ext; rintro ⟨_, _⟩; rfl
        inv_hom_id := by apply ModuleCat.hom_ext; apply LinearMap.ext; rintro ⟨_, _⟩; rfl }
    have hsub2 : Subsingleton Z₂ := no_proj_summand Z₂ Z₁ ⟨eZ ≪≫ eSwap⟩ inferInstance
    exact not_subsingleton_iff_nontrivial.2 hnt2 hsub2
  · rcases factor_of_iso e₂ e₁ a₂ b₂ φ₂ he12 ha₂ hb₂ hφ₂ hiso2 with ⟨ρ, hρ⟩
    let iZ1 : Z₁ ⟶ Z := prodInl Z₁ Z₂ ≫ eZ.inv
    let pZ1 : Z ⟶ Z₁ := eZ.hom ≫ prodFst Z₁ Z₂
    have hret : (iZ1 ≫ ((-e₁) ≫ ρ)) ≫ (πZ ≫ pZ1) = 𝟙 Z₁ := by
      rw [Category.assoc, ← Category.assoc ((-e₁) ≫ ρ), ← hρ]
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro z₁
      have hcancel : (eZ.inv ≫ eZ.hom).hom (z₁, 0) = (z₁, 0) := hom_eq_apply eZ.inv_hom_id _
      change ((eZ.inv ≫ eZ.hom).hom (((eZ.inv ≫ eZ.hom).hom (z₁, 0)).1, 0)).1 = z₁
      rw [hcancel, hcancel]
    haveI : Projective Z₁ := projective_of_retract (iZ1 ≫ ((-e₁) ≫ ρ)) (πZ ≫ pZ1) hret
    have hsub1 : Subsingleton Z₁ := no_proj_summand Z₁ Z₂ ⟨eZ⟩ inferInstance
    exact not_subsingleton_iff_nontrivial.2 hnt1 hsub1

end TrIndecomp

/-! ## Section 4: Existence of Almost Split Sequences Starting at Non-Injective Indecomposable Projectives -/

section MainARExistence

variable (K : Type u) [Field K] [Algebra K A] [FiniteDimensional K A]

/-- Every non-injective finitely generated indecomposable projective `P` starts an almost split sequence. -/
theorem exists_almostSplit_of_proj_nonInj (K : Type u) [Field K] [Algebra K A] [FiniteDimensional K A]
    (P : ModuleCat.{u} A) [Module.Finite A P] [Projective P]
    (hP_ind : IsIndecomposable P) (hP_notInj : ¬ Injective P) :
    ∃ S : ShortComplex (ModuleCat.{u} A), S.X₁ = P ∧ IsAlmostSplit S := by
  haveI : FiniteDimensional K Aᵐᵒᵖ := finiteDimensional_op K
  let N : ModuleCat.{u} Aᵐᵒᵖ := kDual K P
  haveI : Module.Finite Aᵐᵒᵖ N := kDual_finite K P
  have hN_ind : IsIndecomposable N := isIndecomposable_kDual K hP_ind
  have hN_notProj : ¬ Projective N := not_projective_kDual_of_not_injective K hP_notInj
  rcases exists_min_proj_cover K N with ⟨R₀, p₀, hfinR0, hprojR0, hepi0, hmin0⟩
  let K0 := ModuleCat.of Aᵐᵒᵖ (LinearMap.ker p₀.hom)
  let j₀ : K0 ⟶ R₀ := ModuleCat.ofHom (LinearMap.ker p₀.hom).subtype
  haveI : Mono j₀ := (ModuleCat.mono_iff_injective j₀).2 Subtype.val_injective
  haveI : Module.Finite Aᵐᵒᵖ K0 := moduleFinite_of_mono K j₀
  rcases exists_min_proj_cover K K0 with ⟨R₁, p₁, hfinR1, hprojR1, hepi1, hmin1⟩
  let q : R₁ ⟶ R₀ := p₁ ≫ j₀
  have hqp0 : q ≫ p₀ = 0 := by apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; exact (p₁.hom x).2
  have hex_q : (ShortComplex.mk q p₀ hqp0).Exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    rcases (ModuleCat.epi_iff_surjective p₁).1 hepi1 ⟨x, hx⟩ with ⟨y, hy⟩
    exact ⟨y, congrArg Subtype.val hy⟩
  haveI : Module.Finite A (leftDual R₀) := leftDual_finite K R₀
  haveI : Module.Finite A (leftDual R₁) := leftDual_finite K R₁
  haveI : Projective (leftDual R₀) := leftDual_projective
  haveI : Projective (leftDual R₁) := leftDual_projective
  let Z := ModuleCat.of A (leftDual R₁ ⧸ LinearMap.range (leftDualMap q).hom)
  let πZ : leftDual R₁ ⟶ Z := ModuleCat.ofHom (LinearMap.range (leftDualMap q).hom).mkQ
  have hEpiZ : Epi πZ := (ModuleCat.epi_iff_surjective πZ).2 (Submodule.Quotient.mk_surjective _)
  haveI : Module.Finite A Z := moduleFinite_of_epi K πZ
  have hZ_ind : IsIndecomposable Z := isIndecomposable_tr K hN_ind hN_notProj p₀ hmin0 p₁ hmin1
  let L := ModuleCat.of A (LinearMap.range (leftDualMap q).hom)
  let qL : leftDual R₀ ⟶ L := ModuleCat.ofHom (LinearMap.rangeRestrict (leftDualMap q).hom)
  let ιL : L ⟶ leftDual R₁ := ModuleCat.ofHom (LinearMap.range (leftDualMap q).hom).subtype
  have hqL_epi : Epi qL := (ModuleCat.epi_iff_surjective qL).2 fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩
  have hqL_ιL : qL ≫ ιL = leftDualMap q := by apply ModuleCat.hom_ext; apply LinearMap.ext; intro _; rfl
  -- Exactness of `0 → P —jP→ kDualOp K R₀ —(kDualOpMap K q)→ kDualOp K R₁`.
  haveI : IsIso (kDualEval K P) := kDualEval_isIso K P
  haveI : Mono (kDualOpMap K p₀) := kDualOpMap_mono_of_epi K p₀
  let jP : P ⟶ kDualOp K R₀ := kDualEval K P ≫ kDualOpMap K p₀
  haveI : Mono jP := mono_comp (kDualEval K P) (kDualOpMap K p₀)
  have hjPq : jP ≫ kDualOpMap K q = 0 := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; apply KDualOp.ext; intro y
    change (p₀.hom (q.hom y)).toFun x = 0
    rw [← hom_comp_apply q p₀, hqp0]; rfl
  have hex_jP : ∀ (M : ModuleCat.{u} A) (w : M ⟶ kDualOp K R₀),
      w ≫ kDualOpMap K q = 0 ↔ ∃ s : M ⟶ P, s ≫ jP = w := by
    intro M w
    constructor
    · intro hw
      have hexD := kDualOp_exact_of_rightExact K q p₀ hqp0 hex_q
      have hfactor : ∀ m : M, ∃ p : P, jP.hom p = w.hom m := fun m => by
        have hm0 : (kDualOpMap K q).hom (w.hom m) = 0 := hom_eq_apply hw m
        rcases (ShortComplex.moduleCat_exact_iff _).1 hexD (w.hom m) hm0 with ⟨ψ, hψ⟩
        refine ⟨(asIso (kDualEval K P)).inv.hom ψ, ?_⟩
        change (kDualOpMap K p₀).hom ((kDualEval K P).hom ((asIso (kDualEval K P)).inv.hom ψ)) = w.hom m
        rw [← hom_comp_apply (asIso (kDualEval K P)).inv (kDualEval K P),
          show (asIso (kDualEval K P)).inv ≫ kDualEval K P = 𝟙 _ from (asIso (kDualEval K P)).inv_hom_id]
        exact hψ
      let s : M ⟶ P := ModuleCat.ofHom
        { toFun := fun m => Classical.choose (hfactor m)
          map_add' := fun m₁ m₂ => by
            apply (ModuleCat.mono_iff_injective jP).1 inferInstance
            calc jP.hom (Classical.choose (hfactor (m₁ + m₂)))
                = w.hom (m₁ + m₂) := Classical.choose_spec (hfactor (m₁ + m₂))
              _ = w.hom m₁ + w.hom m₂ := map_add w.hom m₁ m₂
              _ = jP.hom (Classical.choose (hfactor m₁)) + jP.hom (Classical.choose (hfactor m₂)) := by
                    rw [Classical.choose_spec (hfactor m₁), Classical.choose_spec (hfactor m₂)]
              _ = jP.hom (Classical.choose (hfactor m₁) + Classical.choose (hfactor m₂)) :=
                    (map_add jP.hom _ _).symm
          map_smul' := fun a m => by
            apply (ModuleCat.mono_iff_injective jP).1 inferInstance
            calc jP.hom (Classical.choose (hfactor (a • m)))
                = w.hom (a • m) := Classical.choose_spec (hfactor (a • m))
              _ = a • w.hom m := map_smul w.hom a m
              _ = a • jP.hom (Classical.choose (hfactor m)) := by
                    rw [Classical.choose_spec (hfactor m)]
              _ = jP.hom (a • Classical.choose (hfactor m)) := (map_smul jP.hom _ _).symm }
      exact ⟨s, by apply ModuleCat.hom_ext; apply LinearMap.ext; intro m; exact Classical.choose_spec (hfactor m)⟩
    · rintro ⟨s, rfl⟩; rw [Category.assoc, hjPq, comp_zero]
  -- Construct `α : (P ⟶ P) →ₗ[K] K` killing all non-isomorphisms with `α (𝟙 P) = 1`.
  letI : Module K (P ⟶ P) := homKMod K P P
  let radEnd : Submodule K (P ⟶ P) :=
    { carrier := {h : P ⟶ P | ¬ IsIso h}
      zero_mem' := fun hiso => by
        have h1 : (0 : P ⟶ P) ≫ (asIso (0 : P ⟶ P)).inv = 𝟙 P := (asIso (0 : P ⟶ P)).hom_inv_id
        rw [zero_comp] at h1
        rcases hP_ind.1 with ⟨x, y, hxy⟩
        have hx : (0 : P) = x := hom_eq_apply h1 x
        have hy : (0 : P) = y := hom_eq_apply h1 y
        exact hxy (hx.symm.trans hy)
      add_mem' := fun {h₁ h₂} hh1 hh2 hiso => by
        let u := (asIso (h₁ + h₂)).inv
        have hsumu : (h₁ ≫ u) + (h₂ ≫ u) = 𝟙 P := by
          rw [← Preadditive.add_comp]; exact (asIso (h₁ + h₂)).hom_inv_id
        rcases indecomp_end_local K hP_ind hsumu with hi1 | hi2
        · apply hh1
          have h1' : h₁ = (h₁ ≫ u) ≫ (h₁ + h₂) := by
            rw [Category.assoc, show u ≫ (h₁ + h₂) = 𝟙 P from (asIso (h₁ + h₂)).inv_hom_id, Category.comp_id]
          rw [h1']; infer_instance
        · apply hh2
          have h2' : h₂ = (h₂ ≫ u) ≫ (h₁ + h₂) := by
            rw [Category.assoc, show u ≫ (h₁ + h₂) = 𝟙 P from (asIso (h₁ + h₂)).inv_hom_id, Category.comp_id]
          rw [h2']; infer_instance
      smul_mem' := fun c {h} hh => by
        intro hiso
        by_cases hc : c = 0
        · subst hc
          have h0 : (0 : K) • h = 0 := zero_smul K h
          rw [h0] at hiso
          have h1 : (0 : P ⟶ P) ≫ (asIso (0 : P ⟶ P)).inv = 𝟙 P := (asIso (0 : P ⟶ P)).hom_inv_id
          rw [zero_comp] at h1
          rcases hP_ind.1 with ⟨x, y, hxy⟩
          exact hxy ((hom_eq_apply h1 x).symm.trans (hom_eq_apply h1 y))
        · apply hh
          have hinv : h = c⁻¹ • (c • h) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
          refine ⟨⟨c • (asIso (c • h)).inv, ?_, ?_⟩⟩
          · apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
            have h1 := hom_eq_apply (asIso (c • h)).hom_inv_id x
            change (asIso (c • h)).inv.hom (algebraMap K A c • h.hom x) = x at h1
            change algebraMap K A c • (asIso (c • h)).inv.hom (h.hom x) = x
            rw [← map_smul]; exact h1
          · apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
            have h1 := hom_eq_apply (asIso (c • h)).inv_hom_id x
            change algebraMap K A c • h.hom ((asIso (c • h)).inv.hom x) = x at h1
            change h.hom (algebraMap K A c • (asIso (c • h)).inv.hom x) = x
            rw [map_smul]; exact h1 }
  have hid_notMem : (𝟙 P : P ⟶ P) ∉ radEnd := fun h => h inferInstance
  let qMap := radEnd.mkQ
  have hq_ne : qMap (𝟙 P) ≠ 0 := fun h => hid_notMem ((Submodule.Quotient.mk_eq_zero _).1 h)
  let e1 := LinearEquiv.toSpanNonzeroSingleton K ((P ⟶ P) ⧸ radEnd) (qMap (𝟙 P)) hq_ne
  rcases LinearMap.exists_extend
      (LinearMap.toSpanSingleton K K (1 : K) ∘ₗ e1.symm.toLinearMap) with ⟨l1, hl1⟩
  let α : (P ⟶ P) →ₗ[K] K := l1.comp qMap
  have hα_rad : ∀ h : P ⟶ P, ¬ IsIso h → α h = 0 := fun h hh => by
    change l1 (Submodule.Quotient.mk h) = 0
    rw [(Submodule.Quotient.mk_eq_zero radEnd).2 hh, map_zero]
  have hα_id : α (𝟙 P) = 1 := by
    have he := congrArg (fun f => f (e1 1)) hl1
    change l1 (e1 1).1 = (LinearMap.toSpanSingleton K K (1 : K)) (e1.symm (e1 1)) at he
    rw [e1.symm_apply_apply] at he
    have he1 : (e1 1).1 = qMap (𝟙 P) := by simp [e1]
    rw [he1] at he; simpa [α] using he
  -- Extend `α` along `Θ : (P ⟶ P) ↪ (P ⟶ kDualOp K R₀)` (`v ↦ v ≫ jP`) and lift via `dbPair`.
  letI : Module K (P ⟶ kDualOp K R₀) := homKMod K P (kDualOp K R₀)
  let Θ : (P ⟶ P) →ₗ[K] (P ⟶ kDualOp K R₀) :=
    { toFun := fun v => v ≫ jP
      map_add' := fun _ _ => Preadditive.add_comp _ _ _ _ _ _
      map_smul' := fun c v => by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
        change jP.hom (algebraMap K A c • v.hom x) = algebraMap K A c • jP.hom (v.hom x)
        exact map_smul jP.hom _ _ }
  have hΘ_inj : Function.Injective Θ := fun v₁ v₂ h => (cancel_mono jP).1 h
  rcases LinearMap.exists_extend (α.comp (LinearEquiv.ofInjective Θ hΘ_inj).symm.toLinearMap) with ⟨β, hβ⟩
  have hβ_eq : ∀ v : P ⟶ P, β (v ≫ jP) = α v := fun v => by
    have h1 := congrArg (fun f => f (LinearEquiv.ofInjective Θ hΘ_inj v)) hβ
    change β (v ≫ jP) = α ((LinearEquiv.ofInjective Θ hΘ_inj).symm (LinearEquiv.ofInjective Θ hΘ_inj v)) at h1
    rwa [LinearEquiv.symm_apply_apply] at h1
  let db₀ := mkDualBasis R₀
  let db₁ := mkDualBasis R₁
  rcases (dbPairLin_bijective K db₀ P).2 β with ⟨u₀, hu₀⟩
  have hu₀_pair : ∀ w : P ⟶ kDualOp K R₀, dbPair K db₀ u₀ w = β w := fun w =>
    LinearMap.congr_fun hu₀ w
  -- Critical fact: `u₀` vanishes on `ker (leftDualMap q) = im (leftDualMap p₀)`.
  have hu₀_ker : ∀ x : leftDual R₀, (leftDualMap q).hom x = 0 → u₀.hom x = 0 := by
    intro x hx
    have hexLD := leftDual_exact_of_rightExact q p₀ hqp0 hex_q
    rcases (ShortComplex.moduleCat_exact_iff _).1 hexLD x hx with ⟨ξ, hξ⟩
    letI : Module K P := kMod K P
    by_contra hne
    let ep := LinearEquiv.toSpanNonzeroSingleton K P (u₀.hom x) hne
    rcases LinearMap.exists_extend
        (LinearMap.toSpanSingleton K K (1 : K) ∘ₗ ep.symm.toLinearMap) with ⟨l, hl⟩
    have hl1 : l (u₀.hom x) = 1 := by
      have he := congrArg (fun f => f (ep 1)) hl
      change l (ep 1).1 = (LinearMap.toSpanSingleton K K (1 : K)) (ep.symm (ep 1)) at he
      rw [ep.symm_apply_apply] at he
      have he1 : (ep 1).1 = u₀.hom x := by simp [ep]
      rw [he1] at he; simpa using he
    let f₁ : P ⟶ kDualOp K (ModuleCat.of Aᵐᵒᵖ A) := ModuleCat.ofHom
      { toFun := fun m =>
          ⟨fun a => l (a • m),
           fun a b => by rw [add_smul, map_add],
           fun c a => by
             change l ((a * algebraMap K A c) • m) = c * l (a • m)
             rw [← Algebra.commutes, mul_smul]; exact l.map_smul c (a • m)⟩
        map_add' := fun m₁ m₂ => KDualOp.ext fun a => by
          change l (a • (m₁ + m₂)) = _; rw [smul_add, map_add]; rfl
        map_smul' := fun b m => KDualOp.ext fun a => by
          change l (a • (b • m)) = l ((a * b) • m); rw [mul_smul] }
    let v : P ⟶ P := f₁ ≫ kDualOpMap K (ModuleCat.ofHom ξ) ≫ (asIso (kDualEval K P)).inv
    have hv_notIso : ¬ IsIso v := by
      intro hiso
      haveI : Injective (kDualOp K (ModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ)) := injective_kDualOp_reg K
      let eReg : kDualOp K (ModuleCat.of Aᵐᵒᵖ A) ≅ kDualOp K (ModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ) :=
        { hom := kDualOpMap K opRegIso.inv
          inv := kDualOpMap K opRegIso.hom
          hom_inv_id := by
            apply ModuleCat.hom_ext; apply LinearMap.ext; intro φ; apply KDualOp.ext; intro a; rfl
          inv_hom_id := by
            apply ModuleCat.hom_ext; apply LinearMap.ext; intro φ; apply KDualOp.ext; intro a; rfl }
      haveI : Injective (kDualOp K (ModuleCat.of Aᵐᵒᵖ A)) := Injective.of_iso eReg.symm inferInstance
      have hret : f₁ ≫ (kDualOpMap K (ModuleCat.ofHom ξ) ≫ (asIso (kDualEval K P)).inv ≫ (asIso v).inv) = 𝟙 P := by
        have h1 : v ≫ (asIso v).inv = 𝟙 P := (asIso v).hom_inv_id
        dsimp only [v] at h1; simpa only [Category.assoc] using h1
      exact hP_notInj (injective_of_retract f₁ _ hret)
    have hv_jP : ∀ (m : P) (y : R₀), ((v ≫ jP).hom m).toFun y = l ((ξ (p₀.hom y)) • m) := fun m y => by
      have h1 : v ≫ jP = f₁ ≫ kDualOpMap K (ModuleCat.ofHom ξ) ≫ kDualOpMap K p₀ := by
        dsimp only [v, jP]
        simp only [Category.assoc]
        rw [← Category.assoc (asIso (kDualEval K P)).inv (kDualEval K P),
          show (asIso (kDualEval K P)).inv ≫ kDualEval K P = 𝟙 _ from (asIso (kDualEval K P)).inv_hom_id,
          Category.id_comp]
      rw [h1]; rfl
    have hpair_calc : dbPair K db₀ u₀ (v ≫ jP) = l (u₀.hom x) := by
      unfold dbPair
      simp_rw [hv_jP]
      have h1 : ∀ i : Fin db₀.rank, (ξ (p₀.hom (db₀.b i))) • u₀.hom (db₀.bStar i) =
          u₀.hom ((ξ (p₀.hom (db₀.b i))) • db₀.bStar i) := fun i => (map_smul u₀.hom _ _).symm
      simp_rw [h1]
      rw [← map_sum, ← map_sum]
      congr 2
      rw [← hξ]
      exact (dualBasis_expand_dual db₀ ((leftDualMap p₀).hom ξ)).symm
    have h0 : l (u₀.hom x) = 0 := by
      rw [← hpair_calc, hu₀_pair, hβ_eq, hα_rad v hv_notIso]
    rw [hl1] at h0
    exact one_ne_zero h0
  -- Descend `u₀ : leftDual R₀ ⟶ P` to `gα : L ⟶ P` with `qL ≫ gα = u₀`.
  have hsurjL := (ModuleCat.epi_iff_surjective qL).1 hqL_epi
  let gα : L ⟶ P := ModuleCat.ofHom
    { toFun := fun y => u₀.hom (Classical.choose (hsurjL y))
      map_add' := fun y₁ y₂ => by
        have hd : (leftDualMap q).hom (Classical.choose (hsurjL (y₁ + y₂)) -
            (Classical.choose (hsurjL y₁) + Classical.choose (hsurjL y₂))) = 0 := by
          have h1 := congrArg Subtype.val (Classical.choose_spec (hsurjL (y₁ + y₂)))
          have h2 := congrArg Subtype.val (Classical.choose_spec (hsurjL y₁))
          have h3 := congrArg Subtype.val (Classical.choose_spec (hsurjL y₂))
          change (leftDualMap q).hom _ = y₁.1 + y₂.1 at h1
          change (leftDualMap q).hom _ = y₁.1 at h2
          change (leftDualMap q).hom _ = y₂.1 at h3
          rw [map_sub, map_add, h1, h2, h3, sub_self]
        have hz := hu₀_ker _ hd
        rw [map_sub, map_add, sub_eq_zero] at hz; exact hz
      map_smul' := fun a y => by
        have hd : (leftDualMap q).hom (Classical.choose (hsurjL (a • y)) -
            a • Classical.choose (hsurjL y)) = 0 := by
          have h1 := congrArg Subtype.val (Classical.choose_spec (hsurjL (a • y)))
          have h2 := congrArg Subtype.val (Classical.choose_spec (hsurjL y))
          change (leftDualMap q).hom _ = a • y.1 at h1
          change (leftDualMap q).hom _ = y.1 at h2
          rw [map_sub, map_smul, h1, h2, sub_self]
        have hz := hu₀_ker _ hd
        rw [map_sub, map_smul, sub_eq_zero] at hz; exact hz }
  have hgα : qL ≫ gα = u₀ := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    change u₀.hom (Classical.choose (hsurjL (qL.hom x))) = u₀.hom x
    have hd : (leftDualMap q).hom (Classical.choose (hsurjL (qL.hom x)) - x) = 0 := by
      have h1 := congrArg Subtype.val (Classical.choose_spec (hsurjL (qL.hom x)))
      change (leftDualMap q).hom _ = (leftDualMap q).hom x at h1
      rw [map_sub, h1, sub_self]
    have hz := hu₀_ker _ hd
    rw [map_sub, sub_eq_zero] at hz; exact hz
  -- Construct the pushout short exact sequence `S : 0 → P —f→ X —g→ Z → 0`.
  let W : Submodule A (P × leftDual R₁) := LinearMap.range (prodLift gα (-ιL)).hom
  let X := ModuleCat.of A ((P × leftDual R₁) ⧸ W)
  let mkW : prodObj P (leftDual R₁) ⟶ X := ModuleCat.ofHom W.mkQ
  have hEpiW : Epi mkW := (ModuleCat.epi_iff_surjective mkW).2 (Submodule.Quotient.mk_surjective _)
  haveI : Module.Finite A X := moduleFinite_of_epi K mkW
  let f : P ⟶ X := prodInl P (leftDual R₁) ≫ mkW
  let hX : leftDual R₁ ⟶ X := prodInr P (leftDual R₁) ≫ mkW
  let g : X ⟶ Z := ModuleCat.ofHom
    (W.liftQ (prodSnd P (leftDual R₁) ≫ πZ).hom (by
      rintro _ ⟨y, rfl⟩
      change πZ.hom (-ιL.hom y) = 0
      rw [map_neg]
      change -(Submodule.Quotient.mk y.1) = 0
      rw [(Submodule.Quotient.mk_eq_zero _).2 y.2, neg_zero]))
  have hfg : f ≫ g = 0 := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro p
    exact map_zero πZ.hom
  let S : ShortComplex (ModuleCat.{u} A) := ShortComplex.mk f g hfg
  have hSE : S.ShortExact := by
    rw [shortExact_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro p₁ p₂ h
      have h0 : (p₁ - p₂, (0 : leftDual R₁)) ∈ W := by
        rw [← Submodule.Quotient.mk_eq_zero W]
        change W.mkQ (p₁ - p₂, 0) = 0
        rw [show (p₁ - p₂, (0 : leftDual R₁)) = (p₁, 0) - (p₂, 0) by apply Prod.ext <;> simp,
          map_sub, sub_eq_zero]
        exact h
      rcases h0 with ⟨y, hy⟩
      have hy2 : -ιL.hom y = 0 := congrArg Prod.snd hy
      have hy0 : y = 0 := Subtype.ext (neg_eq_zero.1 hy2)
      have hy1 : gα.hom y = p₁ - p₂ := congrArg Prod.fst hy
      rw [hy0, map_zero] at hy1
      exact (sub_eq_zero.1 hy1.symm)
    · intro z
      rcases (ModuleCat.epi_iff_surjective πZ).1 hEpiZ z with ⟨r, rfl⟩
      exact ⟨W.mkQ (0, r), rfl⟩
    · intro x hx
      rcases Submodule.Quotient.mk_surjective W x with ⟨⟨p, r⟩, rfl⟩
      have hr : r ∈ LinearMap.range (leftDualMap q).hom :=
        (Submodule.Quotient.mk_eq_zero _).1 hx
      let y : L := ⟨r, hr⟩
      refine ⟨p + gα.hom y, ?_⟩
      change Submodule.Quotient.mk (p + gα.hom y, (0 : leftDual R₁)) = Submodule.Quotient.mk (p, r)
      rw [Submodule.Quotient.eq]
      refine ⟨y, ?_⟩
      apply Prod.ext
      · change gα.hom y = p + gα.hom y - p; abel
      · change -r = 0 - r; abel
  -- Golden equivalence: for f.g. `M` and `t : P ⟶ M`, `(∃ k, f ≫ k = t) ↔ ∀ s : M ⟶ P, α (t ≫ s) = 0`.
  have hGolden : ∀ (M : ModuleCat.{u} A) [Module.Finite A M] (t : P ⟶ M),
      (∃ k : X ⟶ M, f ≫ k = t) ↔ ∀ s : M ⟶ P, α (t ≫ s) = 0 := by
    intro M hfinM t
    -- First: `(∃ k, f ≫ k = t) ↔ (∃ w : leftDual R₁ ⟶ M, leftDualMap q ≫ w = u₀ ≫ t)`.
    have hPush : (∃ k : X ⟶ M, f ≫ k = t) ↔ ∃ w : leftDual R₁ ⟶ M, leftDualMap q ≫ w = u₀ ≫ t := by
      constructor
      · rintro ⟨k, hk⟩
        refine ⟨hX ≫ k, ?_⟩
        rw [← hqL_ιL, ← hgα, Category.assoc, Category.assoc, Category.assoc qL gα t]
        refine congrArg (qL ≫ ·) ?_
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro y
        have hW : W.mkQ (gα.hom y, -ιL.hom y) = 0 :=
          (Submodule.Quotient.mk_eq_zero W).2 ⟨y, rfl⟩
        have hWeq : W.mkQ (gα.hom y, 0) = W.mkQ (0, ιL.hom y) := by
          change Submodule.Quotient.mk (gα.hom y, (0 : leftDual R₁)) =
            Submodule.Quotient.mk ((0 : P), ιL.hom y)
          rw [Submodule.Quotient.eq]
          refine ⟨y, ?_⟩
          apply Prod.ext
          · change gα.hom y = gα.hom y - 0; abel
          · change -ιL.hom y = 0 - ιL.hom y; abel
        change k.hom (W.mkQ (0, ιL.hom y)) = t.hom (gα.hom y)
        rw [← hWeq]; exact hom_eq_apply hk (gα.hom y)
      · rintro ⟨w, hw⟩
        have hwL : ιL ≫ w = gα ≫ t := by
          apply cancel_epi qL |>.1
          rw [← Category.assoc, hqL_ιL, ← Category.assoc, hgα]; exact hw
        let k : X ⟶ M := ModuleCat.ofHom
          (W.liftQ (prodDesc t w).hom (by
            rintro _ ⟨y, rfl⟩
            change t.hom (gα.hom y) + w.hom (-ιL.hom y) = 0
            rw [map_neg, ← hom_comp_apply gα t, ← hwL, hom_comp_apply, add_neg_cancel]))
        exact ⟨k, by apply ModuleCat.hom_ext; apply LinearMap.ext; intro p; change t.hom p + w.hom 0 = t.hom p; rw [map_zero, add_zero]⟩
    rw [hPush]
    -- Second: translate via `dbPairLin_bijective`.
    letI : Module K (M ⟶ kDualOp K R₀) := homKMod K M (kDualOp K R₀)
    letI : Module K (M ⟶ kDualOp K R₁) := homKMod K M (kDualOp K R₁)
    let Qmap : (M ⟶ kDualOp K R₀) →ₗ[K] (M ⟶ kDualOp K R₁) :=
      { toFun := fun v => v ≫ kDualOpMap K q
        map_add' := fun _ _ => Preadditive.add_comp _ _ _ _ _ _
        map_smul' := fun c v => by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro m
          change (kDualOpMap K q).hom (algebraMap K A c • v.hom m) =
            algebraMap K A c • (kDualOpMap K q).hom (v.hom m)
          exact map_smul (kDualOpMap K q).hom _ _ }
    constructor
    · rintro ⟨w, hw⟩ s
      have h1 : α (t ≫ s) = dbPair K db₀ (u₀ ≫ t) (s ≫ jP) := by
        rw [dbPair_natural_M, ← Category.assoc, hu₀_pair, hβ_eq]
      rw [h1, ← hw, dbPair_natural_R K db₀ db₁ q w (s ≫ jP), Category.assoc, hjPq, comp_zero]
      unfold dbPair; exact Finset.sum_eq_zero fun _ _ => rfl
    · intro hall
      let φ₀ : (M ⟶ kDualOp K R₀) →ₗ[K] K := dbPairLin K db₀ M (u₀ ≫ t)
      have hkerQ : ∀ v : M ⟶ kDualOp K R₀, Qmap v = 0 → φ₀ v = 0 := fun v hv => by
        rcases (hex_jP M v).1 hv with ⟨s, rfl⟩
        change dbPair K db₀ (u₀ ≫ t) (s ≫ jP) = 0
        rw [dbPair_natural_M, ← Category.assoc, hu₀_pair, hβ_eq]
        exact hall s
      have hsurjQ : ∀ y : LinearMap.range Qmap, ∃ v : M ⟶ kDualOp K R₀, Qmap v = y.1 := fun ⟨_, v, hv⟩ => ⟨v, hv⟩
      let ψ_sub : LinearMap.range Qmap →ₗ[K] K :=
        { toFun := fun y => φ₀ (Classical.choose (hsurjQ y))
          map_add' := fun y₁ y₂ => by
            have hd : Qmap (Classical.choose (hsurjQ (y₁ + y₂)) -
                (Classical.choose (hsurjQ y₁) + Classical.choose (hsurjQ y₂))) = 0 := by
              rw [map_sub, map_add, Classical.choose_spec (hsurjQ _),
                Classical.choose_spec (hsurjQ _), Classical.choose_spec (hsurjQ _),
                Submodule.coe_add, sub_self]
            have hz := hkerQ _ hd
            rw [map_sub, map_add, sub_eq_zero] at hz; exact hz
          map_smul' := fun c y => by
            have hd : Qmap (Classical.choose (hsurjQ (c • y)) - c • Classical.choose (hsurjQ y)) = 0 := by
              rw [map_sub, map_smul, Classical.choose_spec (hsurjQ _),
                Classical.choose_spec (hsurjQ _), SetLike.val_smul, sub_self]
            have hz := hkerQ _ hd
            rw [map_sub, map_smul, sub_eq_zero] at hz; exact hz }
      rcases LinearMap.exists_extend ψ_sub with ⟨ψ₁, hψ₁⟩
      have hψ₁_eq : ∀ v : M ⟶ kDualOp K R₀, ψ₁ (Qmap v) = φ₀ v := fun v => by
        have h1 := congrArg (fun f => f ⟨Qmap v, ⟨v, rfl⟩⟩) hψ₁
        change ψ₁ (Qmap v) = φ₀ (Classical.choose (hsurjQ ⟨Qmap v, ⟨v, rfl⟩⟩)) at h1
        rw [h1]
        have hd : Qmap (Classical.choose (hsurjQ ⟨Qmap v, ⟨v, rfl⟩⟩) - v) = 0 := by
          rw [map_sub, Classical.choose_spec (hsurjQ ⟨Qmap v, ⟨v, rfl⟩⟩), sub_self]
        have hz := hkerQ _ hd
        rw [map_sub, sub_eq_zero] at hz; exact hz
      rcases (dbPairLin_bijective K db₁ M).2 ψ₁ with ⟨w, hw⟩
      refine ⟨w, ?_⟩
      apply (dbPairLin_bijective K db₀ M).1
      apply LinearMap.ext; intro v
      change dbPair K db₀ (leftDualMap q ≫ w) v = φ₀ v
      rw [dbPair_natural_R K db₀ db₁ q w v]
      have h2 := LinearMap.congr_fun hw (Qmap v)
      exact h2.trans (hψ₁_eq v)
  -- Verify `¬ IsSplitMono f`, `¬ IsSplitEpi g`, left almost split, and right almost split!
  have hnotSplitMono : ¬ IsSplitMono f := by
    intro hsm
    have hall := (hGolden P (𝟙 P)).1 ⟨retraction f, IsSplitMono.id f⟩
    have h0 := hall (𝟙 P)
    rw [Category.id_comp, hα_id] at h0
    exact one_ne_zero h0
  have hnotSplitEpi : ¬ IsSplitEpi g := fun hse =>
    hnotSplitMono ((shortExact_split_iff hSE).2 hse)
  have hLeftAS : ∀ (M : ModuleCat.{u} A), Module.Finite A M → ∀ t : P ⟶ M,
      ¬ IsSplitMono t → ∃ k : X ⟶ M, f ≫ k = t := by
    intro M hfinM t hnotSM
    refine (hGolden M t).2 fun s => hα_rad (t ≫ s) fun hiso => hnotSM ?_
    exact ⟨⟨s ≫ (asIso (t ≫ s)).inv, by rw [← Category.assoc]; exact (asIso (t ≫ s)).hom_inv_id⟩⟩
  have hRightAS : ∀ (M : ModuleCat.{u} A), Module.Finite A M → ∀ v : M ⟶ Z,
      ¬ IsSplitEpi v → ∃ k : M ⟶ X, k ≫ g = v := by
    intro M hfinM v hnotSE
    let ESub : Submodule A (X × M) :=
      { carrier := {p | g.hom p.1 = v.hom p.2}
        add_mem' := fun {p q} hp hq => by change g.hom (p.1 + q.1) = v.hom (p.2 + q.2); rw [map_add, map_add, hp, hq]
        zero_mem' := by change g.hom 0 = v.hom 0; rw [map_zero, map_zero]
        smul_mem' := fun a {p} hp => by change g.hom (a • p.1) = v.hom (a • p.2); rw [map_smul, map_smul, hp] }
    let E := ModuleCat.of A ESub
    let inclE : E ⟶ prodObj X M := ModuleCat.ofHom ESub.subtype
    haveI : Mono inclE := (ModuleCat.mono_iff_injective inclE).2 Subtype.val_injective
    haveI : Module.Finite A E := moduleFinite_of_mono K inclE
    let p₁E : E ⟶ X := inclE ≫ prodFst X M
    let p₂E : E ⟶ M := inclE ≫ prodSnd X M
    let f' : P ⟶ E := ModuleCat.ofHom
      { toFun := fun p => ⟨(f.hom p, 0), by change g.hom (f.hom p) = v.hom 0; rw [map_zero]; exact hom_eq_apply hfg p⟩
        map_add' := fun p₁ p₂ => Subtype.ext (by apply Prod.ext <;> simp [map_add])
        map_smul' := fun a p => Subtype.ext (by apply Prod.ext <;> simp [map_smul]) }
    have hf'p2 : f' ≫ p₂E = 0 := by apply ModuleCat.hom_ext; apply LinearMap.ext; intro _; rfl
    have hSE_E : (ShortComplex.mk f' p₂E hf'p2).ShortExact := by
      rw [shortExact_iff]
      refine ⟨?_, ?_, ?_⟩
      · intro p₁ p₂ h
        have h1 : f.hom p₁ = f.hom p₂ := congrArg (fun z : E => z.1.1) h
        exact (ModuleCat.mono_iff_injective f).1 hSE.mono_f h1
      · intro m
        rcases (ModuleCat.epi_iff_surjective g).1 hSE.epi_g (v.hom m) with ⟨x, hx⟩
        exact ⟨⟨(x, m), hx⟩, rfl⟩
      · rintro ⟨⟨x, m⟩, hxm⟩ hm
        have hm0 : m = 0 := hm
        subst hm0
        change g.hom x = v.hom 0 at hxm
        rw [map_zero] at hxm
        rcases (ShortComplex.moduleCat_exact_iff _).1 hSE.exact x hxm with ⟨p, hp⟩
        exact ⟨p, Subtype.ext (Prod.ext hp rfl)⟩
    by_cases hsm' : IsSplitMono f'
    · have hse2 : IsSplitEpi p₂E := (shortExact_split_iff hSE_E).1 hsm'
      refine ⟨section_ p₂E ≫ p₁E, ?_⟩
      rw [Category.assoc]
      have hp1g : p₁E ≫ g = p₂E ≫ v := by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro e; exact e.2
      rw [hp1g, ← Category.assoc, IsSplitEpi.id p₂E, Category.id_comp]
    · exfalso
      rcases hLeftAS E inferInstance f' hsm' with ⟨u, hu⟩
      let a : X ⟶ X := u ≫ p₁E
      let b : X ⟶ M := u ≫ p₂E
      have hfa : f ≫ a = f := by
        dsimp only [a]; rw [← Category.assoc, hu]; apply ModuleCat.hom_ext; apply LinearMap.ext; intro _; rfl
      have hfb : f ≫ b = 0 := by dsimp only [b]; rw [← Category.assoc, hu]; exact hf'p2
      have hsurjg := (ModuleCat.epi_iff_surjective g).1 hSE.epi_g
      have hker_b : ∀ x : X, g.hom x = 0 → b.hom x = 0 := fun x hx => by
        rcases (ShortComplex.moduleCat_exact_iff _).1 hSE.exact x hx with ⟨p, rfl⟩
        exact hom_eq_apply hfb p
      let c : Z ⟶ M := ModuleCat.ofHom
        { toFun := fun z => b.hom (Classical.choose (hsurjg z))
          map_add' := fun z₁ z₂ => by
            have hd : g.hom (Classical.choose (hsurjg (z₁ + z₂)) -
                (Classical.choose (hsurjg z₁) + Classical.choose (hsurjg z₂))) = 0 := by
              rw [map_sub, map_add, Classical.choose_spec (hsurjg _),
                Classical.choose_spec (hsurjg _), Classical.choose_spec (hsurjg _), sub_self]
            have hz := hker_b _ hd
            rw [map_sub, map_add, sub_eq_zero] at hz; exact hz
          map_smul' := fun r z => by
            have hd : g.hom (Classical.choose (hsurjg (r • z)) - r • Classical.choose (hsurjg z)) = 0 := by
              rw [map_sub, map_smul, Classical.choose_spec (hsurjg _),
                Classical.choose_spec (hsurjg _), sub_self]
            have hz := hker_b _ hd
            rw [map_sub, map_smul, sub_eq_zero] at hz; exact hz }
      have hgc : g ≫ c = b := by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
        change b.hom (Classical.choose (hsurjg (g.hom x))) = b.hom x
        have hd : g.hom (Classical.choose (hsurjg (g.hom x)) - x) = 0 := by
          rw [map_sub, Classical.choose_spec (hsurjg (g.hom x)), sub_self]
        have hz := hker_b _ hd
        rw [map_sub, sub_eq_zero] at hz; exact hz
      let w : Z ⟶ Z := c ≫ v
      have hag : a ≫ g = g ≫ w := by
        dsimp only [a, w]
        rw [← Category.assoc g, hgc]
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
        exact (u.hom x).2
      have hw_notIso : ¬ IsIso w := fun hiso => hnotSE ⟨⟨(asIso w).inv ≫ c, by
        rw [Category.assoc]; exact (asIso w).inv_hom_id⟩⟩
      rcases indecomp_end_isIso_or_nilpotent K hZ_ind w with hiso | ⟨d, hd⟩
      · exact hw_notIso hiso
      · have hpow : ∀ k : ℕ, (∀ p : P, (a.hom ^ k) (f.hom p) = f.hom p) ∧
            ∀ x : X, g.hom ((a.hom ^ k) x) = (w.hom ^ k) (g.hom x) := fun k => by
          induction k with
          | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
          | succ k ih =>
            refine ⟨fun p => ?_, fun x => ?_⟩
            · rw [pow_succ', Module.End.mul_apply, ih.1 p]; exact hom_eq_apply hfa p
            · rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply, ← ih.2 x]
              exact hom_eq_apply hag ((a.hom ^ k) x)
        have hgd : ∀ x : X, g.hom ((a.hom ^ d) x) = 0 := fun x => by
          rw [(hpow d).2 x, hd]; rfl
        have him : ∀ x : X, ∃ p : P, f.hom p = (a.hom ^ d) x := fun x =>
          (ShortComplex.moduleCat_exact_iff _).1 hSE.exact ((a.hom ^ d) x) (hgd x)
        let r : X ⟶ P := ModuleCat.ofHom
          { toFun := fun x => Classical.choose (him x)
            map_add' := fun x y => by
              apply (ModuleCat.mono_iff_injective f).1 hSE.mono_f
              calc f.hom (Classical.choose (him (x + y)))
                  = (a.hom ^ d) (x + y) := Classical.choose_spec (him (x + y))
                _ = (a.hom ^ d) x + (a.hom ^ d) y := map_add (a.hom ^ d) x y
                _ = f.hom (Classical.choose (him x)) + f.hom (Classical.choose (him y)) := by
                      rw [Classical.choose_spec (him x), Classical.choose_spec (him y)]
                _ = f.hom (Classical.choose (him x) + Classical.choose (him y)) := (map_add f.hom _ _).symm
            map_smul' := fun s x => by
              apply (ModuleCat.mono_iff_injective f).1 hSE.mono_f
              calc f.hom (Classical.choose (him (s • x)))
                  = (a.hom ^ d) (s • x) := Classical.choose_spec (him (s • x))
                _ = s • (a.hom ^ d) x := map_smul (a.hom ^ d) s x
                _ = s • f.hom (Classical.choose (him x)) := by rw [Classical.choose_spec (him x)]
                _ = f.hom (s • Classical.choose (him x)) := (map_smul f.hom _ _).symm }
        have hfr : f ≫ r = 𝟙 P := by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro p
          apply (ModuleCat.mono_iff_injective f).1 hSE.mono_f
          change f.hom (Classical.choose (him (f.hom p))) = f.hom p
          rw [Classical.choose_spec (him (f.hom p)), (hpow d).1 p]
        exact hnotSplitMono ⟨⟨r, hfr⟩⟩
  exact ⟨S, rfl, inferInstance, inferInstance, inferInstance, hSE, hnotSplitMono, hnotSplitEpi,
    hLeftAS, hRightAS⟩

end MainARExistence

end MO289656.ARExistence

/-!
# Dominant Dimension, Horseshoe Chain-Map Lift, and Main Induction

Clean-room module for `mo-289656`:
- `epiDesc`: universal descent of morphisms along epimorphisms in `ModuleCat.{u} A`.
- `ProjInjRes k M` and `HasDomDimGE k M`: length-`k` f.g. projective-injective coresolutions.
- Horseshoe exact-sequence lemmas (`hasDomDimGE_mid`, `hasDomDimGE_left`, `hasDomDimGE_of_isKSyzygy`).
- `ResHom`, `lift_shortExact_projInjRes` (`k`-step Horseshoe chain-map lift with proj-inj correction `E`).
- `nullHomotopy_factors_projInj`: chain map lifting a map through an injective factors through a proj-inj.
- `domDimAlgGE_of_AR_hypothesis`: main induction proving `DomDimAlgGE n A`.
- `embeds_proj_of_hasDomDimGE_of_isCosyzygy`: connecting `HasDomDimGE` to `OMA.S_mo_289656.IsCosyzygy`.
-/

namespace MO289656.DomDim

open CategoryTheory OMA.S_mo_289656
open MO289656.FinDimAlg MO289656.TorsionFree MO289656.ARExistence
open scoped Classical

universe u

variable {A : Type u} [Ring A]

/-! ## Section 0: Helper `epiDesc` and `isKSyzygy_of_le` -/

/-- Descend a morphism `f : X ⟶ Z` along an epimorphism `g : X ⟶ Y` when `ker g ⊆ ker f`. -/
noncomputable def epiDesc {X Y Z : ModuleCat.{u} A} (g : X ⟶ Y) [Epi g] (f : X ⟶ Z)
    (hker : ∀ x : X, g.hom x = 0 → f.hom x = 0) : Y ⟶ Z :=
  have hsurj : Function.Surjective g.hom := (ModuleCat.epi_iff_surjective g).1 inferInstance
  ModuleCat.ofHom
    { toFun := fun y => f.hom (Classical.choose (hsurj y))
      map_add' := fun y₁ y₂ => by
        have hd : g.hom (Classical.choose (hsurj (y₁ + y₂)) -
            (Classical.choose (hsurj y₁) + Classical.choose (hsurj y₂))) = 0 := by
          rw [map_sub, map_add, Classical.choose_spec (hsurj _),
            Classical.choose_spec (hsurj _), Classical.choose_spec (hsurj _), sub_self]
        have hz := hker _ hd
        rw [map_sub, map_add, sub_eq_zero] at hz; exact hz
      map_smul' := fun a y => by
        have hd : g.hom (Classical.choose (hsurj (a • y)) - a • Classical.choose (hsurj y)) = 0 := by
          rw [map_sub, map_smul, Classical.choose_spec (hsurj _),
            Classical.choose_spec (hsurj _), sub_self]
        have hz := hker _ hd
        rw [map_sub, map_smul, sub_eq_zero] at hz; exact hz }

lemma epiDesc_comp {X Y Z : ModuleCat.{u} A} (g : X ⟶ Y) [Epi g] (f : X ⟶ Z)
    (hker : ∀ x : X, g.hom x = 0 → f.hom x = 0) :
    g ≫ epiDesc g f hker = f := by
  have hsurj : Function.Surjective g.hom := (ModuleCat.epi_iff_surjective g).1 inferInstance
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
  change f.hom (Classical.choose (hsurj (g.hom x))) = f.hom x
  have hd : g.hom (Classical.choose (hsurj (g.hom x)) - x) = 0 := by
    rw [map_sub, Classical.choose_spec (hsurj (g.hom x)), sub_self]
  have hz := hker _ hd
  rw [map_sub, sub_eq_zero] at hz; exact hz

lemma epiDesc_apply {X Y Z : ModuleCat.{u} A} (g : X ⟶ Y) [Epi g] (f : X ⟶ Z)
    (hker : ∀ x : X, g.hom x = 0 → f.hom x = 0) (x : X) :
    (epiDesc g f hker).hom (g.hom x) = f.hom x :=
  hom_eq_apply (epiDesc_comp g f hker) x

lemma isKSyzygy_of_le : ∀ {j₁ j₂ : ℕ} {M : ModuleCat.{u} A}, j₁ ≤ j₂ → IsKSyzygy j₂ M → IsKSyzygy j₁ M
  | 0, _, _, _, _ => trivial
  | j₁ + 1, 0, _, hle, _ => by omega
  | j₁ + 1, j₂ + 1, _, hle, ⟨Q, L, ι, π, h, hfinQ, hprojQ, hfinL, hSE, hL⟩ =>
    ⟨Q, L, ι, π, h, hfinQ, hprojQ, hfinL, hSE, isKSyzygy_of_le (by omega) hL⟩

/-! ## Section 1: Projective-Injective Coresolutions and Dominant Dimension -/

/-- A length-`k` coresolution of `M` by finitely generated projective-injective modules. -/
inductive ProjInjRes : ℕ → ModuleCat.{u} A → Type (u + 1)
  | zero (M : ModuleCat.{u} A) : ProjInjRes 0 M
  | succ {k : ℕ} {M I Q : ModuleCat.{u} A} (f : M ⟶ I) (g : I ⟶ Q) (h : f ≫ g = 0)
      (hfin : Module.Finite A I) (hproj : Projective I) (hinj : Injective I)
      (hSE : (ShortComplex.mk f g h).ShortExact) (tail : ProjInjRes k Q) : ProjInjRes (k + 1) M

/-- Head projections of `ProjInjRes (k + 1) M`. -/
def ProjInjRes.headI {k : ℕ} {M : ModuleCat.{u} A} : ProjInjRes (k + 1) M → ModuleCat.{u} A
  | .succ (I := I) _ _ _ _ _ _ _ _ => I

def ProjInjRes.headQ {k : ℕ} {M : ModuleCat.{u} A} : ProjInjRes (k + 1) M → ModuleCat.{u} A
  | .succ (Q := Q) _ _ _ _ _ _ _ _ => Q

def ProjInjRes.headF {k : ℕ} {M : ModuleCat.{u} A} : (r : ProjInjRes (k + 1) M) → (M ⟶ r.headI)
  | .succ f _ _ _ _ _ _ _ => f

def ProjInjRes.headG {k : ℕ} {M : ModuleCat.{u} A} : (r : ProjInjRes (k + 1) M) → (r.headI ⟶ r.headQ)
  | .succ _ g _ _ _ _ _ _ => g

lemma ProjInjRes.headH {k : ℕ} {M : ModuleCat.{u} A} : (r : ProjInjRes (k + 1) M) → r.headF ≫ r.headG = 0
  | .succ _ _ h _ _ _ _ _ => h

lemma ProjInjRes.headFin {k : ℕ} {M : ModuleCat.{u} A} : (r : ProjInjRes (k + 1) M) → Module.Finite A r.headI
  | .succ _ _ _ hfin _ _ _ _ => hfin

lemma ProjInjRes.headProj {k : ℕ} {M : ModuleCat.{u} A} : (r : ProjInjRes (k + 1) M) → Projective r.headI
  | .succ _ _ _ _ hproj _ _ _ => hproj

lemma ProjInjRes.headInj {k : ℕ} {M : ModuleCat.{u} A} : (r : ProjInjRes (k + 1) M) → Injective r.headI
  | .succ _ _ _ _ _ hinj _ _ => hinj

lemma ProjInjRes.headSE {k : ℕ} {M : ModuleCat.{u} A} :
    (r : ProjInjRes (k + 1) M) → (ShortComplex.mk r.headF r.headG r.headH).ShortExact
  | .succ _ _ _ _ _ _ hSE _ => hSE

def ProjInjRes.headTail {k : ℕ} {M : ModuleCat.{u} A} : (r : ProjInjRes (k + 1) M) → ProjInjRes k r.headQ
  | .succ _ _ _ _ _ _ _ tail => tail

/-- The `k`-th cosyzygy object at the end of a length-`k` projective-injective coresolution. -/
def ProjInjRes.endObj : ∀ {k : ℕ} {M : ModuleCat.{u} A}, ProjInjRes k M → ModuleCat.{u} A
  | 0, M, .zero _ => M
  | _ + 1, _, .succ _ _ _ _ _ _ _ tail => tail.endObj

lemma ProjInjRes.endObj_finite (K : Type u) [Field K] [Algebra K A] [FiniteDimensional K A] :
    ∀ {k : ℕ} {M : ModuleCat.{u} A} [Module.Finite A M] (res : ProjInjRes k M),
      Module.Finite A res.endObj
  | 0, _, hM, .zero _ => hM
  | _ + 1, _, _, .succ _ g _ hfin _ _ hSE tail => by
    haveI : Module.Finite A _ := hfin
    haveI : Epi g := hSE.epi_g
    haveI : Module.Finite A _ := moduleFinite_of_epi K g
    exact tail.endObj_finite K

/-- `M` has dominant dimension at least `k`. -/
def HasDomDimGE (k : ℕ) (M : ModuleCat.{u} A) : Prop :=
  Nonempty (ProjInjRes k M)

/-- The algebra `A` has dominant dimension at least `k`. -/
def DomDimAlgGE (k : ℕ) (A : Type u) [Ring A] : Prop :=
  ∀ P : ModuleCat.{u} A, Module.Finite A P → Projective P → HasDomDimGE k P

/-- Zero module in `ModuleCat.{u} A`. -/
abbrev zeroObj : ModuleCat.{u} A := ModuleCat.of A PUnit

lemma zeroObj_finite : Module.Finite A (zeroObj (A := A)) := by
  refine ⟨⟨∅, ?_⟩⟩
  rw [eq_top_iff]; intro x _
  rw [Subsingleton.elim x (0 : PUnit)]
  exact Submodule.zero_mem _

lemma zeroObj_projective : Projective (zeroObj (A := A)) :=
  ⟨fun {_ _} _ _ _ => ⟨0, by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    rw [show x = 0 from Subsingleton.elim x 0, map_zero, map_zero]⟩⟩

lemma zeroObj_injective : Injective (zeroObj (A := A)) :=
  ⟨fun {_ _} _ _ _ => ⟨0, by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro _; exact Subsingleton.elim _ _⟩⟩

/-- Trivial length-`k` coresolution of `zeroObj`. -/
def zeroRes : ∀ k : ℕ, ProjInjRes k (zeroObj (A := A))
  | 0 => .zero zeroObj
  | k + 1 =>
    .succ (0 : zeroObj ⟶ zeroObj) (0 : zeroObj ⟶ zeroObj) Limits.zero_comp
      zeroObj_finite zeroObj_projective zeroObj_injective
      (by
        rw [shortExact_iff]
        exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨PUnit.unit, rfl⟩,
          fun _ _ => ⟨PUnit.unit, Subsingleton.elim _ _⟩⟩)
      (zeroRes k)

/-- Trivial length-`k` coresolution of a f.g. projective-injective module `E`. -/
def trivRes : ∀ (k : ℕ) (E : ModuleCat.{u} A) [Module.Finite A E] [Projective E] [Injective E],
    ProjInjRes k E
  | 0, E, _, _, _ => .zero E
  | k + 1, E, hfin, hproj, hinj =>
    .succ (𝟙 E) (0 : E ⟶ zeroObj) Limits.comp_zero hfin hproj hinj
      (by
        rw [shortExact_iff]
        exact ⟨fun _ _ h => h, fun _ => ⟨0, Subsingleton.elim _ _⟩, fun x _ => ⟨x, rfl⟩⟩)
      (zeroRes k)

lemma trivRes_endObj_props :
    ∀ (k : ℕ) (E : ModuleCat.{u} A) [Module.Finite A E] [Projective E] [Injective E],
      Module.Finite A (trivRes k E).endObj ∧ Projective (trivRes k E).endObj ∧
      Injective (trivRes k E).endObj
  | 0, _, hfin, hproj, hinj => ⟨hfin, hproj, hinj⟩
  | k + 1, _, _, _, _ => by
    suffices ∀ m, Module.Finite A (zeroRes (A := A) m).endObj ∧
        Projective (zeroRes (A := A) m).endObj ∧ Injective (zeroRes (A := A) m).endObj from this k
    intro m; induction m with
    | zero => exact ⟨zeroObj_finite, zeroObj_projective, zeroObj_injective⟩
    | succ m ih => exact ih

def ProjInjRes.weaken : ∀ {k : ℕ} {M : ModuleCat.{u} A}, ProjInjRes (k + 1) M → ProjInjRes k M
  | 0, M, _ => .zero M
  | _ + 1, _, .succ f g h hfin hproj hinj hSE tail =>
    .succ f g h hfin hproj hinj hSE tail.weaken

lemma hasDomDimGE_of_le {k₁ k₂ : ℕ} {M : ModuleCat.{u} A} (hle : k₁ ≤ k₂) :
    HasDomDimGE k₂ M → HasDomDimGE k₁ M := by
  induction hle with
  | refl => exact fun h => h
  | @step m _ ih => intro h; rcases h with ⟨res⟩; exact ih ⟨res.weaken⟩

def ProjInjRes.ofIso {k : ℕ} {M N : ModuleCat.{u} A} (e : M ≅ N) :
    ProjInjRes k N → ProjInjRes k M := by
  cases k with
  | zero => intro _; exact .zero M
  | succ k =>
    intro res
    cases res with
    | succ f g h hfin hproj hinj hSE tail =>
      haveI : Mono f := hSE.mono_f
      refine .succ (e.hom ≫ f) g (by rw [Category.assoc, h, Limits.comp_zero]) hfin hproj hinj ?_ tail
      rw [shortExact_iff]
      refine ⟨(ModuleCat.mono_iff_injective (e.hom ≫ f)).1 (mono_comp e.hom f),
        (ModuleCat.epi_iff_surjective g).1 hSE.epi_g, ?_⟩
      intro x hx
      rcases (ShortComplex.moduleCat_exact_iff _).1 hSE.exact x hx with ⟨y, rfl⟩
      exact ⟨e.inv.hom y, by
        change f.hom (e.hom.hom (e.inv.hom y)) = f.hom y
        rw [← hom_comp_apply e.inv e.hom, e.inv_hom_id]; rfl⟩

lemma hasDomDimGE_of_iso {k : ℕ} {M N : ModuleCat.{u} A} (e : M ≅ N) (h : HasDomDimGE k N) :
    HasDomDimGE k M :=
  h.elim fun res => ⟨res.ofIso e⟩

/-- Direct product of two length-`k` projective-injective coresolutions. -/
def prodRes : ∀ {k : ℕ} {M N : ModuleCat.{u} A},
    ProjInjRes k M → ProjInjRes k N → ProjInjRes k (prodObj M N)
  | 0, M, N, .zero _, .zero _ => .zero (prodObj M N)
  | _ + 1, M, N,
      .succ fM gM hM hfinM hprojM hinjM hSEM tailM,
      .succ fN gN hN hfinN hprojN hinjN hSEN tailN =>
    let fP : prodObj M N ⟶ prodObj _ _ := prodLift (prodFst M N ≫ fM) (prodSnd M N ≫ fN)
    let gP : prodObj _ _ ⟶ prodObj _ _ := prodLift (prodFst _ _ ≫ gM) (prodSnd _ _ ≫ gN)
    have hP : fP ≫ gP = 0 := by
      apply ModuleCat.hom_ext; apply LinearMap.ext; rintro ⟨x, y⟩; apply Prod.ext
      · exact hom_eq_apply hM x
      · exact hom_eq_apply hN y
    have hSEP : (ShortComplex.mk fP gP hP).ShortExact := by
      rw [shortExact_iff]
      refine ⟨?_, ?_, ?_⟩
      · rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hxy
        exact Prod.ext
          ((ModuleCat.mono_iff_injective fM).1 hSEM.mono_f (congrArg Prod.fst hxy))
          ((ModuleCat.mono_iff_injective fN).1 hSEN.mono_f (congrArg Prod.snd hxy))
      · rintro ⟨u, v⟩
        rcases (ModuleCat.epi_iff_surjective gM).1 hSEM.epi_g u with ⟨x, hx⟩
        rcases (ModuleCat.epi_iff_surjective gN).1 hSEN.epi_g v with ⟨y, hy⟩
        exact ⟨(x, y), Prod.ext hx hy⟩
      · rintro ⟨x, y⟩ hxy
        rcases (ShortComplex.moduleCat_exact_iff _).1 hSEM.exact x (congrArg Prod.fst hxy) with ⟨a, ha⟩
        rcases (ShortComplex.moduleCat_exact_iff _).1 hSEN.exact y (congrArg Prod.snd hxy) with ⟨b, hb⟩
        exact ⟨(a, b), Prod.ext ha hb⟩
    haveI := hfinM; haveI := hfinN; haveI := hprojM; haveI := hprojN; haveI := hinjM; haveI := hinjN
    .succ fP gP hP (prodObj_finite _ _) projective_prodObj injective_prodObj hSEP (prodRes tailM tailN)

lemma prodRes_endObj : ∀ {k : ℕ} {M N : ModuleCat.{u} A}
    (resM : ProjInjRes k M) (resN : ProjInjRes k N),
    (prodRes resM resN).endObj = prodObj resM.endObj resN.endObj
  | 0, _, _, .zero _, .zero _ => rfl
  | _ + 1, _, _, .succ _ _ _ _ _ _ _ tailM, .succ _ _ _ _ _ _ _ tailN =>
    prodRes_endObj tailM tailN

/-- Finite indexed product `piObj` of length-`k` projective-injective coresolutions. -/
def piObjRes {r : ℕ} : ∀ {k : ℕ} {F : Fin r → ModuleCat.{u} A},
    (∀ j, ProjInjRes k (F j)) → ProjInjRes k (piObj F)
  | 0, F, _ => .zero (piObj F)
  | k + 1, F, res =>
    let I : Fin r → ModuleCat.{u} A := fun j => (res j).headI
    let Q : Fin r → ModuleCat.{u} A := fun j => (res j).headQ
    let fPi : piObj F ⟶ piObj I := ModuleCat.ofHom
      { toFun := fun x j => (res j).headF.hom (x j)
        map_add' := fun x y => funext fun j => map_add (res j).headF.hom _ _
        map_smul' := fun a x => funext fun j => map_smul (res j).headF.hom a _ }
    let gPi : piObj I ⟶ piObj Q := ModuleCat.ofHom
      { toFun := fun x j => (res j).headG.hom (x j)
        map_add' := fun x y => funext fun j => map_add (res j).headG.hom _ _
        map_smul' := fun a x => funext fun j => map_smul (res j).headG.hom a _ }
    have hPi : fPi ≫ gPi = 0 := by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; funext j
      exact hom_eq_apply (res j).headH (x j)
    have hSEPi : (ShortComplex.mk fPi gPi hPi).ShortExact := by
      rw [shortExact_iff]
      refine ⟨?_, ?_, ?_⟩
      · intro x y hxy; funext j
        exact (ModuleCat.mono_iff_injective (res j).headF).1 (res j).headSE.mono_f (congrFun hxy j)
      · intro q
        have hex : ∀ j, ∃ y : I j, (res j).headG.hom y = q j := fun j =>
          (ModuleCat.epi_iff_surjective (res j).headG).1 (res j).headSE.epi_g (q j)
        exact ⟨fun j => Classical.choose (hex j), funext fun j => Classical.choose_spec (hex j)⟩
      · intro x hx
        have hex : ∀ j, ∃ y : F j, (res j).headF.hom y = x j := fun j =>
          (ShortComplex.moduleCat_exact_iff _).1 (res j).headSE.exact (x j) (congrFun hx j)
        exact ⟨fun j => Classical.choose (hex j), funext fun j => Classical.choose_spec (hex j)⟩
    haveI : ∀ j, Module.Finite A (I j) := fun j => (res j).headFin
    haveI : ∀ j, Projective (I j) := fun j => (res j).headProj
    haveI : ∀ j, Injective (I j) := fun j => (res j).headInj
    have hprojPi : Projective (piObj I) := by
      refine ⟨fun {E X} u p hp => ?_⟩
      refine ⟨∑ j : Fin r, piProj I j ≫ Projective.factorThru (piSingle I j ≫ u) p, ?_⟩
      rw [Preadditive.sum_comp]
      have hterm : ∀ j : Fin r, (piProj I j ≫ Projective.factorThru (piSingle I j ≫ u) p) ≫ p =
          (piProj I j ≫ piSingle I j) ≫ u := fun j => by
        rw [Category.assoc, Projective.factorThru_comp, Category.assoc]
      simp_rw [hterm, ← Preadditive.sum_comp, piObj_sum_id, Category.id_comp]
    have hinjPi : Injective (piObj I) := by
      refine ⟨fun {X Y} u m hm => ?_⟩
      refine ⟨∑ j : Fin r, Injective.factorThru (u ≫ piProj I j) m ≫ piSingle I j, ?_⟩
      rw [Preadditive.comp_sum]
      have hterm : ∀ j : Fin r, m ≫ (Injective.factorThru (u ≫ piProj I j) m ≫ piSingle I j) =
          u ≫ (piProj I j ≫ piSingle I j) := fun j => by
        rw [← Category.assoc, Injective.comp_factorThru, Category.assoc]
      simp_rw [hterm, ← Preadditive.comp_sum, piObj_sum_id, Category.comp_id]
    .succ fPi gPi hPi (piObj_finite I) hprojPi hinjPi hSEPi (piObjRes fun j => (res j).headTail)

lemma piObjRes_endObj {r : ℕ} : ∀ {k : ℕ} {F : Fin r → ModuleCat.{u} A}
    (res : ∀ j, ProjInjRes k (F j)),
    (piObjRes res).endObj = piObj (fun j => (res j).endObj)
  | 0, _, res => congrArg piObj (funext fun j => by cases res j; rfl)
  | _ + 1, _, res => by
    have h1 := piObjRes_endObj (fun j => (res j).headTail)
    change (piObjRes (fun j => (res j).headTail)).endObj = _
    rw [h1]
    congr 1; funext j; cases res j; rfl

/-! ## Section 2: Exact-Sequence Lemmas for Dominant Dimension -/

/-- Horseshoe lemma for dominant dimension: if `0 → U → V → W → 0` is short exact and
`HasDomDimGE k U` and `HasDomDimGE k W`, then `HasDomDimGE k V`. -/
lemma hasDomDimGE_mid : ∀ {k : ℕ} {U V W : ModuleCat.{u} A}
    {h : U ⟶ V} {p : V ⟶ W} {hhp : h ≫ p = 0},
    (ShortComplex.mk h p hhp).ShortExact →
    HasDomDimGE k U → HasDomDimGE k W → HasDomDimGE k V
  | 0, _, _, _, _, _, _, _, _, _ => ⟨.zero _⟩
  | _ + 1, U, V, W, h, p, hhp, hSE, ⟨resU⟩, ⟨resW⟩ => by
    cases resU with
    | succ fU gU hU hfinU hprojU hinjU hSEU tailU =>
      cases resW with
      | succ fW gW hW hfinW hprojW hinjW hSEW tailW =>
        rename_i IU QU IW QW
        haveI := hfinU; haveI := hprojU; haveI := hinjU
        haveI := hfinW; haveI := hprojW; haveI := hinjW
        haveI : Mono h := hSE.mono_f
        haveI : Epi gU := hSEU.epi_g
        let α : V ⟶ IU := Injective.factorThru fU h
        have hα : h ≫ α = fU := Injective.comp_factorThru fU h
        let fV : V ⟶ prodObj IU IW := prodLift α (p ≫ fW)
        have hfV_mono : Mono fV := by
          rw [ModuleCat.mono_iff_injective]
          intro v₁ v₂ hv
          have h2 : fW.hom (p.hom v₁) = fW.hom (p.hom v₂) := congrArg Prod.snd hv
          have hp12 : p.hom (v₁ - v₂) = 0 := by
            rw [map_sub, (ModuleCat.mono_iff_injective fW).1 hSEW.mono_f h2, sub_self]
          rcases (ShortComplex.moduleCat_exact_iff _).1 hSE.exact (v₁ - v₂) hp12 with ⟨u, hu⟩
          have h1 : α.hom (v₁ - v₂) = 0 := by
            rw [map_sub, show α.hom v₁ = α.hom v₂ from congrArg Prod.fst hv, sub_self]
          rw [← hu, ← hom_comp_apply h α, hα] at h1
          have hu0 : u = 0 := (ModuleCat.mono_iff_injective fU).1 hSEU.mono_f (h1.trans (map_zero _).symm)
          rw [hu0, map_zero] at hu
          exact sub_eq_zero.1 hu.symm
        let QV := ModuleCat.of A (prodObj IU IW ⧸ LinearMap.range fV.hom)
        let gV : prodObj IU IW ⟶ QV := ModuleCat.ofHom (LinearMap.range fV.hom).mkQ
        have hSEV : (ShortComplex.mk fV gV (by
            apply ModuleCat.hom_ext; apply LinearMap.ext; intro v
            exact (Submodule.Quotient.mk_eq_zero _).2 ⟨v, rfl⟩)).ShortExact :=
          shortExact_of_mono fV
        let hQ : QU ⟶ QV := epiDesc gU (prodInl IU IW ≫ gV) fun x hx => by
          rcases (ShortComplex.moduleCat_exact_iff _).1 hSEU.exact x hx with ⟨u, rfl⟩
          exact (Submodule.Quotient.mk_eq_zero _).2 ⟨h.hom u, Prod.ext
            (by change α.hom (h.hom u) = fU.hom u; exact hom_eq_apply hα u)
            (by change fW.hom (p.hom (h.hom u)) = 0; rw [← hom_comp_apply h p, hhp]; exact map_zero _)⟩
        have hhQ_comm : ∀ x : IU, hQ.hom (gU.hom x) = gV.hom (x, 0) :=
          epiDesc_apply gU (prodInl IU IW ≫ gV) _
        let pQ : QV ⟶ QW := ModuleCat.ofHom
          ((LinearMap.range fV.hom).liftQ (prodSnd IU IW ≫ gW).hom (by
            rintro _ ⟨v, rfl⟩
            change gW.hom (fW.hom (p.hom v)) = 0
            exact hom_eq_apply hW (p.hom v)))
        have hhQpQ : hQ ≫ pQ = 0 := by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro q
          rcases (ModuleCat.epi_iff_surjective gU).1 hSEU.epi_g q with ⟨x, rfl⟩
          change pQ.hom (hQ.hom (gU.hom x)) = 0
          rw [hhQ_comm x]; exact map_zero gW.hom
        have hSEQ : (ShortComplex.mk hQ pQ hhQpQ).ShortExact := by
          rw [shortExact_iff]
          refine ⟨?_, ?_, ?_⟩
          · intro q₁ q₂ hq
            rcases (ModuleCat.epi_iff_surjective gU).1 hSEU.epi_g q₁ with ⟨x₁, rfl⟩
            rcases (ModuleCat.epi_iff_surjective gU).1 hSEU.epi_g q₂ with ⟨x₂, rfl⟩
            have h1 : gV.hom (x₁ - x₂, 0) = 0 := by
              rw [show (x₁ - x₂, (0 : IW)) = (x₁, 0) - (x₂, 0) by apply Prod.ext <;> simp,
                map_sub, ← hhQ_comm x₁, ← hhQ_comm x₂, hq, sub_self]
            rcases (Submodule.Quotient.mk_eq_zero _).1 h1 with ⟨v, hv⟩
            have hv2 : fW.hom (p.hom v) = 0 := congrArg Prod.snd hv
            have hpv : p.hom v = 0 := (ModuleCat.mono_iff_injective fW).1 hSEW.mono_f (hv2.trans (map_zero _).symm)
            rcases (ShortComplex.moduleCat_exact_iff _).1 hSE.exact v hpv with ⟨u, rfl⟩
            have hv1 : fU.hom u = x₁ - x₂ := by
              have h1' : α.hom (h.hom u) = x₁ - x₂ := congrArg Prod.fst hv
              rwa [← hom_comp_apply h α, hα] at h1'
            have hg0 : gU.hom (x₁ - x₂) = 0 := by rw [← hv1]; exact hom_eq_apply hU u
            rwa [map_sub, sub_eq_zero] at hg0
          · intro w
            rcases (ModuleCat.epi_iff_surjective gW).1 hSEW.epi_g w with ⟨y, rfl⟩
            exact ⟨gV.hom (0, y), rfl⟩
          · intro z hz
            rcases Submodule.Quotient.mk_surjective (LinearMap.range fV.hom) z with ⟨⟨x, y⟩, rfl⟩
            have hy : gW.hom y = 0 := hz
            rcases (ShortComplex.moduleCat_exact_iff _).1 hSEW.exact y hy with ⟨w, rfl⟩
            rcases (ModuleCat.epi_iff_surjective p).1 hSE.epi_g w with ⟨v, rfl⟩
            refine ⟨gU.hom (x - α.hom v), ?_⟩
            rw [hhQ_comm (x - α.hom v)]
            change Submodule.Quotient.mk (x - α.hom v, (0 : IW)) = Submodule.Quotient.mk (x, fW.hom (p.hom v))
            rw [Submodule.Quotient.eq]
            refine ⟨-v, ?_⟩
            apply Prod.ext
            · change α.hom (-v) = (x - α.hom v) - x; rw [map_neg]; abel
            · change fW.hom (p.hom (-v)) = 0 - fW.hom (p.hom v); rw [map_neg, map_neg]; abel
        rcases hasDomDimGE_mid hSEQ ⟨tailU⟩ ⟨tailW⟩ with ⟨tailV⟩
        exact ⟨.succ fV gV _ (prodObj_finite IU IW) projective_prodObj injective_prodObj hSEV tailV⟩

/-- Left exact-sequence lemma for dominant dimension: if `0 → U → V → W → 0` is short exact,
`HasDomDimGE (k + 1) V`, and `HasDomDimGE k W`, then `HasDomDimGE (k + 1) U`. -/
lemma hasDomDimGE_left {k : ℕ} {U V W : ModuleCat.{u} A}
    {h : U ⟶ V} {p : V ⟶ W} {hhp : h ≫ p = 0}
    (hSE : (ShortComplex.mk h p hhp).ShortExact)
    (hV : HasDomDimGE (k + 1) V) (hW : HasDomDimGE k W) : HasDomDimGE (k + 1) U := by
  rcases hV with ⟨resV⟩
  cases resV with
  | succ fV gV hfgV hfinV hprojV hinjV hSEV tailV =>
    rename_i IV QV
    haveI : Mono h := hSE.mono_f
    haveI : Epi p := hSE.epi_g
    haveI : Mono fV := hSEV.mono_f
    let fU : U ⟶ IV := h ≫ fV
    haveI : Mono fU := mono_comp h fV
    let QU := ModuleCat.of A (IV ⧸ LinearMap.range fU.hom)
    let gU : IV ⟶ QU := ModuleCat.ofHom (LinearMap.range fU.hom).mkQ
    have hSEU : (ShortComplex.mk fU gU (by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro u
        exact (Submodule.Quotient.mk_eq_zero _).2 ⟨u, rfl⟩)).ShortExact :=
      shortExact_of_mono fU
    let ιW : W ⟶ QU := epiDesc p (fV ≫ gU) fun v hv => by
      rcases (ShortComplex.moduleCat_exact_iff _).1 hSE.exact v hv with ⟨u, rfl⟩
      exact (Submodule.Quotient.mk_eq_zero _).2 ⟨u, rfl⟩
    have hιW_comm : ∀ v : V, ιW.hom (p.hom v) = gU.hom (fV.hom v) := epiDesc_apply p (fV ≫ gU) _
    let πQ : QU ⟶ QV := ModuleCat.ofHom
      ((LinearMap.range fU.hom).liftQ gV.hom (by
        rintro _ ⟨u, rfl⟩; exact hom_eq_apply hfgV (h.hom u)))
    have hιπ : ιW ≫ πQ = 0 := by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro w
      rcases (ModuleCat.epi_iff_surjective p).1 hSE.epi_g w with ⟨v, rfl⟩
      change πQ.hom (ιW.hom (p.hom v)) = 0
      rw [hιW_comm v]; exact hom_eq_apply hfgV v
    have hSE3 : (ShortComplex.mk ιW πQ hιπ).ShortExact := by
      rw [shortExact_iff]
      refine ⟨?_, ?_, ?_⟩
      · intro w₁ w₂ hw
        rcases (ModuleCat.epi_iff_surjective p).1 hSE.epi_g w₁ with ⟨v₁, rfl⟩
        rcases (ModuleCat.epi_iff_surjective p).1 hSE.epi_g w₂ with ⟨v₂, rfl⟩
        have h0 : gU.hom (fV.hom (v₁ - v₂)) = 0 := by
          rw [map_sub, map_sub, ← hιW_comm v₁, ← hιW_comm v₂, hw, sub_self]
        rcases (Submodule.Quotient.mk_eq_zero _).1 h0 with ⟨u, hu⟩
        have hvu : h.hom u = v₁ - v₂ := (ModuleCat.mono_iff_injective fV).1 hSEV.mono_f hu
        have hp0 : p.hom (v₁ - v₂) = 0 := by rw [← hvu]; exact hom_eq_apply hhp u
        rwa [map_sub, sub_eq_zero] at hp0
      · intro q
        rcases (ModuleCat.epi_iff_surjective gV).1 hSEV.epi_g q with ⟨x, rfl⟩
        exact ⟨gU.hom x, rfl⟩
      · intro z hz
        rcases Submodule.Quotient.mk_surjective (LinearMap.range fU.hom) z with ⟨x, rfl⟩
        rcases (ShortComplex.moduleCat_exact_iff _).1 hSEV.exact x hz with ⟨v, rfl⟩
        exact ⟨p.hom v, hιW_comm v⟩
    rcases hasDomDimGE_mid hSE3 hW ⟨tailV⟩ with ⟨tailU⟩
    exact ⟨.succ fU gU _ hfinV hprojV hinjV hSEU tailU⟩

/-- Corollary: if `DomDimAlgGE k A` and `IsKSyzygy j M` with `j ≤ k`, then `HasDomDimGE j M`. -/
lemma hasDomDimGE_of_isKSyzygy {k : ℕ} (hdom : DomDimAlgGE k A) :
    ∀ {j : ℕ} {M : ModuleCat.{u} A}, j ≤ k → IsKSyzygy j M → HasDomDimGE j M
  | 0, _, _, _ => ⟨.zero _⟩
  | j + 1, _, hjk, ⟨Q, L, ι, π, hιπ, hfinQ, hprojQ, _, hSE, hL⟩ =>
    hasDomDimGE_left hSE (hasDomDimGE_of_le hjk (hdom Q hfinQ hprojQ))
      (hasDomDimGE_of_isKSyzygy hdom (by omega) hL)

/-! ## Section 3: Chain Maps `ResHom`, `k`-Step Horseshoe Lift, and Null-Homotopy Comparison -/

/-- A chain map between two length-`k` projective-injective coresolutions lifting `h : U ⟶ V`. -/
inductive ResHom : ∀ {k : ℕ} {U V : ModuleCat.{u} A},
    ProjInjRes k U → ProjInjRes k V → (U ⟶ V) → Type (u + 1)
  | zero {U V : ModuleCat.{u} A} (h : U ⟶ V) : ResHom (.zero U) (.zero V) h
  | succ {k : ℕ} {U IU U₁ V IV V₁ : ModuleCat.{u} A}
      {fU : U ⟶ IU} {gU : IU ⟶ U₁} {hU : fU ≫ gU = 0}
      {hfinU hprojU hinjU hSEU} {tailU : ProjInjRes k U₁}
      {fV : V ⟶ IV} {gV : IV ⟶ V₁} {hV : fV ≫ gV = 0}
      {hfinV hprojV hinjV hSEV} {tailV : ProjInjRes k V₁}
      {h : U ⟶ V} (φ₀ : IU ⟶ IV) (h₁ : U₁ ⟶ V₁)
      (hsq1 : fU ≫ φ₀ = h ≫ fV) (hsq2 : gU ≫ h₁ = φ₀ ≫ gV)
      (tail : ResHom tailU tailV h₁) :
      ResHom (.succ fU gU hU hfinU hprojU hinjU hSEU tailU)
             (.succ fV gV hV hfinV hprojV hinjV hSEV tailV) h

/-- Induced map on the `k`-th cosyzygy `endObj`. -/
def ResHom.endMap : ∀ {k : ℕ} {U V : ModuleCat.{u} A}
    {resU : ProjInjRes k U} {resV : ProjInjRes k V} {h : U ⟶ V},
    ResHom resU resV h → (resU.endObj ⟶ resV.endObj)
  | 0, _, _, .zero _, .zero _, _, .zero h => h
  | _ + 1, _, _, .succ _ _ _ _ _ _ _ _, .succ _ _ _ _ _ _ _ _, _, .succ _ _ _ _ tail => tail.endMap

lemma endObj_zero_eq {U : ModuleCat.{u} A} (r : ProjInjRes 0 U) : r.endObj = U := by
  cases r; rfl

lemma ResHom.endMap_zero_eq {U V : ModuleCat.{u} A}
    {resU : ProjInjRes 0 U} {resV : ProjInjRes 0 V} {h : U ⟶ V}
    (Φ : ResHom resU resV h) :
    Φ.endMap = eqToHom (endObj_zero_eq resU) ≫ h ≫ eqToHom (endObj_zero_eq resV).symm := by
  cases Φ; change h = eqToHom rfl ≫ h ≫ eqToHom rfl; simp

/-- Identity chain map. -/
def ResHom.id : ∀ {k : ℕ} {U : ModuleCat.{u} A} (res : ProjInjRes k U), ResHom res res (𝟙 U)
  | 0, U, .zero _ => .zero (𝟙 U)
  | _ + 1, _, .succ _ _ _ _ _ _ _ tail =>
    .succ (𝟙 _) (𝟙 _) (by simp) (by simp) (ResHom.id tail)

lemma ResHom.endMap_id : ∀ {k : ℕ} {U : ModuleCat.{u} A} (res : ProjInjRes k U),
    (ResHom.id res).endMap = 𝟙 res.endObj
  | 0, _, .zero _ => rfl
  | _ + 1, _, .succ _ _ _ _ _ _ _ tail => ResHom.endMap_id tail

/-- Composition of chain maps. -/
def ResHom.comp : ∀ {k : ℕ} {U V W : ModuleCat.{u} A}
    {resU : ProjInjRes k U} {resV : ProjInjRes k V} {resW : ProjInjRes k W}
    {h₁ : U ⟶ V} {h₂ : V ⟶ W},
    ResHom resU resV h₁ → ResHom resV resW h₂ → ResHom resU resW (h₁ ≫ h₂)
  | 0, _, _, _, .zero _, .zero _, .zero _, h₁, h₂, .zero _, .zero _ => .zero (h₁ ≫ h₂)
  | _ + 1, _, _, _, .succ _ _ _ _ _ _ _ _, .succ _ _ _ _ _ _ _ _, .succ _ _ _ _ _ _ _ _,
      _, _, .succ φ₁ k₁ hsq1₁ hsq2₁ t₁, .succ φ₂ k₂ hsq1₂ hsq2₂ t₂ =>
    .succ (φ₁ ≫ φ₂) (k₁ ≫ k₂)
      (by rw [← Category.assoc, hsq1₁, Category.assoc, hsq1₂, ← Category.assoc])
      (by rw [← Category.assoc, hsq2₁, Category.assoc, hsq2₂, ← Category.assoc])
      (t₁.comp t₂)

lemma ResHom.endMap_comp : ∀ {k : ℕ} {U V W : ModuleCat.{u} A}
    {resU : ProjInjRes k U} {resV : ProjInjRes k V} {resW : ProjInjRes k W}
    {h₁ : U ⟶ V} {h₂ : V ⟶ W}
    (Φ : ResHom resU resV h₁) (Ψ : ResHom resV resW h₂),
    (Φ.comp Ψ).endMap = Φ.endMap ≫ Ψ.endMap
  | 0, _, _, _, .zero _, .zero _, .zero _, _, _, .zero _, .zero _ => rfl
  | _ + 1, _, _, _, .succ _ _ _ _ _ _ _ _, .succ _ _ _ _ _ _ _ _, .succ _ _ _ _ _ _ _ _,
      _, _, .succ _ _ _ _ t₁, .succ _ _ _ _ t₂ => ResHom.endMap_comp t₁ t₂

/-- Transport a chain map along equalities of target object and resolution. -/
def ResHom.eqToResHom {k : ℕ} {U V : ModuleCat.{u} A}
    {r₁ : ProjInjRes k U} {r₂ : ProjInjRes k V}
    (hUV : U = V) (hr : hUV ▸ r₁ = r₂) : ResHom r₁ r₂ (eqToHom hUV) := by
  subst hUV; subst hr; exact ResHom.id r₁

lemma ResHom.endMap_eqToResHom {k : ℕ} {U V : ModuleCat.{u} A}
    {r₁ : ProjInjRes k U} {r₂ : ProjInjRes k V}
    (hUV : U = V) (hr : hUV ▸ r₁ = r₂) :
    (ResHom.eqToResHom hUV hr).endMap = eqToHom (by subst hUV; subst hr; rfl) := by
  subst hUV; subst hr; exact ResHom.endMap_id r₁

/-- First-projection chain map `prodRes resV resE ⟶ resV`. -/
def ResHom.prodFstRes : ∀ {k : ℕ} {V E : ModuleCat.{u} A}
    (resV : ProjInjRes k V) (resE : ProjInjRes k E),
    ResHom (prodRes resV resE) resV (prodFst V E)
  | 0, V, E, .zero _, .zero _ => .zero (prodFst V E)
  | _ + 1, _, _, .succ _ _ _ _ _ _ _ tailV, .succ _ _ _ _ _ _ _ tailE =>
    .succ (prodFst _ _) (prodFst _ _)
      (by apply ModuleCat.hom_ext; apply LinearMap.ext; rintro ⟨_, _⟩; rfl)
      (by apply ModuleCat.hom_ext; apply LinearMap.ext; rintro ⟨_, _⟩; rfl)
      (ResHom.prodFstRes tailV tailE)

lemma ResHom.endMap_prodFstRes : ∀ {k : ℕ} {V E : ModuleCat.{u} A}
    (resV : ProjInjRes k V) (resE : ProjInjRes k E),
    (ResHom.prodFstRes resV resE).endMap =
      eqToHom (prodRes_endObj resV resE) ≫ prodFst resV.endObj resE.endObj
  | 0, _, _, .zero _, .zero _ => (Category.id_comp _).symm
  | _ + 1, _, _, .succ _ _ _ _ _ _ _ tailV, .succ _ _ _ _ _ _ _ tailE =>
    ResHom.endMap_prodFstRes tailV tailE

private lemma headTail_eq_of_succ {k : ℕ} {M I Q : ModuleCat.{u} A}
    {f : M ⟶ I} {g : I ⟶ Q} {h : f ≫ g = 0} {hfin hproj hinj hSE} {tail : ProjInjRes k Q}
    {r : ProjInjRes (k + 1) M} (hr : r = .succ f g h hfin hproj hinj hSE tail) :
    (show r.headQ = Q by rw [hr]; rfl) ▸ r.headTail = tail := by
  subst hr; rfl

private lemma headF_eq_of_succ {k : ℕ} {M I Q : ModuleCat.{u} A}
    {f : M ⟶ I} {g : I ⟶ Q} {h : f ≫ g = 0} {hfin hproj hinj hSE} {tail : ProjInjRes k Q}
    {r : ProjInjRes (k + 1) M} (hr : r = .succ f g h hfin hproj hinj hSE tail) :
    r.headF ≫ eqToHom (show r.headI = I by rw [hr]; rfl) = f := by
  subst hr; change f ≫ eqToHom rfl = f; simp

private lemma headG_eq_of_succ {k : ℕ} {M I Q : ModuleCat.{u} A}
    {f : M ⟶ I} {g : I ⟶ Q} {h : f ≫ g = 0} {hfin hproj hinj hSE} {tail : ProjInjRes k Q}
    {r : ProjInjRes (k + 1) M} (hr : r = .succ f g h hfin hproj hinj hSE tail) :
    r.headG ≫ eqToHom (show r.headQ = Q by rw [hr]; rfl) =
      eqToHom (show r.headI = I by rw [hr]; rfl) ≫ g := by
  subst hr; change g ≫ eqToHom rfl = eqToHom rfl ≫ g; simp

/-- Auxiliary projection chain map `piObjRes res ⟶ R` when `res j = R`. -/
def ResHom.piProjResAux {r : ℕ} : ∀ {k : ℕ} {F : Fin r → ModuleCat.{u} A}
    (res : ∀ i, ProjInjRes k (F i)) (j : Fin r) (R : ProjInjRes k (F j)),
    res j = R → ResHom (piObjRes res) R (piProj F j)
  | 0, F, _, j, .zero _, _ => .zero (piProj F j)
  | _ + 1, _, res, j, .succ (I := Ij) (Q := Qj) fj gj _ _ _ _ _ tailj, hR => by
    have hrec := ResHom.piProjResAux (fun i => (res i).headTail) j (res j).headTail rfl
    have hI : (res j).headI = Ij := by rw [hR]; rfl
    have hQ : (res j).headQ = Qj := by rw [hR]; rfl
    have hT : hQ ▸ (res j).headTail = tailj := headTail_eq_of_succ hR
    refine .succ (piProj (fun i => (res i).headI) j ≫ eqToHom hI)
      (piProj (fun i => (res i).headQ) j ≫ eqToHom hQ) ?_ ?_
      (hrec.comp (ResHom.eqToResHom hQ hT))
    · apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
      change ((res j).headF ≫ eqToHom hI).hom (x j) = fj.hom (x j)
      rw [headF_eq_of_succ hR]
    · apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
      change ((res j).headG ≫ eqToHom hQ).hom (x j) = (eqToHom hI ≫ gj).hom (x j)
      rw [headG_eq_of_succ hR]

/-- Projection chain map `piObjRes resQ ⟶ resQ j`. -/
def ResHom.piProjRes {r : ℕ} {k : ℕ} {F : Fin r → ModuleCat.{u} A}
    (res : ∀ i, ProjInjRes k (F i)) (j : Fin r) :
    ResHom (piObjRes res) (res j) (piProj F j) :=
  ResHom.piProjResAux res j (res j) rfl

private lemma piProj_eqToHom {r : ℕ} (P Q : Fin r → ModuleCat.{u} A) (hPQ : P = Q) (j : Fin r) :
    eqToHom (congrArg piObj hPQ) ≫ piProj Q j = piProj P j ≫ eqToHom (congrFun hPQ j) := by
  subst hPQ; simp

lemma ResHom.endMap_piProjResAux {r : ℕ} : ∀ {k : ℕ} {F : Fin r → ModuleCat.{u} A}
    (res : ∀ i, ProjInjRes k (F i)) (j : Fin r) (R : ProjInjRes k (F j)) (hR : res j = R),
    (ResHom.piProjResAux res j R hR).endMap =
      eqToHom (piObjRes_endObj res) ≫ piProj (fun i => (res i).endObj) j ≫
        eqToHom (congrArg ProjInjRes.endObj hR)
  | 0, F, res, j, .zero _, hR => by
    have hfun : F = fun i => (res i).endObj := funext fun i => by cases res i; rfl
    have hEnd : (res j).endObj = F j := by rw [hR]; rfl
    change piProj F j = eqToHom (congrArg piObj hfun) ≫ piProj (fun i => (res i).endObj) j ≫ eqToHom hEnd
    rw [← Category.assoc, piProj_eqToHom F (fun i => (res i).endObj) hfun j, Category.assoc,
      eqToHom_trans, eqToHom_refl, Category.comp_id]
  | _ + 1, _, res, j, .succ fj gj _ _ _ _ _ tailj, hR => by
    have ih := ResHom.endMap_piProjResAux (fun i => (res i).headTail) j (res j).headTail rfl
    change ((ResHom.piProjResAux (fun i => (res i).headTail) j (res j).headTail rfl).comp
      (ResHom.eqToResHom _ _)).endMap = _
    rw [ResHom.endMap_comp, ih, ResHom.endMap_eqToResHom]
    have hfun : (fun i => (res i).headTail.endObj) = (fun i => (res i).endObj) :=
      funext fun i => by cases res i; rfl
    have hEnd : (res j).endObj = tailj.endObj := by rw [hR]; rfl
    change (eqToHom (piObjRes_endObj (fun i => (res i).headTail)) ≫
        piProj (fun i => (res i).headTail.endObj) j ≫ eqToHom rfl) ≫ eqToHom _ =
      eqToHom ((piObjRes_endObj (fun i => (res i).headTail)).trans (congrArg piObj hfun)) ≫
        piProj (fun i => (res i).endObj) j ≫ eqToHom hEnd
    rw [← eqToHom_trans (piObjRes_endObj (fun i => (res i).headTail)) (congrArg piObj hfun)]
    simp only [Category.assoc]
    rw [← Category.assoc (eqToHom (congrArg piObj hfun)), piProj_eqToHom _ _ hfun j]
    simp only [Category.assoc, eqToHom_trans]

lemma ResHom.endMap_piProjRes {r : ℕ} {k : ℕ} {F : Fin r → ModuleCat.{u} A}
    (res : ∀ i, ProjInjRes k (F i)) (j : Fin r) :
    (ResHom.piProjRes res j).endMap =
      eqToHom (piObjRes_endObj res) ≫ piProj (fun i => (res i).endObj) j := by
  unfold ResHom.piProjRes
  rw [ResHom.endMap_piProjResAux res j (res j) rfl, eqToHom_refl, Category.comp_id]

/-- **`k`-Step Horseshoe Chain-Map Lift:** Given short exact `0 → U —h→ V —p→ W → 0` and
length-`k` projective-injective coresolutions of `U`, `V`, `W`, there exists a chain map
`Φ : ResHom resU resV h`, a f.g. projective-injective `E`, and `ψ : resU.endObj ⟶ E`
such that `prodLift Φ.endMap ψ : resU.endObj ⟶ prodObj resV.endObj E` is a monomorphism. -/
lemma lift_shortExact_projInjRes :
    ∀ {k : ℕ} {U V W : ModuleCat.{u} A} {h : U ⟶ V} {p : V ⟶ W} {hhp : h ≫ p = 0}
      (hSE : (ShortComplex.mk h p hhp).ShortExact)
      (resU : ProjInjRes k U) (resV : ProjInjRes k V) (resW : ProjInjRes k W),
      ∃ (Φ : ResHom resU resV h) (E : ModuleCat.{u} A) (ψ : resU.endObj ⟶ E),
        Module.Finite A E ∧ Projective E ∧ Injective E ∧ Mono (prodLift Φ.endMap ψ)
  | 0, U, V, _, h, _, _, hSE, .zero _, .zero _, .zero _ => by
    refine ⟨.zero h, zeroObj, 0, zeroObj_finite, zeroObj_projective, zeroObj_injective, ?_⟩
    rw [ModuleCat.mono_iff_injective]
    intro x y hxy
    exact (ModuleCat.mono_iff_injective h).1 hSE.mono_f (congrArg Prod.fst hxy)
  | k + 1, U, V, W, h, p, hhp, hSE,
      .succ fU gU hU hfinU hprojU hinjU hSEU tailU,
      .succ fV gV hV hfinV hprojV hinjV hSEV tailV,
      .succ fW gW hW hfinW hprojW hinjW hSEW tailW => by
    rename_i IU U₁ IV V₁ IW W₁
    haveI := hfinU; haveI := hprojU; haveI := hinjU
    haveI := hfinV; haveI := hprojV; haveI := hinjV
    haveI := hfinW; haveI := hprojW; haveI := hinjW
    haveI : Mono h := hSE.mono_f
    haveI : Epi p := hSE.epi_g
    haveI : Mono fU := hSEU.mono_f
    haveI : Epi gU := hSEU.epi_g
    haveI : Mono fV := hSEV.mono_f
    haveI : Epi gV := hSEV.epi_g
    haveI : Mono fW := hSEW.mono_f
    -- Lift `h ≫ fV` along `fU` to `φ₀ : IU ⟶ IV` and induce `h₁ : U₁ ⟶ V₁`.
    let φ₀ : IU ⟶ IV := Injective.factorThru (h ≫ fV) fU
    have hφ₀ : fU ≫ φ₀ = h ≫ fV := Injective.comp_factorThru (h ≫ fV) fU
    let h₁ : U₁ ⟶ V₁ := epiDesc gU (φ₀ ≫ gV) fun x hx => by
      rcases (ShortComplex.moduleCat_exact_iff _).1 hSEU.exact x hx with ⟨u, rfl⟩
      change gV.hom (φ₀.hom (fU.hom u)) = 0
      rw [← hom_comp_apply fU φ₀, hφ₀, hom_comp_apply]
      exact hom_eq_apply hV (h.hom u)
    have hh₁ : gU ≫ h₁ = φ₀ ≫ gV := epiDesc_comp gU (φ₀ ≫ gV) _
    -- Build the 3×3 Horseshoe extension maps `α, β, γ, qW, δ`.
    let α : V ⟶ IU := Injective.factorThru fU h
    have hα : h ≫ α = fU := Injective.comp_factorThru fU h
    let β : IV ⟶ IU := Injective.factorThru α fV
    have hβ : fV ≫ β = α := Injective.comp_factorThru α fV
    let γ : IV ⟶ IW := Injective.factorThru (p ≫ fW) fV
    have hγ : fV ≫ γ = p ≫ fW := Injective.comp_factorThru (p ≫ fW) fV
    let qW : W ⟶ IV := epiDesc p (fV - α ≫ φ₀) fun v hv => by
      rcases (ShortComplex.moduleCat_exact_iff _).1 hSE.exact v hv with ⟨u, rfl⟩
      change fV.hom (h.hom u) - φ₀.hom (α.hom (h.hom u)) = 0
      rw [← hom_comp_apply h α, hα, ← hom_comp_apply fU φ₀, hφ₀, hom_comp_apply, sub_self]
    have hqW : p ≫ qW = fV - α ≫ φ₀ := epiDesc_comp p (fV - α ≫ φ₀) _
    let δ : IW ⟶ IV := Injective.factorThru qW fW
    have hδ : fW ≫ δ = qW := Injective.comp_factorThru qW fW
    -- Build the bottom short exact sequence `0 → U₁ —H₁→ prodObj V₁ E₀ —P₁→ prodObj IV W₁ → 0`.
    let E₀ := prodObj IU IW
    haveI : Module.Finite A E₀ := prodObj_finite IU IW
    haveI : Projective E₀ := projective_prodObj
    haveI : Injective E₀ := injective_prodObj
    let θE_raw : IU ⟶ E₀ := prodLift (𝟙 IU - φ₀ ≫ β) (-(φ₀ ≫ γ))
    let θE : U₁ ⟶ E₀ := epiDesc gU θE_raw fun x hx => by
      rcases (ShortComplex.moduleCat_exact_iff _).1 hSEU.exact x hx with ⟨u, rfl⟩
      apply Prod.ext
      · change fU.hom u - β.hom (φ₀.hom (fU.hom u)) = 0
        rw [← hom_comp_apply fU φ₀, hφ₀, hom_comp_apply, ← hom_comp_apply fV β, hβ,
          ← hom_comp_apply h α, hα, sub_self]
      · change -γ.hom (φ₀.hom (fU.hom u)) = 0
        rw [← hom_comp_apply fU φ₀, hφ₀, hom_comp_apply, ← hom_comp_apply fV γ, hγ,
          ← hom_comp_apply h (p ≫ fW), ← Category.assoc, hhp, Limits.zero_comp]
        simp
    have hθE : ∀ x : IU, θE.hom (gU.hom x) = (x - β.hom (φ₀.hom x), -γ.hom (φ₀.hom x)) :=
      epiDesc_apply gU θE_raw _
    let H₁ : U₁ ⟶ prodObj V₁ E₀ := prodLift h₁ θE
    let P₁_fst_raw : IV ⟶ prodObj IV W₁ := prodLift (𝟙 IV - β ≫ φ₀ - γ ≫ δ) (γ ≫ gW)
    let P₁_fst : V₁ ⟶ prodObj IV W₁ := epiDesc gV P₁_fst_raw fun x hx => by
      rcases (ShortComplex.moduleCat_exact_iff _).1 hSEV.exact x hx with ⟨v, rfl⟩
      apply Prod.ext
      · change fV.hom v - φ₀.hom (β.hom (fV.hom v)) - δ.hom (γ.hom (fV.hom v)) = 0
        rw [← hom_comp_apply fV β, hβ, ← hom_comp_apply fV γ, hγ, hom_comp_apply,
          ← hom_comp_apply fW δ, hδ, ← hom_comp_apply p qW, hqW]
        change fV.hom v - φ₀.hom (α.hom v) - (fV.hom v - φ₀.hom (α.hom v)) = 0
        exact sub_self _
      · change gW.hom (γ.hom (fV.hom v)) = 0
        rw [← hom_comp_apply fV γ, hγ, hom_comp_apply]
        exact hom_eq_apply hW (p.hom v)
    have hP₁_fst : ∀ x : IV, P₁_fst.hom (gV.hom x) =
        (x - φ₀.hom (β.hom x) - δ.hom (γ.hom x), gW.hom (γ.hom x)) :=
      epiDesc_apply gV P₁_fst_raw _
    let P₁_snd : E₀ ⟶ prodObj IV W₁ := ModuleCat.ofHom
      { toFun := fun yz => (-φ₀.hom yz.1 - δ.hom yz.2, gW.hom yz.2)
        map_add' := fun a b => by apply Prod.ext <;> simp [map_add]; abel
        map_smul' := fun r a => by apply Prod.ext <;> simp [map_smul, smul_sub, smul_neg] }
    let P₁ : prodObj V₁ E₀ ⟶ prodObj IV W₁ := prodDesc P₁_fst P₁_snd
    have hP₁_eval : ∀ (x : IV) (y : IU) (z : IW),
        P₁.hom (gV.hom x, (y - β.hom x, z - γ.hom x)) = (x - φ₀.hom y - δ.hom z, gW.hom z) := fun x y z => by
      change P₁_fst.hom (gV.hom x) + P₁_snd.hom (y - β.hom x, z - γ.hom x) = _
      rw [hP₁_fst x]
      apply Prod.ext
      · change (x - φ₀.hom (β.hom x) - δ.hom (γ.hom x)) +
            (-φ₀.hom (y - β.hom x) - δ.hom (z - γ.hom x)) = x - φ₀.hom y - δ.hom z
        simp only [map_sub]; abel
      · change gW.hom (γ.hom x) + gW.hom (z - γ.hom x) = gW.hom z
        rw [map_sub]; abel
    have hH₁P₁ : H₁ ≫ P₁ = 0 := by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro z
      rcases (ModuleCat.epi_iff_surjective gU).1 hSEU.epi_g z with ⟨u, rfl⟩
      change P₁.hom (h₁.hom (gU.hom u), θE.hom (gU.hom u)) = 0
      rw [← hom_comp_apply gU h₁, hh₁, hom_comp_apply, hθE u]
      have heq := hP₁_eval (φ₀.hom u) u 0
      rw [zero_sub] at heq
      rw [heq]; apply Prod.ext
      · change φ₀.hom u - φ₀.hom u - δ.hom 0 = 0; rw [map_zero]; abel
      · exact map_zero gW.hom
    have hSE_bot : (ShortComplex.mk H₁ P₁ hH₁P₁).ShortExact := by
      rw [shortExact_iff]
      refine ⟨?_, ?_, ?_⟩
      · intro z₁ z₂ hz
        rcases (ModuleCat.epi_iff_surjective gU).1 hSEU.epi_g z₁ with ⟨u₁, rfl⟩
        rcases (ModuleCat.epi_iff_surjective gU).1 hSEU.epi_g z₂ with ⟨u₂, rfl⟩
        have hsub : H₁.hom (gU.hom (u₁ - u₂)) = 0 := by
          rw [map_sub, map_sub, hz, sub_self]
        have h1 : gV.hom (φ₀.hom (u₁ - u₂)) = 0 := by
          have := congrArg Prod.fst hsub
          change h₁.hom (gU.hom (u₁ - u₂)) = 0 at this
          rwa [← hom_comp_apply gU h₁, hh₁, hom_comp_apply] at this
        have h2 : ((u₁ - u₂) - β.hom (φ₀.hom (u₁ - u₂)), -γ.hom (φ₀.hom (u₁ - u₂))) = 0 := by
          have := congrArg Prod.snd hsub
          change θE.hom (gU.hom (u₁ - u₂)) = 0 at this
          rwa [hθE (u₁ - u₂)] at this
        rcases (ShortComplex.moduleCat_exact_iff _).1 hSEV.exact (φ₀.hom (u₁ - u₂)) h1 with ⟨v, hv⟩
        have hγ0 : fW.hom (p.hom v) = 0 := by
          have h2b := neg_eq_zero.1 (congrArg Prod.snd h2)
          rw [← hv, ← hom_comp_apply fV γ, hγ, hom_comp_apply] at h2b
          exact h2b
        have hpv : p.hom v = 0 := (ModuleCat.mono_iff_injective fW).1 hSEW.mono_f (hγ0.trans (map_zero _).symm)
        rcases (ShortComplex.moduleCat_exact_iff _).1 hSE.exact v hpv with ⟨u₀, rfl⟩
        have hu_eq : u₁ - u₂ = fU.hom u₀ := by
          have h2a := sub_eq_zero.1 (congrArg Prod.fst h2)
          rw [← hv, ← hom_comp_apply fV β, hβ, ← hom_comp_apply h α, hα] at h2a
          exact h2a
        have hg0 : gU.hom (u₁ - u₂) = 0 := by rw [hu_eq]; exact hom_eq_apply hU u₀
        rwa [map_sub, sub_eq_zero] at hg0
      · rintro ⟨a, w₁⟩
        rcases (ModuleCat.epi_iff_surjective gW).1 hSEW.epi_g w₁ with ⟨z, rfl⟩
        refine ⟨(gV.hom (a + δ.hom z), (-β.hom (a + δ.hom z), z - γ.hom (a + δ.hom z))), ?_⟩
        have heq := hP₁_eval (a + δ.hom z) 0 z
        rw [zero_sub] at heq; rw [heq]
        apply Prod.ext
        · change (a + δ.hom z) - φ₀.hom 0 - δ.hom z = a; rw [map_zero]; abel
        · rfl
      · rintro ⟨v₁, ⟨y', z'⟩⟩ h0
        rcases (ModuleCat.epi_iff_surjective gV).1 hSEV.epi_g v₁ with ⟨x, rfl⟩
        let y := y' + β.hom x
        let z := z' + γ.hom x
        have hy' : y' = y - β.hom x := by dsimp only [y]; abel
        have hz' : z' = z - γ.hom x := by dsimp only [z]; abel
        rw [hy', hz', hP₁_eval x y z] at h0
        have hgw : gW.hom z = 0 := congrArg Prod.snd h0
        rcases (ShortComplex.moduleCat_exact_iff _).1 hSEW.exact z hgw with ⟨w, hw⟩
        rcases (ModuleCat.epi_iff_surjective p).1 hSE.epi_g w with ⟨v, rfl⟩
        have hx_eq : x - fV.hom v = φ₀.hom (y - α.hom v) := by
          have h1 : x - φ₀.hom y - δ.hom z = 0 := congrArg Prod.fst h0
          rw [← hw, ← hom_comp_apply fW δ, hδ, ← hom_comp_apply p qW, hqW] at h1
          change x - φ₀.hom y - (fV.hom v - φ₀.hom (α.hom v)) = 0 at h1
          rw [map_sub]
          exact sub_eq_zero.1 (by convert h1 using 1; abel)
        let u := y - α.hom v
        refine ⟨gU.hom u, ?_⟩
        apply Prod.ext
        · change h₁.hom (gU.hom u) = gV.hom x
          rw [← hom_comp_apply gU h₁, hh₁, hom_comp_apply, ← hx_eq, map_sub,
            show gV.hom (fV.hom v) = 0 from hom_eq_apply hV v, sub_zero]
        · change θE.hom (gU.hom u) = (y', z')
          rw [hθE u]
          apply Prod.ext
          · change (y - α.hom v) - β.hom (φ₀.hom u) = y'
            rw [← hx_eq, map_sub, ← hom_comp_apply fV β, hβ]; dsimp only [y]; abel
          · change -γ.hom (φ₀.hom u) = z'
            rw [← hx_eq, map_sub, ← hom_comp_apply fV γ, hγ, hom_comp_apply, hw]; dsimp only [z]; abel
    -- Apply inductive hypothesis to the bottom short exact sequence!
    let resV_ext := prodRes tailV (trivRes k E₀)
    let resW_ext := prodRes (trivRes k IV) tailW
    rcases lift_shortExact_projInjRes hSE_bot tailU resV_ext resW_ext with
      ⟨Φ_bot, E', ψ', hfinE', hprojE', hinjE', hmono_bot⟩
    have hH₁_fst : H₁ ≫ prodFst V₁ E₀ = h₁ := by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro _; rfl
    let Φ_tail_raw : ResHom tailU tailV (H₁ ≫ prodFst V₁ E₀) :=
      Φ_bot.comp (ResHom.prodFstRes tailV (trivRes k E₀))
    let Φ_tail : ResHom tailU tailV h₁ := hH₁_fst ▸ Φ_tail_raw
    let Φ : ResHom (.succ fU gU hU hfinU hprojU hinjU hSEU tailU)
                   (.succ fV gV hV hfinV hprojV hinjV hSEV tailV) h :=
      .succ φ₀ h₁ hφ₀ hh₁ Φ_tail
    have ⟨hfinTriv, hprojTriv, hinjTriv⟩ := trivRes_endObj_props k E₀
    let E_new := prodObj (trivRes k E₀).endObj E'
    have hresV_eq : resV_ext.endObj = prodObj tailV.endObj (trivRes k E₀).endObj :=
      prodRes_endObj tailV (trivRes k E₀)
    let φ_triv : tailU.endObj ⟶ (trivRes k E₀).endObj :=
      Φ_bot.endMap ≫ eqToHom hresV_eq ≫ prodSnd tailV.endObj (trivRes k E₀).endObj
    let ψ_new : tailU.endObj ⟶ E_new := prodLift φ_triv ψ'
    refine ⟨Φ, E_new, ψ_new, prodObj_finite _ _, projective_prodObj, injective_prodObj, ?_⟩
    have hΦ_end : Φ.endMap = Φ_bot.endMap ≫ eqToHom hresV_eq ≫ prodFst tailV.endObj (trivRes k E₀).endObj := by
      change Φ_tail.endMap = _
      have heq1 : Φ_tail.endMap = Φ_tail_raw.endMap := by
        dsimp only [Φ_tail]; cases hH₁_fst; rfl
      rw [heq1, ResHom.endMap_comp, ResHom.endMap_prodFstRes]
    rw [ModuleCat.mono_iff_injective]
    intro x y hxy
    apply (ModuleCat.mono_iff_injective (prodLift Φ_bot.endMap ψ')).1 hmono_bot
    have hfst : Φ.endMap.hom x = Φ.endMap.hom y := congrArg Prod.fst hxy
    have hsnd : ψ_new.hom x = ψ_new.hom y := congrArg Prod.snd hxy
    have htriv : φ_triv.hom x = φ_triv.hom y := congrArg Prod.fst hsnd
    have hψ' : ψ'.hom x = ψ'.hom y := congrArg Prod.snd hsnd
    apply Prod.ext
    · have heq_prod : (eqToHom hresV_eq).hom (Φ_bot.endMap.hom x) =
          (eqToHom hresV_eq).hom (Φ_bot.endMap.hom y) := by
        apply Prod.ext
        · rw [hΦ_end] at hfst; exact hfst
        · exact htriv
      exact (ModuleCat.mono_iff_injective (eqToHom hresV_eq)).1 inferInstance heq_prod
    · exact hψ'

/-- **Null-Homotopy Comparison Lemma:** If `k ≥ 1` and `Φ : ResHom resU resV h` lifts a morphism `h`
that factors through an injective module, then `Φ.endMap` factors through a f.g. projective-injective. -/
lemma nullHomotopy_factors_projInj :
    ∀ {k : ℕ} {U V : ModuleCat.{u} A}
      {resU : ProjInjRes (k + 1) U} {resV : ProjInjRes (k + 1) V} {h : U ⟶ V}
      (Φ : ResHom resU resV h)
      (J : ModuleCat.{u} A) [Injective J] (a : U ⟶ J) (b : J ⟶ V) (hab : h = a ≫ b),
      ∃ (I' : ModuleCat.{u} A) (a' : resU.endObj ⟶ I') (b' : I' ⟶ resV.endObj),
        Module.Finite A I' ∧ Projective I' ∧ Injective I' ∧ Φ.endMap = a' ≫ b'
  | 0, _, _,
      .succ fU gU hU _ _ _ hSEU (.zero _),
      .succ fV gV hV hfinV hprojV hinjV hSEV (.zero _),
      _, .succ φ₀ h₁ hsq1 hsq2 (.zero _), J, _, a, b, hab => by
    haveI : Mono fU := hSEU.mono_f
    haveI : Epi gU := hSEU.epi_g
    let σ : _ ⟶ J := Injective.factorThru a fU
    have hσ : fU ≫ σ = a := Injective.comp_factorThru a fU
    let s := epiDesc gU (φ₀ - σ ≫ b ≫ fV) fun x hx => by
      rcases (ShortComplex.moduleCat_exact_iff _).1 hSEU.exact x hx with ⟨u, rfl⟩
      change φ₀.hom (fU.hom u) - (σ ≫ b ≫ fV).hom (fU.hom u) = 0
      rw [← hom_comp_apply fU φ₀, hsq1, hab, ← hom_comp_apply fU (σ ≫ b ≫ fV),
        ← Category.assoc, hσ, Category.assoc, sub_self]
    have hs : gU ≫ s = φ₀ - σ ≫ b ≫ fV := epiDesc_comp gU (φ₀ - σ ≫ b ≫ fV) _
    have hh₁ : h₁ = s ≫ gV := by
      apply (cancel_epi gU).1
      rw [← Category.assoc, hs, Preadditive.sub_comp, Category.assoc, Category.assoc, hV,
        Limits.comp_zero, Limits.comp_zero, sub_zero, hsq2]
    exact ⟨_, s, gV, hfinV, hprojV, hinjV, hh₁⟩
  | _ + 1, _, _,
      .succ fU gU hU _ _ _ hSEU _,
      .succ fV gV hV hfinV hprojV hinjV hSEV _,
      _, .succ φ₀ h₁ hsq1 hsq2 tail, J, _, a, b, hab => by
    haveI : Mono fU := hSEU.mono_f
    haveI : Epi gU := hSEU.epi_g
    let σ : _ ⟶ J := Injective.factorThru a fU
    have hσ : fU ≫ σ = a := Injective.comp_factorThru a fU
    let s := epiDesc gU (φ₀ - σ ≫ b ≫ fV) fun x hx => by
      rcases (ShortComplex.moduleCat_exact_iff _).1 hSEU.exact x hx with ⟨u, rfl⟩
      change φ₀.hom (fU.hom u) - (σ ≫ b ≫ fV).hom (fU.hom u) = 0
      rw [← hom_comp_apply fU φ₀, hsq1, hab, ← hom_comp_apply fU (σ ≫ b ≫ fV),
        ← Category.assoc, hσ, Category.assoc, sub_self]
    have hs : gU ≫ s = φ₀ - σ ≫ b ≫ fV := epiDesc_comp gU (φ₀ - σ ≫ b ≫ fV) _
    have hh₁ : h₁ = s ≫ gV := by
      apply (cancel_epi gU).1
      rw [← Category.assoc, hs, Preadditive.sub_comp, Category.assoc, Category.assoc, hV,
        Limits.comp_zero, Limits.comp_zero, sub_zero, hsq2]
    haveI := hinjV
    exact nullHomotopy_factors_projInj tail _ s gV hh₁

/-! ## Section 4: Main Dominant Dimension Induction -/

/-- Under the main hypothesis of `mo-289656`, `DomDimAlgGE n A` holds. -/
theorem domDimAlgGE_of_AR_hypothesis (K : Type u) [Field K] [Algebra K A] [FiniteDimensional K A]
    (n : ℕ)
    (hAR : ∀ S : ShortComplex (ModuleCat.{u} A), Projective S.X₁ → IsAlmostSplit S →
      IsNTorsionfree n S.X₂ ∧ IsNTorsionfree n S.X₃) :
    ∀ k : ℕ, k ≤ n → DomDimAlgGE k A := by
  intro k
  induction k with
  | zero => intro _ _ _ _; exact ⟨.zero _⟩
  | succ k ih =>
    intro hkn
    have hdom : DomDimAlgGE k A := ih (by omega)
    let resOf : (P : ModuleCat.{u} A) → Module.Finite A P → Projective P → ProjInjRes k P :=
      fun P hfin hproj =>
        if hinj : Injective P then @trivRes A _ k P hfin hproj hinj
        else Classical.choice (hdom P hfin hproj)
    have no_bad_simple : ∀ (S IS : ModuleCat.{u} A) [IsSimpleModule A S] [Injective IS]
        (ιIS : S ⟶ IS) (_hIS_ess : IsEssential ιIS) (_hIS_notProj : ¬ Projective IS)
        (P₀ : ModuleCat.{u} A) (hfin0 : Module.Finite A P₀) (hproj0 : Projective P₀)
        (_hP₀_ind : IsIndecomposable P₀)
        (σ : S ⟶ (resOf P₀ hfin0 hproj0).endObj) (u₀ : (resOf P₀ hfin0 hproj0).endObj ⟶ IS),
        σ ≫ u₀ ≠ 0 → False := by
      intro S IS hSimp hinjIS ιIS hIS_ess hIS_notProj P₀ hfin0 hproj0 hP₀_ind σ u₀ hσu₀
      have step_lemma : ∀ (P : ModuleCat.{u} A) (hfinP : Module.Finite A P) (hprojP : Projective P)
          (hP_ind : IsIndecomposable P)
          (τ : S ⟶ (resOf P hfinP hprojP).endObj) (u : (resOf P hfinP hprojP).endObj ⟶ IS),
          τ ≫ u ≠ 0 →
          ∃ (Q : ModuleCat.{u} A) (hfinQ : Module.Finite A Q) (hprojQ : Projective Q)
            (hQ_ind : IsIndecomposable Q) (h : P ⟶ Q)
            (φ : ResHom (resOf P hfinP hprojP) (resOf Q hfinQ hprojQ) h)
            (u' : (resOf Q hfinQ hprojQ).endObj ⟶ IS),
            ¬ IsIso h ∧ τ ≫ φ.endMap ≫ u' ≠ 0 := by
        intro P hfinP hprojP hP_ind τ u hτu
        have hP_notInj : ¬ Injective P := by
          intro hinjP
          have hres : resOf P hfinP hprojP = @trivRes A _ k P hfinP hprojP hinjP := dif_pos hinjP
          have hτ0 : τ ≠ 0 := fun h0 => hτu (by rw [h0, Limits.zero_comp])
          haveI : Mono τ := mono_of_ne_zero_of_simple τ hτ0
          have hprops := trivRes_endObj_props k P
          rw [← hres] at hprops
          haveI : Projective (resOf P hfinP hprojP).endObj := hprops.2.1
          haveI : Injective (resOf P hfinP hprojP).endObj := hprops.2.2
          rcases injective_hull_retract hIS_ess (inferInstance : Mono τ) with ⟨ι, π, _, hιπ⟩
          exact hIS_notProj (projective_of_retract ι π hιπ)
        rcases exists_almostSplit_of_proj_nonInj K P hP_ind hP_notInj with ⟨SAR, hX1, hAS⟩
        have hprojX1 : Projective SAR.X₁ := hX1 ▸ hprojP
        rcases hAR SAR hprojX1 hAS with ⟨hntfX, hntfZ⟩
        haveI : Module.Finite A SAR.X₂ := hAS.2.1
        haveI : Module.Finite A SAR.X₃ := hAS.2.2.1
        have hksX : IsKSyzygy n SAR.X₂ := isKSyzygy_of_isNTorsionfree K hntfX
        have hksZ : IsKSyzygy n SAR.X₃ := isKSyzygy_of_isNTorsionfree K hntfZ
        obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        rcases hksX with ⟨Qtot, L, α, β, hαβ, hfinQt, hprojQt, hfinL, hSE_XL, hksL⟩
        have hdomL : HasDomDimGE k L :=
          hasDomDimGE_of_isKSyzygy hdom le_rfl (isKSyzygy_of_le (by omega) hksL)
        have hdomZ : HasDomDimGE k SAR.X₃ :=
          hasDomDimGE_of_isKSyzygy hdom le_rfl (isKSyzygy_of_le (by omega) hksZ)
        rcases exists_indecomp_proj_decomp K Qtot with ⟨r, Q, hQprops, ⟨eQ⟩⟩
        let eX1 : P ≅ SAR.X₁ := eqToIso hX1.symm
        let fP : P ⟶ SAR.X₂ := eX1.hom ≫ SAR.f
        haveI : Mono SAR.f := hAS.2.2.2.1.mono_f
        haveI : Epi SAR.g := hAS.2.2.2.1.epi_g
        haveI : Mono fP := mono_comp eX1.hom SAR.f
        haveI : Mono α := hSE_XL.mono_f
        let h_all : P ⟶ piObj Q := fP ≫ α ≫ eQ.hom
        haveI : Mono (α ≫ eQ.hom) := mono_comp α eQ.hom
        haveI : Mono h_all := mono_comp fP (α ≫ eQ.hom)
        let C := ModuleCat.of A (piObj Q ⧸ LinearMap.range h_all.hom)
        let πC : piObj Q ⟶ C := ModuleCat.ofHom (LinearMap.range h_all.hom).mkQ
        have hSE_PC : (ShortComplex.mk h_all πC (by
            apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
            exact (Submodule.Quotient.mk_eq_zero _).2 ⟨x, rfl⟩)).ShortExact :=
          shortExact_of_mono h_all
        let ιZ : SAR.X₃ ⟶ C := epiDesc SAR.g (α ≫ eQ.hom ≫ πC) fun x hx => by
          rcases (ShortComplex.moduleCat_exact_iff _).1 hAS.2.2.2.1.exact x hx with ⟨y, rfl⟩
          exact (Submodule.Quotient.mk_eq_zero _).2 ⟨eX1.inv.hom y, by
            change (α ≫ eQ.hom).hom (SAR.f.hom (eX1.hom.hom (eX1.inv.hom y))) = (α ≫ eQ.hom).hom (SAR.f.hom y)
            rw [← hom_comp_apply eX1.inv eX1.hom, eX1.inv_hom_id]; rfl⟩
        have hιZ_comm : ∀ x : SAR.X₂, ιZ.hom (SAR.g.hom x) = πC.hom ((α ≫ eQ.hom).hom x) :=
          epiDesc_apply SAR.g (α ≫ eQ.hom ≫ πC) _
        let πL : C ⟶ L := ModuleCat.ofHom
          ((LinearMap.range h_all.hom).liftQ (eQ.inv ≫ β).hom (by
            rintro _ ⟨p, rfl⟩
            change β.hom (eQ.inv.hom (eQ.hom.hom (α.hom (fP.hom p)))) = 0
            rw [← hom_comp_apply eQ.hom eQ.inv, eQ.hom_inv_id]
            exact hom_eq_apply hαβ (fP.hom p)))
        have hιZπL : ιZ ≫ πL = 0 := by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro z
          rcases (ModuleCat.epi_iff_surjective SAR.g).1 hAS.2.2.2.1.epi_g z with ⟨x, rfl⟩
          change πL.hom (ιZ.hom (SAR.g.hom x)) = 0
          rw [hιZ_comm x]
          change β.hom (eQ.inv.hom (eQ.hom.hom (α.hom x))) = 0
          rw [← hom_comp_apply eQ.hom eQ.inv, eQ.hom_inv_id]
          exact hom_eq_apply hαβ x
        have hSE_ZCL : (ShortComplex.mk ιZ πL hιZπL).ShortExact := by
          rw [shortExact_iff]
          refine ⟨?_, ?_, ?_⟩
          · intro z₁ z₂ hz
            rcases (ModuleCat.epi_iff_surjective SAR.g).1 hAS.2.2.2.1.epi_g z₁ with ⟨x₁, rfl⟩
            rcases (ModuleCat.epi_iff_surjective SAR.g).1 hAS.2.2.2.1.epi_g z₂ with ⟨x₂, rfl⟩
            have h0 : πC.hom ((α ≫ eQ.hom).hom (x₁ - x₂)) = 0 := by
              rw [map_sub, map_sub, ← hιZ_comm x₁, ← hιZ_comm x₂, hz, sub_self]
            rcases (Submodule.Quotient.mk_eq_zero _).1 h0 with ⟨p, hp⟩
            have hx : fP.hom p = x₁ - x₂ :=
              (ModuleCat.mono_iff_injective (α ≫ eQ.hom)).1 (mono_comp α eQ.hom) hp
            have hg0 : SAR.g.hom (x₁ - x₂) = 0 := by
              rw [← hx]; exact hom_eq_apply SAR.zero (eX1.hom.hom p)
            rwa [map_sub, sub_eq_zero] at hg0
          · intro l
            rcases (ModuleCat.epi_iff_surjective β).1 hSE_XL.epi_g l with ⟨qt, rfl⟩
            refine ⟨πC.hom (eQ.hom.hom qt), ?_⟩
            change β.hom (eQ.inv.hom (eQ.hom.hom qt)) = β.hom qt
            rw [← hom_comp_apply eQ.hom eQ.inv, eQ.hom_inv_id]; rfl
          · intro c hc
            rcases Submodule.Quotient.mk_surjective (LinearMap.range h_all.hom) c with ⟨y, rfl⟩
            have hβ0 : β.hom (eQ.inv.hom y) = 0 := hc
            rcases (ShortComplex.moduleCat_exact_iff _).1 hSE_XL.exact (eQ.inv.hom y) hβ0 with ⟨x, hx⟩
            refine ⟨SAR.g.hom x, ?_⟩
            rw [hιZ_comm x]
            change πC.hom (eQ.hom.hom (α.hom x)) = πC.hom y
            congr 1
            rw [hx, ← hom_comp_apply eQ.inv eQ.hom, eQ.inv_hom_id]; rfl
        rcases hasDomDimGE_mid hSE_ZCL hdomZ hdomL with ⟨resC⟩
        let resQ : ∀ j : Fin r, ProjInjRes k (Q j) := fun j =>
          resOf (Q j) (hQprops j).1 (hQprops j).2.1
        rcases lift_shortExact_projInjRes hSE_PC (resOf P hfinP hprojP) (piObjRes resQ) resC with
          ⟨Φ_all, E, ψ, hfinE, hprojE, hinjE, hmono_all⟩
        let w : prodObj (piObjRes resQ).endObj E ⟶ IS :=
          Injective.factorThru u (prodLift Φ_all.endMap ψ)
        have hw : prodLift Φ_all.endMap ψ ≫ w = u :=
          Injective.comp_factorThru u (prodLift Φ_all.endMap ψ)
        let w₁ : (piObjRes resQ).endObj ⟶ IS := prodInl _ E ≫ w
        let w₂ : E ⟶ IS := prodInr _ E ≫ w
        have hu_split : u = Φ_all.endMap ≫ w₁ + ψ ≫ w₂ := by
          rw [← hw]
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
          change w.hom (Φ_all.endMap.hom x, ψ.hom x) = w.hom (Φ_all.endMap.hom x, 0) + w.hom (0, ψ.hom x)
          rw [← map_add]; congr 1; apply Prod.ext <;> simp
        have hτψw₂ : τ ≫ ψ ≫ w₂ = 0 := by
          by_contra hne
          have hτψ : τ ≫ ψ ≠ 0 := fun h0 => hne (by rw [← Category.assoc, h0, Limits.zero_comp])
          haveI : Mono (τ ≫ ψ) := mono_of_ne_zero_of_simple (τ ≫ ψ) hτψ
          rcases injective_hull_retract hIS_ess (inferInstance : Mono (τ ≫ ψ)) with ⟨ι, π, _, hιπ⟩
          exact hIS_notProj (projective_of_retract ι π hιπ)
        have hτΦw₁ : τ ≫ Φ_all.endMap ≫ w₁ ≠ 0 := by
          intro h0; apply hτu
          rw [hu_split, Preadditive.comp_add, h0, hτψw₂, add_zero]
        have heq_pi : (piObjRes resQ).endObj = piObj (fun j => (resQ j).endObj) := piObjRes_endObj resQ
        let w₁' : piObj (fun j => (resQ j).endObj) ⟶ IS := eqToHom heq_pi.symm ≫ w₁
        have hsum_ne : ∑ j : Fin r,
            τ ≫ (Φ_all.endMap ≫ eqToHom heq_pi ≫ piProj (fun i => (resQ i).endObj) j) ≫
              (piSingle (fun i => (resQ i).endObj) j ≫ w₁') ≠ 0 := by
          have hsum_eq : (∑ j : Fin r,
              τ ≫ (Φ_all.endMap ≫ eqToHom heq_pi ≫ piProj (fun i => (resQ i).endObj) j) ≫
                (piSingle (fun i => (resQ i).endObj) j ≫ w₁')) = τ ≫ Φ_all.endMap ≫ w₁ := by
            have h1 : ∀ j : Fin r,
                τ ≫ (Φ_all.endMap ≫ eqToHom heq_pi ≫ piProj (fun i => (resQ i).endObj) j) ≫
                  (piSingle (fun i => (resQ i).endObj) j ≫ w₁') =
                (τ ≫ Φ_all.endMap ≫ eqToHom heq_pi) ≫
                  (piProj (fun i => (resQ i).endObj) j ≫ piSingle (fun i => (resQ i).endObj) j) ≫ w₁' :=
              fun j => by simp only [Category.assoc]
            simp_rw [h1, ← Preadditive.comp_sum, ← Preadditive.sum_comp, piObj_sum_id, Category.id_comp]
            dsimp only [w₁']
            simp only [Category.assoc]
            rw [← Category.assoc (eqToHom heq_pi), eqToHom_trans, eqToHom_refl, Category.id_comp]
          rw [hsum_eq]; exact hτΦw₁
        have hex_j : ∃ j : Fin r,
            τ ≫ (Φ_all.endMap ≫ eqToHom heq_pi ≫ piProj (fun i => (resQ i).endObj) j) ≫
              (piSingle (fun i => (resQ i).endObj) j ≫ w₁') ≠ 0 := by
          by_contra hall; push Not at hall
          exact hsum_ne (Finset.sum_eq_zero fun j _ => hall j)
        rcases hex_j with ⟨j₀, hj₀⟩
        let hj₀_map : P ⟶ Q j₀ := h_all ≫ piProj Q j₀
        let Φ_j₀ : ResHom (resOf P hfinP hprojP) (resQ j₀) hj₀_map :=
          Φ_all.comp (ResHom.piProjRes resQ j₀)
        have hnotIso : ¬ IsIso hj₀_map := by
          intro hiso
          apply hAS.2.2.2.2.1
          let invMap : Q j₀ ⟶ P := (asIso hj₀_map).inv
          refine ⟨⟨α ≫ eQ.hom ≫ piProj Q j₀ ≫ invMap ≫ eX1.hom, ?_⟩⟩
          have h1 : eX1.hom ≫ SAR.f ≫ α ≫ eQ.hom ≫ piProj Q j₀ ≫ invMap = 𝟙 P := by
            have h2 : hj₀_map ≫ invMap = 𝟙 P := (asIso hj₀_map).hom_inv_id
            have h3 : hj₀_map = eX1.hom ≫ SAR.f ≫ α ≫ eQ.hom ≫ piProj Q j₀ := by
              dsimp only [hj₀_map, h_all, fP]; simp only [Category.assoc]
            rw [h3] at h2
            simpa only [Category.assoc] using h2
          calc SAR.f ≫ α ≫ eQ.hom ≫ piProj Q j₀ ≫ invMap ≫ eX1.hom
              = eX1.inv ≫ (eX1.hom ≫ SAR.f ≫ α ≫ eQ.hom ≫ piProj Q j₀ ≫ invMap) ≫ eX1.hom := by
                simp only [Category.assoc, Iso.inv_hom_id_assoc]
            _ = eX1.inv ≫ 𝟙 P ≫ eX1.hom := by rw [h1]
            _ = 𝟙 SAR.X₁ := by rw [Category.id_comp, eX1.inv_hom_id]
        refine ⟨Q j₀, (hQprops j₀).1, (hQprops j₀).2.1, (hQprops j₀).2.2, hj₀_map, Φ_j₀,
          piSingle (fun i => (resQ i).endObj) j₀ ≫ w₁', hnotIso, ?_⟩
        rw [ResHom.endMap_comp, ResHom.endMap_piProjRes]
        exact hj₀
      -- Iterate `step_lemma` `m` times where `J ^ m = 0`!
      rcases exists_jacobson_pow_eq_zero K (A := A) with ⟨m, hm⟩
      let J : Ideal A := Ideal.jacobson (⊥ : Ideal A)
      have hchain : ∀ t : ℕ,
          ∃ (Pt : ModuleCat.{u} A) (hfinPt : Module.Finite A Pt) (hprojPt : Projective Pt)
            (_hPt_ind : IsIndecomposable Pt) (Ht : P₀ ⟶ Pt)
            (Φt : ResHom (resOf P₀ hfin0 hproj0) (resOf Pt hfinPt hprojPt) Ht)
            (ut : (resOf Pt hfinPt hprojPt).endObj ⟶ IS),
            (∀ x : P₀, Ht.hom x ∈ (J ^ t) • (⊤ : Submodule A Pt)) ∧
            σ ≫ Φt.endMap ≫ ut ≠ 0 := by
        intro t
        induction t with
        | zero =>
          refine ⟨P₀, hfin0, hproj0, hP₀_ind, 𝟙 P₀, ResHom.id _, u₀, ?_, ?_⟩
          · intro x
            have h1 : (1 : A) ∈ J ^ 0 := by rw [Submodule.pow_zero]; exact Submodule.one_le.1 le_rfl
            have hx : (1 : A) • x ∈ (J ^ 0) • (⊤ : Submodule A P₀) :=
              Submodule.smul_mem_smul h1 trivial
            rwa [one_smul] at hx
          · rw [ResHom.endMap_id, Category.id_comp]; exact hσu₀
        | succ t iht =>
          rcases iht with ⟨Pt, hfinPt, hprojPt, hPt_ind, Ht, Φt, ut, hJmem, hne⟩
          rcases step_lemma Pt hfinPt hprojPt hPt_ind (σ ≫ Φt.endMap) ut
              (by rwa [Category.assoc]) with
            ⟨Q, hfinQ, hprojQ, hQ_ind, hstep, φstep, u', hnotIso, hne'⟩
          refine ⟨Q, hfinQ, hprojQ, hQ_ind, Ht ≫ hstep, Φt.comp φstep, u', ?_, ?_⟩
          · intro x
            have h1 : ∀ y : Pt, hstep.hom y ∈ J • (⊤ : Submodule A Q) :=
              non_iso_indecomp_proj_mem_jacobson K hPt_ind hQ_ind hstep hnotIso
            exact map_jacobson_pow_smul hstep J h1 t (Ht.hom x) (hJmem x)
          · rw [ResHom.endMap_comp, Category.assoc]; exact hne'
      rcases hchain m with ⟨Pm, hfinPm, hprojPm, _, Hm, Φm, um, hJm, hne⟩
      have hHm0 : Hm = 0 := by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
        have hx := hJm x
        change Hm.hom x ∈ (Ideal.jacobson (⊥ : Ideal A) ^ m) • (⊤ : Submodule A Pm) at hx
        rw [hm] at hx
        have hbot : (0 : Ideal A) • (⊤ : Submodule A Pm) = ⊥ := Submodule.bot_smul ⊤
        change Hm.hom x ∈ (0 : Ideal A) • (⊤ : Submodule A Pm) at hx
        rw [hbot] at hx
        exact hx
      cases k with
      | zero =>
        have hend : Φm.endMap = 0 := by
          have h0 := ResHom.endMap_zero_eq Φm
          rw [h0, hHm0, Limits.zero_comp, Limits.comp_zero]
        rw [hend, Limits.zero_comp, Limits.comp_zero] at hne
        exact hne rfl
      | succ k' =>
        haveI : Injective (zeroObj (A := A)) := zeroObj_injective
        rcases nullHomotopy_factors_projInj Φm zeroObj (0 : P₀ ⟶ zeroObj) (0 : zeroObj ⟶ Pm)
            (by rw [hHm0, Limits.comp_zero]) with
          ⟨I', a', b', _, hprojI', hinjI', hfac⟩
        rw [hfac, Category.assoc] at hne
        have hσa' : σ ≫ a' ≠ 0 := fun h0 => hne (by rw [← Category.assoc, h0, Limits.zero_comp])
        haveI : Mono (σ ≫ a') := mono_of_ne_zero_of_simple (σ ≫ a') hσa'
        rcases injective_hull_retract hIS_ess (inferInstance : Mono (σ ≫ a')) with ⟨ι, π, _, hιπ⟩
        exact hIS_notProj (projective_of_retract ι π hιπ)
    -- Now prove `HasDomDimGE (k + 1) P` for every f.g. indecomposable projective `P`.
    have hind_proj : ∀ (P : ModuleCat.{u} A) (hfinP : Module.Finite A P) (hprojP : Projective P),
        IsIndecomposable P → HasDomDimGE (k + 1) P := by
      intro P hfinP hprojP hP_ind
      let resP := resOf P hfinP hprojP
      haveI : Module.Finite A resP.endObj := resP.endObj_finite K
      rcases exists_injective_hull K resP.endObj with ⟨Iend, Qend, fend, gend, hfg_end, hfinI, hinjI, hSE_end, hess_end⟩
      have hprojI : Projective Iend := by
        rcases exists_indecomp_decomp K Iend with ⟨r, F, hFprops, ⟨eI⟩⟩
        have hFproj : ∀ j : Fin r, Projective (F j) := fun j => by
          by_contra hnotProj
          haveI : Module.Finite A (F j) := (hFprops j).1
          have hFj_ind : IsIndecomposable (F j) := (hFprops j).2
          haveI : Injective (F j) := injective_of_retract (piSingle F j ≫ eI.inv) (eI.hom ≫ piProj F j)
            (by
              rw [Category.assoc, ← Category.assoc eI.inv, eI.inv_hom_id, Category.id_comp]
              apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; simp [piProj, piSingle])
          let f' : resP.endObj ⟶ piObj F := fend ≫ eI.hom
          have hf'_ess : IsEssential f' := by
            haveI : Mono fend := hess_end.1
            refine ⟨mono_comp fend eI.hom, fun T t ht => ?_⟩
            have h1 : Mono (eI.hom ≫ t) := hess_end.2 T (eI.hom ≫ t) (by rwa [← Category.assoc])
            have h2 : Mono (eI.inv ≫ eI.hom ≫ t) := mono_comp eI.inv (eI.hom ≫ t)
            rwa [← Category.assoc, eI.inv_hom_id, Category.id_comp] at h2
          let Nsub : Submodule A (piObj F) := LinearMap.range (piSingle F j).hom
          have hNne : Nsub ≠ ⊥ := by
            intro hbot
            rcases hFj_ind.1 with ⟨x, y, hxy⟩
            have hx : (piSingle F j).hom (x - y) ∈ (⊥ : Submodule A (piObj F)) := by
              rw [← hbot]; exact ⟨x - y, rfl⟩
            have h0 : x - y = 0 := by
              have h1 : (piSingle F j).hom (x - y) j = (0 : piObj F) j := congrFun hx j
              rw [Pi.zero_apply] at h1
              simpa [piSingle] using h1
            exact hxy (sub_eq_zero.1 h0)
          have hinter_ne : LinearMap.range f'.hom ⊓ Nsub ≠ ⊥ := fun hbot =>
            hNne (((isEssential_iff_inter_eq_bot f').1 hf'_ess).2 Nsub hbot)
          let Minter := ModuleCat.of A (LinearMap.range f'.hom ⊓ Nsub : Submodule A (piObj F))
          haveI : Mono (ModuleCat.ofHom (LinearMap.range f'.hom ⊓ Nsub).subtype : Minter ⟶ piObj F) :=
            (ModuleCat.mono_iff_injective _).2 Subtype.val_injective
          haveI : ∀ i, Module.Finite A (F i) := fun i => (hFprops i).1
          haveI : Module.Finite A (piObj F) := piObj_finite F
          haveI : Module.Finite A Minter := moduleFinite_of_mono K
            (ModuleCat.ofHom (LinearMap.range f'.hom ⊓ Nsub).subtype : Minter ⟶ piObj F)
          haveI : Nontrivial Minter := by
            rcases Submodule.exists_mem_ne_zero_of_ne_bot hinter_ne with ⟨w, hw, hw0⟩
            exact ⟨⟨⟨w, hw⟩, 0, fun h => hw0 (congrArg Subtype.val h)⟩⟩
          rcases exists_simple_submodule K Minter with ⟨Ssub, hSimpS⟩
          let S := ModuleCat.of A Ssub
          haveI : IsSimpleModule A S := hSimpS
          have hntS : Nontrivial S := by
            by_contra hsub
            haveI : Subsingleton S := not_nontrivial_iff_subsingleton.1 hsub
            rcases ((isSimpleModule_iff A S).1 hSimpS).toNontrivial with ⟨L₁, L₂, h12⟩
            apply h12; ext x; simp [Subsingleton.elim x 0]
          haveI : Mono (ModuleCat.ofHom Ssub.subtype : S ⟶ Minter) :=
            (ModuleCat.mono_iff_injective _).2 Subtype.val_injective
          haveI : Module.Finite A S := moduleFinite_of_mono K (ModuleCat.ofHom Ssub.subtype : S ⟶ Minter)
          have hf'_inj : Function.Injective f'.hom := (ModuleCat.mono_iff_injective f').1 hf'_ess.1
          let σ : S ⟶ resP.endObj := ModuleCat.ofHom
            { toFun := fun s => Classical.choose s.1.2.1
              map_add' := fun s₁ s₂ => by
                apply hf'_inj
                calc f'.hom (Classical.choose (s₁ + s₂).1.2.1)
                    = (s₁ + s₂).1.1 := Classical.choose_spec (s₁ + s₂).1.2.1
                  _ = s₁.1.1 + s₂.1.1 := rfl
                  _ = f'.hom (Classical.choose s₁.1.2.1) + f'.hom (Classical.choose s₂.1.2.1) := by
                        rw [Classical.choose_spec s₁.1.2.1, Classical.choose_spec s₂.1.2.1]
                  _ = f'.hom (Classical.choose s₁.1.2.1 + Classical.choose s₂.1.2.1) := (map_add f'.hom _ _).symm
              map_smul' := fun a s => by
                apply hf'_inj
                calc f'.hom (Classical.choose (a • s).1.2.1)
                    = (a • s).1.1 := Classical.choose_spec (a • s).1.2.1
                  _ = a • s.1.1 := rfl
                  _ = a • f'.hom (Classical.choose s.1.2.1) := by rw [Classical.choose_spec s.1.2.1]
                  _ = f'.hom (a • Classical.choose s.1.2.1) := (map_smul f'.hom _ _).symm }
          let ιSF : S ⟶ F j := ModuleCat.ofHom
            { toFun := fun s => s.1.1 j
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
          have hιSF_ne : ιSF ≠ 0 := by
            intro h0
            rcases hntS with ⟨s₁, s₂, hs12⟩
            have hs0 : (s₁ - s₂).1.1 j = 0 := hom_eq_apply h0 (s₁ - s₂)
            rcases (s₁ - s₂).1.2.2 with ⟨x, hx⟩
            have hx0 : x = 0 := by
              have h1 : (piSingle F j).hom x j = (s₁ - s₂).1.1 j := congrFun hx j
              simpa [piSingle, hs0] using h1
            rw [hx0, map_zero] at hx
            exact hs12 (sub_eq_zero.1 (Subtype.ext (Subtype.ext hx.symm)))
          haveI : Mono ιSF := mono_of_ne_zero_of_simple ιSF hιSF_ne
          rcases exists_injective_hull K S with ⟨IS, _, ιIS, _, _, _, hinjIS, _, hIS_ess⟩
          rcases injective_hull_retract hIS_ess (inferInstance : Mono ιSF) with ⟨ι1, π1, hι1, hιπ1⟩
          have hIS_notProj : ¬ Projective IS := by
            intro hprojIS
            have hntIS : Nontrivial IS := by
              rcases hntS with ⟨a, b, hab⟩
              exact ⟨⟨ιIS.hom a, ιIS.hom b, fun h => hab ((ModuleCat.mono_iff_injective ιIS).1 hIS_ess.1 h)⟩⟩
            haveI : Mono ι1 := (ModuleCat.mono_iff_injective ι1).2 fun a b h => by
              have := congrArg π1.hom h; rw [← hom_comp_apply ι1 π1, ← hom_comp_apply ι1 π1, hιπ1] at this; exact this
            have hSE_split : (ShortComplex.mk ι1 (ModuleCat.ofHom (LinearMap.range ι1.hom).mkQ) (by
                apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
                exact (Submodule.Quotient.mk_eq_zero _).2 ⟨x, rfl⟩)).ShortExact :=
              shortExact_of_mono ι1
            rcases iso_prodObj_of_split hSE_split π1 hιπ1 with ⟨eSplit⟩
            rcases hFj_ind.2 IS _ ⟨eSplit⟩ with hsub1 | hsub2
            · exact not_subsingleton_iff_nontrivial.2 hntIS hsub1
            · haveI : Subsingleton _ := hsub2
              have hiso : IsIso ι1 := by
                have hsurj : Epi ι1 := by
                  rw [ModuleCat.epi_iff_surjective]
                  intro x
                  have h0 : (ModuleCat.ofHom (LinearMap.range ι1.hom).mkQ : F j ⟶ _).hom x = 0 :=
                    Subsingleton.elim _ _
                  exact (Submodule.Quotient.mk_eq_zero _).1 h0
                exact isIso_of_mono_of_epi ι1
              exact hnotProj (Projective.of_iso (asIso ι1) hprojIS)
          let u₀ : resP.endObj ⟶ IS := f' ≫ piProj F j ≫ π1
          have hσu₀ : σ ≫ u₀ ≠ 0 := by
            intro h0
            have hσf' : σ ≫ f' ≫ piProj F j = ιSF := by
              apply ModuleCat.hom_ext; apply LinearMap.ext; intro s
              change (f'.hom (Classical.choose s.1.2.1)) j = s.1.1 j
              rw [Classical.choose_spec s.1.2.1]
            have heq : σ ≫ u₀ = ιIS := by
              calc σ ≫ u₀ = (σ ≫ f' ≫ piProj F j) ≫ π1 := by dsimp only [u₀]; simp only [Category.assoc]
                _ = ιSF ≫ π1 := by rw [hσf']
                _ = (ιIS ≫ ι1) ≫ π1 := by rw [hι1]
                _ = ιIS := by rw [Category.assoc, hιπ1, Category.comp_id]
            rw [heq] at h0
            rcases hntS with ⟨s₁, s₂, hs12⟩
            have h1 : ιIS.hom s₁ = ιIS.hom s₂ := by
              rw [hom_eq_apply h0 s₁, hom_eq_apply h0 s₂]; rfl
            exact hs12 ((ModuleCat.mono_iff_injective ιIS).1 hIS_ess.1 h1)
          exact no_bad_simple S IS ιIS hIS_ess hIS_notProj P hfinP hprojP hP_ind σ u₀ hσu₀
        have hpiProj : Projective (piObj F) := by
          refine ⟨fun {E X} u p hp => ?_⟩
          refine ⟨∑ j : Fin r, piProj F j ≫ Projective.factorThru (piSingle F j ≫ u) p, ?_⟩
          rw [Preadditive.sum_comp]
          have hterm : ∀ j : Fin r, (piProj F j ≫ Projective.factorThru (piSingle F j ≫ u) p) ≫ p =
              (piProj F j ≫ piSingle F j) ≫ u := fun j => by
            haveI := hFproj j
            rw [Category.assoc, Projective.factorThru_comp, Category.assoc]
          simp_rw [hterm, ← Preadditive.sum_comp, piObj_sum_id, Category.id_comp]
        exact Projective.of_iso eI.symm hpiProj
      have append_step : ∀ {m : ℕ} {M : ModuleCat.{u} A} (res : ProjInjRes m M)
          {I Q : ModuleCat.{u} A} (f : res.endObj ⟶ I) (g : I ⟶ Q) (hfg : f ≫ g = 0),
          Module.Finite A I → Projective I → Injective I →
          (ShortComplex.mk f g hfg).ShortExact → ProjInjRes (m + 1) M := by
        intro m
        induction m with
        | zero =>
          intro M res I Q f g hfg hfinI hprojI hinjI hSE
          cases res with
          | zero _ => exact .succ f g hfg hfinI hprojI hinjI hSE (.zero Q)
        | succ m ihm =>
          intro M res I Q f g hfg hfinI hprojI hinjI hSE
          cases res with
          | succ f0 g0 h0 hfin0 hproj0 hinj0 hSE0 tail0 =>
            exact .succ f0 g0 h0 hfin0 hproj0 hinj0 hSE0 (ihm tail0 f g hfg hfinI hprojI hinjI hSE)
      exact ⟨append_step resP fend gend hfg_end hfinI hprojI hinjI hSE_end⟩
    intro P hfinP hprojP
    rcases exists_indecomp_proj_decomp K P with ⟨r, F, hFprops, ⟨eP⟩⟩
    have hFdom : ∀ j : Fin r, ProjInjRes (k + 1) (F j) := fun j =>
      Classical.choice (hind_proj (F j) (hFprops j).1 (hFprops j).2.1 (hFprops j).2.2)
    exact ⟨(piObjRes hFdom).ofIso eP⟩

/-! ## Section 5: Connecting `HasDomDimGE` to `OMA.S_mo_289656.IsCosyzygy` -/

/-- Essential extensions are preserved when adding an identity map on a second factor. -/
lemma isEssential_prod_id {M I E : ModuleCat.{u} A} (f : M ⟶ I) (hf : IsEssential f) :
    IsEssential (prodLift (prodFst M E ≫ f) (prodSnd M E)) := by
  let F : Fin 2 → ModuleCat.{u} A := fun j => match j with | ⟨0, _⟩ => M | ⟨1, _⟩ => E
  let G : Fin 2 → ModuleCat.{u} A := fun j => match j with | ⟨0, _⟩ => I | ⟨1, _⟩ => E
  let φ : ∀ j : Fin 2, F j ⟶ G j := fun j => match j with | ⟨0, _⟩ => f | ⟨1, _⟩ => 𝟙 E
  have hφ : ∀ j : Fin 2, IsEssential (φ j) := fun j => by
    match j with
    | ⟨0, _⟩ => exact hf
    | ⟨1, _⟩ => exact ⟨inferInstance, fun _ k hk => by change Mono (𝟙 E ≫ k) at hk; rwa [Category.id_comp] at hk⟩
  have hessPi := isEssential_piObj φ hφ
  let e1 : prodObj M E ≅ piObj F :=
    { hom := ModuleCat.ofHom
        { toFun := fun p j => match j with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2
          map_add' := fun _ _ => funext fun j => by match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
          map_smul' := fun _ _ => funext fun j => by match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl }
      inv := ModuleCat.ofHom
        { toFun := fun x => (x ⟨0, by omega⟩, x ⟨1, by omega⟩)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      hom_inv_id := by apply ModuleCat.hom_ext; apply LinearMap.ext; rintro ⟨_, _⟩; rfl
      inv_hom_id := by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; funext j
        match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl }
  let e2 : prodObj I E ≅ piObj G :=
    { hom := ModuleCat.ofHom
        { toFun := fun p j => match j with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2
          map_add' := fun _ _ => funext fun j => by match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
          map_smul' := fun _ _ => funext fun j => by match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl }
      inv := ModuleCat.ofHom
        { toFun := fun x => (x ⟨0, by omega⟩, x ⟨1, by omega⟩)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      hom_inv_id := by apply ModuleCat.hom_ext; apply LinearMap.ext; rintro ⟨_, _⟩; rfl
      inv_hom_id := by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; funext j
        match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl }
  let piPhi : piObj F ⟶ piObj G := ModuleCat.ofHom
    { toFun := fun (x : ∀ j, F j) j => (φ j).hom (x j)
      map_add' := fun x y => by ext j; exact map_add (φ j).hom _ _
      map_smul' := fun a x => by ext j; exact map_smul (φ j).hom a _ }
  have hcomm : prodLift (prodFst M E ≫ f) (prodSnd M E) ≫ e2.hom = e1.hom ≫ piPhi := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; rintro ⟨m, e⟩; funext j
    match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  haveI : IsIso e1.hom := e1.isIso_hom
  haveI : IsIso e1.inv := e1.isIso_inv
  haveI : IsIso e2.hom := e2.isIso_hom
  haveI : IsIso e2.inv := e2.isIso_inv
  refine ⟨?_, fun T t ht => ?_⟩
  · haveI : Mono piPhi := hessPi.1
    haveI : Mono (prodLift (prodFst M E ≫ f) (prodSnd M E) ≫ e2.hom) := by
      rw [hcomm]; exact mono_comp e1.hom piPhi
    exact mono_of_mono (prodLift (prodFst M E ≫ f) (prodSnd M E)) e2.hom
  · haveI : Mono ((e1.hom ≫ piPhi) ≫ (e2.inv ≫ t)) := by
      rw [← hcomm, Category.assoc, ← Category.assoc e2.hom, e2.hom_inv_id, Category.id_comp]
      exact ht
    have h2 : Mono (piPhi ≫ (e2.inv ≫ t)) := by
      have h3 := mono_comp e1.inv ((e1.hom ≫ piPhi) ≫ (e2.inv ≫ t))
      rwa [← Category.assoc e1.inv, ← Category.assoc e1.inv, e1.inv_hom_id, Category.id_comp] at h3
    haveI : Mono (e2.inv ≫ t) := hessPi.2 T (e2.inv ≫ t) h2
    have h5 := mono_comp e2.hom (e2.inv ≫ t)
    rwa [← Category.assoc, e2.hom_inv_id, Category.id_comp] at h5

lemma isCosyzygy_of_iso_left : ∀ {m : ℕ} {M M' Q : ModuleCat.{u} A} (e : M ≅ M'),
    IsCosyzygy m M' Q → IsCosyzygy m M Q
  | 0, _, _, _, e, ⟨e'⟩ => ⟨e ≪≫ e'⟩
  | _ + 1, _, _, _, e, ⟨I, Q₁, f, g, h, hfinI, hinjI, hSE, hess, htail⟩ => by
    refine ⟨I, Q₁, e.hom ≫ f, g, by rw [Category.assoc, h, Limits.comp_zero], hfinI, hinjI, ?_, ?_, htail⟩
    · rw [shortExact_iff]
      haveI : Mono f := hSE.mono_f
      refine ⟨(ModuleCat.mono_iff_injective (e.hom ≫ f)).1 (mono_comp e.hom f),
        (ModuleCat.epi_iff_surjective g).1 hSE.epi_g, ?_⟩
      intro x hx
      rcases (ShortComplex.moduleCat_exact_iff _).1 hSE.exact x hx with ⟨y, rfl⟩
      exact ⟨e.inv.hom y, by
        change f.hom (e.hom.hom (e.inv.hom y)) = f.hom y
        rw [← hom_comp_apply e.inv e.hom, e.inv_hom_id]; rfl⟩
    · intro T k hk
      apply hess T k
      haveI : Mono ((e.hom ≫ f) ≫ k) := hk
      have h1 := mono_comp e.inv ((e.hom ≫ f) ≫ k)
      rwa [← Category.assoc, ← Category.assoc, e.inv_hom_id, Category.id_comp] at h1

/-- If `HasDomDimGE (m + 1) M` and `IsCosyzygy m M Q`, then `Q` embeds into a f.g. projective. -/
lemma embeds_proj_of_hasDomDimGE_of_isCosyzygy :
    ∀ {m : ℕ} {M Q : ModuleCat.{u} A},
      HasDomDimGE (m + 1) M → IsCosyzygy m M Q →
      ∃ (I : ModuleCat.{u} A) (ι : Q ⟶ I), Module.Finite A I ∧ Projective I ∧ Mono ι
  | 0, _, _, ⟨res⟩, ⟨eMQ⟩ => by
    cases res with
    | succ f _ _ hfinI hprojI _ hSE _ =>
      haveI : Mono f := hSE.mono_f
      exact ⟨_, eMQ.inv ≫ f, hfinI, hprojI, mono_comp eMQ.inv f⟩
  | m + 1, M, Q, ⟨res⟩, ⟨I', Q₁, f', g', hfg', hfinI', hinjI', hSE', hess', htail⟩ => by
    cases res with
    | succ f g hfg hfinI hprojI hinjI hSE tail =>
      rename_i I C
      haveI := hfinI; haveI := hprojI; haveI := hinjI; haveI := hfinI'; haveI := hinjI'
      haveI : Mono f := hSE.mono_f
      haveI : Epi g := hSE.epi_g
      haveI : Mono f' := hSE'.mono_f
      haveI : Epi g' := hSE'.epi_g
      rcases injective_hull_retract ⟨hSE'.mono_f, hess'⟩ hSE.mono_f with ⟨ι, π, hfι, hιπ⟩
      let E := ModuleCat.of A (LinearMap.ker π.hom)
      let inclE : E ⟶ I := ModuleCat.ofHom (LinearMap.ker π.hom).subtype
      let projE : I ⟶ E := ModuleCat.ofHom
        { toFun := fun x => ⟨x - ι.hom (π.hom x), by
            change π.hom (x - ι.hom (π.hom x)) = 0
            rw [map_sub, ← hom_comp_apply ι π, hιπ]; exact sub_self _⟩
          map_add' := fun x y => Subtype.ext (by simp [map_add]; abel)
          map_smul' := fun a x => Subtype.ext (by simp [map_smul, smul_sub]) }
      have hirE : inclE ≫ projE = 𝟙 E := by
        apply ModuleCat.hom_ext; apply LinearMap.ext; rintro ⟨x, hx⟩; apply Subtype.ext
        change x - ι.hom (π.hom x) = x; rw [show π.hom x = 0 from hx, map_zero, sub_zero]
      haveI : Module.Finite A E := by
        haveI : Epi projE := (ModuleCat.epi_iff_surjective projE).2 fun e => ⟨inclE.hom e, hom_eq_apply hirE e⟩
        exact Module.Finite.of_surjective projE.hom ((ModuleCat.epi_iff_surjective projE).1 inferInstance)
      haveI : Injective E := injective_of_retract inclE projE hirE
      let toProd : C ⟶ prodObj Q₁ E := epiDesc g (prodLift (π ≫ g') projE) fun x hx => by
        rcases (ShortComplex.moduleCat_exact_iff _).1 hSE.exact x hx with ⟨u, rfl⟩
        have hfu : f.hom u = ι.hom (f'.hom u) := by
          rw [← hom_comp_apply f' ι, hfι]
        apply Prod.ext
        · change g'.hom (π.hom (f.hom u)) = 0
          rw [hfu, ← hom_comp_apply ι π, hιπ]; exact hom_eq_apply hfg' u
        · apply Subtype.ext
          change f.hom u - ι.hom (π.hom (f.hom u)) = 0
          rw [hfu, ← hom_comp_apply ι π, hιπ]; exact sub_self _
      have htoProd : ∀ x : I, toProd.hom (g.hom x) = (g'.hom (π.hom x), projE.hom x) :=
        epiDesc_apply g (prodLift (π ≫ g') projE) _
      let fromQ₁ : Q₁ ⟶ C := epiDesc g' (ι ≫ g) fun y hy => by
        rcases (ShortComplex.moduleCat_exact_iff _).1 hSE'.exact y hy with ⟨u, rfl⟩
        change g.hom (ι.hom (f'.hom u)) = 0
        rw [← hom_comp_apply f' ι, hfι]; exact hom_eq_apply hfg u
      let fromProd : prodObj Q₁ E ⟶ C := prodDesc fromQ₁ (inclE ≫ g)
      have hfromProd : ∀ (y : I') (e : E), fromProd.hom (g'.hom y, e) = g.hom (ι.hom y + e.1) := fun y e => by
        change fromQ₁.hom (g'.hom y) + g.hom e.1 = g.hom (ι.hom y + e.1)
        rw [epiDesc_apply g' (ι ≫ g) _ y, map_add]; rfl
      let eC : C ≅ prodObj Q₁ E :=
        { hom := toProd
          inv := fromProd
          hom_inv_id := by
            apply ModuleCat.hom_ext; apply LinearMap.ext; intro c
            rcases (ModuleCat.epi_iff_surjective g).1 hSE.epi_g c with ⟨x, rfl⟩
            change fromProd.hom (toProd.hom (g.hom x)) = g.hom x
            rw [htoProd x, hfromProd (π.hom x) (projE.hom x)]
            congr 1; change ι.hom (π.hom x) + (x - ι.hom (π.hom x)) = x; abel
          inv_hom_id := by
            apply ModuleCat.hom_ext; apply LinearMap.ext; rintro ⟨q₁, e⟩
            rcases (ModuleCat.epi_iff_surjective g').1 hSE'.epi_g q₁ with ⟨y, rfl⟩
            change toProd.hom (fromProd.hom (g'.hom y, e)) = (g'.hom y, e)
            rw [hfromProd y e, htoProd (ι.hom y + e.1)]
            apply Prod.ext
            · rw [map_add, ← hom_comp_apply ι π, hιπ, show π.hom e.1 = 0 from e.2, add_zero]; rfl
            · apply Subtype.ext
              change (ι.hom y + e.1) - ι.hom (π.hom (ι.hom y + e.1)) = e.1
              rw [map_add, ← hom_comp_apply ι π, hιπ, show π.hom e.1 = 0 from e.2, add_zero,
                ModuleCat.hom_id, LinearMap.id_apply]
              abel }
      cases m with
      | zero =>
        rcases htail with ⟨eQ1Q⟩
        cases tail with
        | succ fC _ _ hfinIC hprojIC _ hSEC _ =>
          haveI : Mono fC := hSEC.mono_f
          haveI : IsIso eC.inv := eC.isIso_inv
          haveI : IsIso eQ1Q.inv := eQ1Q.isIso_inv
          haveI : Mono (prodInl Q₁ E) := (ModuleCat.mono_iff_injective _).2 fun _ _ h => congrArg Prod.fst h
          haveI : Mono (eC.inv ≫ fC) := mono_comp eC.inv fC
          haveI : Mono (prodInl Q₁ E ≫ eC.inv ≫ fC) := mono_comp (prodInl Q₁ E) (eC.inv ≫ fC)
          exact ⟨_, eQ1Q.inv ≫ prodInl Q₁ E ≫ eC.inv ≫ fC, hfinIC, hprojIC,
            mono_comp eQ1Q.inv (prodInl Q₁ E ≫ eC.inv ≫ fC)⟩
      | succ m' =>
        rcases htail with ⟨I₁, Q₂, f₁, g₁, hfg₁, hfinI₁, hinjI₁, hSE₁, hess₁, htail₂⟩
        haveI := hfinI₁; haveI := hinjI₁
        let f₁E : prodObj Q₁ E ⟶ prodObj I₁ E := prodLift (prodFst Q₁ E ≫ f₁) (prodSnd Q₁ E)
        let g₁E : prodObj I₁ E ⟶ Q₂ := prodFst I₁ E ≫ g₁
        have hf₁Eg₁E : f₁E ≫ g₁E = 0 := by
          apply ModuleCat.hom_ext; apply LinearMap.ext; rintro ⟨x, _⟩; exact hom_eq_apply hfg₁ x
        have hSE₁E : (ShortComplex.mk f₁E g₁E hf₁Eg₁E).ShortExact := by
          rw [shortExact_iff]
          refine ⟨?_, ?_, ?_⟩
          · rintro ⟨x₁, e₁⟩ ⟨x₂, e₂⟩ hxy
            have hxy' : (f₁.hom x₁, e₁) = (f₁.hom x₂, e₂) := hxy
            exact Prod.ext
              ((ModuleCat.mono_iff_injective f₁).1 hSE₁.mono_f (congrArg Prod.fst hxy'))
              (congrArg (Prod.snd : I₁ × E → E) hxy')
          · intro q₂
            rcases (ModuleCat.epi_iff_surjective g₁).1 hSE₁.epi_g q₂ with ⟨y, rfl⟩
            exact ⟨(y, 0), rfl⟩
          · rintro ⟨y, e⟩ hy
            rcases (ShortComplex.moduleCat_exact_iff _).1 hSE₁.exact y hy with ⟨x, rfl⟩
            exact ⟨(x, e), rfl⟩
        have hess₁E := isEssential_prod_id (E := E) f₁ ⟨hSE₁.mono_f, hess₁⟩
        have hcosyz_prod : IsCosyzygy (m' + 1) (prodObj Q₁ E) Q :=
          ⟨prodObj I₁ E, Q₂, f₁E, g₁E, hf₁Eg₁E, prodObj_finite I₁ E, injective_prodObj,
            hSE₁E, hess₁E.2, htail₂⟩
        have hcosyz_C : IsCosyzygy (m' + 1) C Q := isCosyzygy_of_iso_left eC hcosyz_prod
        exact embeds_proj_of_hasDomDimGE_of_isCosyzygy ⟨tail⟩ hcosyz_C

end MO289656.DomDim

/-!
# Final Assembly for `mo-289656`

Proves `OMA.solution : type_of% @OMA.S_mo_289656.main`.
-/

namespace MO289656.Main

open CategoryTheory CategoryTheory.Limits OMA.S_mo_289656
open MO289656.FinDimAlg MO289656.TorsionFree MO289656.ARExistence MO289656.DomDim
open scoped Classical

universe u v

lemma main_proof :
    ∀ (K : Type v) [Field K] (A : Type u) [Ring A] [Algebra K A] [FiniteDimensional K A]
      (n : ℕ), 0 < n →
      (∀ S : ShortComplex (ModuleCat.{u} A), Projective S.X₁ → IsAlmostSplit S →
        IsNTorsionfree n S.X₂ ∧ IsNTorsionfree n S.X₃) →
      ∀ S : ShortComplex (ModuleCat.{u} A), Projective S.X₁ → IsAlmostSplit S →
        ∀ Q : ModuleCat.{u} A, IsCosyzygy (n - 1) S.X₂ Q → IsNTorsionfree 1 Q := by
  intro K _ A _ _ _ n hn hAR S hprojS hAS Q hcosyz
  by_cases hsub : Subsingleton A
  · haveI : Subsingleton Q := ⟨fun x y => by
      have hx : x = 0 := by rw [← one_smul A x, Subsingleton.elim (1 : A) 0, zero_smul]
      have hy : y = 0 := by rw [← one_smul A y, Subsingleton.elim (1 : A) 0, zero_smul]
      rw [hx, hy]⟩
    refine ⟨zeroObj, zeroObj, 0, 0, zero_comp, zeroObj_finite, zeroObj_finite,
      zeroObj_projective, zeroObj_projective, ?_, ?_, ?_⟩
    · exact (ModuleCat.epi_iff_surjective _).2 fun q => ⟨PUnit.unit, Subsingleton.elim _ _⟩
    · rw [ShortComplex.moduleCat_exact_iff]; intro x _; exact ⟨PUnit.unit, Subsingleton.elim _ _⟩
    · intro i hi _
      obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
      haveI : Subsingleton Aᵐᵒᵖ := ⟨fun a b => MulOpposite.unop_injective (Subsingleton.elim a.unop b.unop)⟩
      let C0 : ModuleCat.{u} Aᵐᵒᵖ := cokernel (rightDualMap (0 : zeroObj (A := A) ⟶ zeroObj))
      haveI : Subsingleton C0 := ⟨fun x y => by
        have hx : x = 0 := by rw [← one_smul Aᵐᵒᵖ x, Subsingleton.elim (1 : Aᵐᵒᵖ) 0, zero_smul]
        have hy : y = 0 := by rw [← one_smul Aᵐᵒᵖ y, Subsingleton.elim (1 : Aᵐᵒᵖ) 0, zero_smul]
        rw [hx, hy]⟩
      haveI : Projective C0 :=
        ⟨fun {_ _} _ _ _ => ⟨0, by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
          rw [show x = 0 from Subsingleton.elim x 0, map_zero, map_zero]⟩⟩
      exact Abelian.Ext.subsingleton_of_projective C0 (ModuleCat.of Aᵐᵒᵖ A) i'
  · haveI : Nontrivial A := not_subsingleton_iff_nontrivial.1 hsub
    letI : Field (SmallField K A) := smallFieldField K A
    letI : Algebra (SmallField K A) A := smallFieldAlgebra K A
    haveI : FiniteDimensional (SmallField K A) A := smallField_finiteDimensional K A
    have hdom : DomDimAlgGE n A := domDimAlgGE_of_AR_hypothesis (SmallField K A) n hAR n le_rfl
    have hntfX : IsNTorsionfree n S.X₂ := (hAR S hprojS hAS).1
    haveI : Module.Finite A S.X₂ := hAS.2.1
    have hksX : IsKSyzygy n S.X₂ := isKSyzygy_of_isNTorsionfree (SmallField K A) hntfX
    have hdomX : HasDomDimGE n S.X₂ := hasDomDimGE_of_isKSyzygy hdom le_rfl hksX
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    rcases embeds_proj_of_hasDomDimGE_of_isCosyzygy hdomX hcosyz with ⟨I, ι, hfinI, hprojI, hmonoι⟩
    haveI : Module.Finite A Q := moduleFinite_of_mono (SmallField K A) ι
    exact (isNTorsionfree_one_iff_embeds_proj (SmallField K A) Q).2 ⟨I, ι, hfinI, hprojI, hmonoι⟩

end MO289656.Main

theorem OMA.solution : type_of% @OMA.S_mo_289656.main :=
  MO289656.Main.main_proof
