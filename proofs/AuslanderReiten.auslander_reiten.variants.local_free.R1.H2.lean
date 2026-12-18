import OMAReductions.R_AuslanderReiten_auslander_reiten_variants_local_free_R1
import Mathlib

/-!
# One regular cut of a punctured counterexample

Vanishing of the first two residue-field Ext groups would force freeness
by Kimura's punctured-spectrum argument. Thus, in the presence of a regular
element and a counterexample, the first nonzero residue-field Ext occurs
in degree one. The quotient has depth zero. Reduce the first syzygy modulo
the chosen element to obtain the punctured counterexample over the quotient.

The Kimura argument below is the Apache-2.0 proof by mariebks from PR 171427
(after aliuyar1234 and Kimura, arXiv:2304.03956, Proposition 2.8).
The regular-cut and syzygy arguments are from Yuta-Sakagami's cumulative
commutative note 922838 and local_free note 923555.
-/
section
universe u

open CategoryTheory CategoryTheory.Abelian

namespace CommutativeARC

variable {R : Type u} [CommRing R]

private theorem extends_of_ext_one (S : ShortComplex (ModuleCat.{u} R)) (hs : S.ShortExact)
    (N : ModuleCat.{u} R) (h : Subsingleton (Ext S.X₃ N 1)) (a : S.X₁ ⟶ N) :
    ∃ b : S.X₂ ⟶ N, CategoryStruct.comp S.f b = a := by
  obtain ⟨v, hv⟩ := Ext.contravariant_sequence_exact₁ hs N (Ext.mk₀ a)
    (show 1 + 0 = 1 by rfl) (Subsingleton.eq_zero _)
  obtain ⟨b, rfl⟩ := (Ext.mk₀_bijective S.X₂ N).surjective v
  rw [Ext.mk₀_comp_mk₀, (Ext.mk₀_bijective _ _).injective.eq_iff] at hv
  exact ⟨b, hv⟩

private theorem ext_one_of_extends (S : ShortComplex (ModuleCat.{u} R)) (hs : S.ShortExact)
    [Projective S.X₂] (N : ModuleCat.{u} R)
    (h : ∀ a : S.X₁ ⟶ N, ∃ b : S.X₂ ⟶ N, CategoryStruct.comp S.f b = a) : Subsingleton (Ext S.X₃ N 1) := by
  have := Ext.subsingleton_of_projective S.X₂ N 0
  suffices hz : ∀ x : Ext S.X₃ N 1, x = 0 from ⟨fun x y => (hz x).trans (hz y).symm⟩
  intro x
  obtain ⟨z, rfl⟩ := Ext.contravariant_sequence_exact₃ hs N x (Subsingleton.eq_zero _) (add_zero 1)
  obtain ⟨a, rfl⟩ := (Ext.mk₀_bijective S.X₁ N).surjective z
  obtain ⟨b, rfl⟩ := h a
  rw [← Ext.mk₀_comp_mk₀]
  exact hs.extClass_comp_assoc _

private theorem shift_down (S : ShortComplex (ModuleCat.{u} R)) (hs : S.ShortExact)
    [Projective S.X₂] (N : ModuleCat.{u} R) (n : ℕ)
    (h : Subsingleton (Ext S.X₃ N (n+2))) : Subsingleton (Ext S.X₁ N (n+1)) := by
  have := Ext.subsingleton_of_projective S.X₂ N n
  have hz (x : Ext S.X₁ N (n+1)) : x = 0 := by
    obtain ⟨b, hb⟩ := Ext.contravariant_sequence_exact₁ hs N x (show 1+(n+1)=n+2 by omega)
      (Subsingleton.eq_zero _)
    simpa [Subsingleton.eq_zero b] using hb.symm
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

private theorem shift_up (S : ShortComplex (ModuleCat.{u} R)) (hs : S.ShortExact)
    [Projective S.X₂] (N : ModuleCat.{u} R) (n : ℕ)
    (h : Subsingleton (Ext S.X₁ N (n+1))) : Subsingleton (Ext S.X₃ N (n+2)) := by
  have := Ext.subsingleton_of_projective S.X₂ N (n+1)
  have hz (x : Ext S.X₃ N (n+2)) : x = 0 := by
    obtain ⟨b, hb⟩ := Ext.contravariant_sequence_exact₃ hs N x (Subsingleton.eq_zero _)
      (show 1+(n+1)=n+2 by omega)
    simpa [Subsingleton.eq_zero b] using hb.symm
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

-- Coordinatewise retraction argument from the supplied regular-local proof.
private theorem extends_to_free_kernel (S : ShortComplex (ModuleCat.{u} R))
    (hS : S.ShortExact) [Module.Finite R S.X₁] [Module.Free R S.X₁]
    (h : Subsingleton (Ext S.X₃ (ModuleCat.of R R) 1)) :
    ∃ r : S.X₂ ⟶ S.X₁, CategoryStruct.comp S.f r = 𝟙 S.X₁ := by
  classical
  let Z := ModuleCat.of R R
  have extend (a : S.X₁ ⟶ Z) : ∃ b : S.X₂ ⟶ Z, CategoryStruct.comp S.f b = a :=
    extends_of_ext_one S hS Z h a
  let I := Module.Free.ChooseBasisIndex R S.X₁
  let : Fintype I := Module.Free.ChooseBasisIndex.fintype R S.X₁
  let e : S.X₁ ≃ₗ[R] (I → R) := (Module.Free.chooseBasis R S.X₁).equivFun
  have point (i : I) : ∃ b : S.X₂ ⟶ Z,
      CategoryStruct.comp S.f b = ModuleCat.ofHom ((LinearMap.proj i).comp e.toLinearMap) :=
    extend _
  choose b hb using point
  let r : S.X₂ ⟶ S.X₁ := ModuleCat.ofHom
    (e.symm.toLinearMap.comp (LinearMap.pi fun i => (b i).hom))
  refine ⟨r, ?_⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply e.injective
  funext i
  change e (e.symm (fun j => b j (S.f x))) i = e x i
  rw [e.apply_symm_apply]
  exact congrArg (fun f : S.X₁ ⟶ Z => f x) (hb i)

theorem ext_finite_free (X P : ModuleCat.{u} R) [Module.Free R P] [Module.Finite R P]
    (n : ℕ) (h : Subsingleton (Ext X (ModuleCat.of R R) n)) : Subsingleton (Ext X P n) := by
  classical
  let I := Module.Free.ChooseBasisIndex R P
  let : Fintype I := Module.Free.ChooseBasisIndex.fintype R P
  let B := Module.Free.chooseBasis R P
  let Z := ModuleCat.of R R
  let π (i : I) : P ⟶ Z := ModuleCat.ofHom (B.coord i)
  let ι (i : I) : Z ⟶ P := ModuleCat.ofHom (LinearMap.toSpanSingleton R P (B i))
  have total : ∑ i, CategoryStruct.comp (π i) (ι i) = 𝟙 P := by
    apply ModuleCat.homAddEquiv.injective
    rw [map_sum]
    ext x
    rw [LinearMap.sum_apply]
    exact B.sum_repr x
  have hz (e : Ext X P n) : e = 0 := by
    rw [← e.comp_mk₀_id, ← total, Ext.mk₀_sum, Ext.comp_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_second_deg_zero]
    simp [Subsingleton.eq_zero (e.comp (Ext.mk₀ (π i)) (add_zero n))]
  exact ⟨fun a b => (hz a).trans (hz b).symm⟩

/-- Positive self extensions vanish for the kernel of a finite free cover when the
corresponding self and ring extensions vanish for its cokernel. -/
theorem syzygy_self_ext (S : ShortComplex (ModuleCat.{u} R)) (hs : S.ShortExact)
    [Module.Free R S.X₂] [Module.Finite R S.X₂] (n : ℕ)
    (hr : Subsingleton (Ext S.X₃ (ModuleCat.of R R) (n+2)))
    (hm : Subsingleton (Ext S.X₃ S.X₃ (n+1))) : Subsingleton (Ext S.X₁ S.X₁ (n+1)) := by
  have := ext_finite_free S.X₃ S.X₂ _ hr
  apply shift_down S hs S.X₁ n
  have hz (a : Ext S.X₃ S.X₁ (n+2)) : a = 0 := by
    obtain ⟨b, hb⟩ := Ext.covariant_sequence_exact₁ S.X₃ hs a (Subsingleton.eq_zero _)
      (show (n+1)+1=n+2 by rfl)
    simpa [Subsingleton.eq_zero b] using hb.symm
  exact ⟨fun a b => (hz a).trans (hz b).symm⟩

open IsLocalRing

private abbrev Punctured (R : Type u) [CommRing R] [IsLocalRing R] :=
  {p : PrimeSpectrum R // p.asIdeal ≠ maximalIdeal R}

private noncomputable def diagonal [IsLocalRing R] (K : ModuleCat.{u} R) :=
  LinearMap.pi fun p : Punctured R => LocalizedModule.mkLinearMap p.1.asIdeal.primeCompl K

/-- A module with zero socle embeds into the product of its stalks away from the
closed point, even if the module is infinitely generated. -/
private theorem diagonal_injective [IsNoetherianRing R] [IsLocalRing R] (K : ModuleCat.{u} R)
    (hk : Subsingleton (Ext (ModuleCat.of R (ResidueField R)) K 0)) :
    Function.Injective (diagonal K) := by
  have h0 := Ext.addEquiv₀.subsingleton_congr.mp hk
  have : Subsingleton ((ResidueField R) →ₗ[R] K) :=
    (ModuleCat.homAddEquiv (M := ModuleCat.of R (ResidueField R)) (N := K)).symm.subsingleton
  apply LinearMap.ker_eq_bot.mp
  refine le_antisymm ?_ bot_le
  intro z hz
  change z = 0
  by_contra hn
  obtain ⟨p, hp, hzp⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing R z hn
  have hpm : p ≠ maximalIdeal R := by
    rintro rfl
    obtain ⟨_, f, hf⟩ := (isAssociatedPrime_iff_exists_injective_linearMap _ _).mp hp
    change ResidueField R →ₗ[R] K at f
    rw [Subsingleton.eq_zero f] at hf
    have e : (1 : ResidueField R) = 0 := @hf (1 : ResidueField R) 0 rfl
    exact (one_ne_zero : (1 : ResidueField R) ≠ 0) e
  let q : Punctured R := ⟨⟨p, hp.isPrime⟩, hpm⟩
  have zero := congrFun (LinearMap.mem_ker.mp hz) q
  obtain ⟨r, hr, h⟩ := LocalizedModule.mem_ker_mkLinearMap_iff.mp zero
  exact hr (hzp (Submodule.mem_colon_singleton.mpr h))

private theorem localized_kernel_retract [IsNoetherianRing R] (U : Submonoid R)
    {P M : ModuleCat.{u} R} [Module.Free R P] (f : P →ₗ[R] M) (hf : Function.Surjective f)
    (hp : Module.Projective (Localization U) (LocalizedModule U M)) :
    Module.Projective (Localization U) (LocalizedModule U (LinearMap.ker f)) ∧
    ∃ r : LocalizedModule U P →ₗ[Localization U] LocalizedModule U (LinearMap.ker f),
      r.comp (LocalizedModule.map U (LinearMap.ker f).subtype) = LinearMap.id := by
  let i := (LinearMap.ker f).subtype
  let g := LocalizedModule.map U i
  let q := LocalizedModule.map U f
  have ex : Function.Exact g q := LocalizedModule.map_exact U _ _ f.exact_subtype_ker_map
  let T := ModuleCat.shortComplexOfCompEqZero g q ex.linearMap_comp_eq_zero
  have ht := ModuleCat.shortComplex_shortExact T ex
    (LocalizedModule.map_injective U i (LinearMap.ker f).subtype_injective)
    (LocalizedModule.map_surjective U f hf)
  let split := ht.splittingOfProjective
  have : Module.Free (Localization U) (LocalizedModule U P) :=
    Module.free_of_isLocalizedModule (Rₛ := Localization U) U (LocalizedModule.mkLinearMap U P)
  have : Projective T.X₁ := (Retract.mk T.f split.r split.f_r).projective
  exact ⟨ModuleCat.projective_of_module_projective T.X₁, split.r.hom,
    congrArg ModuleCat.Hom.hom split.f_r⟩

/-- Ext into a product of modules over localizations vanishes when the source
becomes projective in each of those localizations. -/
theorem ext_into_local_product [IsNoetherianRing R] {J : Type u}
    (U : J → Submonoid R) (L : J → ModuleCat.{u} R)
    (units : ∀ j (s : U j), IsUnit (algebraMap R (Module.End R (L j)) s))
    (M : ModuleCat.{u} R) [Module.Finite R M]
    (hm : ∀ j, Module.Projective (Localization (U j)) (LocalizedModule (U j) M)) (n : ℕ) :
    Subsingleton (Ext M (ModuleCat.of R ((j : J) → L j)) (n+1)) := by
  induction n generalizing M
  all_goals
    obtain ⟨P, _, _, _, _, f, hf⟩ := Module.exists_finite_presentation R M
    let F := ModuleCat.of R P
    let S := f.shortComplexKer
    have hs := LinearMap.shortExact_shortComplexKer hf
    have dec (j : J) := localized_kernel_retract (P := F) (M := M) (U j) f hf (hm j)
  case zero =>
    apply ext_one_of_extends S hs
    intro a
    choose r hr using fun j => (dec j).2
    let b (j : J) := IsLocalizedModule.lift (U j) (LocalizedModule.mkLinearMap (U j) (LinearMap.ker f))
      ((LinearMap.proj j).comp a.hom) (units j)
    refine ⟨ModuleCat.ofHom (LinearMap.pi fun j => (b j).comp (((r j).restrictScalars R).comp
      (LocalizedModule.mkLinearMap (U j) P))), ?_⟩
    apply ModuleCat.hom_ext
    ext x j
    let z := LocalizedModule.mkLinearMap (U j) (LinearMap.ker f) x
    have e := LinearMap.congr_fun (hr j) z
    simp only [LinearMap.comp_apply, z, LocalizedModule.mkLinearMap_apply, LocalizedModule.map_mk,
      LinearMap.id_apply] at e
    change b j (r j (LocalizedModule.mk (f.ker.subtype x) 1)) = _
    rw [e]
    exact IsLocalizedModule.lift_apply ..
  case succ =>
    apply shift_up S hs
    apply_assumption
    exact fun j => (dec j).1


private abbrev HomObj (X Y : ModuleCat.{u} R) := ModuleCat.of R (X →ₗ[R] Y)

private theorem hom_short_exact (X : ModuleCat.{u} R)
    (S : ShortComplex (ModuleCat.{u} R)) (hs : S.ShortExact)
    (h : Subsingleton (Ext X S.X₁ 1)) :
    ∃ T : ShortComplex (ModuleCat.{u} R), T.ShortExact ∧
      T.X₁ = HomObj X S.X₁ ∧ T.X₂ = HomObj X S.X₂ ∧ T.X₃ = HomObj X S.X₃ := by
  let f : (X →ₗ[R] S.X₁) →ₗ[R] (X →ₗ[R] S.X₂) := LinearMap.llcomp R X S.X₁ S.X₂ S.f.hom
  let g : (X →ₗ[R] S.X₂) →ₗ[R] (X →ₗ[R] S.X₃) := LinearMap.llcomp R X S.X₂ S.X₃ S.g.hom
  have ex : Function.Exact f g := by
    intro b
    constructor
    · intro hb
      have hh : (Ext.mk₀ (ModuleCat.ofHom b)).comp (Ext.mk₀ S.g) (add_zero 0) = 0 := by
        rw [Ext.mk₀_comp_mk₀]
        convert Ext.mk₀_zero X S.X₃ using 2
        exact ModuleCat.hom_ext hb
      obtain ⟨a, ha⟩ := Ext.covariant_sequence_exact₂ X hs _ hh
      obtain ⟨a, rfl⟩ := (Ext.mk₀_bijective X S.X₁).surjective a
      rw [Ext.mk₀_comp_mk₀, (Ext.mk₀_bijective _ _).injective.eq_iff] at ha
      exact ⟨a.hom, congrArg ModuleCat.Hom.hom ha⟩
    · rintro ⟨a, rfl⟩
      ext z
      exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom S.zero) (a z)
  let T := ModuleCat.shortComplexOfCompEqZero f g ex.linearMap_comp_eq_zero
  refine ⟨T, ModuleCat.shortComplex_shortExact T ex ?_ ?_, rfl, rfl, rfl⟩
  · intro a b hab
    apply LinearMap.ext
    intro z
    exact (ModuleCat.mono_iff_injective S.f).mp hs.mono_f (LinearMap.congr_fun hab z)
  · intro c
    obtain ⟨b, hb⟩ := Ext.covariant_sequence_exact₃ X hs (Ext.mk₀ (ModuleCat.ofHom c)) rfl
      (Subsingleton.eq_zero _)
    obtain ⟨b, rfl⟩ := (Ext.mk₀_bijective X S.X₂).surjective b
    rw [Ext.mk₀_comp_mk₀, (Ext.mk₀_bijective _ _).injective.eq_iff] at hb
    exact ⟨b.hom, congrArg ModuleCat.Hom.hom hb⟩

private theorem shift_coeff (X : ModuleCat.{u} R) (S : ShortComplex (ModuleCat.{u} R))
    (hs : S.ShortExact) (n : ℕ) (mid₀ : Subsingleton (Ext X S.X₂ n))
    (mid₁ : Subsingleton (Ext X S.X₂ (n+1))) :
    Subsingleton (Ext X S.X₃ n) ↔ Subsingleton (Ext X S.X₁ (n+1)) := by
  constructor
  · intro h
    have hz (a : Ext X S.X₁ (n+1)) : a = 0 := by
      obtain ⟨b, hb⟩ := Ext.covariant_sequence_exact₁ X hs a (Subsingleton.eq_zero _) rfl
      simpa [Subsingleton.eq_zero b] using hb.symm
    exact ⟨fun a b => (hz a).trans (hz b).symm⟩
  · intro h
    have hz (a : Ext X S.X₃ n) : a = 0 := by
      obtain ⟨b, hb⟩ := Ext.covariant_sequence_exact₃ X hs a rfl (Subsingleton.eq_zero _)
      simpa [Subsingleton.eq_zero b] using hb.symm
    exact ⟨fun a b => (hz a).trans (hz b).symm⟩

private abbrev StalkProd [IsLocalRing R] (K : ModuleCat.{u} R) :=
  ModuleCat.of R ((p : Punctured R) → LocalizedModule p.1.asIdeal.primeCompl K)

private def OnPuncture [IsLocalRing R] (X : ModuleCat.{u} R) :=
  ∀ p : Punctured R, Module.Projective (Localization.AtPrime p.1.asIdeal)
    (LocalizedModule p.1.asIdeal.primeCompl X)

private theorem ext_stalk_prod [IsNoetherianRing R] [IsLocalRing R] (K X : ModuleCat.{u} R)
    [Module.Finite R X] (hx : OnPuncture X) (n : ℕ) : Subsingleton (Ext X (StalkProd K) (n+1)) :=
  ext_into_local_product (fun p : Punctured R => p.1.asIdeal.primeCompl)
    (fun p => ModuleCat.of R (LocalizedModule p.1.asIdeal.primeCompl K))
    (fun p => IsLocalizedModule.map_units (LocalizedModule.mkLinearMap p.1.asIdeal.primeCompl K))
    X hx n

private theorem residue_ext_stalk_prod [IsNoetherianRing R] [IsLocalRing R] (K : ModuleCat.{u} R)
    (n : ℕ) : Subsingleton (Ext (ModuleCat.of R (ResidueField R)) (StalkProd K) n) := by
  let k := ModuleCat.of R (ResidueField R)
  have ann (p : Punctured R) : ∃ s : p.1.asIdeal.primeCompl, ∀ x : k, s.val • x = 0 := by
    have le := IsLocalRing.le_maximalIdeal p.1.isPrime.ne_top
    obtain ⟨s, hm, hp⟩ := SetLike.not_le_iff_exists.mp (lt_of_le_of_ne le p.2).not_ge
    refine ⟨⟨s, hp⟩, fun x => ?_⟩
    change residue R s * x = 0
    rw [(residue_eq_zero_iff _).mpr hm, zero_mul]
  cases n with
  | zero =>
    have hz (a : k →ₗ[R] StalkProd K) : a = 0 := by
      ext x p
      obtain ⟨s, hs⟩ := ann p
      apply IsLocalizedModule.smul_injective (LocalizedModule.mkLinearMap p.1.asIdeal.primeCompl K) s
      change (s.val • a x) p = s.val • (0 : LocalizedModule p.1.asIdeal.primeCompl K)
      rw [← a.map_smul, hs, map_zero, smul_zero]
      rfl
    have : Subsingleton (k →ₗ[R] StalkProd K) := ⟨fun a b => (hz a).trans (hz b).symm⟩
    exact (Ext.addEquiv₀.trans (ModuleCat.homAddEquiv (M := k) (N := StalkProd K))).subsingleton
  | succ n =>
    apply ext_stalk_prod K k _ n
    intro p
    obtain ⟨s, hs⟩ := ann p
    have : Subsingleton (LocalizedModule p.1.asIdeal.primeCompl k) :=
      LocalizedModule.subsingleton_iff.mpr fun x => ⟨s.val, s.2, hs x⟩
    infer_instance

private theorem ext_hom_stalk_prod [IsLocalRing R] [IsNoetherianRing R] (W X K : ModuleCat.{u} R)
    [Module.Finite R W] (hw : OnPuncture W) (n : ℕ) :
    Subsingleton (Ext W (HomObj X (StalkProd K)) (n+1)) := by
  let L (p : Punctured R) := LocalizedModule p.1.asIdeal.primeCompl K
  let Y (p : Punctured R) := ModuleCat.of R (X →ₗ[R] L p)
  have units (p : Punctured R) (s : p.1.asIdeal.primeCompl) :
      IsUnit (algebraMap R (Module.End R (Y p)) s) := by
    have u := IsLocalizedModule.map_units (LocalizedModule.mkLinearMap p.1.asIdeal.primeCompl K) s
    apply (Module.End.isUnit_iff _).mpr
    constructor
    · intro f g eq
      ext x
      exact ((Module.End.isUnit_iff _).mp u).1 (LinearMap.congr_fun eq x)
    · intro f
      refine ⟨u.unit⁻¹.val.comp f, ?_⟩
      ext x
      exact Module.End.isUnit_apply_inv_apply_of_isUnit u (f x)
  have hprod := ext_into_local_product (fun p : Punctured R => p.1.asIdeal.primeCompl) Y units W hw n
  let e : ((p : Punctured R) → X →ₗ[R] L p) ≃ₗ[R] (X →ₗ[R] StalkProd K) :=
    LinearEquiv.linearMapPi R
  let ei : ModuleCat.of R ((p : Punctured R) → Y p) ≅ HomObj X (StalkProd K) := e.toModuleIso
  exact ((Abelian.extFunctorObj W (n+1)).mapIso ei).addCommGroupIsoToAddEquiv.subsingleton_congr.mp hprod

/-- Shift a nonzero residue-field extension down to a socle element, simultaneously
shifting the extension with Hom coefficients down to degree one. -/
private theorem test_module [IsLocalRing R] [IsNoetherianRing R]
    (X W : ModuleCat.{u} R) [Module.Finite R X] [Module.Finite R W]
    (xf : OnPuncture X) (wf : OnPuncture W) (t : ℕ) (K : ModuleCat.{u} R)
    (ht : ¬ Subsingleton (Ext (ModuleCat.of R (ResidueField R)) K t))
    (lo : ∀ i < t, Subsingleton (Ext (ModuleCat.of R (ResidueField R)) K i))
    (hx : ∀ i < t, Subsingleton (Ext X K (i+1)))
    (hw : Subsingleton (Ext W (HomObj X K) (t+1))) :
    ∃ Z : ModuleCat.{u} R, ¬ Subsingleton (Ext (ModuleCat.of R (ResidueField R)) Z 0) ∧
      Subsingleton (Ext W (HomObj X Z) 1) := by
  let k := ModuleCat.of R (ResidueField R)
  induction t generalizing K with
  | zero => exact ⟨K, ht, hw⟩
  | succ t ih =>
    let d := diagonal K
    let B := StalkProd K
    let K' := ModuleCat.of R (B ⧸ LinearMap.range d)
    let ex := LinearMap.exact_map_mkQ_range d
    let S := ModuleCat.shortComplexOfCompEqZero d (LinearMap.range d).mkQ ex.linearMap_comp_eq_zero
    have hs := ModuleCat.shortComplex_shortExact S ex (diagonal_injective K (lo 0 (by omega)))
      (LinearMap.range d).mkQ_surjective
    have step (i : ℕ) : Subsingleton (Ext k K' i) ↔ Subsingleton (Ext k K (i+1)) :=
      shift_coeff k S hs i (residue_ext_stalk_prod K i) (residue_ext_stalk_prod K (i+1))
    apply ih K' (mt (step t).mp ht) (fun i hi => (step i).mpr (lo (i+1) (by omega)))
    · intro i hi
      exact (shift_coeff X S hs (i+1) (ext_stalk_prod K X xf i) (ext_stalk_prod K X xf (i+1))).mpr
        (hx (i+1) (by omega))
    · obtain ⟨T, hT, h₁, h₂, h₃⟩ := hom_short_exact X S hs (hx 0 (by omega))
      have s := shift_coeff W T hT (t+1)
      rw [h₁, h₂, h₃] at s
      exact (s (ext_hom_stalk_prod W X K wf t) (ext_hom_stalk_prod W X K wf (t+1))).mpr hw

open scoped TensorProduct in
private theorem minimal_cover [IsLocalRing R] (M : ModuleCat.{u} R) [Module.Finite R M] :
    ∃ (I : Type u) (_ : Fintype I) (f : (I → R) →ₗ[R] M), Function.Surjective f ∧
      ∀ c ∈ LinearMap.ker f, ∀ i, c i ∈ maximalIdeal R := by
  classical
  have : Module.Free (ResidueField R) ((ResidueField R) ⊗[R] M) :=
    Module.Free.of_divisionRing _ _
  let I := Module.Free.ChooseBasisIndex (ResidueField R) ((ResidueField R) ⊗[R] M)
  let : Fintype I := Module.Free.ChooseBasisIndex.fintype (ResidueField R) ((ResidueField R) ⊗[R] M)
  let b := Module.Free.chooseBasis (ResidueField R) ((ResidueField R) ⊗[R] M)
  let g := TensorProduct.mk R (ResidueField R) M 1
  choose v hv using fun i : I => TensorProduct.mk_surjective R M (ResidueField R) Ideal.Quotient.mk_surjective (b i)
  refine ⟨I, inferInstance, Fintype.linearCombination R v, ?_, ?_⟩
  · rw [← LinearMap.range_eq_top, Fintype.range_linearCombination]
    exact span_eq_top_of_tmul_eq_basis v b hv
  · intro c hc i
    have eq := congrArg g (LinearMap.mem_ker.mp hc)
    simp only [Fintype.linearCombination_apply, map_sum, map_smul, map_zero] at eq
    apply (residue_eq_zero_iff _).mp
    apply Fintype.linearIndependent_iff.mp b.linearIndependent (fun j => residue R (c j)) _ i
    simpa only [← IsLocalRing.ResidueField.algebraMap_eq, algebraMap_smul,
      ← hv] using eq

private abbrev DualObj (M : ModuleCat.{u} R) := ModuleCat.of R (Module.Dual R M)

private theorem dual_kernel_exact {P M : ModuleCat.{u} R} (f : P →ₗ[R] M)
    (hf : Function.Surjective f) (h : Subsingleton (Ext M (ModuleCat.of R R) 1)) :
    Function.Surjective (LinearMap.ker f).subtype.dualMap := by
  intro a
  obtain ⟨b, hb⟩ := extends_of_ext_one f.shortComplexKer (LinearMap.shortExact_shortComplexKer hf)
    (ModuleCat.of R R) h (ModuleCat.ofHom a)
  exact ⟨b.hom, congrArg ModuleCat.Hom.hom hb⟩

private theorem eval_kernel_injective {P M : ModuleCat.{u} R} [Module.IsReflexive R P]
    (f : P →ₗ[R] M) : Function.Injective (Module.Dual.eval R (LinearMap.ker f)) := by
  intro a b eq
  apply Subtype.ext
  apply (Module.bijective_dual_eval R P).1
  ext l
  exact LinearMap.congr_fun eq ((LinearMap.ker f).subtype.dualMap l)

private theorem reflexive_kernel {P M : ModuleCat.{u} R} [Module.IsReflexive R P]
    (f : P →ₗ[R] M) (hf : Function.Surjective f) (h : Subsingleton (Ext M (ModuleCat.of R R) 1))
    (hin : Function.Injective (Module.Dual.eval R M)) : Module.IsReflexive R (LinearMap.ker f) := by
  refine ⟨eval_kernel_injective f, ?_⟩
  intro k
  let i := (LinearMap.ker f).subtype
  obtain ⟨p, eq⟩ := (Module.bijective_dual_eval R P).2 (i.dualMap.dualMap k)
  have fp : f p = 0 := by
    apply hin
    ext l
    have e := LinearMap.congr_fun eq (f.dualMap l)
    have zero : i.dualMap (f.dualMap l) = 0 := by
      ext x
      change l (f x.val) = 0
      rw [x.property, map_zero]
    change l (f p) = k (i.dualMap (f.dualMap l)) at e
    change l (f p) = l 0
    rw [map_zero]
    simpa only [zero, map_zero] using e
  refine ⟨⟨p, fp⟩, ?_⟩
  ext l
  obtain ⟨b, rfl⟩ := dual_kernel_exact f hf h l
  exact LinearMap.congr_fun eq b

private theorem dual_ext_kernel {P M : ModuleCat.{u} R} [Module.Free R P] [Module.Finite R P]
    [Module.IsReflexive R M] (f : P →ₗ[R] M) (hf : Function.Surjective f)
    (h : Subsingleton (Ext M (ModuleCat.of R R) 1)) (t : ℕ)
    (hd : ∀ j < t, Subsingleton (Ext (DualObj M) (ModuleCat.of R R) (j+1))) :
    ∀ j < t+1, Subsingleton (Ext (ModuleCat.of R (Module.Dual R (LinearMap.ker f)))
      (ModuleCat.of R R) (j+1)) := by
  let i := (LinearMap.ker f).subtype
  have ex : Function.Exact f.dualMap i.dualMap :=
    LinearMap.exact_lcomp_of_exact_of_surjective R f.exact_subtype_ker_map hf
  let S := ModuleCat.shortComplexOfCompEqZero f.dualMap i.dualMap ex.linearMap_comp_eq_zero
  have hs := ModuleCat.shortComplex_shortExact S ex (LinearMap.dualMap_injective_of_surjective hf)
    (dual_kernel_exact f hf h)
  intro j hj
  cases j with
  | zero =>
    apply ext_one_of_extends S hs
    intro a
    obtain ⟨m, em⟩ := (Module.bijective_dual_eval R M).2 a.hom
    obtain ⟨p, hp⟩ := hf m
    refine ⟨ModuleCat.ofHom (Module.Dual.eval R P p), ?_⟩
    apply ModuleCat.hom_ext
    ext y
    exact (congrArg y hp).trans (LinearMap.congr_fun em y)
  | succ j => exact shift_up S hs _ j (hd j (by omega))

private structure Vanishing [IsLocalRing R] (M : ModuleCat.{u} R) : Prop where
  ring_ext : ∀ n, Subsingleton (Ext M (ModuleCat.of R R) (n+1))
  self_ext : ∀ n, Subsingleton (Ext M M (n+1))
  puncture : OnPuncture M

private theorem kernel_vanishing [IsLocalRing R] [IsNoetherianRing R] {P M : ModuleCat.{u} R}
    [Module.Free R P] [Module.Finite R P] (f : P →ₗ[R] M) (hf : Function.Surjective f)
    (v : Vanishing M) : Vanishing (ModuleCat.of R (LinearMap.ker f)) := by
  let S := f.shortComplexKer
  have hs := LinearMap.shortExact_shortComplexKer hf
  exact ⟨fun n => shift_down S hs _ n (v.ring_ext (n+1)),
    fun n => syzygy_self_ext S hs n (v.ring_ext (n+1)) (v.self_ext n),
    fun p => (localized_kernel_retract (P := P) (M := M) p.1.asIdeal.primeCompl f hf
      (v.puncture p)).1⟩

private theorem free_from_kernel [IsLocalRing R] [IsNoetherianRing R] {P M : ModuleCat.{u} R}
    [Module.Free R P] [Module.Finite R P] [Module.Finite R M] (f : P →ₗ[R] M)
    (hf : Function.Surjective f) (v : Vanishing M) (hk : Module.Free R (LinearMap.ker f)) :
    Module.Free R M := by
  let S := f.shortComplexKer
  have hs := LinearMap.shortExact_shortComplexKer hf
  obtain ⟨r, hr⟩ := extends_to_free_kernel S hs (v.ring_ext 0)
  let split := ShortComplex.Splitting.ofExactOfRetraction S hs.exact r hr hs.epi_g
  have : Projective M := (Retract.mk split.s S.g split.s_g).projective
  have : Module.Projective R M := ModuleCat.projective_of_module_projective M
  exact Module.free_of_flat_of_isLocalRing

private theorem high_syzygy [IsLocalRing R] [IsNoetherianRing R] (M : ModuleCat.{u} R)
    [Module.Finite R M] (v : Vanishing M) (n : ℕ) :
    ∃ W : ModuleCat.{u} R, Module.Finite R W ∧ Vanishing W ∧ Module.IsReflexive R W ∧
      (∀ j < n, Subsingleton (Ext (DualObj W) (ModuleCat.of R R) (j+1))) ∧
      (Module.Free R W → Module.Free R M) := by
  induction n with
  | zero =>
    obtain ⟨P, _, _, _, _, f, hf⟩ := Module.exists_finite_presentation R M
    let K := ModuleCat.of R (LinearMap.ker f)
    have vk := kernel_vanishing (P := ModuleCat.of R P) (M := M) f hf v
    obtain ⟨Q, _, _, _, _, g, hg⟩ := Module.exists_finite_presentation R K
    exact ⟨ModuleCat.of R (LinearMap.ker g), inferInstance,
      kernel_vanishing (P := ModuleCat.of R Q) (M := K) g hg vk,
      reflexive_kernel (P := ModuleCat.of R Q) (M := K) g hg (vk.ring_ext 0)
        (eval_kernel_injective (P := ModuleCat.of R P) (M := M) f),
      fun _ h => (Nat.not_lt_zero _ h).elim,
      fun h => free_from_kernel (P := ModuleCat.of R P) (M := M) f hf v
        (free_from_kernel (P := ModuleCat.of R Q) (M := K) g hg vk h)⟩
  | succ n ih =>
    obtain ⟨W, hfin, vw, href, hdual, descend⟩ := ih
    obtain ⟨P, _, _, _, _, f, hf⟩ := Module.exists_finite_presentation R W
    let F := ModuleCat.of R P
    exact ⟨ModuleCat.of R (LinearMap.ker f), inferInstance, kernel_vanishing (P := F) f hf vw,
      reflexive_kernel (P := F) f hf (vw.ring_ext 0) (Module.bijective_dual_eval R W).1,
      dual_ext_kernel (P := F) f hf (vw.ring_ext 0) n hdual,
      fun h => descend (free_from_kernel (P := F) f hf vw h)⟩

private theorem dual_on_puncture [IsLocalRing R] [IsNoetherianRing R] (X : ModuleCat.{u} R)
    [Module.Finite R X] (hx : OnPuncture X) : OnPuncture (DualObj X) := by
  intro p
  have : Module.Projective (Localization.AtPrime p.1.asIdeal)
      (LocalizedModule p.1.asIdeal.primeCompl X) := hx p
  have : Module.Flat (Localization.AtPrime p.1.asIdeal) (LocalizedModule p.1.asIdeal.primeCompl X) :=
    Module.Flat.of_projective
  have : Module.Free (Localization.AtPrime p.1.asIdeal) (LocalizedModule p.1.asIdeal.primeCompl X) :=
    Module.free_of_flat_of_isLocalRing
  have : Module.FinitePresentation R X := Module.finitePresentation_of_finite R X
  let A := Localization.AtPrime p.1.asIdeal
  let j := IsLocalizedModule.mapExtendScalars p.1.asIdeal.primeCompl
    (LocalizedModule.mkLinearMap p.1.asIdeal.primeCompl X) (Algebra.linearMap R A) A
  have mem : p.1 ∈ Module.freeLocus R (Module.Dual R X) :=
    (Module.mem_freeLocus_of_isLocalization p.1 A _ j).mpr inferInstance
  exact @Module.Projective.of_free (Localization.AtPrime p.1.asIdeal) _
    (LocalizedModule p.1.asIdeal.primeCompl (DualObj X)) _ _ mem

private def matrixAction {I J : Type u} [Fintype I] (D : I → J → R) (K : ModuleCat.{u} R) :
    (I → K) →ₗ[R] (J → K) :=
  LinearMap.pi fun j => ∑ i, D i j • LinearMap.proj i

private theorem matrixAction_apply {I J : Type u} [Fintype I] (D : I → J → R)
    (K : ModuleCat.{u} R) (v : I → K) (j : J) : matrixAction D K v j = ∑ i, D i j • v i := by
  simp [matrixAction, LinearMap.sum_apply]

private theorem matrixAction_single {I J : Type u} [Fintype I] [DecidableEq I] (D : I → J → R)
    (i : I) (j : J) : matrixAction D (ModuleCat.of R R) (Pi.single i 1) j = D i j := by
  rw [matrixAction_apply, Finset.sum_eq_single i]
  · simp only [Pi.single_eq_same, smul_eq_mul, mul_one]
  · intro l _ h
    rw [Pi.single_eq_of_ne h, smul_zero]
  · simp

private noncomputable def homMatrixKernel {I J : Type u} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (D : I → J → R) (X K : ModuleCat.{u} R)
    (q : (I → R) →ₗ[R] X) (hq : Function.Surjective q)
    (ex : Function.Exact (matrixAction (fun j i => D i j) (ModuleCat.of R R)) q) :
    (X →ₗ[R] K) ≃ₗ[R] LinearMap.ker (matrixAction D K) := by
  let a := matrixAction (fun j i => D i j) (ModuleCat.of R R)
  let e := LinearEquiv.piRing R K I R
  let f := e.toLinearMap.comp (q.lcomp R K)
  have inj : Function.Injective f := by
    intro h h' eq
    have eq' : q.lcomp R K h = q.lcomp R K h' := e.injective eq
    ext x
    obtain ⟨v, rfl⟩ := hq x
    exact LinearMap.congr_fun eq' v
  have eqr : LinearMap.range f = LinearMap.ker (matrixAction D K) := by
    ext v
    have ev (j : J) : e.symm v (a (Pi.single j 1)) = matrixAction D K v j := by
      rw [matrixAction_apply]
      change (LinearEquiv.piRing R K I R).symm v _ = _
      rw [LinearEquiv.piRing_symm_apply]
      exact Finset.sum_congr rfl fun i _ =>
        congrArg (fun r : R => r • v i) (matrixAction_single (fun l m => D m l) j i)
    have he : (a.lcomp R K) (e.symm v) = 0 ↔ matrixAction D K v = 0 := by
      constructor
      · intro h
        ext j
        have e' := LinearMap.congr_fun h (Pi.single j 1)
        change e.symm v (a (Pi.single j 1)) = 0 at e'
        exact (ev j).symm.trans e'
      · intro h
        apply LinearMap.pi_ext
        intro j x
        have ej : a (Pi.single j x) = x • a (Pi.single j 1) := by
          rw [← map_smul]
          congr 1
          ext l
          by_cases eh : l = j
          · subst l
            simp
          · simp [Pi.single_eq_of_ne eh]
        change e.symm v (a (Pi.single j x)) = 0
        rw [ej, map_smul]
        have zero : e.symm v (a (Pi.single j 1)) = 0 := by
          exact (ev j).trans (congrFun h j)
        rw [zero, smul_zero]
    rw [LinearMap.mem_ker, ← he, LinearMap.exact_lcomp_of_exact_of_surjective K ex hq (e.symm v)]
    constructor
    · rintro ⟨l, rfl⟩
      exact ⟨l, (e.symm_apply_apply _).symm⟩
    · rintro ⟨l, eq⟩
      exact ⟨l, (e.eq_symm_apply).mp eq⟩
  exact (LinearEquiv.ofInjective f inj).trans (LinearEquiv.ofEq _ _ eqr)

/-- The dual of a second syzygy has the transposed presentation matrix. -/
private theorem transposePresentation {I J : Type u} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (W : ModuleCat.{u} R)
    (f : (J → R) →ₗ[R] W) (hf : Function.Surjective f)
    (g : (I → R) →ₗ[R] LinearMap.ker f) (hg : Function.Surjective g)
    (hW : Subsingleton (Ext W (ModuleCat.of R R) 1))
    (hK : Subsingleton (Ext (ModuleCat.of R (LinearMap.ker f)) (ModuleCat.of R R) 1)) :
    let D (i : I) (j : J) := (g (Pi.single i 1)).val j
    ∃ q : (I → R) →ₗ[R] Module.Dual R (LinearMap.ker g), Function.Surjective q ∧
      Function.Exact (matrixAction (fun j i => D i j) (ModuleCat.of R R)) q := by
  let D (i : I) (j : J) := (g (Pi.single i 1)).val j
  let e := LinearEquiv.piRing R R I R
  let e' := LinearEquiv.piRing R R J R
  let i := (LinearMap.ker f).subtype
  let q := (LinearMap.ker g).subtype.dualMap.comp e.symm.toLinearMap
  have sur := dual_kernel_exact (P := ModuleCat.of R (I → R)) (M := ModuleCat.of R (LinearMap.ker f)) g hg hK
  refine ⟨q, sur.comp e.symm.surjective, ?_⟩
  let ex := LinearMap.exact_lcomp_of_exact_of_surjective R g.exact_subtype_ker_map hg
  have diag (l : J → R) : matrixAction (fun j i => D i j) (ModuleCat.of R R) l =
      e (g.dualMap (i.dualMap (e'.symm l))) := by
    ext m
    simp only [matrixAction_apply, e, e', LinearEquiv.piRing_apply, LinearMap.dualMap_apply,
      LinearEquiv.piRing_symm_apply]
    rfl
  intro v
  change (LinearMap.ker g).subtype.dualMap (e.symm v) = 0 ↔ _
  rw [show (LinearMap.ker g).subtype.dualMap = (LinearMap.ker g).subtype.lcomp R R from rfl, ex]
  constructor
  · rintro ⟨l, hl⟩
    obtain ⟨l', rfl⟩ := dual_kernel_exact (P := ModuleCat.of R (J → R)) (M := W) f hf hW l
    refine ⟨e' l', ?_⟩
    rw [diag, e'.symm_apply_apply]
    exact (e.eq_symm_apply).mp hl
  · rintro ⟨l, rfl⟩
    refine ⟨i.dualMap (e'.symm l), ?_⟩
    rw [diag, e.symm_apply_apply]
    rfl

/-- A nonzero socle element detects a nonsplit extension at a minimal relation
matrix. The last equality in the proof takes the trace in both orders. -/
private theorem matrix_obstruction [IsLocalRing R] {I J : Type u}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] (i₀ : I)
    (D : I → J → R) (K : ModuleCat.{u} R) (z : K) (hn : z ≠ 0)
    (hsoc : ∀ r ∈ maximalIdeal R, r • z = 0)
    (hD : ∀ i j, D i j ∈ maximalIdeal R)
    (hmin : ∀ v ∈ LinearMap.ker (matrixAction D (ModuleCat.of R R)), ∀ i, v i ∈ maximalIdeal R) :
    ¬ Subsingleton (Ext
      (ModuleCat.of R ((J → R) ⧸ LinearMap.range (matrixAction D (ModuleCat.of R R))))
      (ModuleCat.of R (LinearMap.ker (matrixAction D K))) 1) := by
  intro h
  let d := matrixAction D (ModuleCat.of R R)
  let T := LinearMap.ker (matrixAction D K)
  let z₀ : T := ⟨Pi.single i₀ z, by
    ext j
    change matrixAction D K _ j = 0
    rw [matrixAction_apply, Finset.sum_eq_single i₀]
    · rw [Pi.single_eq_same]
      exact hsoc _ (hD i₀ j)
    · intro i _ hi
      rw [Pi.single_eq_of_ne hi, smul_zero]
    · exact fun hn => (hn (Finset.mem_univ _)).elim⟩
  let φ := (LinearMap.toSpanSingleton R T z₀).comp (LinearMap.proj i₀ : (I → R) →ₗ[R] R)
  have vanish : LinearMap.ker d ≤ LinearMap.ker φ := by
    intro x hx
    apply Subtype.ext
    ext i
    change x i₀ • (Pi.single i₀ z : I → K) i = 0
    by_cases e : i = i₀
    · subst i
      rw [Pi.single_eq_same]
      exact hsoc _ (hmin x hx i₀)
    · rw [Pi.single_eq_of_ne e, smul_zero]
  let φ' := ((LinearMap.ker d).liftQ φ vanish).comp d.quotKerEquivRange.symm.toLinearMap
  let V := LinearMap.range d
  let S := ModuleCat.shortComplexOfCompEqZero V.subtype V.mkQ (LinearMap.exact_subtype_mkQ V).linearMap_comp_eq_zero
  have hS := ModuleCat.shortComplex_shortExact S (LinearMap.exact_subtype_mkQ V)
    V.subtype_injective V.mkQ_surjective
  obtain ⟨b, hb⟩ := extends_of_ext_one S hS (ModuleCat.of R T) h (ModuleCat.ofHom φ')
  let eI (i : I) : I → R := fun j => if i = j then 1 else 0
  let eJ (i : J) : J → R := fun j => if i = j then 1 else 0
  have de (i : I) (j : J) : d (eI i) j = D i j := by
    simp [d, matrixAction_apply, eI, smul_eq_mul, mul_ite]
  have ev (i : I) : b (d (eI i)) = φ (eI i) := by
    have hh := congrArg (fun f : S.X₁ ⟶ ModuleCat.of R T => f (d.rangeRestrict (eI i))) hb
    change b (d (eI i)) = (LinearMap.ker d).liftQ φ vanish
      (d.quotKerEquivRange.symm ⟨d (eI i), _⟩) at hh
    rwa [LinearMap.quotKerEquivRange_symm_apply_image] at hh
  have row (i : I) : (∑ j, D i j • (b (eJ j)).1 i) = if i = i₀ then z else 0 := by
    have col := LinearMap.pi_apply_eq_sum_univ b.hom (d (eI i))
    have sumEq := congrArg (fun v : T => v.1 i) col
    simp only [de, Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul,
      Pi.smul_apply] at sumEq
    rw [← sumEq, ev]
    change (if i = i₀ then (1 : R) else 0) • (Pi.single i₀ z : I → K) i = _
    by_cases hi : i = i₀
    · subst i
      rw [if_pos rfl, one_smul, Pi.single_eq_same, if_pos rfl]
    · rw [if_neg hi, zero_smul, if_neg hi]
  have col (j : J) : ∑ i, D i j • (b (eJ j)).1 i = 0 := by
    simpa only [matrixAction_apply, Pi.zero_apply] using congrFun (b (eJ j)).2 j
  apply hn
  calc
    z = ∑ i, (if i = i₀ then z else 0) := by simp
    _ = ∑ i, ∑ j, D i j • (b (eJ j)).1 i := Finset.sum_congr rfl fun i _ => (row i).symm
    _ = ∑ j, ∑ i, D i j • (b (eJ j)).1 i := Finset.sum_comm
    _ = 0 := by simp [col]

open scoped Pointwise

open RingTheory.Sequence in
theorem exists_first_residue_ext [IsNoetherianRing R] [IsLocalRing R]
    (h₀ : Subsingleton (Ext (ModuleCat.of R (ResidueField R)) (ModuleCat.of R R) 0))
    (h₁ : Subsingleton (Ext (ModuleCat.of R (ResidueField R)) (ModuleCat.of R R) 1)) :
    ∃ t : ℕ, 2 ≤ t ∧ ¬ Subsingleton (Ext (ModuleCat.of R (ResidueField R)) (ModuleCat.of R R) t) ∧
      ∀ i < t, Subsingleton (Ext (ModuleCat.of R (ResidueField R)) (ModuleCat.of R R) i) := by
  classical
  let k := ModuleCat.of R (ResidueField R)
  let A := ModuleCat.of R R
  let m := maximalIdeal R
  have sm : m • (⊤ : Submodule R R) < ⊤ := by simpa [m] using (maximalIdeal.isMaximal R).lt_top
  have supp : Module.support R k = PrimeSpectrum.zeroLocus m := by
    change Module.support R (R ⧸ m) = _
    rw [Module.support_eq_zeroLocus, Ideal.annihilator_quotient]
  have ex : ∃ i, ¬ Subsingleton (Ext k A i) := by
    by_contra! hz
    let d := m.spanFinrank
    obtain ⟨rs, len, _, reg⟩ := ModuleCat.exists_isRegular_of_exists_subsingleton_ext m (d+1)
      A sm k supp (fun i _ => hz i)
    have proper : Ideal.ofList rs ≠ ⊤ := by
      have h := reg.2
      simpa [A] using Ne.symm h
    have : Nontrivial (R ⧸ Ideal.ofList rs) := Ideal.Quotient.nontrivial_iff.mpr proper
    have hdim := ringKrullDim_add_length_eq_ringKrullDim_of_isRegular rs reg
    have lo : (d+1 : ℕ) ≤ ringKrullDim R := by
      rw [← hdim, len]
      simpa only [zero_add] using add_le_add_left
        (ringKrullDim_nonneg_of_nontrivial (R := R ⧸ Ideal.ofList rs)) (↑(d + 1 : ℕ))
    have e : ((d+1 : ℕ) : WithBot ℕ∞) ≤ d := lo.trans (ringKrullDim_le_spanFinrank_maximalIdeal R)
    exact (Nat.not_succ_le_self d) (by exact_mod_cast e)
  change ∃ t, 2 ≤ t ∧ ¬ Subsingleton (Ext k A t) ∧ ∀ i < t, Subsingleton (Ext k A i)
  refine ⟨Nat.find ex, ?_, Nat.find_spec ex, fun i hi => not_not.mp (Nat.find_min ex hi)⟩
  apply Nat.le_of_not_lt
  intro small
  change Nat.find ex < 2 at small
  rcases (show Nat.find ex = 0 ∨ Nat.find ex = 1 by omega) with e | e
  · exact Nat.find_spec ex (e ▸ h₀)
  · exact Nat.find_spec ex (e ▸ h₁)

private theorem transport_ext {X X' Y Y' : ModuleCat.{u} R} (e : X ≅ X') (f : Y ≅ Y') (n : ℕ)
    (h : Subsingleton (Ext X Y n)) : Subsingleton (Ext X' Y' n) := by
  let a := ((Abelian.extFunctor n).mapIso e.symm.op).app Y
  let b := (Abelian.extFunctorObj X' n).mapIso f
  exact (a.trans b).addCommGroupIsoToAddEquiv.subsingleton_congr.mp h

private theorem socle_element [IsLocalRing R] (Z : ModuleCat.{u} R)
    (hn : ¬ Subsingleton (Ext (ModuleCat.of R (ResidueField R)) Z 0)) :
    ∃ z : Z, z ≠ 0 ∧ ∀ r ∈ maximalIdeal R, r • z = 0 := by
  let k := ModuleCat.of R (ResidueField R)
  have nh : ¬ Subsingleton (k →ₗ[R] Z) := fun h =>
    hn ((Ext.addEquiv₀.trans (ModuleCat.homAddEquiv (M := k) (N := Z))).subsingleton_congr.mpr h)
  obtain ⟨a, ha⟩ : ∃ a : k →ₗ[R] Z, a ≠ 0 := by
    by_contra! h
    exact nh ⟨fun x y => (h x).trans (h y).symm⟩
  obtain ⟨x, hx⟩ : ∃ x : k, a x ≠ 0 := by
    by_contra! h
    exact ha (LinearMap.ext h)
  refine ⟨a x, hx, fun r hr => ?_⟩
  rw [← a.map_smul]
  change a (residue R r * x) = 0
  rw [(residue_eq_zero_iff _).mpr hr, zero_mul, map_zero]

private theorem punctured_free [IsNoetherianRing R] [IsLocalRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M]
    (h₀ : Subsingleton (Ext (ModuleCat.of R (ResidueField R)) (ModuleCat.of R R) 0))
    (h₁ : Subsingleton (Ext (ModuleCat.of R (ResidueField R)) (ModuleCat.of R R) 1))
    (v : Vanishing M) : Module.Free R M := by
  classical
  obtain ⟨t, ht, nonzero, low⟩ := exists_first_residue_ext h₀ h₁
  obtain ⟨n, rfl⟩ : ∃ n, t = n+2 := ⟨t-2, by omega⟩
  obtain ⟨W, wfin, vw, wref, wd, descend⟩ := high_syzygy M v (n+2)
  apply descend
  obtain ⟨J, fj, f, hf, fmin⟩ := minimal_cover W
  let P := ModuleCat.of R (J → R)
  let K := ModuleCat.of R (LinearMap.ker f)
  have vk := kernel_vanishing (P := P) (M := W) f hf vw
  obtain ⟨I, fi, g, hg, gmin⟩ := minimal_cover K
  let Q := ModuleCat.of R (I → R)
  let Y := ModuleCat.of R (LinearMap.ker g)
  by_cases empty : IsEmpty I
  · have : Subsingleton K := hg.subsingleton
    exact free_from_kernel (P := P) (M := W) f hf vw (inferInstanceAs (Module.Free R K))
  obtain ⟨i₀⟩ := not_isEmpty_iff.mp empty
  have kr : Module.IsReflexive R K :=
    reflexive_kernel (P := P) (M := W) f hf (vw.ring_ext 0) (Module.bijective_dual_eval R W).1
  have yr : Module.IsReflexive R Y :=
    reflexive_kernel (P := Q) (M := K) g hg (vk.ring_ext 0) (Module.bijective_dual_eval R K).1
  have kd := dual_ext_kernel (P := P) (M := W) f hf (vw.ring_ext 0) _ wd
  have yd := dual_ext_kernel (P := Q) (M := K) g hg (vk.ring_ext 0) _ kd
  let X := DualObj Y
  have : Module.Finite R X := Module.Finite.of_surjective (LinearMap.ker g).subtype.dualMap
    (dual_kernel_exact (P := Q) (M := K) g hg (vk.ring_ext 0))
  have vy := kernel_vanishing (P := Q) (M := K) g hg vk
  have xf := dual_on_puncture Y vy.puncture
  have fr (j : ℕ) := ext_finite_free W P (j+1) (vw.ring_ext j)
  have gr (j : ℕ) := ext_finite_free W Q (j+1) (vw.ring_ext j)
  have sk := (shift_coeff W f.shortComplexKer (LinearMap.shortExact_shortComplexKer hf)
    (n+1) (fr n) (fr (n+1))).mp (vw.self_ext n)
  have sy := (shift_coeff W g.shortComplexKer (LinearMap.shortExact_shortComplexKer hg)
    (n+2) (gr (n+1)) (gr (n+2))).mp sk
  let ev : Y ≅ HomObj X (ModuleCat.of R R) := (Module.evalEquiv R Y).toModuleIso
  obtain ⟨Z, hz, he⟩ := test_module X W xf vw.puncture (n+2) (ModuleCat.of R R) nonzero low
    (fun j hj => yd j (by omega)) (transport_ext (Iso.refl W) ev _ sy)
  obtain ⟨z, hn, hkill⟩ := socle_element Z hz
  let D (i : I) (j : J) := (g (Pi.single i 1)).val j
  let d := matrixAction D (ModuleCat.of R R)
  have de : d = f.ker.subtype.comp g := by
    apply LinearMap.pi_ext
    intro i r
    have eq : Pi.single i r = r • (Pi.single i 1 : I → R) := by
      ext l
      by_cases hi : l = i <;> simp [hi]
    rw [eq, map_smul, map_smul]
    congr 1
    ext j
    exact matrixAction_single D i j
  have ex : Function.Exact d f := by
    rw [de, LinearMap.exact_iff, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hg),
      Submodule.range_subtype]
  let ew : ModuleCat.of R ((J → R) ⧸ LinearMap.range d) ≅ W :=
    (ex.linearEquivOfSurjective hf).toModuleIso
  obtain ⟨q, hq, hex⟩ := transposePresentation W f hf g hg (vw.ring_ext 0) (vk.ring_ext 0)
  let eqZ : HomObj X Z ≅ ModuleCat.of R (LinearMap.ker (matrixAction D Z)) :=
    (homMatrixKernel D X Z q hq hex).toModuleIso
  have hmin (c : I → R) (hc : c ∈ LinearMap.ker d) : ∀ i, c i ∈ maximalIdeal R := by
    apply gmin c
    apply Subtype.ext
    exact (congrArg (fun l : (I → R) →ₗ[R] (J → R) => l c) de.symm).trans hc
  exact (matrix_obstruction i₀ D Z z hn hkill
    (fun i j => fmin _ (g (Pi.single i 1)).property j) hmin
    (transport_ext ew.symm eqZ 1 he)).elim

/-- The depth-at-least-two branch of the commutative Auslander–Reiten reduction. -/
theorem free_of_residue_ext_vanishing [IsNoetherianRing R] [IsLocalRing R]
    (h₀ : Subsingleton (Ext (ModuleCat.of R (ResidueField R)) (ModuleCat.of R R) 0))
    (h₁ : Subsingleton (Ext (ModuleCat.of R (ResidueField R)) (ModuleCat.of R R) 1))
    (N : ModuleCat.{u} R) [Module.Finite R N]
    (puncture : ∀ q : PrimeSpectrum R, q.asIdeal ≠ maximalIdeal R → q ∈ Module.freeLocus R N)
    (er : ∀ n : ℕ, Subsingleton (Ext N (ModuleCat.of R R) (n+1)))
    (em : ∀ n : ℕ, Subsingleton (Ext N N (n+1))) : Module.Free R N := by
  apply punctured_free N h₀ h₁
  refine ⟨er, em, fun q => ?_⟩
  exact @Module.Projective.of_free (Localization.AtPrime q.1.asIdeal) _
    (LocalizedModule q.1.asIdeal.primeCompl N) _ _ (puncture q.1 q.2)

end CommutativeARC

end

section
namespace AuslanderReitenSyzygy

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

universe u

/-- The open commutative Auslander–Reiten conjecture, stated for a fixed pair `R`, `M`.
The general conjecture asserts this proposition for every such pair.
Source: `AuslanderReiten.auslander_reiten.variants.commutative` in
`FormalConjectures.Paper.AuslanderReiten`. -/
def CommutativeAuslanderReiten (R : Type u) [CommRing R] [IsNoetherianRing R]
    (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] : Prop :=
  (∀ i > 0, Subsingleton (Ext (ModuleCat.of R M) (ModuleCat.of R R) i)) →
  (∀ i > 0, Subsingleton (Ext (ModuleCat.of R M) (ModuleCat.of R M) i)) →
  Module.Projective R M

/-- In a projective presentation `0 → K → P → M → 0`, the class of the
presentation in `Ext¹(M, K)` vanishes exactly when `M` is projective. -/
theorem projective_iff_extClass_eq_zero {R : Type u} [Ring R]
    {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact) [Projective S.X₂] :
    Module.Projective R S.X₃ ↔ hS.extClass = 0 := by
  constructor
  · intro h
    let : Projective S.X₃ := S.X₃.projective_of_categoryTheory_projective
    exact Ext.eq_zero_of_projective hS.extClass
  · intro h
    obtain ⟨s, hs⟩ := Ext.covariant_sequence_exact₃ S.X₃ hS (Ext.mk₀ (𝟙 S.X₃))
      (zero_add 1) (by simp [h])
    -- Exactness lifts the identity of M to a section of P → M.
    have section_id : CategoryStruct.comp (Ext.homEquiv₀ s) S.g = 𝟙 S.X₃ := by
      apply (Ext.mk₀_bijective _ _).injective
      simpa only [← Ext.mk₀_comp_mk₀, Ext.mk₀_homEquiv₀_apply] using hs
    let retract : Retract S.X₃ S.X₂ := ⟨Ext.homEquiv₀ s, S.g, section_id⟩
    let : Projective S.X₃ := retract.projective
    exact S.X₃.projective_of_module_projective

private theorem subsingleton_ext_fin_power {R : Type u} [CommRing R] (M : ModuleCat.{u} R)
    {i : ℕ} (h : Subsingleton (Ext M (ModuleCat.of R R) i)) (n : ℕ) :
    Subsingleton (Ext M (ModuleCat.of R (Fin n → R)) i) := by
  let F := fun _ : Fin n => ModuleCat.of R R
  let e := ModuleCat.biproductIsoPi F
  let : Subsingleton (Ext M (biproduct F) i) :=
    (Ext.addEquivBiproduct M (biproduct.isBilimit F) i).injective.subsingleton
  let iso := (forget AddCommGrpCat).mapIso ((extFunctorObj M i).mapIso e.symm)
  exact iso.toEquiv.subsingleton_congr.2 (inferInstanceAs (Subsingleton (Ext M (biproduct F) i)))

/-- Dimension shifting in the target along a finite free presentation.
In every positive degree, vanishing for the quotient is equivalent to vanishing
one degree higher for the kernel. -/
theorem subsingleton_ext_kernel_succ_iff {R : Type u} [CommRing R] (M N : ModuleCat.{u} R)
    (hMR : ∀ i > 0, Subsingleton (Ext M (ModuleCat.of R R) i))
    {n : ℕ} (f : (Fin n → R) →ₗ[R] N) (hf : Function.Surjective f) {i : ℕ} (hi : 0 < i) :
    Subsingleton (Ext M (ModuleCat.of R (LinearMap.ker f)) (i + 1)) ↔
      Subsingleton (Ext M N i) := by
  have hS := LinearMap.shortExact_shortComplexKer hf
  constructor
  · intro h
    let := subsingleton_ext_fin_power M (hMR i hi) n
    apply subsingleton_of_forall_eq 0
    intro x
    obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₃ M hS x rfl (Subsingleton.elim _ _)
    rw [Subsingleton.elim y 0, Ext.zero_comp]
  · intro h
    let := subsingleton_ext_fin_power M (hMR (i + 1) (Nat.zero_lt_succ i)) n
    apply subsingleton_of_forall_eq 0
    intro x
    obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₁ M hS x (Subsingleton.elim _ _) rfl
    rw [Subsingleton.elim y 0, Ext.zero_comp]

end AuslanderReitenSyzygy




namespace AuslanderReitenSyzygy

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

universe u

/-- In a projective presentation, vanishing of Ext¹ is the extension property
for maps from the kernel into the target. -/
private theorem ext_one_iff_extend {R : Type u} [Ring R] (N : ModuleCat.{u} R)
    {T : ShortComplex (ModuleCat.{u} R)} (hT : T.ShortExact) [Projective T.X₂] :
    Subsingleton (Ext T.X₃ N 1) ↔ ∀ f : T.X₁ ⟶ N, ∃ g : T.X₂ ⟶ N, CategoryStruct.comp T.f g = f := by
  constructor
  · intro h f
    obtain ⟨v, hv⟩ := Ext.contravariant_sequence_exact₁ hT N (Ext.mk₀ f) (add_zero 1)
      (Subsingleton.elim _ _)
    refine ⟨Ext.homEquiv₀ v, (Ext.mk₀_bijective _ _).injective ?_⟩
    simpa only [← Ext.mk₀_comp_mk₀, Ext.mk₀_homEquiv₀_apply] using hv
  · intro h
    apply subsingleton_of_forall_eq 0
    intro x
    obtain ⟨v, rfl⟩ := Ext.contravariant_sequence_exact₃ hT N x (Ext.eq_zero_of_projective _)
      (add_zero 1)
    obtain ⟨g, hg⟩ := h (Ext.homEquiv₀ v)
    have hv : v = (Ext.mk₀ T.f).comp (Ext.mk₀ g) (add_zero 0) := by
      rw [Ext.mk₀_comp_mk₀, hg, Ext.mk₀_homEquiv₀_apply]
    rw [hv]
    exact hT.extClass_comp_assoc _

private theorem ext_succ_iff_kernel {R : Type u} [Ring R] (N : ModuleCat.{u} R)
    {T : ShortComplex (ModuleCat.{u} R)} (hT : T.ShortExact) [Projective T.X₂] (n : ℕ) :
    Subsingleton (Ext T.X₃ N (n + 2)) ↔ Subsingleton (Ext T.X₁ N (n + 1)) := by
  constructor
  · intro h
    apply subsingleton_of_forall_eq 0
    intro x
    obtain ⟨v, rfl⟩ := Ext.contravariant_sequence_exact₁ hT N x (add_comm 1 (n + 1))
      (Subsingleton.elim _ _)
    rw [Ext.eq_zero_of_projective v, Ext.comp_zero]
  · intro h
    apply subsingleton_of_forall_eq 0
    intro x
    obtain ⟨v, rfl⟩ := Ext.contravariant_sequence_exact₃ hT N x (Ext.eq_zero_of_projective _)
      (add_comm 1 (n + 1))
    rw [Subsingleton.elim v 0, Ext.comp_zero]

end AuslanderReitenSyzygy

namespace AuslanderReitenSyzygy

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

universe u

/-- The two Auslander–Reiten vanishing conditions pass to a finite free
presentation kernel, by shifting in the source and in the target. -/
theorem ext_vanishing_for_syzygy {R : Type u} [CommRing R] (M : ModuleCat.{u} R)
    {n : ℕ} (f : (Fin n → R) →ₗ[R] M) (hf : Function.Surjective f)
    (hMR : ∀ i > 0, Subsingleton (Ext M (ModuleCat.of R R) i))
    (hMM : ∀ i > 0, Subsingleton (Ext M M i)) :
    let K := ModuleCat.of R (LinearMap.ker f)
    (∀ i > 0, Subsingleton (Ext K (ModuleCat.of R R) i)) ∧
      (∀ i > 0, Subsingleton (Ext K K i)) := by
  let K := ModuleCat.of R (LinearMap.ker f)
  have hT := LinearMap.shortExact_shortComplexKer hf
  constructor
  · intro i hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
    exact (ext_succ_iff_kernel _ hT j).1 (hMR _ (by omega))
  · intro i hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
    apply (ext_succ_iff_kernel K hT j).1
    exact (subsingleton_ext_kernel_succ_iff M M hMR f hf (Nat.zero_lt_succ j)).2
      (hMM _ (Nat.zero_lt_succ j))

/-- If the finite kernel of a finite free cover is projective, Ext¹(M,R) = 0
forces the original cover to split. -/
private theorem projective_of_projective_kernel {R : Type u} [CommRing R] (M : ModuleCat.{u} R)
    {n : ℕ} (f : (Fin n → R) →ₗ[R] M) (hf : Function.Surjective f)
    [Module.Finite R (LinearMap.ker f)] (hp : Module.Projective R (LinearMap.ker f))
    (hR : Subsingleton (Ext M (ModuleCat.of R R) 1)) : Module.Projective R M := by
  let K := ModuleCat.of R (LinearMap.ker f)
  obtain ⟨m, g, hg⟩ := Module.Finite.exists_fin' R K
  have hF := LinearMap.shortExact_shortComplexKer hf
  have hG := LinearMap.shortExact_shortComplexKer hg
  have hz := (projective_iff_extClass_eq_zero hG).1 hp
  let := subsingleton_ext_fin_power M hR m
  obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ M hG hF.extClass rfl (by rw [hz, Ext.comp_zero])
  apply (projective_iff_extClass_eq_zero hF).2
  rw [← hy, Subsingleton.elim y 0, Ext.zero_comp]

end AuslanderReitenSyzygy

namespace AuslanderReitenSyzygy

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

universe u

/-- A module over a local ring is free on its punctured spectrum if it is
free after localizing at each prime other than the maximal ideal. -/
def FreeOnPuncturedSpectrum (R : Type u) [CommRing R] [IsLocalRing R]
    (M : Type u) [AddCommGroup M] [Module R M] : Prop :=
  ∀ q : PrimeSpectrum R, q.asIdeal ≠ IsLocalRing.maximalIdeal R → q ∈ Module.freeLocus R M

/-- A finite free presentation preserves freeness of the kernel at every
prime where its cokernel is free. -/
theorem freeLocus_subset_kernel {R : Type u} [CommRing R] [IsNoetherianRing R]
    (M : ModuleCat.{u} R) {n : ℕ} (f : (Fin n → R) →ₗ[R] M) (hf : Function.Surjective f) :
    Module.freeLocus R M ⊆ Module.freeLocus R (LinearMap.ker f) := by
  intro q hq
  let S := q.asIdeal.primeCompl
  let A := Localization.AtPrime q.asIdeal
  let T := f.shortComplexKer
  let F := ModuleCat.localizedModuleFunctor S
  have hT : T.ShortExact := LinearMap.shortExact_shortComplexKer hf
  let : Module.Free (Localization S) (M.localizedModule S) :=
    (Module.mem_freeLocus_of_isLocalization q A _ (M.localizedModuleMkLinearMap S)).mp hq
  let : Module.Projective (Localization S) (M.localizedModule S) := Module.Projective.of_free
  let : Projective (T.map F).X₃ := (M.localizedModule S).projective_of_categoryTheory_projective
  let : IsLocalizedModule S (T.X₂.localizedModuleMkLinearMap S) :=
    ModuleCat.localizedModule_isLocalizedModule _ _
  let : Module.Projective A (T.X₂.localizedModule S) :=
    Module.projective_of_isLocalizedModule S (T.X₂.localizedModuleMkLinearMap S)
  let : Projective (T.map F).X₂ := (T.X₂.localizedModule S).projective_of_categoryTheory_projective
  let spl := (hT.map_of_exact F).splittingOfProjective
  let ret : Retract (T.map F).X₁ (T.map F).X₂ := ⟨(T.map F).f, spl.r, spl.f_r⟩
  let : Projective (T.map F).X₁ := ret.projective
  let : Module.Projective A (T.X₁.localizedModule S) := (T.map F).X₁.projective_of_module_projective
  let : IsLocalizedModule S (T.X₁.localizedModuleMkLinearMap S) :=
    ModuleCat.localizedModule_isLocalizedModule _ _
  let : Module.Finite A (T.X₁.localizedModule S) :=
    Module.Finite.of_isLocalizedModule S (T.X₁.localizedModuleMkLinearMap S)
  apply (Module.mem_freeLocus_of_isLocalization q A _ (T.X₁.localizedModuleMkLinearMap S)).mpr
  exact Module.free_of_flat_of_isLocalRing

end AuslanderReitenSyzygy
namespace AuslanderReitenSyzygy

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

universe u

open scoped Pointwise

private abbrev quotientScalarMap {R : Type u} [CommRing R] (x : R)
    {U V : Type u} [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
    (f : U →ₗ[R] V) :=
  (QuotSMulTop.map x f).extendScalarsOfSurjective (S := R ⧸ Ideal.span {x}) Ideal.Quotient.mk_surjective

/-- An R-linear map into a module over R/(x) factors through reduction modulo x. -/
private def quotientScalarLift {R : Type u} [CommRing R] (x : R)
    {U N : Type u} [AddCommGroup U] [Module R U] [AddCommGroup N] [Module R N]
    [Module (R ⧸ Ideal.span {x}) N] [IsScalarTower R (R ⧸ Ideal.span {x}) N]
    (g : U →ₗ[R] N) : QuotSMulTop x U →ₗ[R ⧸ Ideal.span {x}] N := by
  let A := R ⧸ Ideal.span {x}
  refine ((x • (⊤ : Submodule R U)).liftQ g ?_).extendScalarsOfSurjective
    (S := A) Ideal.Quotient.mk_surjective
  rintro v hv
  obtain ⟨w, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hv
  have hx : algebraMap R A x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  change g (x • w) = 0
  rw [g.map_smul, ← algebraMap_smul A, hx, zero_smul]

/-- Change of rings for vanishing in positive degree. The source and the
ring are regular for x, and the target is already a module over R/(x). -/
theorem subsingleton_ext_reduce_source {R : Type u} [CommRing R] [IsNoetherianRing R]
    (x : R) (hx : IsSMulRegular R x) (N : Type u) [AddCommGroup N] [Module R N]
    [Module (R ⧸ Ideal.span {x}) N] [IsScalarTower R (R ⧸ Ideal.span {x}) N]
    (M : ModuleCat.{u} R) [Module.Finite R M] (hm : IsSMulRegular M x) (n : ℕ)
    (h : Subsingleton (Ext M (ModuleCat.of R N) (n + 1))) :
    Subsingleton (Ext (ModuleCat.of (R ⧸ Ideal.span {x}) (QuotSMulTop x M))
      (ModuleCat.of (R ⧸ Ideal.span {x}) N) (n + 1)) := by
  let A := R ⧸ Ideal.span {x}
  revert M
  refine Nat.strong_induction_on n ?_
  intro n ih M _ hm h
  obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' R M
  let P := Fin k → R
  let K := LinearMap.ker f
  let i := quotientScalarMap x K.subtype
  let p := quotientScalarMap x f
  have he : Function.Exact i p := QuotSMulTop.map_exact x (LinearMap.exact_subtype_ker_map f) hf
  have hi : Function.Injective i := by
    change Function.Injective (QuotSMulTop.map x K.subtype)
    have hz := (LinearMap.exact_zero_iff_injective K K.subtype).mpr K.injective_subtype
    have hr := QuotSMulTop.map_first_exact_on_four_term_exact_of_isSMulRegular_last hz
      (LinearMap.exact_subtype_ker_map f) hm
    simpa only [map_zero, LinearMap.exact_zero_iff_injective] using hr
  let T := ModuleCat.shortComplexOfCompEqZero i p he.linearMap_comp_eq_zero
  have hT : T.ShortExact := ModuleCat.shortComplex_shortExact T he hi (QuotSMulTop.map_surjective x hf)
  let : Module.Free A (QuotSMulTop x P) := inferInstanceAs (Module.Free (R ⧸ Ideal.span {x}) _)
  let : Projective T.X₂ := (ModuleCat.of A (QuotSMulTop x P)).projective_of_categoryTheory_projective
  have hF := LinearMap.shortExact_shortComplexKer hf
  cases n with
  | zero =>
    apply (ext_one_iff_extend (ModuleCat.of A N) hT).2
    intro a
    let qK := (x • (⊤ : Submodule R K)).mkQ
    let l := (a.hom.restrictScalars R).comp qK
    obtain ⟨g, hg⟩ := (ext_one_iff_extend (ModuleCat.of R N) hF).1 h (ModuleCat.ofHom l)
    refine ⟨ModuleCat.ofHom (quotientScalarLift x g.hom), ModuleCat.hom_ext (LinearMap.ext ?_)⟩
    intro v
    obtain ⟨w, rfl⟩ := (x • (⊤ : Submodule R K)).mkQ_surjective v
    exact DFunLike.congr_fun (congrArg (fun t => t.hom) hg) w
  | succ n =>
    apply (ext_succ_iff_kernel (ModuleCat.of A N) hT n).2
    have hp : IsSMulRegular P x := fun a b e => funext fun j => hx (congrFun e j)
    exact ih n (Nat.lt_succ_self n) (ModuleCat.of R K) (hp.submodule K x)
      ((ext_succ_iff_kernel (ModuleCat.of R N) hF n).1 h)

/-- Reducing both arguments by a common regular element preserves positive
Ext vanishing if the two consecutive Ext groups over R vanish. -/
theorem subsingleton_ext_reduce_both {R : Type u} [CommRing R] [IsNoetherianRing R]
    (x : R) (hx : IsSMulRegular R x) (M N : ModuleCat.{u} R) [Module.Finite R M]
    (hm : IsSMulRegular M x) (hn : IsSMulRegular N x) (n : ℕ)
    (h₁ : Subsingleton (Ext M N (n + 1))) (h₂ : Subsingleton (Ext M N (n + 2))) :
    Subsingleton (Ext (ModuleCat.of (R ⧸ Ideal.span {x}) (QuotSMulTop x M))
      (ModuleCat.of (R ⧸ Ideal.span {x}) (QuotSMulTop x N)) (n + 1)) := by
  apply subsingleton_ext_reduce_source x hx _ M hm n
  change Subsingleton (Ext M (N.smulShortComplex x).X₃ (n + 1))
  have hT := hn.smulShortComplex_shortExact
  apply subsingleton_of_forall_eq 0
  intro a
  obtain ⟨b, rfl⟩ := Ext.covariant_sequence_exact₃ M hT a rfl (@Subsingleton.elim (Ext M N (n + 2)) h₂ _ _)
  have hz : b = 0 := @Subsingleton.elim (Ext M (N.smulShortComplex x).X₂ (n + 1)) h₁ _ _
  rw [hz, Ext.zero_comp]

private theorem commutative_of_reduced_kernel {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (x : R) (hx : IsSMulRegular R x) (hxm : x ∈ IsLocalRing.maximalIdeal R)
    (M : ModuleCat.{u} R) [Module.Finite R M] {k : ℕ} (f : (Fin k → R) →ₗ[R] M)
    (hf : Function.Surjective f)
    (H : ∀ [Module.Finite (R ⧸ Ideal.span {x}) (QuotSMulTop x (LinearMap.ker f))],
      CommutativeAuslanderReiten (R ⧸ Ideal.span {x}) (QuotSMulTop x (LinearMap.ker f))) :
    CommutativeAuslanderReiten R M := by
  intro hMR hMM
  let K := ModuleCat.of R (LinearMap.ker f)
  have hp : IsSMulRegular (Fin k → R) x := fun a b e => funext fun j => hx (congrFun e j)
  have hk : IsSMulRegular K x := hp.submodule (LinearMap.ker f) x
  obtain ⟨hKR, hKK⟩ := ext_vanishing_for_syzygy M f hf hMR hMM
  let A := R ⧸ Ideal.span {x}
  let X := ModuleCat.of A (QuotSMulTop x K)
  have hne : Ideal.span {x} ≠ ⊤ := ((Submodule.span_singleton_le_iff_mem _ _).mpr hxm).trans_lt
    (IsLocalRing.maximalIdeal.isMaximal R).lt_top |>.ne
  let : Nontrivial A := Ideal.Quotient.nontrivial_iff.mpr hne
  let : IsLocalRing A := IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  let : Module.Finite A X := Module.Finite.of_restrictScalars_finite R A (QuotSMulTop x K)
  have heq : x • (⊤ : Ideal R) = Ideal.span {x} := by simp [← Submodule.ideal_span_singleton_smul]
  let e : QuotSMulTop x R ≃ₗ[A] A := (Submodule.quotEquivOfEq _ _ heq).extendScalarsOfSurjective
    Ideal.Quotient.mk_surjective
  have hX : Module.Projective A X := by
    apply H
    · intro i hi
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
      let iso := (forget AddCommGrpCat).mapIso ((extFunctorObj X (n + 1)).mapIso e.toModuleIso)
      exact iso.toEquiv.subsingleton_congr.1 (subsingleton_ext_reduce_both x hx K (ModuleCat.of R R)
        hk hx n (hKR _ (by omega)) (hKR _ (by omega)))
    · intro i hi
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
      exact subsingleton_ext_reduce_both x hx K K hk hk n (hKK _ (by omega)) (hKK _ (by omega))
  have hfree : Module.Free A X := Module.free_of_flat_of_isLocalRing
  let : Module.FinitePresentation R K := Module.finitePresentation_of_finite R K
  let : Module.Free R K := (Module.free_quotSMulTop_iff_free R K (by
    simpa only [Ideal.jacobson_bot, IsLocalRing.ringJacobson_eq_maximalIdeal] using hxm) hk).mp hfree
  exact projective_of_projective_kernel M f hf (inferInstanceAs (Module.Projective R K)) (hMR 1 (by decide))

/-- A module free away from the closed point stays so after reduction modulo
an element. This part does not require the element to be regular. -/
theorem FreeOnPuncturedSpectrum.quotSMulTop {R M : Type u} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] (h : FreeOnPuncturedSpectrum R M) (x : R)
    [IsLocalRing (R ⧸ Ideal.span {x})] :
    FreeOnPuncturedSpectrum (R ⧸ Ideal.span {x}) (QuotSMulTop x M) := by
  let A := R ⧸ Ideal.span {x}
  let f := Ideal.Quotient.mk (Ideal.span {x})
  let : IsLocalHom f := IsLocalHom.of_surjective f Ideal.Quotient.mk_surjective
  let e := (QuotSMulTop.equivQuotTensor x M).extendScalarsOfSurjective (S := A) Ideal.Quotient.mk_surjective
  intro q hq
  rw [Module.freeLocus_congr e]
  apply Module.comap_freeLocus_le
  apply h
  intro he
  apply hq
  apply Ideal.comap_injective_of_surjective f Ideal.Quotient.mk_surjective
  exact he.trans (IsLocalRing.maximalIdeal_comap f).symm

end AuslanderReitenSyzygy
namespace AuslanderReitenSyzygy

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits IsLocalRing
open scoped Pointwise

universe u

private theorem nontrivial_dual_of_depth_zero {R N : Type u} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] [AddCommGroup N] [Module R N] [Module.Finite R N] [Nontrivial N]
    (hdepth : ∀ x ∈ maximalIdeal R, ¬ IsSMulRegular R x) : Nontrivial (Module.Dual R N) := by
  apply not_subsingleton_iff_nontrivial.mp
  intro h
  obtain ⟨x, hx, hreg⟩ := IsSMulRegular.subsingleton_linearMap_iff.mp h
  have hproper : Module.annihilator R N ≠ ⊤ :=
    fun heq => not_subsingleton N (Module.annihilator_eq_top_iff.mp heq)
  exact hdepth x (le_maximalIdeal hproper hx) hreg

theorem residueField_ext_zero_nontrivial_iff {R : Type u} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] :
    ¬ Subsingleton (Ext (ModuleCat.of R (ResidueField R)) (ModuleCat.of R R) 0) ↔
      ∀ x ∈ maximalIdeal R, ¬ IsSMulRegular R x := by
  let e : Ext (ModuleCat.of R (ResidueField R)) (ModuleCat.of R R) 0 ≃ₗ[R]
      Module.Dual R (ResidueField R) := Ext.linearEquiv₀.trans ModuleCat.homLinearEquiv
  rw [e.toEquiv.subsingleton_congr]
  constructor
  · intro hn x hx hreg
    apply hn
    apply IsSMulRegular.subsingleton_linearMap_iff.mpr
    refine ⟨x, ?_, hreg⟩
    apply Module.mem_annihilator.mpr
    intro y
    change residue R x * y = 0
    rw [(residue_eq_zero_iff x).mpr hx, zero_mul]
  · intro hd
    let : Nontrivial (Module.Dual R (ResidueField R)) := nontrivial_dual_of_depth_zero hd
    exact not_subsingleton _

open RingTheory.Sequence in
/-- At depth one, *each* regular element of the maximal ideal gives a
depth-zero quotient. Thus the depth-one child of R1 needs exactly one
regular cut to reach the depth-zero ring test. -/
theorem depth_zero_quotient_of_residue_ext_one {R : Type u} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R]
    (one : ¬ Subsingleton (Ext (ModuleCat.of R (ResidueField R)) (ModuleCat.of R R) 1))
    (x : R) (hx : IsSMulRegular R x) (hxm : x ∈ maximalIdeal R)
    [IsLocalRing (R ⧸ Ideal.span {x})] :
    ∀ y ∈ maximalIdeal (R ⧸ Ideal.span {x}), ¬ IsSMulRegular (R ⧸ Ideal.span {x}) y := by
  let I := Ideal.span {x}
  let q := Ideal.Quotient.mk I
  let : IsLocalHom q := IsLocalHom.of_surjective q Ideal.Quotient.mk_surjective
  intro z hzm hz
  obtain ⟨y, rfl⟩ := (Ideal.Quotient.mk_surjective (I := I)) z
  have hym : y ∈ maximalIdeal R := (maximalIdeal_comap q) ▸ hzm
  have mem : ∀ r ∈ [x,y], r ∈ maximalIdeal R := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hxm
    · exact hym
  have heq : x • (⊤ : Ideal R) = I := by simp [I, ← Submodule.ideal_span_singleton_smul]
  let e : QuotSMulTop x R ≃ₗ[R] R ⧸ I := Submodule.quotEquivOfEq _ _ heq
  have hy : IsSMulRegular (QuotSMulTop x R) y :=
    (e.isSMulRegular_congr y).mpr (show IsSMulRegular (R ⧸ I) y from hz)
  have reg : IsRegular R [x,y] := by
    apply (isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal (M := R) mem).2
    exact (isWeaklyRegular_cons_iff R x [y]).2 ⟨hx,(isWeaklyRegular_singleton_iff _ _).2 hy⟩
  let m := maximalIdeal R
  let k := ModuleCat.of R (ResidueField R)
  have supp : Module.support R k = PrimeSpectrum.zeroLocus m := by
    change Module.support R (R ⧸ m) = _
    rw [Module.support_eq_zeroLocus, Ideal.annihilator_quotient]
  have small : m • (⊤ : Submodule R R) < ⊤ := by simpa [m] using (maximalIdeal.isMaximal R).lt_top
  exact one (ModuleCat.subsingleton_ext_of_exists_isRegular m k supp.le (ModuleCat.of R R)
    small [x,y] mem reg 1 (by simp))

/-- Given a punctured counterexample at depth one, quotienting by *any*
chosen regular element in the maximal ideal yields a punctured counterexample
over a depth-zero ring. The module obtained is the reduction of a first syzygy.
Countability, when present, passes along the displayed quotient map. -/
theorem exists_counterexample_on_regular_cut {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (one : ¬ Subsingleton (Ext (ModuleCat.of R (ResidueField R)) (ModuleCat.of R R) 1))
    (x : R) (hx : IsSMulRegular R x) (hxm : x ∈ maximalIdeal R)
    [IsLocalRing (R ⧸ Ideal.span {x})]
    (M : ModuleCat.{u} R) [Module.Finite R M] (punct : FreeOnPuncturedSpectrum R M)
    (bad : ¬ CommutativeAuslanderReiten R M) :
    let A := R ⧸ Ideal.span {x}
    (¬ Subsingleton (Ext (ModuleCat.of A (ResidueField A)) (ModuleCat.of A A) 0)) ∧
      ∃ (L : ModuleCat.{u} A) (_ : Module.Finite A L),
        FreeOnPuncturedSpectrum A L ∧ ¬ CommutativeAuslanderReiten A L := by
  let A := R ⧸ Ideal.span {x}
  refine ⟨residueField_ext_zero_nontrivial_iff.mpr (depth_zero_quotient_of_residue_ext_one one x hx hxm), ?_⟩
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
  let K := ModuleCat.of R (LinearMap.ker f)
  have hK : FreeOnPuncturedSpectrum R K := fun p hp => freeLocus_subset_kernel M f hf (punct p hp)
  let L := ModuleCat.of A (QuotSMulTop x K)
  let : Module.Finite A L := Module.Finite.of_restrictScalars_finite R A (QuotSMulTop x K)
  exact ⟨L, inferInstance, hK.quotSMulTop x, fun h => bad (commutative_of_reduced_kernel x hx hxm M f hf (by intro _; exact h))⟩

end AuslanderReitenSyzygy
end

theorem OMA.solution : OMA.R_AuslanderReiten_auslander_reiten_variants_local_free_R1.H2 := by
  intro A _ _ _ x reg mem _ M _ punct er em nf
  have dz : Subsingleton (CategoryTheory.Abelian.Ext (ModuleCat.of A (IsLocalRing.ResidueField A))
      (ModuleCat.of A A) 0) := by
    by_contra h
    exact (AuslanderReitenSyzygy.residueField_ext_zero_nontrivial_iff.mp h x mem) reg
  have one : ¬ Subsingleton (CategoryTheory.Abelian.Ext (ModuleCat.of A (IsLocalRing.ResidueField A))
      (ModuleCat.of A A) 1) := fun ho =>
    nf (CommutativeARC.free_of_residue_ext_vanishing dz ho M punct er em)
  obtain ⟨depth, L, fin, pL, bad⟩ := AuslanderReitenSyzygy.exists_counterexample_on_regular_cut
    one x reg mem M punct (fun arc => by
      let : Module.Projective A M := arc
        (fun i hi => by obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'; exact er n)
        (fun i hi => by obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'; exact em n)
      exact nf Module.free_of_flat_of_isLocalRing)
  obtain ⟨lr, rem⟩ := Classical.not_imp.mp bad
  obtain ⟨ll, np⟩ := Classical.not_imp.mp rem
  exact ⟨depth, L, fin, pL, fun n => lr _ (by omega), fun n => ll _ (by omega),
    fun lf => np (by letI := lf; exact Module.Projective.of_free)⟩
