import OMAStatements.S_mo_334752
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.Algebra.DualNumber
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Algebra.Field.Equiv

/-! Over the real ground field, complex dual numbers have one indecomposable
nonprojective module. Its stable endomorphism ring is the complex field,
but its real stable Hom space has dimension two. This refutes Question 2
under the unrestricted field convention. Source: https://mathoverflow.net/q/334752
-/

namespace StableDualNumbers

open TrivSqZeroExt
variable {L : Type} [Field L]

local instance residueAlgebra : Algebra (DualNumber L) L :=
  TrivSqZeroExt.algebraBase L L

theorem throughRegular_zero (u : L →ₗ[DualNumber L] DualNumber L)
    (v : DualNumber L →ₗ[DualNumber L] L) : v.comp u = 0 := by
  ext x
  have hz : (DualNumber.eps : DualNumber L) * u x = 0 := by
    change (DualNumber.eps : DualNumber L) • u x = 0
    rw [← u.map_smul]
    change u ((0 : L) * x) = 0
    simp
  have hf := congrArg (TrivSqZeroExt.snd : DualNumber L → L) hz
  have hx : (u x).fst = 0 := by simpa [DualNumber.snd_mul] using hf
  have hv := v.map_smul (u x) (1 : DualNumber L)
  change v ((u x) * 1) = (u x).fst * v 1 at hv
  simpa [hx] using hv

theorem end_apply (f : L →ₗ[DualNumber L] L) (x : L) : f x = x * f 1 := by
  have h := f.map_smul (TrivSqZeroExt.inl x : DualNumber L) (1 : L)
  change f (x * 1) = x * f 1 at h
  simpa using h

def mulEnd (a : L) : L →ₗ[DualNumber L] L where
  toFun x := a * x
  map_add' _ _ := mul_add _ _ _
  map_smul' r x := by change a * (r.fst * x) = r.fst * (a * x); ac_rfl

def endRingEquiv : (L →ₗ[DualNumber L] L) ≃+* L where
  toFun f := f 1
  invFun := mulEnd
  left_inv f := by ext x; change f 1 * x = f x; rw [end_apply f x, mul_comm]
  right_inv a := mul_one a
  map_add' _ _ := rfl
  map_mul' f g := by change f (g 1) = f 1 * g 1; rw [end_apply f (g 1), mul_comm]

end StableDualNumbers

namespace DualCounter
open CategoryTheory TrivSqZeroExt
open scoped ModuleCat.Algebra
abbrev A := DualNumber ℂ
local instance residue : Algebra A ℂ := TrivSqZeroExt.algebraBase ℂ ℂ
abbrev S := ModuleCat.of A ℂ
abbrev Reg := ModuleCat.of A A
abbrev eps : A := DualNumber.eps

/-- A nonzero retract of an indecomposable module is the whole module. -/
theorem isoOfSplit {R : Type} [Ring R] (X Y : ModuleCat.{0} R) [Nontrivial Y]
    (hX : Indecomposable X) (i : Y →ₗ[R] X) (p : X →ₗ[R] Y)
    (hi : ∀ y, p (i y) = y) : Nonempty (Y ≅ X) := by
  let N := LinearMap.ker p
  let combine := i.coprod N.subtype
  have hbij : Function.Bijective combine := by
    constructor
    · rintro ⟨y, z⟩ ⟨y', z'⟩ h
      change i y + z.val = i y' + z'.val at h
      have h' := congrArg p h
      simp only [map_add, hi, show p z.val = 0 from z.property,
        show p z'.val = 0 from z'.property, add_zero] at h'
      subst y'
      exact Prod.ext rfl (Subtype.ext (add_left_cancel h))
    · intro x
      refine ⟨(p x, ⟨x - i (p x), ?_⟩), ?_⟩
      · change p (x - i (p x)) = 0
        rw [map_sub, hi, sub_self]
      · change i (p x) + (x - i (p x)) = x
        abel
  let e := LinearEquiv.ofBijective combine hbij
  have h := hX.2 Y (ModuleCat.of R N)
    (e.symm.toModuleIso ≪≫ (ModuleCat.biprodIsoProd Y (ModuleCat.of R N)).symm)
  rcases h with h | h
  · exact False.elim (not_subsingleton Y (ModuleCat.isZero_iff_subsingleton.mp h))
  · have : Subsingleton N := ModuleCat.isZero_iff_subsingleton.mp h
    exact ⟨(LinearEquiv.ofBijective i ⟨Function.LeftInverse.injective hi, fun x => by
      obtain ⟨⟨y,z⟩,rfl⟩ := hbij.2 x
      refine ⟨y, ?_⟩
      change i y = i y + z.val
      rw [Subsingleton.elim z 0, Submodule.coe_zero, add_zero]⟩).toModuleIso⟩

theorem eps_twice (X : ModuleCat.{0} A) (x : X) : eps • (eps • x) = 0 := by
  rw [← mul_smul, DualNumber.eps_mul_eps, zero_smul]

theorem action_eq (X : ModuleCat.{0} A) (r : A) (x : X) :
    r • x = r.fst • x + r.snd • (eps • x) := by
  conv_lhs => rw [← r.inl_fst_add_inr_snd_eq, add_smul]
  congr 1
  rw [DualNumber.inr_eq_smul_eps, smul_assoc]

def pair (a b : ℂ) : A := ⟨a,b⟩

def retractRegular (X : ModuleCat.{0} A) (l : X →ₗ[ℂ] ℂ) : X →ₗ[A] A where
  toFun x := pair (l (eps • x)) (l x)
  map_add' x y := by
    apply TrivSqZeroExt.ext
    · change l (eps • (x + y)) = l (eps • x) + l (eps • y)
      rw [smul_add, map_add]
    · exact l.map_add x y
  map_smul' r x := by
    apply TrivSqZeroExt.ext
    · change l (eps • (r • x)) = r.fst * l (eps • x)
      rw [smul_comm eps r x, action_eq X r (eps • x), eps_twice, smul_zero, add_zero,
        l.map_smul]
      rfl
    · change l (r • x) = (r * pair (l (eps • x)) (l x)).snd
      rw [DualNumber.snd_mul, action_eq X r x, map_add, l.map_smul, l.map_smul]
      rfl

/-- A nonzero epsilon action splits off the regular module. When it vanishes,
a nonzero vector and a dual functional split off the residue field. -/
theorem exhaustive (X : ModuleCat.{0} A) (hi : Indecomposable X) (hn : ¬Projective X) :
    Nonempty (X ≅ S) := by
  classical
  by_cases hz : ∀ x : X, eps • x = 0
  · have : Nontrivial X := not_subsingleton_iff_nontrivial.mp
      (fun h => hi.1 (ModuleCat.isZero_iff_subsingleton.mpr h))
    obtain ⟨x,hx⟩ := exists_ne (0 : X)
    obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℂ hx
    have hs (r : A) (z : X) : r • z = r.fst • z := by rw [action_eq X, hz, smul_zero, add_zero]
    let i : S →ₗ[A] X := {
      toFun := fun a : ℂ => a • x
      map_add' := fun a b => add_smul a b x
      map_smul' := fun r a => by
        change (r.fst * a) • x = r • (a • x)
        rw [hs, mul_smul] }
    let p : X →ₗ[A] S := {
      toFun := l
      map_add' := l.map_add
      map_smul' := fun r z => by change l (r • z) = r.fst * l z; rw [hs, map_smul]; rfl }
    obtain ⟨e⟩ := isoOfSplit X S hi i p (fun a => by change l (a • x) = a; rw [map_smul, hl]; exact mul_one _)
    exact ⟨e.symm⟩
  · push Not at hz
    obtain ⟨x,hx⟩ := hz
    obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℂ hx
    let z := x - l x • (eps • x)
    have hε : eps • z = eps • x := by
      dsimp [z]
      rw [smul_sub, smul_comm eps (l x), eps_twice, smul_zero, sub_zero]
    have hz' : l z = 0 := by simp [z, hl]
    let i : Reg →ₗ[A] X := LinearMap.toSpanSingleton A X z
    let p := retractRegular X l
    have h1 : p z = 1 := by
      change pair (l (eps • z)) (l z) = 1
      rw [hε, hl, hz']; rfl
    obtain ⟨e⟩ := isoOfSplit X Reg hi i p (fun r => by
      change p (r • z) = r
      rw [map_smul, h1]; exact mul_one _)
    exact False.elim (hn (Projective.of_iso e (by infer_instance)))

open OMA.S_mo_334752

def proj : Reg →ₗ[A] S := LinearMap.toSpanSingleton A ℂ 1

theorem proj_surj : Function.Surjective proj := fun y => ⟨inl y, mul_one y⟩

theorem reps_one : reps (fun _ : Fin 1 => S) := by
  have : IsSimpleModule A ℂ := isSimpleModule_iff_toSpanSingleton_surjective.mpr
    ⟨inferInstance, fun x hx y => ⟨inl (y / x), div_mul_cancel₀ _ hx⟩⟩
  refine ⟨fun _ => ⟨Module.Finite.of_surjective proj proj_surj, indecomposable_of_simple S, ?_⟩,
    fun i j _ => Subsingleton.elim i j, fun X _ hi hn => ⟨0, exhaustive X hi hn⟩⟩
  intro h
  let p : Reg ⟶ S := ModuleCat.ofHom proj
  have : Epi p := (ModuleCat.epi_iff_surjective p).mpr proj_surj
  let u := Projective.factorThru (𝟙 S) p
  have hid := Projective.factorThru_comp (𝟙 S) p
  have hzero := StableDualNumbers.throughRegular_zero u.hom proj
  have h1 := LinearMap.congr_fun hzero (1 : ℂ)
  have h2 := congrArg (fun g : S ⟶ S => g.hom (1 : ℂ)) hid
  exact one_ne_zero (h2.symm.trans h1)

theorem zeroFactors (X : ModuleCat.{0} A) (e : X ≃ₗ[A] ℂ) :
    throughRegular ℝ A X X = ⊥ := by
  apply le_antisymm _ bot_le
  apply Submodule.span_le.mpr
  rintro f ⟨u,v,rfl⟩
  suffices v.comp u = 0 by rw [this]; exact Submodule.zero_mem _
  ext x
  have h := StableDualNumbers.throughRegular_zero (u.comp e.symm.toLinearMap)
    (e.toLinearMap.comp v)
  have hx := LinearMap.congr_fun h (e x)
  apply e.injective
  simpa using hx

noncomputable def entryEquiv : (S →ₗ[A] S) ≃ₗ[ℝ] ℂ where
  toEquiv := StableDualNumbers.endRingEquiv.toEquiv
  map_add' _ _ := rfl
  map_smul' a f := by change (a : ℂ) * f 1 = a • f 1; exact Complex.real_smul.symm

theorem stableDet :
    (stableCartan ℝ A (fun _ : Fin 1 => S)).det = 2 := by
  rw [Matrix.det_fin_one]
  change (Module.finrank ℝ ((S →ₗ[A] S) ⧸ throughRegular ℝ A S S) : ℤ) = 2
  rw [zeroFactors S (LinearEquiv.refl A ℂ)]
  exact_mod_cast (Submodule.quotEquivOfEqBot _ rfl).finrank_eq.trans
    (entryEquiv.finrank_eq.trans Complex.finrank_real_complex)

noncomputable def trivialQuot {R : Type} [Ring R] (rel : R → R → Prop)
    (hr : ∀ ⦃x y⦄, rel x y → x = y) : R ≃+* RingQuot rel := by
  let back : RingQuot rel →+* R := RingQuot.lift ⟨RingHom.id _, hr⟩
  apply RingEquiv.ofBijective (RingQuot.mkRingHom rel)
  refine ⟨?_, RingQuot.mkRingHom_surjective rel⟩
  intro x y h
  simpa [back] using congrArg back h

theorem finiteStableEnd : finiteGlobalDimension (stableEnd ℝ A (fun _ : Fin 1 => S)) := by
  let X := total (fun _ : Fin 1 => S)
  let e : X ≃ₗ[A] ℂ := LinearEquiv.piUnique A (fun _ : Fin 1 => ℂ)
  let rel := fun (x y : Module.End A X) => x - y ∈ throughRegular ℝ A X X
  have hr : ∀ ⦃x y⦄, rel x y → x = y := by
    intro x y h
    change x - y ∈ throughRegular ℝ A X X at h
    rw [zeroFactors X e] at h
    exact sub_eq_zero.mp h
  let equiv := ((trivialQuot rel hr).symm.trans e.conjRingEquiv).trans StableDualNumbers.endRingEquiv
  let : Field (RingQuot rel) := (equiv.toMulEquiv.isField (Field.toIsField ℂ)).toField
  change finiteGlobalDimension (RingQuot rel)
  exact ⟨0, fun Y => (projective_iff_hasProjectiveDimensionLE_zero Y).mp (by infer_instance)⟩

end DualCounter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_334752.main) := by
  intro h
  have : Module.Finite ℝ DualCounter.A := by
    change Module.Finite ℝ (ℂ × ℂ)
    infer_instance
  have bad := (h ℝ DualCounter.A 1 (fun _ => DualCounter.S) DualCounter.reps_one).2.mp
    DualCounter.finiteStableEnd
  rw [DualCounter.stableDet] at bad
  exact (by decide : (2 : ℤ) ≠ 1) bad
