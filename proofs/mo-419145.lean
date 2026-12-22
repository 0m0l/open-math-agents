import OMAStatements.S_mo_419145
import Mathlib

open CategoryTheory
open CategoryTheory.Limits
open OMA.S_mo_419145

namespace OMA.P_mo_419145

/-- A nontrivial ring whose only two-sided ideals are `⊥` and `⊤`. -/
def SimpleTwoSidedRing (R : Type*) [Ring R] : Prop :=
  Nontrivial R ∧ ∀ I : TwoSidedIdeal R, I = ⊥ ∨ I = ⊤

/-- If `R₁` is simple (no nontrivial two-sided ideals) and `R₂` admits a proper nonzero
two-sided ideal, then `ModuleCat.{0} R₁` and `ModuleCat.{0} R₂` are not equivalent. -/
lemma empty_equiv_of_simple_and_non_simple (R₁ R₂ : Type) [Ring R₁] [Ring R₂]
    (h1 : SimpleTwoSidedRing R₁) (J : TwoSidedIdeal R₂) (hJ_bot : J ≠ ⊥) (hJ_top : J ≠ ⊤) :
    IsEmpty (ModuleCat.{0} R₁ ≌ ModuleCat.{0} R₂) := by
  refine ⟨fun F => ?_⟩
  let Jleft : Submodule R₂ R₂ :=
    { carrier := J
      zero_mem' := J.zero_mem
      add_mem' := fun hx hy => J.add_mem hx hy
      smul_mem' := fun r x hx => J.mul_mem_left r x hx }
  let Q₂ : ModuleCat.{0} R₂ := ModuleCat.of R₂ (R₂ ⧸ Jleft)
  have hQ2_nontriv : Nontrivial Q₂ := by
    refine ⟨⟨Submodule.Quotient.mk 0, Submodule.Quotient.mk 1, fun heq => hJ_top ?_⟩⟩
    rw [Submodule.Quotient.eq] at heq
    have h1J : (1 : R₂) ∈ J := by
      have : (0 : R₂) - 1 ∈ J := heq
      simpa using J.neg_mem this
    ext x
    simp only [TwoSidedIdeal.mem_top, iff_true]
    simpa using J.mul_mem_left x 1 h1J
  have hJ_Q2 : ∀ j ∈ J, ∀ q : Q₂, j • q = 0 := by
    intro j hj q
    induction q using Submodule.Quotient.induction_on with
    | _ r =>
      change Submodule.Quotient.mk (j * r) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact J.mul_mem_right j r hj
  let M₀ : ModuleCat.{0} R₁ := F.inverse.obj Q₂
  have hM0_nontriv : Nontrivial M₀ := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have hid : (𝟙 M₀ : M₀ ⟶ M₀) = 0 := by
      ext x
      exact Subsingleton.elim _ _
    have hFid : (𝟙 (F.functor.obj M₀) : F.functor.obj M₀ ⟶ F.functor.obj M₀) = 0 := by
      simpa [Functor.map_id] using congrArg F.functor.map hid
    let e : F.functor.obj M₀ ≅ Q₂ := F.counitIso.app Q₂
    have heq0 : (𝟙 Q₂ : Q₂ ⟶ Q₂) = 0 := by
      have hcomp := congrArg (fun g => e.inv ≫ g ≫ e.hom) hFid
      simpa [e] using hcomp
    obtain ⟨a, b, hab⟩ := hQ2_nontriv
    have ha : a = 0 := by
      have := congrArg (fun g : Q₂ ⟶ Q₂ => g a) heq0
      simpa using this
    have hb : b = 0 := by
      have := congrArg (fun g : Q₂ ⟶ Q₂ => g b) heq0
      simpa using this
    exact hab (ha.trans hb.symm)
  let annM0 : TwoSidedIdeal R₁ :=
    TwoSidedIdeal.mk'
      { x : R₁ | ∀ m : M₀, x • m = 0 }
      (fun m => zero_smul R₁ m)
      (fun hx hy m => by rw [add_smul, hx m, hy m, add_zero])
      (fun hx m => by rw [neg_smul, hx m, neg_zero])
      (by intro r y hy m; rw [mul_smul, hy m, smul_zero])
      (by intro x s hx m; rw [mul_smul]; exact hx (s • m))
  have hann_top : annM0 ≠ ⊤ := by
    intro htop
    have h1ann : (1 : R₁) ∈ annM0 := htop.symm ▸ Submodule.mem_top (R := R₁)
    have h1m : ∀ m : M₀, (1 : R₁) • m = 0 := by
      simpa [annM0, TwoSidedIdeal.mem_mk'] using h1ann
    obtain ⟨a, b, hab⟩ := hM0_nontriv
    have ha : a = 0 := by simpa using h1m a
    have hb : b = 0 := by simpa using h1m b
    exact hab (ha.trans hb.symm)
  have hann_bot : annM0 = ⊥ := (h1.2 annM0).resolve_right hann_top
  let famPi : M₀ → ModuleCat.{0} R₁ := fun _ => M₀
  let objR1 : ModuleCat.{0} R₁ := ModuleCat.of R₁ R₁
  let phi : objR1 ⟶ ∏ᶜ famPi :=
    Pi.lift fun m => ModuleCat.ofHom (LinearMap.toSpanSingleton R₁ M₀ m)
  have hphi_inj : Function.Injective phi := by
    intro x y hxy
    have hmem : x - y ∈ annM0 := by
      rw [TwoSidedIdeal.mem_mk']
      intro m
      have h1 := congrArg (fun z => (Pi.π famPi m).hom z) hxy
      have hL := ConcreteCategory.congr_hom (Pi.lift_π (fun m => ModuleCat.ofHom (LinearMap.toSpanSingleton R₁ M₀ m)) m) x
      have hR := ConcreteCategory.congr_hom (Pi.lift_π (fun m => ModuleCat.ofHom (LinearMap.toSpanSingleton R₁ M₀ m)) m) y
      have heq : x • m = y • m := by
        simpa [phi, LinearMap.toSpanSingleton_apply] using hL.symm.trans (h1.trans hR)
      rw [sub_smul]
      exact sub_eq_zero.mpr heq
    rw [hann_bot, TwoSidedIdeal.mem_bot] at hmem
    exact sub_eq_zero.mp hmem
  have hphi_mono : Mono phi := (ModuleCat.mono_iff_injective phi).mpr hphi_inj
  have hJ_FM0 : ∀ j ∈ J, ∀ y : F.functor.obj M₀, j • y = 0 := by
    intro j hj y
    let e : F.functor.obj M₀ ≅ Q₂ := F.counitIso.app Q₂
    have hy : j • (e.hom y) = 0 := hJ_Q2 j hj (e.hom y)
    have hhom : e.hom (j • y) = 0 := by simpa [map_smul] using hy
    exact (ModuleCat.mono_iff_injective e.hom).mp inferInstance (by simpa using hhom)
  have hJ_Fpi : ∀ j ∈ J, ∀ z : F.functor.obj (∏ᶜ famPi), j • z = 0 := by
    intro j hj z
    let g : ModuleCat.of R₂ R₂ ⟶ F.functor.obj (∏ᶜ famPi) :=
      ModuleCat.ofHom (LinearMap.toSpanSingleton R₂ _ (j • z))
    have hc : IsLimit (F.functor.mapCone (limit.cone (Discrete.functor famPi))) :=
      isLimitOfPreserves F.functor (limit.isLimit _)
    have hg0 : g = 0 := by
      apply hc.hom_ext
      rintro ⟨m⟩
      refine ModuleCat.hom_ext (LinearMap.ext fun r => ?_)
      have hz0 : j • (F.functor.map (Pi.π famPi m)).hom z = 0 := hJ_FM0 j hj _
      have h0L :
          (g ≫ (F.functor.mapCone (limit.cone (Discrete.functor famPi))).π.app ⟨m⟩).hom r =
            r • (j • (F.functor.map (Pi.π famPi m)).hom z) := by
        change (F.functor.map (Pi.π famPi m)).hom (g.hom r) = _
        have hgr : g.hom r = r • (j • z) := rfl
        rw [hgr, map_smul, map_smul]
      have h0R :
          ((0 : ModuleCat.of R₂ R₂ ⟶ F.functor.obj (∏ᶜ famPi)) ≫
            (F.functor.mapCone (limit.cone (Discrete.functor famPi))).π.app ⟨m⟩).hom r = 0 := by
        simp
      rw [h0L, h0R, hz0, smul_zero]
    have h1 := congrArg (fun h : ModuleCat.of R₂ R₂ ⟶ F.functor.obj (∏ᶜ famPi) => h (1 : R₂)) hg0
    simpa [g] using h1
  have hJ_FR1 : ∀ j ∈ J, ∀ x : F.functor.obj objR1, j • x = 0 := by
    intro j hj x
    have hmono : Mono (F.functor.map phi) := inferInstance
    have hinj := (ModuleCat.mono_iff_injective (F.functor.map phi)).mp hmono
    apply hinj
    rw [map_smul, map_zero]
    exact hJ_Fpi j hj _
  let objR2 : ModuleCat.{0} R₂ := ModuleCat.of R₂ R₂
  let N : ModuleCat.{0} R₁ := F.inverse.obj objR2
  let famSig : N → ModuleCat.{0} R₁ := fun _ => objR1
  let psi : (∐ famSig) ⟶ N :=
    Sigma.desc fun n => ModuleCat.ofHom (LinearMap.toSpanSingleton R₁ N n)
  have hpsi_surj : Function.Surjective psi := by
    intro n
    refine ⟨Sigma.ι famSig n (1 : R₁), ?_⟩
    have h1 := ConcreteCategory.congr_hom
      (Sigma.ι_desc (fun n => ModuleCat.ofHom (LinearMap.toSpanSingleton R₁ N n)) n) (1 : R₁)
    change ((Sigma.ι famSig n ≫ psi).hom) 1 = n
    rw [h1]
    simp
  have hpsi_epi : Epi psi := (ModuleCat.epi_iff_surjective psi).mpr hpsi_surj
  let X := F.functor.obj (∐ famSig)
  let subAnn : Submodule R₂ X :=
    { carrier := { x : X | ∀ j ∈ J, j • x = 0 }
      zero_mem' := fun _ _ => smul_zero _
      add_mem' := fun hx hy j hj => by rw [smul_add, hx j hj, hy j hj, add_zero]
      smul_mem' := fun r x hx j hj => by
        rw [smul_smul]
        exact hx (j * r) (J.mul_mem_right j r hj) }
  let subObj : ModuleCat.{0} R₂ := ModuleCat.of R₂ subAnn
  let incl : subObj ⟶ X := ModuleCat.ofHom subAnn.subtype
  have hcol : IsColimit (F.functor.mapCocone (colimit.cocone (Discrete.functor famSig))) :=
    isColimitOfPreserves F.functor (colimit.isColimit _)
  let liftCocone : Cocone (Discrete.functor famSig ⋙ F.functor) :=
    { pt := subObj
      ι :=
        { app := fun ⟨n⟩ =>
            ModuleCat.ofHom
              { toFun := fun x => ⟨F.functor.map (Sigma.ι famSig n) x, fun j hj => by
                  rw [← map_smul, hJ_FR1 j hj x, map_zero]⟩
                map_add' := fun x y => Subtype.ext (by simp)
                map_smul' := fun r x => Subtype.ext (by simp) }
          naturality := fun ⟨_⟩ ⟨_⟩ f => by
            cases Discrete.eq_of_hom f
            refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
            simp } }
  let rMap : X ⟶ subObj := hcol.desc liftCocone
  have hcomp_id : rMap ≫ incl = 𝟙 X := by
    apply hcol.hom_ext
    rintro ⟨n⟩
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    have hfac := ConcreteCategory.congr_hom (hcol.fac liftCocone ⟨n⟩) x
    exact (congrArg Subtype.val hfac).symm.symm
  have hJ_X : ∀ j ∈ J, ∀ x : X, j • x = 0 := by
    intro j hj x
    have hx : incl (rMap x) = x := congrArg (fun g : X ⟶ X => g x) hcomp_id
    rw [← hx]
    exact (rMap x).2 j hj
  have hJ_FN : ∀ j ∈ J, ∀ y : F.functor.obj N, j • y = 0 := by
    intro j hj y
    have hepi : Epi (F.functor.map psi) := inferInstance
    obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective (F.functor.map psi)).mp hepi y
    rw [← map_smul, hJ_X j hj x, map_zero]
  have hJ_R2 : ∀ j ∈ J, j = 0 := by
    intro j hj
    let eHom : F.functor.obj N ⟶ objR2 := (F.counitIso.app objR2).hom
    obtain ⟨y, hy⟩ := (ModuleCat.epi_iff_surjective eHom).mp inferInstance (1 : R₂)
    have h0 := hJ_FN j hj y
    have h1 : j • (1 : R₂) = 0 := by
      calc
        j • (1 : R₂) = j • eHom.hom y := by rw [hy]
        _ = eHom.hom (j • y) := (map_smul eHom.hom j y).symm
        _ = 0 := by rw [h0, map_zero]
    simpa using h1
  apply hJ_bot
  ext j
  simp only [TwoSidedIdeal.mem_bot]
  exact ⟨hJ_R2 j, fun hj => hj ▸ J.zero_mem⟩

section Sl2Check

abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ

local instance : LieRing M2 := LieRing.ofAssociativeRing
local instance : LieAlgebra ℂ M2 := LieAlgebra.ofAssociativeAlgebra

def Sl2Sub : LieSubalgebra ℂ M2 where
  carrier := { M : M2 | M 0 0 + M 1 1 = 0 }
  zero_mem' := by simp
  add_mem' {A B} hA hB := by
    have hA' : A 0 0 + A 1 1 = 0 := hA
    have hB' : B 0 0 + B 1 1 = 0 := hB
    change (A + B) 0 0 + (A + B) 1 1 = 0
    simp only [Matrix.add_apply]
    linear_combination hA' + hB'
  smul_mem' c {A} hA := by
    have hA' : A 0 0 + A 1 1 = 0 := hA
    change (c • A) 0 0 + (c • A) 1 1 = 0
    simp only [Matrix.smul_apply, smul_eq_mul]
    linear_combination c * hA'
  lie_mem' {A B} _ _ := by
    change (A * B - B * A) 0 0 + (A * B - B * A) 1 1 = 0
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring

abbrev Sl2 : Type := Sl2Sub

def h0 : Sl2 := ⟨!![1, 0; 0, -1], by show (!![1, 0; 0, (-1 : ℂ)] : M2) 0 0 + !![1, 0; 0, -1] 1 1 = 0; norm_num⟩
def e0 : Sl2 := ⟨!![0, 1; 0, 0], by show (!![0, 1; 0, (0 : ℂ)] : M2) 0 0 + !![0, 1; 0, 0] 1 1 = 0; norm_num⟩
def f0 : Sl2 := ⟨!![0, 0; 1, 0], by show (!![0, 0; 1, (0 : ℂ)] : M2) 0 0 + !![0, 0; 1, 0] 1 1 = 0; norm_num⟩

lemma h0_triple : IsSl2Triple h0 e0 f0 where
  h_ne_zero := by
    intro h
    have := congrArg (fun x : Sl2 => x.1 0 0) h
    norm_num [h0] at this
  lie_e_f := by
    ext i j
    change (e0.1 * f0.1 - f0.1 * e0.1) i j = h0.1 i j
    fin_cases i <;> fin_cases j <;> norm_num [h0, e0, f0, Matrix.mul_apply, Fin.sum_univ_two]
  lie_h_e_nsmul := by
    ext i j
    change (h0.1 * e0.1 - e0.1 * h0.1) i j = ((2 : ℕ) • e0.1) i j
    fin_cases i <;> fin_cases j <;> norm_num [h0, e0, Matrix.mul_apply, Fin.sum_univ_two]
  lie_h_f_nsmul := by
    ext i j
    change (h0.1 * f0.1 - f0.1 * h0.1) i j = (-((2 : ℕ) • f0.1)) i j
    fin_cases i <;> fin_cases j <;> norm_num [h0, f0, Matrix.mul_apply, Fin.sum_univ_two]

lemma sl2_lie_h_e : ⁅h0, e0⁆ = (2 : ℂ) • e0 := by
  ext i j
  change (h0.1 * e0.1 - e0.1 * h0.1) i j = ((2 : ℂ) • e0.1) i j
  fin_cases i <;> fin_cases j <;> norm_num [h0, e0, Matrix.mul_apply, Fin.sum_univ_two]

lemma sl2_lie_h_f : ⁅h0, f0⁆ = (-2 : ℂ) • f0 := by
  ext i j
  change (h0.1 * f0.1 - f0.1 * h0.1) i j = ((-2 : ℂ) • f0.1) i j
  fin_cases i <;> fin_cases j <;> norm_num [h0, f0, Matrix.mul_apply, Fin.sum_univ_two]

lemma sl2_lie_e_f : ⁅e0, f0⁆ = h0 := h0_triple.lie_e_f

def slH (x : Sl2) : ℂ := x.1 0 0
def slE (x : Sl2) : ℂ := x.1 0 1
def slF (x : Sl2) : ℂ := x.1 1 0

lemma slH_add (x y : Sl2) : slH (x + y) = slH x + slH y := rfl
lemma slE_add (x y : Sl2) : slE (x + y) = slE x + slE y := rfl
lemma slF_add (x y : Sl2) : slF (x + y) = slF x + slF y := rfl
lemma slH_smul (c : ℂ) (x : Sl2) : slH (c • x) = c * slH x := rfl
lemma slE_smul (c : ℂ) (x : Sl2) : slE (c • x) = c * slE x := rfl
lemma slF_smul (c : ℂ) (x : Sl2) : slF (c • x) = c * slF x := rfl

lemma sl2_decomp (x : Sl2) : x = slH x • h0 + slE x • e0 + slF x • f0 := by
  ext i j
  have htr : x.1 0 0 + x.1 1 1 = 0 := x.2
  fin_cases i <;> fin_cases j <;> simp [slH, slE, slF, h0, e0, f0]
  linear_combination htr

noncomputable def sl2Basis : Module.Basis (Fin 3) ℂ Sl2 :=
  Module.Basis.mk
    (v := ![h0, e0, f0])
    (by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have h00 := congrArg (fun x : Sl2 => x.1 0 0) hc
      have h01 := congrArg (fun x : Sl2 => x.1 0 1) hc
      have h10 := congrArg (fun x : Sl2 => x.1 1 0) hc
      simp only [Fin.sum_univ_three, Fin.isValue] at h00 h01 h10
      have hc0 : c 0 = 0 := by simpa [h0, e0, f0] using h00
      have hc1 : c 1 = 0 := by simpa [h0, e0, f0] using h01
      have hc2 : c 2 = 0 := by simpa [h0, e0, f0] using h10
      intro i
      fin_cases i <;> assumption)
    (by
      intro x _
      rw [sl2_decomp x]
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))

instance : FiniteDimensional ℂ Sl2 := Module.Finite.of_basis sl2Basis
instance : Nontrivial Sl2 := ⟨⟨h0, 0, fun h => h0_triple.h_ne_zero h⟩⟩

lemma sl2_ideal_eq_bot_or_top (I : LieIdeal ℂ Sl2) : I = ⊥ ∨ I = ⊤ := by
  by_cases hbot : I = ⊥
  · exact Or.inl hbot
  · right
    have hx : ∃ x ∈ I, x ≠ 0 := by
      by_contra h
      push Not at h
      apply hbot
      rw [eq_bot_iff]
      intro x hx
      rw [h x hx]
      exact (⊥ : LieIdeal ℂ Sl2).zero_mem
    rcases hx with ⟨x, hxI, hx0⟩
    set a := x.1 0 0
    set b := x.1 0 1
    set c := x.1 1 0
    have hxd : x = a • h0 + b • e0 + c • f0 := sl2_decomp x
    have hy1 : (2 * b) • e0 + (-2 * c) • f0 ∈ I := by
      have h := I.lie_mem (x := h0) hxI
      have heq : ⁅h0, x⁆ = (2 * b) • e0 + (-2 * c) • f0 := by
        conv_lhs => rw [hxd]
        simp only [lie_add, lie_smul, sl2_lie_h_e, sl2_lie_h_f, lie_self, smul_zero, zero_add,
          smul_smul]
        module
      rwa [heq] at h
    have hy2 : (4 * b) • e0 + (4 * c) • f0 ∈ I := by
      have h := I.lie_mem (x := h0) hy1
      have heq : ⁅h0, (2 * b) • e0 + (-2 * c) • f0⁆ = (4 * b) • e0 + (4 * c) • f0 := by
        simp only [lie_add, lie_smul, sl2_lie_h_e, sl2_lie_h_f, smul_smul]
        module
      rwa [heq] at h
    have he_mem : b ≠ 0 → e0 ∈ I := by
      intro hb
      have hsum := I.add_mem (I.smul_mem 2 hy1) hy2
      have heq : (2 : ℂ) • ((2 * b) • e0 + (-2 * c) • f0) + ((4 * b) • e0 + (4 * c) • f0) = (8 * b) • e0 := by
        module
      rw [heq] at hsum
      have h8 : (8 * b) ≠ 0 := mul_ne_zero (by norm_num) hb
      have hsm : (8 * b)⁻¹ • ((8 * b) • e0) = e0 := by rw [smul_smul, inv_mul_cancel₀ h8, one_smul]
      exact hsm ▸ I.smul_mem (8 * b)⁻¹ hsum
    have hf_mem : c ≠ 0 → f0 ∈ I := by
      intro hc
      have hdiff := I.sub_mem hy2 (I.smul_mem 2 hy1)
      have heq : ((4 * b) • e0 + (4 * c) • f0) - (2 : ℂ) • ((2 * b) • e0 + (-2 * c) • f0) = (8 * c) • f0 := by
        module
      rw [heq] at hdiff
      have h8 : (8 * c) ≠ 0 := mul_ne_zero (by norm_num) hc
      have hsm : (8 * c)⁻¹ • ((8 * c) • f0) = f0 := by rw [smul_smul, inv_mul_cancel₀ h8, one_smul]
      exact hsm ▸ I.smul_mem (8 * c)⁻¹ hdiff
    have all_of_h : h0 ∈ I → I = ⊤ := by
      intro hh
      have heI : e0 ∈ I := by
        have he2 : ⁅e0, h0⁆ = (-2 : ℂ) • e0 := by rw [← lie_skew, sl2_lie_h_e]; module
        have heh := I.lie_mem (x := e0) hh
        rw [he2] at heh
        have hsm : (-2 : ℂ)⁻¹ • ((-2 : ℂ) • e0) = e0 := by rw [smul_smul]; norm_num
        exact hsm ▸ I.smul_mem (-2 : ℂ)⁻¹ heh
      have hfI : f0 ∈ I := by
        have h := I.lie_mem (x := f0) hh
        have heq : ⁅f0, h0⁆ = (2 : ℂ) • f0 := by rw [← lie_skew, sl2_lie_h_f]; module
        rw [heq] at h
        have hsm : (2 : ℂ)⁻¹ • ((2 : ℂ) • f0) = f0 := by rw [smul_smul]; norm_num
        exact hsm ▸ I.smul_mem (2 : ℂ)⁻¹ h
      rw [eq_top_iff]
      intro y _
      rw [sl2_decomp y]
      exact I.add_mem (I.add_mem (I.smul_mem _ hh) (I.smul_mem _ heI)) (I.smul_mem _ hfI)
    by_cases hb : b ≠ 0
    · have heI := he_mem hb
      have hhI : h0 ∈ I := by
        have h := I.lie_mem (x := f0) heI
        have heq : ⁅f0, e0⁆ = -h0 := by rw [← lie_skew, sl2_lie_e_f]
        rw [heq] at h
        simpa using I.neg_mem h
      exact all_of_h hhI
    · push Not at hb
      by_cases hc : c ≠ 0
      · exact all_of_h (by
          have hfI := hf_mem hc
          have := I.lie_mem (x := e0) hfI
          rwa [sl2_lie_e_f] at this)
      · push Not at hc
        have ha : a ≠ 0 := by
          intro ha0
          apply hx0
          rw [hxd, ha0, hb, hc]
          simp
        have hhI : h0 ∈ I := by
          have : x = a • h0 := by rw [hxd, hb, hc]; simp
          rw [this] at hxI
          have hsm : a⁻¹ • (a • h0) = h0 := by rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
          exact hsm ▸ I.smul_mem a⁻¹ hxI
        exact all_of_h hhI

lemma sl2_top_ne_bot : (⊤ : LieIdeal ℂ Sl2) ≠ ⊥ := by
  intro h
  have : h0 ∈ (⊥ : LieIdeal ℂ Sl2) := h ▸ LieSubmodule.mem_top h0
  exact h0_triple.h_ne_zero ((LieSubmodule.eq_bot_iff _).mp rfl h0 this)

lemma sl2_atoms_eq_singleton : {I : LieIdeal ℂ Sl2 | IsAtom I} = {⊤} := by
  ext I
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro hI
    exact (sl2_ideal_eq_bot_or_top I).resolve_left hI.1
  · intro hI
    subst hI
    refine ⟨sl2_top_ne_bot, fun J hJ => (sl2_ideal_eq_bot_or_top J).resolve_right hJ.ne⟩

instance : LieAlgebra.IsSemisimple ℂ Sl2 where
  sSup_atoms_eq_top := by rw [sl2_atoms_eq_singleton, sSup_singleton]
  sSupIndep_isAtom := by
    rw [sl2_atoms_eq_singleton]
    exact sSupIndep_singleton _
  non_abelian_of_isAtom := by
    intro I hI hab
    have htop : I = ⊤ := by
      have : I ∈ ({I : LieIdeal ℂ Sl2 | IsAtom I} : Set _) := hI
      rw [sl2_atoms_eq_singleton] at this
      exact this
    subst htop
    have h00 : ⁅(⟨h0, LieSubmodule.mem_top h0⟩ : ↥(⊤ : LieIdeal ℂ Sl2)),
        (⟨e0, LieSubmodule.mem_top e0⟩ : ↥(⊤ : LieIdeal ℂ Sl2))⁆ = 0 := by
      have := hab
      exact LieModule.IsTrivial.trivial _ _
    have h01 : ⁅h0, e0⁆ = 0 := congrArg Subtype.val h00
    rw [sl2_lie_h_e] at h01
    have h02 := congrArg (fun x : Sl2 => x.1 0 1) h01
    norm_num [e0] at h02

def H0 : LieSubalgebra ℂ Sl2 where
  carrier := Set.range (fun c : ℂ => c • h0)
  zero_mem' := ⟨0, zero_smul _ _⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, add_smul a b h0⟩
  smul_mem' := by
    rintro c _ ⟨a, rfl⟩
    exact ⟨c * a, mul_smul c a h0⟩
  lie_mem' := by
    intro x y hx hy
    rcases hx with ⟨a, rfl⟩
    rcases hy with ⟨b, rfl⟩
    exact ⟨0, by simp [lie_smul, smul_lie, lie_self]⟩

lemma mem_H0_iff (x : Sl2) : x ∈ H0 ↔ ∃ c : ℂ, x = c • h0 := by
  change x ∈ Set.range (fun c : ℂ => c • h0) ↔ _
  simp only [Set.mem_range]
  exact ⟨fun ⟨c, hc⟩ => ⟨c, hc.symm⟩, fun ⟨c, hc⟩ => ⟨c, hc.symm⟩⟩

def h0H : ↥H0 := ⟨h0, ⟨1, one_smul _ _⟩⟩

instance : IsLieAbelian ↥H0 := by
  constructor
  intro x y
  rcases (mem_H0_iff x.1).mp x.2 with ⟨a, ha⟩
  rcases (mem_H0_iff y.1).mp y.2 with ⟨b, hb⟩
  ext i j
  have hbracket : ⁅x.1, y.1⁆ = 0 := by rw [ha, hb]; simp [lie_smul, smul_lie, lie_self]
  change (⁅x.1, y.1⁆).1 i j = 0
  rw [hbracket]
  rfl

instance : H0.IsCartanSubalgebra where
  nilpotent := inferInstance
  self_normalizing := by
    apply le_antisymm _ H0.le_normalizer
    intro x hx
    rw [LieSubalgebra.mem_normalizer_iff] at hx
    have hmem : ⁅x, h0⁆ ∈ H0 := hx h0 h0H.2
    rcases (mem_H0_iff _).mp hmem with ⟨d, hd⟩
    set a := x.1 0 0
    set b := x.1 0 1
    set c := x.1 1 0
    have hxd : x = a • h0 + b • e0 + c • f0 := sl2_decomp x
    have hcalc : ⁅x, h0⁆ = (-2 * b) • e0 + (2 * c) • f0 := by
      conv_lhs => rw [hxd]
      simp only [add_lie, smul_lie, lie_self, smul_zero, zero_add]
      have he : ⁅e0, h0⁆ = (-2 : ℂ) • e0 := by rw [← lie_skew, sl2_lie_h_e]; module
      have hf : ⁅f0, h0⁆ = (2 : ℂ) • f0 := by rw [← lie_skew, sl2_lie_h_f]; module
      rw [he, hf]
      module
    rw [hcalc] at hd
    have h01 := congrArg (fun m : Sl2 => m.1 0 1) hd
    have h10 := congrArg (fun m : Sl2 => m.1 1 0) hd
    norm_num [h0, e0, f0] at h01 h10
    rw [mem_H0_iff]
    exact ⟨a, by rw [hxd, h01, h10]; simp⟩

def alpha0 : Module.Dual ℂ ↥H0 where
  toFun x := 2 * (x.1.1 0 0)
  map_add' x y := by simp [mul_add]
  map_smul' c x := by simp [mul_left_comm]

lemma alpha0_h0H : alpha0 h0H = 2 := by
  simp [alpha0, h0H, h0]

lemma mem_H0_eq_smul (x : ↥H0) : x = (x.1.1 0 0) • h0H := by
  rcases (mem_H0_iff x.1).mp x.2 with ⟨c, hc⟩
  have hcc : x.1.1 0 0 = c := by
    have := congrArg (fun m : Sl2 => m.1 0 0) hc
    simpa [h0] using this
  apply Subtype.ext
  change (x : Sl2) = (x.1.1 0 0) • h0
  rw [hcc, hc]


def Verma (_μ : ℂ) : Type := ℕ →₀ ℂ

noncomputable instance (μ : ℂ) : AddCommGroup (Verma μ) :=
  inferInstanceAs (AddCommGroup (ℕ →₀ ℂ))

noncomputable instance (μ : ℂ) : Module ℂ (Verma μ) :=
  inferInstanceAs (Module ℂ (ℕ →₀ ℂ))

noncomputable def vermaEquiv (μ : ℂ) : Verma μ ≃ₗ[ℂ] (ℕ →₀ ℂ) where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def vermaSingle (μ : ℂ) (n : ℕ) (c : ℂ) : Verma μ :=
  (vermaEquiv μ).symm (Finsupp.single n c)

noncomputable def vermaCoeff {μ : ℂ} (v : Verma μ) (n : ℕ) : ℂ :=
  (vermaEquiv μ v) n

lemma verma_ext {μ : ℂ} {u v : Verma μ} (h : ∀ n : ℕ, vermaCoeff u n = vermaCoeff v n) :
    u = v :=
  (vermaEquiv μ).injective (Finsupp.ext h)

lemma vermaCoeff_zero {μ : ℂ} (n : ℕ) : vermaCoeff (0 : Verma μ) n = 0 := rfl
lemma vermaCoeff_add {μ : ℂ} (u v : Verma μ) (n : ℕ) :
    vermaCoeff (u + v) n = vermaCoeff u n + vermaCoeff v n := rfl
lemma vermaCoeff_smul {μ : ℂ} (c : ℂ) (u : Verma μ) (n : ℕ) :
    vermaCoeff (c • u) n = c * vermaCoeff u n := rfl
lemma vermaCoeff_single {μ : ℂ} (n k : ℕ) (c : ℂ) :
    vermaCoeff (vermaSingle μ n c) k = if n = k then c else 0 := Finsupp.single_apply

noncomputable def vh0 (μ : ℂ) : Module.End ℂ (ℕ →₀ ℂ) :=
  Finsupp.lsum ℂ fun n : ℕ =>
    LinearMap.toSpanSingleton ℂ (ℕ →₀ ℂ) ((μ - 2 * (n : ℂ)) • Finsupp.single n (1 : ℂ))

noncomputable def vf0 : Module.End ℂ (ℕ →₀ ℂ) :=
  Finsupp.lsum ℂ fun n : ℕ =>
    LinearMap.toSpanSingleton ℂ (ℕ →₀ ℂ) (Finsupp.single (n + 1) (1 : ℂ))

noncomputable def ve0 (μ : ℂ) : Module.End ℂ (ℕ →₀ ℂ) :=
  Finsupp.lsum ℂ fun n : ℕ =>
    LinearMap.toSpanSingleton ℂ (ℕ →₀ ℂ)
      (if n = 0 then 0 else ((n : ℂ) * (μ - (n : ℂ) + 1)) • Finsupp.single (n - 1) (1 : ℂ))

lemma vh0_single (μ : ℂ) (n : ℕ) :
    vh0 μ (Finsupp.single n (1 : ℂ)) = (μ - 2 * (n : ℂ)) • Finsupp.single n (1 : ℂ) := by
  simp [vh0]

lemma vf0_single (n : ℕ) :
    vf0 (Finsupp.single n (1 : ℂ)) = Finsupp.single (n + 1) (1 : ℂ) := by
  simp [vf0]

lemma ve0_single_zero (μ : ℂ) : ve0 μ (Finsupp.single 0 (1 : ℂ)) = 0 := by
  simp [ve0]

lemma ve0_single_succ (μ : ℂ) (n : ℕ) :
    ve0 μ (Finsupp.single (n + 1) (1 : ℂ)) =
      (((n + 1 : ℕ) : ℂ) * (μ - (n : ℂ))) • Finsupp.single n (1 : ℂ) := by
  simp only [ve0, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, one_smul,
    Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  push_cast
  ring_nf

lemma single_eq_smul_single_one (n : ℕ) (b : ℂ) :
    Finsupp.single n b = b • Finsupp.single n (1 : ℂ) := by
  ext k
  simp only [Finsupp.single_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

lemma finsupp_end_ext (A B : Module.End ℂ (ℕ →₀ ℂ))
    (h : ∀ n : ℕ, A (Finsupp.single n (1 : ℂ)) = B (Finsupp.single n (1 : ℂ))) : A = B := by
  refine LinearMap.ext fun v => ?_
  induction v using Finsupp.induction with
  | zero => simp
  | single_add a b f _ _ ih =>
    rw [single_eq_smul_single_one a b, map_add, map_add, map_smul, map_smul, h a, ih]

lemma vh0_apply (μ : ℂ) (u : ℕ →₀ ℂ) (n : ℕ) :
    (vh0 μ u) n = (μ - 2 * (n : ℂ)) * u n := by
  induction u using Finsupp.induction with
  | zero => simp
  | single_add a b f _ _ ih =>
    rw [single_eq_smul_single_one a b, map_add, map_smul, vh0_single,
      Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, ih,
      Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply]
    split_ifs with h
    · subst h; simp; ring
    · simp [h]

lemma vh0_ve0_comm (μ : ℂ) : vh0 μ * ve0 μ = ve0 μ * vh0 μ + (2 : ℂ) • ve0 μ := by
  apply finsupp_end_ext
  intro n
  cases n with
  | zero =>
    simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
      ve0_single_zero, map_zero, vh0_single, map_smul, smul_zero, add_zero]
  | succ k =>
    simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
      ve0_single_succ, map_smul, vh0_single]
    module

lemma vh0_vf0_comm (μ : ℂ) : vh0 μ * vf0 = vf0 * vh0 μ + (-2 : ℂ) • vf0 := by
  apply finsupp_end_ext
  intro n
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
    vf0_single, map_smul, vh0_single]
  push_cast
  module

lemma ve0_vf0_comm (μ : ℂ) : ve0 μ * vf0 = vf0 * ve0 μ + vh0 μ := by
  apply finsupp_end_ext
  intro n
  cases n with
  | zero =>
    simp only [Module.End.mul_apply, LinearMap.add_apply, vf0_single, ve0_single_succ,
      ve0_single_zero, map_zero, vh0_single]
    push_cast
    ring_nf
    module
  | succ k =>
    simp only [Module.End.mul_apply, LinearMap.add_apply, vf0_single, ve0_single_succ,
      map_smul, vh0_single]
    push_cast
    module

lemma sl2_bracket_formula (a₁ b₁ c₁ a₂ b₂ c₂ : ℂ) :
    ⁅a₁ • h0 + b₁ • e0 + c₁ • f0, a₂ • h0 + b₂ • e0 + c₂ • f0⁆ =
      (b₁ * c₂ - c₁ * b₂) • h0 + (2 * (a₁ * b₂ - b₁ * a₂)) • e0 +
        (2 * (c₁ * a₂ - a₁ * c₂)) • f0 := by
  simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, smul_zero, zero_add, add_zero,
    sl2_lie_h_e, sl2_lie_h_f, sl2_lie_e_f]
  have heh : ⁅e0, h0⁆ = (-2 : ℂ) • e0 := by rw [← lie_skew, sl2_lie_h_e]; module
  have hfh : ⁅f0, h0⁆ = (2 : ℂ) • f0 := by rw [← lie_skew, sl2_lie_h_f]; module
  have hfe : ⁅f0, e0⁆ = -h0 := by rw [← lie_skew, sl2_lie_e_f]
  rw [heh, hfh, hfe]
  module

lemma slH_lie (x y : Sl2) : slH ⁅x, y⁆ = slE x * slF y - slF x * slE y := by
  have hx : x = slH x • h0 + slE x • e0 + slF x • f0 := sl2_decomp x
  have hy : y = slH y • h0 + slE y • e0 + slF y • f0 := sl2_decomp y
  have hcoeff : ⁅x, y⁆ = (slE x * slF y - slF x * slE y) • h0 +
      (2 * (slH x * slE y - slE x * slH y)) • e0 +
      (2 * (slF x * slH y - slH x * slF y)) • f0 := by
    conv_lhs => rw [hx, hy]
    exact sl2_bracket_formula _ _ _ _ _ _
  have := congrArg slH hcoeff
  simpa [slH, h0, e0, f0] using this

lemma slE_lie (x y : Sl2) : slE ⁅x, y⁆ = 2 * (slH x * slE y - slE x * slH y) := by
  have hx : x = slH x • h0 + slE x • e0 + slF x • f0 := sl2_decomp x
  have hy : y = slH y • h0 + slE y • e0 + slF y • f0 := sl2_decomp y
  have hcoeff : ⁅x, y⁆ = (slE x * slF y - slF x * slE y) • h0 +
      (2 * (slH x * slE y - slE x * slH y)) • e0 +
      (2 * (slF x * slH y - slH x * slF y)) • f0 := by
    conv_lhs => rw [hx, hy]
    exact sl2_bracket_formula _ _ _ _ _ _
  have := congrArg slE hcoeff
  simpa [slE, h0, e0, f0] using this

lemma slF_lie (x y : Sl2) : slF ⁅x, y⁆ = 2 * (slF x * slH y - slH x * slF y) := by
  have hx : x = slH x • h0 + slE x • e0 + slF x • f0 := sl2_decomp x
  have hy : y = slH y • h0 + slE y • e0 + slF y • f0 := sl2_decomp y
  have hcoeff : ⁅x, y⁆ = (slE x * slF y - slF x * slE y) • h0 +
      (2 * (slH x * slE y - slE x * slH y)) • e0 +
      (2 * (slF x * slH y - slH x * slF y)) • f0 := by
    conv_lhs => rw [hx, hy]
    exact sl2_bracket_formula _ _ _ _ _ _
  have := congrArg slF hcoeff
  simpa [slF, h0, e0, f0] using this

noncomputable def vermaEnd (μ : ℂ) (x : Sl2) : Module.End ℂ (Verma μ) :=
  let op : Module.End ℂ (ℕ →₀ ℂ) := slH x • vh0 μ + slE x • ve0 μ + slF x • vf0
  (vermaEquiv μ).symm.toLinearMap ∘ₗ op ∘ₗ (vermaEquiv μ).toLinearMap

lemma vermaEnd_apply (μ : ℂ) (x : Sl2) (v : Verma μ) :
    vermaEnd μ x v =
      (vermaEquiv μ).symm ((slH x • vh0 μ + slE x • ve0 μ + slF x • vf0) (vermaEquiv μ v)) :=
  rfl

lemma vermaEnd_add (μ : ℂ) (x y : Sl2) : vermaEnd μ (x + y) = vermaEnd μ x + vermaEnd μ y := by
  refine LinearMap.ext fun v => (vermaEquiv μ).injective ?_
  simp only [vermaEnd_apply, LinearEquiv.apply_symm_apply, LinearMap.add_apply, map_add,
    slH_add, slE_add, slF_add, add_smul]
  module

lemma vermaEnd_smul (μ : ℂ) (c : ℂ) (x : Sl2) : vermaEnd μ (c • x) = c • vermaEnd μ x := by
  refine LinearMap.ext fun v => (vermaEquiv μ).injective ?_
  simp only [vermaEnd_apply, LinearEquiv.apply_symm_apply, LinearMap.smul_apply,
    LinearMap.add_apply, map_smul, slH_smul, slE_smul, slF_smul]
  simp only [mul_smul]
  module

lemma vermaEnd_lie (μ : ℂ) (x y : Sl2) :
    vermaEnd μ ⁅x, y⁆ = vermaEnd μ x * vermaEnd μ y - vermaEnd μ y * vermaEnd μ x := by
  refine LinearMap.ext fun v => (vermaEquiv μ).injective ?_
  simp only [vermaEnd_apply, LinearEquiv.apply_symm_apply, LinearMap.sub_apply,
    Module.End.mul_apply, map_sub, slH_lie, slE_lie, slF_lie]
  set X := slH x • vh0 μ + slE x • ve0 μ + slF x • vf0
  set Y := slH y • vh0 μ + slE y • ve0 μ + slF y • vf0
  have hXY : (slE x * slF y - slF x * slE y) • vh0 μ +
      (2 * (slH x * slE y - slE x * slH y)) • ve0 μ +
      (2 * (slF x * slH y - slH x * slF y)) • vf0 = X * Y - Y * X := by
    dsimp [X, Y]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
    rw [vh0_ve0_comm μ, vh0_vf0_comm μ, ve0_vf0_comm μ]
    module
  change ((slE x * slF y - slF x * slE y) • vh0 μ +
      (2 * (slH x * slE y - slE x * slH y)) • ve0 μ +
      (2 * (slF x * slH y - slH x * slF y)) • vf0) (vermaEquiv μ v) =
    X (Y (vermaEquiv μ v)) - Y (X (vermaEquiv μ v))
  rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← LinearMap.sub_apply, ← hXY]

noncomputable instance (μ : ℂ) : Bracket Sl2 (Verma μ) := ⟨fun x m => vermaEnd μ x m⟩

noncomputable instance (μ : ℂ) : LieRingModule Sl2 (Verma μ) where
  add_lie x y m := by
    change vermaEnd μ (x + y) m = vermaEnd μ x m + vermaEnd μ y m
    rw [vermaEnd_add]
    rfl
  lie_add x m n := by
    change vermaEnd μ x (m + n) = vermaEnd μ x m + vermaEnd μ x n
    exact map_add _ m n
  leibniz_lie x y m := by
    change vermaEnd μ x (vermaEnd μ y m) =
      vermaEnd μ ⁅x, y⁆ m + vermaEnd μ y (vermaEnd μ x m)
    rw [vermaEnd_lie]
    simp only [LinearMap.sub_apply, Module.End.mul_apply]
    abel

noncomputable instance (μ : ℂ) : LieModule ℂ Sl2 (Verma μ) where
  smul_lie c x m := by
    change vermaEnd μ (c • x) m = c • vermaEnd μ x m
    rw [vermaEnd_smul]
    rfl
  lie_smul c x m := by
    change vermaEnd μ x (c • m) = c • vermaEnd μ x m
    exact map_smul _ c m

lemma slH_h0 : slH h0 = 1 := by simp [slH, h0]
lemma slE_h0 : slE h0 = 0 := by simp [slE, h0]
lemma slF_h0 : slF h0 = 0 := by simp [slF, h0]
lemma slH_e0 : slH e0 = 0 := by simp [slH, e0]
lemma slE_e0 : slE e0 = 1 := by simp [slE, e0]
lemma slF_e0 : slF e0 = 0 := by simp [slF, e0]
lemma slH_f0 : slH f0 = 0 := by simp [slH, f0]
lemma slE_f0 : slE f0 = 0 := by simp [slE, f0]
lemma slF_f0 : slF f0 = 1 := by simp [slF, f0]

lemma verma_h0_single (μ : ℂ) (n : ℕ) :
    ⁅h0, vermaSingle μ n 1⁆ = (μ - 2 * (n : ℂ)) • vermaSingle μ n 1 := by
  apply (vermaEquiv μ).injective
  change vermaEquiv μ (vermaEnd μ h0 (vermaSingle μ n 1)) = _
  rw [vermaEnd_apply, LinearEquiv.apply_symm_apply]
  simp only [slH_h0, slE_h0, slF_h0, one_smul, zero_smul, add_zero, vermaSingle,
    LinearEquiv.apply_symm_apply, vh0_single, map_smul]

lemma verma_f0_single (μ : ℂ) (n : ℕ) :
    ⁅f0, vermaSingle μ n 1⁆ = vermaSingle μ (n + 1) 1 := by
  apply (vermaEquiv μ).injective
  change vermaEquiv μ (vermaEnd μ f0 (vermaSingle μ n 1)) = _
  rw [vermaEnd_apply, LinearEquiv.apply_symm_apply]
  simp only [slH_f0, slE_f0, slF_f0, zero_smul, add_zero, zero_add, one_smul, vermaSingle,
    LinearEquiv.apply_symm_apply, vf0_single]

lemma verma_e0_single_zero (μ : ℂ) : ⁅e0, vermaSingle μ 0 1⁆ = 0 := by
  apply (vermaEquiv μ).injective
  change vermaEquiv μ (vermaEnd μ e0 (vermaSingle μ 0 1)) = _
  rw [vermaEnd_apply, LinearEquiv.apply_symm_apply]
  simp only [slH_e0, slE_e0, slF_e0, zero_smul, zero_add, add_zero, one_smul, vermaSingle,
    LinearEquiv.apply_symm_apply, ve0_single_zero, map_zero]

lemma verma_e0_single_succ (μ : ℂ) (n : ℕ) :
    ⁅e0, vermaSingle μ (n + 1) 1⁆ =
      (((n + 1 : ℕ) : ℂ) * (μ - (n : ℂ))) • vermaSingle μ n 1 := by
  apply (vermaEquiv μ).injective
  change vermaEquiv μ (vermaEnd μ e0 (vermaSingle μ (n + 1) 1)) = _
  rw [vermaEnd_apply, LinearEquiv.apply_symm_apply]
  simp only [slH_e0, slE_e0, slF_e0, zero_smul, zero_add, add_zero, one_smul, vermaSingle,
    LinearEquiv.apply_symm_apply, ve0_single_succ, map_smul]

noncomputable def vermaV0 (μ : ℂ) : Verma μ := vermaSingle μ 0 1

lemma ueaAction_iota {V : Type*} [AddCommGroup V] [Module ℂ V]
    [LieRingModule Sl2 V] [LieModule ℂ Sl2 V] (x : Sl2) (v : V) :
    OMA.S_mo_419145.ueaAction Sl2 V (UniversalEnvelopingAlgebra.ι ℂ x) v = ⁅x, v⁆ := by
  simp [OMA.S_mo_419145.ueaAction]

lemma verma_f0_pow_v0 (μ : ℂ) (n : ℕ) :
    ((OMA.S_mo_419145.ueaAction Sl2 (Verma μ) (UniversalEnvelopingAlgebra.ι ℂ f0)) ^ n)
        (vermaV0 μ) = vermaSingle μ n 1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, ueaAction_iota, verma_f0_single]

lemma verma_lmap_ext {μ : ℂ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    (A B : Verma μ →ₗ[ℂ] M)
    (h : ∀ n : ℕ, A (vermaSingle μ n 1) = B (vermaSingle μ n 1)) : A = B := by
  refine LinearMap.ext fun v => ?_
  rw [← (vermaEquiv μ).symm_apply_apply v]
  generalize vermaEquiv μ v = u
  induction u using Finsupp.induction with
  | zero => simp
  | single_add a b f _ _ ih =>
    have hs : (vermaEquiv μ).symm (Finsupp.single a b + f) =
        b • vermaSingle μ a 1 + (vermaEquiv μ).symm f := by
      apply (vermaEquiv μ).injective
      have hs1 : vermaEquiv μ (vermaSingle μ a 1) = Finsupp.single a 1 := by simp [vermaSingle]
      rw [LinearEquiv.apply_symm_apply, map_add, map_smul, hs1, LinearEquiv.apply_symm_apply,
        Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hs, map_add, map_add, map_smul, map_smul, h a, ih]

lemma verma_center_act (μ : ℂ)
    (z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ Sl2)) :
    ∀ w : Verma μ,
      OMA.S_mo_419145.ueaAction Sl2 (Verma μ) z.1 w =
        vermaCoeff (OMA.S_mo_419145.ueaAction Sl2 (Verma μ) z.1 (vermaV0 μ)) 0 • w := by
  set act := OMA.S_mo_419145.ueaAction Sl2 (Verma μ)
  set u : Verma μ := act z.1 (vermaV0 μ)
  have hu_eig : ⁅h0, u⁆ = μ • u := by
    have hcomm : z.1 * UniversalEnvelopingAlgebra.ι ℂ h0 =
        UniversalEnvelopingAlgebra.ι ℂ h0 * z.1 :=
      (Subalgebra.mem_center_iff.mp z.2 _).symm
    have heq := congrArg (fun a => act a (vermaV0 μ)) hcomm
    simp only [map_mul, Module.End.mul_apply] at heq
    have h1 : (act (UniversalEnvelopingAlgebra.ι ℂ h0)) (vermaV0 μ) = μ • vermaV0 μ := by
      rw [ueaAction_iota]
      simpa [vermaV0] using verma_h0_single μ 0
    have h2 : (act (UniversalEnvelopingAlgebra.ι ℂ h0)) u = ⁅h0, u⁆ := ueaAction_iota h0 u
    rw [h1, h2, map_smul] at heq
    exact heq.symm
  have hu_basis : u = vermaCoeff u 0 • vermaV0 μ := by
    apply verma_ext
    intro n
    by_cases hn : n = 0
    · subst hn; simp [vermaV0, vermaCoeff_smul, vermaCoeff_single]
    · have h1 := congrArg (fun v : Verma μ => vermaCoeff v n) hu_eig
      have h2 : vermaCoeff ⁅h0, u⁆ n = (vh0 μ (vermaEquiv μ u)) n := by
        change vermaEquiv μ (vermaEnd μ h0 u) n = _
        rw [vermaEnd_apply, LinearEquiv.apply_symm_apply]
        simp [slH_h0, slE_h0, slF_h0]
      rw [h2, vh0_apply, vermaCoeff_smul] at h1
      change (μ - 2 * (n : ℂ)) * vermaCoeff u n = μ * vermaCoeff u n at h1
      have h3 : (2 * (n : ℂ)) * vermaCoeff u n = 0 := by linear_combination -h1
      have h2n : (2 * (n : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hn)
      have hun : vermaCoeff u n = 0 := (mul_eq_zero.mp h3).resolve_left h2n
      rw [hun, vermaCoeff_smul]
      simp [vermaV0, vermaCoeff_single, Ne.symm hn]
  have hsingle : ∀ n : ℕ, act z.1 (vermaSingle μ n 1) =
      vermaCoeff u 0 • vermaSingle μ n 1 := by
    intro n
    rw [← verma_f0_pow_v0 μ n]
    have hcomm_f : z.1 * UniversalEnvelopingAlgebra.ι ℂ f0 =
        UniversalEnvelopingAlgebra.ι ℂ f0 * z.1 :=
      (Subalgebra.mem_center_iff.mp z.2 _).symm
    have hcomm_act : act z.1 * act (UniversalEnvelopingAlgebra.ι ℂ f0) =
        act (UniversalEnvelopingAlgebra.ι ℂ f0) * act z.1 := by
      rw [← map_mul, ← map_mul, hcomm_f]
    have hcomm_pow : act z.1 * (act (UniversalEnvelopingAlgebra.ι ℂ f0)) ^ n =
        (act (UniversalEnvelopingAlgebra.ι ℂ f0)) ^ n * act z.1 :=
      Commute.pow_right hcomm_act n
    have h4 := congrArg (fun f : Module.End ℂ (Verma μ) => f (vermaV0 μ)) hcomm_pow
    simp only [Module.End.mul_apply] at h4
    rw [h4]
    change ((act (UniversalEnvelopingAlgebra.ι ℂ f0)) ^ n) u = _
    rw [hu_basis, map_smul]
    simp only [act, vermaV0, vermaCoeff_smul, vermaCoeff_single]
    norm_num
  intro w
  change act z.1 w = (vermaCoeff u 0 • (1 : Module.End ℂ (Verma μ))) w
  refine LinearMap.congr_fun ?_ w
  let e := (vermaEquiv μ).toLinearMap
  let ei := (vermaEquiv μ).symm.toLinearMap
  have h0 : e ∘ₗ act z.1 ∘ₗ ei = e ∘ₗ (vermaCoeff u 0 • (1 : Module.End ℂ (Verma μ))) ∘ₗ ei := by
    apply finsupp_end_ext
    intro n
    change vermaEquiv μ (act z.1 (vermaSingle μ n 1)) =
      vermaEquiv μ ((vermaCoeff u 0 • (1 : Module.End ℂ (Verma μ))) (vermaSingle μ n 1))
    rw [hsingle n]
    rfl
  refine LinearMap.ext fun v => (vermaEquiv μ).injective ?_
  have hv := LinearMap.congr_fun h0 (vermaEquiv μ v)
  simpa [e, ei] using hv

noncomputable def chiVerma (μ : ℂ) :
    Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ Sl2) →ₐ[ℂ] ℂ where
  toFun z := vermaCoeff (OMA.S_mo_419145.ueaAction Sl2 (Verma μ) z.1 (vermaV0 μ)) 0
  map_one' := by simp [vermaV0, vermaCoeff_single]
  map_mul' z₁ z₂ := by
    simp only [Subalgebra.coe_mul, map_mul, Module.End.mul_apply]
    have h2 := verma_center_act μ z₂ (vermaV0 μ)
    rw [h2, map_smul]
    simp only [vermaCoeff_smul, vermaV0, vermaCoeff_single]
    norm_num [mul_comm]
  map_zero' := by simp [vermaCoeff_zero]
  map_add' z₁ z₂ := by simp [vermaCoeff_add]
  commutes' r := by
    simp only [Algebra.algebraMap_eq_smul_one, Subalgebra.coe_smul, OneMemClass.coe_one,
      map_smul, map_one, LinearMap.smul_apply, Module.End.one_apply, vermaCoeff_smul,
      vermaV0, vermaCoeff_single, Algebra.algebraMap_self, RingHom.id_apply]
    norm_num

noncomputable def wPos : LieModule.Weight ℂ (↥H0) Sl2 where
  toFun := alpha0
  genWeightSpace_ne_bot' := by
    intro hbot
    have he_ws : e0 ∈ LieModule.weightSpace Sl2 alpha0 := by
      rw [LieModule.mem_weightSpace]
      intro x
      rcases (mem_H0_iff x.1).mp x.2 with ⟨c, hc⟩
      have hx0 : x.1.1 0 0 = c := by
        have := congrArg (fun m : Sl2 => m.1 0 0) hc
        simpa [h0] using this
      change ⁅x.1, e0⁆ = alpha0 x • e0
      rw [hc]
      simp only [smul_lie, sl2_lie_h_e, alpha0, LinearMap.coe_mk, AddHom.coe_mk, hx0,
        smul_smul]
      ring_nf
    have he_gws := LieModule.weightSpace_le_genWeightSpace Sl2 alpha0 he_ws
    rw [hbot] at he_gws
    have he0 : e0 = 0 := he_gws
    have h01 := congrArg (fun m : Sl2 => m.1 0 1) he0
    norm_num [e0] at h01

lemma wPos_isNonZero : wPos.IsNonZero := by
  intro hz
  have h1 : (wPos : ↥H0 → ℂ) h0H = 0 := congrFun hz h0H
  change alpha0 h0H = 0 at h1
  rw [alpha0_h0H] at h1
  norm_num at h1

noncomputable def alphaPosRoot : ↥H0.root :=
  ⟨wPos, Finset.mem_filter.mpr ⟨Finset.mem_univ wPos, wPos_isNonZero⟩⟩

lemma root_h0H_cases (i : ↥H0.root) :
    LieModule.Weight.toLinear ℂ (↥H0) Sl2 i.1 h0H = 2 ∨
      LieModule.Weight.toLinear ℂ (↥H0) Sl2 i.1 h0H = -2 := by
  set μ : ℂ := i.1 h0H
  have hne : LieModule.genWeightSpace Sl2 i.1 ≠ ⊥ := i.1.genWeightSpace_ne_bot'
  have hv_ex : ∃ v ∈ LieModule.genWeightSpace Sl2 i.1, v ≠ 0 := by
    by_contra h
    push Not at h
    apply hne
    rw [eq_bot_iff]
    intro v hv
    rw [h v hv]
    exact (⊥ : LieSubmodule ℂ (↥H0) Sl2).zero_mem
  rcases hv_ex with ⟨v, hv_gws, hv0⟩
  rw [LieModule.mem_genWeightSpace] at hv_gws
  rcases hv_gws h0H with ⟨k, hk⟩
  set T : Module.End ℂ Sl2 := LieModule.toEnd ℂ (↥H0) Sl2 h0H - μ • 1
  have hT_pow : ∀ n : ℕ, ∀ a b c : ℂ,
      (T ^ n) (a • h0 + b • e0 + c • f0) =
        (a * (-μ) ^ n) • h0 + (b * (2 - μ) ^ n) • e0 + (c * (-2 - μ) ^ n) • f0 := by
    intro n
    induction n with
    | zero =>
      intro a b c
      simp
    | succ m ih =>
      intro a b c
      rw [pow_succ', Module.End.mul_apply, ih]
      have hTh : T h0 = (-μ) • h0 := by
        simp [T, h0H, lie_self]
      have hTe : T e0 = (2 - μ) • e0 := by
        simp [T, h0H, sl2_lie_h_e, sub_smul]
      have hTf : T f0 = (-2 - μ) • f0 := by
        simp [T, h0H, sl2_lie_h_f, sub_smul, neg_smul]
      simp only [map_add, map_smul, hTh, hTe, hTf, smul_smul, pow_succ]
      congr 1
      · congr 1
        · congr 1; ring
        · congr 1; ring
      · congr 1; ring
  set a := v.1 0 0
  set b := v.1 0 1
  set c := v.1 1 0
  have hv_eq : v = a • h0 + b • e0 + c • f0 := sl2_decomp v
  rw [hv_eq, hT_pow] at hk
  have h00 := congrArg (fun m : Sl2 => m.1 0 0) hk
  have h01 := congrArg (fun m : Sl2 => m.1 0 1) hk
  have h10 := congrArg (fun m : Sl2 => m.1 1 0) hk
  norm_num [h0, e0, f0] at h00 h01 h10
  by_cases hm0 : μ = 0
  · exfalso
    have hnz : i.1.IsNonZero := (Finset.mem_filter.mp i.2).2
    apply hnz
    funext x
    have hx : x = (x.1.1 0 0) • h0H := mem_H0_eq_smul x
    have hl : i.1 x = LieModule.Weight.toLinear ℂ (↥H0) Sl2 i.1 x := rfl
    rw [hl, hx, map_smul, smul_eq_mul]
    change (x.1.1 0 0) * μ = 0
    rw [hm0, mul_zero]
  · by_cases hm2 : μ = 2
    · exact Or.inl hm2
    · by_cases hm2n : μ = -2
      · exact Or.inr hm2n
      · exfalso
        have ha : a = 0 := by
          rcases h00 with ha0 | ⟨hμ, _⟩
          · exact ha0
          · exact absurd hμ hm0
        have hb : b = 0 := by
          rcases h01 with hb0 | ⟨hμ, _⟩
          · exact hb0
          · exact absurd (by linear_combination -hμ) hm2
        have hc : c = 0 := by
          rcases h10 with hc0 | ⟨hμ, _⟩
          · exact hc0
          · exact absurd (by linear_combination -hμ) hm2n
        apply hv0
        rw [hv_eq, ha, hb, hc]
        simp

lemma root_eq_pos_or_neg (i : ↥H0.root) :
    (LieAlgebra.IsKilling.rootSystem H0).root i = (LieAlgebra.IsKilling.rootSystem H0).root alphaPosRoot ∨
      -(LieAlgebra.IsKilling.rootSystem H0).root i = (LieAlgebra.IsKilling.rootSystem H0).root alphaPosRoot := by
  change LieModule.Weight.toLinear ℂ (↥H0) Sl2 i.1 = alpha0 ∨
    -LieModule.Weight.toLinear ℂ (↥H0) Sl2 i.1 = alpha0
  rcases root_h0H_cases i with h2 | hm2
  · left
    ext x
    rw [mem_H0_eq_smul x, map_smul, map_smul, h2, alpha0_h0H]
  · right
    ext x
    simp only [LinearMap.neg_apply]
    rw [mem_H0_eq_smul x, map_smul, map_smul, hm2, alpha0_h0H]
    ring

noncomputable def b0 : (LieAlgebra.IsKilling.rootSystem H0).Base where
  support := {alphaPosRoot}
  linearIndepOn_root := by
    rw [Finset.coe_singleton, linearIndepOn_iff]
    intro l hl hsum
    have hsupp : (l.support : Set _) ⊆ ({alphaPosRoot} : Set _) := hl
    have hl0 : Finsupp.linearCombination ℂ (LieAlgebra.IsKilling.rootSystem H0).root l =
        l alphaPosRoot • (LieAlgebra.IsKilling.rootSystem H0).root alphaPosRoot := by
      rw [Finsupp.linearCombination_apply, Finsupp.sum]
      refine Finset.sum_eq_single alphaPosRoot ?_ ?_
      · intro b hb hba; exfalso; exact hba (Set.mem_singleton_iff.mp (hsupp hb))
      · intro hnot; simp [Finsupp.notMem_support_iff.mp hnot]
    rw [hl0] at hsum
    have hval := LinearMap.congr_fun hsum h0H
    simp only [LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at hval
    have hr : (LieAlgebra.IsKilling.rootSystem H0).root alphaPosRoot h0H = 2 := by
      change alpha0 h0H = 2; exact alpha0_h0H
    rw [hr] at hval
    have hla : l alphaPosRoot = 0 := (mul_eq_zero.mp hval).resolve_right (by norm_num)
    ext x
    by_cases hx : x = alphaPosRoot
    · subst hx; exact hla
    · exact Finsupp.notMem_support_iff.mp fun hmem => hx (Set.mem_singleton_iff.mp (hsupp hmem))
  linearIndepOn_coroot := by
    set P := LieAlgebra.IsKilling.rootSystem H0
    rw [Finset.coe_singleton, linearIndepOn_iff]
    intro l hl hsum
    have hsupp : (l.support : Set _) ⊆ ({alphaPosRoot} : Set _) := hl
    have hl0 : Finsupp.linearCombination ℂ P.coroot l = l alphaPosRoot • P.coroot alphaPosRoot := by
      rw [Finsupp.linearCombination_apply, Finsupp.sum]
      refine Finset.sum_eq_single alphaPosRoot ?_ ?_
      · intro b hb hba; exfalso; exact hba (Set.mem_singleton_iff.mp (hsupp hb))
      · intro hnot; simp [Finsupp.notMem_support_iff.mp hnot]
    rw [hl0] at hsum
    have hc_ne : P.coroot alphaPosRoot ≠ 0 := by
      intro hc0
      have hpair := P.root_coroot_two alphaPosRoot
      rw [hc0, map_zero] at hpair
      norm_num at hpair
    have hla : l alphaPosRoot = 0 := (smul_eq_zero.mp hsum).resolve_right hc_ne
    ext x
    by_cases hx : x = alphaPosRoot
    · subst hx; exact hla
    · exact Finsupp.notMem_support_iff.mp fun hmem => hx (Set.mem_singleton_iff.mp (hsupp hmem))
  root_mem_or_neg_mem i := by
    rcases root_eq_pos_or_neg i with h | h
    · left; rw [h]; exact AddSubmonoid.subset_closure (Set.mem_image_of_mem _ (Finset.mem_singleton_self alphaPosRoot))
    · right; rw [h]; exact AddSubmonoid.subset_closure (Set.mem_image_of_mem _ (Finset.mem_singleton_self alphaPosRoot))
  coroot_mem_or_neg_mem i := by
    set P := LieAlgebra.IsKilling.rootSystem H0
    set r0 := (P.coroot alphaPosRoot).1.1 0 0
    set r := (P.coroot i).1.1 0 0
    have hc0 : P.coroot alphaPosRoot = r0 • h0H := mem_H0_eq_smul _
    have hci : P.coroot i = r • h0H := mem_H0_eq_smul _
    have hp0 : r0 * (P.toLinearMap (P.root alphaPosRoot)) h0H = 2 := by
      have hpair := P.root_coroot_two alphaPosRoot
      rw [hc0, map_smul, smul_eq_mul] at hpair
      exact hpair
    have hv_ne : (P.toLinearMap (P.root alphaPosRoot)) h0H ≠ 0 := by
      intro hv0; rw [hv0, mul_zero] at hp0; norm_num at hp0
    have hpi : r * (P.toLinearMap (P.root i)) h0H = 2 := by
      have hpair := P.root_coroot_two i
      rw [hci, map_smul, smul_eq_mul] at hpair
      exact hpair
    rcases root_eq_pos_or_neg i with h | h
    · left
      rw [h] at hpi
      have hr : r = r0 := by
        apply mul_right_cancel₀ hv_ne
        rw [hpi, hp0]
      have hceq : P.coroot i = P.coroot alphaPosRoot := by rw [hci, hc0, hr]
      rw [hceq]
      exact AddSubmonoid.subset_closure (Set.mem_image_of_mem _ (Finset.mem_singleton_self alphaPosRoot))
    · right
      have hneg : P.root i = -P.root alphaPosRoot := neg_eq_iff_eq_neg.mp h
      rw [hneg, map_neg, LinearMap.neg_apply, mul_neg] at hpi
      have hr : -r = r0 := by
        apply mul_right_cancel₀ hv_ne
        rw [neg_mul, hpi, hp0]
      have hceq : -P.coroot i = P.coroot alphaPosRoot := by
        rw [hci, hc0, ← neg_smul, hr]
      rw [hceq]
      exact AddSubmonoid.subset_closure (Set.mem_image_of_mem _ (Finset.mem_singleton_self alphaPosRoot))

local instance : LieRing (UniversalEnvelopingAlgebra ℂ Sl2) := LieRing.ofAssociativeRing
local instance : LieAlgebra ℂ (UniversalEnvelopingAlgebra ℂ Sl2) := LieAlgebra.ofAssociativeAlgebra
local instance (S : Subalgebra ℂ (UniversalEnvelopingAlgebra ℂ Sl2)) : LieRing ↥S :=
  LieRing.ofAssociativeRing
local instance (S : Subalgebra ℂ (UniversalEnvelopingAlgebra ℂ Sl2)) : LieAlgebra ℂ ↥S :=
  LieAlgebra.ofAssociativeAlgebra

lemma uea_iota_lie (x y : Sl2) :
    UniversalEnvelopingAlgebra.ι ℂ ⁅x, y⁆ =
      UniversalEnvelopingAlgebra.ι ℂ x * UniversalEnvelopingAlgebra.ι ℂ y -
        UniversalEnvelopingAlgebra.ι ℂ y * UniversalEnvelopingAlgebra.ι ℂ x := by
  exact LieHom.map_lie (UniversalEnvelopingAlgebra.ι ℂ) x y

lemma uea_subalgebra_eq_top (S : Subalgebra ℂ (UniversalEnvelopingAlgebra ℂ Sl2))
    (hh : UniversalEnvelopingAlgebra.ι ℂ h0 ∈ S)
    (he : UniversalEnvelopingAlgebra.ι ℂ e0 ∈ S)
    (hf : UniversalEnvelopingAlgebra.ι ℂ f0 ∈ S) : S = ⊤ := by
  have hmem : ∀ x : Sl2, UniversalEnvelopingAlgebra.ι ℂ x ∈ S := by
    intro x
    rw [sl2_decomp x]
    simp only [map_add, map_smul]
    exact S.add_mem (S.add_mem (S.smul_mem hh _) (S.smul_mem he _)) (S.smul_mem hf _)
  let f : Sl2 →ₗ⁅ℂ⁆ S :=
    { toFun := fun x => ⟨UniversalEnvelopingAlgebra.ι ℂ x, hmem x⟩
      map_add' := fun x y => Subtype.ext (map_add _ x y)
      map_smul' := fun c x => Subtype.ext (map_smul _ c x)
      map_lie' := fun {x y} => Subtype.ext (uea_iota_lie x y) }
  let F := UniversalEnvelopingAlgebra.lift ℂ f
  have hcomp : S.val.comp F = AlgHom.id ℂ (UniversalEnvelopingAlgebra ℂ Sl2) := by
    apply UniversalEnvelopingAlgebra.hom_ext
    ext x
    simp [F, f]
  rw [eq_top_iff]
  intro a _
  have ha := AlgHom.congr_fun hcomp a
  simp only [AlgHom.comp_apply, AlgHom.id_apply, Subalgebra.coe_val] at ha
  rw [← ha]
  exact (F a).2

noncomputable def uh0 : UniversalEnvelopingAlgebra ℂ Sl2 := UniversalEnvelopingAlgebra.ι ℂ h0
noncomputable def ue0 : UniversalEnvelopingAlgebra ℂ Sl2 := UniversalEnvelopingAlgebra.ι ℂ e0
noncomputable def uf0 : UniversalEnvelopingAlgebra ℂ Sl2 := UniversalEnvelopingAlgebra.ι ℂ f0

lemma ue_uf_comm : ue0 * uf0 = uf0 * ue0 + uh0 := by
  have h := uea_iota_lie e0 f0
  rw [sl2_lie_e_f] at h
  change uh0 = ue0 * uf0 - uf0 * ue0 at h
  calc
    ue0 * uf0 = (ue0 * uf0 - uf0 * ue0) + uf0 * ue0 := by abel
    _ = uh0 + uf0 * ue0 := by rw [← h]
    _ = uf0 * ue0 + uh0 := by abel

lemma uh_ue_comm : uh0 * ue0 = ue0 * uh0 + (2 : ℂ) • ue0 := by
  have h := uea_iota_lie h0 e0
  rw [sl2_lie_h_e, map_smul] at h
  change (2 : ℂ) • ue0 = uh0 * ue0 - ue0 * uh0 at h
  calc
    uh0 * ue0 = (uh0 * ue0 - ue0 * uh0) + ue0 * uh0 := by abel
    _ = (2 : ℂ) • ue0 + ue0 * uh0 := by rw [← h]
    _ = ue0 * uh0 + (2 : ℂ) • ue0 := by abel

lemma uh_uf_comm : uh0 * uf0 = uf0 * uh0 + (-2 : ℂ) • uf0 := by
  have h := uea_iota_lie h0 f0
  rw [sl2_lie_h_f, map_smul] at h
  change (-2 : ℂ) • uf0 = uh0 * uf0 - uf0 * uh0 at h
  calc
    uh0 * uf0 = (uh0 * uf0 - uf0 * uh0) + uf0 * uh0 := by abel
    _ = (-2 : ℂ) • uf0 + uf0 * uh0 := by rw [← h]
    _ = uf0 * uh0 + (-2 : ℂ) • uf0 := by abel

lemma ue_uh_comm : ue0 * uh0 = uh0 * ue0 - (2 : ℂ) • ue0 :=
  eq_sub_of_add_eq uh_ue_comm.symm

lemma uf_uh_comm : uf0 * uh0 = uh0 * uf0 + (2 : ℂ) • uf0 := by
  have h := uh_uf_comm
  calc
    uf0 * uh0 = uf0 * uh0 + (-2 : ℂ) • uf0 + (2 : ℂ) • uf0 := by module
    _ = uh0 * uf0 + (2 : ℂ) • uf0 := by rw [← h]

noncomputable def casimirU : UniversalEnvelopingAlgebra ℂ Sl2 :=
  uh0 ^ 2 + (2 : ℂ) • uh0 + (4 : ℂ) • (uf0 * ue0)

lemma casimirU_comm_h : uh0 * casimirU = casimirU * uh0 := by
  dsimp [casimirU]
  simp only [mul_add, add_mul, sq, mul_smul_comm, smul_mul_assoc, mul_assoc]
  have h1 : uh0 * (uf0 * ue0) = uf0 * (ue0 * uh0) := by
    calc
      uh0 * (uf0 * ue0) = (uh0 * uf0) * ue0 := (mul_assoc _ _ _).symm
      _ = (uf0 * uh0 + (-2 : ℂ) • uf0) * ue0 := by rw [uh_uf_comm]
      _ = uf0 * (uh0 * ue0) + (-2 : ℂ) • (uf0 * ue0) := by
          simp only [add_mul, smul_mul_assoc, mul_assoc]
      _ = uf0 * (ue0 * uh0 + (2 : ℂ) • ue0) + (-2 : ℂ) • (uf0 * ue0) := by rw [uh_ue_comm]
      _ = uf0 * (ue0 * uh0) + (2 : ℂ) • (uf0 * ue0) + (-2 : ℂ) • (uf0 * ue0) := by
          simp only [mul_add, mul_smul_comm]
      _ = uf0 * (ue0 * uh0) := by module
  rw [h1]

lemma casimirU_comm_e : ue0 * casimirU = casimirU * ue0 := by
  dsimp [casimirU]
  have hsq : ue0 * (uh0 ^ 2) = uh0 ^ 2 * ue0 - (4 : ℂ) • (uh0 * ue0) + (4 : ℂ) • ue0 := by
    calc
      ue0 * (uh0 ^ 2) = (ue0 * uh0) * uh0 := by rw [sq, mul_assoc]
      _ = (uh0 * ue0 - (2 : ℂ) • ue0) * uh0 := by rw [ue_uh_comm]
      _ = uh0 * (ue0 * uh0) - (2 : ℂ) • (ue0 * uh0) := by
          simp only [sub_mul, smul_mul_assoc, mul_assoc]
      _ = uh0 * (uh0 * ue0 - (2 : ℂ) • ue0) - (2 : ℂ) • (uh0 * ue0 - (2 : ℂ) • ue0) := by
          rw [ue_uh_comm]
      _ = uh0 ^ 2 * ue0 - (4 : ℂ) • (uh0 * ue0) + (4 : ℂ) • ue0 := by
          simp only [mul_sub, mul_smul_comm, smul_sub, smul_smul, sq, mul_assoc]
          module
  have hlin : ue0 * ((2 : ℂ) • uh0) = (2 : ℂ) • (uh0 * ue0) - (4 : ℂ) • ue0 := by
    rw [mul_smul_comm, ue_uh_comm, smul_sub, smul_smul]
    norm_num
  have hfe : ue0 * ((4 : ℂ) • (uf0 * ue0)) = (4 : ℂ) • ((uf0 * ue0) * ue0) + (4 : ℂ) • (uh0 * ue0) := by
    calc
      ue0 * ((4 : ℂ) • (uf0 * ue0)) = (4 : ℂ) • ((ue0 * uf0) * ue0) := by
          rw [mul_smul_comm, mul_assoc]
      _ = (4 : ℂ) • ((uf0 * ue0 + uh0) * ue0) := by rw [ue_uf_comm]
      _ = (4 : ℂ) • ((uf0 * ue0) * ue0) + (4 : ℂ) • (uh0 * ue0) := by
          simp only [add_mul, smul_add]
  simp only [mul_add, add_mul, smul_mul_assoc]
  rw [hsq, hlin, hfe]
  module

lemma casimirU_comm_f : uf0 * casimirU = casimirU * uf0 := by
  dsimp [casimirU]
  have hsq : uf0 * (uh0 ^ 2) = uh0 ^ 2 * uf0 + (4 : ℂ) • (uh0 * uf0) + (4 : ℂ) • uf0 := by
    calc
      uf0 * (uh0 ^ 2) = (uf0 * uh0) * uh0 := by rw [sq, mul_assoc]
      _ = (uh0 * uf0 + (2 : ℂ) • uf0) * uh0 := by rw [uf_uh_comm]
      _ = uh0 * (uf0 * uh0) + (2 : ℂ) • (uf0 * uh0) := by
          simp only [add_mul, smul_mul_assoc, mul_assoc]
      _ = uh0 * (uh0 * uf0 + (2 : ℂ) • uf0) + (2 : ℂ) • (uh0 * uf0 + (2 : ℂ) • uf0) := by
          rw [uf_uh_comm]
      _ = uh0 ^ 2 * uf0 + (4 : ℂ) • (uh0 * uf0) + (4 : ℂ) • uf0 := by
          simp only [mul_add, mul_smul_comm, smul_add, smul_smul, sq, mul_assoc]
          module
  have hlin : (2 : ℂ) • (uf0 * uh0) = (2 : ℂ) • (uh0 * uf0) + (4 : ℂ) • uf0 := by
    rw [uf_uh_comm, smul_add, smul_smul]
    norm_num
  have hfe : (4 : ℂ) • ((uf0 * ue0) * uf0) =
      (4 : ℂ) • (uf0 * (uf0 * ue0)) + (4 : ℂ) • (uh0 * uf0) + (8 : ℂ) • uf0 := by
    calc
      (4 : ℂ) • ((uf0 * ue0) * uf0) = (4 : ℂ) • (uf0 * (ue0 * uf0)) := by rw [mul_assoc]
      _ = (4 : ℂ) • (uf0 * (uf0 * ue0 + uh0)) := by rw [ue_uf_comm]
      _ = (4 : ℂ) • (uf0 * (uf0 * ue0)) + (4 : ℂ) • (uf0 * uh0) := by
          simp only [mul_add, smul_add]
      _ = (4 : ℂ) • (uf0 * (uf0 * ue0)) + (4 : ℂ) • (uh0 * uf0 + (2 : ℂ) • uf0) := by
          rw [uf_uh_comm]
      _ = (4 : ℂ) • (uf0 * (uf0 * ue0)) + (4 : ℂ) • (uh0 * uf0) + (8 : ℂ) • uf0 := by
          simp only [smul_add, smul_smul, add_assoc]
          norm_num
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  rw [hsq, hlin, hfe]
  module

lemma casimirU_mem_center :
    casimirU ∈ Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ Sl2) := by
  rw [Subalgebra.mem_center_iff]
  let cent : Subalgebra ℂ (UniversalEnvelopingAlgebra ℂ Sl2) :=
    { carrier := { a | a * casimirU = casimirU * a }
      mul_mem' := fun {a b} ha hb => by
        change a * casimirU = casimirU * a at ha
        change b * casimirU = casimirU * b at hb
        change (a * b) * casimirU = casimirU * (a * b)
        calc
          (a * b) * casimirU = a * (b * casimirU) := mul_assoc _ _ _
          _ = a * (casimirU * b) := by rw [hb]
          _ = (a * casimirU) * b := (mul_assoc _ _ _).symm
          _ = (casimirU * a) * b := by rw [ha]
          _ = casimirU * (a * b) := mul_assoc _ _ _
      one_mem' := by change 1 * casimirU = casimirU * 1; simp
      add_mem' := fun {a b} ha hb => by
        change (a + b) * casimirU = casimirU * (a + b)
        rw [add_mul, mul_add, ha, hb]
      zero_mem' := by change 0 * casimirU = casimirU * 0; simp
      algebraMap_mem' := fun r => by
        change algebraMap ℂ _ r * casimirU = casimirU * algebraMap ℂ _ r
        rw [Algebra.commutes] }
  have htop : cent = ⊤ := uea_subalgebra_eq_top cent casimirU_comm_h casimirU_comm_e casimirU_comm_f
  intro g
  have hg : g ∈ cent := htop ▸ trivial
  exact hg

noncomputable def casimirZ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ Sl2) :=
  ⟨casimirU, casimirU_mem_center⟩

lemma chiVerma_casimirZ (μ : ℂ) : chiVerma μ casimirZ = μ ^ 2 + 2 * μ := by
  dsimp [chiVerma, casimirZ, casimirU]
  simp only [map_add, map_pow, map_smul, map_mul, LinearMap.add_apply, LinearMap.smul_apply,
    Module.End.pow_apply, Module.End.mul_apply, uh0, ue0, uf0,
    Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, ueaAction_iota]
  have he0 : ⁅e0, vermaV0 μ⁆ = 0 := verma_e0_single_zero μ
  have hh0 : ⁅h0, vermaV0 μ⁆ = μ • vermaV0 μ := by
    simpa [vermaV0] using verma_h0_single μ 0
  rw [he0, lie_zero, smul_zero, add_zero, hh0, lie_smul, hh0, smul_smul]
  simp only [vermaCoeff_add, vermaCoeff_smul, vermaV0, vermaCoeff_single, ite_true]
  ring

lemma uea_equivariant {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁]
    [LieRingModule Sl2 V₁] [LieModule ℂ Sl2 V₁]
    [AddCommGroup V₂] [Module ℂ V₂] [LieRingModule Sl2 V₂] [LieModule ℂ Sl2 V₂]
    (T : V₁ →ₗ[ℂ] V₂)
    (hh : ∀ v, T ⁅h0, v⁆ = ⁅h0, T v⁆)
    (he : ∀ v, T ⁅e0, v⁆ = ⁅e0, T v⁆)
    (hf : ∀ v, T ⁅f0, v⁆ = ⁅f0, T v⁆)
    (a : UniversalEnvelopingAlgebra ℂ Sl2) (v : V₁) :
    T (OMA.S_mo_419145.ueaAction Sl2 V₁ a v) = OMA.S_mo_419145.ueaAction Sl2 V₂ a (T v) := by
  let S : Subalgebra ℂ (UniversalEnvelopingAlgebra ℂ Sl2) :=
    { carrier := { b | ∀ w, T (OMA.S_mo_419145.ueaAction Sl2 V₁ b w) =
        OMA.S_mo_419145.ueaAction Sl2 V₂ b (T w) }
      mul_mem' := fun {b₁ b₂} hb₁ hb₂ w => by
        change ∀ u, T _ = _ at hb₁ hb₂
        change T (OMA.S_mo_419145.ueaAction Sl2 V₁ (b₁ * b₂) w) =
          OMA.S_mo_419145.ueaAction Sl2 V₂ (b₁ * b₂) (T w)
        simp only [map_mul, Module.End.mul_apply]
        rw [hb₁, hb₂ w]
      one_mem' := fun w => by simp
      add_mem' := fun {b₁ b₂} hb₁ hb₂ w => by
        change ∀ u, T _ = _ at hb₁ hb₂
        change T (OMA.S_mo_419145.ueaAction Sl2 V₁ (b₁ + b₂) w) =
          OMA.S_mo_419145.ueaAction Sl2 V₂ (b₁ + b₂) (T w)
        simp only [map_add, LinearMap.add_apply]
        rw [hb₁ w, hb₂ w]
      zero_mem' := fun w => by simp
      algebraMap_mem' := fun r w => by
        simp only [Algebra.algebraMap_eq_smul_one, map_smul, map_one,
          LinearMap.smul_apply, Module.End.one_apply] }
  have htop : S = ⊤ := uea_subalgebra_eq_top S
    (fun w => by
      rw [ueaAction_iota, ueaAction_iota, hh])
    (fun w => by
      rw [ueaAction_iota, ueaAction_iota, he])
    (fun w => by
      rw [ueaAction_iota, ueaAction_iota, hf])
  have ha : a ∈ S := htop ▸ trivial
  exact ha v

abbrev Vec2 : Type := Fin 2 → ℂ
instance : Bracket Sl2 Vec2 := ⟨fun x v => Matrix.mulVec x.1 v⟩
instance : LieRingModule Sl2 Vec2 where
  add_lie x y v := by change Matrix.mulVec (x.1 + y.1) v = _; exact Matrix.add_mulVec x.1 y.1 v
  lie_add x v w := by change Matrix.mulVec x.1 (v + w) = _; exact Matrix.mulVec_add x.1 v w
  leibniz_lie x y v := by
    change Matrix.mulVec x.1 (Matrix.mulVec y.1 v) =
      Matrix.mulVec (x.1 * y.1 - y.1 * x.1) v + Matrix.mulVec y.1 (Matrix.mulVec x.1 v)
    rw [Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    abel
instance : LieModule ℂ Sl2 Vec2 where
  smul_lie c x v := by change Matrix.mulVec (c • x.1) v = _; exact Matrix.smul_mulVec c x.1 v
  lie_smul c x v := by change Matrix.mulVec x.1 (c • v) = _; exact Matrix.mulVec_smul x.1 c v

noncomputable def shiftMap : Verma (-3) →ₗ[ℂ] Verma 1 :=
  let f : Module.End ℂ (ℕ →₀ ℂ) :=
    Finsupp.lsum ℂ fun n : ℕ => LinearMap.toSpanSingleton ℂ (ℕ →₀ ℂ) (Finsupp.single (n + 2) (1 : ℂ))
  (vermaEquiv 1).symm.toLinearMap ∘ₗ f ∘ₗ (vermaEquiv (-3)).toLinearMap

lemma shiftMap_single (n : ℕ) : shiftMap (vermaSingle (-3) n 1) = vermaSingle 1 (n + 2) 1 := by
  dsimp [shiftMap, vermaSingle]
  change (vermaEquiv 1).symm ((Finsupp.lsum ℂ _) (Finsupp.single n (1 : ℂ))) = _
  simp only [Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, one_smul]

lemma shiftMap_h0 (v : Verma (-3)) : shiftMap ⁅h0, v⁆ = ⁅h0, shiftMap v⁆ := by
  suffices h : shiftMap ∘ₗ vermaEnd (-3) h0 = vermaEnd 1 h0 ∘ₗ shiftMap from
    LinearMap.congr_fun h v
  apply verma_lmap_ext
  intro n
  simp only [LinearMap.comp_apply]
  change shiftMap ⁅h0, vermaSingle (-3) n 1⁆ = ⁅h0, shiftMap (vermaSingle (-3) n 1)⁆
  rw [verma_h0_single, map_smul, shiftMap_single, verma_h0_single]
  push_cast
  congr 1
  ring

lemma shiftMap_f0 (v : Verma (-3)) : shiftMap ⁅f0, v⁆ = ⁅f0, shiftMap v⁆ := by
  suffices h : shiftMap ∘ₗ vermaEnd (-3) f0 = vermaEnd 1 f0 ∘ₗ shiftMap from
    LinearMap.congr_fun h v
  apply verma_lmap_ext
  intro n
  change shiftMap ⁅f0, vermaSingle (-3) n 1⁆ = ⁅f0, shiftMap (vermaSingle (-3) n 1)⁆
  rw [verma_f0_single, shiftMap_single, shiftMap_single, verma_f0_single]

lemma shiftMap_e0 (v : Verma (-3)) : shiftMap ⁅e0, v⁆ = ⁅e0, shiftMap v⁆ := by
  suffices h : shiftMap ∘ₗ vermaEnd (-3) e0 = vermaEnd 1 e0 ∘ₗ shiftMap from
    LinearMap.congr_fun h v
  apply verma_lmap_ext
  intro n
  change shiftMap ⁅e0, vermaSingle (-3) n 1⁆ = ⁅e0, shiftMap (vermaSingle (-3) n 1)⁆
  cases n with
  | zero =>
    rw [verma_e0_single_zero, map_zero, shiftMap_single, verma_e0_single_succ]
    simp
  | succ k =>
    rw [verma_e0_single_succ, map_smul, shiftMap_single, shiftMap_single, verma_e0_single_succ]
    push_cast
    congr 1
    ring

lemma chiVerma_neg3_eq_one : chiVerma (-3) = chiVerma 1 := by
  ext z
  have heq := uea_equivariant shiftMap shiftMap_h0 shiftMap_e0 shiftMap_f0 z.1 (vermaV0 (-3))
  have hl : shiftMap (OMA.S_mo_419145.ueaAction Sl2 (Verma (-3)) z.1 (vermaV0 (-3))) =
      chiVerma (-3) z • vermaSingle 1 2 1 := by
    rw [verma_center_act (-3) z (vermaV0 (-3)), map_smul]
    congr 1
    exact shiftMap_single 0
  have hr : OMA.S_mo_419145.ueaAction Sl2 (Verma 1) z.1 (shiftMap (vermaV0 (-3))) =
      chiVerma 1 z • vermaSingle 1 2 1 := by
    rw [verma_center_act 1 z (shiftMap (vermaV0 (-3)))]
    congr 1
    exact shiftMap_single 0
  rw [hl, hr] at heq
  have h2 := congrArg (fun u : Verma 1 => vermaCoeff u 2) heq
  simpa [vermaCoeff_smul, vermaCoeff_single] using h2

noncomputable def vecE0 : Vec2 := ![1, 0]
noncomputable def vecE1 : Vec2 := ![0, 1]

lemma vec2_decomp (w : Vec2) : w = w 0 • vecE0 + w 1 • vecE1 := by
  funext i
  change w i = w 0 * vecE0 i + w 1 * vecE1 i
  fin_cases i <;> simp [vecE0, vecE1]

lemma vec2_h0_e0 : ⁅h0, vecE0⁆ = vecE0 := by
  funext i
  change Matrix.mulVec h0.1 vecE0 i = vecE0 i
  fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0, vecE0]
lemma vec2_h0_e1 : ⁅h0, vecE1⁆ = -vecE1 := by
  funext i
  change Matrix.mulVec h0.1 vecE1 i = (-vecE1) i
  fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0, vecE1]
lemma vec2_e0_e0 : ⁅e0, vecE0⁆ = 0 := by
  funext i
  change Matrix.mulVec e0.1 vecE0 i = (0 : Vec2) i
  fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, e0, vecE0]
lemma vec2_e0_e1 : ⁅e0, vecE1⁆ = vecE0 := by
  funext i
  change Matrix.mulVec e0.1 vecE1 i = vecE0 i
  fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, e0, vecE0, vecE1]
lemma vec2_f0_e0 : ⁅f0, vecE0⁆ = vecE1 := by
  funext i
  change Matrix.mulVec f0.1 vecE0 i = vecE1 i
  fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, f0, vecE0, vecE1]
lemma vec2_f0_e1 : ⁅f0, vecE1⁆ = 0 := by
  funext i
  change Matrix.mulVec f0.1 vecE1 i = (0 : Vec2) i
  fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, f0, vecE1]

noncomputable def projMap : Verma 1 →ₗ[ℂ] Vec2 :=
  let f : (ℕ →₀ ℂ) →ₗ[ℂ] Vec2 :=
    Finsupp.lsum ℂ fun n : ℕ =>
      LinearMap.toSpanSingleton ℂ Vec2 (if n = 0 then vecE0 else if n = 1 then vecE1 else 0)
  f ∘ₗ (vermaEquiv 1).toLinearMap

lemma projMap_single_zero : projMap (vermaSingle 1 0 1) = vecE0 := by
  dsimp [projMap, vermaSingle]; simp
lemma projMap_single_one : projMap (vermaSingle 1 1 1) = vecE1 := by
  dsimp [projMap, vermaSingle]; simp
lemma projMap_single_ge_two (n : ℕ) : projMap (vermaSingle 1 (n + 2) 1) = 0 := by
  dsimp [projMap, vermaSingle]; simp

lemma projMap_h0 (v : Verma 1) : projMap ⁅h0, v⁆ = ⁅h0, projMap v⁆ := by
  suffices h : projMap ∘ₗ vermaEnd 1 h0 = (LieModule.toEnd ℂ Sl2 Vec2 h0) ∘ₗ projMap from
    LinearMap.congr_fun h v
  apply verma_lmap_ext
  intro n
  change projMap ⁅h0, vermaSingle 1 n 1⁆ = ⁅h0, projMap (vermaSingle 1 n 1)⁆
  rcases n with _ | _ | k
  · rw [verma_h0_single, map_smul, projMap_single_zero, vec2_h0_e0]; norm_num
  · rw [verma_h0_single, map_smul, projMap_single_one, vec2_h0_e1]; norm_num
  · rw [verma_h0_single, map_smul, projMap_single_ge_two, lie_zero, smul_zero]

lemma projMap_f0 (v : Verma 1) : projMap ⁅f0, v⁆ = ⁅f0, projMap v⁆ := by
  suffices h : projMap ∘ₗ vermaEnd 1 f0 = (LieModule.toEnd ℂ Sl2 Vec2 f0) ∘ₗ projMap from
    LinearMap.congr_fun h v
  apply verma_lmap_ext
  intro n
  change projMap ⁅f0, vermaSingle 1 n 1⁆ = ⁅f0, projMap (vermaSingle 1 n 1)⁆
  rcases n with _ | _ | k
  · rw [verma_f0_single, projMap_single_zero, projMap_single_one, vec2_f0_e0]
  · rw [verma_f0_single, projMap_single_one, projMap_single_ge_two 0, vec2_f0_e1]
  · rw [verma_f0_single, projMap_single_ge_two k, projMap_single_ge_two (k + 1), lie_zero]

lemma projMap_e0 (v : Verma 1) : projMap ⁅e0, v⁆ = ⁅e0, projMap v⁆ := by
  suffices h : projMap ∘ₗ vermaEnd 1 e0 = (LieModule.toEnd ℂ Sl2 Vec2 e0) ∘ₗ projMap from
    LinearMap.congr_fun h v
  apply verma_lmap_ext
  intro n
  change projMap ⁅e0, vermaSingle 1 n 1⁆ = ⁅e0, projMap (vermaSingle 1 n 1)⁆
  rcases n with _ | _ | _ | k
  · rw [verma_e0_single_zero, map_zero, projMap_single_zero, vec2_e0_e0]
  · rw [verma_e0_single_succ, map_smul, projMap_single_one, projMap_single_zero, vec2_e0_e1]
    norm_num
  · rw [verma_e0_single_succ, map_smul, projMap_single_ge_two 0, lie_zero]
    norm_num
  · rw [verma_e0_single_succ, map_smul, projMap_single_ge_two k, projMap_single_ge_two (k + 1),
      lie_zero, smul_zero]

lemma vec2_center_act (z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ Sl2)) (w : Vec2) :
    OMA.S_mo_419145.ueaAction Sl2 Vec2 z.1 w = chiVerma (-3) z • w := by
  have heq (n : ℕ) : OMA.S_mo_419145.ueaAction Sl2 Vec2 z.1 (projMap (vermaSingle 1 n 1)) =
      chiVerma (-3) z • projMap (vermaSingle 1 n 1) := by
    rw [← uea_equivariant projMap projMap_h0 projMap_e0 projMap_f0 z.1 (vermaSingle 1 n 1)]
    rw [verma_center_act 1 z (vermaSingle 1 n 1), map_smul, chiVerma_neg3_eq_one]
    rfl
  have h0_e := heq 0
  have h1_e := heq 1
  rw [projMap_single_zero] at h0_e
  rw [projMap_single_one] at h1_e
  have hw : w = w 0 • vecE0 + w 1 • vecE1 := vec2_decomp w
  rw [hw, map_add, map_smul, map_smul, h0_e, h1_e]
  module

lemma ringCon_ker_of_eq_zero {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    {s : Set R} (hs : ∀ g ∈ s, f g = 0) :
    (TwoSidedIdeal.span s).ringCon ≤ RingCon.ker f := by
  let K : TwoSidedIdeal R := ⟨RingCon.ker f⟩
  have hle : TwoSidedIdeal.span s ≤ K := by
    rw [TwoSidedIdeal.span_le]
    intro g hg
    change f g = f 0
    rw [hs g hg, map_zero]
  intro x y hxy
  have hsub0 : (TwoSidedIdeal.span s).ringCon (x - y) 0 := by
    simpa using (TwoSidedIdeal.span s).ringCon.sub hxy ((TwoSidedIdeal.span s).ringCon.refl y)
  have hmem : x - y ∈ K := hle ((TwoSidedIdeal.mem_iff _ _).mpr hsub0)
  have hker : RingCon.ker f (x - y) 0 := hmem
  change f (x - y) = f 0 at hker
  rw [map_sub, map_zero, sub_eq_zero] at hker
  exact hker

noncomputable def q1Act :
    OMA.S_mo_419145.centralQuotient Sl2 (chiVerma (-1)) →+* Module.End ℂ (Verma (-1)) :=
  RingCon.lift _ (OMA.S_mo_419145.ueaAction Sl2 (Verma (-1))).toRingHom
    (ringCon_ker_of_eq_zero _ fun g ⟨z, hz⟩ => by
      subst hz
      rw [map_sub, sub_eq_zero]
      ext w
      change OMA.S_mo_419145.ueaAction Sl2 (Verma (-1)) z.1 w =
        OMA.S_mo_419145.ueaAction Sl2 (Verma (-1))
          (algebraMap ℂ (UniversalEnvelopingAlgebra ℂ Sl2) (chiVerma (-1) z)) w
      rw [verma_center_act (-1) z w]
      simp only [Algebra.algebraMap_eq_smul_one, map_smul, map_one, LinearMap.smul_apply,
        Module.End.one_apply]
      rfl)

noncomputable def q2VermaAct :
    OMA.S_mo_419145.centralQuotient Sl2 (chiVerma (-3)) →+* Module.End ℂ (Verma (-3)) :=
  RingCon.lift _ (OMA.S_mo_419145.ueaAction Sl2 (Verma (-3))).toRingHom
    (ringCon_ker_of_eq_zero _ fun g ⟨z, hz⟩ => by
      subst hz
      rw [map_sub, sub_eq_zero]
      ext w
      change OMA.S_mo_419145.ueaAction Sl2 (Verma (-3)) z.1 w =
        OMA.S_mo_419145.ueaAction Sl2 (Verma (-3))
          (algebraMap ℂ (UniversalEnvelopingAlgebra ℂ Sl2) (chiVerma (-3) z)) w
      rw [verma_center_act (-3) z w]
      simp only [Algebra.algebraMap_eq_smul_one, map_smul, map_one, LinearMap.smul_apply,
        Module.End.one_apply]
      rfl)

noncomputable def q2Vec2Act :
    OMA.S_mo_419145.centralQuotient Sl2 (chiVerma (-3)) →+* Module.End ℂ Vec2 :=
  RingCon.lift _ (OMA.S_mo_419145.ueaAction Sl2 Vec2).toRingHom
    (ringCon_ker_of_eq_zero _ fun g ⟨z, hz⟩ => by
      subst hz
      rw [map_sub, sub_eq_zero]
      refine LinearMap.ext fun w => ?_
      change OMA.S_mo_419145.ueaAction Sl2 Vec2 z.1 w =
        OMA.S_mo_419145.ueaAction Sl2 Vec2
          (algebraMap ℂ (UniversalEnvelopingAlgebra ℂ Sl2) (chiVerma (-3) z)) w
      rw [vec2_center_act z w]
      simp only [Algebra.algebraMap_eq_smul_one, map_smul, map_one, LinearMap.smul_apply,
        Module.End.one_apply])

lemma q2_non_simple :
    ∃ J : TwoSidedIdeal (OMA.S_mo_419145.centralQuotient Sl2 (chiVerma (-3))),
      J ≠ ⊥ ∧ J ≠ ⊤ := by
  let π₂ : UniversalEnvelopingAlgebra ℂ Sl2 →+* OMA.S_mo_419145.centralQuotient Sl2 (chiVerma (-3)) :=
    RingCon.mk' _
  let J : TwoSidedIdeal (OMA.S_mo_419145.centralQuotient Sl2 (chiVerma (-3))) :=
    ⟨RingCon.ker q2Vec2Act⟩
  refine ⟨J, ?_, ?_⟩
  · intro hbot
    let elem := π₂ (uh0 ^ 2 - 1)
    have helem_mem : elem ∈ J := by
      change q2Vec2Act (π₂ (uh0 ^ 2 - 1)) = q2Vec2Act 0
      rw [map_zero]
      have hact : q2Vec2Act (π₂ (uh0 ^ 2 - 1)) =
          (OMA.S_mo_419145.ueaAction Sl2 Vec2) (uh0 ^ 2 - 1) := rfl
      rw [hact]
      refine LinearMap.ext fun w => ?_
      have hw : w = w 0 • vecE0 + w 1 • vecE1 := vec2_decomp w
      simp only [map_sub, map_pow, map_one, LinearMap.sub_apply, Module.End.pow_apply,
        Module.End.one_apply, LinearMap.zero_apply, uh0, Function.iterate_succ,
        Function.iterate_zero, Function.comp_apply, id_eq, ueaAction_iota]
      rw [hw]
      simp only [lie_add, lie_smul, vec2_h0_e0, vec2_h0_e1, lie_neg, neg_neg]
      module
    have helem_bot : elem ∈ (⊥ : TwoSidedIdeal _) := hbot ▸ helem_mem
    have helem0 : elem = 0 := (TwoSidedIdeal.mem_bot (x := elem)).mp helem_bot
    have hactV : q2VermaAct elem (vermaV0 (-3)) = 0 := by rw [helem0, map_zero, LinearMap.zero_apply]
    have hactV2 : q2VermaAct elem (vermaV0 (-3)) = (8 : ℂ) • vermaV0 (-3) := by
      change OMA.S_mo_419145.ueaAction Sl2 (Verma (-3)) (uh0 ^ 2 - 1) (vermaV0 (-3)) = _
      simp only [map_sub, map_pow, map_one, LinearMap.sub_apply, Module.End.pow_apply,
        Module.End.one_apply, uh0, Function.iterate_succ, Function.iterate_zero,
        Function.comp_apply, id_eq, ueaAction_iota]
      have hh0 : ⁅h0, vermaV0 (-3)⁆ = (-3 : ℂ) • vermaV0 (-3) := by
        simpa [vermaV0] using verma_h0_single (-3) 0
      rw [hh0, lie_smul, hh0, smul_smul]
      module
    rw [hactV2] at hactV
    have h8 := congrArg (fun u : Verma (-3) => vermaCoeff u 0) hactV
    simp [vermaCoeff_smul, vermaV0, vermaCoeff_single, vermaCoeff_zero] at h8
  · intro htop
    have h1 : (1 : OMA.S_mo_419145.centralQuotient Sl2 (chiVerma (-3))) ∈ J := htop ▸ trivial
    change q2Vec2Act 1 = q2Vec2Act 0 at h1
    have hv := LinearMap.congr_fun h1 vecE0
    simp only [map_one, map_zero, Module.End.one_apply, LinearMap.zero_apply] at hv
    have hv0 := congrFun hv 0
    change vecE0 0 = 0 at hv0
    norm_num [vecE0] at hv0

section Q1Simple

noncomputable abbrev Q1 := OMA.S_mo_419145.centralQuotient Sl2 (chiVerma (-1))

noncomputable def pi1 : UniversalEnvelopingAlgebra ℂ Sl2 →+* Q1 :=
  RingCon.mk' _

lemma pi1_surjective : Function.Surjective pi1 := Quot.exists_rep

noncomputable def ofC1 : ℂ →+* Q1 :=
  pi1.comp (algebraMap ℂ (UniversalEnvelopingAlgebra ℂ Sl2))

lemma ofC1_commutes (r : ℂ) (q : Q1) : ofC1 r * q = q * ofC1 r := by
  obtain ⟨a, rfl⟩ := pi1_surjective q
  change pi1 (algebraMap ℂ _ r) * pi1 a = pi1 a * pi1 (algebraMap ℂ _ r)
  rw [← map_mul, ← map_mul, Algebra.commutes]

noncomputable local instance : Algebra ℂ Q1 := RingHom.toAlgebra' ofC1 ofC1_commutes

noncomputable def pi1Alg : UniversalEnvelopingAlgebra ℂ Sl2 →ₐ[ℂ] Q1 :=
  { pi1 with commutes' := fun _ => rfl }

noncomputable def H1 : Q1 := pi1 uh0
noncomputable def E1 : Q1 := pi1 ue0
noncomputable def F1 : Q1 := pi1 uf0

lemma q1_nontrivial : Nontrivial Q1 := by
  refine ⟨⟨1, 0, fun h10 => ?_⟩⟩
  have hv := LinearMap.congr_fun (congrArg q1Act h10) (vermaV0 (-1))
  simp only [map_one, map_zero, Module.End.one_apply, LinearMap.zero_apply] at hv
  have hv0 := congrArg (fun u : Verma (-1) => vermaCoeff u 0) hv
  simp [vermaV0, vermaCoeff_single, vermaCoeff_zero] at hv0

lemma E1_F1_comm : E1 * F1 = F1 * E1 + H1 := by
  dsimp [E1, F1, H1]
  rw [← map_mul, ue_uf_comm, map_add, map_mul]

lemma H1_E1_comm : H1 * E1 = E1 * H1 + (2 : ℂ) • E1 := by
  change pi1Alg uh0 * pi1Alg ue0 = pi1Alg ue0 * pi1Alg uh0 + (2 : ℂ) • pi1Alg ue0
  rw [← map_mul, uh_ue_comm, map_add, map_smul, map_mul]

lemma E1_H1_comm : E1 * H1 = H1 * E1 - (2 : ℂ) • E1 := by
  change pi1Alg ue0 * pi1Alg uh0 = pi1Alg uh0 * pi1Alg ue0 - (2 : ℂ) • pi1Alg ue0
  rw [← map_mul, ue_uh_comm, map_sub, map_smul, map_mul]

lemma F1_H1_comm : F1 * H1 = H1 * F1 + (2 : ℂ) • F1 := by
  change pi1Alg uf0 * pi1Alg uh0 = pi1Alg uh0 * pi1Alg uf0 + (2 : ℂ) • pi1Alg uf0
  rw [← map_mul, uf_uh_comm, map_add, map_smul, map_mul]

lemma q1_casimir_eq_zero : H1 ^ 2 + (2 : ℂ) • H1 + (4 : ℂ) • (F1 * E1) + 1 = 0 := by
  have hchi : chiVerma (-1) casimirZ = -1 := by
    rw [chiVerma_casimirZ]
    norm_num
  have hgen : casimirU + 1 = casimirZ.1 -
      algebraMap ℂ (UniversalEnvelopingAlgebra ℂ Sl2) (chiVerma (-1) casimirZ) := by
    rw [hchi, map_neg, map_one, sub_neg_eq_add]
    rfl
  have hmem : casimirU + 1 ∈ TwoSidedIdeal.span
      { x | ∃ z, x = z.1 - algebraMap ℂ (UniversalEnvelopingAlgebra ℂ Sl2) (chiVerma (-1) z) } :=
    TwoSidedIdeal.subset_span ⟨casimirZ, hgen⟩
  have hrel := (TwoSidedIdeal.mem_iff _ _).mp hmem
  have hp0 : pi1 (casimirU + 1) = 0 := by
    have hq : pi1 (casimirU + 1) = pi1 0 := Quot.sound hrel
    simpa using hq
  have hp0Alg : pi1Alg (uh0 ^ 2 + (2 : ℂ) • uh0 + (4 : ℂ) • (uf0 * ue0) + 1) = 0 := hp0
  change H1 ^ 2 + (2 : ℂ) • H1 + (4 : ℂ) • (F1 * E1) + 1 = 0
  rw [show H1 = pi1Alg uh0 from rfl, show E1 = pi1Alg ue0 from rfl, show F1 = pi1Alg uf0 from rfl]
  rw [map_add, map_add, map_add, map_pow, map_smul, map_smul, map_mul, map_one] at hp0Alg
  exact hp0Alg

lemma F1_E1_eq :
    F1 * E1 = Polynomial.aeval H1 (Polynomial.C (-1 / 4 : ℂ) * (Polynomial.X + 1) ^ 2) := by
  have hcas := q1_casimir_eq_zero
  have h4 : (4 : ℂ) • (F1 * E1) = -(H1 ^ 2 + (2 : ℂ) • H1 + 1) := by
    calc
      (4 : ℂ) • (F1 * E1) = (H1 ^ 2 + (2 : ℂ) • H1 + (4 : ℂ) • (F1 * E1) + 1) -
          (H1 ^ 2 + (2 : ℂ) • H1 + 1) := by module
      _ = -(H1 ^ 2 + (2 : ℂ) • H1 + 1) := by rw [hcas, zero_sub]
  have hfe : F1 * E1 = (-1 / 4 : ℂ) • (H1 ^ 2 + (2 : ℂ) • H1 + 1) := by
    calc
      F1 * E1 = (-1 / 4 : ℂ) • (-((4 : ℂ) • (F1 * E1))) := by
        rw [smul_neg, smul_smul, show (-1 / 4 : ℂ) * 4 = -1 by norm_num, neg_smul, one_smul, neg_neg]
      _ = (-1 / 4 : ℂ) • (H1 ^ 2 + (2 : ℂ) • H1 + 1) := by rw [h4, neg_neg]
  have hsq : (H1 + 1) ^ 2 = H1 ^ 2 + (2 : ℂ) • H1 + 1 := by
    rw [sq, add_mul, mul_add, mul_add, one_mul, mul_one, mul_one, sq]
    have h2 : (2 : ℂ) • H1 = H1 + H1 := by
      rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
    rw [h2]
    abel
  rw [hfe]
  simp only [map_mul, map_pow, map_add, map_one, Polynomial.aeval_C, Polynomial.aeval_X,
    ← Algebra.smul_def]
  rw [hsq]

lemma E1_F1_eq :
    E1 * F1 = Polynomial.aeval H1 (Polynomial.C (-1 / 4 : ℂ) * (Polynomial.X - 1) ^ 2) := by
  rw [E1_F1_comm, F1_E1_eq]
  have hsq_add : (H1 + 1) ^ 2 = H1 ^ 2 + (2 : ℂ) • H1 + 1 := by
    rw [sq, add_mul, mul_add, mul_add, one_mul, mul_one, mul_one, sq]
    have h2 : (2 : ℂ) • H1 = H1 + H1 := by
      rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
    rw [h2]
    abel
  have hsq_sub : (H1 - 1) ^ 2 = H1 ^ 2 - (2 : ℂ) • H1 + 1 := by
    rw [sq, sub_mul, mul_sub, mul_sub, one_mul, mul_one, mul_one, sq]
    have h2 : (2 : ℂ) • H1 = H1 + H1 := by
      rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
    rw [h2]
    abel
  simp only [map_mul, map_pow, map_add, map_sub, map_one, Polynomial.aeval_C, Polynomial.aeval_X,
    ← Algebra.smul_def]
  rw [hsq_add, hsq_sub]
  module

lemma poly_alg_eq_top (S : Subalgebra ℂ (Polynomial ℂ)) (hX : Polynomial.X ∈ S) : S = ⊤ := by
  let f : Polynomial ℂ →ₐ[ℂ] S := Polynomial.aeval ⟨Polynomial.X, hX⟩
  have hcomp : S.val.comp f = AlgHom.id ℂ (Polynomial ℂ) := by
    apply Polynomial.algHom_ext
    simp [f]
  rw [eq_top_iff]
  intro p _
  have hp := AlgHom.congr_fun hcomp p
  simp only [AlgHom.comp_apply, AlgHom.id_apply, Subalgebra.coe_val] at hp
  rw [← hp]
  exact (f p).2

lemma E1_mul_aeval (p : Polynomial ℂ) :
    E1 * Polynomial.aeval H1 p = Polynomial.aeval H1 (p.comp (Polynomial.X - Polynomial.C 2)) * E1 := by
  let S : Subalgebra ℂ (Polynomial ℂ) :=
    { carrier := { q | E1 * Polynomial.aeval H1 q = Polynomial.aeval H1 (q.comp (Polynomial.X - Polynomial.C 2)) * E1 }
      mul_mem' := fun {a b} ha hb => by
        change E1 * Polynomial.aeval H1 a = _ at ha
        change E1 * Polynomial.aeval H1 b = _ at hb
        change E1 * Polynomial.aeval H1 (a * b) =
          Polynomial.aeval H1 ((a * b).comp (Polynomial.X - Polynomial.C 2)) * E1
        rw [map_mul, Polynomial.mul_comp, map_mul, ← mul_assoc, ha, mul_assoc, hb, mul_assoc]
      one_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        change E1 * Polynomial.aeval H1 a = _ at ha
        change E1 * Polynomial.aeval H1 b = _ at hb
        change E1 * Polynomial.aeval H1 (a + b) =
          Polynomial.aeval H1 ((a + b).comp (Polynomial.X - Polynomial.C 2)) * E1
        rw [map_add, Polynomial.add_comp, map_add, mul_add, add_mul, ha, hb]
      zero_mem' := by simp
      algebraMap_mem' := fun r => by
        change E1 * Polynomial.aeval H1 (Polynomial.C r) =
          Polynomial.aeval H1 ((Polynomial.C r).comp (Polynomial.X - Polynomial.C 2)) * E1
        simp [Algebra.commutes] }
  have hX : Polynomial.X ∈ S := by
    change E1 * Polynomial.aeval H1 Polynomial.X =
      Polynomial.aeval H1 (Polynomial.X.comp (Polynomial.X - Polynomial.C 2)) * E1
    simp only [Polynomial.aeval_X, Polynomial.X_comp, map_sub, Polynomial.aeval_C, sub_mul]
    rw [E1_H1_comm, Algebra.smul_def]
  exact (poly_alg_eq_top S hX ▸ trivial : p ∈ S)

lemma F1_mul_aeval (p : Polynomial ℂ) :
    F1 * Polynomial.aeval H1 p = Polynomial.aeval H1 (p.comp (Polynomial.X + Polynomial.C 2)) * F1 := by
  let S : Subalgebra ℂ (Polynomial ℂ) :=
    { carrier := { q | F1 * Polynomial.aeval H1 q = Polynomial.aeval H1 (q.comp (Polynomial.X + Polynomial.C 2)) * F1 }
      mul_mem' := fun {a b} ha hb => by
        change F1 * Polynomial.aeval H1 a = _ at ha
        change F1 * Polynomial.aeval H1 b = _ at hb
        change F1 * Polynomial.aeval H1 (a * b) =
          Polynomial.aeval H1 ((a * b).comp (Polynomial.X + Polynomial.C 2)) * F1
        rw [map_mul, Polynomial.mul_comp, map_mul, ← mul_assoc, ha, mul_assoc, hb, mul_assoc]
      one_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        change F1 * Polynomial.aeval H1 a = _ at ha
        change F1 * Polynomial.aeval H1 b = _ at hb
        change F1 * Polynomial.aeval H1 (a + b) =
          Polynomial.aeval H1 ((a + b).comp (Polynomial.X + Polynomial.C 2)) * F1
        rw [map_add, Polynomial.add_comp, map_add, mul_add, add_mul, ha, hb]
      zero_mem' := by simp
      algebraMap_mem' := fun r => by
        change F1 * Polynomial.aeval H1 (Polynomial.C r) =
          Polynomial.aeval H1 ((Polynomial.C r).comp (Polynomial.X + Polynomial.C 2)) * F1
        simp [Algebra.commutes] }
  have hX : Polynomial.X ∈ S := by
    change F1 * Polynomial.aeval H1 Polynomial.X =
      Polynomial.aeval H1 (Polynomial.X.comp (Polynomial.X + Polynomial.C 2)) * F1
    simp only [Polynomial.aeval_X, Polynomial.X_comp, map_add, Polynomial.aeval_C, add_mul]
    rw [F1_H1_comm, Algebra.smul_def]
  exact (poly_alg_eq_top S hX ▸ trivial : p ∈ S)

lemma E1_pow_mul_aeval (m : ℕ) (p : Polynomial ℂ) :
    E1 ^ m * Polynomial.aeval H1 p =
      Polynomial.aeval H1 (p.comp (Polynomial.X - Polynomial.C (2 * (m : ℂ)))) * E1 ^ m := by
  induction m generalizing p with
  | zero => simp
  | succ k ih =>
    have hpoly : (Polynomial.X - Polynomial.C (2 * (k : ℂ))) - Polynomial.C 2 =
        Polynomial.X - Polynomial.C (2 * ((k + 1 : ℕ) : ℂ)) := by
      have hc : (2 * (k : ℂ) + 2) = 2 * ((k + 1 : ℕ) : ℂ) := by push_cast; ring
      rw [sub_sub, ← Polynomial.C_add, hc]
    rw [pow_succ, mul_assoc, E1_mul_aeval, ← mul_assoc, ih, mul_assoc, Polynomial.comp_assoc]
    simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, hpoly]

lemma F1_pow_mul_aeval (m : ℕ) (p : Polynomial ℂ) :
    F1 ^ m * Polynomial.aeval H1 p =
      Polynomial.aeval H1 (p.comp (Polynomial.X + Polynomial.C (2 * (m : ℂ)))) * F1 ^ m := by
  induction m generalizing p with
  | zero => simp
  | succ k ih =>
    have hpoly : (Polynomial.X + Polynomial.C (2 * (k : ℂ))) + Polynomial.C 2 =
        Polynomial.X + Polynomial.C (2 * ((k + 1 : ℕ) : ℂ)) := by
      have hc : (2 * (k : ℂ) + 2) = 2 * ((k + 1 : ℕ) : ℂ) := by push_cast; ring
      rw [add_assoc, ← Polynomial.C_add, hc]
    rw [pow_succ, mul_assoc, F1_mul_aeval, ← mul_assoc, ih, mul_assoc, Polynomial.comp_assoc]
    simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, hpoly]

noncomputable def nfEval (q0 : Polynomial ℂ) (P R : ℕ →₀ Polynomial ℂ) : Q1 :=
  Polynomial.aeval H1 q0 +
    P.sum (fun m p => Polynomial.aeval H1 p * E1 ^ (m + 1)) +
    R.sum (fun m r => Polynomial.aeval H1 r * F1 ^ (m + 1))

lemma nfEval_add (q0 q0' : Polynomial ℂ) (P P' R R' : ℕ →₀ Polynomial ℂ) :
    nfEval q0 P R + nfEval q0' P' R' = nfEval (q0 + q0') (P + P') (R + R') := by
  dsimp [nfEval]
  rw [map_add]
  rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [map_add, add_mul])]
  rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [map_add, add_mul])]
  abel

noncomputable def nfRange : Set Q1 :=
  { x | ∃ q0 P R, x = nfEval q0 P R }

lemma nfRange_zero : (0 : Q1) ∈ nfRange := ⟨0, 0, 0, by simp [nfEval]⟩
lemma nfRange_one : (1 : Q1) ∈ nfRange := ⟨1, 0, 0, by simp [nfEval]⟩
lemma nfRange_add {x y : Q1} (hx : x ∈ nfRange) (hy : y ∈ nfRange) : x + y ∈ nfRange := by
  rcases hx with ⟨q0, P, R, rfl⟩
  rcases hy with ⟨q0', P', R', rfl⟩
  exact ⟨q0 + q0', P + P', R + R', nfEval_add q0 q0' P P' R R'⟩

lemma nfRange_aeval (q0 : Polynomial ℂ) : Polynomial.aeval H1 q0 ∈ nfRange :=
  ⟨q0, 0, 0, by simp [nfEval]⟩
lemma nfRange_termE (m : ℕ) (p : Polynomial ℂ) :
    Polynomial.aeval H1 p * E1 ^ (m + 1) ∈ nfRange :=
  ⟨0, Finsupp.single m p, 0, by simp [nfEval]⟩
lemma nfRange_termF (m : ℕ) (r : Polynomial ℂ) :
    Polynomial.aeval H1 r * F1 ^ (m + 1) ∈ nfRange :=
  ⟨0, 0, Finsupp.single m r, by simp [nfEval]⟩

lemma aeval_H1_mul (p q : Polynomial ℂ) :
    Polynomial.aeval H1 p * Polynomial.aeval H1 q = Polynomial.aeval H1 (p * q) :=
  (map_mul (Polynomial.aeval H1) p q).symm

lemma H1_mul_aeval (p : Polynomial ℂ) :
    H1 * Polynomial.aeval H1 p = Polynomial.aeval H1 (Polynomial.X * p) := by
  rw [map_mul, Polynomial.aeval_X]

lemma H1_mul_nfRange {y : Q1} (hy : y ∈ nfRange) : H1 * y ∈ nfRange := by
  rcases hy with ⟨q0, P, R, rfl⟩
  dsimp [nfEval]
  simp only [mul_add]
  refine nfRange_add (nfRange_add ?_ ?_) ?_
  · rw [H1_mul_aeval]; exact nfRange_aeval _
  · rw [Finsupp.mul_sum]
    induction P using Finsupp.induction with
    | zero => simpa using nfRange_zero
    | single_add a b f ha hb ih =>
      rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [map_add, mul_add, add_mul])]
      refine nfRange_add ?_ ih
      rw [Finsupp.sum_single_index (by simp), ← mul_assoc, H1_mul_aeval]
      exact nfRange_termE a (Polynomial.X * b)
  · rw [Finsupp.mul_sum]
    induction R using Finsupp.induction with
    | zero => simpa using nfRange_zero
    | single_add a b f ha hb ih =>
      rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [map_add, mul_add, add_mul])]
      refine nfRange_add ?_ ih
      rw [Finsupp.sum_single_index (by simp), ← mul_assoc, H1_mul_aeval]
      exact nfRange_termF a (Polynomial.X * b)

lemma E1_mul_nfRange {y : Q1} (hy : y ∈ nfRange) : E1 * y ∈ nfRange := by
  rcases hy with ⟨q0, P, R, rfl⟩
  dsimp [nfEval]
  simp only [mul_add]
  refine nfRange_add (nfRange_add ?_ ?_) ?_
  · rw [E1_mul_aeval, ← pow_one E1]
    exact nfRange_termE 0 _
  · rw [Finsupp.mul_sum]
    induction P using Finsupp.induction with
    | zero => simpa using nfRange_zero
    | single_add a b f ha hb ih =>
      rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [map_add, mul_add, add_mul])]
      refine nfRange_add ?_ ih
      rw [Finsupp.sum_single_index (by simp), ← mul_assoc, E1_mul_aeval, mul_assoc, ← pow_succ']
      exact nfRange_termE (a + 1) _
  · rw [Finsupp.mul_sum]
    induction R using Finsupp.induction with
    | zero => simpa using nfRange_zero
    | single_add a b f ha hb ih =>
      rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [map_add, mul_add, add_mul])]
      refine nfRange_add ?_ ih
      rw [Finsupp.sum_single_index (by simp), ← mul_assoc, E1_mul_aeval, mul_assoc]
      cases a with
      | zero =>
        rw [pow_one, E1_F1_eq, aeval_H1_mul]
        exact nfRange_aeval _
      | succ k =>
        rw [pow_succ', ← mul_assoc E1 F1 (F1 ^ (k + 1)), E1_F1_eq, ← mul_assoc, aeval_H1_mul]
        exact nfRange_termF k _

lemma F1_mul_nfRange {y : Q1} (hy : y ∈ nfRange) : F1 * y ∈ nfRange := by
  rcases hy with ⟨q0, P, R, rfl⟩
  dsimp [nfEval]
  simp only [mul_add]
  refine nfRange_add (nfRange_add ?_ ?_) ?_
  · rw [F1_mul_aeval, ← pow_one F1]
    exact nfRange_termF 0 _
  · rw [Finsupp.mul_sum]
    induction P using Finsupp.induction with
    | zero => simpa using nfRange_zero
    | single_add a b f ha hb ih =>
      rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [map_add, mul_add, add_mul])]
      refine nfRange_add ?_ ih
      rw [Finsupp.sum_single_index (by simp), ← mul_assoc, F1_mul_aeval, mul_assoc]
      cases a with
      | zero =>
        rw [pow_one, F1_E1_eq, aeval_H1_mul]
        exact nfRange_aeval _
      | succ k =>
        rw [pow_succ', ← mul_assoc F1 E1 (E1 ^ (k + 1)), F1_E1_eq, ← mul_assoc, aeval_H1_mul]
        exact nfRange_termE k _
  · rw [Finsupp.mul_sum]
    induction R using Finsupp.induction with
    | zero => simpa using nfRange_zero
    | single_add a b f ha hb ih =>
      rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [map_add, mul_add, add_mul])]
      refine nfRange_add ?_ ih
      rw [Finsupp.sum_single_index (by simp), ← mul_assoc, F1_mul_aeval, mul_assoc, ← pow_succ']
      exact nfRange_termF (a + 1) _

lemma nfEval_surj (x : Q1) : x ∈ nfRange := by
  let S : Subalgebra ℂ (UniversalEnvelopingAlgebra ℂ Sl2) :=
    { carrier := { a | ∀ y ∈ nfRange, pi1 a * y ∈ nfRange }
      mul_mem' := fun {a b} ha hb y hy => by
        change ∀ z ∈ nfRange, pi1 a * z ∈ nfRange at ha
        change ∀ z ∈ nfRange, pi1 b * z ∈ nfRange at hb
        change pi1 (a * b) * y ∈ nfRange
        rw [map_mul, mul_assoc]
        exact ha _ (hb y hy)
      one_mem' := fun y hy => by simpa using hy
      add_mem' := fun {a b} ha hb y hy => by
        change ∀ z ∈ nfRange, pi1 a * z ∈ nfRange at ha
        change ∀ z ∈ nfRange, pi1 b * z ∈ nfRange at hb
        change pi1 (a + b) * y ∈ nfRange
        rw [map_add, add_mul]
        exact nfRange_add (ha y hy) (hb y hy)
      zero_mem' := fun _ _ => by simpa using nfRange_zero
      algebraMap_mem' := fun r y hy => by
        rcases hy with ⟨q0, P, R, rfl⟩
        change algebraMap ℂ Q1 r * nfEval q0 P R ∈ nfRange
        have hm (p : Polynomial ℂ) : algebraMap ℂ Q1 r * Polynomial.aeval H1 p =
            Polynomial.aeval H1 (Polynomial.C r * p) := by
          rw [← Polynomial.aeval_C H1 r, aeval_H1_mul]
        dsimp [nfEval]
        simp only [mul_add]
        refine nfRange_add (nfRange_add ?_ ?_) ?_
        · rw [hm]; exact nfRange_aeval _
        · rw [Finsupp.mul_sum]
          induction P using Finsupp.induction with
          | zero => simpa using nfRange_zero
          | single_add a b f _ _ ih =>
            rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [map_add, mul_add, add_mul])]
            refine nfRange_add ?_ ih
            rw [Finsupp.sum_single_index (by simp), ← mul_assoc, hm]
            exact nfRange_termE a _
        · rw [Finsupp.mul_sum]
          induction R using Finsupp.induction with
          | zero => simpa using nfRange_zero
          | single_add a b f _ _ ih =>
            rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [map_add, mul_add, add_mul])]
            refine nfRange_add ?_ ih
            rw [Finsupp.sum_single_index (by simp), ← mul_assoc, hm]
            exact nfRange_termF a _ }
  have htop : S = ⊤ := uea_subalgebra_eq_top S
    (fun y hy => H1_mul_nfRange hy)
    (fun y hy => E1_mul_nfRange hy)
    (fun y hy => F1_mul_nfRange hy)
  obtain ⟨a, rfl⟩ := pi1_surjective x
  have ha : a ∈ S := htop ▸ trivial
  simpa using ha 1 nfRange_one

lemma q1Act_smul (c : ℂ) (q : Q1) (v : Verma (-1)) :
    q1Act (c • q) v = c • q1Act q v := by
  rw [Algebra.smul_def, map_mul, Module.End.mul_apply]
  change q1Act (pi1 (algebraMap ℂ _ c)) (q1Act q v) = c • q1Act q v
  have h : q1Act (pi1 (algebraMap ℂ (UniversalEnvelopingAlgebra ℂ Sl2) c)) =
      OMA.S_mo_419145.ueaAction Sl2 (Verma (-1)) (algebraMap ℂ _ c) := rfl
  rw [h, Algebra.algebraMap_eq_smul_one, map_smul, map_one, LinearMap.smul_apply, Module.End.one_apply]

lemma q1Act_H1 (k : ℕ) : q1Act H1 (vermaSingle (-1) k 1) = (-1 - 2 * (k : ℂ)) • vermaSingle (-1) k 1 := by
  change OMA.S_mo_419145.ueaAction Sl2 (Verma (-1)) uh0 (vermaSingle (-1) k 1) = _
  rw [uh0, ueaAction_iota, verma_h0_single]

lemma q1Act_F1 (k : ℕ) : q1Act F1 (vermaSingle (-1) k 1) = vermaSingle (-1) (k + 1) 1 := by
  change OMA.S_mo_419145.ueaAction Sl2 (Verma (-1)) uf0 (vermaSingle (-1) k 1) = _
  rw [uf0, ueaAction_iota, verma_f0_single]

lemma q1Act_E1_zero : q1Act E1 (vermaSingle (-1) 0 1) = 0 := by
  change OMA.S_mo_419145.ueaAction Sl2 (Verma (-1)) ue0 (vermaSingle (-1) 0 1) = 0
  rw [ue0, ueaAction_iota, verma_e0_single_zero]

lemma q1Act_E1_succ (k : ℕ) :
    q1Act E1 (vermaSingle (-1) (k + 1) 1) = (-((k + 1 : ℕ) : ℂ) ^ 2) • vermaSingle (-1) k 1 := by
  change OMA.S_mo_419145.ueaAction Sl2 (Verma (-1)) ue0 (vermaSingle (-1) (k + 1) 1) = _
  rw [ue0, ueaAction_iota, verma_e0_single_succ]
  congr 1
  push_cast
  ring

lemma q1Act_aeval (p : Polynomial ℂ) (k : ℕ) :
    q1Act (Polynomial.aeval H1 p) (vermaSingle (-1) k 1) =
      p.eval (-1 - 2 * (k : ℂ)) • vermaSingle (-1) k 1 := by
  let S : Subalgebra ℂ (Polynomial ℂ) :=
    { carrier := { q | ∀ k : ℕ, q1Act (Polynomial.aeval H1 q) (vermaSingle (-1) k 1) =
        q.eval (-1 - 2 * (k : ℂ)) • vermaSingle (-1) k 1 }
      mul_mem' := fun {a b} ha hb k => by
        change ∀ n, q1Act (Polynomial.aeval H1 a) _ = _ at ha
        change ∀ n, q1Act (Polynomial.aeval H1 b) _ = _ at hb
        change q1Act (Polynomial.aeval H1 (a * b)) (vermaSingle (-1) k 1) = _
        rw [map_mul, map_mul, Module.End.mul_apply, hb k, map_smul, ha k, smul_smul, Polynomial.eval_mul]
        ring_nf
      one_mem' := fun k => by simp
      add_mem' := fun {a b} ha hb k => by
        change ∀ n, q1Act (Polynomial.aeval H1 a) _ = _ at ha
        change ∀ n, q1Act (Polynomial.aeval H1 b) _ = _ at hb
        change q1Act (Polynomial.aeval H1 (a + b)) (vermaSingle (-1) k 1) = _
        rw [map_add, map_add, LinearMap.add_apply, ha k, hb k, Polynomial.eval_add, add_smul]
      zero_mem' := fun k => by simp
      algebraMap_mem' := fun r k => by
        rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, q1Act_smul, map_one,
          Module.End.one_apply]
        change r • vermaSingle (-1) k 1 = (Polynomial.C r).eval (-1 - 2 * (k : ℂ)) • _
        rw [Polynomial.eval_C] }
  have hX : Polynomial.X ∈ S := fun k => by
    change q1Act (Polynomial.aeval H1 Polynomial.X) (vermaSingle (-1) k 1) = _
    rw [Polynomial.aeval_X, Polynomial.eval_X, q1Act_H1]
  exact (poly_alg_eq_top S hX ▸ trivial : p ∈ S) k

lemma q1Act_F1_pow (m k : ℕ) :
    q1Act (F1 ^ m) (vermaSingle (-1) k 1) = vermaSingle (-1) (k + m) 1 := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', map_mul, Module.End.mul_apply, ih, q1Act_F1, add_assoc]

def cE : ℕ → ℕ → ℂ
  | 0, _ => 1
  | m + 1, k => if k = 0 then 0 else -((k : ℂ) ^ 2) * cE m (k - 1)

lemma cE_ne_zero {m k : ℕ} (hm : m ≤ k) : cE m k ≠ 0 := by
  induction m generalizing k with
  | zero => simp [cE]
  | succ m ih =>
    have hk0 : k ≠ 0 := by omega
    rw [cE, if_neg hk0]
    refine mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hk0))) ?_
    exact ih (by omega)

lemma q1Act_E1_pow_lt {m k : ℕ} (hk : k < m) :
    q1Act (E1 ^ m) (vermaSingle (-1) k 1) = 0 := by
  induction m generalizing k with
  | zero => omega
  | succ m ih =>
    rw [pow_succ, map_mul, Module.End.mul_apply]
    cases k with
    | zero => rw [q1Act_E1_zero, map_zero]
    | succ j =>
      rw [q1Act_E1_succ, map_smul, ih (by omega), smul_zero]

lemma q1Act_E1_pow_ge {m k : ℕ} (hm : m ≤ k) :
    q1Act (E1 ^ m) (vermaSingle (-1) k 1) = cE m k • vermaSingle (-1) (k - m) 1 := by
  induction m generalizing k with
  | zero => simp [cE]
  | succ m ih =>
    have hk0 : k ≠ 0 := by omega
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    rw [pow_succ, map_mul, Module.End.mul_apply, q1Act_E1_succ, map_smul, ih (by omega)]
    rw [cE, if_neg hk0, smul_smul]
    have hsub : j + 1 - (m + 1) = j - m := by omega
    rw [hsub]
    congr 1

lemma poly_eval_neg_two_eq_zero {p : Polynomial ℂ} {N : ℕ}
    (h : ∀ k : ℕ, N ≤ k → p.eval (-1 - 2 * (k : ℂ)) = 0) : p = 0 := by
  by_contra hp
  let f : ℕ → ℂ := fun n => -1 - 2 * (n : ℂ)
  have hf : Function.Injective f := by
    intro a b hab
    dsimp [f] at hab
    have hc : (a : ℂ) = (b : ℂ) := by linear_combination -hab / 2
    exact Nat.cast_injective hc
  let S : Finset ℕ := p.roots.toFinset.preimage f (Set.injOn_of_injective hf)
  obtain ⟨k, hk_not⟩ := Infinite.exists_notMem_finset (S ∪ Finset.range N)
  have hkN : N ≤ k := by
    by_contra hlt
    exact hk_not (Finset.mem_union_right _ (Finset.mem_range.mpr (Nat.lt_of_not_ge hlt)))
  have hk_not_S : k ∉ S := fun hkS => hk_not (Finset.mem_union_left _ hkS)
  have hroot : f k ∈ p.roots := (Polynomial.mem_roots hp).mpr (h k hkN)
  apply hk_not_S
  rw [Finset.mem_preimage, Multiset.mem_toFinset]
  exact hroot

lemma nfEval_eq_zero {q0 : Polynomial ℂ} {P R : ℕ →₀ Polynomial ℂ}
    (h : nfEval q0 P R = 0) : q0 = 0 ∧ P = 0 ∧ R = 0 := by
  have hR : R = 0 := by
    refine Finsupp.ext fun m => ?_
    rw [Finsupp.coe_zero, Pi.zero_apply]
    apply poly_eval_neg_two_eq_zero (N := P.support.sup id + m + 2)
    intro n hn
    set k := n - (m + 1)
    have hkn : n = k + (m + 1) := by omega
    have hkP : P.support.sup id < k := by omega
    have hcoeff := congrArg (fun x => vermaCoeff (q1Act x (vermaSingle (-1) k 1)) n) h
    rw [map_zero, LinearMap.zero_apply, vermaCoeff_zero] at hcoeff
    dsimp [nfEval] at hcoeff
    simp only [map_add, LinearMap.add_apply, Finsupp.sum, map_sum, LinearMap.sum_apply,
      vermaCoeff_add] at hcoeff
    have hsum_coeff : ∀ (s : Finset ℕ) (g : ℕ → Verma (-1)),
        vermaCoeff (∑ x ∈ s, g x) n = ∑ x ∈ s, vermaCoeff (g x) n := by
      intro s g
      induction s using Finset.induction_on with
      | empty => simp [vermaCoeff_zero]
      | insert a t ha ihs => rw [Finset.sum_insert ha, Finset.sum_insert ha, vermaCoeff_add, ihs]
    rw [hsum_coeff, hsum_coeff] at hcoeff
    have hq0_term : vermaCoeff (q1Act (Polynomial.aeval H1 q0) (vermaSingle (-1) k 1)) n = 0 := by
      rw [q1Act_aeval, vermaCoeff_smul, vermaCoeff_single, if_neg (by omega), mul_zero]
    have hP_sum : (∑ x ∈ P.support, vermaCoeff (q1Act (Polynomial.aeval H1 (P x) * E1 ^ (x + 1))
        (vermaSingle (-1) k 1)) n) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hx_le : x ≤ P.support.sup id := Finset.le_sup (f := id) hx
      rw [map_mul, Module.End.mul_apply, q1Act_E1_pow_ge (by omega), map_smul, q1Act_aeval,
        smul_smul, vermaCoeff_smul, vermaCoeff_single, if_neg (by omega), mul_zero]
    have hR_sum : (∑ x ∈ R.support, vermaCoeff (q1Act (Polynomial.aeval H1 (R x) * F1 ^ (x + 1))
        (vermaSingle (-1) k 1)) n) = (R m).eval (-1 - 2 * (n : ℂ)) := by
      by_cases hmR : m ∈ R.support
      · rw [Finset.sum_eq_single m]
        · rw [map_mul, Module.End.mul_apply, q1Act_F1_pow, q1Act_aeval, vermaCoeff_smul,
            vermaCoeff_single, if_pos hkn.symm, mul_one, hkn]
        · intro x _ hxm
          rw [map_mul, Module.End.mul_apply, q1Act_F1_pow, q1Act_aeval, vermaCoeff_smul,
            vermaCoeff_single, if_neg (by omega), mul_zero]
        · intro hm'; exact absurd hmR hm'
      · have hRm : R m = 0 := Finsupp.notMem_support_iff.mp hmR
        rw [hRm, Polynomial.eval_zero]
        refine Finset.sum_eq_zero fun x hx => ?_
        have hxm : x ≠ m := fun h => hmR (h ▸ hx)
        rw [map_mul, Module.End.mul_apply, q1Act_F1_pow, q1Act_aeval, vermaCoeff_smul,
          vermaCoeff_single, if_neg (by omega), mul_zero]
    rw [hq0_term, hP_sum, hR_sum, add_zero, zero_add] at hcoeff
    exact hcoeff
  subst hR
  have hq0 : q0 = 0 := by
    apply poly_eval_neg_two_eq_zero (N := P.support.sup id + 1)
    intro k hk
    have hcoeff := congrArg (fun x => vermaCoeff (q1Act x (vermaSingle (-1) k 1)) k) h
    rw [map_zero, LinearMap.zero_apply, vermaCoeff_zero] at hcoeff
    dsimp [nfEval] at hcoeff
    simp only [add_zero, map_add, LinearMap.add_apply, Finsupp.sum, map_sum,
      LinearMap.sum_apply, vermaCoeff_add] at hcoeff
    have hsum_coeff : vermaCoeff (∑ x ∈ P.support, q1Act (Polynomial.aeval H1 (P x) * E1 ^ (x + 1))
        (vermaSingle (-1) k 1)) k =
        ∑ x ∈ P.support, vermaCoeff (q1Act (Polynomial.aeval H1 (P x) * E1 ^ (x + 1))
          (vermaSingle (-1) k 1)) k := by
      induction P.support using Finset.induction_on with
      | empty => simp [vermaCoeff_zero]
      | insert a s ha ihs =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, vermaCoeff_add, ihs]
    rw [hsum_coeff] at hcoeff
    have hP_sum : (∑ x ∈ P.support, vermaCoeff (q1Act (Polynomial.aeval H1 (P x) * E1 ^ (x + 1))
        (vermaSingle (-1) k 1)) k) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hx_le : x ≤ P.support.sup id := Finset.le_sup (f := id) hx
      rw [map_mul, Module.End.mul_apply, q1Act_E1_pow_ge (by omega), map_smul, q1Act_aeval,
        smul_smul, vermaCoeff_smul, vermaCoeff_single, if_neg (by omega), mul_zero]
    rw [q1Act_aeval, vermaCoeff_smul, vermaCoeff_single, if_pos rfl, mul_one, hP_sum, add_zero] at hcoeff
    exact hcoeff
  subst hq0
  refine ⟨rfl, ?_, rfl⟩
  refine Finsupp.ext fun m => ?_
  rw [Finsupp.coe_zero, Pi.zero_apply]
  apply poly_eval_neg_two_eq_zero (N := 0)
  intro n _
  set k := n + (m + 1)
  have hcoeff := congrArg (fun x => vermaCoeff (q1Act x (vermaSingle (-1) k 1)) n) h
  rw [map_zero, LinearMap.zero_apply, vermaCoeff_zero] at hcoeff
  dsimp [nfEval] at hcoeff
  simp only [map_zero, zero_add, add_zero, Finsupp.sum, map_sum, LinearMap.sum_apply] at hcoeff
  have hsum_coeff : vermaCoeff (∑ x ∈ P.support, q1Act (Polynomial.aeval H1 (P x) * E1 ^ (x + 1))
      (vermaSingle (-1) k 1)) n =
      ∑ x ∈ P.support, vermaCoeff (q1Act (Polynomial.aeval H1 (P x) * E1 ^ (x + 1))
        (vermaSingle (-1) k 1)) n := by
    induction P.support using Finset.induction_on with
    | empty => simp [vermaCoeff_zero]
    | insert a s ha ihs =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, vermaCoeff_add, ihs]
  rw [hsum_coeff] at hcoeff
  have hP_sum : (∑ x ∈ P.support, vermaCoeff (q1Act (Polynomial.aeval H1 (P x) * E1 ^ (x + 1))
      (vermaSingle (-1) k 1)) n) = cE (m + 1) k * (P m).eval (-1 - 2 * (n : ℂ)) := by
    by_cases hmP : m ∈ P.support
    · rw [Finset.sum_eq_single m]
      · rw [map_mul, Module.End.mul_apply, q1Act_E1_pow_ge (by omega), map_smul, q1Act_aeval,
          smul_smul, vermaCoeff_smul, vermaCoeff_single, if_pos (by omega), mul_one,
          show k - (m + 1) = n by omega, mul_comm]
      · intro x _ hxm
        by_cases hle : x + 1 ≤ k
        · rw [map_mul, Module.End.mul_apply, q1Act_E1_pow_ge hle, map_smul, q1Act_aeval,
            smul_smul, vermaCoeff_smul, vermaCoeff_single, if_neg (by omega), mul_zero]
        · rw [map_mul, Module.End.mul_apply, q1Act_E1_pow_lt (by omega), map_zero, vermaCoeff_zero]
      · intro hm'; exact absurd hmP hm'
    · have hPm : P m = 0 := Finsupp.notMem_support_iff.mp hmP
      rw [hPm, Polynomial.eval_zero, mul_zero]
      refine Finset.sum_eq_zero fun x hx => ?_
      have hxm : x ≠ m := fun h => hmP (h ▸ hx)
      by_cases hle : x + 1 ≤ k
      · rw [map_mul, Module.End.mul_apply, q1Act_E1_pow_ge hle, map_smul, q1Act_aeval,
          smul_smul, vermaCoeff_smul, vermaCoeff_single, if_neg (by omega), mul_zero]
      · rw [map_mul, Module.End.mul_apply, q1Act_E1_pow_lt (by omega), map_zero, vermaCoeff_zero]
  rw [hP_sum] at hcoeff
  exact (mul_eq_zero.mp hcoeff).resolve_left (cE_ne_zero (by omega))

noncomputable def adH (x : Q1) : Q1 := H1 * x - x * H1

lemma adH_add (x y : Q1) : adH (x + y) = adH x + adH y := by
  dsimp [adH]
  rw [mul_add, add_mul]
  abel

lemma adH_sub (x y : Q1) : adH (x - y) = adH x - adH y := by
  dsimp [adH]
  rw [mul_sub, sub_mul]
  abel

lemma adH_zero : adH 0 = 0 := by simp [adH]

lemma adH_smul (c : ℂ) (x : Q1) : adH (c • x) = c • adH x := by
  dsimp [adH]
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]

lemma adH_mul (x y : Q1) : adH (x * y) = adH x * y + x * adH y := by
  dsimp [adH]
  simp only [sub_mul, mul_sub, mul_assoc]
  abel

lemma H1_comm_aeval (p : Polynomial ℂ) : H1 * Polynomial.aeval H1 p = Polynomial.aeval H1 p * H1 := by
  calc
    H1 * Polynomial.aeval H1 p = Polynomial.aeval H1 (Polynomial.X * p) := H1_mul_aeval p
    _ = Polynomial.aeval H1 (p * Polynomial.X) := by rw [mul_comm]
    _ = Polynomial.aeval H1 p * Polynomial.aeval H1 (Polynomial.X : Polynomial ℂ) := map_mul _ p _
    _ = Polynomial.aeval H1 p * H1 := by rw [Polynomial.aeval_X]

lemma adH_aeval (p : Polynomial ℂ) : adH (Polynomial.aeval H1 p) = 0 := by
  rw [adH, H1_comm_aeval, sub_self]

lemma adH_E1 : adH E1 = (2 : ℂ) • E1 := by
  dsimp [adH]
  rw [H1_E1_comm, add_sub_cancel_left]

lemma adH_F1 : adH F1 = (-2 : ℂ) • F1 := by
  dsimp [adH]
  rw [F1_H1_comm, neg_smul]
  abel

lemma adH_E1_pow (m : ℕ) : adH (E1 ^ m) = (2 * (m : ℂ)) • E1 ^ m := by
  induction m with
  | zero => simp [adH]
  | succ k ih =>
    rw [pow_succ, adH_mul, ih, adH_E1, smul_mul_assoc, mul_smul_comm, ← add_smul]
    congr 1
    push_cast
    ring

lemma adH_F1_pow (m : ℕ) : adH (F1 ^ m) = (-(2 * (m : ℂ))) • F1 ^ m := by
  induction m with
  | zero => simp [adH]
  | succ k ih =>
    rw [pow_succ, adH_mul, ih, adH_F1, smul_mul_assoc, mul_smul_comm, ← add_smul]
    congr 1
    push_cast
    ring

lemma adH_aeval_E1_pow (p : Polynomial ℂ) (m : ℕ) :
    adH (Polynomial.aeval H1 p * E1 ^ m) = (2 * (m : ℂ)) • (Polynomial.aeval H1 p * E1 ^ m) := by
  rw [adH_mul, adH_aeval, zero_mul, zero_add, adH_E1_pow, mul_smul_comm]

lemma adH_aeval_F1_pow (p : Polynomial ℂ) (m : ℕ) :
    adH (Polynomial.aeval H1 p * F1 ^ m) = (-(2 * (m : ℂ))) • (Polynomial.aeval H1 p * F1 ^ m) := by
  rw [adH_mul, adH_aeval, zero_mul, zero_add, adH_F1_pow, mul_smul_comm]

lemma adH_finset_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (g : ι → Q1) :
    adH (∑ i ∈ s, g i) = ∑ i ∈ s, adH (g i) := by
  induction s using Finset.induction_on with
  | empty => simp [adH_zero]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, adH_add, ih]

noncomputable def scaleKeys (f : ℕ → ℂ) (F : ℕ →₀ Polynomial ℂ) : ℕ →₀ Polynomial ℂ :=
  { support := F.support.filter fun m => f m ≠ 0
    toFun := fun m => f m • F m
    mem_support_toFun := fun m => by
      simp only [Finset.mem_filter, Finsupp.mem_support_iff, ne_eq, smul_eq_zero, not_or]
      tauto }

@[simp]
lemma scaleKeys_apply (f : ℕ → ℂ) (F : ℕ →₀ Polynomial ℂ) (m : ℕ) :
    scaleKeys f F m = f m • F m := rfl

@[simp]
lemma scaleKeys_zero (f : ℕ → ℂ) : scaleKeys f 0 = 0 := by
  ext m
  simp

lemma scaleKeys_support_subset (f : ℕ → ℂ) (F : ℕ →₀ Polynomial ℂ) :
    (scaleKeys f F).support ⊆ F.support :=
  fun _ hm => (Finset.mem_filter.mp hm).1

lemma sum_scaleKeys_E (f : ℕ → ℂ) (P : ℕ →₀ Polynomial ℂ) :
    (scaleKeys f P).sum (fun m p => Polynomial.aeval H1 p * E1 ^ (m + 1)) =
      P.sum (fun m p => f m • (Polynomial.aeval H1 p * E1 ^ (m + 1))) := by
  dsimp [Finsupp.sum]
  rw [Finset.sum_subset (scaleKeys_support_subset f P)]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_smul, smul_mul_assoc]
  · intro m _ hm
    have h0 : f m • P m = 0 := Finsupp.notMem_support_iff.mp hm
    change Polynomial.aeval H1 (f m • P m) * E1 ^ (m + 1) = 0
    rw [h0, map_zero, zero_mul]

lemma sum_scaleKeys_F (f : ℕ → ℂ) (R : ℕ →₀ Polynomial ℂ) :
    (scaleKeys f R).sum (fun m r => Polynomial.aeval H1 r * F1 ^ (m + 1)) =
      R.sum (fun m r => f m • (Polynomial.aeval H1 r * F1 ^ (m + 1))) := by
  dsimp [Finsupp.sum]
  rw [Finset.sum_subset (scaleKeys_support_subset f R)]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_smul, smul_mul_assoc]
  · intro m _ hm
    have h0 : f m • R m = 0 := Finsupp.notMem_support_iff.mp hm
    change Polynomial.aeval H1 (f m • R m) * F1 ^ (m + 1) = 0
    rw [h0, map_zero, zero_mul]

lemma adH_sub_smul_nfEval (c : ℂ) (q0 : Polynomial ℂ) (P R : ℕ →₀ Polynomial ℂ) :
    adH (nfEval q0 P R) - c • nfEval q0 P R =
      nfEval (-c • q0)
        (scaleKeys (fun m => 2 * ((m + 1 : ℕ) : ℂ) - c) P)
        (scaleKeys (fun m => -(2 * ((m + 1 : ℕ) : ℂ)) - c) R) := by
  dsimp [nfEval]
  rw [adH_add, adH_add, adH_aeval, zero_add, smul_add, smul_add]
  have hq : -c • Polynomial.aeval H1 q0 = Polynomial.aeval H1 (-c • q0) := by
    rw [map_smul, neg_smul]
  have hP : adH (P.sum fun m p => Polynomial.aeval H1 p * E1 ^ (m + 1)) -
      c • (P.sum fun m p => Polynomial.aeval H1 p * E1 ^ (m + 1)) =
      (scaleKeys (fun m => 2 * ((m + 1 : ℕ) : ℂ) - c) P).sum
        fun m p => Polynomial.aeval H1 p * E1 ^ (m + 1) := by
    rw [sum_scaleKeys_E]
    dsimp [Finsupp.sum]
    rw [adH_finset_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [adH_aeval_E1_pow, ← sub_smul]
  have hR : adH (R.sum fun m r => Polynomial.aeval H1 r * F1 ^ (m + 1)) -
      c • (R.sum fun m r => Polynomial.aeval H1 r * F1 ^ (m + 1)) =
      (scaleKeys (fun m => -(2 * ((m + 1 : ℕ) : ℂ)) - c) R).sum
        fun m r => Polynomial.aeval H1 r * F1 ^ (m + 1) := by
    rw [sum_scaleKeys_F]
    dsimp [Finsupp.sum]
    rw [adH_finset_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [adH_aeval_F1_pow, ← sub_smul]
  rw [← hP, ← hR, ← hq]
  rw [neg_smul]
  abel

noncomputable def prodE : ℕ → Polynomial ℂ
  | 0 => 1
  | k + 1 => (Polynomial.C (-1 / 4 : ℂ) * (Polynomial.X - 1) ^ 2).comp
      (Polynomial.X - Polynomial.C (2 * (k : ℂ))) * prodE k

noncomputable def prodF : ℕ → Polynomial ℂ
  | 0 => 1
  | k + 1 => (Polynomial.C (-1 / 4 : ℂ) * (Polynomial.X + 1) ^ 2).comp
      (Polynomial.X + Polynomial.C (2 * (k : ℂ))) * prodF k

lemma E1_pow_mul_F1_pow (k : ℕ) : E1 ^ k * F1 ^ k = Polynomial.aeval H1 (prodE k) := by
  induction k with
  | zero => simp [prodE]
  | succ k ih =>
    rw [prodE, pow_succ, pow_succ', mul_assoc (E1 ^ k) E1 (F1 * F1 ^ k), ← mul_assoc E1 F1 (F1 ^ k),
      E1_F1_eq, ← mul_assoc, E1_pow_mul_aeval, mul_assoc, ih, aeval_H1_mul]

lemma F1_pow_mul_E1_pow (k : ℕ) : F1 ^ k * E1 ^ k = Polynomial.aeval H1 (prodF k) := by
  induction k with
  | zero => simp [prodF]
  | succ k ih =>
    rw [prodF, pow_succ, pow_succ', mul_assoc (F1 ^ k) F1 (E1 * E1 ^ k), ← mul_assoc F1 E1 (E1 ^ k),
      F1_E1_eq, ← mul_assoc, F1_pow_mul_aeval, mul_assoc, ih, aeval_H1_mul]

lemma prodE_ne_zero (k : ℕ) : prodE k ≠ 0 := by
  induction k with
  | zero => simp [prodE]
  | succ k ih =>
    rw [prodE]
    refine mul_ne_zero (fun h0 => ?_) ih
    have hev := congrArg (fun p : Polynomial ℂ => p.eval (2 * (k : ℂ))) h0
    simp only [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      sub_self, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_one, zero_sub, neg_sq,
      Polynomial.eval_zero] at hev
    norm_num at hev

lemma prodF_ne_zero (k : ℕ) : prodF k ≠ 0 := by
  induction k with
  | zero => simp [prodF]
  | succ k ih =>
    rw [prodF]
    refine mul_ne_zero (fun h0 => ?_) ih
    have hev := congrArg (fun p : Polynomial ℂ => p.eval (-2 * (k : ℂ))) h0
    simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      neg_mul, neg_add_cancel, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_one,
      zero_add, one_pow, mul_one, Polynomial.eval_zero] at hev
    norm_num at hev

lemma ideal_mem_smul {I : TwoSidedIdeal Q1} (c : ℂ) {x : Q1} (hx : x ∈ I) : c • x ∈ I := by
  rw [Algebra.smul_def]
  exact I.mul_mem_left (algebraMap ℂ Q1 c) x hx

lemma adH_mem {I : TwoSidedIdeal Q1} {x : Q1} (hx : x ∈ I) : adH x ∈ I :=
  I.sub_mem (I.mul_mem_left H1 x hx) (I.mul_mem_right x H1 hx)

lemma ideal_has_nonzero_poly (I : TwoSidedIdeal Q1) (hI : I ≠ ⊥) :
    ∃ q : Polynomial ℂ, q ≠ 0 ∧ Polynomial.aeval H1 q ∈ I := by
  have hx_ex : ∃ x ∈ I, x ≠ 0 := by
    by_contra h
    push Not at h
    exact hI (le_antisymm (fun x hx => (TwoSidedIdeal.mem_bot (x := x)).mpr (h x hx)) bot_le)
  rcases hx_ex with ⟨x₀, hx₀I, hx₀ne⟩
  obtain ⟨q0₀, P₀, R₀, rfl⟩ := nfEval_surj x₀
  have hstrong : ∀ n : ℕ, ∀ x ∈ I, x ≠ 0 → ∀ q0 P R, x = nfEval q0 P R →
      P.support.card + R.support.card = n →
      ∃ q : Polynomial ℂ, q ≠ 0 ∧ Polynomial.aeval H1 q ∈ I := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rintro x hxI hxne q0 P R rfl hn
      by_cases hn0 : n = 0
      · have hPc : P.support.card = 0 := by omega
        have hRc : R.support.card = 0 := by omega
        have hP : P = 0 := Finsupp.support_eq_empty.mp (Finset.card_eq_zero.mp hPc)
        have hR : R = 0 := Finsupp.support_eq_empty.mp (Finset.card_eq_zero.mp hRc)
        subst hP hR
        refine ⟨q0, fun hq0 => hxne ?_, ?_⟩
        · simp [nfEval, hq0]
        · simpa [nfEval] using hxI
      · by_cases hn1 : n = 1
        · by_cases hPc : P.support.card = 1
          · have hRc : R.support.card = 0 := by omega
            have hR : R = 0 := Finsupp.support_eq_empty.mp (Finset.card_eq_zero.mp hRc)
            obtain ⟨m, hm⟩ := Finset.card_eq_one.mp hPc
            have hm_mem : m ∈ P.support := hm ▸ Finset.mem_singleton_self m
            have hPm : P m ≠ 0 := Finsupp.mem_support_iff.mp hm_mem
            have had : adH (nfEval q0 P R) ∈ I := adH_mem hxI
            have had_eq := adH_sub_smul_nfEval 0 q0 P R
            rw [zero_smul, sub_zero, neg_zero, zero_smul] at had_eq
            have had2 : adH (nfEval q0 P R) =
                (2 * ((m + 1 : ℕ) : ℂ)) • (Polynomial.aeval H1 (P m) * E1 ^ (m + 1)) := by
              rw [had_eq, hR, scaleKeys_zero]
              dsimp [nfEval]
              rw [map_zero, zero_add, add_zero, sum_scaleKeys_E]
              dsimp [Finsupp.sum]
              rw [hm, Finset.sum_singleton, sub_zero]
            have hc0 : (2 * ((m + 1 : ℕ) : ℂ)) ≠ 0 := by
              have hcast : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
              exact mul_ne_zero two_ne_zero hcast
            have hy1 : Polynomial.aeval H1 (P m) * E1 ^ (m + 1) ∈ I := by
              have hs := ideal_mem_smul (2 * ((m + 1 : ℕ) : ℂ))⁻¹ had
              rw [had2, smul_smul, inv_mul_cancel₀ hc0, one_smul] at hs
              exact hs
            have hy2 : (Polynomial.aeval H1 (P m) * E1 ^ (m + 1)) * F1 ^ (m + 1) ∈ I :=
              I.mul_mem_right _ (F1 ^ (m + 1)) hy1
            rw [mul_assoc, E1_pow_mul_F1_pow, aeval_H1_mul] at hy2
            exact ⟨P m * prodE (m + 1), mul_ne_zero hPm (prodE_ne_zero (m + 1)), hy2⟩
          · have hRc : R.support.card = 1 := by omega
            have hPc0 : P.support.card = 0 := by omega
            have hP : P = 0 := Finsupp.support_eq_empty.mp (Finset.card_eq_zero.mp hPc0)
            obtain ⟨m, hm⟩ := Finset.card_eq_one.mp hRc
            have hm_mem : m ∈ R.support := hm ▸ Finset.mem_singleton_self m
            have hRm : R m ≠ 0 := Finsupp.mem_support_iff.mp hm_mem
            have had : adH (nfEval q0 P R) ∈ I := adH_mem hxI
            have had_eq := adH_sub_smul_nfEval 0 q0 P R
            rw [zero_smul, sub_zero, neg_zero, zero_smul] at had_eq
            have had2 : adH (nfEval q0 P R) =
                (-(2 * ((m + 1 : ℕ) : ℂ))) • (Polynomial.aeval H1 (R m) * F1 ^ (m + 1)) := by
              rw [had_eq, hP, scaleKeys_zero]
              dsimp [nfEval]
              rw [map_zero, zero_add, zero_add, sum_scaleKeys_F]
              dsimp [Finsupp.sum]
              rw [hm, Finset.sum_singleton, sub_zero]
            have hc0 : -(2 * ((m + 1 : ℕ) : ℂ)) ≠ 0 := by
              have hcast : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
              exact neg_ne_zero.mpr (mul_ne_zero two_ne_zero hcast)
            have hy1 : Polynomial.aeval H1 (R m) * F1 ^ (m + 1) ∈ I := by
              have hs := ideal_mem_smul (-(2 * ((m + 1 : ℕ) : ℂ)))⁻¹ had
              rw [had2, smul_smul, inv_mul_cancel₀ hc0, one_smul] at hs
              exact hs
            have hy2 : (Polynomial.aeval H1 (R m) * F1 ^ (m + 1)) * E1 ^ (m + 1) ∈ I :=
              I.mul_mem_right _ (E1 ^ (m + 1)) hy1
            rw [mul_assoc, F1_pow_mul_E1_pow, aeval_H1_mul] at hy2
            exact ⟨R m * prodF (m + 1), mul_ne_zero hRm (prodF_ne_zero (m + 1)), hy2⟩
        · have hn2 : 2 ≤ n := by omega
          by_cases hPne : P.support.Nonempty
          · obtain ⟨a, ha⟩ := hPne
            let c : ℂ := 2 * ((a + 1 : ℕ) : ℂ)
            let P' := scaleKeys (fun m => 2 * ((m + 1 : ℕ) : ℂ) - c) P
            let R' := scaleKeys (fun m => -(2 * ((m + 1 : ℕ) : ℂ)) - c) R
            have hyI : adH (nfEval q0 P R) - c • nfEval q0 P R ∈ I :=
              I.sub_mem (adH_mem hxI) (ideal_mem_smul c hxI)
            have hPsup : P'.support = P.support.erase a := by
              ext m
              simp only [P', Finset.mem_erase, ne_eq, Finsupp.mem_support_iff, scaleKeys_apply,
                smul_eq_zero, not_or]
              constructor
              · rintro ⟨hmf, hmP⟩
                refine ⟨fun hma => hmf ?_, hmP⟩
                subst hma; simp [c]
              · rintro ⟨hma, hmP⟩
                refine ⟨fun hsub => hma ?_, hmP⟩
                have hc_eq : 2 * ((m + 1 : ℕ) : ℂ) = 2 * ((a + 1 : ℕ) : ℂ) := sub_eq_zero.mp hsub
                have hcast : ((m + 1 : ℕ) : ℂ) = ((a + 1 : ℕ) : ℂ) := by linear_combination hc_eq / 2
                exact Nat.succ.inj (Nat.cast_injective hcast)
            have hRsup : R'.support = R.support := by
              ext m
              simp only [R', Finsupp.mem_support_iff, scaleKeys_apply, ne_eq, smul_eq_zero, not_or]
              constructor
              · rintro ⟨_, hmR⟩; exact hmR
              · intro hmR
                refine ⟨fun hsub => ?_, hmR⟩
                have hsub' : -(2 * ((m : ℂ) + 1)) - 2 * ((a : ℂ) + 1) = 0 := by
                  simpa [c, Nat.cast_add, Nat.cast_one] using hsub
                have heq : ((m + 1 : ℕ) + (a + 1) : ℕ) = 0 := by
                  apply Nat.cast_injective (R := ℂ)
                  push_cast
                  linear_combination -hsub' / 2
                omega
            have hPcard : P'.support.card = P.support.card - 1 := by
              rw [hPsup, Finset.card_erase_of_mem ha]
            have hRcard : R'.support.card = R.support.card := by rw [hRsup]
            have hsum_card : P'.support.card + R'.support.card < n := by
              have h1 : 1 ≤ P.support.card := Finset.card_pos.mpr ⟨a, ha⟩
              omega
            have hyne : nfEval (-c • q0) P' R' ≠ 0 := by
              intro h0
              have htriple := nfEval_eq_zero h0
              have hP0 : P' = 0 := htriple.2.1
              have hR0 : R' = 0 := htriple.2.2
              have hPc0 : P'.support.card = 0 := by rw [hP0, Finsupp.support_zero, Finset.card_empty]
              have hRc0 : R'.support.card = 0 := by rw [hR0, Finsupp.support_zero, Finset.card_empty]
              have h1 : 1 ≤ P.support.card := Finset.card_pos.mpr ⟨a, ha⟩
              omega
            rw [adH_sub_smul_nfEval] at hyI
            exact ih (P'.support.card + R'.support.card) hsum_card _ hyI hyne (-c • q0) P' R' rfl rfl
          · rw [Finset.not_nonempty_iff_eq_empty] at hPne
            have hRc : 2 ≤ R.support.card := by rw [hPne, Finset.card_empty, zero_add] at hn; omega
            have hRne : R.support.Nonempty := Finset.card_pos.mp (by omega)
            obtain ⟨a, ha⟩ := hRne
            let c : ℂ := -(2 * ((a + 1 : ℕ) : ℂ))
            let P' := scaleKeys (fun m => 2 * ((m + 1 : ℕ) : ℂ) - c) P
            let R' := scaleKeys (fun m => -(2 * ((m + 1 : ℕ) : ℂ)) - c) R
            have hyI : adH (nfEval q0 P R) - c • nfEval q0 P R ∈ I :=
              I.sub_mem (adH_mem hxI) (ideal_mem_smul c hxI)
            have hP0 : P = 0 := Finsupp.support_eq_empty.mp hPne
            have hP'0 : P' = 0 := by simp [P', hP0]
            have hRsup : R'.support = R.support.erase a := by
              ext m
              simp only [R', Finset.mem_erase, ne_eq, Finsupp.mem_support_iff, scaleKeys_apply,
                smul_eq_zero, not_or]
              constructor
              · rintro ⟨hmf, hmR⟩
                refine ⟨fun hma => hmf ?_, hmR⟩
                subst hma; simp [c]
              · rintro ⟨hma, hmR⟩
                refine ⟨fun hsub => hma ?_, hmR⟩
                have hc_eq : -(2 * ((m + 1 : ℕ) : ℂ)) = -(2 * ((a + 1 : ℕ) : ℂ)) := sub_eq_zero.mp hsub
                have hcast : ((m + 1 : ℕ) : ℂ) = ((a + 1 : ℕ) : ℂ) := by linear_combination -hc_eq / 2
                exact Nat.succ.inj (Nat.cast_injective hcast)
            have hsum_card : P'.support.card + R'.support.card < n := by
              rw [hP'0, Finsupp.support_zero, Finset.card_empty, zero_add, hRsup,
                Finset.card_erase_of_mem ha]
              omega
            have hyne : nfEval (-c • q0) P' R' ≠ 0 := by
              intro h0
              have htriple := nfEval_eq_zero h0
              have hR0 : R' = 0 := htriple.2.2
              have hRc0 : R'.support.card = 0 := by rw [hR0, Finsupp.support_zero, Finset.card_empty]
              rw [hRsup, Finset.card_erase_of_mem ha] at hRc0
              omega
            rw [adH_sub_smul_nfEval] at hyI
            exact ih (P'.support.card + R'.support.card) hsum_card _ hyI hyne (-c • q0) P' R' rfl rfl
  exact hstrong (P₀.support.card + R₀.support.card) _ hx₀I hx₀ne q0₀ P₀ R₀ rfl rfl

lemma q1_ideal_mul_E_F {I : TwoSidedIdeal Q1} {q : Polynomial ℂ}
    (hq : Polynomial.aeval H1 q ∈ I) :
    Polynomial.aeval H1 (q.comp (Polynomial.X - Polynomial.C 2) * (Polynomial.X - 1) ^ 2) ∈ I := by
  have h1 : E1 * Polynomial.aeval H1 q * F1 ∈ I :=
    I.mul_mem_right _ F1 (I.mul_mem_left E1 _ hq)
  rw [E1_mul_aeval, mul_assoc, E1_F1_eq, aeval_H1_mul] at h1
  have h2 := I.mul_mem_left (algebraMap ℂ Q1 (-4)) _ h1
  rw [← Polynomial.aeval_C H1 (-4), aeval_H1_mul] at h2
  have h4 : Polynomial.C (-4 : ℂ) * (q.comp (Polynomial.X - Polynomial.C 2) *
      (Polynomial.C (-1 / 4 : ℂ) * (Polynomial.X - 1) ^ 2)) =
      q.comp (Polynomial.X - Polynomial.C 2) * (Polynomial.X - 1) ^ 2 := by
    calc
      Polynomial.C (-4 : ℂ) * (q.comp (Polynomial.X - Polynomial.C 2) *
          (Polynomial.C (-1 / 4 : ℂ) * (Polynomial.X - 1) ^ 2)) =
          q.comp (Polynomial.X - Polynomial.C 2) *
            ((Polynomial.C (-4 : ℂ) * Polynomial.C (-1 / 4 : ℂ)) * (Polynomial.X - 1) ^ 2) := by ring
      _ = q.comp (Polynomial.X - Polynomial.C 2) * (Polynomial.X - 1) ^ 2 := by
        rw [← Polynomial.C_mul]; norm_num
  rwa [h4] at h2

lemma q1_ideal_mul_F_E {I : TwoSidedIdeal Q1} {q : Polynomial ℂ}
    (hq : Polynomial.aeval H1 q ∈ I) :
    Polynomial.aeval H1 (q.comp (Polynomial.X + Polynomial.C 2) * (Polynomial.X + 1) ^ 2) ∈ I := by
  have h1 : F1 * Polynomial.aeval H1 q * E1 ∈ I :=
    I.mul_mem_right _ E1 (I.mul_mem_left F1 _ hq)
  rw [F1_mul_aeval, mul_assoc, F1_E1_eq, aeval_H1_mul] at h1
  have h2 := I.mul_mem_left (algebraMap ℂ Q1 (-4)) _ h1
  rw [← Polynomial.aeval_C H1 (-4), aeval_H1_mul] at h2
  have h4 : Polynomial.C (-4 : ℂ) * (q.comp (Polynomial.X + Polynomial.C 2) *
      (Polynomial.C (-1 / 4 : ℂ) * (Polynomial.X + 1) ^ 2)) =
      q.comp (Polynomial.X + Polynomial.C 2) * (Polynomial.X + 1) ^ 2 := by
    calc
      Polynomial.C (-4 : ℂ) * (q.comp (Polynomial.X + Polynomial.C 2) *
          (Polynomial.C (-1 / 4 : ℂ) * (Polynomial.X + 1) ^ 2)) =
          q.comp (Polynomial.X + Polynomial.C 2) *
            ((Polynomial.C (-4 : ℂ) * Polynomial.C (-1 / 4 : ℂ)) * (Polynomial.X + 1) ^ 2) := by ring
      _ = q.comp (Polynomial.X + Polynomial.C 2) * (Polynomial.X + 1) ^ 2 := by
        rw [← Polynomial.C_mul]; norm_num
  rwa [h4] at h2

lemma q1_ideal_eq_bot_or_top (I : TwoSidedIdeal Q1) : I = ⊥ ∨ I = ⊤ := by
  by_cases hI : I = ⊥
  · exact Or.inl hI
  · right
    obtain ⟨q₀, hq₀ne, hq₀mem⟩ := ideal_has_nonzero_poly I hI
    have h1 : (1 : Q1) ∈ I := by
      have hdeg : ∀ d : ℕ, ∀ q : Polynomial ℂ, q.natDegree = d → q ≠ 0 →
          Polynomial.aeval H1 q ∈ I → (1 : Q1) ∈ I := by
        intro d
        induction d using Nat.strong_induction_on with
        | h d ih =>
          intro q hd hqne hqI
          by_cases hd0 : d = 0
          · have hqC : q = Polynomial.C (q.coeff 0) :=
              Polynomial.eq_C_of_natDegree_eq_zero (hd.trans hd0)
            have hc0 : q.coeff 0 ≠ 0 := fun hc => hqne (by rw [hqC, hc, map_zero])
            rw [hqC, Polynomial.aeval_C] at hqI
            have hinv := I.mul_mem_left (algebraMap ℂ Q1 (q.coeff 0)⁻¹) _ hqI
            rw [← map_mul, inv_mul_cancel₀ hc0, map_one] at hinv
            exact hinv
          · have hdpos : 0 < q.natDegree := by omega
            have hdeg0 : q.degree ≠ 0 := by
              intro h0
              have hle : q.natDegree = 0 :=
                Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
              omega
            obtain ⟨r₀, hr₀⟩ := IsAlgClosed.exists_root q hdeg0
            let Rset : Finset ℂ := q.roots.toFinset
            have hRne : Rset.Nonempty := ⟨r₀, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hqne).mpr hr₀)⟩
            let pE : Polynomial ℂ := q.comp (Polynomial.X - Polynomial.C 2) * (Polynomial.X - 1) ^ 2
            let pF : Polynomial ℂ := q.comp (Polynomial.X + Polynomial.C 2) * (Polynomial.X + 1) ^ 2
            have hpEI : Polynomial.aeval H1 pE ∈ I := q1_ideal_mul_E_F hqI
            have hpFI : Polynomial.aeval H1 pF ∈ I := q1_ideal_mul_F_E hqI
            by_cases hmodE : pE % q = 0
            · by_cases hmodF : pF % q = 0
              · have hdvdE : q ∣ pE :=
                  ⟨pE / q, by rw [← add_zero (q * (pE / q)), ← hmodE, EuclideanDomain.div_add_mod]⟩
                have hdvdF : q ∣ pF :=
                  ⟨pF / q, by rw [← add_zero (q * (pF / q)), ← hmodF, EuclideanDomain.div_add_mod]⟩
                obtain ⟨zmax, hzmax_mem, hzmax_max⟩ := Finset.exists_max_image Rset (fun w : ℂ => w.re) hRne
                obtain ⟨zmin, hzmin_mem, hzmin_min⟩ := Finset.exists_min_image Rset (fun w : ℂ => w.re) hRne
                have hzmax_root : q.eval zmax = 0 :=
                  (Polynomial.mem_roots hqne).mp (Multiset.mem_toFinset.mp hzmax_mem)
                have hzmin_root : q.eval zmin = 0 :=
                  (Polynomial.mem_roots hqne).mp (Multiset.mem_toFinset.mp hzmin_mem)
                have hzmax_eq : zmax = -1 := by
                  rcases hdvdF with ⟨g, hg⟩
                  have hev := congrArg (fun p : Polynomial ℂ => p.eval zmax) hg
                  have hev2 : Polynomial.eval zmax (q * g) = 0 := by
                    rw [Polynomial.eval_mul, hzmax_root, zero_mul]
                  rw [hev2] at hev
                  simp only [pF, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add,
                    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_one] at hev
                  rcases mul_eq_zero.mp hev with hq2 | hsq
                  · have hmem2 : zmax + 2 ∈ Rset :=
                      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hqne).mpr hq2)
                    have hle := hzmax_max (zmax + 2) hmem2
                    have hre : (zmax + 2).re = zmax.re + 2 := by simp
                    linarith
                  · have hz1 : zmax + 1 = 0 := mul_self_eq_zero.mp (by simpa [sq] using hsq)
                    linear_combination hz1
                have hzmin_eq : zmin = 1 := by
                  rcases hdvdE with ⟨g, hg⟩
                  have hev := congrArg (fun p : Polynomial ℂ => p.eval zmin) hg
                  have hev2 : Polynomial.eval zmin (q * g) = 0 := by
                    rw [Polynomial.eval_mul, hzmin_root, zero_mul]
                  rw [hev2] at hev
                  simp only [pE, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_sub,
                    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_one] at hev
                  rcases mul_eq_zero.mp hev with hq2 | hsq
                  · have hmem2 : zmin - 2 ∈ Rset :=
                      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hqne).mpr hq2)
                    have hle := hzmin_min (zmin - 2) hmem2
                    have hre : (zmin - 2).re = zmin.re - 2 := by simp
                    linarith
                  · have hz1 : zmin - 1 = 0 := mul_self_eq_zero.mp (by simpa [sq] using hsq)
                    linear_combination hz1
                have hle := hzmax_max zmin hzmin_mem
                rw [hzmin_eq, hzmax_eq] at hle
                norm_num at hle
              · have hremI : Polynomial.aeval H1 (pF % q) ∈ I := by
                  have hrem : pF % q = pF - q * (pF / q) :=
                    eq_sub_of_add_eq' (EuclideanDomain.div_add_mod pF q)
                  rw [hrem, map_sub, map_mul (Polynomial.aeval H1) q (pF / q)]
                  exact I.sub_mem hpFI (I.mul_mem_right _ _ hqI)
                have hdeglt : (pF % q).degree < q.degree := Polynomial.degree_mod_lt pF hqne
                rw [Polynomial.degree_eq_natDegree hmodF, Polynomial.degree_eq_natDegree hqne] at hdeglt
                exact ih (pF % q).natDegree (hd ▸ WithBot.coe_lt_coe.mp hdeglt) (pF % q) rfl hmodF hremI
            · have hremI : Polynomial.aeval H1 (pE % q) ∈ I := by
                have hrem : pE % q = pE - q * (pE / q) :=
                  eq_sub_of_add_eq' (EuclideanDomain.div_add_mod pE q)
                rw [hrem, map_sub, map_mul (Polynomial.aeval H1) q (pE / q)]
                exact I.sub_mem hpEI (I.mul_mem_right _ _ hqI)
              have hdeglt : (pE % q).degree < q.degree := Polynomial.degree_mod_lt pE hqne
              rw [Polynomial.degree_eq_natDegree hmodE, Polynomial.degree_eq_natDegree hqne] at hdeglt
              exact ih (pE % q).natDegree (hd ▸ WithBot.coe_lt_coe.mp hdeglt) (pE % q) rfl hmodE hremI
      exact hdeg q₀.natDegree q₀ rfl hq₀ne hq₀mem
    rw [eq_top_iff]
    intro x _
    simpa using I.mul_mem_left x 1 h1

lemma q1_simple : SimpleTwoSidedRing Q1 :=
  ⟨q1_nontrivial, q1_ideal_eq_bot_or_top⟩

end Q1Simple

lemma b0_isPos_iff (i : _) : b0.IsPos i ↔ i = alphaPosRoot := by
  constructor
  · intro hi
    have hpos : 0 < b0.height i := (RootPairing.Base.isPos_iff b0).mp hi
    obtain ⟨f, _, _, hsum⟩ := RootPairing.Base.exists_root_eq_sum_int b0 i
    have hht : b0.height i = ∑ j ∈ b0.support, f j := RootPairing.Base.height_eq_sum hsum
    have hsup : b0.support = {alphaPosRoot} := rfl
    rw [hsup, Finset.sum_singleton] at hht hsum
    have hf_pos : 0 < f alphaPosRoot := hht ▸ hpos
    have hev := LinearMap.congr_fun hsum h0H
    change (LieModule.Weight.toLinear ℂ (↥H0) Sl2 ↑i) h0H =
        f alphaPosRoot • (LieModule.Weight.toLinear ℂ (↥H0) Sl2 ↑alphaPosRoot) h0H at hev
    have hα2 : (LieModule.Weight.toLinear ℂ (↥H0) Sl2 ↑alphaPosRoot) h0H = 2 := alpha0_h0H
    rw [hα2, zsmul_eq_mul] at hev
    have hne_neg2 : (LieModule.Weight.toLinear ℂ (↥H0) Sl2 ↑i) h0H ≠ -2 := by
      intro hm2
      rw [hm2] at hev
      have hcast : (-1 : ℤ) = f alphaPosRoot := by
        apply Int.cast_injective (α := ℂ)
        push_cast
        linear_combination hev / 2
      omega
    rcases root_h0H_cases i with h2 | hm2
    · have heq2 : (f alphaPosRoot : ℂ) * 2 = 2 := hev.symm.trans h2
      have hf1 : f alphaPosRoot = 1 := by
        apply Int.cast_injective (α := ℂ)
        push_cast
        linear_combination heq2 / 2
      rw [hf1, one_zsmul] at hsum
      exact (LieAlgebra.IsKilling.rootSystem H0).root.injective hsum
    · exact absurd hm2 hne_neg2
  · rintro rfl
    exact RootPairing.Base.isPos_of_mem_support (by change alphaPosRoot ∈ ({alphaPosRoot} : Finset _); simp)

lemma coroot_alphaPosRoot :
    LieAlgebra.IsKilling.coroot (alphaPosRoot : LieModule.Weight ℂ (↥H0) Sl2) = h0H := by
  let α : LieModule.Weight ℂ (↥H0) Sl2 := alphaPosRoot
  let x : ↥H0 := (LieAlgebra.IsKilling.cartanEquivDual H0).symm
    (LieModule.Weight.toLinear ℂ (↥H0) Sl2 α)
  let c : ℂ := x.1.1 0 0
  have hx : x = c • h0H := mem_H0_eq_smul x
  have hαx : α x = c * 2 := by
    change alpha0 x = c * 2
    rw [hx, map_smul, alpha0_h0H, smul_eq_mul]
  have hc0 : c ≠ 0 := by
    intro hc
    have hx0 : x = 0 := by rw [hx, hc, zero_smul]
    have hlin0 : LieModule.Weight.toLinear ℂ (↥H0) Sl2 α = 0 := by
      have := congrArg (LieAlgebra.IsKilling.cartanEquivDual H0) hx0
      simpa [x] using this
    have h2 : alpha0 h0H = 0 := by
      change (LieModule.Weight.toLinear ℂ (↥H0) Sl2 α) h0H = 0
      rw [hlin0, LinearMap.zero_apply]
    rw [alpha0_h0H] at h2
    norm_num at h2
  change 2 • (α x)⁻¹ • x = h0H
  have h2_eq : (2 : ℕ) • ((c * 2)⁻¹ • (c • h0H)) =
      (c * 2)⁻¹ • (c • h0H) + (c * 2)⁻¹ • (c • h0H) := by simp [two_nsmul]
  rw [hαx, hx, h2_eq, smul_smul, ← add_smul]
  have h1 : (c * 2)⁻¹ * c + (c * 2)⁻¹ * c = 1 := by field_simp; norm_num
  rw [h1, one_smul]

lemma rho0_eq : OMA.S_mo_419145.rho H0 b0 = (1 / 2 : ℂ) • alpha0 := by
  classical
  dsimp [OMA.S_mo_419145.rho]
  congr 1
  rw [Finset.sum_eq_single alphaPosRoot]
  · rfl
  · intro α hα hne
    have hmem : α ∈ (LieSubalgebra.root.attach.filter fun α => b0.IsPos α) := by convert hα
    rw [Finset.mem_filter] at hmem
    exact absurd ((b0_isPos_iff α).mp hmem.2) hne
  · intro hnot
    have hmem : alphaPosRoot ∈ (LieSubalgebra.root.attach.filter fun α => b0.IsPos α) :=
      Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (b0_isPos_iff _).mpr rfl⟩
    exact False.elim (hnot (by convert hmem))

noncomputable def lam0 : Module.Dual ℂ ↥H0 := (-1 : ℂ) • alpha0

lemma lam0_antidominant : OMA.S_mo_419145.IsAntidominantRegular H0 b0 lam0 := by
  intro α hα
  have hα_eq : α = alphaPosRoot := (b0_isPos_iff α).mp hα
  subst hα_eq
  refine ⟨-2, by norm_num, ?_⟩
  rw [coroot_alphaPosRoot]
  change (-1 : ℂ) • alpha0 h0H = ((-2 : ℝ) : ℂ)
  rw [alpha0_h0H]
  norm_num

lemma lam0_add_rho0_h0H : (lam0 + OMA.S_mo_419145.rho H0 b0) h0H = -1 := by
  rw [LinearMap.add_apply, rho0_eq]
  change (-1 : ℂ) • alpha0 h0H + (1 / 2 : ℂ) • alpha0 h0H = -1
  rw [alpha0_h0H]
  norm_num

lemma lam0_sub_rho0_h0H : (lam0 - OMA.S_mo_419145.rho H0 b0) h0H = -3 := by
  rw [LinearMap.sub_apply, rho0_eq]
  change (-1 : ℂ) • alpha0 h0H - (1 / 2 : ℂ) • alpha0 h0H = -3
  rw [alpha0_h0H]
  norm_num

lemma rootSpace_alpha0_eq_span_e0 (e : Sl2)
    (he : e ∈ LieAlgebra.rootSpace H0 ⇑(LieModule.Weight.toLinear ℂ (↥H0) Sl2 ↑alphaPosRoot)) :
    e = (e.1 0 1) • e0 := by
  obtain ⟨k, hk⟩ := (LieModule.mem_genWeightSpace Sl2 _ e).mp he h0H
  change ((LieModule.toEnd ℂ (↥H0) Sl2 h0H -
      ((LieModule.Weight.toLinear ℂ (↥H0) Sl2 ↑alphaPosRoot) h0H) • 1) ^ k) e = 0 at hk
  have hα2 : (LieModule.Weight.toLinear ℂ (↥H0) Sl2 ↑alphaPosRoot) h0H = 2 := alpha0_h0H
  rw [hα2] at hk
  set T : Module.End ℂ Sl2 := LieModule.toEnd ℂ (↥H0) Sl2 h0H - (2 : ℂ) • 1
  have hT_entries : ∀ (x : Sl2),
      ((T x).1 0 0 = (-2 : ℂ) * (x.1 0 0)) ∧
      ((T x).1 1 0 = (-4 : ℂ) * (x.1 1 0)) ∧
      ((T x).1 1 1 = (-2 : ℂ) * (x.1 1 1)) := by
    intro x
    have hbr : (⁅(h0H : Sl2), x⁆ : Sl2).1 = h0.1 * x.1 - x.1 * h0.1 := rfl
    have hTx : (T x).1 = (h0.1 * x.1 - x.1 * h0.1) - (2 : ℂ) • x.1 := by
      change (LieModule.toEnd ℂ (↥H0) Sl2 h0H x - (2 : ℂ) • x).1 = _
      rw [LieModule.toEnd_apply_apply]
      change (⁅(h0H : Sl2), x⁆ : Sl2).1 - ((2 : ℂ) • x).1 = _
      rw [hbr]
      rfl
    have h00 : h0.1 0 0 = 1 := by norm_num [h0]
    have h01 : h0.1 0 1 = 0 := by norm_num [h0]
    have h10 : h0.1 1 0 = 0 := by norm_num [h0]
    have h11 : h0.1 1 1 = -1 := by norm_num [h0]
    refine ⟨?_, ?_, ?_⟩ <;>
    · rw [hTx]
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
        smul_eq_mul, h00, h01, h10, h11]
      ring
  have hpow : ∀ n : ℕ,
      (((T ^ n) e).1 0 0 = (-2 : ℂ) ^ n * (e.1 0 0)) ∧
      (((T ^ n) e).1 1 0 = (-4 : ℂ) ^ n * (e.1 1 0)) ∧
      (((T ^ n) e).1 1 1 = (-2 : ℂ) ^ n * (e.1 1 1)) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply]
      rcases hT_entries ((T ^ m) e) with ⟨h00, h10, h11⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [h00, ih.1, pow_succ']; ring
      · rw [h10, ih.2.1, pow_succ']; ring
      · rw [h11, ih.2.2, pow_succ']; ring
  have hk_pow := hpow k
  rw [hk] at hk_pow
  have he00 : e.1 0 0 = 0 := by
    have hpow2 : (-2 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    have h00 : (-2 : ℂ) ^ k * e.1 0 0 = 0 := hk_pow.1.symm
    exact (mul_eq_zero.mp h00).resolve_left hpow2
  have he10 : e.1 1 0 = 0 := by
    have hpow4 : (-4 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    have h10 : (-4 : ℂ) ^ k * e.1 1 0 = 0 := hk_pow.2.1.symm
    exact (mul_eq_zero.mp h10).resolve_left hpow4
  have he11 : e.1 1 1 = 0 := by
    have hpow2 : (-2 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    have h11 : (-2 : ℂ) ^ k * e.1 1 1 = 0 := hk_pow.2.2.symm
    exact (mul_eq_zero.mp h11).resolve_left hpow2
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [e0, he00, he10, he11]

lemma verma_isCentralCharacter (μ : ℂ) (μₗ : Module.Dual ℂ ↥H0) (hμ : μₗ h0H = μ) :
    OMA.S_mo_419145.IsCentralCharacter Sl2 H0 b0 μₗ (chiVerma μ) := by
  refine ⟨Verma μ, inferInstance, inferInstance, inferInstance, inferInstance, vermaV0 μ, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro h0
    have hc := congrArg (fun v : Verma μ => vermaCoeff v 0) h0
    simp [vermaV0, vermaCoeff_single, vermaCoeff_zero] at hc
  · intro h
    have hh : h = (h.1.1 0 0) • h0H := mem_H0_eq_smul h
    have hh_val : (h : Sl2) = (h.1.1 0 0) • h0 := congrArg Subtype.val hh
    rw [hh_val, smul_lie]
    have hv := verma_h0_single μ 0
    simp only [Nat.cast_zero, mul_zero, sub_zero] at hv
    change ⁅h0, vermaV0 μ⁆ = μ • vermaV0 μ at hv
    rw [hv, smul_smul]
    conv_rhs => rw [hh, map_smul, hμ, smul_eq_mul]
  · intro α hα e he
    have hα_eq : α = alphaPosRoot := (b0_isPos_iff α).mp hα
    subst hα_eq
    rw [rootSpace_alpha0_eq_span_e0 e he, smul_lie]
    have hv := verma_e0_single_zero μ
    change ⁅e0, vermaV0 μ⁆ = 0 at hv
    rw [hv, smul_zero]
  · let L := LieSubmodule.lieSpan ℂ Sl2 ({vermaV0 μ} : Set (Verma μ))
    have hsingle : ∀ k : ℕ, vermaSingle μ k 1 ∈ L := by
      intro k
      induction k with
      | zero =>
        change vermaV0 μ ∈ L
        exact LieSubmodule.subset_lieSpan (Set.mem_singleton (vermaV0 μ))
      | succ k ih =>
        rw [← verma_f0_single μ k]
        exact L.lie_mem ih
    rw [eq_top_iff]
    intro v _
    rw [← (vermaEquiv μ).symm_apply_apply v]
    generalize vermaEquiv μ v = u
    induction u using Finsupp.induction with
    | zero =>
      simp only [map_zero]
      exact L.zero_mem
    | single_add a b f _ _ ih =>
      have hs : (vermaEquiv μ).symm (Finsupp.single a b + f) =
          b • vermaSingle μ a 1 + (vermaEquiv μ).symm f := by
        apply (vermaEquiv μ).injective
        have hs1 : vermaEquiv μ (vermaSingle μ a 1) = Finsupp.single a 1 := by simp [vermaSingle]
        rw [LinearEquiv.apply_symm_apply, map_add, map_smul, hs1, LinearEquiv.apply_symm_apply,
          Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hs]
      exact L.add_mem (L.smul_mem b (hsingle a)) ih
  · exact verma_center_act μ

theorem disproof_aux : ¬ (type_of% @OMA.S_mo_419145.main) := by
  intro Hmain
  have hcc1 : OMA.S_mo_419145.IsCentralCharacter Sl2 H0 b0
      (lam0 + OMA.S_mo_419145.rho H0 b0) (chiVerma (-1)) :=
    verma_isCentralCharacter (-1) _ lam0_add_rho0_h0H
  have hcc2 : OMA.S_mo_419145.IsCentralCharacter Sl2 H0 b0
      (lam0 - OMA.S_mo_419145.rho H0 b0) (chiVerma (-3)) :=
    verma_isCentralCharacter (-3) _ lam0_sub_rho0_h0H
  have hequiv := Hmain Sl2 H0 b0 lam0 lam0_antidominant (chiVerma (-1)) (chiVerma (-3)) hcc1 hcc2
  rcases hequiv with ⟨E⟩
  change ModuleCat Q1 ≌ ModuleCat (OMA.S_mo_419145.centralQuotient Sl2 (chiVerma (-3))) at E
  obtain ⟨J, hJ_bot, hJ_top⟩ := q2_non_simple
  exact (empty_equiv_of_simple_and_non_simple Q1 _ q1_simple J hJ_bot hJ_top).false E

end Sl2Check

end OMA.P_mo_419145

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_419145.main) :=
  OMA.P_mo_419145.disproof_aux
