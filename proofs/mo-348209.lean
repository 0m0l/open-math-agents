import OMAStatements.S_mo_348209
import Mathlib

open CategoryTheory CategoryTheory.Abelian

namespace OMA.Aux348209G

universe u

section G1
variable {R : Type} [Ring R]

abbrev scOf {M N Q : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup Q] [Module R Q] (f : M →ₗ[R] N) (g : N →ₗ[R] Q) (hfg : Function.Exact f g) :
    ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.mk (ModuleCat.ofHom f) (ModuleCat.ofHom g) (by ext x; exact hfg.apply_apply_eq_zero x)

theorem ses_of {M N Q : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup Q] [Module R Q] (f : M →ₗ[R] N) (g : N →ₗ[R] Q)
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    (scOf f g hfg).ShortExact where
  exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr hfg
  mono_f := (ModuleCat.mono_iff_injective _).mpr hf
  epi_g := (ModuleCat.epi_iff_surjective _).mpr hg

theorem projLT1 (P : Type u) [AddCommGroup P] [Module R P] [Module.Projective R P] :
    HasProjectiveDimensionLT (ModuleCat.of R P) 1 := by
  have : Projective (ModuleCat.of R P) := (IsProjective.iff_projective P).mp inferInstance
  infer_instance

theorem pd_le_three {X P0 P1 P2 P3 : Type u} [AddCommGroup X] [Module R X]
    [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
    [AddCommGroup P2] [Module R P2] [AddCommGroup P3] [Module R P3]
    [Module.Projective R P0] [Module.Projective R P1] [Module.Projective R P2]
    [Module.Projective R P3]
    (d3 : P3 →ₗ[R] P2) (d2 : P2 →ₗ[R] P1) (d1 : P1 →ₗ[R] P0) (ε : P0 →ₗ[R] X)
    (h3 : Function.Injective d3) (e2 : Function.Exact d3 d2) (e1 : Function.Exact d2 d1)
    (e0 : Function.Exact d1 ε) (hε : Function.Surjective ε) :
    projectiveDimension (ModuleCat.of R X) ≤ (3 : ℕ) := by

  have S3 := ses_of d3 d2.rangeRestrict h3
    (by intro y; rw [← e2 y]; simp [LinearMap.rangeRestrict, Subtype.ext_iff])
    d2.surjective_rangeRestrict
  have S2 := ses_of (LinearMap.range d2).subtype d1.rangeRestrict (Submodule.injective_subtype _)
    (by
      intro y; simpa [Subtype.ext_iff, LinearMap.rangeRestrict] using e1 y)
    d1.surjective_rangeRestrict
  have S1 := ses_of (LinearMap.range d1).subtype ε (Submodule.injective_subtype _)
    (by intro y; simpa using e0 y)
    hε
  have hK1 : HasProjectiveDimensionLT (ModuleCat.of R (LinearMap.range d2)) 2 :=
    S3.hasProjectiveDimensionLT_X₃ 1 (projLT1 P3) (by have := projLT1 (R := R) P2; exact hasProjectiveDimensionLT_of_ge _ 1 2 (by norm_num))
  have hK0 : HasProjectiveDimensionLT (ModuleCat.of R (LinearMap.range d1)) 3 :=
    S2.hasProjectiveDimensionLT_X₃ 2 hK1 (by have := projLT1 (R := R) P1; exact hasProjectiveDimensionLT_of_ge _ 1 3 (by norm_num))
  have hX : HasProjectiveDimensionLT (ModuleCat.of R X) 4 :=
    S1.hasProjectiveDimensionLT_X₃ 3 hK0 (by have := projLT1 (R := R) P0; exact hasProjectiveDimensionLT_of_ge _ 1 4 (by norm_num))
  rw [projectiveDimension_le_iff]
  exact hX

end G1

section G2
variable {k R : Type} [Field k] [Ring R] [Algebra k R]

noncomputable def compL {X Y Z : ModuleCat.{0} R} {a b c : ℕ} (α : Ext X Y a) (h : a + b = c) :
    Ext Y Z b →ₗ[k] Ext X Z c where
  toFun x := α.comp x h
  map_add' x y := by simp
  map_smul' r x := by simp

lemma compL_apply {X Y Z : ModuleCat.{0} R} {a b c : ℕ} (α : Ext X Y a) (h : a + b = c)
    (x : Ext Y Z b) : compL (k := k) α h x = α.comp x h := rfl

lemma delta_surj {S : ShortComplex (ModuleCat.{0} R)} (hS : S.ShortExact) [Projective S.X₂]
    (Y : ModuleCat.{0} R) (n : ℕ) :
    Function.Surjective (compL (k := k) (Z := Y) hS.extClass (add_comm 1 n)) :=
  fun x ↦ Ext.contravariant_sequence_exact₃ hS Y x (Ext.eq_zero_of_projective _) (add_comm 1 n)

lemma delta_inj_succ {S : ShortComplex (ModuleCat.{0} R)} (hS : S.ShortExact) [Projective S.X₂]
    (Y : ModuleCat.{0} R) (n : ℕ) :
    Function.Injective (compL (k := k) (Z := Y) hS.extClass (add_comm 1 (n + 1))) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  obtain ⟨x₂, rfl⟩ := Ext.contravariant_sequence_exact₁ hS Y x (add_comm 1 (n + 1)) hx
  rw [Ext.eq_zero_of_projective x₂, Ext.comp_zero]

lemma delta_inj_zero {S : ShortComplex (ModuleCat.{0} R)} (hS : S.ShortExact)
    (Y : ModuleCat.{0} R) (hY : ∀ g : S.X₂ ⟶ Y, S.f ≫ g = 0) :
    Function.Injective (compL (k := k) (Z := Y) hS.extClass (add_comm 1 0)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  obtain ⟨x₂, rfl⟩ := Ext.contravariant_sequence_exact₁ hS Y x (add_comm 1 0) hx
  obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective S.X₂ Y).2 x₂
  rw [Ext.mk₀_comp_mk₀, hY g, Ext.mk₀_zero]

noncomputable def deltaEquiv {S : ShortComplex (ModuleCat.{0} R)} (hS : S.ShortExact)
    [Projective S.X₂] (Y : ModuleCat.{0} R) (n : ℕ) :
    Ext S.X₁ Y (n + 1) ≃ₗ[k] Ext S.X₃ Y (n + 1 + 1) :=
  LinearEquiv.ofBijective (compL (k := k) (Z := Y) hS.extClass (add_comm 1 (n + 1)))
    ⟨delta_inj_succ hS Y n, delta_surj hS Y (n + 1)⟩

noncomputable def deltaEquiv0 {S : ShortComplex (ModuleCat.{0} R)} (hS : S.ShortExact)
    [Projective S.X₂] (Y : ModuleCat.{0} R) (hY : ∀ g : S.X₂ ⟶ Y, S.f ≫ g = 0) :
    Ext S.X₁ Y 0 ≃ₗ[k] Ext S.X₃ Y (0 + 1) :=
  LinearEquiv.ofBijective (compL (k := k) (Z := Y) hS.extClass (add_comm 1 0))
    ⟨delta_inj_zero hS Y hY, delta_surj hS Y 0⟩

noncomputable def ext0Equiv {S : ShortComplex (ModuleCat.{0} R)} (hS : S.ShortExact)
    (Y : ModuleCat.{0} R) (hY : ∀ g : S.X₂ ⟶ Y, S.f ≫ g = 0) :
    Ext S.X₃ Y 0 ≃ₗ[k] Ext S.X₂ Y 0 :=
  LinearEquiv.ofBijective (compL (k := k) (Z := Y) (Ext.mk₀ S.g) (zero_add 0)) ⟨by
    have := hS.epi_g
    exact Ext.precomp_mk₀_injective_of_epi Y S.g, by
    intro x₂
    obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective S.X₂ Y).2 x₂
    exact Ext.contravariant_sequence_exact₂ hS Y (Ext.mk₀ g)
      (by rw [Ext.mk₀_comp_mk₀, hY g, Ext.mk₀_zero])⟩

end G2

section G2b
variable {k R : Type} [Field k] [Ring R] [Algebra k R]

noncomputable def homLE (M N : Type) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Module k N] [IsScalarTower k R N] :
    Ext (ModuleCat.of R M) (ModuleCat.of R N) 0 ≃ₗ[k] (M →ₗ[R] N) := by
  letI : Module k (ModuleCat.of R M ⟶ ModuleCat.of R N) := Linear.homModule _ _
  exact (Ext.linearEquiv₀ (R := k)).trans
    ((ModuleCat.homAddEquiv).toLinearEquiv (fun c f => by
      ext x
      change (algebraMap k R c) • f.hom x = c • f.hom x
      rw [algebraMap_smul]))

lemma projCat (P : Type) [AddCommGroup P] [Module R P] [Module.Projective R P] :
    Projective (ModuleCat.of R P) := (IsProjective.iff_projective P).mp inferInstance

lemma fd_end (M : Type) [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
    [FiniteDimensional k M] : FiniteDimensional k (M →ₗ[R] M) := by
  let f : (M →ₗ[R] M) →ₗ[k] (M →ₗ[k] M) :=
    { toFun := fun g => g.restrictScalars k
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact FiniteDimensional.of_injective f (fun a b h => by
    ext x; exact LinearMap.congr_fun h x)

variable {S P0 P1 P2 P3 : Type} [AddCommGroup S] [Module R S] [Module k S] [IsScalarTower k R S]
    [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
    [AddCommGroup P2] [Module R P2] [AddCommGroup P3] [Module R P3]
    [Module.Projective R P0] [Module.Projective R P1] [Module.Projective R P2]
    [Module.Projective R P3]
    (d3 : P3 →ₗ[R] P2) (d2 : P2 →ₗ[R] P1) (d1 : P1 →ₗ[R] P0) (ε : P0 →ₗ[R] S)
    (h3 : Function.Injective d3) (e2 : Function.Exact d3 d2) (e1 : Function.Exact d2 d1)
    (e0 : Function.Exact d1 ε) (hε : Function.Surjective ε)
include h3 e2 e1 e0 hε

lemma ex1 : Function.Exact (LinearMap.range d1).subtype ε := by
  intro y; simpa using e0 y
lemma ex2 : Function.Exact (LinearMap.range d2).subtype d1.rangeRestrict := by
  intro y; simpa [Subtype.ext_iff, LinearMap.rangeRestrict] using e1 y
lemma ex3 : Function.Exact d3 d2.rangeRestrict := by
  intro y; simpa [Subtype.ext_iff, LinearMap.rangeRestrict] using e2 y

lemma T1 : (scOf _ _ (ex1 d3 d2 d1 ε h3 e2 e1 e0 hε)).ShortExact :=
  ses_of _ _ (Submodule.injective_subtype _) _ hε
lemma T2 : (scOf _ _ (ex2 d3 d2 d1 ε h3 e2 e1 e0 hε)).ShortExact :=
  ses_of _ _ (Submodule.injective_subtype _) _ d1.surjective_rangeRestrict
lemma T3 : (scOf _ _ (ex3 d3 d2 d1 ε h3 e2 e1 e0 hε)).ShortExact :=
  ses_of _ _ h3 _ d2.surjective_rangeRestrict

omit [Module k S] [IsScalarTower k R S] in
lemma hom0_P1 (h1 : ∀ f : P1 →ₗ[R] S, f = 0) : Subsingleton (Ext (ModuleCat.of R P1) (ModuleCat.of R S) 0) :=
  (Ext.addEquiv₀.trans ModuleCat.homAddEquiv).toEquiv.subsingleton_congr.mpr
    ⟨fun f g => by rw [h1 f, h1 g]⟩

omit [Module k S] [IsScalarTower k R S] in
lemma ext1_sub (h1 : ∀ f : P1 →ₗ[R] S, f = 0) : Subsingleton (Ext (ModuleCat.of R S) (ModuleCat.of R S) 1) := by
  have hT1 := T1 d3 d2 d1 ε h3 e2 e1 e0 hε
  have hT2 := T2 d3 d2 d1 ε h3 e2 e1 e0 hε
  have : Projective (ModuleCat.of R P0) := projCat P0

  have hsub : Subsingleton (Ext (ModuleCat.of R (LinearMap.range d1)) (ModuleCat.of R S) 0) := by
    have := hom0_P1 d3 d2 d1 ε h3 e2 e1 e0 hε h1
    have := hT2.epi_g
    exact (Ext.precomp_mk₀_injective_of_epi (ModuleCat.of R S) (ModuleCat.ofHom d1.rangeRestrict)).subsingleton
  have hs := precomp_extClass_surjective_of_projective_X₂ (ModuleCat.of R S) hT1 0
  constructor; intro a b
  obtain ⟨x, rfl⟩ := hs a; obtain ⟨y, rfl⟩ := hs b
  rw [Subsingleton.elim x y]

omit [Module k S] [IsScalarTower k R S] in
lemma hY2 (h1 : ∀ f : P1 →ₗ[R] S, f = 0) (g : ModuleCat.of R P1 ⟶ (ModuleCat.of R S)) :
    ModuleCat.ofHom (LinearMap.range d2).subtype ≫ g = 0 := by
  ext x; simp [h1 g.hom]

omit [Module k S] [IsScalarTower k R S] in
lemma hY3 (h2 : ∀ f : P2 →ₗ[R] S, f ∘ₗ d3 = 0) (g : ModuleCat.of R P2 ⟶ (ModuleCat.of R S)) :
    ModuleCat.ofHom d3 ≫ g = 0 := by
  ext x; exact LinearMap.congr_fun (h2 g.hom) x

noncomputable def ext2Equiv (h1 : ∀ f : P1 →ₗ[R] S, f = 0) (h2 : ∀ f : P2 →ₗ[R] S, f ∘ₗ d3 = 0) :
    Ext (ModuleCat.of R S) (ModuleCat.of R S) 2 ≃ₗ[k] (P2 →ₗ[R] S) := by
  have hT1 := T1 d3 d2 d1 ε h3 e2 e1 e0 hε
  have hT2 := T2 d3 d2 d1 ε h3 e2 e1 e0 hε
  have hT3 := T3 d3 d2 d1 ε h3 e2 e1 e0 hε
  have : Projective (ModuleCat.of R P0) := projCat P0
  have : Projective (ModuleCat.of R P1) := projCat P1
  exact (deltaEquiv (k := k) hT1 (ModuleCat.of R S) 0).symm.trans ((deltaEquiv0 (k := k) hT2 (ModuleCat.of R S)
    (hY2 d3 d2 d1 ε h3 e2 e1 e0 hε h1)).symm.trans ((ext0Equiv (k := k) hT3 (ModuleCat.of R S)
    (hY3 d3 d2 d1 ε h3 e2 e1 e0 hε h2)).trans (homLE P2 S)))

noncomputable def ext3Equiv (h2 : ∀ f : P2 →ₗ[R] S, f ∘ₗ d3 = 0) :
    Ext (ModuleCat.of R S) (ModuleCat.of R S) 3 ≃ₗ[k] (P3 →ₗ[R] S) := by
  have hT1 := T1 d3 d2 d1 ε h3 e2 e1 e0 hε
  have hT2 := T2 d3 d2 d1 ε h3 e2 e1 e0 hε
  have hT3 := T3 d3 d2 d1 ε h3 e2 e1 e0 hε
  have : Projective (ModuleCat.of R P0) := projCat P0
  have : Projective (ModuleCat.of R P1) := projCat P1
  have : Projective (ModuleCat.of R P2) := projCat P2
  exact (deltaEquiv (k := k) hT1 (ModuleCat.of R S) 1).symm.trans ((deltaEquiv (k := k) hT2 (ModuleCat.of R S) 0).symm.trans
    ((deltaEquiv0 (k := k) hT3 (ModuleCat.of R S) (hY3 d3 d2 d1 ε h3 e2 e1 e0 hε h2)).symm.trans (homLE P3 S)))

omit [Module k S] [IsScalarTower k R S] in
lemma ext_ge4 (i : ℕ) (hi : 4 ≤ i) : Subsingleton (Ext (ModuleCat.of R S) (ModuleCat.of R S) i) := by
  have hX : HasProjectiveDimensionLT (ModuleCat.of R S) 4 := by
    have := pd_le_three d3 d2 d1 ε h3 e2 e1 e0 hε
    rw [projectiveDimension_le_iff] at this; exact this
  exact ⟨fun a b => by
    rw [Ext.eq_zero_of_hasProjectiveDimensionLT a 4 hi, Ext.eq_zero_of_hasProjectiveDimensionLT b 4 hi]⟩

theorem ext_summary [FiniteDimensional k S] (h1 : ∀ f : P1 →ₗ[R] S, f = 0)
    (h2 : ∀ f : P2 →ₗ[R] S, f ∘ₗ d3 = 0)
    (q2 : (P2 →ₗ[R] S) ≃ₗ[k] k) (q3 : (P3 →ₗ[R] S) ≃ₗ[k] k) :
    (∀ i, FiniteDimensional k (Ext (ModuleCat.of R S) (ModuleCat.of R S) i)) ∧ Module.finrank k (Ext (ModuleCat.of R S) (ModuleCat.of R S) 1) = 0 ∧
      Module.finrank k (Ext (ModuleCat.of R S) (ModuleCat.of R S) 2) = 1 ∧ Module.finrank k (Ext (ModuleCat.of R S) (ModuleCat.of R S) 3) = 1 ∧
      ¬ Subsingleton (Ext (ModuleCat.of R S) (ModuleCat.of R S) 2) ∧ (∀ i, 4 ≤ i → Subsingleton (Ext (ModuleCat.of R S) (ModuleCat.of R S) i)) := by
  have E2 := (ext2Equiv (k := k) d3 d2 d1 ε h3 e2 e1 e0 hε h1 h2).trans q2
  have E3 := (ext3Equiv (k := k) d3 d2 d1 ε h3 e2 e1 e0 hε h2).trans q3
  have S1 := ext1_sub d3 d2 d1 ε h3 e2 e1 e0 hε h1
  have S4 := ext_ge4 d3 d2 d1 ε h3 e2 e1 e0 hε
  refine ⟨?_, ?_, ?_, ?_, ?_, S4⟩
  · intro i
    match i with
    | 0 => have := fd_end (k := k) (R := R) S
           exact LinearEquiv.finiteDimensional (homLE (k := k) S S).symm
    | 1 => have : Finite (Ext (ModuleCat.of R S) (ModuleCat.of R S) 1) := Finite.of_subsingleton
           exact Module.Finite.of_finite
    | 2 => exact LinearEquiv.finiteDimensional E2.symm
    | 3 => exact LinearEquiv.finiteDimensional E3.symm
    | i + 4 => have := S4 (i + 4) (by omega)
               have : Finite (Ext (ModuleCat.of R S) (ModuleCat.of R S) (i + 4)) := Finite.of_subsingleton
               exact Module.Finite.of_finite
  · exact Module.finrank_zero_of_subsingleton
  · rw [E2.finrank_eq, Module.finrank_self]
  · rw [E3.finrank_eq, Module.finrank_self]
  · intro h
    have := E2.toEquiv.subsingleton_congr.mp h
    exact one_ne_zero (Subsingleton.elim (1 : k) 0)

end G2b

section G3
variable {k : Type} [Field k]

noncomputable def extIsoEquiv {R : Type} [Ring R] [Algebra k R] {X Y : ModuleCat.{0} R}
    (e : X ≅ Y) (i : ℕ) : Ext X X i ≃ₗ[k] Ext Y Y i where
  toFun x := (Ext.mk₀ e.inv).comp (x.comp (Ext.mk₀ e.hom) (add_zero i)) (zero_add i)
  invFun y := (Ext.mk₀ e.hom).comp (y.comp (Ext.mk₀ e.inv) (add_zero i)) (zero_add i)
  map_add' x y := by simp
  map_smul' c x := by simp
  left_inv x := by
    simp only
    rw [← Ext.comp_assoc _ _ _ (zero_add i) (add_zero i) (by omega),
      ← Ext.comp_assoc _ _ _ (zero_add 0) (zero_add i) (by omega), Ext.mk₀_comp_mk₀,
      e.hom_inv_id, Ext.mk₀_id_comp, Ext.comp_assoc _ _ _ (add_zero i) (zero_add 0) (by omega),
      Ext.mk₀_comp_mk₀, e.hom_inv_id, Ext.comp_mk₀_id]
  right_inv y := by
    simp only
    rw [← Ext.comp_assoc _ _ _ (zero_add i) (add_zero i) (by omega),
      ← Ext.comp_assoc _ _ _ (zero_add 0) (zero_add i) (by omega), Ext.mk₀_comp_mk₀,
      e.inv_hom_id, Ext.mk₀_id_comp, Ext.comp_assoc _ _ _ (add_zero i) (zero_add 0) (by omega),
      Ext.mk₀_comp_mk₀, e.inv_hom_id, Ext.comp_mk₀_id]

variable {A : Type} [Ring A] [Algebra k A]

def Schi (_χ : A →ₐ[k] k) : Type := k

instance (χ : A →ₐ[k] k) : AddCommGroup (Schi χ) := inferInstanceAs (AddCommGroup k)
instance (χ : A →ₐ[k] k) : Module k (Schi χ) := inferInstanceAs (Module k k)
noncomputable instance (χ : A →ₐ[k] k) : Module A (Schi χ) :=
  Module.compHom k (χ : A →+* k)
lemma Schi_smul (χ : A →ₐ[k] k) (a : A) (x : Schi χ) :
    a • x = (show Schi χ from χ a * (show k from x)) := rfl
instance (χ : A →ₐ[k] k) : IsScalarTower k A (Schi χ) :=
  ⟨fun c a x => by
    change χ (c • a) * (show k from x) = c * (χ a * (show k from x))
    rw [map_smul, smul_eq_mul, mul_assoc]⟩

variable (χ : A →ₐ[k] k) (M : Type) [AddCommGroup M] [Module A M] [Module k M]
  [IsScalarTower k A M]

def toA (hM : ∀ (a : A) (m : M), a • m = χ a • m) (p : Submodule k M) : Submodule A M where
  carrier := p
  add_mem' := p.add_mem
  zero_mem' := p.zero_mem
  smul_mem' a m hm := by rw [hM]; exact p.smul_mem _ hm

lemma isCompl_toA (hM : ∀ (a : A) (m : M), a • m = χ a • m) {p q : Submodule k M}
    (h : IsCompl p q) : IsCompl (toA χ M hM p) (toA χ M hM q) := by
  constructor
  · rw [Submodule.disjoint_def]; intro x hx hy
    exact (Submodule.disjoint_def.mp h.1) x hx hy
  · rw [Submodule.codisjoint_iff_exists_add_eq]; intro z
    exact (Submodule.codisjoint_iff_exists_add_eq.mp h.2) z

lemma finrank_one_of_indec [FiniteDimensional k M] (hM : ∀ (a : A) (m : M), a • m = χ a • m)
    (hind : Indecomposable (ModuleCat.of A M)) : Module.finrank k M = 1 := by
  have hnt : Nontrivial M := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hind.1 ((ModuleCat.isZero_iff_subsingleton).mpr h)
  obtain ⟨v, hv⟩ := exists_ne (0 : M)
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl (k ∙ v)
  have hc := isCompl_toA χ M hM hq
  let e := Submodule.prodEquivOfIsCompl _ _ hc
  let iso : ModuleCat.of A M ≅ ModuleCat.of A (toA χ M hM (k ∙ v)) ⊞ ModuleCat.of A (toA χ M hM q) :=
    (e.toModuleIso.symm).trans (ModuleCat.biprodIsoProd (ModuleCat.of A (toA χ M hM (k ∙ v)))
      (ModuleCat.of A (toA χ M hM q))).symm
  rcases hind.2 _ _ iso with h | h
  · rw [ModuleCat.isZero_iff_subsingleton] at h
    exfalso
    have : (⟨v, Submodule.mem_span_singleton_self v⟩ : toA χ M hM (k ∙ v)) = 0 :=
      Subsingleton.elim _ _
    exact hv (congrArg Subtype.val this)
  · rw [ModuleCat.isZero_iff_subsingleton] at h
    have hq0 : q = ⊥ := by
      rw [eq_bot_iff]; intro x hx
      have : (⟨x, hx⟩ : toA χ M hM q) = 0 := Subsingleton.elim _ _
      simpa using congrArg Subtype.val this
    have htop : (k ∙ v) = ⊤ := by
      have := hq.sup_eq_top; rwa [hq0, sup_bot_eq] at this
    rw [← finrank_top, ← htop, finrank_span_singleton hv]

lemma iso_Schi (hM : ∀ (a : A) (m : M), a • m = χ a • m) (h1 : Module.finrank k M = 1) :
    Nonempty (ModuleCat.of A M ≅ ModuleCat.of A (Schi χ)) := by
  have : FiniteDimensional k M := Module.finite_of_finrank_eq_succ h1
  let f : M ≃ₗ[k] k := LinearEquiv.ofFinrankEq M k (by simp [h1])
  let g : M ≃ₗ[A] Schi χ :=
    { toFun := fun m => f m
      invFun := fun x => f.symm x
      map_add' := fun x y => f.map_add x y
      map_smul' := fun a m => by
        change f (a • m) = χ a * (f m)
        rw [hM, f.map_smul, smul_eq_mul]
      left_inv := f.left_inv
      right_inv := f.right_inv }
  exact ⟨g.toModuleIso⟩

lemma finrank_end_one (hM : ∀ (a : A) (m : M), a • m = χ a • m) (h1 : Module.finrank k M = 1) :
    Module.finrank k (Module.End A M) = 1 := by
  have : FiniteDimensional k M := Module.finite_of_finrank_eq_succ h1
  let e : Module.End A M ≃ₗ[k] Module.End k M :=
    { toFun := fun g => g.restrictScalars k
      invFun := fun g =>
        { toFun := g
          map_add' := g.map_add
          map_smul' := fun a m => by
            simp only [RingHom.id_apply]; rw [hM, hM, g.map_smul] }
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [e.finrank_eq, Module.finrank_linearMap, h1]

end G3

end OMA.Aux348209G

namespace OMA.Aux348209

noncomputable section

inductive Lt | a | c | r | x1 | x2 | y1 | y2
  deriving DecidableEq

def Lt.src : Lt → Bool | .a => false | _ => true
def Lt.tgt : Lt → Bool | .c => false | _ => true

def tip : Lt → Lt → Bool
  | .c, .a => true | .c, .r => true | .r, .a => true
  | .y1, .x2 => true | .y2, .x1 => true | _, _ => false

def cancel : Lt → Lt → Bool
  | .y1, .x1 => true | .y2, .x2 => true | _, _ => false

abbrev Pt := Bool × List Lt

def wtgt : Pt → Bool
  | (s, []) => s
  | (_, β :: _) => β.tgt

def valid : Bool → List Lt → Bool
  | _, [] => true
  | s, [α] => α.src == s
  | s, α :: β :: w => (α.src == β.tgt) && !tip α β && !cancel α β && valid s (β :: w)

def actE (p : Pt) : Option Pt := if wtgt p then some p else none

def actL (α : Lt) : Pt → Option Pt
  | (s, []) => if α.src == s then some (s, [α]) else none
  | (s, β :: w) => if α.src == β.tgt then
      (if tip α β then none else if cancel α β then (if wtgt (s, w) then some (s, w) else none)
        else some (s, α :: β :: w))
      else none

def act : Option Lt → Pt → Option Pt
  | none => actE
  | some α => actL α

inductive Rel : FreeAlgebra ℚ (Option Lt) → FreeAlgebra ℚ (Option Lt) → Prop
  | ee : Rel (FreeAlgebra.ι ℚ none * FreeAlgebra.ι ℚ none) (FreeAlgebra.ι ℚ none)
  | srcT (α : Lt) (h : α.src = true) :
      Rel (FreeAlgebra.ι ℚ (some α) * FreeAlgebra.ι ℚ none) (FreeAlgebra.ι ℚ (some α))
  | srcF (α : Lt) (h : α.src = false) :
      Rel (FreeAlgebra.ι ℚ (some α) * FreeAlgebra.ι ℚ none) 0
  | tgtT (α : Lt) (h : α.tgt = true) :
      Rel (FreeAlgebra.ι ℚ none * FreeAlgebra.ι ℚ (some α)) (FreeAlgebra.ι ℚ (some α))
  | tgtF (α : Lt) (h : α.tgt = false) :
      Rel (FreeAlgebra.ι ℚ none * FreeAlgebra.ι ℚ (some α)) 0
  | tipR (α β : Lt) (h : tip α β = true) :
      Rel (FreeAlgebra.ι ℚ (some α) * FreeAlgebra.ι ℚ (some β)) 0
  | canR (α β : Lt) (h : cancel α β = true) :
      Rel (FreeAlgebra.ι ℚ (some α) * FreeAlgebra.ι ℚ (some β)) (FreeAlgebra.ι ℚ none)

def A : Type := RingQuot Rel

instance : Ring A := inferInstanceAs (Ring (RingQuot Rel))
instance : Algebra ℚ A := inferInstanceAs (Algebra ℚ (RingQuot Rel))

def mk : FreeAlgebra ℚ (Option Lt) →ₐ[ℚ] A := RingQuot.mkAlgHom ℚ Rel

def E : A := mk (FreeAlgebra.ι ℚ none)
def L (α : Lt) : A := mk (FreeAlgebra.ι ℚ (some α))
def ev : Bool → A | true => E | false => 1 - E

def wd (s : Bool) : List Lt → A
  | [] => ev s
  | α :: w => L α * wd s w

lemma E_mul_E : E * E = E := by
  unfold E; rw [← map_mul]; exact RingQuot.mkAlgHom_rel ℚ Rel.ee
lemma L_mul_E_T (α : Lt) (h : α.src = true) : L α * E = L α := by
  unfold E L; rw [← map_mul]; exact RingQuot.mkAlgHom_rel ℚ (Rel.srcT α h)
lemma L_mul_E_F (α : Lt) (h : α.src = false) : L α * E = 0 := by
  unfold E L; rw [← map_mul, ← map_zero mk]; exact RingQuot.mkAlgHom_rel ℚ (Rel.srcF α h)
lemma E_mul_L_T (α : Lt) (h : α.tgt = true) : E * L α = L α := by
  unfold E L; rw [← map_mul]; exact RingQuot.mkAlgHom_rel ℚ (Rel.tgtT α h)
lemma E_mul_L_F (α : Lt) (h : α.tgt = false) : E * L α = 0 := by
  unfold E L; rw [← map_mul, ← map_zero mk]; exact RingQuot.mkAlgHom_rel ℚ (Rel.tgtF α h)
lemma L_mul_L_tip (α β : Lt) (h : tip α β = true) : L α * L β = 0 := by
  unfold L; rw [← map_mul, ← map_zero mk]; exact RingQuot.mkAlgHom_rel ℚ (Rel.tipR α β h)
lemma L_mul_L_cancel (α β : Lt) (h : cancel α β = true) : L α * L β = E := by
  unfold E L; rw [← map_mul]; exact RingQuot.mkAlgHom_rel ℚ (Rel.canR α β h)

def opOf (f : Pt → Option Pt) : (Pt →₀ ℚ) →ₗ[ℚ] (Pt →₀ ℚ) :=
  Finsupp.linearCombination ℚ (fun p => match f p with | none => 0 | some q => Finsupp.single q 1)

lemma opOf_single (f : Pt → Option Pt) (p : Pt) :
    opOf f (Finsupp.single p 1) = match f p with | none => 0 | some q => Finsupp.single q 1 := by
  simp [opOf]

lemma opOf_comp (f g : Pt → Option Pt) : opOf f ∘ₗ opOf g = opOf (fun p => (g p).bind f) := by
  apply Finsupp.lhom_ext'; intro p; apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, opOf_single]
  cases g p <;> simp [opOf_single]

lemma opOf_congr {f g : Pt → Option Pt} (h : ∀ p, f p = g p) : opOf f = opOf g := by
  rw [funext h]

lemma opOf_none : opOf (fun _ => none) = 0 := by
  apply Finsupp.lhom_ext'; intro p; apply LinearMap.ext_ring; simp [opOf_single]

def genRep : FreeAlgebra ℚ (Option Lt) →ₐ[ℚ] Module.End ℚ (Pt →₀ ℚ) :=
  FreeAlgebra.lift ℚ (fun g => opOf (act g))

lemma genRep_ι (g : Option Lt) : genRep (FreeAlgebra.ι ℚ g) = opOf (act g) := by
  simp [genRep]

lemma rel_resp : ∀ ⦃x y⦄, Rel x y → genRep x = genRep y := by
  intro x y h
  cases h with
  | ee =>
    rw [map_mul, genRep_ι, Module.End.mul_eq_comp, opOf_comp]
    apply opOf_congr; rintro ⟨s, _ | ⟨γ, w⟩⟩ <;> cases s <;> (try cases γ) <;> (try cases α) <;> (try cases β) <;>
      simp_all [act, actE, actL, wtgt, Lt.src, Lt.tgt, tip, cancel] <;> split_ifs <;> simp_all [actE] <;> exact ‹_›
  | srcT α h =>
    rw [map_mul, genRep_ι, genRep_ι, Module.End.mul_eq_comp, opOf_comp]
    apply opOf_congr; rintro ⟨s, _ | ⟨γ, w⟩⟩ <;> cases s <;> (try cases γ) <;> (try cases α) <;> (try cases β) <;>
      simp_all [act, actE, actL, wtgt, Lt.src, Lt.tgt, tip, cancel] <;> split_ifs <;> simp_all [actE] <;> exact ‹_›
  | srcF α h =>
    rw [map_mul, genRep_ι, genRep_ι, Module.End.mul_eq_comp, opOf_comp, map_zero, ← opOf_none]
    apply opOf_congr; rintro ⟨s, _ | ⟨γ, w⟩⟩ <;> cases s <;> (try cases γ) <;> (try cases α) <;> (try cases β) <;>
      simp_all [act, actE, actL, wtgt, Lt.src, Lt.tgt, tip, cancel] <;> split_ifs <;> simp_all [actE] <;> exact ‹_›
  | tgtT α h =>
    rw [map_mul, genRep_ι, genRep_ι, Module.End.mul_eq_comp, opOf_comp]
    apply opOf_congr; rintro ⟨s, _ | ⟨γ, w⟩⟩ <;> cases s <;> (try cases γ) <;> (try cases α) <;> (try cases β) <;>
      simp_all [act, actE, actL, wtgt, Lt.src, Lt.tgt, tip, cancel] <;> split_ifs <;> simp_all [actE] <;> exact ‹_›
  | tgtF α h =>
    rw [map_mul, genRep_ι, genRep_ι, Module.End.mul_eq_comp, opOf_comp, map_zero, ← opOf_none]
    apply opOf_congr; rintro ⟨s, _ | ⟨γ, w⟩⟩ <;> cases s <;> (try cases γ) <;> (try cases α) <;> (try cases β) <;>
      simp_all [act, actE, actL, wtgt, Lt.src, Lt.tgt, tip, cancel] <;> split_ifs <;> simp_all [actE] <;> exact ‹_›
  | tipR α β h =>
    rw [map_mul, genRep_ι, genRep_ι, Module.End.mul_eq_comp, opOf_comp, map_zero, ← opOf_none]
    apply opOf_congr; rintro ⟨s, _ | ⟨γ, w⟩⟩ <;> cases s <;> (try cases γ) <;> (try cases α) <;> (try cases β) <;>
      simp_all [act, actE, actL, wtgt, Lt.src, Lt.tgt, tip, cancel] <;> split_ifs <;> simp_all [actE] <;> exact ‹_›
  | canR α β h =>
    rw [map_mul, genRep_ι, genRep_ι, genRep_ι, Module.End.mul_eq_comp, opOf_comp]
    apply opOf_congr; rintro ⟨s, _ | ⟨γ, w⟩⟩ <;> cases s <;> (try cases γ) <;> (try cases α) <;> (try cases β) <;>
      simp_all [act, actE, actL, wtgt, Lt.src, Lt.tgt, tip, cancel] <;> split_ifs <;> simp_all [actE] <;> exact ‹_›

def rho : A →ₐ[ℚ] Module.End ℚ (Pt →₀ ℚ) := RingQuot.liftAlgHom ℚ ⟨genRep, rel_resp⟩

lemma rho_mk (x : FreeAlgebra ℚ (Option Lt)) : rho (mk x) = genRep x := by
  unfold rho mk; exact RingQuot.liftAlgHom_mkAlgHom_apply ℚ genRep rel_resp x

lemma rho_E : rho E = opOf actE := by rw [E, rho_mk, genRep_ι]; rfl
lemma rho_L (α : Lt) : rho (L α) = opOf (actL α) := by rw [L, rho_mk, genRep_ι]; rfl

lemma ev_mul_self (s : Bool) : ev s * ev s = ev s := by
  cases s <;> simp [ev, sub_mul, mul_sub, E_mul_E]
lemma ev_mul_ev_ne (s t : Bool) (h : s ≠ t) : ev s * ev t = 0 := by
  cases s <;> cases t <;> simp_all [ev, sub_mul, mul_sub, E_mul_E]
lemma ev_add : ev false + ev true = 1 := by simp [ev]
lemma ev_add' : ev true + ev false = 1 := by simp [ev]

lemma L_mul_ev (α : Lt) (s : Bool) : L α * ev s = if α.src = s then L α else 0 := by
  cases s <;> cases h : α.src <;> simp [ev, mul_sub, L_mul_E_T, L_mul_E_F, h]
lemma ev_mul_L (α : Lt) (s : Bool) : ev s * L α = if α.tgt = s then L α else 0 := by
  cases s <;> cases h : α.tgt <;> simp [ev, sub_mul, E_mul_L_T, E_mul_L_F, h]
lemma L_src (α : Lt) : L α * ev α.src = L α := by simp [L_mul_ev]
lemma L_tgt (α : Lt) : ev α.tgt * L α = L α := by simp [ev_mul_L]
lemma L_mul_L_ne (α β : Lt) (h : α.src ≠ β.tgt) : L α * L β = 0 := by
  rw [← L_src α, ← L_tgt β, mul_assoc, ← mul_assoc (ev _), ev_mul_ev_ne _ _ h]; simp

def wordTgt (s : Bool) : List Lt → Bool
  | [] => s
  | β :: _ => β.tgt

lemma ev_wordTgt_mul (s : Bool) (w : List Lt) : ev (wordTgt s w) * wd s w = wd s w := by
  cases w with
  | nil => exact ev_mul_self s
  | cons β w => rw [wd, ← mul_assoc, wordTgt, L_tgt]

lemma ev_mul_wd_ne (s t : Bool) (w : List Lt) (h : t ≠ wordTgt s w) : ev t * wd s w = 0 := by
  rw [← ev_wordTgt_mul, ← mul_assoc, ev_mul_ev_ne _ _ h, zero_mul]

lemma wd_mul_ev (s : Bool) (w : List Lt) : wd s w * ev s = wd s w := by
  induction w with
  | nil => exact ev_mul_self s
  | cons β w ih => rw [wd, mul_assoc, ih]

lemma wd_mul_ev_ne (s t : Bool) (w : List Lt) (h : s ≠ t) : wd s w * ev t = 0 := by
  rw [← wd_mul_ev, mul_assoc, ev_mul_ev_ne _ _ h, mul_zero]

lemma valid_tail {s : Bool} {β : Lt} {w : List Lt} (h : valid s (β :: w) = true) :
    valid s w = true ∧ wordTgt s w = β.src := by
  cases w with
  | nil => simp_all [valid, wordTgt]
  | cons γ w => simp only [valid, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not,
      Bool.not_true] at h; exact ⟨h.2, h.1.1.1.symm⟩

lemma actL_valid {s : Bool} {α : Lt} {w : List Lt} (h : valid s (α :: w) = true) :
    actL α (s, w) = some (s, α :: w) := by
  cases w with
  | nil => simp_all [valid, actL]
  | cons β w =>
    simp only [valid, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    simp [actL, h.1.1.1, h.1.1.2, h.1.2]

def vv : Pt →₀ ℚ := Finsupp.single (false, []) 1 + Finsupp.single (true, []) 1

lemma rho_wd_vv (s : Bool) (w : List Lt) (h : valid s w = true) :
    rho (wd s w) vv = Finsupp.single (s, w) 1 := by
  induction w with
  | nil =>
    cases s
    · simp [wd, ev, rho_E, vv, opOf_single, actE, wtgt]
    · simp [wd, ev, rho_E, vv, opOf_single, actE, wtgt]
  | cons α w ih =>
    rw [wd, map_mul, Module.End.mul_apply, ih (valid_tail h).1, rho_L, opOf_single, actL_valid h]

abbrev VW := {p : Pt // valid p.1 p.2 = true}

def bw (p : VW) : A := wd p.1.1 p.1.2

def phi : A →ₗ[ℚ] (Pt →₀ ℚ) where
  toFun x := rho x vv
  map_add' x y := by simp
  map_smul' c x := by simp

lemma bw_linIndep : LinearIndependent ℚ bw := by
  apply LinearIndependent.of_comp phi
  have : phi ∘ bw = fun p : VW => Finsupp.single p.1 (1 : ℚ) := by
    funext p; exact rho_wd_vv _ _ p.2
  rw [this]
  exact (Finsupp.basisSingleOne.linearIndependent).comp _ Subtype.val_injective

def Sp : Submodule ℚ A := Submodule.span ℚ (Set.range bw)

lemma wd_mem (s : Bool) (w : List Lt) (h : valid s w = true) : wd s w ∈ Sp :=
  Submodule.subset_span ⟨⟨(s, w), h⟩, rfl⟩

lemma L_mul_wd_mem (α : Lt) (s : Bool) (w : List Lt) (h : valid s w = true) :
    L α * wd s w ∈ Sp := by
  cases w with
  | nil =>
    by_cases hs : α.src = s
    · exact wd_mem s [α] (by simp [valid, hs])
    · rw [wd, L_mul_ev, if_neg hs]; exact Sp.zero_mem
  | cons β w =>
    by_cases hv : valid s (α :: β :: w) = true
    · exact wd_mem _ _ hv
    · have ht := valid_tail h
      rw [wd, ← mul_assoc]
      by_cases h1 : α.src = β.tgt
      · by_cases h2 : tip α β = true
        · rw [L_mul_L_tip _ _ h2, zero_mul]; exact Sp.zero_mem
        · by_cases h3 : cancel α β = true
          · rw [L_mul_L_cancel _ _ h3]
            have hb : β.src = true := by cases α <;> cases β <;> simp_all [cancel, Lt.src]
            have : E = ev (wordTgt s w) := by rw [ht.2, hb]; rfl
            rw [this, ev_wordTgt_mul]; exact wd_mem _ _ ht.1
          · exfalso; apply hv; simp_all [valid]
      · rw [L_mul_L_ne _ _ h1, zero_mul]; exact Sp.zero_mem

lemma E_mul_wd_mem (s : Bool) (w : List Lt) (h : valid s w = true) : E * wd s w ∈ Sp := by
  by_cases ht : wordTgt s w = true
  · have : E = ev (wordTgt s w) := by rw [ht]; rfl
    rw [this, ev_wordTgt_mul]; exact wd_mem _ _ h
  · have : E = ev true := rfl
    rw [this, ev_mul_wd_ne _ _ _ (Ne.symm ht)]; exact Sp.zero_mem

lemma mk_surj : Function.Surjective mk := RingQuot.mkAlgHom_surjective ℚ Rel

lemma gen_mul_mem (g : Option Lt) : ∀ y ∈ Sp, mk (FreeAlgebra.ι ℚ g) * y ∈ Sp := by
  intro y hy
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨⟨⟨s, w⟩, hv⟩, rfl⟩ := hz
    cases g with
    | none => exact E_mul_wd_mem s w hv
    | some α => exact L_mul_wd_mem α s w hv
  | zero => rw [mul_zero]; exact Sp.zero_mem
  | add a b _ _ ha hb => rw [mul_add]; exact Sp.add_mem ha hb
  | smul c a _ ha => rw [mul_smul_comm]; exact Sp.smul_mem c ha

lemma mul_mem_Sp (x : A) : ∀ y ∈ Sp, x * y ∈ Sp := by
  obtain ⟨x, rfl⟩ := mk_surj x
  induction x with
  | grade0 r =>
    intro y hy; rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact Sp.smul_mem r hy
  | grade1 g => exact gen_mul_mem g
  | mul a b ha hb => intro y hy; rw [map_mul, mul_assoc]; exact ha _ (hb y hy)
  | add a b ha hb => intro y hy; rw [map_add, add_mul]; exact Sp.add_mem (ha y hy) (hb y hy)

lemma Sp_top : Sp = ⊤ := by
  rw [eq_top_iff]; intro x _
  have h1 : (1 : A) ∈ Sp := by
    rw [← ev_add]; exact Sp.add_mem (wd_mem false [] rfl) (wd_mem true [] rfl)
  simpa using mul_mem_Sp x 1 h1

def bA : Module.Basis VW ℚ A := Module.Basis.mk bw_linIndep (by rw [← Sp, Sp_top])

lemma bA_apply (p : VW) : bA p = wd p.1.1 p.1.2 := by simp [bA, bw]

lemma wd_concat (w : List Lt) (β : Lt) : wd β.src (w ++ [β]) = wd β.tgt w * L β := by
  induction w with
  | nil => simp [wd, L_src, L_tgt]
  | cons γ w ih => rw [List.cons_append, wd, ih, wd, mul_assoc]

def lastOK (w : List Lt) (β : Lt) : Bool :=
  match w.getLast? with
  | none => true
  | some γ => !tip γ β && !cancel γ β

lemma valid_concat (s : Bool) (w : List Lt) (β : Lt) :
    valid s (w ++ [β]) = (valid β.tgt w && (β.src == s) && lastOK w β) := by
  induction w with
  | nil => simp [valid, lastOK]
  | cons γ w ih =>
    cases w with
    | nil =>
      simp only [List.cons_append, List.nil_append, valid, lastOK, List.getLast?_singleton]
      cases tip γ β <;> cases cancel γ β <;> cases (γ.src == β.tgt) <;> cases (β.src == s) <;> rfl
    | cons δ w =>
      have e : valid s (γ :: δ :: (w ++ [β])) = ((γ.src == δ.tgt) && !tip γ δ && !cancel γ δ &&
          valid s (δ :: w ++ [β])) := rfl
      rw [List.cons_append, List.cons_append, e, ih]
      simp only [valid, lastOK, List.getLast?_cons_cons]
      cases (γ.src == δ.tgt) <;> cases tip γ δ <;> cases cancel γ δ <;> simp

def Lv (t : Bool) : Submodule A A where
  carrier := {u | u * ev t = u}
  add_mem' {a b} ha hb := by
    show (a + b) * ev t = a + b
    rw [add_mul, show a * ev t = a from ha, show b * ev t = b from hb]
  zero_mem' := by simp
  smul_mem' c u hu := by
    show c * u * ev t = c * u
    rw [mul_assoc, show u * ev t = u from hu]

def ofL (t : Bool) (u : A) : Lv t := ⟨u * ev t, by
  show u * ev t * ev t = u * ev t; rw [mul_assoc, ev_mul_self]⟩

lemma ofL_val (t : Bool) (u : A) : (ofL t u).val = u * ev t := rfl

def rmul (α : Lt) : Lv α.tgt →ₗ[A] Lv α.src where
  toFun u := ⟨u.val * L α, by show u.val * L α * ev α.src = _; rw [mul_assoc, L_src]⟩
  map_add' x y := by ext; simp [add_mul]
  map_smul' c x := by ext; simp [mul_assoc]

section mods
variable {X : Type*} [AddCommGroup X] [Module A X] [Module ℚ X] [IsScalarTower ℚ A X]

def Xs (s : Bool) : Submodule ℚ X where
  carrier := {x | ev s • x = x}
  add_mem' {a b} ha hb := by
    show ev s • (a + b) = a + b
    rw [smul_add, show ev s • a = a from ha, show ev s • b = b from hb]
  zero_mem' := by simp
  smul_mem' c x hx := by
    show ev s • (c • x) = c • x
    rw [smul_comm, show ev s • x = x from hx]

def ofX (s : Bool) (x : X) : Xs (X := X) s := ⟨ev s • x, by
  show ev s • ev s • x = ev s • x; rw [smul_smul, ev_mul_self]⟩

def actX (α : Lt) : Xs (X := X) α.src →ₗ[ℚ] Xs (X := X) α.tgt where
  toFun x := ⟨L α • x.val, by show ev α.tgt • L α • x.val = _; rw [smul_smul, L_tgt]⟩
  map_add' x y := Subtype.ext (smul_add _ _ _)
  map_smul' c x := Subtype.ext (smul_comm _ _ _)

variable (X) in
abbrev T (t s : Bool) := TensorProduct ℚ (Lv t) (Xs (X := X) s)

inductive Tp | ca | cr | ra | y1x1 | y1x2 | y2x1 | y2x2
  deriving DecidableEq

def Tp.fst : Tp → Lt
  | .ca => .c | .cr => .c | .ra => .r | .y1x1 => .y1 | .y1x2 => .y1 | .y2x1 => .y2 | .y2x2 => .y2
def Tp.snd : Tp → Lt
  | .ca => .a | .cr => .r | .ra => .a | .y1x1 => .x1 | .y1x2 => .x2 | .y2x1 => .x1 | .y2x2 => .x2

variable (X) in
abbrev P0 := DirectSum Bool (fun s => T X s s)
variable (X) in
abbrev P1 := DirectSum Lt (fun α => T X α.tgt α.src)
variable (X) in
abbrev P2 := DirectSum Tp (fun ρ => T X ρ.fst.tgt ρ.snd.src)
variable (X) in
abbrev P3 := T X false false

open TensorProduct

def smulL {s : Bool} (a : A) : Xs (X := X) s →ₗ[ℚ] X where
  toFun x := a • x.val
  map_add' x y := smul_add _ _ _
  map_smul' c x := smul_comm _ _ _

def epsC (s : Bool) : T X s s →ₗ[A] X :=
  AlgebraTensorModule.lift
    { toFun := fun u => smulL u.val
      map_add' := by intros u v; ext x; exact add_smul _ _ _
      map_smul' := by intros c u; ext x; exact mul_smul _ _ _ }

lemma epsC_tmul (s : Bool) (u : Lv s) (x : Xs (X := X) s) : epsC s (u ⊗ₜ x) = u.val • x.val := rfl

def eps : P0 X →ₗ[A] X := DirectSum.toModule A Bool X epsC

def d1C (α : Lt) : T X α.tgt α.src →ₗ[A] P0 X :=
  DirectSum.lof A Bool (fun s => T X s s) α.src ∘ₗ AlgebraTensorModule.map (rmul α) LinearMap.id +
  DirectSum.lof A Bool (fun s => T X s s) α.tgt ∘ₗ AlgebraTensorModule.map LinearMap.id (-actX α)

def d1 : P1 X →ₗ[A] P0 X := DirectSum.toModule A Lt (P0 X) d1C

def rmul' (β α : Lt) : Lv β.tgt →ₗ[A] Lv α.tgt where
  toFun u := ofL α.tgt (u.val * L β)
  map_add' x y := by ext; simp [ofL_val, add_mul]
  map_smul' c x := by ext; simp [ofL_val, mul_assoc]

def actX' (α β : Lt) : Xs (X := X) α.src →ₗ[ℚ] Xs (X := X) β.src where
  toFun y := ofX β.src (L α • y.val)
  map_add' x y := Subtype.ext (by simp [ofX, smul_add])
  map_smul' c x := Subtype.ext (by simp only [ofX, SetLike.val_smul, RingHom.id_apply]; rw [smul_comm (L α), smul_comm (ev _)])

def d2C (ρ : Tp) : T X ρ.fst.tgt ρ.snd.src →ₗ[A] P1 X :=
  DirectSum.lof A Lt (fun α => T X α.tgt α.src) ρ.snd ∘ₗ AlgebraTensorModule.map (rmul' ρ.fst ρ.snd) LinearMap.id +
  DirectSum.lof A Lt (fun α => T X α.tgt α.src) ρ.fst ∘ₗ AlgebraTensorModule.map LinearMap.id (actX' ρ.snd ρ.fst)

def d2 : P2 X →ₗ[A] P1 X := DirectSum.toModule A Tp (P1 X) d2C

def d3 : P3 X →ₗ[A] P2 X :=
  (DirectSum.lof A Tp (fun ρ => T X ρ.fst.tgt ρ.snd.src) .ra ∘ₗ AlgebraTensorModule.map (rmul .c) LinearMap.id
    : P3 X →ₗ[A] P2 X) +
  (DirectSum.lof A Tp (fun ρ => T X ρ.fst.tgt ρ.snd.src) .cr ∘ₗ AlgebraTensorModule.map LinearMap.id (-actX .a)
    : P3 X →ₗ[A] P2 X)

def smulQ {M : Type*} [AddCommMonoid M] [Module A M] [Module ℚ M] [IsScalarTower ℚ A M] (a : A) :
    M →ₗ[ℚ] M where
  toFun m := a • m
  map_add' := smul_add a
  map_smul' c m := smul_comm a c m

def ofXL (s : Bool) : X →ₗ[ℚ] Xs (X := X) s where
  toFun := ofX s
  map_add' x y := Subtype.ext (smul_add _ _ _)
  map_smul' c x := Subtype.ext (smul_comm _ _ _)

def h0 : X →ₗ[ℚ] P0 X :=
  ∑ s : Bool, DirectSum.lof ℚ Bool (fun s => T X s s) s ∘ₗ TensorProduct.mk ℚ _ _ (ofL s 1) ∘ₗ ofXL s

def H1 (s : Bool) : List Lt → (X →ₗ[ℚ] P1 X)
  | [] => 0
  | α :: w => DirectSum.lof ℚ Lt (fun α => T X α.tgt α.src) α ∘ₗ TensorProduct.mk ℚ _ _ (ofL α.tgt 1) ∘ₗ
      ofXL α.src ∘ₗ smulQ (wd s w) + smulQ (L α) ∘ₗ H1 s w

def liftW {M : Type*} [AddCommMonoid M] [Module ℚ M] (t s : Bool) (F : VW → (X →ₗ[ℚ] M)) :
    T X t s →ₗ[ℚ] M :=
  TensorProduct.lift ((bA.constr ℚ (fun p => F p ∘ₗ (Xs (X := X) s).subtype)) ∘ₗ
    ((Lv t).subtype.restrictScalars ℚ))

def h1 : P0 X →ₗ[ℚ] P1 X :=
  DirectSum.toModule ℚ Bool (P1 X) (fun s => liftW s s (fun p => H1 p.1.1 p.1.2))

def tpOf : Lt → Lt → Option Tp
  | .c, .a => some .ca | .c, .r => some .cr | .r, .a => some .ra | .y1, .x1 => some .y1x1
  | .y1, .x2 => some .y1x2 | .y2, .x1 => some .y2x1 | .y2, .x2 => some .y2x2 | _, _ => none

def H2base (ρ : Tp) : X →ₗ[ℚ] P2 X :=
  DirectSum.lof ℚ Tp (fun ρ => T X ρ.fst.tgt ρ.snd.src) ρ ∘ₗ TensorProduct.mk ℚ _ _ (ofL ρ.fst.tgt 1) ∘ₗ
    ofXL ρ.snd.src

def H2 (α : Lt) : List Lt → (X →ₗ[ℚ] P2 X)
  | [] => 0
  | [β] => match tpOf β α with | none => 0 | some ρ => H2base ρ
  | γ :: β :: w => smulQ (L γ) ∘ₗ H2 α (β :: w)

def h2 : P1 X →ₗ[ℚ] P2 X :=
  DirectSum.toModule ℚ Lt (P2 X) (fun α => liftW α.tgt α.src (fun p => H2 α p.1.2))

def H3base : X →ₗ[ℚ] P3 X := TensorProduct.mk ℚ _ _ (ofL false 1) ∘ₗ ofXL false

def H3 (ρ : Tp) : List Lt → (X →ₗ[ℚ] P3 X)
  | [] => 0
  | [γ] => if γ = .c ∧ ρ = .ra then H3base else 0
  | γ :: β :: w => smulQ (L γ) ∘ₗ H3 ρ (β :: w)

def h3 : P2 X →ₗ[ℚ] P3 X :=
  DirectSum.toModule ℚ Tp (P3 X) (fun ρ => liftW ρ.fst.tgt ρ.snd.src (fun p => H3 ρ p.1.2))

open TensorProduct

lemma ofL_eq_zero {t : Bool} {u : A} (h : u * ev t = 0) : ofL t u = 0 := Subtype.ext h
lemma ofX_eq_zero {s : Bool} {x : X} (h : ev s • x = 0) : ofX s x = 0 := Subtype.ext h
lemma ofX_of_mem {s : Bool} (x : Xs (X := X) s) : ofX s x.val = x := Subtype.ext x.2
lemma smul_ofL (a u : A) (t : Bool) : a • ofL t u = ofL t (a * u) := Subtype.ext (by
  show a * (u * ev t) = a * u * ev t; rw [mul_assoc])

lemma lofQ_eq {ι : Type*} [DecidableEq ι] (M : ι → Type*) [∀ i, AddCommMonoid (M i)]
    [∀ i, Module A (M i)] [∀ i, Module ℚ (M i)] (i : ι) (y : M i) :
    DirectSum.lof ℚ ι M i y = DirectSum.lof A ι M i y := rfl

lemma h0_apply (y : X) : h0 y = ∑ s : Bool, DirectSum.lof A Bool (fun s => T X s s) s
    (ofL s 1 ⊗ₜ ofX s y) := by
  simp [h0, LinearMap.sum_apply, lofQ_eq, ofXL]

lemma smul_h0 (a : A) (y : X) : a • h0 y = ∑ s : Bool, DirectSum.lof A Bool (fun s => T X s s) s
    (ofL s a ⊗ₜ ofX s y) := by
  rw [h0_apply, Finset.smul_sum]; congr 1; funext s
  rw [← LinearMap.map_smul, TensorProduct.smul_tmul', smul_ofL, mul_one]

lemma h0_of_mem (t : Bool) (y : X) (hy : ev t • y = y) :
    h0 y = DirectSum.lof A Bool (fun s => T X s s) t (ofL t 1 ⊗ₜ ofX t y) := by
  rw [h0_apply, Fintype.sum_bool]
  have hz : ∀ s, s ≠ t → ofX s y = 0 := fun s hs =>
    ofX_eq_zero (by rw [← hy, smul_smul, ev_mul_ev_ne _ _ hs, zero_smul])
  cases t
  · rw [hz true (by decide), tmul_zero, map_zero, zero_add]
  · rw [hz false (by decide), tmul_zero, map_zero, add_zero]

lemma d1_lof (α : Lt) (u : Lv α.tgt) (y : Xs (X := X) α.src) :
    d1 (DirectSum.lof A Lt (fun α => T X α.tgt α.src) α (u ⊗ₜ y)) =
      DirectSum.lof A Bool (fun s => T X s s) α.src (rmul α u ⊗ₜ y) -
      DirectSum.lof A Bool (fun s => T X s s) α.tgt (u ⊗ₜ actX α y) := by
  simp [d1, d1C, DirectSum.toModule_lof, sub_eq_add_neg, tmul_neg]

lemma eps_lof (s : Bool) (u : Lv s) (y : Xs (X := X) s) :
    eps (DirectSum.lof A Bool (fun s => T X s s) s (u ⊗ₜ y)) = u.val • y.val := by
  simp [eps, DirectSum.toModule_lof, epsC_tmul]

lemma eps_h0 (x : X) : eps (h0 x) = x := by
  rw [h0_apply, map_sum, Fintype.sum_bool, eps_lof, eps_lof]
  simp only [ofL_val, one_mul, ofX, smul_smul, ev_mul_self, ← add_smul, ev_add, ev_add', one_smul]

lemma smul_lof0 (a : A) (s : Bool) (u : Lv s) (y : Xs (X := X) s) :
    a • DirectSum.lof A Bool (fun s => T X s s) s (u ⊗ₜ y) =
      DirectSum.lof A Bool (fun s => T X s s) s ((a • u) ⊗ₜ y) := by
  rw [← LinearMap.map_smul, TensorProduct.smul_tmul']

lemma smul_h0_single (α : Lt) (y : X) : L α • h0 y =
    DirectSum.lof A Bool (fun s => T X s s) α.src (ofL α.src (L α) ⊗ₜ ofX α.src y) := by
  rw [smul_h0, Fintype.sum_bool]
  have hz : ∀ t, t ≠ α.src → ofL t (L α) = 0 := fun t ht => ofL_eq_zero (by
    rw [L_mul_ev, if_neg (Ne.symm ht)])
  cases h : α.src
  · rw [hz true (by rw [h]; decide), zero_tmul, map_zero, zero_add]
  · rw [hz false (by rw [h]; decide), zero_tmul, map_zero, add_zero]

lemma H1_cons (s : Bool) (α : Lt) (w : List Lt) (x : X) :
    H1 s (α :: w) x = DirectSum.lof A Lt (fun α => T X α.tgt α.src) α
      (ofL α.tgt 1 ⊗ₜ ofX α.src (wd s w • x)) + L α • H1 s w x := rfl

lemma H1_spec (s : Bool) (w : List Lt) (hw : valid s w = true) (x : X) (hx : ev s • x = x) :
    d1 (H1 s w x) = DirectSum.lof A Bool (fun s => T X s s) s (ofL s (wd s w) ⊗ₜ ofX s x) -
      h0 (wd s w • x) := by
  induction w with
  | nil =>
    show d1 0 = _
    have e : ofL s (wd s []) = ofL s 1 :=
      Subtype.ext (by show ev s * ev s = 1 * ev s; rw [ev_mul_self, one_mul])
    rw [map_zero, e, wd, hx, h0_of_mem s x hx, sub_self]
  | cons α w ih =>
    obtain ⟨hv, ht⟩ := valid_tail hw
    have hW : ev α.src * wd s w = wd s w := by rw [← ht, ev_wordTgt_mul]
    rw [H1_cons, map_add, map_smul, ih hv, d1_lof, smul_sub, smul_lof0, smul_h0_single, smul_ofL,
      h0_of_mem α.tgt (wd s (α :: w) • x) (by rw [wd, smul_smul, ← mul_assoc, L_tgt])]
    have e1 : rmul α (ofL α.tgt 1) = ofL α.src (L α) := Subtype.ext (by
      simp only [rmul, LinearMap.coe_mk, AddHom.coe_mk, ofL_val, one_mul, L_tgt, L_src])
    have e2 : actX α (ofX α.src (wd s w • x)) = ofX α.tgt (wd s (α :: w) • x) := Subtype.ext (by
      simp only [actX, ofX, LinearMap.coe_mk, AddHom.coe_mk, wd, smul_smul, ← mul_assoc, L_tgt, L_src])
    have e3 : ofX α.src (wd s w • x) = ofX α.src (wd s w • x) := rfl
    rw [e1, e2]
    show _ = DirectSum.lof A Bool (fun s => T X s s) s (ofL s (L α * wd s w) ⊗ₜ ofX s x) - _
    abel

lemma liftW_word {M : Type*} [AddCommMonoid M] [Module ℚ M] (t s : Bool) (F : VW → (X →ₗ[ℚ] M))
    (w : List Lt) (hv : valid t w = true) (y : Xs (X := X) s) :
    liftW t s F (ofL t (wd t w) ⊗ₜ y) = F ⟨(t, w), hv⟩ y.val := by
  have : (ofL t (wd t w)).val = bA ⟨(t, w), hv⟩ := by rw [ofL_val, wd_mul_ev, bA_apply]
  simp only [liftW, TensorProduct.lift.tmul, LinearMap.comp_apply, Submodule.coe_subtype,
    LinearMap.coe_restrictScalars, this, Module.Basis.constr_basis]

lemma h1_word (s : Bool) (w : List Lt) (hv : valid s w = true) (y : Xs (X := X) s) :
    h1 (DirectSum.lof A Bool (fun s => T X s s) s (ofL s (wd s w) ⊗ₜ y)) = H1 s w y.val := by
  rw [← lofQ_eq, h1, DirectSum.toModule_lof, liftW_word _ _ _ w hv]

lemma h2_word (α : Lt) (w : List Lt) (hv : valid α.tgt w = true) (y : Xs (X := X) α.src) :
    h2 (DirectSum.lof A Lt (fun α => T X α.tgt α.src) α (ofL α.tgt (wd α.tgt w) ⊗ₜ y)) =
      H2 α w y.val := by
  rw [← lofQ_eq, h2, DirectSum.toModule_lof, liftW_word _ _ _ w hv]

lemma smul_lof1 (a : A) (α : Lt) (u : Lv α.tgt) (y : Xs (X := X) α.src) :
    a • DirectSum.lof A Lt (fun α => T X α.tgt α.src) α (u ⊗ₜ y) =
      DirectSum.lof A Lt (fun α => T X α.tgt α.src) α ((a • u) ⊗ₜ y) := by
  rw [← LinearMap.map_smul, TensorProduct.smul_tmul']

lemma ofX_ev (s : Bool) (x : X) : ofX s (ev s • x) = ofX s x :=
  Subtype.ext (by simp only [ofX, smul_smul, ev_mul_self])

lemma ofL_ev (t : Bool) : ofL t (ev t) = ofL t 1 :=
  Subtype.ext (by simp only [ofL_val, ev_mul_self, one_mul])

lemma H1_concat (w : List Lt) (β : Lt) (y : X) :
    H1 β.src (w ++ [β]) y = H1 β.tgt w (L β • y) + wd β.tgt w •
      DirectSum.lof A Lt (fun α => T X α.tgt α.src) β (ofL β.tgt 1 ⊗ₜ ofX β.src y) := by
  induction w with
  | nil =>
    show H1 β.src [β] y = 0 + ev β.tgt • _
    rw [H1_cons, smul_lof1, smul_ofL, mul_one, ofL_ev]
    show _ + L β • (0 : P1 X) = _
    rw [smul_zero, add_zero, zero_add, wd, ofX_ev]
  | cons γ w ih =>
    rw [List.cons_append, H1_cons, ih, wd_concat, H1_cons, smul_add, wd, mul_smul, mul_smul,
      add_assoc]

lemma rmul_ofL (α : Lt) (u : A) : rmul α (ofL α.tgt u) = ofL α.src (u * L α) := Subtype.ext (by
  simp only [rmul, LinearMap.coe_mk, AddHom.coe_mk, ofL_val, mul_assoc, L_tgt, L_src])

lemma actX_ofX (α : Lt) (x : X) : actX α (ofX α.src x) = ofX α.tgt (L α • x) := Subtype.ext (by
  simp only [actX, ofX, LinearMap.coe_mk, AddHom.coe_mk, smul_smul, L_tgt, L_src])

lemma H2_nil (α : Lt) : H2 (X := X) α [] = 0 := rfl

lemma H2_cons_concat (α γ : Lt) (w : List Lt) (β : Lt) (x : X) :
    H2 α (γ :: (w ++ [β])) x = L γ • H2 α (w ++ [β]) x := by
  cases w with
  | nil => rfl
  | cons δ w => rfl

lemma ev_smul_H2base (ρ : Tp) (x : X) : ev ρ.fst.tgt • H2base ρ x = H2base ρ x := by
  simp only [H2base, LinearMap.comp_apply, TensorProduct.mk_apply, lofQ_eq]
  rw [← LinearMap.map_smul, TensorProduct.smul_tmul', smul_ofL, mul_one, ofL_ev]

lemma tpOf_fst {β α : Lt} {ρ : Tp} (h : tpOf β α = some ρ) : ρ.fst = β ∧ ρ.snd = α := by
  cases β <;> cases α <;> simp [tpOf] at h <;> subst h <;> exact ⟨rfl, rfl⟩

lemma H2_single (α β : Lt) : H2 (X := X) α [β] =
    match tpOf β α with | none => 0 | some ρ => H2base ρ := rfl

lemma ev_smul_H2 (α β : Lt) (x : X) : ev β.tgt • H2 α [β] x = H2 α [β] x := by
  rw [H2_single]
  rcases h : tpOf β α with _ | ρ
  · simp
  · simp only
    rw [← (tpOf_fst h).1]; exact ev_smul_H2base ρ x

lemma H2_concat (α : Lt) (w : List Lt) (β : Lt) (x : X) :
    H2 α (w ++ [β]) x = wd β.tgt w • H2 α [β] x := by
  induction w with
  | nil => rw [List.nil_append, wd, ev_smul_H2]
  | cons γ w ih => rw [List.cons_append, H2_cons_concat, ih, wd, mul_smul]

lemma d2_H2base {β α : Lt} {ρ : Tp} (h : tpOf β α = some ρ) (x : X) :
    d2 (H2base ρ x) = DirectSum.lof A Lt (fun α => T X α.tgt α.src) α (ofL α.tgt (L β) ⊗ₜ ofX α.src x) +
      DirectSum.lof A Lt (fun α => T X α.tgt α.src) β (ofL β.tgt 1 ⊗ₜ ofX β.src (L α • x)) := by
  obtain ⟨h1, h2⟩ := tpOf_fst h
  subst h1 h2
  simp only [H2base, LinearMap.comp_apply, TensorProduct.mk_apply, lofQ_eq, d2, DirectSum.toModule_lof,
    d2C, LinearMap.add_apply, AlgebraTensorModule.map_tmul, LinearMap.id_apply]
  congr 3
  · exact Subtype.ext (by
      show (ofL _ ((ofL _ 1).val * L _)).val = _
      rw [ofL_val, ofL_val, one_mul, L_tgt]; rfl)
  · exact Subtype.ext (by
      simp only [actX', ofX, ofXL, LinearMap.coe_mk, AddHom.coe_mk, smul_smul]
      rw [mul_assoc, L_src])

lemma tpOf_none {β α : Lt} (h : tpOf β α = none) : tip β α = false ∧ cancel β α = false := by
  cases β <;> cases α <;> simp_all [tpOf, tip, cancel]

lemma tpOf_some {β α : Lt} {ρ : Tp} (h : tpOf β α = some ρ) : cancel β α = false → L β * L α = 0 := by
  intro hc
  have : tip β α = true := by cases β <;> cases α <;> simp_all [tpOf, tip, cancel]
  exact L_mul_L_tip _ _ this

lemma cancel_src {β α : Lt} (h : cancel β α = true) : β.tgt = true ∧ α.src = true := by
  cases β <;> cases α <;> simp_all [cancel, Lt.src, Lt.tgt]

theorem I2 (α : Lt) (w : List Lt) (hv : valid α.tgt w = true) (x : X) (hx : ev α.src • x = x) :
    h1 (d1 (DirectSum.lof A Lt (fun α => T X α.tgt α.src) α (ofL α.tgt (wd α.tgt w) ⊗ₜ ofX α.src x))) +
      d2 (H2 α w x) =
      DirectSum.lof A Lt (fun α => T X α.tgt α.src) α (ofL α.tgt (wd α.tgt w) ⊗ₜ ofX α.src x) := by
  have hx' : (ofX α.src x).val = x := hx
  have key : ∀ W : A, W • DirectSum.lof A Lt (fun α => T X α.tgt α.src) α (ofL α.tgt 1 ⊗ₜ ofX α.src x) =
      DirectSum.lof A Lt (fun α => T X α.tgt α.src) α (ofL α.tgt W ⊗ₜ ofX α.src x) := fun W => by
    rw [smul_lof1, smul_ofL, mul_one]
  rw [d1_lof, map_sub, rmul_ofL, actX_ofX, h1_word α.tgt w hv]
  have e : (ofX α.tgt (L α • x)).val = L α • x := by
    simp only [ofX, smul_smul, L_tgt]
  rw [e]
  rcases List.eq_nil_or_concat w with rfl | ⟨w'', β, rfl⟩
  · have hw1 : wd α.tgt [] * L α = wd α.src ([] ++ [α]) := by rw [wd_concat]
    have hv1 : valid α.src ([] ++ [α]) = true := by simp [valid]
    rw [hw1, h1_word α.src ([] ++ [α]) hv1, H1_concat, H2_nil, LinearMap.zero_apply, map_zero, add_zero,
      hx', smul_lof1, smul_ofL, mul_one]
    abel
  · simp only [List.concat_eq_append] at hv ⊢
    have hc := hv
    rw [valid_concat] at hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨hv'', hβ⟩, hlast⟩ := hc
    have hW : wd α.tgt (w'' ++ [β]) = wd β.tgt w'' * L β := by rw [← hβ, wd_concat]
    have hH1 : H1 (X := X) α.tgt (w'' ++ [β]) = H1 β.src (w'' ++ [β]) := by rw [hβ]
    rw [hH1, H1_concat, H2_concat, H2_single]
    rcases h : tpOf β α with _ | ρ
    · obtain ⟨ht, hc⟩ := tpOf_none h
      have hv2 : valid α.src ((w'' ++ [β]) ++ [α]) = true := by
        rw [valid_concat]; simp [hv, lastOK, ht, hc]
      have hw2 : wd α.tgt (w'' ++ [β]) * L α = wd α.src ((w'' ++ [β]) ++ [α]) := by rw [wd_concat]
      simp only [LinearMap.zero_apply, smul_zero, map_zero, add_zero]
      rw [hw2, h1_word α.src _ hv2, H1_concat, hx', hH1, H1_concat, key]
      abel
    · simp only
      rw [LinearMap.map_smul, d2_H2base h, hW, smul_add, smul_lof1, smul_ofL, smul_lof1, smul_ofL, mul_one,
        mul_assoc]
      cases hcan : cancel β α
      · rw [tpOf_some h hcan, mul_zero, ofL_eq_zero (zero_mul _), TensorProduct.zero_tmul, map_zero,
          map_zero, zero_sub, smul_smul, tpOf_some h hcan, zero_smul, map_zero, zero_add]
        abel
      · obtain ⟨h1t, h1s⟩ := cancel_src hcan
        rw [L_mul_L_cancel _ _ hcan, smul_smul, L_mul_L_cancel _ _ hcan]
        have hE : wd β.tgt w'' * E = wd α.src w'' := by
          rw [h1t, h1s, show E = ev true from rfl, wd_mul_ev]
        have hEx : E • x = x := by rw [show E = ev true from rfl, ← h1s]; exact hx
        have hv3 : valid α.src w'' = true := by rw [h1s]; rw [h1t] at hv''; exact hv''
        have hH : H1 (X := X) β.tgt w'' = H1 α.src w'' := by rw [h1t, h1s]
        rw [hE, h1_word α.src w'' hv3, hx', hEx, hH]
        abel

lemma Tp_src (ρ : Tp) : ρ.fst.src = ρ.snd.tgt := by cases ρ <;> rfl

lemma H2_tp (ρ : Tp) : H2 (X := X) ρ.snd [ρ.fst] = H2base ρ := by cases ρ <;> rfl

lemma H2base_eq (ρ : Tp) (y : X) : H2base ρ y = DirectSum.lof A Tp (fun ρ => T X ρ.fst.tgt ρ.snd.src) ρ
    (ofL ρ.fst.tgt 1 ⊗ₜ ofX ρ.snd.src y) := rfl

lemma rmul'_ofL (β α : Lt) (W : A) : rmul' β α (ofL β.tgt W) = ofL α.tgt (W * L β) := by
  show ofL α.tgt ((ofL β.tgt W).val * L β) = _
  rw [ofL_val, mul_assoc, L_tgt]

lemma actX'_ofX (α β : Lt) (x : X) : actX' α β (ofX α.src x) = ofX β.src (L α • x) := by
  show ofX β.src (L α • (ev α.src • x)) = _
  rw [smul_smul, L_src]

lemma d2_lof (ρ : Tp) (u : Lv ρ.fst.tgt) (y : Xs (X := X) ρ.snd.src) :
    d2 (DirectSum.lof A Tp (fun ρ => T X ρ.fst.tgt ρ.snd.src) ρ (u ⊗ₜ y)) =
      DirectSum.lof A Lt (fun α => T X α.tgt α.src) ρ.snd (rmul' ρ.fst ρ.snd u ⊗ₜ y) +
      DirectSum.lof A Lt (fun α => T X α.tgt α.src) ρ.fst (u ⊗ₜ actX' ρ.snd ρ.fst y) := by
  simp only [d2, DirectSum.toModule_lof, d2C, LinearMap.add_apply, LinearMap.comp_apply,
    AlgebraTensorModule.map_tmul, LinearMap.id_apply]

lemma smul_lof2 (a : A) (ρ : Tp) (u : Lv ρ.fst.tgt) (y : Xs (X := X) ρ.snd.src) :
    a • DirectSum.lof A Tp (fun ρ => T X ρ.fst.tgt ρ.snd.src) ρ (u ⊗ₜ y) =
      DirectSum.lof A Tp (fun ρ => T X ρ.fst.tgt ρ.snd.src) ρ ((a • u) ⊗ₜ y) := by
  rw [← LinearMap.map_smul, TensorProduct.smul_tmul']

lemma tpOf_of {γ β : Lt} (h1 : tip γ β = false) (h2 : cancel γ β = false) : tpOf γ β = none := by
  cases γ <;> cases β <;> simp_all [tpOf, tip, cancel]

lemma lastOK_concat (w : List Lt) (γ β : Lt) :
    lastOK (w ++ [γ]) β = (!tip γ β && !cancel γ β) := by
  simp [lastOK]

lemma H2_lastOK (β : Lt) (w : List Lt) (h : lastOK w β = true) : H2 (X := X) β w = 0 := by
  rcases List.eq_nil_or_concat w with rfl | ⟨w', γ, rfl⟩
  · rfl
  · refine LinearMap.ext fun y => ?_
    simp only [List.concat_eq_append] at h ⊢
    rw [lastOK_concat] at h
    have h1 : tip γ β = false := by revert h; cases tip γ β <;> simp
    have h2 : cancel γ β = false := by revert h; cases cancel γ β <;> simp
    rw [H2_concat, H2_single, tpOf_of h1 h2]
    simp

lemma H3_single (ρ : Tp) (γ : Lt) : H3 (X := X) ρ [γ] = if γ = .c ∧ ρ = .ra then H3base else 0 := rfl

lemma H3_cons_concat (ρ : Tp) (γ : Lt) (w : List Lt) (β : Lt) (x : X) :
    H3 ρ (γ :: (w ++ [β])) x = L γ • H3 ρ (w ++ [β]) x := by
  cases w with
  | nil => rfl
  | cons δ w => rfl

lemma ev_smul_H3 (ρ : Tp) (γ : Lt) (x : X) : ev γ.tgt • H3 ρ [γ] x = H3 ρ [γ] x := by
  rw [H3_single]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    show ev false • (ofL false 1 ⊗ₜ ofX false x : T X false false) = ofL false 1 ⊗ₜ ofX false x
    rw [TensorProduct.smul_tmul', smul_ofL, mul_one, ofL_ev]
  · simp

lemma H3_concat (ρ : Tp) (w : List Lt) (γ : Lt) (x : X) :
    H3 ρ (w ++ [γ]) x = wd γ.tgt w • H3 ρ [γ] x := by
  induction w with
  | nil => rw [List.nil_append, wd, ev_smul_H3]
  | cons δ w ih => rw [List.cons_append, H3_cons_concat, ih, wd, mul_smul]

lemma H3_lastOK (ρ : Tp) (w : List Lt) (h : lastOK w ρ.fst = true) : H3 (X := X) ρ w = 0 := by
  rcases List.eq_nil_or_concat w with rfl | ⟨w', γ, rfl⟩
  · rfl
  · refine LinearMap.ext fun y => ?_
    simp only [List.concat_eq_append] at h ⊢
    have : ¬ (γ = .c ∧ ρ = .ra) := by
      rintro ⟨rfl, rfl⟩; simp [lastOK_concat, tip, cancel, Tp.fst] at h
    rw [H3_concat, H3_single, if_neg this]
    simp

lemma bad_last (ρ : Tp) (γ : Lt) (h : tip γ ρ.fst = true ∨ cancel γ ρ.fst = true) :
    γ = .c ∧ ρ = .ra := by
  cases ρ <;> cases γ <;> simp_all [tip, cancel, Tp.fst]

lemma d3_H3base (x : X) : d3 (H3base x) =
    DirectSum.lof A Tp (fun ρ => T X ρ.fst.tgt ρ.snd.src) Tp.ra
      (ofL Tp.ra.fst.tgt (L Lt.c) ⊗ₜ ofX Tp.ra.snd.src x) -
    DirectSum.lof A Tp (fun ρ => T X ρ.fst.tgt ρ.snd.src) Tp.cr
      (ofL Tp.cr.fst.tgt 1 ⊗ₜ ofX Tp.cr.snd.src (L Tp.ra.snd • x)) := by
  show d3 (ofL Lt.c.tgt 1 ⊗ₜ ofX Lt.a.src x) = _
  rw [d3, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply]
  erw [AlgebraTensorModule.map_tmul, AlgebraTensorModule.map_tmul]
  rw [sub_eq_add_neg]
  congr 1
  · congr 2
    exact Subtype.ext (by
      show (ofL Lt.c.tgt 1).val * L Lt.c = L Lt.c * ev Lt.c.src
      rw [ofL_val, one_mul, L_tgt, L_src])
  · show DirectSum.lof A Tp (fun ρ => T X ρ.fst.tgt ρ.snd.src) Tp.cr
      (ofL Tp.cr.fst.tgt 1 ⊗ₜ[ℚ] (-(actX Lt.a (ofX Lt.a.src x)) : Xs (X := X) Tp.cr.snd.src)) = _
    have hy : (-(actX Lt.a (ofX Lt.a.src x)) : Xs (X := X) Tp.cr.snd.src) =
        -(ofX Tp.cr.snd.src (L Tp.ra.snd • x)) := Subtype.ext (by
      show -(actX Lt.a (ofX Lt.a.src x)).val = -(ofX Tp.cr.snd.src (L Tp.ra.snd • x)).val
      rw [actX_ofX]; rfl)
    rw [hy, tmul_neg, map_neg]

theorem I3 (ρ : Tp) (w : List Lt) (hv : valid ρ.fst.tgt w = true) (x : X) (hx : ev ρ.snd.src • x = x) :
    h2 (d2 (DirectSum.lof A Tp (fun ρ => T X ρ.fst.tgt ρ.snd.src) ρ
      (ofL ρ.fst.tgt (wd ρ.fst.tgt w) ⊗ₜ ofX ρ.snd.src x))) + d3 (H3 ρ w x) =
      DirectSum.lof A Tp (fun ρ => T X ρ.fst.tgt ρ.snd.src) ρ
        (ofL ρ.fst.tgt (wd ρ.fst.tgt w) ⊗ₜ ofX ρ.snd.src x) := by
  have hx' : (ofX ρ.snd.src x).val = x := hx
  have e2 : (ofX ρ.fst.src (L ρ.snd • x)).val = L ρ.snd • x := by
    show ev ρ.fst.src • L ρ.snd • x = _
    rw [Tp_src, smul_smul, L_tgt]
  rw [d2_lof, map_add, rmul'_ofL, actX'_ofX, h2_word ρ.fst w hv, e2]
  cases hl : lastOK w ρ.fst
  · rcases List.eq_nil_or_concat w with rfl | ⟨w', γ, rfl⟩
    · simp [lastOK] at hl
    · simp only [List.concat_eq_append] at hl hv ⊢
      rw [lastOK_concat] at hl
      have hb : tip γ ρ.fst = true ∨ cancel γ ρ.fst = true := by
        revert hl; cases tip γ ρ.fst <;> cases cancel γ ρ.fst <;> simp
      obtain ⟨rfl, rfl⟩ := bad_last ρ γ hb
      have hwc : wd Tp.ra.fst.tgt (w' ++ [Lt.c]) = wd Lt.c.tgt w' * L Lt.c := wd_concat w' Lt.c
      have hz : wd Tp.ra.fst.tgt (w' ++ [Lt.c]) * L Tp.ra.fst = 0 := by
        rw [hwc, mul_assoc, L_mul_L_tip _ _ rfl, mul_zero]
      have hH2 : H2 (X := X) Tp.ra.fst [Lt.c] = H2base Tp.cr := rfl
      have hH3 : H3 (X := X) Tp.ra [Lt.c] = H3base := rfl
      rw [hz, ofL_eq_zero (zero_mul _), TensorProduct.zero_tmul, map_zero, map_zero, zero_add,
        H2_concat, hH2, H3_concat, hH3, LinearMap.map_smul, d3_H3base, H2base_eq, smul_sub,
        smul_lof2, smul_lof2, smul_ofL, smul_ofL, mul_one, hwc]
      abel
  · have hv2 : valid ρ.snd.tgt (w ++ [ρ.fst]) = true := by
      rw [valid_concat, hv, hl, Tp_src]; simp
    have hW : wd ρ.fst.tgt w * L ρ.fst = wd ρ.snd.tgt (w ++ [ρ.fst]) := by rw [← Tp_src, wd_concat]
    rw [hW, h2_word ρ.snd _ hv2, hx', H2_concat, H2_tp, H2_lastOK _ _ hl, H3_lastOK _ _ hl,
      LinearMap.zero_apply, LinearMap.zero_apply, map_zero, add_zero, add_zero, H2base_eq,
      smul_lof2, smul_ofL, mul_one]

lemma d3_tmul (W : A) (x : X) : d3 (ofL Lt.c.tgt W ⊗ₜ ofX Lt.a.src x : P3 X) =
    DirectSum.lof A Tp (fun ρ => T X ρ.fst.tgt ρ.snd.src) Tp.ra
      (ofL Tp.ra.fst.tgt (W * L Lt.c) ⊗ₜ ofX Tp.ra.snd.src x) -
    DirectSum.lof A Tp (fun ρ => T X ρ.fst.tgt ρ.snd.src) Tp.cr
      (ofL Tp.cr.fst.tgt W ⊗ₜ ofX Tp.cr.snd.src (L Tp.ra.snd • x)) := by
  rw [d3, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply]
  erw [AlgebraTensorModule.map_tmul, AlgebraTensorModule.map_tmul]
  rw [sub_eq_add_neg]
  congr 1
  · congr 2
    exact Subtype.ext (by
      show (ofL Lt.c.tgt W).val * L Lt.c = W * L Lt.c * ev Lt.c.src
      rw [ofL_val, mul_assoc, L_tgt, mul_assoc, L_src])
  · show DirectSum.lof A Tp (fun ρ => T X ρ.fst.tgt ρ.snd.src) Tp.cr
      (ofL Tp.cr.fst.tgt W ⊗ₜ[ℚ] (-(actX Lt.a (ofX Lt.a.src x)) : Xs (X := X) Tp.cr.snd.src)) = _
    have hy : (-(actX Lt.a (ofX Lt.a.src x)) : Xs (X := X) Tp.cr.snd.src) =
        -(ofX Tp.cr.snd.src (L Tp.ra.snd • x)) := Subtype.ext (by
      show -(actX Lt.a (ofX Lt.a.src x)).val = -(ofX Tp.cr.snd.src (L Tp.ra.snd • x)).val
      rw [actX_ofX]; rfl)
    rw [hy, tmul_neg, map_neg]

lemma h3_word (ρ : Tp) (w : List Lt) (hv : valid ρ.fst.tgt w = true) (y : Xs (X := X) ρ.snd.src) :
    h3 (DirectSum.lof A Tp (fun ρ => T X ρ.fst.tgt ρ.snd.src) ρ (ofL ρ.fst.tgt (wd ρ.fst.tgt w) ⊗ₜ y)) =
      H3 ρ w y.val := by
  rw [← lofQ_eq, h3, DirectSum.toModule_lof, liftW_word _ _ _ w hv]

lemma lastOK_c (w : List Lt) : lastOK w Lt.c = true := by
  unfold lastOK
  cases w.getLast? with
  | none => rfl
  | some γ => cases γ <;> rfl

theorem I4 (w : List Lt) (hv : valid false w = true) (x : X) (hx : ev false • x = x) :
    h3 (d3 (ofL false (wd false w) ⊗ₜ ofX false x : P3 X)) = (ofL false (wd false w) ⊗ₜ ofX false x : P3 X) := by
  show h3 (d3 (ofL Lt.c.tgt (wd Lt.c.tgt w) ⊗ₜ ofX Lt.a.src x : P3 X)) = _
  rw [d3_tmul, map_sub]
  have hW : wd Lt.c.tgt w * L Lt.c = wd Tp.ra.fst.tgt (w ++ [Lt.c]) := (wd_concat w Lt.c).symm
  have hv2 : valid Tp.ra.fst.tgt (w ++ [Lt.c]) = true := by
    rw [valid_concat, lastOK_c]; simp only [Bool.and_true]; exact Bool.and_eq_true_iff.mpr ⟨hv, rfl⟩
  have hH3 : H3 (X := X) Tp.ra [Lt.c] = H3base := rfl
  rw [hW, h3_word Tp.ra _ hv2, show wd Lt.c.tgt w = wd Tp.cr.fst.tgt w from rfl, h3_word Tp.cr w hv,
    H3_lastOK Tp.cr w (lastOK_c w), LinearMap.zero_apply, sub_zero, H3_concat, hH3]
  have hx' : (ofX Tp.ra.snd.src x).val = x := hx
  rw [hx']
  show wd false w • (ofL false 1 ⊗ₜ ofX false x : P3 X) = _
  rw [TensorProduct.smul_tmul', smul_ofL, mul_one]

lemma lof0_cast {t t' : Bool} (h : t = t') (u : Lv t) (u' : Lv t') (hu : u.val = u'.val)
    (y : Xs (X := X) t) (y' : Xs (X := X) t') (hy : y.val = y'.val) :
    DirectSum.lof A Bool (fun s => T X s s) t (u ⊗ₜ y) =
      DirectSum.lof A Bool (fun s => T X s s) t' (u' ⊗ₜ y') := by
  subst h
  rw [show u = u' from Subtype.ext hu, show y = y' from Subtype.ext hy]

lemma lof1_cast {α α' : Lt} (h : α = α') (u : Lv α.tgt) (u' : Lv α'.tgt) (hu : u.val = u'.val)
    (y : Xs (X := X) α.src) (y' : Xs (X := X) α'.src) (hy : y.val = y'.val) :
    DirectSum.lof A Lt (fun α => T X α.tgt α.src) α (u ⊗ₜ y) =
      DirectSum.lof A Lt (fun α => T X α.tgt α.src) α' (u' ⊗ₜ y') := by
  subst h
  rw [show u = u' from Subtype.ext hu, show y = y' from Subtype.ext hy]

lemma d2_lofF (ρ : Tp) (u : Lv ρ.fst.tgt) (y : Xs (X := X) ρ.snd.src) :
    d2 (DirectSum.lof A Tp (fun ρ => T X ρ.fst.tgt ρ.snd.src) ρ (u ⊗ₜ y)) =
      DirectSum.lof A Lt (fun α => T X α.tgt α.src) ρ.snd (rmul' ρ.fst ρ.snd u ⊗ₜ y) +
      DirectSum.lof A Lt (fun α => T X α.tgt α.src) ρ.fst (u ⊗ₜ actX' ρ.snd ρ.fst y) := by
  simp [d2, d2C, DirectSum.toModule_lof]

lemma eps_d1_lof (α : Lt) (u : Lv α.tgt) (y : Xs (X := X) α.src) :
    eps (d1 (DirectSum.lof A Lt (fun α => T X α.tgt α.src) α (u ⊗ₜ y))) = 0 := by
  rw [d1_lof, map_sub, eps_lof, eps_lof, sub_eq_zero]
  show (u.val * L α) • y.val = u.val • (L α • y.val)
  rw [mul_smul]

lemma eps_d1 (p : P1 X) : eps (d1 p) = 0 := by
  have : (eps ∘ₗ d1 : P1 X →ₗ[A] X) = 0 := by
    apply DirectSum.linearMap_ext; intro α
    apply TensorProduct.AlgebraTensorModule.ext; intro u y
    simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    exact eps_d1_lof α u y
  exact congrArg (fun f => f p) this

lemma tp_tgt_src (ρ : Tp) : ρ.snd.tgt = ρ.fst.src := by cases ρ <;> rfl

lemma tp_kind (ρ : Tp) : (L ρ.fst * L ρ.snd = 0) ∨
    (L ρ.fst * L ρ.snd = E ∧ ρ.snd.src = true ∧ ρ.fst.tgt = true) := by
  cases ρ
  · exact Or.inl (L_mul_L_tip _ _ rfl)
  · exact Or.inl (L_mul_L_tip _ _ rfl)
  · exact Or.inl (L_mul_L_tip _ _ rfl)
  · exact Or.inr ⟨L_mul_L_cancel _ _ rfl, rfl, rfl⟩
  · exact Or.inl (L_mul_L_tip _ _ rfl)
  · exact Or.inl (L_mul_L_tip _ _ rfl)
  · exact Or.inr ⟨L_mul_L_cancel _ _ rfl, rfl, rfl⟩

lemma d1_d2_lof (ρ : Tp) (u : Lv ρ.fst.tgt) (y : Xs (X := X) ρ.snd.src) :
    d1 (d2 (DirectSum.lof A Tp (fun ρ => T X ρ.fst.tgt ρ.snd.src) ρ (u ⊗ₜ y))) = 0 := by
  rw [d2_lofF, map_add, d1_lof, d1_lof]
  have hu : u.val * ev ρ.fst.tgt = u.val := u.2
  have hy : ev ρ.snd.src • y.val = y.val := y.2
  have hmid : DirectSum.lof A Bool (fun s => T X s s) ρ.snd.tgt
      (rmul' ρ.fst ρ.snd u ⊗ₜ actX ρ.snd y) =
      DirectSum.lof A Bool (fun s => T X s s) ρ.fst.src (rmul ρ.fst u ⊗ₜ actX' ρ.snd ρ.fst y) := by
    apply lof0_cast (tp_tgt_src ρ)
    · show u.val * L ρ.fst * ev ρ.snd.tgt = u.val * L ρ.fst
      rw [tp_tgt_src, mul_assoc, L_src]
    · show L ρ.snd • y.val = ev ρ.fst.src • L ρ.snd • y.val
      rw [← tp_tgt_src, smul_smul, L_tgt]
  rw [hmid, sub_add_sub_cancel, sub_eq_zero]
  rcases tp_kind ρ with h0 | ⟨hE, hs, ht⟩
  · have e1 : rmul ρ.snd (rmul' ρ.fst ρ.snd u) = 0 := Subtype.ext (by
      show u.val * L ρ.fst * ev ρ.snd.tgt * L ρ.snd = 0
      rw [mul_assoc, L_tgt, mul_assoc, h0, mul_zero])
    have e2 : actX ρ.fst (actX' ρ.snd ρ.fst y) = 0 := Subtype.ext (by
      show L ρ.fst • ev ρ.fst.src • L ρ.snd • y.val = 0
      rw [← tp_tgt_src, smul_smul (ev ρ.snd.tgt), L_tgt, smul_smul, h0, zero_smul])
    rw [e1, e2, zero_tmul, tmul_zero, map_zero, map_zero]
  · apply lof0_cast (hs.trans ht.symm)
    · show u.val * L ρ.fst * ev ρ.snd.tgt * L ρ.snd = u.val
      rw [mul_assoc, L_tgt, mul_assoc, hE]
      have e : ev ρ.fst.tgt = E := by rw [ht]; rfl
      rw [e] at hu; exact hu
    · show y.val = L ρ.fst • ev ρ.fst.src • L ρ.snd • y.val
      rw [← tp_tgt_src, smul_smul (ev ρ.snd.tgt), L_tgt, smul_smul, hE]
      have e : ev ρ.snd.src = E := by rw [hs]; rfl
      rw [e] at hy; exact hy.symm

lemma d1_d2 (p : P2 X) : d1 (d2 p) = 0 := by
  have : (d1 ∘ₗ d2 : P2 X →ₗ[A] P0 X) = 0 := by
    apply DirectSum.linearMap_ext; intro ρ
    apply TensorProduct.AlgebraTensorModule.ext; intro u y
    simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    exact d1_d2_lof ρ u y
  exact congrArg (fun f => f p) this

def gen1 (α : Lt) (u : Lv α.tgt) (y : Xs (X := X) α.src) : P1 X :=
  DirectSum.lof A Lt (fun α => T X α.tgt α.src) α (u ⊗ₜ y)

def gen2 (ρ : Tp) (u : Lv ρ.fst.tgt) (y : Xs (X := X) ρ.snd.src) : P2 X :=
  DirectSum.lof A Tp (fun ρ => T X ρ.fst.tgt ρ.snd.src) ρ (u ⊗ₜ y)

lemma gen1_zl (α : Lt) (y : Xs (X := X) α.src) : gen1 α 0 y = 0 := by
  simp [gen1]
lemma gen1_zr (α : Lt) (u : Lv α.tgt) : gen1 (X := X) α u 0 = 0 := by
  simp [gen1]

lemma d2_gen2 (ρ : Tp) (u : Lv ρ.fst.tgt) (y : Xs (X := X) ρ.snd.src) :
    d2 (gen2 ρ u y) = gen1 ρ.snd (rmul' ρ.fst ρ.snd u) y + gen1 ρ.fst u (actX' ρ.snd ρ.fst y) :=
  d2_lofF ρ u y

lemma gen1_neg (α : Lt) (u : Lv α.tgt) (y : Xs (X := X) α.src) : gen1 α u (-y) = -gen1 α u y := by
  simp [gen1, tmul_neg]

lemma d3_tmulF (u : Lv false) (y : Xs (X := X) false) :
    d3 (u ⊗ₜ y : P3 X) = gen2 .ra (rmul .c u) y + gen2 .cr u (-actX .a y) := rfl

lemma d2_d3_tmul (u : Lv false) (y : Xs (X := X) false) : d2 (d3 (u ⊗ₜ y : P3 X)) = 0 := by
  have k1 := d2_gen2 (X := X) Tp.ra (rmul .c u) y
  have k2 := d2_gen2 (X := X) Tp.cr u (-actX .a y)
  rw [d3_tmulF, map_add, k1, k2]
  have e1 : rmul' (Tp.fst .ra) (Tp.snd .ra) (rmul .c u) = 0 := Subtype.ext (by
    show u.val * L .c * L .r * ev true = 0
    rw [mul_assoc u.val, L_mul_L_tip .c .r rfl, mul_zero, zero_mul])
  have e2 : actX' (Tp.snd .cr) (Tp.fst .cr) (actX .a y) = 0 := Subtype.ext (by
    show ev true • L .r • L .a • y.val = 0
    rw [smul_smul (L .r), L_mul_L_tip .r .a rfl, zero_smul, smul_zero])
  have hm : gen1 (Tp.fst .ra) (rmul .c u) (actX' (Tp.snd .ra) (Tp.fst .ra) y) =
      gen1 (Tp.snd .cr) (rmul' (Tp.fst .cr) (Tp.snd .cr) u) (actX .a y) := by
    apply lof1_cast rfl
    · show u.val * L .c = u.val * L .c * ev (Lt.src .c)
      rw [mul_assoc, L_src]
    · show ev (Lt.tgt .a) • L .a • y.val = L .a • y.val
      rw [smul_smul, L_tgt]
  have z1 : gen1 Tp.ra.snd ((rmul' Tp.ra.fst Tp.ra.snd) ((rmul Lt.c) u)) y = 0 := by
    rw [e1]; exact gen1_zl _ _
  have z2 : gen1 Tp.cr.fst u ((actX' Tp.cr.snd Tp.cr.fst) (-(actX Lt.a) y)) = 0 := by
    have e3 : (actX' Tp.cr.snd Tp.cr.fst) (-(actX Lt.a) y) = 0 := Subtype.ext (by
      show ev true • L .r • (-(L .a • y.val)) = 0
      rw [smul_neg, smul_neg, smul_smul (L .r), L_mul_L_tip .r .a rfl, zero_smul, smul_zero,
        neg_zero])
    rw [e3]; exact gen1_zr _ _
  have hn : gen1 Tp.cr.snd ((rmul' Tp.cr.fst Tp.cr.snd) u) (-(actX Lt.a) y) =
      -gen1 Tp.cr.snd ((rmul' Tp.cr.fst Tp.cr.snd) u) ((actX Lt.a) y) := gen1_neg _ _ _
  rw [z1, z2, hn, hm, zero_add, add_zero, add_neg_cancel]

lemma d2_d3 (p : P3 X) : d2 (d3 p) = 0 := by
  have : (d2 ∘ₗ d3 : P3 X →ₗ[A] P1 X) = 0 := by
    apply TensorProduct.AlgebraTensorModule.ext; intro u y
    simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    exact d2_d3_tmul u y
  exact congrArg (fun f => f p) this

def ofLA (t : Bool) : A →ₗ[A] Lv t where
  toFun := ofL t
  map_add' x y := Subtype.ext (add_mul _ _ _)
  map_smul' c x := Subtype.ext (by
    show c * x * ev t = c * (x * ev t); rw [mul_assoc])

instance projLv (t : Bool) : Module.Projective A (Lv t) :=
  Module.Projective.of_split (Lv t).subtype (ofLA t) (by
    ext u; show u.val * ev t = u.val; exact u.2)

instance projT (t s : Bool) : Module.Projective A (T X t s) := inferInstance

instance projP0 : Module.Projective A (P0 X) := inferInstance
instance projP1 : Module.Projective A (P1 X) := inferInstance
instance projP2 : Module.Projective A (P2 X) := inferInstance
instance projP3 : Module.Projective A (P3 X) := inferInstance

lemma Lv_ext {M : Type*} [AddCommGroup M] [Module ℚ M] (t : Bool) (G : Lv t →ₗ[ℚ] M)
    (h : ∀ w, valid t w = true → G (ofL t (wd t w)) = 0) : G = 0 := by
  have hG : G ∘ₗ (ofLA t).restrictScalars ℚ = 0 := by
    apply bA.ext; intro p
    rw [LinearMap.zero_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply, bA_apply]
    show G (ofL t (wd p.1.1 p.1.2)) = 0
    obtain ⟨⟨s, w⟩, hp⟩ := p
    by_cases hs : s = t
    · subst hs; exact h _ hp
    · rw [ofL_eq_zero (wd_mul_ev_ne _ _ _ hs), map_zero]
  ext u
  have := congrArg (fun f => f u.val) hG
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearMap.zero_apply] at this
  rw [LinearMap.zero_apply, ← this]
  congr 1; exact Subtype.ext (show u.val * ev t = u.val from u.2).symm

lemma T_ext {M : Type*} [AddCommGroup M] [Module ℚ M] (t s : Bool) (F : T X t s →ₗ[ℚ] M)
    (h : ∀ w, valid t w = true → ∀ y : Xs (X := X) s, F (ofL t (wd t w) ⊗ₜ y) = 0) : F = 0 := by
  apply TensorProduct.ext'
  intro u y
  rw [LinearMap.zero_apply]
  have := Lv_ext t (F ∘ₗ (TensorProduct.mk ℚ _ _).flip y) (fun w hw => by
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply]; exact h w hw y)
  exact congrArg (fun f => f u) this

lemma Lv_ext2 {M : Type*} [AddCommMonoid M] [Module ℚ M] (t : Bool) (G G' : Lv t →ₗ[ℚ] M)
    (h : ∀ w, valid t w = true → G (ofL t (wd t w)) = G' (ofL t (wd t w))) : G = G' := by
  have hG : G ∘ₗ (ofLA t).restrictScalars ℚ = G' ∘ₗ (ofLA t).restrictScalars ℚ := by
    apply bA.ext; intro p
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply, bA_apply]
    show G (ofL t (wd p.1.1 p.1.2)) = G' (ofL t (wd p.1.1 p.1.2))
    obtain ⟨⟨s, w⟩, hp⟩ := p
    by_cases hs : s = t
    · subst hs; exact h _ hp
    · rw [ofL_eq_zero (wd_mul_ev_ne _ _ _ hs), map_zero, map_zero]
  ext u
  have := congrArg (fun f => f u.val) hG
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply] at this
  have hu : (ofLA t) u.val = u := Subtype.ext (show u.val * ev t = u.val from u.2)
  rw [hu] at this
  exact this

lemma T_ext' {M : Type*} [AddCommMonoid M] [Module ℚ M] (t s : Bool) (F G : T X t s →ₗ[ℚ] M)
    (h : ∀ w, valid t w = true → ∀ y : Xs (X := X) s, F (ofL t (wd t w) ⊗ₜ y) = G (ofL t (wd t w) ⊗ₜ y)) :
    F = G := by
  apply TensorProduct.ext'
  intro u y
  have := Lv_ext2 t (F ∘ₗ (TensorProduct.mk ℚ _ _).flip y) (G ∘ₗ (TensorProduct.mk ℚ _ _).flip y)
    (fun w hw => by
      simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply]; exact h w hw y)
  exact congrArg (fun f => f u) this

theorem I1g (p : P0 X) : d1 (h1 p) + h0 (eps p) = p := by
  have hF : ∀ s, (((d1 (X := X)).restrictScalars ℚ ∘ₗ h1 + h0 ∘ₗ (eps (X := X)).restrictScalars ℚ :
      P0 X →ₗ[ℚ] P0 X) ∘ₗ
      DirectSum.lof ℚ Bool (fun s => T X s s) s) = DirectSum.lof ℚ Bool (fun s => T X s s) s := by
    intro s
    apply T_ext'
    intro w hv y
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.restrictScalars_apply]
    rw [lofQ_eq, h1_word s w hv, H1_spec s w hv y.val y.2, eps_lof, ofX_of_mem, ofL_val, wd_mul_ev]
    abel
  induction p using DirectSum.induction_on with
  | zero => simp
  | of s z =>
    have h := LinearMap.congr_fun (hF s) z
    simp only [LinearMap.comp_apply, LinearMap.add_apply,
      LinearMap.restrictScalars_apply, DirectSum.lof_eq_of] at h
    exact h
  | add p q hp hq =>
    rw [map_add, map_add, map_add, map_add, add_add_add_comm, hp, hq]

theorem I2g (q : P1 X) : h1 (d1 q) + d2 (h2 q) = q := by
  have hF : ∀ α, ((h1 ∘ₗ (d1 (X := X)).restrictScalars ℚ + (d2 (X := X)).restrictScalars ℚ ∘ₗ h2 :
      P1 X →ₗ[ℚ] P1 X) ∘ₗ
      DirectSum.lof ℚ Lt (fun α => T X α.tgt α.src) α) = DirectSum.lof ℚ Lt (fun α => T X α.tgt α.src) α := by
    intro α
    apply T_ext'
    intro w hv y
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.restrictScalars_apply]
    have h := I2 α w hv y.val y.2
    rw [ofX_of_mem] at h
    rw [lofQ_eq, h2_word α w hv, h]
  induction q using DirectSum.induction_on with
  | zero => simp
  | of s z =>
    have h := LinearMap.congr_fun (hF s) z
    simp only [LinearMap.comp_apply, LinearMap.add_apply,
      LinearMap.restrictScalars_apply, DirectSum.lof_eq_of] at h
    exact h
  | add p q hp hq =>
    rw [map_add, map_add, map_add, map_add, add_add_add_comm, hp, hq]

theorem I3g (q : P2 X) : h2 (d2 q) + d3 (h3 q) = q := by
  have hF : ∀ ρ, ((h2 ∘ₗ (d2 (X := X)).restrictScalars ℚ + (d3 (X := X)).restrictScalars ℚ ∘ₗ h3 :
      P2 X →ₗ[ℚ] P2 X) ∘ₗ
      DirectSum.lof ℚ Tp (fun ρ => T X ρ.fst.tgt ρ.snd.src) ρ) = DirectSum.lof ℚ Tp (fun ρ => T X ρ.fst.tgt ρ.snd.src) ρ := by
    intro ρ
    apply T_ext'
    intro w hv y
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.restrictScalars_apply]
    have h := I3 ρ w hv y.val y.2
    rw [ofX_of_mem] at h
    rw [lofQ_eq, h3_word ρ w hv, h]
  induction q using DirectSum.induction_on with
  | zero => simp
  | of s z =>
    have h := LinearMap.congr_fun (hF s) z
    simp only [LinearMap.comp_apply, LinearMap.add_apply,
      LinearMap.restrictScalars_apply, DirectSum.lof_eq_of] at h
    exact h
  | add p q hp hq =>
    rw [map_add, map_add, map_add, map_add, add_add_add_comm, hp, hq]

theorem I4g (q : P3 X) : h3 (d3 q) = q := by
  have hF : (h3 ∘ₗ (d3 (X := X)).restrictScalars ℚ : P3 X →ₗ[ℚ] P3 X) = LinearMap.id := by
    apply T_ext'
    intro w hv y
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearMap.id_apply]
    have h := I4 w hv y.val y.2
    rw [ofX_of_mem] at h
    exact h
  exact LinearMap.congr_fun hF q

theorem d3_inj : Function.Injective (d3 (X := X)) := fun p q h => by
  rw [← I4g p, ← I4g q, h]

theorem ex32 : Function.Exact (d3 (X := X)) d2 := fun y => by
  constructor
  · intro h; exact ⟨h3 y, by have := I3g y; rw [h, map_zero, zero_add] at this; exact this⟩
  · rintro ⟨z, rfl⟩; exact d2_d3 z

theorem ex21 : Function.Exact (d2 (X := X)) d1 := fun y => by
  constructor
  · intro h; exact ⟨h2 y, by have := I2g y; rw [h, map_zero, zero_add] at this; exact this⟩
  · rintro ⟨z, rfl⟩; exact d1_d2 z

theorem ex10 : Function.Exact (d1 (X := X)) eps := fun y => by
  constructor
  · intro h; exact ⟨h1 y, by have := I1g y; rw [h, map_zero, add_zero] at this; exact this⟩
  · rintro ⟨z, rfl⟩; exact eps_d1 z

theorem eps_surj : Function.Surjective (eps (X := X)) := fun x => ⟨h0 x, eps_h0 x⟩

end mods

end

end OMA.Aux348209

open CategoryTheory CategoryTheory.Abelian

namespace OMA.Aux348209

theorem fin_end (k A : Type) [Field k] [Ring A] [Algebra k A] (M : Type) [AddCommGroup M]
    [Module A M] [Module k M] [IsScalarTower k A M] :
    Module.finrank k (Ext (ModuleCat.of A M) (ModuleCat.of A M) 0) =
      Module.finrank k (Module.End A M) := by
  let e1 := (Ext.linearEquiv₀ (R := k) (X := ModuleCat.of A M) (Y := ModuleCat.of A M))
  letI : Module k (ModuleCat.of A M ⟶ ModuleCat.of A M) := Linear.homModule _ _
  let e2 : (ModuleCat.of A M ⟶ ModuleCat.of A M) ≃ₗ[k] Module.End A M :=
    (ModuleCat.homAddEquiv).toLinearEquiv (fun c f => by
      ext x
      change (algebraMap k A c) • f.hom x = c • f.hom x
      rw [algebraMap_smul])
  exact (e1.trans e2).finrank_eq

end OMA.Aux348209

namespace OMA.Aux348209
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits OMA.Aux348209G TensorProduct

noncomputable section

universe v

theorem pd3 (M : ModuleCat.{v} A) : projectiveDimension M ≤ (3 : ℕ) := by
  letI : Module ℚ M := Module.compHom M (algebraMap ℚ A)
  haveI : IsScalarTower ℚ A M := ⟨fun c a m => by
    show (c • a) • m = algebraMap ℚ A c • (a • m)
    rw [Algebra.smul_def, mul_smul]⟩
  exact pd_le_three (R := A) (X := M) (P0 := P0 M) (P1 := P1 M) (P2 := P2 M) (P3 := P3 M) (d3 (X := M)) (d2 (X := M)) (d1 (X := M)) (eps (X := M))
    (d3_inj (X := M)) (ex32 (X := M)) (ex21 (X := M)) (ex10 (X := M)) (eps_surj (X := M))

def chi : A →ₐ[ℚ] ℚ := RingQuot.liftAlgHom ℚ ⟨FreeAlgebra.lift ℚ (fun _ => (0 : ℚ)), by
  intro x y h; cases h <;> simp⟩

lemma chi_mk (x : FreeAlgebra ℚ (Option Lt)) : chi (mk x) = FreeAlgebra.lift ℚ (fun _ => (0 : ℚ)) x := by
  unfold chi mk
  exact RingQuot.liftAlgHom_mkAlgHom_apply ℚ _ _ x

lemma chi_E : chi E = 0 := by rw [E, chi_mk, FreeAlgebra.lift_ι_apply]
lemma chi_L (α : Lt) : chi (L α) = 0 := by rw [L, chi_mk, FreeAlgebra.lift_ι_apply]
lemma chi_evT : chi (ev true) = 0 := chi_E
lemma chi_evF : chi (ev false) = 1 := by
  show chi (1 - E) = 1
  rw [map_sub, chi_E, map_one, sub_zero]

section inv
variable (M : Type) [AddCommGroup M] [Module A M] [Module ℚ M] [IsScalarTower ℚ A M]
  [FiniteDimensional ℚ M]

lemma E_kill (m : M) : E • m = 0 := by
  let N : Submodule ℚ M :=
    { carrier := {m | E • m = m}
      add_mem' := by
        intro a b ha hb
        show E • (a + b) = a + b
        rw [smul_add, show E • a = a from ha, show E • b = b from hb]
      zero_mem' := smul_zero _
      smul_mem' := by
        intro c a ha
        show E • (c • a) = c • a
        rw [smul_comm, show E • a = a from ha] }
  have mem : ∀ α : Lt, α.tgt = true → ∀ n ∈ N, L α • n ∈ N := by
    intro α hα n _
    show E • L α • n = L α • n
    rw [smul_smul]
    have := L_tgt α
    rw [hα] at this
    rw [show E * L α = L α from this]
  let Φ : (N × N) →ₗ[ℚ] N :=
    { toFun := fun p => ⟨L .x1 • p.1.val + L .x2 • p.2.val,
        N.add_mem (mem _ rfl _ p.1.2) (mem _ rfl _ p.2.2)⟩
      map_add' := by
        intro p q
        apply Subtype.ext
        show L .x1 • (p.1.val + q.1.val) + L .x2 • (p.2.val + q.2.val) =
          (L .x1 • p.1.val + L .x2 • p.2.val) + (L .x1 • q.1.val + L .x2 • q.2.val)
        rw [smul_add, smul_add]; abel
      map_smul' := by
        intro c p
        apply Subtype.ext
        show L .x1 • (c • p.1.val) + L .x2 • (c • p.2.val) = c • (L .x1 • p.1.val + L .x2 • p.2.val)
        rw [smul_add, smul_comm (L .x1), smul_comm (L .x2)] }
  have hinj : Function.Injective Φ := by
    intro p q h
    have h1 := congrArg (fun n : N => L .y1 • n.val) h
    have h2 := congrArg (fun n : N => L .y2 • n.val) h
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, smul_add, smul_smul,
      L_mul_L_cancel .y1 .x1 rfl, L_mul_L_tip .y1 .x2 rfl, L_mul_L_tip .y2 .x1 rfl,
      L_mul_L_cancel .y2 .x2 rfl, zero_smul, add_zero, zero_add] at h1 h2
    have e1 : E • p.1.val = p.1.val := p.1.2
    have e2 : E • p.2.val = p.2.val := p.2.2
    have e3 : E • q.1.val = q.1.val := q.1.2
    have e4 : E • q.2.val = q.2.val := q.2.2
    rw [e1, e3] at h1
    rw [e2, e4] at h2
    exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_prod] at hle
  have h0 : Module.finrank ℚ N = 0 := by omega
  have hb : N = ⊥ := Submodule.finrank_eq_zero.mp h0
  have hm : E • m ∈ N := show E • E • m = E • m by rw [smul_smul, E_mul_E]
  rw [hb] at hm
  exact (Submodule.mem_bot ℚ).mp hm

lemma L_kill (α : Lt) (m : M) : L α • m = 0 := by
  by_cases hs : α.src = true
  · have := L_src α
    rw [hs] at this
    rw [← this, mul_smul]
    show L α • (E • m) = 0
    rw [E_kill M m, smul_zero]
  · have ht : α.tgt = true := by cases α <;> simp_all [Lt.src, Lt.tgt]
    have := L_tgt α
    rw [ht] at this
    rw [← this, mul_smul]
    show E • (L α • m) = 0
    rw [E_kill M _]

lemma chi_act (a : A) (m : M) : a • m = chi a • m := by
  obtain ⟨x, rfl⟩ := mk_surj a
  induction x using FreeAlgebra.induction generalizing m with
  | grade0 r => simp only [AlgHom.commutes, algebraMap_smul]
  | grade1 o =>
    cases o with
    | none => rw [show mk (FreeAlgebra.ι ℚ none) = E from rfl, E_kill M, chi_E, zero_smul]
    | some α => rw [show mk (FreeAlgebra.ι ℚ (some α)) = L α from rfl, L_kill M, chi_L, zero_smul]
  | mul a b ha hb =>
    rw [map_mul, mul_smul, hb]
    calc mk a • (chi (mk b) • m) = chi (mk b) • (mk a • m) := smul_comm _ _ _
      _ = chi (mk b) • (chi (mk a) • m) := by rw [ha]
      _ = chi (mk a * mk b) • m := by rw [smul_smul, map_mul, mul_comm]
  | add a b ha hb => rw [map_add, add_smul, ha, hb, map_add, add_smul]

end inv

abbrev S := Schi chi

instance fdS : FiniteDimensional ℚ S := Module.Finite.self ℚ

lemma S_evT (y : Xs (X := S) true) : y = 0 := by
  apply Subtype.ext
  have h : ev true • y.val = y.val := y.2
  rw [← h]
  change chi (ev true) * (show ℚ from y.val) = (0 : ℚ)
  rw [chi_evT, zero_mul]

lemma vanish (t s : Bool) (h : t = true ∨ s = true) (f : T S t s →ₗ[A] S) : f = 0 := by
  apply LinearMap.restrictScalars_injective ℚ
  apply TensorProduct.ext'
  intro u y
  rw [LinearMap.restrictScalars_apply, LinearMap.restrictScalars_zero, LinearMap.zero_apply]
  rcases h with rfl | rfl
  · have hu : (u ⊗ₜ y : T S true s) = u.val • (ofL true 1 ⊗ₜ y) := by
      rw [TensorProduct.smul_tmul', smul_ofL, mul_one]
      congr 1
      exact Subtype.ext (show u.val * ev true = u.val from u.2).symm
    rw [hu, LinearMap.map_smul]
    have hc : chi u.val = 0 := by
      rw [← (show u.val * ev true = u.val from u.2), map_mul, chi_evT, mul_zero]
    change chi u.val * (show ℚ from f (ofL true 1 ⊗ₜ y)) = (0 : ℚ)
    rw [hc, zero_mul]
  · rw [S_evT y, TensorProduct.tmul_zero, map_zero]

lemma h1S (f : P1 S →ₗ[A] S) : f = 0 := by
  apply DirectSum.linearMap_ext
  intro α
  rw [LinearMap.zero_comp]
  apply vanish
  cases α <;> simp [Lt.src, Lt.tgt]

lemma h2S (f : P2 S →ₗ[A] S) : f ∘ₗ d3 = 0 := by
  have hra : f ∘ₗ DirectSum.lof A Tp (fun ρ => T S ρ.fst.tgt ρ.snd.src) Tp.ra = 0 :=
    vanish _ _ (Or.inl rfl) _
  have hcr : f ∘ₗ DirectSum.lof A Tp (fun ρ => T S ρ.fst.tgt ρ.snd.src) Tp.cr = 0 :=
    vanish _ _ (Or.inr rfl) _
  rw [d3, LinearMap.comp_add, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc, hra, hcr,
    LinearMap.zero_comp, LinearMap.zero_comp, add_zero]

def one' : S := (show ℚ from 1)

def g0 : T S false false := ofL false 1 ⊗ₜ ofX false one'

lemma y_eq (y : Xs (X := S) false) : y = (show ℚ from y.val) • ofX false one' := by
  apply Subtype.ext
  change (show ℚ from y.val) = (show ℚ from y.val) * (chi (ev false) * 1)
  rw [chi_evF, mul_one, mul_one]

lemma core (f : T S false false →ₗ[A] S) : f = (show ℚ from f g0) • epsC false := by
  apply LinearMap.restrictScalars_injective ℚ
  apply TensorProduct.ext'
  intro u y
  rw [LinearMap.restrictScalars_apply, LinearMap.restrictScalars_apply, LinearMap.smul_apply,
    epsC_tmul]
  have hu : (u ⊗ₜ y : T S false false) = u.val • ((show ℚ from y.val) • g0) := by
    rw [g0, ← TensorProduct.tmul_smul, ← y_eq, TensorProduct.smul_tmul', smul_ofL, mul_one]
    congr 1
    exact Subtype.ext (show u.val * ev false = u.val from u.2).symm
  rw [hu, LinearMap.map_smul, LinearMap.map_smul_of_tower]
  change chi u.val * ((show ℚ from y.val) * (show ℚ from f g0)) =
    (show ℚ from f g0) * (chi u.val * (show ℚ from y.val))
  ring

lemma epsC_g0 : (show ℚ from epsC (X := S) false g0) = 1 := by
  rw [g0, epsC_tmul]
  change chi ((1 : A) * ev false) * (chi (ev false) * 1) = (1 : ℚ)
  rw [one_mul, chi_evF, mul_one, mul_one]

def q3 : (P3 S →ₗ[A] S) ≃ₗ[ℚ] ℚ where
  toFun f := (show ℚ from f g0)
  invFun c := c • epsC false
  map_add' f g := rfl
  map_smul' c f := rfl
  left_inv f := (core f).symm
  right_inv c := by
    change c * (show ℚ from epsC (X := S) false g0) = c
    rw [epsC_g0, mul_one]

def Phi : P2 S →ₗ[A] S := DirectSum.toModule A Tp S (fun ρ => match ρ with
  | .ca => epsC false
  | _ => 0)

lemma Phi_ca (x : T S false false) :
    Phi (DirectSum.lof A Tp (fun ρ => T S ρ.fst.tgt ρ.snd.src) Tp.ca x) = epsC false x := by
  unfold Phi
  exact DirectSum.toModule_lof _ _ _

def q2 : (P2 S →ₗ[A] S) ≃ₗ[ℚ] ℚ where
  toFun f := (show ℚ from f (DirectSum.lof A Tp (fun ρ => T S ρ.fst.tgt ρ.snd.src) Tp.ca g0))
  invFun c := c • Phi
  map_add' f g := rfl
  map_smul' c f := rfl
  left_inv f := by
    apply DirectSum.linearMap_ext
    intro ρ
    cases ρ
    · rw [LinearMap.smul_comp]
      have hP : Phi ∘ₗ DirectSum.lof A Tp (fun ρ => T S ρ.fst.tgt ρ.snd.src) Tp.ca = epsC false :=
        LinearMap.ext fun x => Phi_ca x
      rw [hP]
      exact (core (f ∘ₗ DirectSum.lof A Tp (fun ρ => T S ρ.fst.tgt ρ.snd.src) Tp.ca)).symm
    · exact (vanish _ _ (Or.inr rfl) _).trans (vanish _ _ (Or.inr rfl) _).symm
    all_goals exact (vanish _ _ (Or.inl rfl) _).trans (vanish _ _ (Or.inl rfl) _).symm
  right_inv c := by
    change c * (show ℚ from Phi (DirectSum.lof A Tp (fun ρ => T S ρ.fst.tgt ρ.snd.src) Tp.ca g0)) = c
    rw [Phi_ca, epsC_g0, mul_one]

lemma indec_of_idem {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C] (X : C)
    (hX : ¬ IsZero X) (h : ∀ e : X ⟶ X, e ≫ e = e → e = 0 ∨ e = 𝟙 X) : Indecomposable X := by
  refine ⟨hX, fun Y Z φ => ?_⟩
  have he : (φ.hom ≫ biprod.fst ≫ biprod.inl ≫ φ.inv) ≫ (φ.hom ≫ biprod.fst ≫ biprod.inl ≫ φ.inv) =
      φ.hom ≫ biprod.fst ≫ biprod.inl ≫ φ.inv := by simp
  rcases h _ he with h0 | h1
  · left
    rw [IsZero.iff_id_eq_zero]
    have : biprod.inl ≫ φ.inv ≫ (φ.hom ≫ biprod.fst ≫ biprod.inl ≫ φ.inv) ≫ φ.hom ≫ biprod.fst =
        𝟙 Y := by simp
    rw [h0] at this
    simpa using this.symm
  · right
    rw [IsZero.iff_id_eq_zero]
    have : biprod.inr ≫ φ.inv ≫ (φ.hom ≫ biprod.fst ≫ biprod.inl ≫ φ.inv) ≫ φ.hom ≫ biprod.snd =
        (0 : Z ⟶ Z) := by simp
    rw [h1] at this
    simpa using this

lemma S_idem (e : ModuleCat.of A S ⟶ ModuleCat.of A S) (he : e ≫ e = e) : e = 0 ∨ e = 𝟙 _ := by
  have hx : ∀ x : S, e.hom x = (show ℚ from x) • e.hom one' := by
    intro x
    rw [← LinearMap.map_smul_of_tower]
    congr 1
    change (show ℚ from x) = (show ℚ from x) * 1
    rw [mul_one]
  set c : ℚ := (show ℚ from e.hom one') with hcdef
  have hc : c * c = c := by
    have := congrArg (fun f => f.hom one') he
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
    rw [hx (e.hom one')] at this
    exact this
  have : c * (c - 1) = 0 := by rw [mul_sub, hc, mul_one, sub_self]
  rcases mul_eq_zero.mp this with h0 | h1
  · left
    ext x
    rw [hx x]
    change (show ℚ from x) * c = (0 : ℚ)
    rw [h0, mul_zero]
  · right
    ext x
    rw [hx x]
    change (show ℚ from x) * c = (show ℚ from x)
    rw [show c = 1 by linarith, mul_one]

lemma indecS : Indecomposable (ModuleCat.of A S) := by
  apply indec_of_idem _ _ S_idem
  rw [ModuleCat.isZero_iff_subsingleton]
  intro h
  have : (show ℚ from one') = (0 : ℚ) := @Subsingleton.elim _ h one' 0
  exact one_ne_zero this

end
end OMA.Aux348209

open OMA.Aux348209 OMA.Aux348209G in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_348209.main) := by
  intro H
  obtain ⟨hfd, h1', h2', h3', hn2, -⟩ := ext_summary (k := ℚ) (S := S) (P0 := P0 S) (P1 := P1 S) (P2 := P2 S) (P3 := P3 S) d3 d2 d1 eps d3_inj ex32 ex21
    ex10 eps_surj h1S h2S q2 q3
  have key := (H ℚ A 3 (fun M => pd3 M)).mpr (by
    intro M _ _ _ _ _ hExt hEnd hind
    have hM := chi_act M
    have hr := finrank_one_of_indec chi M hM hind
    obtain ⟨e⟩ := iso_Schi chi M hM hr
    have hE := finrank_end_one chi M hM hr
    have f0 := fin_end ℚ A M
    have f : ∀ i, Module.finrank ℚ (Ext (ModuleCat.of A M) (ModuleCat.of A M) i) =
        Module.finrank ℚ (Ext (ModuleCat.of A S) (ModuleCat.of A S) i) := fun i =>
      (extIsoEquiv (k := ℚ) e i).finrank_eq
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [f0, hE, f 1, f 2, f 3, h1', h2', h3']
    norm_num)
  exact hn2 (key S hfd (fd_end (k := ℚ) S) indecS 2 (by norm_num))
