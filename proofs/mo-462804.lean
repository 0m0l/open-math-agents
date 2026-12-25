import OMAStatements.S_mo_462804
import Mathlib

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

private lemma mapExt_bijective_of_acyclic {C : Type*} [Category* C] [Abelian C]
    {D : Type*} [Category* D] [Abelian D] (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] [F.Full] [F.Faithful]
    [EnoughInjectives C] [HasExt C] [HasExt D]
    (hacyc : ∀ (X I : C) [Injective I] (k : ℕ), 0 < k →
      Subsingleton (Ext (F.obj X) (F.obj I) k))
    (X Y : C) (n : ℕ) :
    Function.Bijective (F.mapExtAddHom X Y n) := by
  induction n generalizing Y with
  | zero =>
    simpa [Ext.mapExactFunctor₀] using ⟨F.map_injective, F.map_surjective⟩
  | succ n hn =>
    let I : InjectivePresentation Y := Classical.arbitrary _
    let S := ShortComplex.mk _ _ (cokernel.condition I.f)
    have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel I.f }
    have : Injective S.X₂ := I.injective
    have : Subsingleton (Ext X S.X₂ (n + 1)) := Ext.subsingleton_of_injective X S.X₂ n
    have : Subsingleton (Ext (F.obj X) (F.obj S.X₂) (n + 1)) :=
      hacyc X S.X₂ (n + 1) (Nat.succ_pos n)
    exact AddMonoidHom.bijective_of_surjective_of_bijective_of_right_exact _ _ _ _
      (F.mapExtAddHom X S.X₂ n) (F.mapExtAddHom X S.X₃ n) (F.mapExtAddHom X S.X₁ (n + 1))
      (by
        ext e
        change (Ext.mapExactFunctor F e).comp (Ext.mk₀ (F.map S.g)) rfl =
          (Ext.mapExactFunctor F (e.comp (Ext.mk₀ S.g) rfl))
        rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀])
      (by
        ext e
        change (Ext.mapExactFunctor F e).comp (hS.map F).extClass rfl =
          (Ext.mapExactFunctor F (e.comp hS.extClass rfl))
        rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass]
        rfl)
      ((ShortComplex.ab_exact_iff_function_exact _).mp
        (Ext.covariant_sequence_exact₃' X hS n (n + 1) rfl))
      ((ShortComplex.ab_exact_iff_function_exact _).mp
        (Ext.covariant_sequence_exact₃' (F.obj X) (hS.map F) n (n + 1) rfl))
      (hn _).surjective (hn _)
      (fun x₁ => Ext.covariant_sequence_exact₁ _ hS x₁ (Subsingleton.elim _ _) rfl)
      (fun y₁ => Ext.covariant_sequence_exact₁ _ (hS.map F) y₁
        (by exact (hacyc X S.X₂ (n + 1) (Nat.succ_pos n)).elim _ _) rfl)

theorem OMA.solution : type_of% @OMA.S_mo_462804.main := by
  refine ⟨?_, ?_⟩
  · -- Part 1: exact "true injectives" iff criterion on Ext
    intro C _ _ D _ _ F _ _ _ _ _ _ _ _
    constructor
    · intro hbij X I hI k hk
      have := hI
      cases k with
      | zero => omega
      | succ n =>
        have : Subsingleton (Ext X I (n + 1)) := Ext.subsingleton_of_injective X I n
        exact (Equiv.ofBijective _ (hbij X I (n + 1))).symm.subsingleton
    · intro hacyc X Y n
      exact mapExt_bijective_of_acyclic F hacyc X Y n
  · -- Part 2: F = restrictScalars (ZMod 2 <- Z) exhibits a fake injective
    dsimp only
    let f : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)
    let F : ModuleCat.{0} (ZMod 2) ⥤ ModuleCat.{0} ℤ := ModuleCat.restrictScalars.{0} f
    let M : ModuleCat.{0} (ZMod 2) := ModuleCat.of (ZMod 2) (ZMod 2)
    have hf_surj : Function.Surjective f := ZMod.intCast_surjective
    have hFull : F.Full :=
      { map_surjective := fun {X Y} g => by
          refine ⟨ModuleCat.ofHom
            { toFun := g.hom
              map_add' := g.hom.map_add
              map_smul' := fun r x => by
                obtain ⟨z, rfl⟩ := hf_surj r
                exact g.hom.map_smul z x }, ?_⟩
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl }
    have hFaithful : F.Faithful :=
      { map_injective := fun {X Y} g₁ g₂ h => by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
          exact congrArg (fun k => k.hom x) h }
    have hInj : Injective M := by
      -- ZMod 2 is a field, so every ZMod 2-module is injective!
      refine ⟨fun {X Y} g h hm => ?_⟩
      have hhinj : Function.Injective h.hom := (ModuleCat.mono_iff_injective h).1 hm
      have hsplit : ∃ r : Y →ₗ[ZMod 2] X, r.comp h.hom = LinearMap.id :=
        LinearMap.exists_leftInverse_of_injective h.hom (LinearMap.ker_eq_bot.mpr hhinj)
      obtain ⟨r, hr⟩ := hsplit
      refine ⟨ModuleCat.ofHom (g.hom.comp r), ?_⟩
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
      have hx : r (h.hom x) = x := congrArg (fun l => l x) hr
      change g.hom (r (h.hom x)) = g.hom x
      rw [hx]
    -- Canonical iso F.obj M ≅ ModuleCat.of ℤ (ZMod 2) without Module.compHom diamond
    let fZ1 : (F.obj M : Type) →+ (ModuleCat.of ℤ (ZMod 2) : Type) :=
      { toFun := fun x => x, map_zero' := rfl, map_add' := fun _ _ => rfl }
    let fZ2 : (ModuleCat.of ℤ (ZMod 2) : Type) →+ (F.obj M : Type) :=
      { toFun := fun x => x, map_zero' := rfl, map_add' := fun _ _ => rfl }
    let eFM : F.obj M ≅ ModuleCat.of ℤ (ZMod 2) :=
      { hom := ModuleCat.ofHom
          (X := F.obj M) (Y := ModuleCat.of ℤ (ZMod 2))
          (@LinearMap.mk ℤ ℤ _ _ (RingHom.id ℤ) (F.obj M) (ModuleCat.of ℤ (ZMod 2)) _ _ _ _
            ⟨fZ1, fZ1.map_add⟩
            (fun (z : ℤ) (x : (F.obj M : Type)) => by
              change f z * fZ1 x = z • fZ1 x
              exact (zsmul_eq_mul (fZ1 x) z).symm))
        inv := ModuleCat.ofHom
          (X := ModuleCat.of ℤ (ZMod 2)) (Y := F.obj M)
          (@LinearMap.mk ℤ ℤ _ _ (RingHom.id ℤ) (ModuleCat.of ℤ (ZMod 2)) (F.obj M) _ _ _ _
            ⟨fZ2, fZ2.map_add⟩
            (fun (z : ℤ) (x : ZMod 2) => by
              change z • x = (z : ZMod 2) * x
              exact zsmul_eq_mul x z))
        hom_inv_id := by ext x; rfl
        inv_hom_id := by ext x; rfl }
    -- Short exact sequence 0 -> ZMod 2 --(·2)--> ZMod 4 --(cast)--> ZMod 2 -> 0 in ModuleCat ℤ
    let ι0 : ModuleCat.of ℤ (ZMod 2) ⟶ ModuleCat.of ℤ (ZMod 4) := ModuleCat.ofHom
      (AddMonoidHom.toIntLinearMap
        { toFun := fun x => (2 : ZMod 4) * (x.val : ZMod 4)
          map_zero' := by decide
          map_add' := fun x y => by fin_cases x <;> fin_cases y <;> decide })
    let π0 : ModuleCat.of ℤ (ZMod 4) ⟶ ModuleCat.of ℤ (ZMod 2) := ModuleCat.ofHom
      (AddMonoidHom.toIntLinearMap
        { toFun := fun x => (x.val : ZMod 2)
          map_zero' := by decide
          map_add' := fun x y => by fin_cases x <;> fin_cases y <;> decide })
    have hcomp0 : ι0 ≫ π0 = 0 := by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
      fin_cases x <;> decide
    let S0 : ShortComplex (ModuleCat.{0} ℤ) := ShortComplex.mk ι0 π0 hcomp0
    have hS0 : S0.ShortExact :=
      { exact := by
          rw [ShortComplex.moduleCat_exact_iff]
          intro x hx
          fin_cases x
          · exact ⟨0, rfl⟩
          · exfalso; exact (by decide : (1 : ZMod 2) ≠ 0) hx
          · exact ⟨1, rfl⟩
          · exfalso; exact (by decide : (1 : ZMod 2) ≠ 0) hx
        mono_f := (ModuleCat.mono_iff_injective ι0).2 fun x y h => by
          fin_cases x <;> fin_cases y
          · rfl
          · exfalso; exact absurd h (by decide)
          · exfalso; exact absurd h (by decide)
          · rfl
        epi_g := (ModuleCat.epi_iff_surjective π0).2 fun y => by
          fin_cases y
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩ }
    have hne0 : hS0.extClass ≠ 0 := by
      intro hz
      have hex := Ext.contravariant_sequence_exact₁ hS0 (ModuleCat.of ℤ (ZMod 2))
        (Ext.mk₀ (𝟙 (ModuleCat.of ℤ (ZMod 2)))) (rfl : 1 + 0 = 1)
        (by rw [Ext.comp_mk₀_id]; exact hz)
      obtain ⟨α, hα⟩ := hex
      let r : ModuleCat.of ℤ (ZMod 4) ⟶ ModuleCat.of ℤ (ZMod 2) := Ext.homEquiv₀ α
      have hcomp_id : ι0 ≫ r = 𝟙 (ModuleCat.of ℤ (ZMod 2)) := by
        apply (Ext.mk₀_bijective _ _).1
        rw [← Ext.mk₀_comp_mk₀, Ext.mk₀_homEquiv₀_apply, hα]
      have h1 : r.hom (ι0.hom (1 : ZMod 2)) = (1 : ZMod 2) :=
        congrArg (fun k => k.hom (1 : ZMod 2)) hcomp_id
      have hι1 : ι0.hom (1 : ZMod 2) = (2 : ZMod 4) := by decide
      rw [hι1] at h1
      have h2 : r.hom (2 : ZMod 4) = r.hom (1 : ZMod 4) + r.hom (1 : ZMod 4) := by
        rw [← r.hom.map_add]; rfl
      rw [h2] at h1
      have hzero : r.hom (1 : ZMod 4) + r.hom (1 : ZMod 4) = (0 : ZMod 2) := by
        have hv : ∀ v : ZMod 2, v + v = 0 := by decide
        exact hv _
      rw [hzero] at h1
      exact absurd h1 (by decide)
    -- Transport hS0.extClass along eFM : F.obj M ≅ ModuleCat.of ℤ (ZMod 2)
    let cls : Ext.{0} (F.obj M) (F.obj M) 1 :=
      (Ext.mk₀ eFM.hom).comp (hS0.extClass.comp (Ext.mk₀ eFM.inv) (add_zero 1)) (zero_add 1)
    have hne : cls ≠ 0 := by
      intro hz
      apply hne0
      have := congrArg (fun t => (Ext.mk₀ eFM.inv).comp (t.comp (Ext.mk₀ eFM.hom) (add_zero 1)) (zero_add 1)) hz
      simp only [cls, Ext.zero_comp, Ext.comp_zero] at this
      have heq : (Ext.mk₀ eFM.inv).comp
          (((Ext.mk₀ eFM.hom).comp (hS0.extClass.comp (Ext.mk₀ eFM.inv) (add_zero 1)) (zero_add 1)).comp
            (Ext.mk₀ eFM.hom) (add_zero 1)) (zero_add 1) = hS0.extClass := by
        rw [Ext.comp_assoc (Ext.mk₀ eFM.hom) _ (Ext.mk₀ eFM.hom) (zero_add 1) (add_zero 1) (by omega),
          Ext.comp_assoc hS0.extClass (Ext.mk₀ eFM.inv) (Ext.mk₀ eFM.hom) (add_zero 1) (zero_add 0) (by omega),
          Ext.mk₀_comp_mk₀, Iso.inv_hom_id, Ext.comp_mk₀_id,
          ← Ext.comp_assoc (Ext.mk₀ eFM.inv) (Ext.mk₀ eFM.hom) hS0.extClass (zero_add 0) (zero_add 1) (by omega),
          Ext.mk₀_comp_mk₀, Iso.inv_hom_id, Ext.mk₀_id_comp]
      exact heq.symm.trans this
    have hnot_sub : ¬ Subsingleton (Ext.{0} (F.obj M) (F.obj M) 1) :=
      fun h => hne (h.elim _ _)
    have hnot_surj : ¬ Function.Surjective (F.mapExtAddHom M M 1) := by
      intro hsurj
      obtain ⟨β, hβ⟩ := hsurj cls
      have := hInj
      have : Subsingleton (Ext M M 1) := Ext.subsingleton_of_injective M M 0
      have hβ0 : β = 0 := Subsingleton.elim β 0
      rw [hβ0, map_zero] at hβ
      exact hne hβ.symm
    exact ⟨hFull, hFaithful, inferInstance, inferInstance, hInj, hnot_sub, hnot_surj⟩
