import OMAStatements.S_mo_387352

open OMA.S_mo_387352
open CategoryTheory CategoryTheory.Limits

namespace OMA.P_mo_387352

lemma divides (J : ModuleCat.{0} ℤ) [Injective J] (x : J) (n : ℤ) (hn : n ≠ 0) :
    ∃ y : J, n • y = x := by
  let a : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ :=
    ModuleCat.ofHom (LinearMap.lsmul ℤ ℤ n)
  let b : ModuleCat.of ℤ ℤ ⟶ J :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ J x)
  haveI : Mono a := (ModuleCat.mono_iff_injective a).2 (by
    intro u v huv
    change n * u = n * v at huv
    exact mul_left_cancel₀ hn huv)
  let c := Injective.factorThru b a
  refine ⟨c 1, ?_⟩
  have h : c (a 1) = b 1 := by
    rw [← ModuleCat.comp_apply, Injective.comp_factorThru]
  have ha : a 1 = n := by change n * 1 = n; simp
  have hb : b 1 = x := LinearMap.toSpanSingleton_apply_one ℤ J x
  rw [ha, hb] at h
  have hc := map_zsmul c.hom n (1 : ℤ)
  change c.hom (n * 1) = n • c.hom 1 at hc
  rw [mul_one] at hc
  exact hc.symm.trans h

lemma hom_zero (J : ModuleCat.{0} ℤ) [Injective J]
    (f : J ⟶ ModuleCat.of ℤ ℤ) : f = 0 := by
  ext x
  change f x = 0
  let n : ℤ := (Int.natAbs (f x) : ℤ) + 1
  have hn : n ≠ 0 := by dsimp [n]; positivity
  obtain ⟨y, hy⟩ := divides J x n hn
  have hdiv : n ∣ f x := ⟨f y, by
    rw [← hy]
    change f.hom (n • y) = n * f.hom y
    simp [zsmul_eq_mul]⟩
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv
  dsimp [n]
  omega

end OMA.P_mo_387352

open OMA.P_mo_387352

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_387352.main := by
  constructor
  · intro n X
    let I := injectiveResolution X
    refine IsZero.of_iso ?_ (I.isoRightDerivedObj _ n)
    erw [← HomologicalComplex.exactAt_iff_isZero_homology]
    apply ShortComplex.exact_of_isZero_X₂
    change IsZero (Opposite.op (AddCommGrpCat.of
      (I.cocomplex.X n ⟶ ModuleCat.of ℤ ℤ)))
    apply IsZero.op
    letI : Subsingleton (I.cocomplex.X n ⟶ ModuleCat.of ℤ ℤ) :=
      ⟨fun f g => (hom_zero _ f).trans (hom_zero _ g).symm⟩
    exact AddCommGrpCat.isZero_of_subsingleton _
  · let A := ModuleCat.of ℤ ℤ
    let B := ModuleCat.of ℤ (ZMod 2)
    let f : A ⟶ A := ModuleCat.ofHom (LinearMap.lsmul ℤ ℤ 2)
    let g : A ⟶ B := ModuleCat.ofHom
      (Int.castRingHom (ZMod 2)).toAddMonoidHom.toIntLinearMap
    let S := ShortComplex.mk f g (by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change ((2 * x : ℤ) : ZMod 2) = 0
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * x) 2).2 ⟨x, rfl⟩)
    have hs : S.ShortExact := by
      apply ModuleCat.shortComplex_shortExact
      · intro x
        change ((x : ℤ) : ZMod 2) = 0 ↔ ∃ y : ℤ, 2 * y = x
        constructor
        · intro h
          obtain ⟨y, hy⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (x : ℤ) 2).1 h
          exact ⟨y, hy.symm⟩
        · rintro ⟨y, hy⟩
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd (x : ℤ) 2).2 ⟨y, hy.symm⟩
      · intro x y h
        change (2 : ℤ) * x = 2 * y at h
        exact mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) h
      · change Function.Surjective (fun x : ℤ => (x : ZMod 2))
        exact ZMod.intCast_surjective
    refine (nontrivial_iff_exists_ne 0).2 ⟨hs.extClass, ?_⟩
    intro h
    have he : hs.extClass.comp (Abelian.Ext.mk₀ (𝟙 A)) (add_zero 1) = 0 := by
      rw [h, Abelian.Ext.zero_comp]
    obtain ⟨e, he⟩ := Abelian.Ext.contravariant_sequence_exact₁ hs A
      (Abelian.Ext.mk₀ (𝟙 A)) (add_zero 1) he
    obtain ⟨r, rfl⟩ := Abelian.Ext.addEquiv₀.symm.surjective e
    simp only [Abelian.Ext.addEquiv₀_symm_apply, Abelian.Ext.mk₀_comp_mk₀] at he
    have hr : f ≫ r = 𝟙 A := Abelian.Ext.addEquiv₀.symm.injective he
    have hh := congrArg (fun k : A ⟶ A => k 1) hr
    change r.hom (2 : ℤ) = 1 at hh
    have ht : r.hom (2 : ℤ) = 2 * r.hom 1 := by
      simpa [zsmul_eq_mul] using r.hom.map_smul (2 : ℤ) (1 : ℤ)
    have hbad : (2 : ℤ) * (r.hom 1 : ℤ) = 1 := ht.symm.trans hh
    omega
