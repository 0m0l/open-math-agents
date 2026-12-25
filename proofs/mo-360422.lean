import OMAStatements.S_mo_360422

namespace Mo360422Proof

open OMA.S_mo_360422

/-! ### Section 1: Divisibility and Baer extension property -/

def IsDivisible (Q : Type*) [AddCommGroup Q] : Prop :=
  ∀ (n : ℤ), n ≠ 0 → ∀ q : Q, ∃ r : Q, n • r = q

lemma baer_of_divisible {Q : Type*} [AddCommGroup Q] (hQ : IsDivisible Q) :
    Module.Baer ℤ Q := by
  intro I g
  by_cases hI : I = ⊥
  · refine ⟨0, fun x hx => ?_⟩
    subst hI
    have hx0 : x = 0 := by simpa using hx
    subst hx0
    have h0 : (⟨0, hx⟩ : (⊥ : Ideal ℤ)) = 0 := rfl
    rw [h0, map_zero, map_zero]
  · obtain ⟨a, ha⟩ := IsPrincipalIdealRing.principal I
    have ha0 : a ≠ 0 := by
      intro h0
      apply hI
      rw [ha, h0, Submodule.span_singleton_eq_bot]
    have haI : a ∈ I := by
      rw [ha]
      exact Ideal.subset_span (Set.mem_singleton a)
    obtain ⟨r, hr⟩ := hQ a ha0 (g ⟨a, haI⟩)
    refine ⟨LinearMap.toSpanSingleton ℤ Q r, fun x hx => ?_⟩
    have hx' : x ∈ Ideal.span {a} := by
      change x ∈ Submodule.span ℤ {a}
      rwa [← ha]
    obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.mp hx'
    have hkx : (⟨a * k, hx⟩ : I) = k • ⟨a, haI⟩ := by
      ext
      simp [mul_comm]
    rw [hkx, map_smul]
    change (a * k) • r = k • g ⟨a, haI⟩
    rw [mul_comm, mul_smul, hr]

lemma extend_hom_of_divisible {M N Q : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup Q]
    (hQ : IsDivisible Q) (f : M →+ N) (hf : Function.Injective f) (g : M →+ Q) :
    ∃ h : N →+ Q, h.comp f = g :=
  (baer_of_divisible hQ).extension_property_addMonoidHom f hf g

lemma isDivisible_rat : IsDivisible ℚ := by
  intro n hn q
  refine ⟨q / (n : ℚ), ?_⟩
  rw [zsmul_eq_mul]
  have hn' : (n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hn
  field_simp [hn']

lemma isDivisible_ratModInt : IsDivisible RatModInt := by
  intro n hn x
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk'_surjective (Int.castAddHom ℚ).range x
  obtain ⟨r, hr⟩ := isDivisible_rat n hn q
  refine ⟨ratToModInt r, ?_⟩
  rw [← map_zsmul, hr]
  rfl

lemma ratToModInt_surjective : Function.Surjective ratToModInt :=
  QuotientAddGroup.mk'_surjective (Int.castAddHom ℚ).range

lemma ratToModInt_eq_zero_iff (q : ℚ) :
    ratToModInt q = 0 ↔ ∃ z : ℤ, (z : ℚ) = q := by
  change QuotientAddGroup.mk q = 0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff]
  rfl

lemma extend_rat {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (f : M →+ N) (hf : Function.Injective f) (g : M →+ ℚ) :
    ∃ h : N →+ ℚ, h.comp f = g :=
  extend_hom_of_divisible isDivisible_rat f hf g

lemma extend_ratModInt {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (f : M →+ N) (hf : Function.Injective f) (g : M →+ RatModInt) :
    ∃ h : N →+ RatModInt, h.comp f = g :=
  extend_hom_of_divisible isDivisible_ratModInt f hf g

/-! ### Section 2: Concrete Hom(-, ℤ) and Ext¹(-, ℤ) via C• -/

noncomputable abbrev piStar (M : Type*) [AddCommGroup M] :
    (M →+ ℚ) →+ (M →+ RatModInt) :=
  postComp ratToModInt

abbrev AGroup (M : Type*) [AddCommGroup M] : Type _ :=
  (piStar M).ker

abbrev BGroup (M : Type*) [AddCommGroup M] : Type _ :=
  (M →+ RatModInt) ⧸ (piStar M).range

noncomputable def bQuot (M : Type*) [AddCommGroup M] :
    (M →+ RatModInt) →+ BGroup M :=
  QuotientAddGroup.mk' (piStar M).range

lemma bQuot_surjective (M : Type*) [AddCommGroup M] : Function.Surjective (bQuot M) :=
  QuotientAddGroup.mk'_surjective (piStar M).range

lemma bQuot_eq_zero_iff {M : Type*} [AddCommGroup M] (g : M →+ RatModInt) :
    bQuot M g = 0 ↔ g ∈ (piStar M).range :=
  QuotientAddGroup.eq_zero_iff g

noncomputable def aEquivHomInt (M : Type*) [AddCommGroup M] :
    (M →+ ℤ) ≃+ AGroup M where
  toFun f := ⟨(Int.castAddHom ℚ).comp f, by
    ext m
    change ratToModInt (f m : ℚ) = 0
    exact (ratToModInt_eq_zero_iff _).mpr ⟨f m, rfl⟩⟩
  invFun g :=
    { toFun := fun m => ((ratToModInt_eq_zero_iff (g.1 m)).mp
        (DFunLike.congr_fun g.2 m)).choose
      map_zero' := by
        have h : (((ratToModInt_eq_zero_iff (g.1 0)).mp
            (DFunLike.congr_fun g.2 0)).choose : ℚ) = 0 := by
          rw [((ratToModInt_eq_zero_iff (g.1 0)).mp (DFunLike.congr_fun g.2 0)).choose_spec]
          exact map_zero g.1
        exact Int.cast_eq_zero.mp h
      map_add' := fun m₁ m₂ => by
        apply Int.cast_injective (α := ℚ)
        simp only [Int.cast_add]
        have h12 := ((ratToModInt_eq_zero_iff (g.1 (m₁ + m₂))).mp
          (DFunLike.congr_fun g.2 (m₁ + m₂))).choose_spec
        have h1 := ((ratToModInt_eq_zero_iff (g.1 m₁)).mp
          (DFunLike.congr_fun g.2 m₁)).choose_spec
        have h2 := ((ratToModInt_eq_zero_iff (g.1 m₂)).mp
          (DFunLike.congr_fun g.2 m₂)).choose_spec
        rw [h12, h1, h2, map_add] }
  left_inv f := by
    ext m
    apply Int.cast_injective (α := ℚ)
    have hspec := ((ratToModInt_eq_zero_iff (f m : ℚ)).mp
      (DFunLike.congr_fun (show piStar M ((Int.castAddHom ℚ).comp f) = 0 by
        ext x; exact (ratToModInt_eq_zero_iff _).mpr ⟨f x, rfl⟩) m)).choose_spec
    exact hspec
  right_inv g := by
    ext m
    exact ((ratToModInt_eq_zero_iff (g.1 m)).mp (DFunLike.congr_fun g.2 m)).choose_spec
  map_add' f₁ f₂ := by
    ext m
    simp

noncomputable def bMap {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (f : X →+ Y) :
    BGroup Y →+ BGroup X :=
  QuotientAddGroup.lift (piStar Y).range ((bQuot X).comp (preComp f)) (by
    rintro _ ⟨g, rfl⟩
    exact (bQuot_eq_zero_iff _).mpr ⟨g.comp f, rfl⟩)

lemma bMap_mk {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (f : X →+ Y)
    (g : Y →+ RatModInt) :
    bMap f (bQuot Y g) = bQuot X (g.comp f) := rfl

lemma bMap_id (X : Type*) [AddCommGroup X] :
    bMap (AddMonoidHom.id X) = AddMonoidHom.id (BGroup X) := by
  ext g
  rfl

lemma bMap_comp {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (f : X →+ Y) (g : Y →+ Z) :
    bMap (g.comp f) = (bMap f).comp (bMap g) := by
  ext h
  rfl

lemma bMap_surjective_of_injective {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (f : X →+ Y) (hf : Function.Injective f) :
    Function.Surjective (bMap f) := by
  intro b
  obtain ⟨g, rfl⟩ := bQuot_surjective X b
  obtain ⟨h, hh⟩ := extend_ratModInt f hf g
  exact ⟨bQuot Y h, by rw [bMap_mk, hh]⟩

noncomputable def bEquivOfAddEquiv {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (e : X ≃+ Y) : BGroup Y ≃+ BGroup X where
  toFun := bMap e.toAddMonoidHom
  invFun := bMap e.symm.toAddMonoidHom
  left_inv y := by
    change ((bMap e.symm.toAddMonoidHom).comp (bMap e.toAddMonoidHom)) y = y
    rw [← bMap_comp]
    have h : e.toAddMonoidHom.comp e.symm.toAddMonoidHom = AddMonoidHom.id Y := by
      ext z; simp
    rw [h, bMap_id]; rfl
  right_inv x := by
    change ((bMap e.toAddMonoidHom).comp (bMap e.symm.toAddMonoidHom)) x = x
    rw [← bMap_comp]
    have h : e.symm.toAddMonoidHom.comp e.toAddMonoidHom = AddMonoidHom.id X := by
      ext z; simp
    rw [h, bMap_id]; rfl
  map_add' := map_add (bMap e.toAddMonoidHom)

/-- Raw homomorphism underlying the connecting map bDelta. -/
noncomputable def bDeltaRaw {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (i : X →+ Y) (p : Y →+ Z) (hi : Function.Injective i) (hp : Function.Surjective p)
    (hex : i.range = p.ker) (f : X →+ ℤ) : Z →+ RatModInt :=
  let hY : Y →+ ℚ := (extend_rat i hi ((Int.castAddHom ℚ).comp f)).choose
  have hr : p.ker ≤ (ratToModInt.comp hY).ker := by
    intro y hy
    rw [← hex] at hy
    obtain ⟨x, rfl⟩ := hy
    have hx : hY (i x) = (f x : ℚ) :=
      DFunLike.congr_fun (extend_rat i hi ((Int.castAddHom ℚ).comp f)).choose_spec x
    change ratToModInt (hY (i x)) = 0
    rw [hx]
    exact (ratToModInt_eq_zero_iff _).mpr ⟨f x, rfl⟩
  { toFun := fun z => ratToModInt (hY (hp z).choose)
    map_zero' := hr (hp 0).choose_spec
    map_add' := fun z₁ z₂ => by
      have hd : (hp (z₁ + z₂)).choose - ((hp z₁).choose + (hp z₂).choose) ∈ p.ker := by
        change p _ = 0
        rw [map_sub, map_add, (hp (z₁ + z₂)).choose_spec,
            (hp z₁).choose_spec, (hp z₂).choose_spec, sub_self]
      have h0 : (ratToModInt.comp hY) ((hp (z₁ + z₂)).choose -
          ((hp z₁).choose + (hp z₂).choose)) = 0 := hr hd
      rw [map_sub, map_add, sub_eq_zero] at h0
      exact h0 }

/-- Connecting map and exactness for 0 → X → Y → Z → 0:
    Hom(X, ℤ) → BGroup Z → BGroup Y → BGroup X → 0. -/
noncomputable def bDelta {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (i : X →+ Y) (p : Y →+ Z) (hi : Function.Injective i) (hp : Function.Surjective p)
    (hex : i.range = p.ker) :
    (X →+ ℤ) →+ BGroup Z :=
  { toFun := fun f => bQuot Z (bDeltaRaw i p hi hp hex f)
    map_zero' := by
      apply (bQuot_eq_zero_iff _).mpr
      let hY := (extend_rat i hi ((Int.castAddHom ℚ).comp (0 : X →+ ℤ))).choose
      have hhY : hY.comp i = 0 := by
        change (extend_rat i hi ((Int.castAddHom ℚ).comp (0 : X →+ ℤ))).choose.comp i = 0
        rw [(extend_rat i hi ((Int.castAddHom ℚ).comp (0 : X →+ ℤ))).choose_spec,
            AddMonoidHom.comp_zero]
      have hker : p.ker ≤ hY.ker := by
        intro y hy
        rw [← hex] at hy
        obtain ⟨x, rfl⟩ := hy
        exact DFunLike.congr_fun hhY x
      refine ⟨{ toFun := fun z => hY (hp z).choose
                map_zero' := hker (hp 0).choose_spec
                map_add' := fun z₁ z₂ => by
                  have hd : (hp (z₁ + z₂)).choose - ((hp z₁).choose + (hp z₂).choose) ∈ p.ker := by
                    change p _ = 0
                    rw [map_sub, map_add, (hp (z₁ + z₂)).choose_spec,
                        (hp z₁).choose_spec, (hp z₂).choose_spec, sub_self]
                  have h0 : hY ((hp (z₁ + z₂)).choose - ((hp z₁).choose + (hp z₂).choose)) = 0 :=
                    hker hd
                  rw [map_sub, map_add, sub_eq_zero] at h0
                  exact h0 }, ?_⟩
      ext z; rfl
    map_add' := fun f₁ f₂ => by
      rw [← map_add, ← sub_eq_zero, ← map_sub]
      apply (bQuot_eq_zero_iff _).mpr
      let h12 := (extend_rat i hi ((Int.castAddHom ℚ).comp (f₁ + f₂))).choose
      let h1 := (extend_rat i hi ((Int.castAddHom ℚ).comp f₁)).choose
      let h2 := (extend_rat i hi ((Int.castAddHom ℚ).comp f₂)).choose
      have hker : p.ker ≤ (h12 - (h1 + h2)).ker := by
        intro y hy
        rw [← hex] at hy
        obtain ⟨x, rfl⟩ := hy
        have e12 : h12 (i x) = ((f₁ + f₂) x : ℚ) :=
          DFunLike.congr_fun (extend_rat i hi ((Int.castAddHom ℚ).comp (f₁ + f₂))).choose_spec x
        have e1 : h1 (i x) = (f₁ x : ℚ) :=
          DFunLike.congr_fun (extend_rat i hi ((Int.castAddHom ℚ).comp f₁)).choose_spec x
        have e2 : h2 (i x) = (f₂ x : ℚ) :=
          DFunLike.congr_fun (extend_rat i hi ((Int.castAddHom ℚ).comp f₂)).choose_spec x
        change h12 (i x) - (h1 (i x) + h2 (i x)) = 0
        rw [e12, e1, e2, AddMonoidHom.add_apply, Int.cast_add, sub_self]
      refine ⟨{ toFun := fun z => (h12 - (h1 + h2)) (hp z).choose
                map_zero' := hker (hp 0).choose_spec
                map_add' := fun z₁ z₂ => by
                  have hd : (hp (z₁ + z₂)).choose - ((hp z₁).choose + (hp z₂).choose) ∈ p.ker := by
                    change p _ = 0
                    rw [map_sub, map_add, (hp (z₁ + z₂)).choose_spec,
                        (hp z₁).choose_spec, (hp z₂).choose_spec, sub_self]
                  have h0 : (h12 - (h1 + h2)) ((hp (z₁ + z₂)).choose -
                      ((hp z₁).choose + (hp z₂).choose)) = 0 := hker hd
                  rw [map_sub, map_add, sub_eq_zero] at h0
                  exact h0 }, ?_⟩
      ext z
      change ratToModInt (h12 (hp z).choose - (h1 (hp z).choose + h2 (hp z).choose)) =
        ratToModInt (h12 (hp z).choose) -
          (ratToModInt (h1 (hp z).choose) + ratToModInt (h2 (hp z).choose))
      rw [map_sub, map_add] }

lemma bDelta_apply {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (i : X →+ Y) (p : Y →+ Z) (hi : Function.Injective i) (hp : Function.Surjective p)
    (hex : i.range = p.ker) (f : X →+ ℤ) :
    bDelta i p hi hp hex f = bQuot Z (bDeltaRaw i p hi hp hex f) := rfl

lemma bDelta_range_eq_ker {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (i : X →+ Y) (p : Y →+ Z) (hi : Function.Injective i) (hp : Function.Surjective p)
    (hex : i.range = p.ker) :
    (bDelta i p hi hp hex).range = (bMap p).ker := by
  ext b
  obtain ⟨g, rfl⟩ := bQuot_surjective Z b
  constructor
  · rintro ⟨f, hf⟩
    rw [← hf]
    change bMap p (bDelta i p hi hp hex f) = 0
    rw [bDelta_apply, bMap_mk, bQuot_eq_zero_iff]
    let hY := (extend_rat i hi ((Int.castAddHom ℚ).comp f)).choose
    refine ⟨hY, ?_⟩
    ext y
    change ratToModInt (hY y) = ratToModInt (hY (hp (p y)).choose)
    have hd : y - (hp (p y)).choose ∈ p.ker := by
      change p (y - (hp (p y)).choose) = 0
      rw [map_sub, (hp (p y)).choose_spec, sub_self]
    rw [← hex] at hd
    obtain ⟨x, hx⟩ := hd
    have hx' : hY (y - (hp (p y)).choose) = (f x : ℚ) := by
      rw [← hx]
      exact DFunLike.congr_fun (extend_rat i hi ((Int.castAddHom ℚ).comp f)).choose_spec x
    rw [← sub_eq_zero, ← map_sub, ← map_sub, hx']
    exact (ratToModInt_eq_zero_iff _).mpr ⟨f x, rfl⟩
  · intro hb
    change bMap p (bQuot Z g) = 0 at hb
    rw [bMap_mk, bQuot_eq_zero_iff] at hb
    obtain ⟨hY₀, hhY₀⟩ := hb
    have hi_int : ∀ x : X, ∃ z : ℤ, (z : ℚ) = hY₀ (i x) := by
      intro x
      apply (ratToModInt_eq_zero_iff _).mp
      have h1 : ratToModInt (hY₀ (i x)) = g (p (i x)) := DFunLike.congr_fun hhY₀ (i x)
      have h2 : p (i x) = 0 := by
        have : i x ∈ p.ker := by rw [← hex]; exact ⟨x, rfl⟩
        exact this
      rw [h1, h2, map_zero]
    let f : X →+ ℤ := (aEquivHomInt X).symm ⟨hY₀.comp i, by
      ext x
      exact (ratToModInt_eq_zero_iff _).mpr (hi_int x)⟩
    have hf_cast : ∀ x : X, (f x : ℚ) = hY₀ (i x) := by
      intro x
      have h := (aEquivHomInt X).apply_symm_apply ⟨hY₀.comp i, by
        ext x'; exact (ratToModInt_eq_zero_iff _).mpr (hi_int x')⟩
      exact DFunLike.congr_fun (congrArg Subtype.val h) x
    refine ⟨f, ?_⟩
    rw [← sub_eq_zero, bDelta_apply, ← map_sub, bQuot_eq_zero_iff]
    let hY := (extend_rat i hi ((Int.castAddHom ℚ).comp f)).choose
    have hker : p.ker ≤ (hY - hY₀).ker := by
      intro y hy
      rw [← hex] at hy
      obtain ⟨x, rfl⟩ := hy
      have hx : hY (i x) = (f x : ℚ) :=
        DFunLike.congr_fun (extend_rat i hi ((Int.castAddHom ℚ).comp f)).choose_spec x
      change hY (i x) - hY₀ (i x) = 0
      rw [hx, hf_cast x, sub_self]
    refine ⟨{ toFun := fun z => (hY - hY₀) (hp z).choose
              map_zero' := hker (hp 0).choose_spec
              map_add' := fun z₁ z₂ => by
                have hd : (hp (z₁ + z₂)).choose - ((hp z₁).choose + (hp z₂).choose) ∈ p.ker := by
                  change p _ = 0
                  rw [map_sub, map_add, (hp (z₁ + z₂)).choose_spec,
                      (hp z₁).choose_spec, (hp z₂).choose_spec, sub_self]
                have h0 : (hY - hY₀) ((hp (z₁ + z₂)).choose -
                    ((hp z₁).choose + (hp z₂).choose)) = 0 := hker hd
                rw [map_sub, map_add, sub_eq_zero] at h0
                exact h0 }, ?_⟩
    ext z
    change ratToModInt (hY (hp z).choose - hY₀ (hp z).choose) =
      ratToModInt (hY (hp z).choose) - g z
    have hg : ratToModInt (hY₀ (hp z).choose) = g z := by
      have h1 := DFunLike.congr_fun hhY₀ (hp z).choose
      change ratToModInt (hY₀ (hp z).choose) = g (p (hp z).choose) at h1
      rw [h1, (hp z).choose_spec]
    rw [map_sub, hg]

/-! ### Section 3: Cohomology of E•(M) from IsDerivedReflexive M -/

lemma d0_comp_dNeg1 (M : Type) [AddCommGroup M] (φ : doubleDualDegNeg1 M) :
    d0 M (dNeg1 M φ) = 0 := by
  ext f
  change ratToModInt (φ (ratToModInt.comp f)) - ratToModInt (φ (ratToModInt.comp f)) = 0
  exact sub_self _

lemma d0_evalDeg0 (M : Type) [AddCommGroup M] (m : M) :
    d0 M (evalDeg0 M m) = 0 := by
  ext f
  change ratToModInt (f m) - ratToModInt (f m) = 0
  exact sub_self _

lemma derivedReflexive_hom_B_zero {M : Type} [AddCommGroup M] (hM : IsDerivedReflexive M) :
    ∀ f : BGroup M →+ ℤ, f = 0 := by
  intro f
  let q := bQuot M
  let φ : doubleDualDegNeg1 M := (Int.castAddHom ℚ).comp (f.comp q)
  have hφ : dNeg1 M φ = 0 := by
    apply Prod.ext
    · ext g
      change ((f (q (piStar M g)) : ℤ) : ℚ) = 0
      have hq : q (piStar M g) = 0 := (bQuot_eq_zero_iff _).mpr ⟨g, rfl⟩
      rw [hq, map_zero, Int.cast_zero]
    · ext g
      change ratToModInt ((f (q g) : ℤ) : ℚ) = 0
      exact (ratToModInt_eq_zero_iff _).mpr ⟨f (q g), rfl⟩
  have hφ0 : φ = 0 := hM.1 (by rw [hφ, map_zero])
  ext g
  have hg : ((f (q g) : ℤ) : ℚ) = 0 := DFunLike.congr_fun hφ0 g
  exact Int.cast_eq_zero.mp hg

lemma derivedReflexive_B_A_zero {M : Type} [AddCommGroup M] (hM : IsDerivedReflexive M) :
    ∀ b : BGroup (AGroup M), b = 0 := by
  intro b
  obtain ⟨h₀, rfl⟩ := bQuot_surjective (AGroup M) b
  let j : AGroup M →+ (M →+ ℚ) := (piStar M).ker.subtype
  obtain ⟨h, hh⟩ := extend_ratModInt j Subtype.val_injective h₀
  obtain ⟨⟨α, β⟩, hαβ⟩ := hM.2.1 h
  apply (bQuot_eq_zero_iff _).mpr
  refine ⟨α.comp j, ?_⟩
  ext a
  have h1 : d0 M (α, β) (j a) = h (j a) := DFunLike.congr_fun hαβ (j a)
  have h2 : h (j a) = h₀ a := DFunLike.congr_fun hh a
  have h3 : piStar M (j a) = 0 := a.2
  change ratToModInt (α (j a)) = h₀ a
  rw [← h2, ← h1]
  change ratToModInt (α (j a)) = ratToModInt (α (j a)) - β (piStar M (j a))
  rw [h3, map_zero, sub_zero]

noncomputable def doubleDualEv (M : Type) [AddCommGroup M] :
    M →+ (AGroup M →+ ℤ) :=
  { toFun := fun m => (aEquivHomInt (AGroup M)).symm
      ⟨(evalHom M ℚ m).comp (piStar M).ker.subtype, by
        ext a
        exact DFunLike.congr_fun a.2 m⟩
    map_zero' := by
      apply (aEquivHomInt (AGroup M)).injective
      ext a
      simp [evalHom]
    map_add' := fun m₁ m₂ => by
      apply (aEquivHomInt (AGroup M)).injective
      ext a
      simp [evalHom] }

lemma doubleDualEv_apply_cast {M : Type} [AddCommGroup M] (m : M) (a : AGroup M) :
    ((doubleDualEv M m a : ℤ) : ℚ) = a.1 m := by
  have h := (aEquivHomInt (AGroup M)).apply_symm_apply
    ⟨(evalHom M ℚ m).comp (piStar M).ker.subtype, by ext a; exact DFunLike.congr_fun a.2 m⟩
  exact DFunLike.congr_fun (congrArg Subtype.val h) a

lemma doubleDualEv_surjective {M : Type} [AddCommGroup M] (hM : IsDerivedReflexive M) :
    Function.Surjective (doubleDualEv M) := by
  intro ψ
  let j : AGroup M →+ (M →+ ℚ) := (piStar M).ker.subtype
  let α₀ : AGroup M →+ ℚ := (Int.castAddHom ℚ).comp ψ
  obtain ⟨α, hα⟩ := extend_rat j Subtype.val_injective α₀
  let r : (M →+ ℚ) →+ RatModInt := ratToModInt.comp α
  have hr_ker : (piStar M).ker ≤ r.ker := by
    intro f hf
    have hαf : α (j ⟨f, hf⟩) = (ψ ⟨f, hf⟩ : ℚ) := DFunLike.congr_fun hα ⟨f, hf⟩
    change ratToModInt (α (j ⟨f, hf⟩)) = 0
    rw [hαf]
    exact (ratToModInt_eq_zero_iff _).mpr ⟨ψ ⟨f, hf⟩, rfl⟩
  let β₀ : (piStar M).range →+ RatModInt :=
    { toFun := fun y => r y.2.choose
      map_zero' := by
        have h0 : (0 : (piStar M).range).2.choose ∈ (piStar M).ker :=
          (0 : (piStar M).range).2.choose_spec
        exact hr_ker h0
      map_add' := fun y₁ y₂ => by
        have hd : (y₁ + y₂).2.choose - (y₁.2.choose + y₂.2.choose) ∈ (piStar M).ker := by
          change piStar M _ = 0
          rw [map_sub, map_add, (y₁ + y₂).2.choose_spec, y₁.2.choose_spec, y₂.2.choose_spec]
          exact sub_self _
        have hr0 : r ((y₁ + y₂).2.choose - (y₁.2.choose + y₂.2.choose)) = 0 := hr_ker hd
        rw [map_sub, map_add, sub_eq_zero] at hr0
        exact hr0 }
  obtain ⟨β, hβ⟩ := extend_ratModInt (piStar M).range.subtype Subtype.val_injective β₀
  have hd0 : d0 M (α, β) = 0 := by
    ext f
    change ratToModInt (α f) - β (piStar M f) = 0
    have hβf : β (piStar M f) = β₀ ⟨piStar M f, ⟨f, rfl⟩⟩ :=
      DFunLike.congr_fun hβ ⟨piStar M f, ⟨f, rfl⟩⟩
    rw [hβf]
    have hd : f - (⟨piStar M f, ⟨f, rfl⟩⟩ : (piStar M).range).2.choose ∈ (piStar M).ker := by
      change piStar M _ = 0
      rw [map_sub, (⟨piStar M f, ⟨f, rfl⟩⟩ : (piStar M).range).2.choose_spec]
      exact sub_self _
    have hr0 : r (f - (⟨piStar M f, ⟨f, rfl⟩⟩ : (piStar M).range).2.choose) = 0 := hr_ker hd
    rw [map_sub] at hr0
    exact hr0
  obtain ⟨m, φ, hφ⟩ := hM.2.2.2 (α, β) hd0
  refine ⟨m, ?_⟩
  ext a
  apply Int.cast_injective (α := ℚ)
  rw [doubleDualEv_apply_cast]
  have hfst : φ (piStar M a.1) = α a.1 - a.1 m :=
    DFunLike.congr_fun (congrArg Prod.fst hφ) a.1
  rw [a.2, map_zero] at hfst
  have hαa : α a.1 = (ψ a : ℚ) := DFunLike.congr_fun hα a
  linarith

noncomputable def kerEvEquivBB {M : Type} [AddCommGroup M] (hM : IsDerivedReflexive M) :
    BGroup (BGroup M) ≃+ (doubleDualEv M).ker := by
  let q := bQuot M
  have hu : ∀ ψ : BGroup M →+ RatModInt,
      ∃ m : M, (0, ψ.comp q) - evalDeg0 M m ∈ (dNeg1 M).range := by
    intro ψ
    have hd0 : d0 M (0, ψ.comp q) = 0 := by
      ext f
      change ratToModInt 0 - ψ (q (piStar M f)) = 0
      have hq : q (piStar M f) = 0 := (bQuot_eq_zero_iff _).mpr ⟨f, rfl⟩
      rw [hq, map_zero, map_zero, sub_self]
    exact hM.2.2.2 (0, ψ.comp q) hd0
  have hu_uniq : ∀ (ψ : BGroup M →+ RatModInt) (m m' : M),
      (0, ψ.comp q) - evalDeg0 M m ∈ (dNeg1 M).range →
      (0, ψ.comp q) - evalDeg0 M m' ∈ (dNeg1 M).range → m = m' := by
    intro ψ m m' hm hm'
    have hsub : evalDeg0 M (m - m') ∈ (dNeg1 M).range := by
      rw [map_sub]
      have heq : evalDeg0 M m - evalDeg0 M m' =
          ((0, ψ.comp q) - evalDeg0 M m') - ((0, ψ.comp q) - evalDeg0 M m) := by abel
      rw [heq]
      exact sub_mem hm' hm
    exact sub_eq_zero.mp (hM.2.2.1 (m - m') hsub)
  let uRaw : (BGroup M →+ RatModInt) →+ (doubleDualEv M).ker :=
    { toFun := fun ψ =>
        ⟨(hu ψ).choose, by
          change doubleDualEv M (hu ψ).choose = 0
          ext a
          apply Int.cast_injective (α := ℚ)
          rw [doubleDualEv_apply_cast]
          change a.1 (hu ψ).choose = 0
          obtain ⟨φ, hφ⟩ := (hu ψ).choose_spec
          have hfst := DFunLike.congr_fun (congrArg Prod.fst hφ) a.1
          change φ (piStar M a.1) = 0 - a.1 (hu ψ).choose at hfst
          rw [a.2, map_zero, zero_sub] at hfst
          linarith⟩
      map_zero' := by
        ext
        apply hu_uniq 0 _ 0 (hu 0).choose_spec
        rw [map_zero, sub_zero]
        exact ⟨0, by apply Prod.ext <;> ext f <;> simp [dNeg1, postComp, preComp]⟩
      map_add' := fun ψ₁ ψ₂ => by
        ext
        apply hu_uniq (ψ₁ + ψ₂) _ ((hu ψ₁).choose + (hu ψ₂).choose) (hu (ψ₁ + ψ₂)).choose_spec
        rw [map_add]
        have h1 := (hu ψ₁).choose_spec
        have h2 := (hu ψ₂).choose_spec
        have hprod : ((0, (ψ₁ + ψ₂).comp q) : doubleDualDeg0 M) =
            (0, ψ₁.comp q) + (0, ψ₂.comp q) := by
          apply Prod.ext
          · exact (add_zero 0).symm
          · ext g; rfl
        rw [hprod]
        have heq : ((0, ψ₁.comp q) + (0, ψ₂.comp q)) -
            (evalDeg0 M (hu ψ₁).choose + evalDeg0 M (hu ψ₂).choose) =
            ((0, ψ₁.comp q) - evalDeg0 M (hu ψ₁).choose) +
            ((0, ψ₂.comp q) - evalDeg0 M (hu ψ₂).choose) := by abel
        rw [heq]
        exact add_mem h1 h2 }
  have huKer : ∀ ψ : BGroup M →+ RatModInt, uRaw ψ = 0 ↔ ψ ∈ (piStar (BGroup M)).range := by
    intro ψ
    constructor
    · intro h0
      have hm0 : (hu ψ).choose = 0 := congrArg Subtype.val h0
      have hmem := (hu ψ).choose_spec
      rw [hm0, map_zero, sub_zero] at hmem
      obtain ⟨φ, hφ⟩ := hmem
      have hfst : φ.comp (piStar M) = 0 := congrArg Prod.fst hφ
      have hsnd : ratToModInt.comp φ = ψ.comp q := congrArg Prod.snd hφ
      have hker : (piStar M).range ≤ φ.ker := by
        rintro _ ⟨f, rfl⟩
        exact DFunLike.congr_fun hfst f
      let θ : BGroup M →+ ℚ := QuotientAddGroup.lift (piStar M).range φ hker
      refine ⟨θ, ?_⟩
      ext g
      exact DFunLike.congr_fun hsnd g
    · rintro ⟨θ, rfl⟩
      ext
      apply hu_uniq (piStar (BGroup M) θ) _ 0 (hu (piStar (BGroup M) θ)).choose_spec
      rw [map_zero, sub_zero]
      refine ⟨θ.comp q, ?_⟩
      apply Prod.ext
      · ext f
        change θ (q (piStar M f)) = 0
        have hq : q (piStar M f) = 0 := (bQuot_eq_zero_iff _).mpr ⟨f, rfl⟩
        rw [hq, map_zero]
      · ext g
        rfl
  have huSurj : Function.Surjective uRaw := by
    rintro ⟨m, hm⟩
    have hm0 : ∀ a : AGroup M, a.1 m = 0 := by
      intro a
      have h := DFunLike.congr_fun hm a
      rw [← doubleDualEv_apply_cast m a, h]
      rfl
    let α : (M →+ ℚ) →+ ℚ := evalHom M ℚ m
    have hαker : (piStar M).ker ≤ α.ker := by
      intro f hf
      exact hm0 ⟨f, hf⟩
    let αK : (piStar M).range →+ ℚ :=
      { toFun := fun y => α y.2.choose
        map_zero' := hαker (0 : (piStar M).range).2.choose_spec
        map_add' := fun y₁ y₂ => by
          have hd : (y₁ + y₂).2.choose - (y₁.2.choose + y₂.2.choose) ∈ (piStar M).ker := by
            change piStar M _ = 0
            rw [map_sub, map_add, (y₁ + y₂).2.choose_spec, y₁.2.choose_spec, y₂.2.choose_spec]
            exact sub_self _
          have h0 : α ((y₁ + y₂).2.choose - (y₁.2.choose + y₂.2.choose)) = 0 := hαker hd
          rw [map_sub, map_add, sub_eq_zero] at h0
          exact h0 }
    obtain ⟨φ, hφ⟩ := extend_rat (piStar M).range.subtype Subtype.val_injective (-αK)
    have hφ_pi : φ.comp (piStar M) = -α := by
      ext f
      change φ (piStar M f) = -(α f)
      have h1 : φ (piStar M f) = -αK ⟨piStar M f, ⟨f, rfl⟩⟩ :=
        DFunLike.congr_fun hφ ⟨piStar M f, ⟨f, rfl⟩⟩
      rw [h1]
      have hd : f - (⟨piStar M f, ⟨f, rfl⟩⟩ : (piStar M).range).2.choose ∈ (piStar M).ker := by
        change piStar M _ = 0
        rw [map_sub, (⟨piStar M f, ⟨f, rfl⟩⟩ : (piStar M).range).2.choose_spec]
        exact sub_self _
      have h0 : α (f - (⟨piStar M f, ⟨f, rfl⟩⟩ : (piStar M).range).2.choose) = 0 := hαker hd
      rw [map_sub, sub_eq_zero] at h0
      exact congrArg Neg.neg h0.symm
    let β : (M →+ RatModInt) →+ RatModInt := evalHom M RatModInt m + ratToModInt.comp φ
    have hβ_ker : (piStar M).range ≤ β.ker := by
      rintro _ ⟨f, rfl⟩
      change ratToModInt (f m) + ratToModInt (φ (piStar M f)) = 0
      have h1 : φ (piStar M f) = -(f m) := DFunLike.congr_fun hφ_pi f
      rw [h1, map_neg, add_neg_cancel]
    let ψ : BGroup M →+ RatModInt := QuotientAddGroup.lift (piStar M).range β hβ_ker
    refine ⟨ψ, ?_⟩
    ext
    apply hu_uniq ψ _ m (hu ψ).choose_spec
    refine ⟨φ, ?_⟩
    apply Prod.ext
    · ext f
      have h1 : φ (piStar M f) = -(f m) := DFunLike.congr_fun hφ_pi f
      change φ (piStar M f) = 0 - f m
      rw [h1, zero_sub]
    · ext g
      change ratToModInt (φ g) = (g m + ratToModInt (φ g)) - g m
      abel
  let liftU : BGroup (BGroup M) →+ (doubleDualEv M).ker :=
    QuotientAddGroup.lift (piStar (BGroup M)).range uRaw (fun ψ hψ => (huKer ψ).mpr hψ)
  refine AddEquiv.ofBijective liftU ⟨?_, ?_⟩
  · intro x y hxy
    obtain ⟨ψ₁, rfl⟩ := bQuot_surjective (BGroup M) x
    obtain ⟨ψ₂, rfl⟩ := bQuot_surjective (BGroup M) y
    rw [← sub_eq_zero]
    change bQuot (BGroup M) (ψ₁ - ψ₂) = 0
    rw [bQuot_eq_zero_iff, ← huKer, map_sub, sub_eq_zero]
    exact hxy
  · intro y
    obtain ⟨ψ, rfl⟩ := huSurj y
    exact ⟨bQuot (BGroup M) ψ, rfl⟩

/-! ### Section 4: Converse direction (Module.Finite ↔ IsPseudoCoherent → IsDerivedReflexive) -/

lemma hom_int_eq_zsmul {B : Type*} [AddCommGroup B] (f : ℤ →+ B) (n : ℤ) :
    f n = n • f 1 := by
  have hn : n = n • (1 : ℤ) := by simp
  conv_lhs => rw [hn]
  exact map_zsmul f n 1

lemma piStar_int_surjective : Function.Surjective (piStar ℤ) := by
  intro g
  obtain ⟨q, hq⟩ := ratToModInt_surjective (g 1)
  refine ⟨{ toFun := fun n => (n : ℚ) * q
            map_zero' := by simp
            map_add' := fun a b => by push_cast; ring }, ?_⟩
  ext
  change ratToModInt ((1 : ℚ) * q) = g 1
  rw [one_mul, hq]

lemma isDerivedReflexive_int : IsDerivedReflexive ℤ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro φ₁ φ₂ hφ
    have hfst : φ₁.comp (piStar ℤ) = φ₂.comp (piStar ℤ) := congrArg Prod.fst hφ
    ext g
    obtain ⟨f, rfl⟩ := piStar_int_surjective g
    exact DFunLike.congr_fun hfst f
  · intro h
    obtain ⟨q, hq⟩ := ratToModInt_surjective (h (Int.castAddHom ℚ))
    let α : (ℤ →+ ℚ) →+ ℚ :=
      { toFun := fun f => q * f 1
        map_zero' := by simp
        map_add' := fun f₁ f₂ => by simp [mul_add] }
    let r : (ℤ →+ ℚ) →+ RatModInt := ratToModInt.comp α - h
    have hr_ker : (piStar ℤ).ker ≤ r.ker := by
      intro f hf
      obtain ⟨z, hz⟩ := (ratToModInt_eq_zero_iff (f 1)).mp (DFunLike.congr_fun hf 1)
      have hf_eq : f = z • Int.castAddHom ℚ := by
        ext
        rw [← hz]
        change (z : ℚ) = z • (1 : ℚ)
        simp
      change r f = 0
      rw [hf_eq, map_zsmul]
      have hr1 : r (Int.castAddHom ℚ) = 0 := by
        change ratToModInt (q * 1) - h (Int.castAddHom ℚ) = 0
        rw [mul_one, hq, sub_self]
      rw [hr1, smul_zero]
    let β : (ℤ →+ RatModInt) →+ RatModInt :=
      { toFun := fun g => r (piStar_int_surjective g).choose
        map_zero' := hr_ker (piStar_int_surjective 0).choose_spec
        map_add' := fun g₁ g₂ => by
          have hd : (piStar_int_surjective (g₁ + g₂)).choose -
              ((piStar_int_surjective g₁).choose + (piStar_int_surjective g₂).choose) ∈
              (piStar ℤ).ker := by
            change piStar ℤ _ = 0
            rw [map_sub, map_add, (piStar_int_surjective (g₁ + g₂)).choose_spec,
                (piStar_int_surjective g₁).choose_spec,
                (piStar_int_surjective g₂).choose_spec, sub_self]
          have h0 : r ((piStar_int_surjective (g₁ + g₂)).choose -
              ((piStar_int_surjective g₁).choose + (piStar_int_surjective g₂).choose)) = 0 :=
            hr_ker hd
          rw [map_sub, map_add, sub_eq_zero] at h0
          exact h0 }
    refine ⟨(α, β), ?_⟩
    ext f
    change ratToModInt (α f) - r (piStar_int_surjective (piStar ℤ f)).choose = h f
    have hd : f - (piStar_int_surjective (piStar ℤ f)).choose ∈ (piStar ℤ).ker := by
      change piStar ℤ _ = 0
      rw [map_sub, (piStar_int_surjective (piStar ℤ f)).choose_spec, sub_self]
    have h0 : r (f - (piStar_int_surjective (piStar ℤ f)).choose) = 0 := hr_ker hd
    rw [map_sub, sub_eq_zero] at h0
    rw [← h0]
    change ratToModInt (α f) - (ratToModInt (α f) - h f) = h f
    abel
  · rintro m ⟨φ, hφ⟩
    have hfst := DFunLike.congr_fun (congrArg Prod.fst hφ) (Int.castAddHom ℚ)
    have hpi0 : piStar ℤ (Int.castAddHom ℚ) = 0 := by
      ext
      exact (ratToModInt_eq_zero_iff _).mpr ⟨1, by simp⟩
    change φ (piStar ℤ (Int.castAddHom ℚ)) = (m : ℚ) at hfst
    rw [hpi0, map_zero] at hfst
    exact Int.cast_eq_zero.mp hfst.symm
  · rintro ⟨α, β⟩ hαβ
    have hpi0 : piStar ℤ (Int.castAddHom ℚ) = 0 := by
      ext
      exact (ratToModInt_eq_zero_iff _).mpr ⟨1, by simp⟩
    have h1 := DFunLike.congr_fun hαβ (Int.castAddHom ℚ)
    change ratToModInt (α (Int.castAddHom ℚ)) - β (piStar ℤ (Int.castAddHom ℚ)) = 0 at h1
    rw [hpi0, map_zero, sub_zero] at h1
    obtain ⟨m, hm⟩ := (ratToModInt_eq_zero_iff _).mp h1
    have hα : α = evalHom ℤ ℚ m := by
      ext f
      have hf1 : (f 1).den • f = (f 1).num • Int.castAddHom ℚ := by
        ext
        change ((f 1).den : ℚ) * f 1 = ((f 1).num : ℚ) * 1
        rw [mul_one, mul_comm]
        exact Rat.mul_den_eq_num (f 1)
      have hden : ((f 1).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (f 1).den_nz
      apply mul_left_cancel₀ hden
      have happ := congrArg α hf1
      rw [map_nsmul, map_zsmul, ← hm] at happ
      have hfm : f m = (m : ℚ) * f 1 := by
        rw [hom_int_eq_zsmul f m, zsmul_eq_mul]
      change ((f 1).den : ℚ) * α f = ((f 1).den : ℚ) * f m
      rw [hfm]
      have hq : f 1 * ((f 1).den : ℚ) = ((f 1).num : ℚ) := Rat.mul_den_eq_num (f 1)
      have happ' : ((f 1).den : ℚ) * α f = ((f 1).num : ℚ) * (m : ℚ) := by
        simpa [nsmul_eq_mul, zsmul_eq_mul] using happ
      rw [happ']
      calc ((f 1).num : ℚ) * (m : ℚ) = (m : ℚ) * ((f 1).num : ℚ) := by ring
        _ = (m : ℚ) * (f 1 * ((f 1).den : ℚ)) := by rw [hq]
        _ = ((f 1).den : ℚ) * ((m : ℚ) * f 1) := by ring
    have hβ : β = evalHom ℤ RatModInt m := by
      ext g
      obtain ⟨f, rfl⟩ := piStar_int_surjective g
      have h2 := DFunLike.congr_fun hαβ f
      change ratToModInt (α f) - β (piStar ℤ f) = 0 at h2
      rw [hα] at h2
      exact (sub_eq_zero.mp h2).symm
    refine ⟨m, 0, ?_⟩
    rw [map_zero]
    symm
    rw [sub_eq_zero]
    exact Prod.ext hα hβ

/-- Pushforward of E• along an AddMonoidHom f : X →+ Y. -/
def ddPushNeg1 {X Y : Type} [AddCommGroup X] [AddCommGroup Y] (f : X →+ Y) :
    doubleDualDegNeg1 X →+ doubleDualDegNeg1 Y :=
  preComp (preComp f)

def ddPush0 {X Y : Type} [AddCommGroup X] [AddCommGroup Y] (f : X →+ Y) :
    doubleDualDeg0 X →+ doubleDualDeg0 Y :=
  AddMonoidHom.prodMap (preComp (preComp f)) (preComp (preComp f))

def ddPush1 {X Y : Type} [AddCommGroup X] [AddCommGroup Y] (f : X →+ Y) :
    doubleDualDeg1 X →+ doubleDualDeg1 Y :=
  preComp (preComp f)

lemma ddPush_dNeg1 {X Y : Type} [AddCommGroup X] [AddCommGroup Y] (f : X →+ Y)
    (φ : doubleDualDegNeg1 X) :
    ddPush0 f (dNeg1 X φ) = dNeg1 Y (ddPushNeg1 f φ) := by
  apply Prod.ext <;> ext g <;> rfl

lemma ddPush_d0 {X Y : Type} [AddCommGroup X] [AddCommGroup Y] (f : X →+ Y)
    (x : doubleDualDeg0 X) :
    ddPush1 f (d0 X x) = d0 Y (ddPush0 f x) := by
  ext g; rfl

lemma ddPush_evalDeg0 {X Y : Type} [AddCommGroup X] [AddCommGroup Y] (f : X →+ Y) (x : X) :
    ddPush0 f (evalDeg0 X x) = evalDeg0 Y (f x) := by
  apply Prod.ext <;> ext g <;> rfl

lemma isDerivedReflexive_of_addEquiv {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (e : X ≃+ Y) (hX : IsDerivedReflexive X) : IsDerivedReflexive Y := by
  have hN1 : ∀ φ, ddPushNeg1 e.symm.toAddMonoidHom (ddPushNeg1 e.toAddMonoidHom φ) = φ := by
    intro φ; ext g; simp [ddPushNeg1, preComp, AddMonoidHom.comp_assoc]
  have hN1' : ∀ φ, ddPushNeg1 e.toAddMonoidHom (ddPushNeg1 e.symm.toAddMonoidHom φ) = φ := by
    intro φ; ext g; simp [ddPushNeg1, preComp, AddMonoidHom.comp_assoc]
  have h0' : ∀ x, ddPush0 e.toAddMonoidHom (ddPush0 e.symm.toAddMonoidHom x) = x := by
    intro x; apply Prod.ext <;> ext g <;> simp [ddPush0, preComp, AddMonoidHom.comp_assoc]
  have h1' : ∀ z, ddPush1 e.toAddMonoidHom (ddPush1 e.symm.toAddMonoidHom z) = z := by
    intro z; ext g; simp [ddPush1, preComp, AddMonoidHom.comp_assoc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro φ₁ φ₂ hφ
    have h' : dNeg1 X (ddPushNeg1 e.symm.toAddMonoidHom φ₁) =
        dNeg1 X (ddPushNeg1 e.symm.toAddMonoidHom φ₂) := by
      rw [← ddPush_dNeg1, ← ddPush_dNeg1, hφ]
    have heq := hX.1 h'
    rw [← hN1' φ₁, ← hN1' φ₂, heq]
  · intro z
    obtain ⟨x, hx⟩ := hX.2.1 (ddPush1 e.symm.toAddMonoidHom z)
    refine ⟨ddPush0 e.toAddMonoidHom x, ?_⟩
    rw [← ddPush_d0, hx, h1']
  · rintro y ⟨φ, hφ⟩
    have hx : evalDeg0 X (e.symm y) ∈ (dNeg1 X).range := by
      refine ⟨ddPushNeg1 e.symm.toAddMonoidHom φ, ?_⟩
      rw [← ddPush_dNeg1, hφ, ddPush_evalDeg0]
      rfl
    have h0 := hX.2.2.1 (e.symm y) hx
    exact e.symm.injective (by simpa using h0)
  · intro y hy
    have hx : d0 X (ddPush0 e.symm.toAddMonoidHom y) = 0 := by
      rw [← ddPush_d0, hy, map_zero]
    obtain ⟨x, φ, hφ⟩ := hX.2.2.2 _ hx
    refine ⟨e x, ddPushNeg1 e.toAddMonoidHom φ, ?_⟩
    rw [← ddPush_dNeg1, hφ, map_sub, h0', ddPush_evalDeg0]
    rfl

lemma isDerivedReflexive_punit : IsDerivedReflexive PUnit := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro φ₁ φ₂ _
    ext g
    have hg : g = 0 := by ext ⟨⟩; exact map_zero g
    rw [hg, map_zero, map_zero]
  · intro h
    refine ⟨0, ?_⟩
    ext f
    have hf : f = 0 := by ext ⟨⟩; exact map_zero f
    rw [hf, map_zero, map_zero]
  · intro m _; exact Subsingleton.elim m 0
  · intro x _
    refine ⟨0, 0, ?_⟩
    apply Prod.ext
    · ext f
      have hf : f = 0 := by ext ⟨⟩; exact map_zero f
      simp [hf]
    · ext g
      have hg : g = 0 := by ext ⟨⟩; exact map_zero g
      simp [hg]

/-- Exactness of E• on a short exact sequence 0 → K → F → M → 0. -/
lemma dd_shortExact_of_shortExact {K F M : Type} [AddCommGroup K] [AddCommGroup F] [AddCommGroup M]
    (i : K →+ F) (p : F →+ M) (hi : Function.Injective i) (hp : Function.Surjective p)
    (hex : i.range = p.ker) :
    (Function.Injective (ddPushNeg1 i) ∧ Function.Surjective (ddPushNeg1 p) ∧
      (ddPushNeg1 i).range = (ddPushNeg1 p).ker) ∧
    (Function.Injective (ddPush0 i) ∧ Function.Surjective (ddPush0 p) ∧
      (ddPush0 i).range = (ddPush0 p).ker) ∧
    (Function.Injective (ddPush1 i) ∧ Function.Surjective (ddPush1 p) ∧
      (ddPush1 i).range = (ddPush1 p).ker) := by
  have hPre : ∀ {Q : Type} [AddCommGroup Q] (hQ : IsDivisible Q),
      Function.Injective (preComp (C := Q) p) ∧
      Function.Surjective (preComp (C := Q) i) ∧
      (preComp (C := Q) p).range = (preComp (C := Q) i).ker := by
    intro Q _ hQ
    refine ⟨?_, ?_, ?_⟩
    · intro g₁ g₂ hg
      ext m
      obtain ⟨f, rfl⟩ := hp m
      exact DFunLike.congr_fun hg f
    · intro g
      exact extend_hom_of_divisible hQ i hi g
    · ext g
      constructor
      · rintro ⟨h, rfl⟩
        ext k
        change h (p (i k)) = 0
        have hk : p (i k) = 0 := by
          have : i k ∈ p.ker := by rw [← hex]; exact ⟨k, rfl⟩
          exact this
        rw [hk, map_zero]
      · intro hg
        have hker : p.ker ≤ g.ker := by
          intro f hf
          rw [← hex] at hf
          obtain ⟨k, rfl⟩ := hf
          exact DFunLike.congr_fun hg k
        refine ⟨{ toFun := fun m => g (hp m).choose
                  map_zero' := hker (hp 0).choose_spec
                  map_add' := fun m₁ m₂ => by
                    have hd : (hp (m₁ + m₂)).choose -
                        ((hp m₁).choose + (hp m₂).choose) ∈ p.ker := by
                      change p _ = 0
                      rw [map_sub, map_add, (hp (m₁ + m₂)).choose_spec,
                          (hp m₁).choose_spec, (hp m₂).choose_spec, sub_self]
                    have h0 : g ((hp (m₁ + m₂)).choose -
                        ((hp m₁).choose + (hp m₂).choose)) = 0 := hker hd
                    rw [map_sub, map_add, sub_eq_zero] at h0
                    exact h0 }, ?_⟩
        ext f
        change g (hp (p f)).choose = g f
        have hd : (hp (p f)).choose - f ∈ p.ker := by
          change p _ = 0
          rw [map_sub, (hp (p f)).choose_spec, sub_self]
        have h0 : g ((hp (p f)).choose - f) = 0 := hker hd
        exact sub_eq_zero.mp (by rwa [map_sub] at h0)
  have hDouble : ∀ {Q₁ Q₂ : Type} [AddCommGroup Q₁] [AddCommGroup Q₂]
      (hQ₁ : IsDivisible Q₁) (hQ₂ : IsDivisible Q₂),
      Function.Injective (preComp (C := Q₂) (preComp (C := Q₁) i)) ∧
      Function.Surjective (preComp (C := Q₂) (preComp (C := Q₁) p)) ∧
      (preComp (C := Q₂) (preComp (C := Q₁) i)).range =
        (preComp (C := Q₂) (preComp (C := Q₁) p)).ker := by
    intro Q₁ Q₂ _ _ hQ₁ hQ₂
    obtain ⟨hp_inj, hi_surj, hex1⟩ := hPre hQ₁
    refine ⟨?_, ?_, ?_⟩
    · intro α₁ α₂ hα
      ext g
      obtain ⟨h, rfl⟩ := hi_surj g
      exact DFunLike.congr_fun hα h
    · intro α
      exact extend_hom_of_divisible hQ₂ (preComp p) hp_inj α
    · ext α
      constructor
      · rintro ⟨β, rfl⟩
        ext g
        change β ((g.comp p).comp i) = 0
        have h0 : (g.comp p).comp i = 0 := by
          have : g.comp p ∈ (preComp (C := Q₁) p).range := ⟨g, rfl⟩
          rw [hex1] at this
          exact this
        rw [h0]
        exact map_zero β
      · intro hα
        have hker : (preComp (C := Q₁) i).ker ≤ α.ker := by
          intro g hg
          rw [← hex1] at hg
          obtain ⟨h, rfl⟩ := hg
          exact DFunLike.congr_fun hα h
        refine ⟨{ toFun := fun g => α (hi_surj g).choose
                  map_zero' := hker (hi_surj 0).choose_spec
                  map_add' := fun g₁ g₂ => by
                    have hd : (hi_surj (g₁ + g₂)).choose -
                        ((hi_surj g₁).choose + (hi_surj g₂).choose) ∈
                        (preComp (C := Q₁) i).ker := by
                      change preComp i _ = 0
                      rw [map_sub, map_add, (hi_surj (g₁ + g₂)).choose_spec,
                          (hi_surj g₁).choose_spec, (hi_surj g₂).choose_spec, sub_self]
                    have h0 : α ((hi_surj (g₁ + g₂)).choose -
                        ((hi_surj g₁).choose + (hi_surj g₂).choose)) = 0 := hker hd
                    rw [map_sub, map_add, sub_eq_zero] at h0
                    exact h0 }, ?_⟩
        ext g
        change α (hi_surj (g.comp i)).choose = α g
        have hd : (hi_surj (g.comp i)).choose - g ∈ (preComp (C := Q₁) i).ker := by
          change preComp i ((hi_surj (g.comp i)).choose - g) = 0
          rw [map_sub, (hi_surj (g.comp i)).choose_spec]
          exact sub_self (g.comp i)
        have h0 : α ((hi_surj (g.comp i)).choose - g) = 0 := hker hd
        exact sub_eq_zero.mp (by rwa [map_sub] at h0)
  have h1 := hDouble isDivisible_ratModInt isDivisible_rat
  have h2 := hDouble isDivisible_rat isDivisible_rat
  have h3 := hDouble isDivisible_ratModInt isDivisible_ratModInt
  have h4 := hDouble isDivisible_rat isDivisible_ratModInt
  refine ⟨h1, ⟨?_, ?_, ?_⟩, h4⟩
  · intro x₁ x₂ hx
    exact Prod.ext (h2.1 (congrArg Prod.fst hx)) (h3.1 (congrArg Prod.snd hx))
  · rintro ⟨a, b⟩
    obtain ⟨a', ha'⟩ := h2.2.1 a
    obtain ⟨b', hb'⟩ := h3.2.1 b
    exact ⟨(a', b'), Prod.ext ha' hb'⟩
  · ext ⟨a, b⟩
    constructor
    · rintro ⟨⟨a₀, b₀⟩, h⟩
      have ha : preComp (preComp i) a₀ = a := congrArg Prod.fst h
      have hb : preComp (preComp i) b₀ = b := congrArg Prod.snd h
      have ha' : a ∈ (preComp (preComp p)).ker := by rw [← h2.2.2]; exact ⟨a₀, ha⟩
      have hb' : b ∈ (preComp (preComp p)).ker := by rw [← h3.2.2]; exact ⟨b₀, hb⟩
      exact Prod.ext ha' hb'
    · intro h
      have ha : a ∈ (preComp (preComp i)).range := by
        rw [h2.2.2]; exact congrArg Prod.fst h
      have hb : b ∈ (preComp (preComp i)).range := by
        rw [h3.2.2]; exact congrArg Prod.snd h
      obtain ⟨a₀, ha₀⟩ := ha
      obtain ⟨b₀, hb₀⟩ := hb
      exact ⟨(a₀, b₀), Prod.ext ha₀ hb₀⟩

lemma isDerivedReflexive_of_shortExact {K F M : Type}
    [AddCommGroup K] [AddCommGroup F] [AddCommGroup M]
    (i : K →+ F) (p : F →+ M) (hi : Function.Injective i) (hp : Function.Surjective p)
    (hex : i.range = p.ker) (hK : IsDerivedReflexive K) (hF : IsDerivedReflexive F) :
    IsDerivedReflexive M := by
  obtain ⟨⟨_, hpN1, hexN1⟩, ⟨hi0, hp0, hex0⟩, ⟨hi1, hp1, hex1⟩⟩ :=
    dd_shortExact_of_shortExact i p hi hp hex
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro φ₁ φ₂ hφ
    rw [← sub_eq_zero]
    set φM := φ₁ - φ₂
    have hφM : dNeg1 M φM = 0 := by rw [map_sub, hφ, sub_self]
    obtain ⟨φF, hφF⟩ := hpN1 φM
    have h0 : ddPush0 p (dNeg1 F φF) = 0 := by rw [ddPush_dNeg1, hφF, hφM]
    have hmem : dNeg1 F φF ∈ (ddPush0 i).range := by rw [hex0]; exact h0
    obtain ⟨xK, hxK⟩ := hmem
    have hdK : d0 K xK = 0 := hi1 (by
      rw [ddPush_d0, hxK, d0_comp_dNeg1, map_zero])
    obtain ⟨k, φK, hφK⟩ := hK.2.2.2 xK hdK
    have hev : evalDeg0 F (i k) ∈ (dNeg1 F).range := by
      refine ⟨φF - ddPushNeg1 i φK, ?_⟩
      rw [map_sub, ← ddPush_dNeg1, ← hxK, ← map_sub, ← ddPush_evalDeg0]
      have h1 : xK - dNeg1 K φK = evalDeg0 K k := by
        rw [hφK]; abel
      rw [← h1, map_sub]
    have hk0 : k = 0 := hi (by rw [hF.2.2.1 (i k) hev, map_zero])
    have hdF0 : dNeg1 F (φF - ddPushNeg1 i φK) = 0 := by
      rw [map_sub, ← ddPush_dNeg1, ← hxK, ← map_sub]
      have h1 : xK - dNeg1 K φK = 0 := by rw [hφK, hk0, map_zero, sub_zero, sub_self]
      rw [h1, map_zero]
    have hφF' : φF = ddPushNeg1 i φK := sub_eq_zero.mp (hF.1 (by rw [hdF0, map_zero]))
    have hmem' : φF ∈ (ddPushNeg1 p).ker := by rw [← hexN1]; exact ⟨φK, hφF'.symm⟩
    rw [← hφF]
    exact hmem'
  · intro hM
    obtain ⟨hF', rfl⟩ := hp1 hM
    obtain ⟨xF, hxF⟩ := hF.2.1 hF'
    exact ⟨ddPush0 p xF, by rw [← ddPush_d0, hxF]⟩
  · rintro m ⟨φM, hφM⟩
    obtain ⟨f, rfl⟩ := hp m
    obtain ⟨φF, rfl⟩ := hpN1 φM
    have h0 : ddPush0 p (evalDeg0 F f - dNeg1 F φF) = 0 := by
      rw [map_sub, ddPush_evalDeg0, ddPush_dNeg1, hφM, sub_self]
    have hmem : evalDeg0 F f - dNeg1 F φF ∈ (ddPush0 i).range := by rw [hex0]; exact h0
    obtain ⟨xK, hxK⟩ := hmem
    have hdK : d0 K xK = 0 := hi1 (by
      rw [ddPush_d0, hxK, map_sub, d0_evalDeg0, d0_comp_dNeg1, sub_self, map_zero])
    obtain ⟨k, φK, hφK⟩ := hK.2.2.2 xK hdK
    have hev : evalDeg0 F (f - i k) ∈ (dNeg1 F).range := by
      refine ⟨φF + ddPushNeg1 i φK, ?_⟩
      rw [map_add, ← ddPush_dNeg1, map_sub, ← ddPush_evalDeg0]
      have h1 : dNeg1 K φK = xK - evalDeg0 K k := hφK
      rw [h1, map_sub, hxK]
      abel
    have hf_eq : f = i k := sub_eq_zero.mp (hF.2.2.1 (f - i k) hev)
    rw [hf_eq]
    have : i k ∈ p.ker := by rw [← hex]; exact ⟨k, rfl⟩
    exact this
  · intro xM hxM
    obtain ⟨xF, rfl⟩ := hp0 xM
    have h0 : ddPush1 p (d0 F xF) = 0 := by rw [ddPush_d0, hxM]
    have hmem : d0 F xF ∈ (ddPush1 i).range := by rw [hex1]; exact h0
    obtain ⟨hK', hhK'⟩ := hmem
    obtain ⟨yK, hyK⟩ := hK.2.1 hK'
    let xF' := xF - ddPush0 i yK
    have hdx' : d0 F xF' = 0 := by
      change d0 F (xF - ddPush0 i yK) = 0
      rw [map_sub, ← ddPush_d0, hyK, hhK', sub_self]
    obtain ⟨f, φF, hφF⟩ := hF.2.2.2 xF' hdx'
    refine ⟨p f, ddPushNeg1 p φF, ?_⟩
    rw [← ddPush_dNeg1, hφF, map_sub, ddPush_evalDeg0]
    have hpy : ddPush0 p (ddPush0 i yK) = 0 := by
      have : ddPush0 i yK ∈ (ddPush0 p).ker := by rw [← hex0]; exact ⟨yK, rfl⟩
      exact this
    change ddPush0 p (xF - ddPush0 i yK) - evalDeg0 M (p f) = ddPush0 p xF - evalDeg0 M (p f)
    rw [map_sub, hpy, sub_zero]

lemma isDerivedReflexive_prod {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (hX : IsDerivedReflexive X) (hY : IsDerivedReflexive Y) :
    IsDerivedReflexive (X × Y) := by
  let inl := AddMonoidHom.inl X Y
  let inr := AddMonoidHom.inr X Y
  let fst := AddMonoidHom.fst X Y
  let snd := AddMonoidHom.snd X Y
  have hdecomp : ∀ {B : Type} [AddCommGroup B] (g : X × Y →+ B),
      g = (g.comp inl).comp fst + (g.comp inr).comp snd := by
    intro B _ g
    ext ⟨x, y⟩
    change g (x, y) = g (x, 0) + g (0, y)
    rw [← map_add]
    simp
  have hN1 : ∀ φ : doubleDualDegNeg1 (X × Y),
      φ = ddPushNeg1 inl (ddPushNeg1 fst φ) + ddPushNeg1 inr (ddPushNeg1 snd φ) := by
    intro φ
    ext g
    conv_lhs => rw [hdecomp g, map_add]
    rfl
  have h0 : ∀ z : doubleDualDeg0 (X × Y),
      z = ddPush0 inl (ddPush0 fst z) + ddPush0 inr (ddPush0 snd z) := by
    intro z
    apply Prod.ext
    · ext g
      conv_lhs => rw [hdecomp g, map_add]
      rfl
    · ext g
      conv_lhs => rw [hdecomp g, map_add]
      rfl
  have h1 : ∀ z : doubleDualDeg1 (X × Y),
      z = ddPush1 inl (ddPush1 fst z) + ddPush1 inr (ddPush1 snd z) := by
    intro z
    ext g
    conv_lhs => rw [hdecomp g, map_add]
    rfl
  have hfst_inl1 : ∀ z : doubleDualDeg1 X, ddPush1 fst (ddPush1 inl z) = z := by
    intro z; ext g; rfl
  have hsnd_inr1 : ∀ z : doubleDualDeg1 Y, ddPush1 snd (ddPush1 inr z) = z := by
    intro z; ext g; rfl
  have hfst_inr1 : ∀ z : doubleDualDeg1 Y, ddPush1 fst (ddPush1 inr z) = 0 := by
    intro z; ext g
    change z ((g.comp fst).comp inr) = 0
    have h0' : (g.comp fst).comp inr = 0 := by ext y; exact map_zero g
    rw [h0', map_zero]
  have hsnd_inl1 : ∀ z : doubleDualDeg1 X, ddPush1 snd (ddPush1 inl z) = 0 := by
    intro z; ext g
    change z ((g.comp snd).comp inl) = 0
    have h0' : (g.comp snd).comp inl = 0 := by ext x; exact map_zero g
    rw [h0', map_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro φ₁ φ₂ hφ
    have hx : ddPushNeg1 fst φ₁ = ddPushNeg1 fst φ₂ :=
      hX.1 (by rw [← ddPush_dNeg1, ← ddPush_dNeg1, hφ])
    have hy : ddPushNeg1 snd φ₁ = ddPushNeg1 snd φ₂ :=
      hY.1 (by rw [← ddPush_dNeg1, ← ddPush_dNeg1, hφ])
    rw [hN1 φ₁, hN1 φ₂, hx, hy]
  · intro z
    obtain ⟨x, hx⟩ := hX.2.1 (ddPush1 fst z)
    obtain ⟨y, hy⟩ := hY.2.1 (ddPush1 snd z)
    refine ⟨ddPush0 inl x + ddPush0 inr y, ?_⟩
    rw [map_add, ← ddPush_d0, ← ddPush_d0, hx, hy, ← h1 z]
  · rintro ⟨x, y⟩ ⟨φ, hφ⟩
    have hx : x = 0 := hX.2.2.1 x ⟨ddPushNeg1 fst φ, by
      rw [← ddPush_dNeg1, hφ, ddPush_evalDeg0]; rfl⟩
    have hy : y = 0 := hY.2.2.1 y ⟨ddPushNeg1 snd φ, by
      rw [← ddPush_dNeg1, hφ, ddPush_evalDeg0]; rfl⟩
    exact Prod.ext hx hy
  · intro z hz
    have hzx : d0 X (ddPush0 fst z) = 0 := by rw [← ddPush_d0, hz, map_zero]
    have hzy : d0 Y (ddPush0 snd z) = 0 := by rw [← ddPush_d0, hz, map_zero]
    obtain ⟨x, φx, hφx⟩ := hX.2.2.2 _ hzx
    obtain ⟨y, φy, hφy⟩ := hY.2.2.2 _ hzy
    refine ⟨(x, y), ddPushNeg1 inl φx + ddPushNeg1 inr φy, ?_⟩
    rw [map_add, ← ddPush_dNeg1, ← ddPush_dNeg1, hφx, hφy, map_sub, map_sub,
        ddPush_evalDeg0, ddPush_evalDeg0]
    have hev : evalDeg0 (X × Y) (x, y) = evalDeg0 (X × Y) (inl x) + evalDeg0 (X × Y) (inr y) := by
      rw [← map_add]
      congr 1
      ext <;> simp [inl, inr]
    rw [hev]
    conv_rhs => rw [h0 z]
    abel

lemma isDerivedReflexive_fin_pi (r : ℕ) : IsDerivedReflexive (Fin r → ℤ) := by
  induction r with
  | zero =>
    exact isDerivedReflexive_of_addEquiv
      { toFun := fun _ => fun i => Fin.elim0 i
        invFun := fun _ => PUnit.unit
        left_inv := fun _ => rfl
        right_inv := fun f => funext fun i => Fin.elim0 i
        map_add' := fun _ _ => funext fun i => Fin.elim0 i } isDerivedReflexive_punit
  | succ r ih =>
    let e : (ℤ × (Fin r → ℤ)) ≃+ (Fin (r + 1) → ℤ) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun f => (f 0, Fin.tail f)
        left_inv := fun ⟨a, b⟩ => by ext <;> simp
        right_inv := fun f => by
          ext i
          refine Fin.cases (by simp) (fun j => rfl) i
        map_add' := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ => by
          ext i
          refine Fin.cases (by simp) (fun j => rfl) i }
    exact isDerivedReflexive_of_addEquiv e (isDerivedReflexive_prod isDerivedReflexive_int ih)

def twoTermRes (r t : ℕ) : ℕ → Type
  | 0 => Fin r → ℤ
  | 1 => Fin t → ℤ
  | _ + 2 => PUnit

instance twoTermResGroup (r t : ℕ) : ∀ n, AddCommGroup (twoTermRes r t n)
  | 0 => Pi.addCommGroup
  | 1 => Pi.addCommGroup
  | _ + 2 => PUnit.addCommGroup

lemma isPseudoCoherent_iff_finite (M : Type) [AddCommGroup M] :
    IsPseudoCoherent M ↔ Module.Finite ℤ M := by
  constructor
  · rintro ⟨P, _, hPfin, _, _, ε, hε, _, _⟩
    exact Module.Finite.of_surjective ε hε
  · intro hM
    obtain ⟨r, s, hs⟩ := Module.Finite.exists_fin (R := ℤ) (M := M)
    let ε : (Fin r → ℤ) →ₗ[ℤ] M := Fintype.linearCombination ℤ s
    have hε : Function.Surjective ε := by
      rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hs]
    let K := LinearMap.ker ε
    obtain ⟨t, ⟨bK⟩⟩ := Submodule.nonempty_basis_of_pid (Pi.basisFun ℤ (Fin r)) K
    let eK : (Fin t → ℤ) ≃ₗ[ℤ] K := bK.equivFun.symm
    let d0Map : (Fin t → ℤ) →ₗ[ℤ] (Fin r → ℤ) := K.subtype.comp eK.toLinearMap
    let d : ∀ n, twoTermRes r t (n + 1) →ₗ[ℤ] twoTermRes r t n := fun n =>
      match n with
      | 0 => d0Map
      | 1 => 0
      | _ + 2 => 0
    have instFin : ∀ n, Module.Finite ℤ (twoTermRes r t n) := fun n =>
      match n with
      | 0 => inferInstanceAs (Module.Finite ℤ (Fin r → ℤ))
      | 1 => inferInstanceAs (Module.Finite ℤ (Fin t → ℤ))
      | _ + 2 => inferInstanceAs (Module.Finite ℤ PUnit)
    have instProj : ∀ n, Module.Projective ℤ (twoTermRes r t n) := fun n =>
      match n with
      | 0 => inferInstanceAs (Module.Projective ℤ (Fin r → ℤ))
      | 1 => inferInstanceAs (Module.Projective ℤ (Fin t → ℤ))
      | _ + 2 => inferInstanceAs (Module.Projective ℤ PUnit)
    refine ⟨twoTermRes r t, twoTermResGroup r t, instFin, instProj, d, ε, hε, ?_, ?_⟩
    · change LinearMap.range d0Map = K
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        exact (eK y).2
      · intro hx
        refine ⟨eK.symm ⟨x, hx⟩, ?_⟩
        change (eK (eK.symm ⟨x, hx⟩)).1 = x
        simp
    · intro n
      cases n with
      | zero =>
        change LinearMap.range (0 : PUnit →ₗ[ℤ] (Fin t → ℤ)) = LinearMap.ker d0Map
        rw [LinearMap.range_zero]
        ext y
        simp only [Submodule.mem_bot, LinearMap.mem_ker]
        constructor
        · intro hy; rw [hy, map_zero]
        · intro hy
          have h1 : eK y = 0 := Subtype.ext hy
          exact eK.injective (by simpa using h1)
      | succ k =>
        cases k with
        | zero =>
          change LinearMap.range (0 : PUnit →ₗ[ℤ] PUnit) =
            LinearMap.ker (0 : PUnit →ₗ[ℤ] (Fin t → ℤ))
          ext x; simp
        | succ _ =>
          change LinearMap.range (0 : PUnit →ₗ[ℤ] PUnit) = LinearMap.ker (0 : PUnit →ₗ[ℤ] PUnit)
          ext x; simp

lemma isDerivedReflexive_of_finite (M : Type) [AddCommGroup M] (hM : Module.Finite ℤ M) :
    IsDerivedReflexive M := by
  obtain ⟨r, s, hs⟩ := Module.Finite.exists_fin (R := ℤ) (M := M)
  let ε : (Fin r → ℤ) →ₗ[ℤ] M := Fintype.linearCombination ℤ s
  have hε : Function.Surjective ε := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hs]
  let K := LinearMap.ker ε
  obtain ⟨t, ⟨bK⟩⟩ := Submodule.nonempty_basis_of_pid (Pi.basisFun ℤ (Fin r)) K
  let eK : (Fin t → ℤ) ≃+ K := bK.equivFun.symm.toAddEquiv
  have hK : IsDerivedReflexive K := isDerivedReflexive_of_addEquiv eK (isDerivedReflexive_fin_pi t)
  have hF : IsDerivedReflexive (Fin r → ℤ) := isDerivedReflexive_fin_pi r
  exact isDerivedReflexive_of_shortExact K.subtype.toAddMonoidHom ε.toAddMonoidHom
    Subtype.val_injective hε (by ext x; simp [K]) hK hF

/-! ### Section 5: Factorial-system solvability (cotorsion property of BGroup) -/

def IsFactorialSolvable (C : Type*) [AddCommGroup C] : Prop :=
  ∀ a : ℕ → C, ∃ x : ℕ → C, ∀ n : ℕ, x n - (n + 2 : ℕ) • x (n + 1) = a n

lemma isFactorialSolvable_of_surjective {C D : Type*} [AddCommGroup C] [AddCommGroup D]
    (f : C →+ D) (hf : Function.Surjective f) (hC : IsFactorialSolvable C) :
    IsFactorialSolvable D := by
  intro a
  choose b hb using fun n => hf (a n)
  obtain ⟨x, hx⟩ := hC b
  refine ⟨fun n => f (x n), fun n => ?_⟩
  rw [← map_nsmul, ← map_sub, hx n, hb n]

lemma isFactorialSolvable_hom_ratModInt (X : Type*) [AddCommGroup X] :
    IsFactorialSolvable (X →+ RatModInt) := by
  intro a
  let T : (ℕ →₀ X) →+ (ℕ →₀ X) :=
    Finsupp.lsum ℤ (fun n : ℕ =>
      (Finsupp.lsingle n : X →ₗ[ℤ] ℕ →₀ X) -
      (n + 2 : ℕ) • (Finsupp.lsingle (n + 1) : X →ₗ[ℤ] ℕ →₀ X)) |>.toAddMonoidHom
  have hT_apply : ∀ (c : ℕ →₀ X) (k : ℕ),
      T c k = match k with
        | 0 => c 0
        | n + 1 => c (n + 1) - (n + 2 : ℕ) • c n := by
    intro c k
    induction c using Finsupp.induction_linear with
    | zero =>
      cases k <;> simp [T]
    | add c₁ c₂ h₁ h₂ =>
      rw [map_add, Finsupp.add_apply, h₁, h₂]
      cases k with
      | zero => rfl
      | succ n =>
        simp only [Finsupp.add_apply, smul_add]
        abel
    | single m x =>
      have hsingle : T (Finsupp.single m x) =
          Finsupp.single m x - (m + 2 : ℕ) • Finsupp.single (m + 1) x := by
        simp [T]
      rw [hsingle, Finsupp.sub_apply, Finsupp.smul_apply]
      cases k with
      | zero =>
        simp
      | succ n =>
        by_cases h1 : m = n + 1
        · subst h1
          simp
        · by_cases h2 : m = n
          · subst h2
            simp
          · have hne1 : m + 1 ≠ n + 1 := by omega
            simp [h1, h2]
  have hT_inj : Function.Injective T := by
    intro c₁ c₂ h
    rw [← sub_eq_zero]
    set c := c₁ - c₂
    have hc : T c = 0 := by rw [map_sub, h, sub_self]
    ext k
    induction k with
    | zero =>
      have h0 := DFunLike.congr_fun hc 0
      rw [hT_apply c 0] at h0
      exact h0
    | succ n ih =>
      have hn : c (n + 1) - (n + 2 : ℕ) • c n = 0 := by
        have h1 := DFunLike.congr_fun hc (n + 1)
        simpa [hT_apply c (n + 1)] using h1
      have ih' : c n = 0 := ih
      rw [ih', smul_zero, sub_zero] at hn
      exact hn
  let evalA : (ℕ →₀ X) →+ RatModInt :=
    (Finsupp.lsum ℤ (fun n : ℕ => (a n).toIntLinearMap)).toAddMonoidHom
  obtain ⟨Φ, hΦ⟩ := extend_ratModInt T hT_inj evalA
  refine ⟨fun n => Φ.comp (Finsupp.singleAddHom n), fun n => ?_⟩
  ext x
  have h1 : Φ (T (Finsupp.single n x)) = evalA (Finsupp.single n x) :=
    DFunLike.congr_fun hΦ (Finsupp.single n x)
  have hsingle : T (Finsupp.single n x) =
      Finsupp.single n x - (n + 2 : ℕ) • Finsupp.single (n + 1) x := by
    simp [T]
  rw [hsingle, map_sub, map_nsmul] at h1
  simpa [evalA] using h1

lemma isFactorialSolvable_BGroup (X : Type*) [AddCommGroup X] :
    IsFactorialSolvable (BGroup X) :=
  isFactorialSolvable_of_surjective (bQuot X) (bQuot_surjective X)
    (isFactorialSolvable_hom_ratModInt X)

lemma not_isFactorialSolvable_int : ¬ IsFactorialSolvable ℤ := by
  intro h
  obtain ⟨y, hy⟩ := h (fun _ => 1)
  have hsum : ∀ N : ℕ,
      y 0 = (∑ k ∈ Finset.range N, ((k + 1).factorial : ℤ)) +
        (((N + 1).factorial : ℕ) : ℤ) * y N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [ih, Finset.sum_range_succ, Nat.factorial_succ (N + 1)]
      have hstep : y N = 1 + ((N + 2 : ℕ) : ℤ) * y (N + 1) := by
        have hN := hy N
        simp only [nsmul_eq_mul] at hN
        linarith
      rw [hstep]
      push_cast
      ring
  set N := max 3 (y 0).natAbs + 1
  have hN3 : 3 ≤ N := by omega
  have hy0_lt : |(y 0)| < (N.factorial : ℤ) := by
    have h1 : (y 0).natAbs < N := by omega
    have h2 : N ≤ N.factorial := Nat.self_le_factorial N
    have h3 : (y 0).natAbs < N.factorial := lt_of_lt_of_le h1 h2
    have h4 : |(y 0)| = ((y 0).natAbs : ℤ) := Int.abs_eq_natAbs (y 0)
    rw [h4]
    exact_mod_cast h3
  set S : ℤ := ∑ k ∈ Finset.range N, ((k + 1).factorial : ℤ)
  have hS_ge : (N.factorial : ℤ) ≤ S := by
    have hmem : N - 1 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum (f := fun k => ((k + 1).factorial : ℤ))
      (fun k _ => by positivity) hmem
    have hsub : N - 1 + 1 = N := by omega
    rwa [hsub] at hle
  have hS_lt : S < 2 * (N.factorial : ℤ) := by
    have hsplit : S = (∑ k ∈ Finset.range (N - 1), ((k + 1).factorial : ℤ)) +
        (N.factorial : ℤ) := by
      have hN1 : N = (N - 1) + 1 := by omega
      conv_lhs => rw [show S = ∑ k ∈ Finset.range ((N - 1) + 1), ((k + 1).factorial : ℤ) by
        simp [S, ← hN1]]
      rw [Finset.sum_range_succ, ← hN1]
    rw [hsplit]
    have hbound : ∑ k ∈ Finset.range (N - 1), ((k + 1).factorial : ℤ) < (N.factorial : ℤ) := by
      calc ∑ k ∈ Finset.range (N - 1), ((k + 1).factorial : ℤ)
          ≤ ∑ _k ∈ Finset.range (N - 1), (((N - 1).factorial : ℕ) : ℤ) := by
            apply Finset.sum_le_sum
            intro k hk
            have hle : k + 1 ≤ N - 1 := by
              rw [Finset.mem_range] at hk; omega
            exact_mod_cast Nat.factorial_le hle
        _ = ((N - 1 : ℕ) : ℤ) * ((N - 1).factorial : ℤ) := by simp
        _ < (N : ℤ) * ((N - 1).factorial : ℤ) := by
            have hpos : (0 : ℤ) < ((N - 1).factorial : ℤ) := by positivity
            have hlt : ((N - 1 : ℕ) : ℤ) < (N : ℤ) := by omega
            nlinarith
        _ = (N.factorial : ℤ) := by
            have hN1 : N = (N - 1) + 1 := by omega
            have hfac : N.factorial = N * (N - 1).factorial := by
              conv_lhs => rw [hN1, Nat.factorial_succ, ← hN1]
            exact_mod_cast hfac.symm
    linarith
  have hdvd : (((N + 1).factorial : ℕ) : ℤ) ∣ (S - y 0) := by
    refine ⟨-y N, ?_⟩
    have h := hsum N
    linarith
  have hpos : 0 < S - y 0 := by
    have := neg_le_abs (y 0)
    have := le_abs_self (y 0)
    linarith
  have hlt : S - y 0 < (((N + 1).factorial : ℕ) : ℤ) := by
    have hfac : (((N + 1).factorial : ℕ) : ℤ) = ((N + 1 : ℕ) : ℤ) * (N.factorial : ℤ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    rw [hfac]
    have h4 : (4 : ℤ) ≤ ((N + 1 : ℕ) : ℤ) := by omega
    have hposF : (0 : ℤ) < (N.factorial : ℤ) := by positivity
    have hneg : -(y 0) ≤ |(y 0)| := neg_le_abs (y 0)
    nlinarith
  have hle := Int.le_of_dvd hpos hdvd
  omega

lemma hom_int_eq_zero_of_isFactorialSolvable {C : Type*} [AddCommGroup C]
    (hC : IsFactorialSolvable C) (g : C →+ ℤ) : g = 0 := by
  classical
  by_contra hg
  have hne : ∃ c : C, g c ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hg
    ext c
    exact hall c
  obtain ⟨c₀, hc₀⟩ := hne
  have hpos : ∃ n : ℕ, 0 < n ∧ (n : ℤ) ∈ g.range := by
    refine ⟨(g c₀).natAbs, Int.natAbs_pos.mpr hc₀, ?_⟩
    rcases Int.natAbs_eq (g c₀) with h | h
    · exact ⟨c₀, h⟩
    · refine ⟨-c₀, ?_⟩
      rw [map_neg]
      linarith
  let d := Nat.find hpos
  have hd : 0 < d ∧ (d : ℤ) ∈ g.range := Nat.find_spec hpos
  have hdvd : ∀ c : C, (d : ℤ) ∣ g c := by
    intro c
    set r := g c % (d : ℤ)
    have hr_nonneg : 0 ≤ r := Int.emod_nonneg (g c) (by omega)
    have hr_lt : r < (d : ℤ) := Int.emod_lt_of_pos (g c) (by omega)
    by_contra hnd
    have hr_pos : 0 < r := by
      have hr0 : r ≠ 0 := fun h0 => hnd (Int.dvd_of_emod_eq_zero h0)
      omega
    obtain ⟨c₁, hc₁⟩ := hd.2
    have hrmem : r ∈ g.range := by
      refine ⟨c - (g c / (d : ℤ)) • c₁, ?_⟩
      rw [map_sub, map_zsmul, hc₁, smul_eq_mul]
      have hdiv := Int.mul_ediv_add_emod (g c) (d : ℤ)
      linarith
    have hmin := Nat.find_min hpos (show r.toNat < d by omega)
    apply hmin
    refine ⟨by omega, ?_⟩
    have : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr_nonneg
    rwa [this]
  let g' : C →+ ℤ :=
    { toFun := fun c => g c / (d : ℤ)
      map_zero' := by simp
      map_add' := fun c₁ c₂ => by
        rw [map_add]
        exact Int.add_ediv_of_dvd_left (hdvd c₁) }
  have hg'_surj : Function.Surjective g' := by
    intro z
    obtain ⟨c₁, hc₁⟩ := hd.2
    refine ⟨z • c₁, ?_⟩
    change g (z • c₁) / (d : ℤ) = z
    rw [map_zsmul, hc₁, smul_eq_mul, Int.mul_ediv_cancel _ (by omega)]
  exact not_isFactorialSolvable_int (isFactorialSolvable_of_surjective g' hg'_surj hC)

lemma hom_BGroup_int_eq_zero (X : Type*) [AddCommGroup X] (g : BGroup X →+ ℤ) : g = 0 :=
  hom_int_eq_zero_of_isFactorialSolvable (isFactorialSolvable_BGroup X) g

/-- If 0 → C → E → V → 0 is exact with C factorial-solvable, V divisible, and E having
    no nonzero infinitely-divisible element, then V = 0 (i.e. i is surjective). -/
lemma eq_zero_of_isFactorialSolvable_extension {C E V : Type*}
    [AddCommGroup C] [AddCommGroup E] [AddCommGroup V]
    (i : C →+ E) (p : E →+ V) (hp : Function.Surjective p) (hex : i.range = p.ker)
    (hC : IsFactorialSolvable C) (hVdiv : IsDivisible V)
    (hEred : ∀ e : E, (∀ d : ℕ, 0 < d → ∃ e' : E, d • e' = e) → e = 0) :
    ∀ v : V, v = 0 := by
  intro v₀
  by_contra hv₀
  have hstep : ∀ (n : ℕ) (v : V), ∃ w : V, (n + 2 : ℕ) • w = v := by
    intro n v
    obtain ⟨w, hw⟩ := hVdiv ((n + 2 : ℕ) : ℤ) (by positivity) v
    exact ⟨w, by rwa [natCast_zsmul] at hw⟩
  let vseq : ℕ → V := Nat.rec v₀ (fun n v => (hstep n v).choose)
  have hv_step : ∀ n : ℕ, (n + 2 : ℕ) • vseq (n + 1) = vseq n :=
    fun n => (hstep n (vseq n)).choose_spec
  let eseq : ℕ → E := fun n => (hp (vseq n)).choose
  have he_p : ∀ n : ℕ, p (eseq n) = vseq n := fun n => (hp (vseq n)).choose_spec
  have ha_ex : ∀ n : ℕ, ∃ c : C, i c = eseq n - (n + 2 : ℕ) • eseq (n + 1) := by
    intro n
    have hmem : eseq n - (n + 2 : ℕ) • eseq (n + 1) ∈ p.ker := by
      change p _ = 0
      rw [map_sub, map_nsmul, he_p n, he_p (n + 1), hv_step n, sub_self]
    rw [← hex] at hmem
    exact hmem
  let aseq : ℕ → C := fun n => (ha_ex n).choose
  have ha_spec : ∀ n : ℕ, i (aseq n) = eseq n - (n + 2 : ℕ) • eseq (n + 1) :=
    fun n => (ha_ex n).choose_spec
  obtain ⟨xseq, hx⟩ := hC aseq
  let e' : ℕ → E := fun n => eseq n - i (xseq n)
  have he'_step : ∀ n : ℕ, (n + 2 : ℕ) • e' (n + 1) = e' n := by
    intro n
    change (n + 2 : ℕ) • (eseq (n + 1) - i (xseq (n + 1))) = eseq n - i (xseq n)
    have hi_eq : i (xseq n) - (n + 2 : ℕ) • i (xseq (n + 1)) =
        eseq n - (n + 2 : ℕ) • eseq (n + 1) := by
      rw [← map_nsmul, ← map_sub, hx n, ha_spec n]
    rw [smul_sub]
    have h1 := eq_sub_of_add_eq (by
      calc (n + 2 : ℕ) • eseq (n + 1) - (n + 2 : ℕ) • i (xseq (n + 1)) + i (xseq n)
          = (n + 2 : ℕ) • eseq (n + 1) + (i (xseq n) - (n + 2 : ℕ) • i (xseq (n + 1))) := by abel
        _ = (n + 2 : ℕ) • eseq (n + 1) + (eseq n - (n + 2 : ℕ) • eseq (n + 1)) := by rw [hi_eq]
        _ = eseq n := by abel)
    exact h1
  have he'_fac : ∀ n : ℕ, (n + 1).factorial • e' n = e' 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.factorial_succ, mul_comm, mul_smul, he'_step n, ih]
  have he'0_zero : e' 0 = 0 := by
    apply hEred (e' 0)
    intro d hd
    have hdvd : d ∣ d.factorial := Nat.dvd_factorial hd (le_refl d)
    obtain ⟨k, hk⟩ := hdvd
    refine ⟨k • e' (d - 1), ?_⟩
    rw [← mul_smul, ← hk]
    have hd1 : d - 1 + 1 = d := by omega
    have h := he'_fac (d - 1)
    rwa [hd1] at h
  have hp0 : p (e' 0) = v₀ := by
    change p (eseq 0 - i (xseq 0)) = v₀
    have hi0 : p (i (xseq 0)) = 0 := by
      have : i (xseq 0) ∈ p.ker := by rw [← hex]; exact ⟨xseq 0, rfl⟩
      exact this
    rw [map_sub, hi0, sub_zero, he_p 0]
    rfl
  rw [he'0_zero, map_zero] at hp0
  exact hv₀ hp0.symm

/-! ### Section 6: Mod-p exact sequences L1, L2 and finiteness of mod-p / p-torsion -/

def mulP (X : Type*) [AddCommGroup X] (p : ℕ) : X →+ X :=
  { toFun := fun x => p • x
    map_zero' := nsmul_zero p
    map_add' := smul_add p }

@[simp]
lemma mulP_apply {X : Type*} [AddCommGroup X] (p : ℕ) (x : X) :
    mulP X p x = p • x := rfl

abbrev ModP (X : Type*) [AddCommGroup X] (p : ℕ) : Type _ :=
  X ⧸ (mulP X p).range

abbrev TorP (X : Type*) [AddCommGroup X] (p : ℕ) : Type _ :=
  (mulP X p).ker

noncomputable def jP (p : ℕ) [Fact p.Prime] : ZMod p →+ RatModInt :=
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero p := ⟨hp.ne'⟩
  { toFun := fun x => ratToModInt ((x.val : ℚ) / (p : ℚ))
    map_zero' := by simp [ZMod.val_zero]
    map_add' := fun x y => by
      rw [← map_add, ← sub_eq_zero, ← map_sub, ratToModInt_eq_zero_iff]
      refine ⟨-(((x.val + y.val) / p : ℕ) : ℤ), ?_⟩
      have hdiv : p * ((x.val + y.val) / p) + (x.val + y.val) % p = x.val + y.val :=
        Nat.div_add_mod (x.val + y.val) p
      have hdivQ : (p : ℚ) * (((x.val + y.val) / p : ℕ) : ℚ) +
          (((x.val + y.val) % p : ℕ) : ℚ) = (x.val : ℚ) + (y.val : ℚ) := by
        exact_mod_cast hdiv
      have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
      rw [ZMod.val_add]
      change (-(((x.val + y.val) / p : ℕ) : ℚ)) =
        (((x.val + y.val) % p : ℕ) : ℚ) / (p : ℚ) -
        ((x.val : ℚ) / (p : ℚ) + (y.val : ℚ) / (p : ℚ))
      field_simp [hpQ]
      linarith }

lemma jP_injective (p : ℕ) [Fact p.Prime] : Function.Injective (jP p) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero p := ⟨hp.ne'⟩
  intro x y hxy
  rw [← sub_eq_zero]
  set z := x - y
  have hz : jP p z = 0 := by rw [map_sub, hxy, sub_self]
  obtain ⟨k, hk⟩ := (ratToModInt_eq_zero_iff _).mp hz
  have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hmul : (k : ℚ) * (p : ℚ) = (z.val : ℚ) := by
    have := congrArg (· * (p : ℚ)) hk
    simpa [div_mul_cancel₀ _ hpQ] using this
  have hmulZ : k * (p : ℤ) = (z.val : ℤ) := by exact_mod_cast hmul
  have hdvd : (p : ℤ) ∣ (z.val : ℤ) := ⟨k, by linarith⟩
  have hdvdN : p ∣ z.val := Int.natCast_dvd_natCast.mp hdvd
  have hlt : z.val < p := ZMod.val_lt z
  have hz0 : z.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvdN hlt
  rw [← ZMod.natCast_zmod_val z, hz0, Nat.cast_zero]

lemma jP_range_eq_ker (p : ℕ) [Fact p.Prime] :
    (jP p).range = (mulP RatModInt p).ker := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero p := ⟨hp.ne'⟩
  have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  ext u
  constructor
  · rintro ⟨x, rfl⟩
    change p • ratToModInt ((x.val : ℚ) / (p : ℚ)) = 0
    rw [← map_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hpQ]
    exact (ratToModInt_eq_zero_iff _).mpr ⟨(x.val : ℤ), by simp⟩
  · intro hu
    obtain ⟨q, rfl⟩ := ratToModInt_surjective u
    change p • ratToModInt q = 0 at hu
    rw [← map_nsmul, nsmul_eq_mul, ratToModInt_eq_zero_iff] at hu
    obtain ⟨z, hz⟩ := hu
    refine ⟨(z : ZMod p), ?_⟩
    change ratToModInt (((z : ZMod p).val : ℚ) / (p : ℚ)) = ratToModInt q
    rw [← sub_eq_zero, ← map_sub, ratToModInt_eq_zero_iff]
    have hq : q = (z : ℚ) / (p : ℚ) := by
      apply mul_left_cancel₀ hpQ
      rw [mul_div_cancel₀ _ hpQ, hz]
    rw [hq]
    have hdvd : (p : ℤ) ∣ (((z : ZMod p).val : ℤ) - z) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp
    obtain ⟨k, hk⟩ := hdvd
    refine ⟨k, ?_⟩
    have hkQ : (((z : ZMod p).val : ℚ) - (z : ℚ)) = (p : ℚ) * (k : ℚ) := by
      exact_mod_cast hk
    field_simp [hpQ]
    linarith

lemma jP_intCast (p : ℕ) [Fact p.Prime] (z : ℤ) :
    jP p (z : ZMod p) = ratToModInt ((z : ℚ) / (p : ℚ)) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero p := ⟨hp.ne'⟩
  have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  change ratToModInt (((z : ZMod p).val : ℚ) / (p : ℚ)) = ratToModInt ((z : ℚ) / (p : ℚ))
  rw [← sub_eq_zero, ← map_sub, ratToModInt_eq_zero_iff]
  have hdvd : (p : ℤ) ∣ (((z : ZMod p).val : ℤ) - z) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp
  obtain ⟨k, hk⟩ := hdvd
  refine ⟨k, ?_⟩
  have hkQ : (((z : ZMod p).val : ℚ) - (z : ℚ)) = (p : ℚ) * (k : ℚ) := by exact_mod_cast hk
  field_simp [hpQ]
  linarith

noncomputable def invJP (p : ℕ) [Fact p.Prime] (u : RatModInt) (hu : u ∈ (jP p).range) : ZMod p :=
  hu.choose

lemma jP_invJP (p : ℕ) [Fact p.Prime] (u : RatModInt) (hu : u ∈ (jP p).range) :
    jP p (invJP p u hu) = u :=
  hu.choose_spec

/-- Any short exact sequence 0 → U → V → W → 0 yields a type equivalence V ≃ U × W. -/
noncomputable def equivProdOfShortExact {U V W : Type*}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    (f : U →+ V) (g : V →+ W) (hf : Function.Injective f) (hg : Function.Surjective g)
    (hex : f.range = g.ker) : V ≃ U × W where
  toFun v :=
    have hmem : v - (hg (g v)).choose ∈ f.range := by
      rw [hex]
      change g (v - (hg (g v)).choose) = 0
      rw [map_sub, (hg (g v)).choose_spec, sub_self]
    (hmem.choose, g v)
  invFun uw := f uw.1 + (hg uw.2).choose
  left_inv v := by
    dsimp only
    have hmem : v - (hg (g v)).choose ∈ f.range := by
      rw [hex]
      change g (v - (hg (g v)).choose) = 0
      rw [map_sub, (hg (g v)).choose_spec, sub_self]
    rw [hmem.choose_spec]
    abel
  right_inv := fun ⟨u, w⟩ => by
    dsimp only
    have hgw : g (f u + (hg w).choose) = w := by
      have hfu : g (f u) = 0 := by
        have : f u ∈ g.ker := by rw [← hex]; exact ⟨u, rfl⟩
        exact this
      rw [map_add, hfu, zero_add, (hg w).choose_spec]
    apply Prod.ext
    · apply hf
      have hmem : (f u + (hg w).choose) - (hg (g (f u + (hg w).choose))).choose ∈ f.range := by
        rw [hex]
        change g _ = 0
        rw [map_sub, (hg _).choose_spec, sub_self]
      rw [hmem.choose_spec, hgw]
      abel
    · exact hgw

/-- (X →+ ZMod p) ≃+ (ModP X p →+ ZMod p) -/
noncomputable def homZModEquivModP (X : Type*) [AddCommGroup X] (p : ℕ) [Fact p.Prime] :
    (X →+ ZMod p) ≃+ (ModP X p →+ ZMod p) where
  toFun f := QuotientAddGroup.lift (mulP X p).range f (by
    rintro _ ⟨x, rfl⟩
    change f (p • x) = 0
    rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul])
  invFun g := g.comp (QuotientAddGroup.mk' (mulP X p).range)
  left_inv f := by ext x; rfl
  right_inv g := by ext x; rfl
  map_add' f₁ f₂ := by ext x; rfl

/-- Exact sequence L1: 0 → ModP (AGroup X) p → (X →+ ZMod p) → TorP (BGroup X) p → 0. -/
lemma modP_L1 (X : Type) [AddCommGroup X] (p : ℕ) [Fact p.Prime] :
    Nonempty ((X →+ ZMod p) ≃ ModP (AGroup X) p × TorP (BGroup X) p) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero p := ⟨hp.ne'⟩
  have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  let αRaw : AGroup X →+ (X →+ ZMod p) :=
    (postComp (Int.castAddHom (ZMod p))).comp (aEquivHomInt X).symm.toAddMonoidHom
  have hα_ker : ∀ a : AGroup X, αRaw a = 0 ↔ a ∈ (mulP (AGroup X) p).range := by
    intro a
    constructor
    · intro ha
      have ha' : ∀ x : X, (p : ℤ) ∣ (aEquivHomInt X).symm a x := by
        intro x
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact DFunLike.congr_fun ha x
      let f' : X →+ ℤ :=
        { toFun := fun x => (aEquivHomInt X).symm a x / (p : ℤ)
          map_zero' := by simp
          map_add' := fun x₁ x₂ => by
            rw [map_add]
            exact Int.add_ediv_of_dvd_left (ha' x₁) }
      refine ⟨aEquivHomInt X f', ?_⟩
      apply (aEquivHomInt X).symm.injective
      rw [mulP_apply, map_nsmul, AddEquiv.symm_apply_apply]
      ext x
      change (p : ℤ) * ((aEquivHomInt X).symm a x / (p : ℤ)) = (aEquivHomInt X).symm a x
      exact Int.mul_ediv_cancel' (ha' x)
    · rintro ⟨a₀, rfl⟩
      ext x
      change ((((aEquivHomInt X).symm (p • a₀) x) : ℤ) : ZMod p) = 0
      rw [map_nsmul, AddMonoidHom.smul_apply, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast,
          ZMod.natCast_self, zero_mul]
  let α : ModP (AGroup X) p →+ (X →+ ZMod p) :=
    QuotientAddGroup.lift (mulP (AGroup X) p).range αRaw (fun a ha => (hα_ker a).mpr ha)
  have hα_inj : Function.Injective α := by
    intro u₁ u₂ hu
    obtain ⟨a₁, rfl⟩ := QuotientAddGroup.mk'_surjective (mulP (AGroup X) p).range u₁
    obtain ⟨a₂, rfl⟩ := QuotientAddGroup.mk'_surjective (mulP (AGroup X) p).range u₂
    rw [← sub_eq_zero]
    change QuotientAddGroup.mk (a₁ - a₂) = 0
    rw [QuotientAddGroup.eq_zero_iff, ← hα_ker, map_sub, sub_eq_zero]
    exact hu
  let β : (X →+ ZMod p) →+ TorP (BGroup X) p :=
    { toFun := fun g => ⟨bQuot X ((jP p).comp g), by
        change p • bQuot X ((jP p).comp g) = 0
        rw [← map_nsmul]
        have h0 : p • (jP p).comp g = 0 := by
          ext x
          have hmem : jP p (g x) ∈ (mulP RatModInt p).ker := by
            rw [← jP_range_eq_ker]; exact ⟨g x, rfl⟩
          exact hmem
        rw [h0]
        rfl⟩
      map_zero' := by ext; simp [AddMonoidHom.comp_zero]
      map_add' := fun g₁ g₂ => by ext; simp [AddMonoidHom.comp_add] }
  have hβ_surj : Function.Surjective β := by
    rintro ⟨b, hb⟩
    obtain ⟨u, rfl⟩ := bQuot_surjective X b
    change p • bQuot X u = 0 at hb
    rw [← map_nsmul, bQuot_eq_zero_iff] at hb
    obtain ⟨h, hh⟩ := hb
    let f : X →+ ℚ :=
      { toFun := fun x => h x / (p : ℚ)
        map_zero' := by simp
        map_add' := fun x₁ x₂ => by rw [map_add, add_div] }
    have hv_ker : ∀ x : X, (u - piStar X f) x ∈ (jP p).range := by
      intro x
      rw [jP_range_eq_ker]
      change p • (u x - ratToModInt (h x / (p : ℚ))) = 0
      rw [smul_sub]
      have h1 : p • ratToModInt (h x / (p : ℚ)) = ratToModInt (h x) := by
        rw [← map_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hpQ]
      have h2 : ratToModInt (h x) = p • u x := DFunLike.congr_fun hh x
      rw [h1, h2, sub_self]
    let g : X →+ ZMod p :=
      { toFun := fun x => invJP p ((u - piStar X f) x) (hv_ker x)
        map_zero' := jP_injective p (by rw [jP_invJP, map_zero, map_zero])
        map_add' := fun x₁ x₂ => jP_injective p (by
          calc jP p (invJP p ((u - piStar X f) (x₁ + x₂)) (hv_ker (x₁ + x₂)))
              = (u - piStar X f) (x₁ + x₂) := jP_invJP p _ _
            _ = (u - piStar X f) x₁ + (u - piStar X f) x₂ := map_add _ x₁ x₂
            _ = jP p (invJP p ((u - piStar X f) x₁) (hv_ker x₁)) +
                jP p (invJP p ((u - piStar X f) x₂) (hv_ker x₂)) := by rw [jP_invJP, jP_invJP]
            _ = jP p (invJP p ((u - piStar X f) x₁) (hv_ker x₁) +
                invJP p ((u - piStar X f) x₂) (hv_ker x₂)) := (map_add (jP p) _ _).symm) }
    refine ⟨g, ?_⟩
    ext
    change bQuot X ((jP p).comp g) = bQuot X u
    rw [← sub_eq_zero, ← map_sub, bQuot_eq_zero_iff]
    refine ⟨-f, ?_⟩
    ext x
    change ratToModInt (-(f x)) = jP p (invJP p ((u - piStar X f) x) (hv_ker x)) - u x
    rw [jP_invJP, map_neg]
    change -(ratToModInt (f x)) = (u x - ratToModInt (f x)) - u x
    abel
  have hex : α.range = β.ker := by
    ext g
    constructor
    · rintro ⟨u, rfl⟩
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective (mulP (AGroup X) p).range u
      change β (αRaw a) = 0
      ext
      change bQuot X ((jP p).comp (αRaw a)) = 0
      rw [bQuot_eq_zero_iff]
      refine ⟨{ toFun := fun x => a.1 x / (p : ℚ)
                map_zero' := by simp
                map_add' := fun x₁ x₂ => by rw [map_add, add_div] }, ?_⟩
      ext x
      change ratToModInt (a.1 x / (p : ℚ)) = jP p (((aEquivHomInt X).symm a x : ℤ) : ZMod p)
      rw [jP_intCast]
      have ha : (((aEquivHomInt X).symm a x : ℤ) : ℚ) = a.1 x := by
        have h := (aEquivHomInt X).apply_symm_apply a
        exact DFunLike.congr_fun (congrArg Subtype.val h) x
      rw [ha]
    · intro hg
      have hg' : (jP p).comp g ∈ (piStar X).range := by
        have h1 : bQuot X ((jP p).comp g) = 0 := congrArg Subtype.val hg
        exact (bQuot_eq_zero_iff _).mp h1
      obtain ⟨f, hf⟩ := hg'
      let a : AGroup X := ⟨p • f, by
        ext x
        change ratToModInt (p • f x) = 0
        rw [map_nsmul]
        have h1 : ratToModInt (f x) = jP p (g x) := DFunLike.congr_fun hf x
        rw [h1]
        have hmem : jP p (g x) ∈ (mulP RatModInt p).ker := by
          rw [← jP_range_eq_ker]; exact ⟨g x, rfl⟩
        exact hmem⟩
      refine ⟨QuotientAddGroup.mk a, ?_⟩
      ext x
      apply jP_injective p
      change jP p (((aEquivHomInt X).symm a x : ℤ) : ZMod p) = jP p (g x)
      rw [jP_intCast]
      have ha : (((aEquivHomInt X).symm a x : ℤ) : ℚ) = (p : ℚ) * f x := by
        have h := (aEquivHomInt X).apply_symm_apply a
        have hx : (((aEquivHomInt X).symm a x : ℤ) : ℚ) = a.1 x :=
          DFunLike.congr_fun (congrArg Subtype.val h) x
        rw [hx]
        change p • f x = (p : ℚ) * f x
        exact nsmul_eq_mul p (f x)
      rw [ha, mul_div_cancel_left₀ _ hpQ]
      exact DFunLike.congr_fun hf x
  exact ⟨equivProdOfShortExact α β hα_inj hβ_surj hex⟩

/-- Isomorphism L2: ModP (BGroup X) p ≃+ (TorP X p →+ ZMod p). -/
noncomputable def modP_L2 (X : Type) [AddCommGroup X] (p : ℕ) [Fact p.Prime] :
    ModP (BGroup X) p ≃+ (TorP X p →+ ZMod p) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero p := ⟨hp.ne'⟩
  have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hmem : ∀ (u : X →+ RatModInt) (x : TorP X p), u x.1 ∈ (jP p).range := by
    intro u x
    rw [jP_range_eq_ker]
    change p • u x.1 = 0
    have hx : p • x.1 = 0 := x.2
    rw [← map_nsmul, hx, map_zero]
  let γRaw : (X →+ RatModInt) →+ (TorP X p →+ ZMod p) :=
    { toFun := fun u =>
        { toFun := fun x => invJP p (u x.1) (hmem u x)
          map_zero' := jP_injective p (by rw [jP_invJP, map_zero]; exact map_zero u)
          map_add' := fun x₁ x₂ => jP_injective p (by
            rw [map_add, jP_invJP, jP_invJP, jP_invJP]; exact map_add u x₁.1 x₂.1) }
      map_zero' := by
        ext x
        apply jP_injective p
        change jP p (invJP p ((0 : X →+ RatModInt) x.1) (hmem 0 x)) = jP p 0
        rw [jP_invJP, map_zero]; rfl
      map_add' := fun u₁ u₂ => by
        ext x
        apply jP_injective p
        change jP p (invJP p ((u₁ + u₂) x.1) (hmem (u₁ + u₂) x)) =
          jP p (invJP p (u₁ x.1) (hmem u₁ x) + invJP p (u₂ x.1) (hmem u₂ x))
        rw [map_add, jP_invJP, jP_invJP, jP_invJP]; rfl }
  have hγ_pi : (piStar X).range ≤ γRaw.ker := by
    rintro _ ⟨f, rfl⟩
    ext x
    apply jP_injective p
    change jP p (invJP p ((piStar X f) x.1) (hmem (piStar X f) x)) = jP p 0
    rw [jP_invJP, map_zero]
    change ratToModInt (f x.1) = 0
    have hfx : f x.1 = 0 := by
      have hx : p • x.1 = 0 := x.2
      have h1 : (p : ℚ) * f x.1 = 0 := by
        rw [← nsmul_eq_mul, ← map_nsmul, hx, map_zero]
      exact (mul_eq_zero.mp h1).resolve_left hpQ
    rw [hfx, map_zero]
  let γB : BGroup X →+ (TorP X p →+ ZMod p) := QuotientAddGroup.lift (piStar X).range γRaw hγ_pi
  have hγB_ker : ∀ b : BGroup X, γB b = 0 ↔ b ∈ (mulP (BGroup X) p).range := by
    intro b
    obtain ⟨u, rfl⟩ := bQuot_surjective X b
    constructor
    · intro hu
      have huker : (mulP X p).ker ≤ u.ker := by
        intro x hx
        have h1 : γRaw u ⟨x, hx⟩ = 0 := DFunLike.congr_fun hu ⟨x, hx⟩
        have h2 : jP p (γRaw u ⟨x, hx⟩) = u x := jP_invJP p (u x) (hmem u ⟨x, hx⟩)
        rw [h1, map_zero] at h2
        exact h2.symm
      let v₀ : (mulP X p).range →+ RatModInt :=
        { toFun := fun y => u y.2.choose
          map_zero' := huker (0 : (mulP X p).range).2.choose_spec
          map_add' := fun y₁ y₂ => by
            have hd : (y₁ + y₂).2.choose - (y₁.2.choose + y₂.2.choose) ∈ (mulP X p).ker := by
              rw [AddMonoidHom.mem_ker, mulP_apply, smul_sub, smul_add]
              have s12 : p • (y₁ + y₂).2.choose = (y₁ + y₂).1 := (y₁ + y₂).2.choose_spec
              have s1 : p • y₁.2.choose = y₁.1 := y₁.2.choose_spec
              have s2 : p • y₂.2.choose = y₂.1 := y₂.2.choose_spec
              rw [s12, s1, s2, AddSubgroup.coe_add, sub_self]
            have h0 : u ((y₁ + y₂).2.choose - (y₁.2.choose + y₂.2.choose)) = 0 := huker hd
            rw [map_sub, map_add, sub_eq_zero] at h0
            exact h0 }
      obtain ⟨v, hv⟩ := extend_ratModInt (mulP X p).range.subtype Subtype.val_injective v₀
      refine ⟨bQuot X v, ?_⟩
      change p • bQuot X v = bQuot X u
      rw [← map_nsmul]
      congr 1
      ext x
      change p • v x = u x
      rw [← map_nsmul]
      have h1 : v (p • x) = v₀ ⟨p • x, ⟨x, rfl⟩⟩ := DFunLike.congr_fun hv ⟨p • x, ⟨x, rfl⟩⟩
      rw [h1]
      have hd : (⟨p • x, ⟨x, rfl⟩⟩ : (mulP X p).range).2.choose - x ∈ (mulP X p).ker := by
        rw [AddMonoidHom.mem_ker, mulP_apply, smul_sub]
        have s0 : p • (⟨p • x, ⟨x, rfl⟩⟩ : (mulP X p).range).2.choose = p • x :=
          (⟨p • x, ⟨x, rfl⟩⟩ : (mulP X p).range).2.choose_spec
        rw [s0, sub_self]
      have h0 : u ((⟨p • x, ⟨x, rfl⟩⟩ : (mulP X p).range).2.choose - x) = 0 := huker hd
      rw [map_sub, sub_eq_zero] at h0
      exact h0
    · rintro ⟨b₀, hb₀⟩
      rw [← hb₀]
      change γB (p • b₀) = 0
      rw [map_nsmul]
      ext x
      change p • γB b₀ x = 0
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hγB_surj : Function.Surjective γB := by
    intro g
    obtain ⟨u, hu⟩ := extend_ratModInt (mulP X p).ker.subtype Subtype.val_injective ((jP p).comp g)
    refine ⟨bQuot X u, ?_⟩
    ext x
    apply jP_injective p
    change jP p (invJP p (u x.1) (hmem u x)) = jP p (g x)
    rw [jP_invJP]
    exact DFunLike.congr_fun hu x
  let liftG : ModP (BGroup X) p →+ (TorP X p →+ ZMod p) :=
    QuotientAddGroup.lift (mulP (BGroup X) p).range γB (fun b hb => (hγB_ker b).mpr hb)
  refine AddEquiv.ofBijective liftG ⟨?_, ?_⟩
  · intro u₁ u₂ hu
    obtain ⟨b₁, rfl⟩ := QuotientAddGroup.mk'_surjective (mulP (BGroup X) p).range u₁
    obtain ⟨b₂, rfl⟩ := QuotientAddGroup.mk'_surjective (mulP (BGroup X) p).range u₂
    rw [← sub_eq_zero]
    change QuotientAddGroup.mk (b₁ - b₂) = 0
    rw [QuotientAddGroup.eq_zero_iff, ← hγB_ker, map_sub, sub_eq_zero]
    exact hu
  · intro g
    obtain ⟨b, rfl⟩ := hγB_surj g
    exact ⟨QuotientAddGroup.mk b, rfl⟩

/-- Any infinite abelian group V killed by a prime p satisfies #V < #(V →+ ZMod p). -/
lemma card_lt_dual_zmod_of_infinite {V : Type} [AddCommGroup V] (p : ℕ) [Fact p.Prime]
    (hVp : ∀ v : V, p • v = 0) [Infinite V] :
    Cardinal.mk V < Cardinal.mk (V →+ ZMod p) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero p := ⟨hp.ne'⟩
  let : Module (ZMod p) V :=
    { smul := fun k w => k.val • w
      one_smul := fun w => by
        change (1 : ZMod p).val • w = w
        rw [ZMod.val_one, one_smul]
      mul_smul := fun a b w => by
        change (a * b).val • w = a.val • (b.val • w)
        rw [← mul_smul, ZMod.val_mul]
        have hdiv := Nat.div_add_mod (a.val * b.val) p
        conv_rhs => rw [← hdiv, add_smul, mul_comm p, mul_smul, hVp, smul_zero, zero_add]
      smul_zero := fun a => nsmul_zero a.val
      smul_add := fun a w₁ w₂ => smul_add a.val w₁ w₂
      add_smul := fun a b w => by
        change (a + b).val • w = a.val • w + b.val • w
        rw [← add_smul, ZMod.val_add]
        have hdiv := Nat.div_add_mod (a.val + b.val) p
        conv_rhs => rw [← hdiv, add_smul, mul_comm p, mul_smul, hVp, smul_zero, zero_add]
      zero_smul := fun w => by
        change (0 : ZMod p).val • w = 0
        rw [ZMod.val_zero, zero_smul] }
  let homEquivLin : (V →+ ZMod p) ≃ (V →ₗ[ZMod p] ZMod p) :=
    { toFun := fun f =>
        { toFun := f
          map_add' := f.map_add
          map_smul' := fun k u => by
            change f (k.val • u) = k * f u
            rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val] }
      invFun := fun f => f.toAddMonoidHom
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let bV := Module.Basis.ofVectorSpace (ZMod p) V
  let ιV := Module.Basis.ofVectorSpaceIndex (ZMod p) V
  have eV : V ≃ (ιV →₀ ZMod p) := bV.repr.toEquiv
  have : Infinite ιV := by
    by_contra hι
    have : Finite ιV := not_infinite_iff_finite.mp hι
    have : Finite (ιV →₀ ZMod p) := Finite.of_injective _ DFunLike.coe_injective
    exact (not_finite_iff_infinite.mpr inferInstance) (Finite.of_equiv _ eV.symm)
  have hV_card : Cardinal.mk V = Cardinal.mk ιV := by
    rw [Cardinal.mk_congr eV, Cardinal.mk_finsupp_of_infinite]
    have hZ : Cardinal.mk (ZMod p) < Cardinal.aleph0 := Cardinal.lt_aleph0_of_finite (ZMod p)
    have hι : Cardinal.aleph0 ≤ Cardinal.mk ιV := Cardinal.aleph0_le_mk ιV
    exact max_eq_left (le_trans (le_of_lt hZ) hι)
  have eW : (V →+ ZMod p) ≃ (ιV → ZMod p) :=
    homEquivLin.trans (bV.constr (ZMod p)).toEquiv.symm
  have hW_card : Cardinal.mk (V →+ ZMod p) = (Cardinal.mk (ZMod p)) ^ (Cardinal.mk ιV) := by
    rw [Cardinal.mk_congr eW, Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id]
  have hp2 : (1 : Cardinal) < Cardinal.mk (ZMod p) := by
    have hcardZ : Cardinal.mk (ZMod p) = (p : Cardinal) := by
      rw [Cardinal.mk_fintype, ZMod.card p]
    rw [hcardZ]
    have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
    exact_mod_cast hp1
  rw [hV_card, hW_card]
  exact Cardinal.cantor' (Cardinal.mk ιV) hp2

lemma finite_of_mutual_dual_zmod {U V : Type} [AddCommGroup U] [AddCommGroup V]
    (p : ℕ) [Fact p.Prime] (hUp : ∀ u : U, p • u = 0) (hVp : ∀ v : V, p • v = 0)
    (e1 : U ≃ (V →+ ZMod p)) (e2 : V ≃ (U →+ ZMod p)) :
    Finite U ∧ Finite V := by
  have hU : Finite U := by
    by_contra hfinU
    have : Infinite U := not_finite_iff_infinite.mp hfinU
    have h1 : Cardinal.mk U < Cardinal.mk V := by
      rw [Cardinal.mk_congr e2]
      exact card_lt_dual_zmod_of_infinite p hUp
    have : Infinite V := by
      rw [← Cardinal.aleph0_le_mk_iff]
      exact le_trans (Cardinal.aleph0_le_mk U) (le_of_lt h1)
    have h2 : Cardinal.mk V < Cardinal.mk U := by
      rw [Cardinal.mk_congr e1]
      exact card_lt_dual_zmod_of_infinite p hVp
    exact lt_asymm h1 h2
  have hV : Finite V := by
    have : Finite U := hU
    have : Finite (U →+ ZMod p) := Finite.of_injective _ DFunLike.coe_injective
    exact Finite.of_equiv _ e2.symm
  exact ⟨hU, hV⟩

noncomputable def equivOfSubsingleton {α β : Type*}
    [Subsingleton α] [Subsingleton β] [Nonempty α] [Nonempty β] : α ≃ β where
  toFun _ := Classical.arbitrary β
  invFun _ := Classical.arbitrary α
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _

lemma derivedReflexive_modP_finite {M : Type} [AddCommGroup M] (hM : IsDerivedReflexive M)
    (p : ℕ) [Fact p.Prime] :
    Finite (ModP (AGroup M) p) ∧
    Finite (ModP (BGroup M) p) ∧
    Finite (TorP (BGroup M) p) ∧
    Finite (ModP (BGroup (BGroup M)) p) ∧
    Finite (TorP (BGroup (BGroup M)) p) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero p := ⟨hp.ne'⟩
  -- Short exact sequence 0 → B(B M) → M → (A M →+ ℤ) → 0
  let i : BGroup (BGroup M) →+ M :=
    (doubleDualEv M).ker.subtype.comp (kerEvEquivBB hM).toAddMonoidHom
  let ev : M →+ (AGroup M →+ ℤ) := doubleDualEv M
  have hi : Function.Injective i :=
    Subtype.val_injective.comp (kerEvEquivBB hM).injective
  have hev : Function.Surjective ev := doubleDualEv_surjective hM
  have hex : i.range = ev.ker := by
    ext m
    constructor
    · rintro ⟨t, rfl⟩
      exact (kerEvEquivBB hM t).2
    · intro hm
      refine ⟨(kerEvEquivBB hM).symm ⟨m, hm⟩, ?_⟩
      change ((kerEvEquivBB hM) ((kerEvEquivBB hM).symm ⟨m, hm⟩)).1 = m
      simp
  -- (A M →+ ℤ) is torsion-free, so TorP (B(B M)) p ≃+ TorP M p
  have htf : ∀ f : AGroup M →+ ℤ, p • f = 0 → f = 0 := by
    intro f hf
    ext a
    have h1 : (p : ℤ) * f a = 0 := by
      have := DFunLike.congr_fun hf a
      simpa [nsmul_eq_mul] using this
    exact (mul_eq_zero.mp h1).resolve_left (by exact_mod_cast hp.ne')
  have hTorEquiv : TorP (BGroup (BGroup M)) p ≃ TorP M p := by
    let fT : TorP (BGroup (BGroup M)) p →+ TorP M p :=
      { toFun := fun t => ⟨i t.1, by
          have ht : p • t.1 = 0 := t.2
          rw [AddMonoidHom.mem_ker, mulP_apply, ← map_nsmul, ht, map_zero]⟩
        map_zero' := by ext; exact map_zero i
        map_add' := fun t₁ t₂ => by ext; exact map_add i t₁.1 t₂.1 }
    refine (AddEquiv.ofBijective fT ⟨?_, ?_⟩).toEquiv
    · intro t₁ t₂ h
      ext
      exact hi (show i t₁.1 = i t₂.1 from congrArg (fun z : TorP M p => z.1) h)
    · rintro ⟨m, hm⟩
      have hm' : p • m = 0 := hm
      have hevm : ev m = 0 := htf (ev m) (by rw [← map_nsmul, hm', map_zero])
      have hmem : m ∈ i.range := by rw [hex]; exact hevm
      obtain ⟨t, ht⟩ := hmem
      refine ⟨⟨t, by
        rw [AddMonoidHom.mem_ker, mulP_apply]
        exact hi (by rw [map_nsmul, ht, hm', map_zero])⟩, ?_⟩
      ext; exact ht
  -- Short exact sequence 0 → ModP (B(B M)) p → ModP M p → ModP (A M →+ ℤ) p → 0
  have hModEquiv : Nonempty (ModP M p ≃ ModP (BGroup (BGroup M)) p × ModP (AGroup M →+ ℤ) p) := by
    let iM : ModP (BGroup (BGroup M)) p →+ ModP M p :=
      QuotientAddGroup.lift (mulP _ p).range ((QuotientAddGroup.mk' _).comp i) (by
        rintro _ ⟨t, rfl⟩
        change QuotientAddGroup.mk (i (p • t)) = 0
        rw [map_nsmul, QuotientAddGroup.eq_zero_iff]
        exact ⟨i t, rfl⟩)
    let pM : ModP M p →+ ModP (AGroup M →+ ℤ) p :=
      QuotientAddGroup.lift (mulP _ p).range ((QuotientAddGroup.mk' _).comp ev) (by
        rintro _ ⟨m, rfl⟩
        change QuotientAddGroup.mk (ev (p • m)) = 0
        rw [map_nsmul, QuotientAddGroup.eq_zero_iff]
        exact ⟨ev m, rfl⟩)
    have hiM : Function.Injective iM := by
      intro u₁ u₂ hu
      obtain ⟨t₁, rfl⟩ := QuotientAddGroup.mk'_surjective _ u₁
      obtain ⟨t₂, rfl⟩ := QuotientAddGroup.mk'_surjective _ u₂
      rw [← sub_eq_zero]
      change QuotientAddGroup.mk (t₁ - t₂) = 0
      rw [QuotientAddGroup.eq_zero_iff]
      have hsub : i (t₁ - t₂) ∈ (mulP M p).range := by
        have h1 : iM (QuotientAddGroup.mk (t₁ - t₂)) = 0 := by
          change iM (QuotientAddGroup.mk t₁ - QuotientAddGroup.mk t₂) = 0
          rw [map_sub, sub_eq_zero]; exact hu
        exact (QuotientAddGroup.eq_zero_iff _).mp h1
      obtain ⟨m, hm⟩ := hsub
      have hm' : p • m = i (t₁ - t₂) := hm
      have hevm : ev m = 0 := htf (ev m) (by
        rw [← map_nsmul, hm']
        have : i (t₁ - t₂) ∈ ev.ker := by rw [← hex]; exact ⟨t₁ - t₂, rfl⟩
        exact this)
      have hmem : m ∈ i.range := by rw [hex]; exact hevm
      obtain ⟨t, rfl⟩ := hmem
      exact ⟨t, hi (by rw [mulP_apply, map_nsmul, hm'])⟩
    have hpM : Function.Surjective pM := by
      intro w
      obtain ⟨f, rfl⟩ := QuotientAddGroup.mk'_surjective _ w
      obtain ⟨m, rfl⟩ := hev f
      exact ⟨QuotientAddGroup.mk m, rfl⟩
    have hexM : iM.range = pM.ker := by
      ext u
      obtain ⟨m, rfl⟩ := QuotientAddGroup.mk'_surjective _ u
      constructor
      · rintro ⟨v, hv⟩
        obtain ⟨t, rfl⟩ := QuotientAddGroup.mk'_surjective _ v
        rw [AddMonoidHom.mem_ker, ← hv]
        change QuotientAddGroup.mk (ev (i t)) = 0
        have h0 : ev (i t) = 0 := by
          have : i t ∈ ev.ker := by rw [← hex]; exact ⟨t, rfl⟩
          exact this
        rw [h0]
        rfl
      · intro hm
        have h1 : ev m ∈ (mulP _ p).range := (QuotientAddGroup.eq_zero_iff _).mp hm
        obtain ⟨f, hf⟩ := h1
        obtain ⟨m₀, rfl⟩ := hev f
        have hf' : p • ev m₀ = ev m := hf
        have hker : m - p • m₀ ∈ ev.ker := by
          change ev (m - p • m₀) = 0
          rw [map_sub, map_nsmul, hf', sub_self]
        rw [← hex] at hker
        obtain ⟨t, ht⟩ := hker
        refine ⟨QuotientAddGroup.mk t, ?_⟩
        change QuotientAddGroup.mk (i t) = QuotientAddGroup.mk m
        rw [← sub_eq_zero]
        change QuotientAddGroup.mk (i t - m) = 0
        rw [QuotientAddGroup.eq_zero_iff]
        refine ⟨-m₀, ?_⟩
        change p • (-m₀) = i t - m
        rw [ht, smul_neg]
        abel
    exact ⟨equivProdOfShortExact iM pM hiM hpM hexM⟩
  -- Step A: TorP M p is finite via L1(B) and L2(M)
  have hA_B_zero : Subsingleton (ModP (AGroup (BGroup M)) p) := by
    refine ⟨fun u₁ u₂ => ?_⟩
    obtain ⟨a₁, rfl⟩ := QuotientAddGroup.mk'_surjective _ u₁
    obtain ⟨a₂, rfl⟩ := QuotientAddGroup.mk'_surjective _ u₂
    have ha : a₁ = a₂ := by
      apply (aEquivHomInt (BGroup M)).symm.injective
      rw [derivedReflexive_hom_B_zero hM ((aEquivHomInt (BGroup M)).symm a₁),
          derivedReflexive_hom_B_zero hM ((aEquivHomInt (BGroup M)).symm a₂)]
    rw [ha]
  obtain ⟨eL1B⟩ := modP_L1 (BGroup M) p
  have eTorM_dualB : TorP M p ≃ (ModP (BGroup M) p →+ ZMod p) :=
    hTorEquiv.symm.trans
      ((Equiv.punitProd.{0, 0} _).symm.trans
        (((equivOfSubsingleton (α := PUnit.{1}) (β := ModP (AGroup (BGroup M)) p)).prodCongr
            (Equiv.refl _)).trans
          (eL1B.symm.trans (homZModEquivModP (BGroup M) p).toEquiv)))
  have eModB_dualTorM : ModP (BGroup M) p ≃ (TorP M p →+ ZMod p) :=
    (modP_L2 M p).toEquiv
  have hModBp : ∀ u : ModP (BGroup M) p, p • u = 0 := by
    intro u
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk'_surjective _ u
    change p • QuotientAddGroup.mk b = 0
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    exact ⟨b, rfl⟩
  have hTorMp : ∀ x : TorP M p, p • x = 0 := fun x => Subtype.ext x.2
  have ⟨hFinTorM, hFinModB⟩ :=
    finite_of_mutual_dual_zmod p hTorMp hModBp eTorM_dualB eModB_dualTorM
  have hFinTorBB : Finite (TorP (BGroup (BGroup M)) p) :=
    Finite.of_equiv _ hTorEquiv.symm
  -- Step B: W := ModP (A M) p × TorP (B M) p is finite via L1(M), L1(A), L2(B)
  have hB_A_zero : Subsingleton (TorP (BGroup (AGroup M)) p) := by
    refine ⟨fun t₁ t₂ => ?_⟩
    ext
    rw [derivedReflexive_B_A_zero hM t₁.1, derivedReflexive_B_A_zero hM t₂.1]
  obtain ⟨eL1A⟩ := modP_L1 (AGroup M) p
  obtain ⟨eL1M⟩ := modP_L1 M p
  have eModA_A : ModP (AGroup M →+ ℤ) p ≃ ModP (AGroup (AGroup M)) p := by
    let e := aEquivHomInt (AGroup M)
    let f : ModP (AGroup M →+ ℤ) p →+ ModP (AGroup (AGroup M)) p :=
      QuotientAddGroup.lift (mulP _ p).range ((QuotientAddGroup.mk' _).comp e.toAddMonoidHom) (by
        rintro _ ⟨x, rfl⟩
        change QuotientAddGroup.mk (e (p • x)) = 0
        rw [map_nsmul, QuotientAddGroup.eq_zero_iff]
        exact ⟨e x, rfl⟩)
    let g : ModP (AGroup (AGroup M)) p →+ ModP (AGroup M →+ ℤ) p :=
      QuotientAddGroup.lift (mulP _ p).range
        ((QuotientAddGroup.mk' _).comp e.symm.toAddMonoidHom) (by
          rintro _ ⟨x, rfl⟩
          change QuotientAddGroup.mk (e.symm (p • x)) = 0
          rw [map_nsmul, QuotientAddGroup.eq_zero_iff]
          exact ⟨e.symm x, rfl⟩)
    exact
      { toFun := f
        invFun := g
        left_inv := fun u => by
          obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ u
          change QuotientAddGroup.mk (e.symm (e x)) = QuotientAddGroup.mk x
          simp
        right_inv := fun u => by
          obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ u
          change QuotientAddGroup.mk (e (e.symm x)) = QuotientAddGroup.mk x
          simp }
  have eModAA_dualA : ModP (AGroup M →+ ℤ) p ≃ (ModP (AGroup M) p →+ ZMod p) :=
    eModA_A.trans
      ((Equiv.prodPUnit.{0, 0} _).symm.trans
        (((Equiv.refl _).prodCongr
            (equivOfSubsingleton (α := PUnit.{1}) (β := TorP (BGroup (AGroup M)) p))).trans
          (eL1A.symm.trans (homZModEquivModP (AGroup M) p).toEquiv)))
  have eModBB_dualTorB : ModP (BGroup (BGroup M)) p ≃ (TorP (BGroup M) p →+ ZMod p) :=
    (modP_L2 (BGroup M) p).toEquiv
  obtain ⟨eModM⟩ := hModEquiv
  let W := ModP (AGroup M) p × TorP (BGroup M) p
  have hWp : ∀ w : W, p • w = 0 := by
    rintro ⟨u, t⟩
    apply Prod.ext
    · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective _ u
      change p • QuotientAddGroup.mk a = (0 : ModP (AGroup M) p)
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
      exact ⟨a, rfl⟩
    · exact Subtype.ext t.2
  have eW_dualModM : W ≃ (ModP M p →+ ZMod p) :=
    eL1M.symm.trans (homZModEquivModP M p).toEquiv
  have eModM_dualW : ModP M p ≃ (W →+ ZMod p) := by
    have eProd : ((ModP (AGroup M) p →+ ZMod p) × (TorP (BGroup M) p →+ ZMod p)) ≃
        (W →+ ZMod p) :=
      { toFun := fun ⟨f₁, f₂⟩ => f₁.comp (AddMonoidHom.fst _ _) + f₂.comp (AddMonoidHom.snd _ _)
        invFun := fun f => (f.comp (AddMonoidHom.inl _ _), f.comp (AddMonoidHom.inr _ _))
        left_inv := fun ⟨f₁, f₂⟩ => by
          apply Prod.ext
          · apply AddMonoidHom.ext; intro x
            change f₁ x + f₂ 0 = f₁ x
            rw [map_zero, add_zero]
          · apply AddMonoidHom.ext; intro x
            change f₁ 0 + f₂ x = f₂ x
            rw [map_zero, zero_add]
        right_inv := fun f => by
          apply AddMonoidHom.ext; rintro ⟨x, y⟩
          change f (x, 0) + f (0, y) = f (x, y)
          rw [← map_add]
          congr 1
          exact Prod.ext (add_zero x) (zero_add y) }
    exact eModM.trans
      ((eModBB_dualTorB.prodCongr eModAA_dualA).trans
        ((Equiv.prodComm _ _).trans eProd))
  have hModMp : ∀ u : ModP M p, p • u = 0 := by
    intro u
    obtain ⟨m, rfl⟩ := QuotientAddGroup.mk'_surjective _ u
    change p • QuotientAddGroup.mk m = 0
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    exact ⟨m, rfl⟩
  have ⟨hFinW, _⟩ :=
    finite_of_mutual_dual_zmod p hWp hModMp eW_dualModM eModM_dualW
  have hFinModA : Finite (ModP (AGroup M) p) :=
    Finite.of_injective (fun a : ModP (AGroup M) p => (a, (0 : TorP (BGroup M) p)))
      (fun _ _ h => congrArg Prod.fst h)
  have hFinTorB : Finite (TorP (BGroup M) p) :=
    Finite.of_injective (fun t : TorP (BGroup M) p => ((0 : ModP (AGroup M) p), t))
      (fun _ _ h => congrArg Prod.snd h)
  have hFinModBB : Finite (ModP (BGroup (BGroup M)) p) := by
    have : Finite (TorP (BGroup M) p) := hFinTorB
    have : Finite (TorP (BGroup M) p →+ ZMod p) := Finite.of_injective _ DFunLike.coe_injective
    exact Finite.of_equiv _ eModBB_dualTorB.symm
  exact ⟨hFinModA, hFinModB, hFinTorB, hFinModBB, hFinTorBB⟩

/-! ### Section 7: Splitting M ≃+ T × (Fin r → ℤ) and BGroup M ≃+ BGroup T -/

lemma hom_int_finite_of_mod2_finite {X : Type} [AddCommGroup X] (h2 : Finite (ModP X 2)) :
    ∃ r : ℕ, Nonempty ((X →+ ℤ) ≃+ (Fin r → ℤ)) := by
  classical
  let : Fintype (ModP X 2) := Fintype.ofFinite (ModP X 2)
  let q : X →+ ModP X 2 := QuotientAddGroup.mk' (mulP X 2).range
  have hq : Function.Surjective q := QuotientAddGroup.mk'_surjective (mulP X 2).range
  let lift : ModP X 2 → X := fun u => (hq u).choose
  let Φ : (X →+ ℤ) →ₗ[ℤ] (ModP X 2 → ℤ) :=
    { toFun := fun f u => f (lift u)
      map_add' := fun f₁ f₂ => rfl
      map_smul' := fun c f => rfl }
  have hΦ_inj : Function.Injective Φ := by
    intro f₁ f₂ h
    rw [← sub_eq_zero]
    set f := f₁ - f₂
    have hf : Φ f = 0 := by rw [map_sub, h, sub_self]
    have hdivPow : ∀ (k : ℕ) (x : X), (2 : ℤ) ^ k ∣ f x := by
      intro k
      induction k with
      | zero => intro x; simp
      | succ k ih =>
        intro x
        have hmem : x - lift (q x) ∈ (mulP X 2).range := by
          rw [← QuotientAddGroup.eq_zero_iff]
          change q (x - lift (q x)) = 0
          rw [map_sub, (hq (q x)).choose_spec, sub_self]
        obtain ⟨y, hy⟩ := hmem
        have hlift : f (lift (q x)) = 0 := congrFun hf (q x)
        have h1 : f x = 2 * f y := by
          have h2' : f (2 • y) = f (x - lift (q x)) := congrArg f hy
          rw [map_nsmul, map_sub, hlift, sub_zero, nsmul_eq_mul] at h2'
          simpa using h2'.symm
        obtain ⟨z, hz⟩ := ih y
        refine ⟨z, ?_⟩
        rw [h1, hz, pow_succ']
        ring
    ext x
    by_contra hfx
    have hpos : 0 < (f x).natAbs := Int.natAbs_pos.mpr hfx
    have hdvd := hdivPow ((f x).natAbs + 1) x
    have hdvdN : 2 ^ ((f x).natAbs + 1) ∣ (f x).natAbs := by
      rw [← Int.natCast_dvd_natCast, Int.dvd_natAbs]
      simpa using hdvd
    have hle := Nat.le_of_dvd hpos hdvdN
    have hlt : (f x).natAbs < 2 ^ ((f x).natAbs + 1) := by
      calc (f x).natAbs < (f x).natAbs + 1 := Nat.lt_succ_self _
        _ < 2 ^ ((f x).natAbs + 1) := Nat.lt_two_pow_self
    omega
  obtain ⟨r, ⟨b⟩⟩ := Submodule.nonempty_basis_of_pid (Pi.basisFun ℤ (ModP X 2)) (LinearMap.range Φ)
  let e1 : (X →+ ℤ) ≃ₗ[ℤ] LinearMap.range Φ := LinearEquiv.ofInjective Φ hΦ_inj
  exact ⟨r, ⟨(e1.trans b.equivFun).toAddEquiv⟩⟩

lemma bGroup_fin_pi_zero (r : ℕ) : ∀ b : BGroup (Fin r → ℤ), b = 0 := by
  intro b
  obtain ⟨g, rfl⟩ := bQuot_surjective (Fin r → ℤ) b
  rw [bQuot_eq_zero_iff]
  choose q hq using fun i : Fin r => ratToModInt_surjective (g (Pi.single i 1))
  refine ⟨{ toFun := fun v => ∑ i : Fin r, (v i : ℚ) * q i
            map_zero' := by simp
            map_add' := fun v₁ v₂ => by
              simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib] }, ?_⟩
  apply AddMonoidHom.ext; intro v
  change ratToModInt (∑ i : Fin r, (v i : ℚ) * q i) = g v
  have hv : v = ∑ i : Fin r, (v i) • Pi.single i (1 : ℤ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv, map_sum]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul, ← hq i, ← map_zsmul, zsmul_eq_mul]

noncomputable def bGroup_prod_equiv {X Y : Type} [AddCommGroup X] [AddCommGroup Y] :
    BGroup (X × Y) ≃+ BGroup X × BGroup Y := by
  let inl := AddMonoidHom.inl X Y
  let inr := AddMonoidHom.inr X Y
  let fst := AddMonoidHom.fst X Y
  let snd := AddMonoidHom.snd X Y
  let f : BGroup (X × Y) →+ BGroup X × BGroup Y := (bMap inl).prod (bMap inr)
  let g : BGroup X × BGroup Y →+ BGroup (X × Y) :=
    (bMap fst).comp (AddMonoidHom.fst _ _) + (bMap snd).comp (AddMonoidHom.snd _ _)
  exact
    { toFun := f
      invFun := g
      left_inv := fun b => by
        obtain ⟨h, rfl⟩ := bQuot_surjective (X × Y) b
        change bQuot (X × Y) ((h.comp inl).comp fst) + bQuot (X × Y) ((h.comp inr).comp snd) =
          bQuot (X × Y) h
        rw [← map_add]
        congr 1
        apply AddMonoidHom.ext; rintro ⟨x, y⟩
        change h (x, 0) + h (0, y) = h (x, y)
        rw [← map_add]; simp
      right_inv := fun ⟨bx, by'⟩ => by
        obtain ⟨hx, rfl⟩ := bQuot_surjective X bx
        obtain ⟨hy, rfl⟩ := bQuot_surjective Y by'
        apply Prod.ext
        · change bQuot X ((hx.comp fst).comp inl) + bQuot X ((hy.comp snd).comp inl) = bQuot X hx
          have h0 : (hy.comp snd).comp inl = 0 := by ext x; exact map_zero hy
          rw [h0, map_zero, add_zero]; rfl
        · change bQuot Y ((hx.comp fst).comp inr) + bQuot Y ((hy.comp snd).comp inr) = bQuot Y hy
          have h0 : (hx.comp fst).comp inr = 0 := by ext y; exact map_zero hx
          rw [h0, map_zero, zero_add]; rfl
      map_add' := map_add f }

lemma derivedReflexive_split {M : Type} [AddCommGroup M] (hM : IsDerivedReflexive M) :
    ∃ r : ℕ, Nonempty (M ≃+ BGroup (BGroup M) × (Fin r → ℤ)) ∧
      Nonempty (BGroup M ≃+ BGroup (BGroup (BGroup M))) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2 := (derivedReflexive_modP_finite hM 2).1
  obtain ⟨r, ⟨eF⟩⟩ := hom_int_finite_of_mod2_finite h2
  let ev : M →+ (Fin r → ℤ) := eF.toAddMonoidHom.comp (doubleDualEv M)
  have hev : Function.Surjective ev := eF.surjective.comp (doubleDualEv_surjective hM)
  choose lift hlift using fun i : Fin r => hev (Pi.single i 1)
  let s : (Fin r → ℤ) →+ M :=
    { toFun := fun v => ∑ i : Fin r, v i • lift i
      map_zero' := by simp
      map_add' := fun v₁ v₂ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib] }
  have hs : ev.comp s = AddMonoidHom.id (Fin r → ℤ) := by
    apply AddMonoidHom.ext; intro v
    ext j
    change ev (∑ i : Fin r, v i • lift i) j = v j
    rw [map_sum]
    simp [Finset.sum_apply, map_zsmul, hlift, Pi.single_apply]
  have hker_eq : ev.ker = (doubleDualEv M).ker := by
    ext m
    change eF (doubleDualEv M m) = 0 ↔ doubleDualEv M m = 0
    exact ⟨fun h => eF.injective (by simpa using h), fun h => by rw [h, map_zero]⟩
  let i : BGroup (BGroup M) →+ M :=
    (doubleDualEv M).ker.subtype.comp (kerEvEquivBB hM).toAddMonoidHom
  have hker_mem : ∀ m : M, m - s (ev m) ∈ (doubleDualEv M).ker := by
    intro m
    rw [← hker_eq, AddMonoidHom.mem_ker, map_sub]
    have h1 : ev (s (ev m)) = ev m := DFunLike.congr_fun hs (ev m)
    rw [h1, sub_self]
  have eM : M ≃+ BGroup (BGroup M) × (Fin r → ℤ) :=
    { toFun := fun m => ((kerEvEquivBB hM).symm ⟨m - s (ev m), hker_mem m⟩, ev m)
      invFun := fun ⟨t, v⟩ => i t + s v
      left_inv := fun m => by
        dsimp only
        change ((kerEvEquivBB hM) ((kerEvEquivBB hM).symm ⟨m - s (ev m), hker_mem m⟩)).1 +
          s (ev m) = m
        simp
      right_inv := fun ⟨t, v⟩ => by
        have hit : ev (i t) = 0 := by
          have : i t ∈ (doubleDualEv M).ker := (kerEvEquivBB hM t).2
          rw [← hker_eq] at this; exact this
        have hev' : ev (i t + s v) = v := by
          rw [map_add, hit, zero_add]
          exact DFunLike.congr_fun hs v
        apply Prod.ext
        · dsimp only
          apply (kerEvEquivBB hM).injective
          rw [AddEquiv.apply_symm_apply]
          ext
          change (i t + s v) - s (ev (i t + s v)) = i t
          rw [hev']; abel
        · exact hev'
      map_add' := fun m₁ m₂ => by
        apply Prod.ext
        · change (kerEvEquivBB hM).symm ⟨m₁ + m₂ - s (ev (m₁ + m₂)), hker_mem (m₁ + m₂)⟩ =
            (kerEvEquivBB hM).symm ⟨m₁ - s (ev m₁), hker_mem m₁⟩ +
            (kerEvEquivBB hM).symm ⟨m₂ - s (ev m₂), hker_mem m₂⟩
          rw [← map_add]
          congr 1
          ext
          simp only [AddSubgroup.coe_add, map_add]
          abel
        · exact map_add ev m₁ m₂ }
  have eB : BGroup M ≃+ BGroup (BGroup (BGroup M)) := by
    let e1 : BGroup M ≃+ BGroup (BGroup (BGroup M)) × BGroup (Fin r → ℤ) :=
      (bEquivOfAddEquiv eM.symm).trans bGroup_prod_equiv
    let e2 : BGroup (BGroup (BGroup M)) × BGroup (Fin r → ℤ) ≃+ BGroup (BGroup (BGroup M)) :=
      { toFun := Prod.fst
        invFun := fun x => (x, 0)
        left_inv := fun ⟨x, y⟩ => Prod.ext rfl (bGroup_fin_pi_zero r y).symm
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl }
    exact e1.trans e2
  exact ⟨r, ⟨eM⟩, ⟨eB⟩⟩

/-! ### Section 8: Both T and B are reduced (maxDiv = ⊥) -/

lemma bezout_of_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ∃ u v : ℤ, u * (a : ℤ) + v * (b : ℤ) = 1 := by
  refine ⟨Nat.gcdA a b, Nat.gcdB a b, ?_⟩
  have h1 := Nat.gcd_eq_gcd_ab a b
  rw [h.gcd_eq_one, Nat.cast_one] at h1
  calc Nat.gcdA a b * (a : ℤ) + Nat.gcdB a b * (b : ℤ)
      = (a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b := by ring
    _ = 1 := h1.symm

lemma hom_rat_rat_countable : Countable (ℚ →+ ℚ) := by
  have hinj : Function.Injective (fun f : ℚ →+ ℚ => f 1) := by
    intro f₁ f₂ h
    dsimp only at h
    rw [← sub_eq_zero]
    set f := f₁ - f₂
    have hf1 : f 1 = 0 := by change f₁ 1 - f₂ 1 = 0; rw [h, sub_self]
    ext q
    have hq : q.den • q = q.num • (1 : ℚ) := by
      rw [nsmul_eq_mul, zsmul_eq_mul, mul_one, mul_comm]
      exact Rat.mul_den_eq_num q
    have h1 : (q.den : ℚ) * f q = 0 := by
      rw [← nsmul_eq_mul, ← map_nsmul, hq, map_zsmul, hf1, smul_zero]
    exact (mul_eq_zero.mp h1).resolve_left (Nat.cast_ne_zero.mpr q.den_nz)
  exact Function.Injective.countable hinj

lemma prime_dvd_finset_prod_nat {p : ℕ} (hp : p.Prime) {α : Type*}
    (s : Finset α) (f : α → ℕ) :
    p ∣ ∏ x ∈ s, f x ↔ ∃ x ∈ s, p ∣ f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, hp.dvd_mul, ih]
    simp

lemma card_BGroup_rat_ge : (2 : Cardinal) ^ Cardinal.aleph0 ≤ Cardinal.mk (BGroup ℚ) := by
  classical
  have hinf : (Set.ofPred Nat.Prime).Infinite := by
    rw [Set.infinite_iff_exists_gt]
    intro n
    obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (n + 1)
    exact ⟨p, hp, by omega⟩
  let pn : ℕ → ℕ := Nat.nth Nat.Prime
  have hp_prime : ∀ n, (pn n).Prime := fun n => Nat.nth_mem_of_infinite hinf n
  have hp_inj : Function.Injective pn := (Nat.nth_strictMono hinf).injective
  have hp_pos : ∀ n, 0 < pn n := fun n => (hp_prime n).pos
  have hp_ne0 : ∀ n, ((pn n : ℕ) : ℚ) ≠ 0 := fun n => Nat.cast_ne_zero.mpr (hp_pos n).ne'
  let sMap : (ℕ →₀ ℤ) →+ ℚ :=
    (Finsupp.lsum ℤ (fun n : ℕ =>
      LinearMap.toSpanSingleton ℤ ℚ (1 / (pn n : ℚ)))).toAddMonoidHom
  have hsMap_single : ∀ (n : ℕ) (z : ℤ), sMap (Finsupp.single n z) = (z : ℚ) / (pn n : ℚ) := by
    intro n z
    change (Finsupp.lsum ℤ (fun k : ℕ =>
      LinearMap.toSpanSingleton ℤ ℚ (1 / (pn k : ℚ)))) (Finsupp.single n z) = (z : ℚ) / (pn n : ℚ)
    rw [Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, zsmul_eq_mul, mul_one_div]
  have hsMap_sum : ∀ c : ℕ →₀ ℤ, sMap c = ∑ k ∈ c.support, (c k : ℚ) / (pn k : ℚ) := by
    intro c
    conv_lhs => rw [← Finsupp.sum_single c]
    rw [Finsupp.sum, map_sum]
    exact Finset.sum_congr rfl fun k _ => hsMap_single k (c k)
  have hsMap_ker : ∀ c : ℕ →₀ ℤ, sMap c = 0 → ∀ n : ℕ, ((pn n : ℕ) : ℤ) ∣ c n := by
    intro c hc n
    by_cases hn : n ∈ c.support
    · let S := c.support.erase n
      let M : ℕ := ∏ k ∈ S, pn k
      have hM_dvd : ∀ k ∈ S, pn k ∣ M := fun k hk => Finset.dvd_prod_of_mem pn hk
      let qk : ℕ → ℤ := fun k => ((M / pn k : ℕ) : ℤ)
      have hsum0 : (M : ℚ) * (pn n : ℚ) * ∑ k ∈ c.support, (c k : ℚ) / (pn k : ℚ) = 0 := by
        rw [← hsMap_sum c, hc, mul_zero]
      rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ hn] at hsum0
      have hterm_n : (M : ℚ) * (pn n : ℚ) * ((c n : ℚ) / (pn n : ℚ)) =
          (((M : ℤ) * c n : ℤ) : ℚ) := by
        have h1 := hp_ne0 n
        push_cast
        field_simp [h1]
      have hterm_rest : ∀ k ∈ S,
          (M : ℚ) * (pn n : ℚ) * ((c k : ℚ) / (pn k : ℚ)) =
          (((pn n : ℤ) * qk k * c k : ℤ) : ℚ) := by
        intro k hk
        have hdvd := hM_dvd k hk
        have hMk : (qk k : ℚ) * (pn k : ℚ) = (M : ℚ) := by
          change (((M / pn k : ℕ) : ℤ) : ℚ) * (pn k : ℚ) = (M : ℚ)
          rw [Int.cast_natCast]
          exact_mod_cast Nat.div_mul_cancel hdvd
        have hpk : (pn k : ℚ) ≠ 0 := hp_ne0 k
        push_cast
        rw [← hMk]
        field_simp [hpk]
      rw [hterm_n, Finset.sum_congr rfl hterm_rest] at hsum0
      have hZ : (M : ℤ) * c n + ∑ k ∈ S, (pn n : ℤ) * qk k * c k = 0 := by
        apply Int.cast_injective (α := ℚ)
        rw [Int.cast_add, Int.cast_sum, Int.cast_zero]
        exact hsum0
      have hsum_dvd : (pn n : ℤ) ∣ ∑ k ∈ S, (pn n : ℤ) * qk k * c k := by
        apply Finset.dvd_sum
        intro k _
        exact ⟨qk k * c k, by ring⟩
      have hMc_dvd : (pn n : ℤ) ∣ (M : ℤ) * c n := by
        have heq : (M : ℤ) * c n = -(∑ k ∈ S, (pn n : ℤ) * qk k * c k) := by linarith
        rw [heq]
        exact dvd_neg.mpr hsum_dvd
      have hnotM : ¬ pn n ∣ M := by
        rw [prime_dvd_finset_prod_nat (hp_prime n)]
        rintro ⟨k, hk, hdk⟩
        have hkne : k ≠ n := (Finset.mem_erase.mp hk).1
        have hpeq : pn n = pn k :=
          (Nat.prime_dvd_prime_iff_eq (hp_prime n) (hp_prime k)).mp hdk
        exact hkne (hp_inj hpeq.symm)
      have hcop : Nat.Coprime (pn n) M := (hp_prime n).coprime_iff_not_dvd.mpr hnotM
      have hcopZ : IsCoprime ((pn n : ℕ) : ℤ) (M : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
      exact hcopZ.dvd_of_dvd_mul_left hMc_dvd
    · have hc0 : c n = 0 := Finsupp.notMem_support_iff.mp hn
      rw [hc0]
      exact dvd_zero _
  have hPhi : ∀ ε : ℕ → Bool, ∃ Φ : ℚ →+ RatModInt,
      ∀ n : ℕ, Φ (1 / (pn n : ℚ)) = if ε n then ratToModInt (1 / (pn n : ℚ)) else 0 := by
    intro ε
    let φ : (ℕ →₀ ℤ) →+ RatModInt :=
      (Finsupp.lsum ℤ (fun n : ℕ =>
        LinearMap.toSpanSingleton ℤ RatModInt
          (if ε n then ratToModInt (1 / (pn n : ℚ)) else 0))).toAddMonoidHom
    have hφ_single : ∀ (n : ℕ) (z : ℤ),
        φ (Finsupp.single n z) = z • (if ε n then ratToModInt (1 / (pn n : ℚ)) else 0) := by
      intro n z
      change (Finsupp.lsum ℤ (fun k : ℕ =>
        LinearMap.toSpanSingleton ℤ RatModInt
          (if ε k then ratToModInt (1 / (pn k : ℚ)) else 0))) (Finsupp.single n z) = _
      rw [Finsupp.lsum_single, LinearMap.toSpanSingleton_apply]
    have hker : sMap.ker ≤ φ.ker := by
      intro c hc
      change φ c = 0
      conv_lhs => rw [← Finsupp.sum_single c]
      rw [Finsupp.sum, map_sum]
      apply Finset.sum_eq_zero
      intro n _
      rw [hφ_single]
      obtain ⟨k, hk⟩ := hsMap_ker c hc n
      rw [hk, mul_comm, mul_zsmul]
      split_ifs
      · have h0 : ((pn n : ℕ) : ℤ) • ratToModInt (1 / (pn n : ℚ)) = 0 := by
          rw [← map_zsmul, zsmul_eq_mul, Int.cast_natCast, mul_one_div_cancel (hp_ne0 n)]
          exact (ratToModInt_eq_zero_iff _).mpr ⟨1, by simp⟩
        rw [h0, smul_zero]
      · simp
    let φ₀ : sMap.range →+ RatModInt :=
      { toFun := fun y => φ y.2.choose
        map_zero' := hker (0 : sMap.range).2.choose_spec
        map_add' := fun y₁ y₂ => by
          have hd : (y₁ + y₂).2.choose - (y₁.2.choose + y₂.2.choose) ∈ sMap.ker := by
            change sMap _ = 0
            rw [map_sub, map_add, (y₁ + y₂).2.choose_spec, y₁.2.choose_spec,
                y₂.2.choose_spec, AddSubgroup.coe_add, sub_self]
          have h0 : φ ((y₁ + y₂).2.choose - (y₁.2.choose + y₂.2.choose)) = 0 := hker hd
          rw [map_sub, map_add, sub_eq_zero] at h0
          exact h0 }
    obtain ⟨Φ, hΦ⟩ := extend_ratModInt sMap.range.subtype Subtype.val_injective φ₀
    refine ⟨Φ, fun n => ?_⟩
    have hmem : (1 / (pn n : ℚ)) ∈ sMap.range :=
      ⟨Finsupp.single n 1, by rw [hsMap_single, Int.cast_one]⟩
    have h1 : Φ (1 / (pn n : ℚ)) = φ₀ ⟨1 / (pn n : ℚ), hmem⟩ :=
      DFunLike.congr_fun hΦ ⟨1 / (pn n : ℚ), hmem⟩
    rw [h1]
    have hd : (⟨1 / (pn n : ℚ), hmem⟩ : sMap.range).2.choose - Finsupp.single n 1 ∈ sMap.ker := by
      change sMap _ = 0
      rw [map_sub, (⟨1 / (pn n : ℚ), hmem⟩ : sMap.range).2.choose_spec,
          hsMap_single, Int.cast_one, sub_self]
    have h0 : φ ((⟨1 / (pn n : ℚ), hmem⟩ : sMap.range).2.choose - Finsupp.single n 1) = 0 :=
      hker hd
    rw [map_sub, sub_eq_zero] at h0
    change φ (⟨1 / (pn n : ℚ), hmem⟩ : sMap.range).2.choose = _
    rw [h0, hφ_single, one_zsmul]
  have hinj : Function.Injective (fun ε : ℕ → Bool => (hPhi ε).choose) := by
    intro ε₁ ε₂ h
    dsimp only at h
    funext n
    have h1 := (hPhi ε₁).choose_spec n
    have h2 := (hPhi ε₂).choose_spec n
    rw [h] at h1
    have hne : ratToModInt (1 / (pn n : ℚ)) ≠ 0 := by
      intro h0
      obtain ⟨z, hz⟩ := (ratToModInt_eq_zero_iff _).mp h0
      have hmul : (z : ℚ) * (pn n : ℚ) = 1 := by
        rw [hz, one_div_mul_cancel (hp_ne0 n)]
      have hmulZ : z * (pn n : ℤ) = 1 := by exact_mod_cast hmul
      have hdvd : (pn n : ℤ) ∣ 1 := ⟨z, by linarith⟩
      have hdvdN : pn n ∣ 1 := Int.natCast_dvd_natCast.mp hdvd
      exact (hp_prime n).not_dvd_one hdvdN
    cases hε1 : ε₁ n <;> cases hε2 : ε₂ n
    · rfl
    · simp only [hε1, hε2, Bool.false_eq_true, ↓reduceIte] at h1 h2
      rw [h2] at h1; exact absurd h1 hne
    · simp only [hε1, hε2, Bool.false_eq_true, ↓reduceIte] at h1 h2
      rw [h2] at h1; exact absurd h1.symm hne
    · rfl
  have h2le : (2 : Cardinal) ^ Cardinal.aleph0 ≤ Cardinal.mk (ℚ →+ RatModInt) := by
    have hB : Cardinal.mk (ℕ → Bool) = (2 : Cardinal) ^ Cardinal.aleph0 := by
      rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_fintype,
          Fintype.card_bool, Cardinal.mk_nat]
      norm_num
    rw [← hB]
    exact Cardinal.mk_le_of_injective hinj
  have eSE : (ℚ →+ RatModInt) ≃ (piStar ℚ).range × BGroup ℚ :=
    equivProdOfShortExact (piStar ℚ).range.subtype (bQuot ℚ) Subtype.val_injective
      (bQuot_surjective ℚ) (by
        ext g
        change g ∈ (piStar ℚ).range.subtype.range ↔ bQuot ℚ g = 0
        rw [AddSubgroup.range_subtype, bQuot_eq_zero_iff])
  have hpi_le : Cardinal.mk (piStar ℚ).range ≤ Cardinal.aleph0 := by
    have h1 : Cardinal.mk (piStar ℚ).range ≤ Cardinal.mk (ℚ →+ ℚ) :=
      Cardinal.mk_le_of_surjective (piStar ℚ).rangeRestrict_surjective
    have h2 : Cardinal.mk (ℚ →+ ℚ) ≤ Cardinal.aleph0 :=
      Cardinal.mk_le_aleph0_iff.mpr hom_rat_rat_countable
    exact le_trans h1 h2
  have hmul : Cardinal.mk (ℚ →+ RatModInt) ≤ Cardinal.aleph0 * Cardinal.mk (BGroup ℚ) := by
    rw [Cardinal.mk_congr eSE, Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    exact mul_le_mul' hpi_le le_rfl
  have hlt : Cardinal.aleph0 < (2 : Cardinal) ^ Cardinal.aleph0 := Cardinal.cantor Cardinal.aleph0
  by_contra hB_lt
  push Not at hB_lt
  by_cases hB_fin : Cardinal.mk (BGroup ℚ) ≤ Cardinal.aleph0
  · have hle : Cardinal.aleph0 * Cardinal.mk (BGroup ℚ) ≤ Cardinal.aleph0 := by
      calc Cardinal.aleph0 * Cardinal.mk (BGroup ℚ)
          ≤ Cardinal.aleph0 * Cardinal.aleph0 := mul_le_mul' le_rfl hB_fin
        _ = Cardinal.aleph0 := Cardinal.mul_eq_self (le_refl _)
    exact not_lt_of_ge (le_trans h2le (le_trans hmul hle)) hlt
  · push Not at hB_fin
    have hmul_eq : Cardinal.aleph0 * Cardinal.mk (BGroup ℚ) = Cardinal.mk (BGroup ℚ) := by
      rw [Cardinal.mul_eq_max (le_refl _) (le_of_lt hB_fin), max_eq_right (le_of_lt hB_fin)]
    rw [hmul_eq] at hmul
    exact not_lt_of_ge (le_trans h2le hmul) hB_lt

/-- Maximal divisible subgroup of X: elements that are f(1) for some f : ℚ →+ X. -/
def maxDiv (X : Type) [AddCommGroup X] : AddSubgroup X where
  carrier := {x : X | ∃ f : ℚ →+ X, f 1 = x}
  zero_mem' := ⟨0, rfl⟩
  add_mem' := by rintro _ _ ⟨f₁, rfl⟩ ⟨f₂, rfl⟩; exact ⟨f₁ + f₂, rfl⟩
  neg_mem' := by rintro _ ⟨f, rfl⟩; exact ⟨-f, rfl⟩

lemma isDivisible_maxDiv (X : Type) [AddCommGroup X] : IsDivisible (maxDiv X) := by
  intro n hn ⟨x, f, hf⟩
  have hnQ : (n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hn
  let g : ℚ →+ X :=
    { toFun := fun q => f (q / (n : ℚ))
      map_zero' := by simp
      map_add' := fun a b => by rw [add_div, map_add] }
  refine ⟨⟨f (1 / (n : ℚ)), g, by simp [g]⟩, ?_⟩
  ext
  change n • f (1 / (n : ℚ)) = x
  rw [← map_zsmul, zsmul_eq_mul, mul_one_div_cancel hnQ, hf]

lemma le_maxDiv_of_divisible {X : Type} [AddCommGroup X] (D : AddSubgroup X)
    (hD : IsDivisible D) : D ≤ maxDiv X := by
  intro x hx
  let g : ℤ →+ D :=
    { toFun := fun n => n • (⟨x, hx⟩ : D)
      map_zero' := zero_zsmul _
      map_add' := fun a b => add_zsmul _ a b }
  obtain ⟨f, hf⟩ := extend_hom_of_divisible hD (Int.castAddHom ℚ) Int.cast_injective g
  refine ⟨D.subtype.comp f, ?_⟩
  have h1 : f ((1 : ℤ) : ℚ) = g 1 := DFunLike.congr_fun hf 1
  change (f 1).1 = x
  rw [show (1 : ℚ) = ((1 : ℤ) : ℚ) by simp, h1]
  simp [g]

def torsMaxDiv (X : Type) [AddCommGroup X] : AddSubgroup (maxDiv X) where
  carrier := {x : maxDiv X | ∃ n : ℕ, 0 < n ∧ n • x = 0}
  zero_mem' := ⟨1, Nat.one_pos, nsmul_zero 1⟩
  add_mem' := by
    rintro x y ⟨n, hn, hnx⟩ ⟨m, hm, hmy⟩
    refine ⟨n * m, Nat.mul_pos hn hm, ?_⟩
    rw [smul_add, mul_comm n m, mul_smul, hnx, smul_zero, zero_add,
        mul_comm m n, mul_smul, hmy, smul_zero]
  neg_mem' := by
    rintro x ⟨n, hn, hnx⟩
    exact ⟨n, hn, by rw [smul_neg, hnx, neg_zero]⟩

lemma isDivisible_torsMaxDiv (X : Type) [AddCommGroup X] : IsDivisible (torsMaxDiv X) := by
  intro k hk ⟨x, n, hn, hnx⟩
  obtain ⟨r, hr⟩ := isDivisible_maxDiv X k hk x
  refine ⟨⟨r, n * k.natAbs, Nat.mul_pos hn (Int.natAbs_pos.mpr hk), ?_⟩, ?_⟩
  · have hkr : k.natAbs • r = x ∨ k.natAbs • r = -x := by
      rcases Int.natAbs_eq k with h | h
      · left; rw [← natCast_zsmul, ← h, hr]
      · right; rw [← natCast_zsmul, show (k.natAbs : ℤ) = -k by linarith, neg_zsmul, hr]
    rw [mul_smul]
    rcases hkr with h | h
    · rw [h, hnx]
    · rw [h, smul_neg, hnx, neg_zero]
  · exact Subtype.ext hr

abbrev divTF (X : Type) [AddCommGroup X] : Type :=
  maxDiv X ⧸ torsMaxDiv X

lemma isDivisible_divTF (X : Type) [AddCommGroup X] : IsDivisible (divTF X) := by
  intro n hn v
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (torsMaxDiv X) v
  obtain ⟨r, hr⟩ := isDivisible_maxDiv X n hn x
  refine ⟨QuotientAddGroup.mk r, ?_⟩
  change n • QuotientAddGroup.mk r = QuotientAddGroup.mk x
  rw [← QuotientAddGroup.mk_zsmul, hr]

lemma torsionFree_divTF (X : Type) [AddCommGroup X] :
    ∀ (n : ℕ), 0 < n → ∀ v : divTF X, n • v = 0 → v = 0 := by
  intro n hn v hv
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (torsMaxDiv X) v
  change QuotientAddGroup.mk x = 0
  rw [QuotientAddGroup.eq_zero_iff]
  change n • QuotientAddGroup.mk x = 0 at hv
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hv
  obtain ⟨m, hm, hmx⟩ := hv
  refine ⟨m * n, Nat.mul_pos hm hn, ?_⟩
  rw [mul_smul]
  exact hmx

lemma nontrivial_divTF_of_inj_hom {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (f : X →+ Y) (hf : Function.Injective f) [Nontrivial (divTF X)] :
    Nontrivial (divTF Y) := by
  let fM : maxDiv X →+ maxDiv Y :=
    { toFun := fun x => ⟨f x.1, f.comp x.2.choose, by
        change f (x.2.choose 1) = f x.1; rw [x.2.choose_spec]⟩
      map_zero' := Subtype.ext (map_zero f)
      map_add' := fun a b => Subtype.ext (map_add f a.1 b.1) }
  let fD : divTF X →+ divTF Y :=
    QuotientAddGroup.lift (torsMaxDiv X) ((QuotientAddGroup.mk' _).comp fM) (by
      rintro x ⟨n, hn, hnx⟩
      change QuotientAddGroup.mk (fM x) = 0
      rw [QuotientAddGroup.eq_zero_iff]
      exact ⟨n, hn, by rw [← map_nsmul, hnx, map_zero]⟩)
  have hfD_inj : Function.Injective fD := by
    intro u₁ u₂ h
    obtain ⟨x₁, rfl⟩ := QuotientAddGroup.mk'_surjective _ u₁
    obtain ⟨x₂, rfl⟩ := QuotientAddGroup.mk'_surjective _ u₂
    rw [← sub_eq_zero]
    change QuotientAddGroup.mk (x₁ - x₂) = 0
    rw [QuotientAddGroup.eq_zero_iff]
    have h0 : fD (QuotientAddGroup.mk (x₁ - x₂)) = 0 := by
      change fD (QuotientAddGroup.mk' (torsMaxDiv X) x₁ -
        QuotientAddGroup.mk' (torsMaxDiv X) x₂) = 0
      rw [map_sub, h, sub_self]
    have hmem : fM (x₁ - x₂) ∈ torsMaxDiv Y := (QuotientAddGroup.eq_zero_iff _).mp h0
    obtain ⟨n, hn, hnx⟩ := hmem
    refine ⟨n, hn, ?_⟩
    apply Subtype.ext
    apply hf
    change f (n • (x₁ - x₂).1) = f 0
    rw [map_nsmul, map_zero]
    exact congrArg Subtype.val hnx
  obtain ⟨u, hu⟩ := exists_ne (0 : divTF X)
  exact ⟨⟨fD u, 0, fun h0 => hu (hfD_inj (h0.trans (map_zero fD).symm))⟩⟩

lemma divTF_equiv_of_addEquiv {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (e : X ≃+ Y) : Nonempty (divTF X ≃+ divTF Y) := by
  let fM : maxDiv X →+ maxDiv Y :=
    { toFun := fun x => ⟨e x.1, e.toAddMonoidHom.comp x.2.choose, by
        change e (x.2.choose 1) = e x.1; rw [x.2.choose_spec]⟩
      map_zero' := Subtype.ext (map_zero e)
      map_add' := fun a b => Subtype.ext (map_add e a.1 b.1) }
  let gM : maxDiv Y →+ maxDiv X :=
    { toFun := fun y => ⟨e.symm y.1, e.symm.toAddMonoidHom.comp y.2.choose, by
        change e.symm (y.2.choose 1) = e.symm y.1; rw [y.2.choose_spec]⟩
      map_zero' := Subtype.ext (map_zero e.symm)
      map_add' := fun a b => Subtype.ext (map_add e.symm a.1 b.1) }
  let fD : divTF X →+ divTF Y :=
    QuotientAddGroup.lift (torsMaxDiv X) ((QuotientAddGroup.mk' _).comp fM) (by
      rintro x ⟨n, hn, hnx⟩
      change QuotientAddGroup.mk (fM x) = 0
      rw [QuotientAddGroup.eq_zero_iff]
      exact ⟨n, hn, by rw [← map_nsmul, hnx, map_zero]⟩)
  let gD : divTF Y →+ divTF X :=
    QuotientAddGroup.lift (torsMaxDiv Y) ((QuotientAddGroup.mk' _).comp gM) (by
      rintro y ⟨n, hn, hny⟩
      change QuotientAddGroup.mk (gM y) = 0
      rw [QuotientAddGroup.eq_zero_iff]
      exact ⟨n, hn, by rw [← map_nsmul, hny, map_zero]⟩)
  refine ⟨{ toFun := fD, invFun := gD, map_add' := map_add fD,
            left_inv := fun u => by
              obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ u
              change QuotientAddGroup.mk (gM (fM x)) = QuotientAddGroup.mk x
              congr 1; ext; exact e.symm_apply_apply x.1
            right_inv := fun u => by
              obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective _ u
              change QuotientAddGroup.mk (fM (gM y)) = QuotientAddGroup.mk y
              congr 1; ext; exact e.apply_symm_apply y.1 }⟩

/-- Any torsion-free divisible group carries a ℚ-module structure. -/
lemma nonempty_ratModule_of_divTF (V : Type) [AddCommGroup V]
    (hDiv : IsDivisible V) (hTF : ∀ (n : ℕ), 0 < n → ∀ v : V, n • v = 0 → v = 0) :
    Nonempty (Module ℚ V) := by
  have hEx : ∀ (q : ℚ) (v : V), ∃ w : V, q.den • w = q.num • v := by
    intro q v
    obtain ⟨w, hw⟩ := hDiv (q.den : ℤ) (by exact_mod_cast q.den_nz) (q.num • v)
    exact ⟨w, by rwa [natCast_zsmul] at hw⟩
  have hUniq : ∀ (n : ℕ), 0 < n → ∀ w₁ w₂ : V, n • w₁ = n • w₂ → w₁ = w₂ := by
    intro n hn w₁ w₂ h
    exact sub_eq_zero.mp (hTF n hn (w₁ - w₂) (by rw [smul_sub, h, sub_self]))
  let sm : ℚ → V → V := fun q v => (hEx q v).choose
  have hsm : ∀ (q : ℚ) (v : V), q.den • sm q v = q.num • v := fun q v => (hEx q v).choose_spec
  have hsm_char : ∀ (q : ℚ) (v w : V) (a : ℤ) (b : ℕ), 0 < b →
      q = (a : ℚ) / (b : ℚ) → b • w = a • v → sm q v = w := by
    intro q v w a b hb hq hw
    apply hUniq (b * q.den) (Nat.mul_pos hb q.den_pos)
    have hQ : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := by
      have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
      have h1 : (a : ℚ) / (b : ℚ) * (q.den : ℚ) = (q.num : ℚ) := by
        rw [← hq]; exact Rat.mul_den_eq_num q
      have h2 := congrArg (· * (b : ℚ)) h1
      have h3 : (a : ℚ) / (b : ℚ) * (q.den : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := by
        field_simp [hbQ]
      rw [h3] at h2
      exact h2.symm
    have hZ : q.num * (b : ℤ) = a * (q.den : ℤ) := by exact_mod_cast hQ
    calc (b * q.den) • sm q v = b • (q.den • sm q v) := by rw [mul_smul]
      _ = b • (q.num • v) := by rw [hsm]
      _ = ((b : ℤ) * q.num) • v := by rw [← natCast_zsmul, ← mul_zsmul]
      _ = ((q.den : ℤ) * a) • v := by rw [mul_comm (b : ℤ), hZ, mul_comm]
      _ = q.den • (a • v) := by rw [mul_zsmul, natCast_zsmul]
      _ = q.den • (b • w) := by rw [hw]
      _ = (b * q.den) • w := by rw [mul_comm b, mul_smul]
  refine ⟨{
    smul := sm
    one_smul := fun v => hsm_char 1 v v 1 1 Nat.one_pos (by simp) (by simp)
    zero_smul := fun v => hsm_char 0 v 0 0 1 Nat.one_pos (by simp) (by simp)
    smul_zero := fun q => hsm_char q 0 0 q.num q.den q.den_pos (by
      have hdQ : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      rw [eq_div_iff hdQ]; exact Rat.mul_den_eq_num q) (by simp)
    smul_add := fun q v₁ v₂ => by
      apply hUniq q.den q.den_pos
      change q.den • sm q (v₁ + v₂) = q.den • (sm q v₁ + sm q v₂)
      rw [hsm, smul_add, smul_add, hsm, hsm]
    add_smul := fun q₁ q₂ v => by
      have hpos : 0 < q₁.den * q₂.den := Nat.mul_pos q₁.den_pos q₂.den_pos
      apply hsm_char (q₁ + q₂) v (sm q₁ v + sm q₂ v)
        (q₁.num * (q₂.den : ℤ) + q₂.num * (q₁.den : ℤ)) (q₁.den * q₂.den) hpos
      · have h1 : (q₁.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₁.den_nz
        have h2 : (q₂.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₂.den_nz
        have eq1 : q₁ * (q₁.den : ℚ) = (q₁.num : ℚ) := Rat.mul_den_eq_num q₁
        have eq2 : q₂ * (q₂.den : ℚ) = (q₂.num : ℚ) := Rat.mul_den_eq_num q₂
        push_cast
        rw [eq_div_iff (mul_ne_zero h1 h2)]
        calc (q₁ + q₂) * ((q₁.den : ℚ) * (q₂.den : ℚ))
            = (q₁ * (q₁.den : ℚ)) * (q₂.den : ℚ) + (q₂ * (q₂.den : ℚ)) * (q₁.den : ℚ) := by ring
          _ = (q₁.num : ℚ) * (q₂.den : ℚ) + (q₂.num : ℚ) * (q₁.den : ℚ) := by rw [eq1, eq2]
      · calc (q₁.den * q₂.den) • (sm q₁ v + sm q₂ v)
            = q₂.den • (q₁.den • sm q₁ v) + q₁.den • (q₂.den • sm q₂ v) := by
              rw [smul_add, mul_comm q₁.den q₂.den, mul_smul, mul_comm q₂.den q₁.den, mul_smul]
          _ = q₂.den • (q₁.num • v) + q₁.den • (q₂.num • v) := by rw [hsm, hsm]
          _ = ((q₂.den : ℤ) * q₁.num) • v + ((q₁.den : ℤ) * q₂.num) • v := by
              rw [← natCast_zsmul, ← natCast_zsmul, ← mul_zsmul, ← mul_zsmul]
          _ = (q₁.num * (q₂.den : ℤ) + q₂.num * (q₁.den : ℤ)) • v := by
              rw [mul_comm (q₂.den : ℤ), mul_comm (q₁.den : ℤ), ← add_zsmul]
    mul_smul := fun q₁ q₂ v => by
      have hpos : 0 < q₁.den * q₂.den := Nat.mul_pos q₁.den_pos q₂.den_pos
      apply hsm_char (q₁ * q₂) v (sm q₁ (sm q₂ v)) (q₁.num * q₂.num) (q₁.den * q₂.den) hpos
      · have h1 : (q₁.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₁.den_nz
        have h2 : (q₂.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₂.den_nz
        have eq1 : q₁ * (q₁.den : ℚ) = (q₁.num : ℚ) := Rat.mul_den_eq_num q₁
        have eq2 : q₂ * (q₂.den : ℚ) = (q₂.num : ℚ) := Rat.mul_den_eq_num q₂
        push_cast
        rw [eq_div_iff (mul_ne_zero h1 h2)]
        calc q₁ * q₂ * ((q₁.den : ℚ) * (q₂.den : ℚ))
            = (q₁ * (q₁.den : ℚ)) * (q₂ * (q₂.den : ℚ)) := by ring
          _ = (q₁.num : ℚ) * (q₂.num : ℚ) := by rw [eq1, eq2]
      · calc (q₁.den * q₂.den) • sm q₁ (sm q₂ v)
            = q₂.den • (q₁.den • sm q₁ (sm q₂ v)) := by rw [mul_comm q₁.den q₂.den, mul_smul]
          _ = q₂.den • (q₁.num • sm q₂ v) := by rw [hsm]
          _ = (q₁.num * (q₂.den : ℤ)) • sm q₂ v := by
              rw [← natCast_zsmul, ← mul_zsmul, mul_comm (q₂.den : ℤ)]
          _ = q₁.num • (q₂.den • sm q₂ v) := by rw [mul_zsmul, natCast_zsmul]
          _ = q₁.num • (q₂.num • v) := by rw [hsm]
          _ = (q₁.num * q₂.num) • v := by rw [← mul_zsmul] }⟩

lemma divTF_retract (X : Type) [AddCommGroup X] :
    ∃ (ι : divTF X →+ X) (ρ : X →+ divTF X), ρ.comp ι = AddMonoidHom.id (divTF X) := by
  obtain ⟨r₁, hr₁⟩ := extend_hom_of_divisible (isDivisible_torsMaxDiv X)
    (torsMaxDiv X).subtype Subtype.val_injective (AddMonoidHom.id (torsMaxDiv X))
  obtain ⟨r₂, hr₂⟩ := extend_hom_of_divisible (isDivisible_maxDiv X)
    (maxDiv X).subtype Subtype.val_injective (AddMonoidHom.id (maxDiv X))
  let q := QuotientAddGroup.mk' (torsMaxDiv X)
  let s₁Raw : maxDiv X →+ maxDiv X := AddMonoidHom.id (maxDiv X) - (torsMaxDiv X).subtype.comp r₁
  have hs₁_ker : torsMaxDiv X ≤ s₁Raw.ker := by
    intro x hx
    change x - (r₁ x).1 = 0
    have h1 : r₁ x = ⟨x, hx⟩ := DFunLike.congr_fun hr₁ ⟨x, hx⟩
    rw [h1, sub_self]
  let s₁ : divTF X →+ maxDiv X := QuotientAddGroup.lift (torsMaxDiv X) s₁Raw hs₁_ker
  refine ⟨(maxDiv X).subtype.comp s₁, q.comp r₂, ?_⟩
  ext x
  change q (r₂ (s₁Raw x).1) = q x
  have hr2 : r₂ (s₁Raw x).1 = s₁Raw x := DFunLike.congr_fun hr₂ (s₁Raw x)
  rw [hr2]
  change q (x - (r₁ x).1) = q x
  rw [map_sub]
  have hq0 : q (r₁ x).1 = 0 := (QuotientAddGroup.eq_zero_iff _).mpr (r₁ x).2
  rw [hq0, sub_zero]

lemma bGroup_ratModule_divTF (V : Type) [AddCommGroup V] [Module ℚ V] :
    IsDivisible (BGroup V) ∧
    (∀ (n : ℕ), 0 < n → ∀ b : BGroup V, n • b = 0 → b = 0) := by
  constructor
  · intro n hn b
    obtain ⟨g, rfl⟩ := bQuot_surjective V b
    have hnQ : (n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hn
    let g' : V →+ RatModInt :=
      { toFun := fun v => g (((n : ℚ)⁻¹) • v)
        map_zero' := by simp
        map_add' := fun v₁ v₂ => by rw [smul_add, map_add] }
    refine ⟨bQuot V g', ?_⟩
    rw [← map_zsmul]
    congr 1
    ext v
    change n • g (((n : ℚ)⁻¹) • v) = g v
    rw [← map_zsmul, ← Int.cast_smul_eq_zsmul ℚ n, smul_smul, mul_inv_cancel₀ hnQ, one_smul]
  · intro n hn b hb
    obtain ⟨g, rfl⟩ := bQuot_surjective V b
    rw [← map_nsmul, bQuot_eq_zero_iff] at hb
    obtain ⟨h, hh⟩ := hb
    rw [bQuot_eq_zero_iff]
    have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    refine ⟨{ toFun := fun v => h (((n : ℚ)⁻¹) • v)
              map_zero' := by simp
              map_add' := fun v₁ v₂ => by rw [smul_add, map_add] }, ?_⟩
    ext v
    have h1 : ratToModInt (h (((n : ℚ)⁻¹) • v)) = n • g (((n : ℚ)⁻¹) • v) :=
      DFunLike.congr_fun hh (((n : ℚ)⁻¹) • v)
    change ratToModInt (h (((n : ℚ)⁻¹) • v)) = g v
    rw [h1, ← map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ n, smul_smul, mul_inv_cancel₀ hnQ, one_smul]

lemma bGroup_finsupp_rat_equiv (ι : Type) :
    Nonempty (BGroup (ι →₀ ℚ) ≃+ (ι → BGroup ℚ)) := by
  let f : BGroup (ι →₀ ℚ) →+ (ι → BGroup ℚ) :=
    { toFun := fun b i => bMap (Finsupp.singleAddHom i) b
      map_zero' := by ext i; exact map_zero _
      map_add' := fun b₁ b₂ => by ext i; exact map_add _ b₁ b₂ }
  refine ⟨AddEquiv.ofBijective f ⟨?_, ?_⟩⟩
  · intro b₁ b₂ h
    rw [← sub_eq_zero]
    set b := b₁ - b₂
    have hb : f b = 0 := by rw [map_sub, h, sub_self]
    obtain ⟨g, hg⟩ := bQuot_surjective (ι →₀ ℚ) b
    rw [← hg] at hb ⊢
    rw [bQuot_eq_zero_iff]
    have hi : ∀ i : ι, ∃ h_i : ℚ →+ ℚ, piStar ℚ h_i = g.comp (Finsupp.singleAddHom i) := by
      intro i
      have h1 : bQuot ℚ (g.comp (Finsupp.singleAddHom i)) = 0 := congrFun hb i
      exact (bQuot_eq_zero_iff _).mp h1
    let H : (ι →₀ ℚ) →+ ℚ :=
      (Finsupp.lsum ℤ (fun i : ι => (hi i).choose.toIntLinearMap)).toAddMonoidHom
    refine ⟨H, ?_⟩
    apply AddMonoidHom.ext
    intro c
    conv_lhs => rw [← Finsupp.sum_single c]
    conv_rhs => rw [← Finsupp.sum_single c]
    rw [Finsupp.sum, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hHs : H (Finsupp.single i (c i)) = (hi i).choose (c i) := by
      change (Finsupp.lsum ℤ (fun j : ι => (hi j).choose.toIntLinearMap))
        (Finsupp.single i (c i)) = (hi i).choose (c i)
      rw [Finsupp.lsum_single]
      rfl
    change ratToModInt (H (Finsupp.single i (c i))) = g (Finsupp.single i (c i))
    rw [hHs]
    exact DFunLike.congr_fun (hi i).choose_spec (c i)
  · intro b
    choose g hg using fun i : ι => bQuot_surjective ℚ (b i)
    let G : (ι →₀ ℚ) →+ RatModInt :=
      (Finsupp.lsum ℤ (fun i : ι => (g i).toIntLinearMap)).toAddMonoidHom
    refine ⟨bQuot (ι →₀ ℚ) G, ?_⟩
    funext i
    change bQuot ℚ (G.comp (Finsupp.singleAddHom i)) = b i
    rw [← hg i]
    congr 1
    ext q
    change (Finsupp.lsum ℤ (fun j : ι => (g j).toIntLinearMap)) (Finsupp.single i q) = g i q
    rw [Finsupp.lsum_single]
    rfl

lemma card_divTF_lt_card_bGroup (X : Type) [AddCommGroup X] [Nontrivial (divTF X)] :
    Cardinal.mk (divTF X) < Cardinal.mk (divTF (BGroup X)) := by
  obtain ⟨instQ⟩ :=
    nonempty_ratModule_of_divTF (divTF X) (isDivisible_divTF X) (torsionFree_divTF X)
  let : Module ℚ (divTF X) := instQ
  let b := Module.Basis.ofVectorSpace ℚ (divTF X)
  let ι := Module.Basis.ofVectorSpaceIndex ℚ (divTF X)
  have eV : divTF X ≃+ (ι →₀ ℚ) := b.repr.toAddEquiv
  have hι_ne : Nonempty ι := by
    obtain ⟨x, hx⟩ := exists_ne (0 : divTF X)
    by_contra h
    have h0 : ∀ i : ι, False := fun i => h ⟨i⟩
    have : eV x = 0 := by ext i; exact (h0 i).elim
    exact hx (eV.injective (by simpa using this))
  obtain ⟨eB⟩ := bGroup_finsupp_rat_equiv ι
  have eBV : BGroup (divTF X) ≃+ (ι → BGroup ℚ) := (bEquivOfAddEquiv eV.symm).trans eB
  obtain ⟨ι_ret, ρ_ret, hret⟩ := divTF_retract X
  let emb : BGroup (divTF X) →+ BGroup X := bMap ρ_ret
  have hemb_inj : Function.Injective emb := by
    intro a₁ a₂ h
    have h1 : bMap ι_ret (bMap ρ_ret a₁) = bMap ι_ret (bMap ρ_ret a₂) := congrArg (bMap ι_ret) h
    have hcomp : (bMap ι_ret).comp (bMap ρ_ret) = AddMonoidHom.id (BGroup (divTF X)) := by
      rw [← bMap_comp, hret, bMap_id]
    have e1 := DFunLike.congr_fun hcomp a₁
    have e2 := DFunLike.congr_fun hcomp a₂
    change bMap ι_ret (bMap ρ_ret a₁) = a₁ at e1
    change bMap ι_ret (bMap ρ_ret a₂) = a₂ at e2
    rw [← e1, ← e2, h1]
  have ⟨hBV_div, hBV_tf⟩ := bGroup_ratModule_divTF (divTF X)
  have hrange_div : IsDivisible emb.range := by
    rintro n hn ⟨_, a, rfl⟩
    obtain ⟨r, hr⟩ := hBV_div n hn a
    exact ⟨⟨emb r, r, rfl⟩, Subtype.ext (by change n • emb r = emb a; rw [← map_zsmul, hr])⟩
  have hrange_le : emb.range ≤ maxDiv (BGroup X) := le_maxDiv_of_divisible emb.range hrange_div
  let toDivTF : BGroup (divTF X) →+ divTF (BGroup X) :=
    { toFun := fun a => QuotientAddGroup.mk ⟨emb a, hrange_le ⟨a, rfl⟩⟩
      map_zero' := by
        change QuotientAddGroup.mk (⟨emb 0, _⟩ : maxDiv (BGroup X)) = 0
        have h0 : (⟨emb 0, hrange_le ⟨0, rfl⟩⟩ : maxDiv (BGroup X)) = 0 :=
          Subtype.ext (map_zero emb)
        rw [h0]; rfl
      map_add' := fun a₁ a₂ => by
        change QuotientAddGroup.mk (⟨emb (a₁ + a₂), _⟩ : maxDiv (BGroup X)) =
          QuotientAddGroup.mk ⟨emb a₁, _⟩ + QuotientAddGroup.mk ⟨emb a₂, _⟩
        rw [← QuotientAddGroup.mk_add]
        congr 1; ext; exact map_add emb a₁ a₂ }
  have htoDivTF_inj : Function.Injective toDivTF := by
    intro a₁ a₂ h
    rw [← sub_eq_zero]
    set a := a₁ - a₂
    have ha : toDivTF a = 0 := by rw [map_sub, h, sub_self]
    have hmem : (⟨emb a, hrange_le ⟨a, rfl⟩⟩ : maxDiv (BGroup X)) ∈ torsMaxDiv (BGroup X) :=
      (QuotientAddGroup.eq_zero_iff _).mp ha
    obtain ⟨n, hn, hna⟩ := hmem
    have hna' : emb (n • a) = 0 := by rw [map_nsmul]; exact congrArg Subtype.val hna
    exact hBV_tf n hn a (hemb_inj (by rw [hna', map_zero]))
  have hV_card : Cardinal.mk (divTF X) = max (Cardinal.mk ι) Cardinal.aleph0 := by
    rw [Cardinal.mk_congr eV.toEquiv, Cardinal.mk_finsupp_of_infinite', Cardinal.mk_eq_aleph0 ℚ]
  have hBV_card : Cardinal.mk (BGroup (divTF X)) = (Cardinal.mk (BGroup ℚ)) ^ (Cardinal.mk ι) := by
    rw [Cardinal.mk_congr eBV.toEquiv, Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id]
  have hlt : Cardinal.mk (divTF X) < Cardinal.mk (BGroup (divTF X)) := by
    rw [hV_card, hBV_card]
    have hpow : (2 : Cardinal) ^ (max (Cardinal.mk ι) Cardinal.aleph0) ≤
        (Cardinal.mk (BGroup ℚ)) ^ (Cardinal.mk ι) := by
      have h1 : (2 : Cardinal) ^ (Cardinal.aleph0 * Cardinal.mk ι) ≤
          (Cardinal.mk (BGroup ℚ)) ^ (Cardinal.mk ι) := by
        rw [Cardinal.power_mul]
        exact Cardinal.power_le_power_right card_BGroup_rat_ge
      have h2 : max (Cardinal.mk ι) Cardinal.aleph0 = Cardinal.aleph0 * Cardinal.mk ι := by
        have hne : Cardinal.mk ι ≠ 0 := Cardinal.mk_ne_zero_iff.mpr hι_ne
        rw [Cardinal.mul_eq_max_of_aleph0_le_left (le_refl _) hne, max_comm]
      rwa [← h2] at h1
    exact lt_of_lt_of_le (Cardinal.cantor _) hpow
  exact lt_of_lt_of_le hlt (Cardinal.mk_le_of_injective htoDivTF_inj)

lemma divTF_subsingleton_of_mutual_BGroup {T B : Type} [AddCommGroup T] [AddCommGroup B]
    (eTB : T ≃+ BGroup B) (eBT : B ≃+ BGroup T) :
    Subsingleton (divTF T) ∧ Subsingleton (divTF B) := by
  obtain ⟨eDT⟩ := divTF_equiv_of_addEquiv eTB
  obtain ⟨eDB⟩ := divTF_equiv_of_addEquiv eBT
  have hT : Subsingleton (divTF T) := by
    by_contra h
    have : Nontrivial (divTF T) := not_subsingleton_iff_nontrivial.mp h
    have h1 : Cardinal.mk (divTF T) < Cardinal.mk (divTF B) := by
      rw [Cardinal.mk_congr eDB.toEquiv]
      exact card_divTF_lt_card_bGroup T
    have : Nontrivial (divTF B) := by
      have hpos : (1 : Cardinal) < Cardinal.mk (divTF B) :=
        lt_of_le_of_lt (Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero _)) h1
      exact Cardinal.one_lt_iff_nontrivial.mp hpos
    have h2 : Cardinal.mk (divTF B) < Cardinal.mk (divTF T) := by
      rw [Cardinal.mk_congr eDT.toEquiv]
      exact card_divTF_lt_card_bGroup B
    exact lt_asymm h1 h2
  have hB : Subsingleton (divTF B) := by
    by_contra h
    have : Nontrivial (divTF B) := not_subsingleton_iff_nontrivial.mp h
    have h2 : Cardinal.mk (divTF B) < Cardinal.mk (divTF T) := by
      rw [Cardinal.mk_congr eDT.toEquiv]
      exact card_divTF_lt_card_bGroup B
    have : (1 : Cardinal) < Cardinal.mk (divTF T) :=
      lt_of_le_of_lt (Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero _)) h2
    have : Nontrivial (divTF T) := Cardinal.one_lt_iff_nontrivial.mp this
    exact (not_subsingleton_iff_nontrivial.mpr this) hT
  exact ⟨hT, hB⟩

/-- Reusable engine: if G / F is divisible with an element of infinite order and Hom(F, ℤ) is
countable, then BGroup G has nontrivial torsion-free divisible part. -/
lemma nontrivial_divTF_bGroup_of_quot {G : Type} [AddCommGroup G] (F : AddSubgroup G)
    (hFhom : Countable (F →+ ℤ)) (hQ_div : IsDivisible (G ⧸ F))
    (hQ_inf : ∃ w₀ : G ⧸ F, ∀ n : ℕ, 0 < n → n • w₀ ≠ 0) :
    Nontrivial (divTF (BGroup G)) := by
  let Q := G ⧸ F
  obtain ⟨w₀, hw₀⟩ := hQ_inf
  let gZ : ℤ →+ Q :=
    { toFun := fun z => z • w₀
      map_zero' := zero_zsmul w₀
      map_add' := fun a b => add_zsmul w₀ a b }
  obtain ⟨ιQ, hιQ⟩ := extend_hom_of_divisible hQ_div (Int.castAddHom ℚ) Int.cast_injective gZ
  have hιQ_inj : Function.Injective ιQ := by
    intro r₁ r₂ h
    rw [← sub_eq_zero]
    set r := r₁ - r₂
    have hr : ιQ r = 0 := by rw [map_sub, h, sub_self]
    by_contra hr0
    have hnum : r.num ≠ 0 := Rat.num_ne_zero.mpr hr0
    have h1 : ιQ ((r.num : ℤ) : ℚ) = 0 := by
      have hq : r.den • r = (r.num : ℚ) := by
        rw [nsmul_eq_mul, mul_comm]; exact Rat.mul_den_eq_num r
      rw [← hq, map_nsmul, hr, smul_zero]
    have h2 : ιQ ((r.num : ℤ) : ℚ) = r.num • w₀ := DFunLike.congr_fun hιQ r.num
    rw [h1] at h2
    have h3 : r.num.natAbs • w₀ = 0 := by
      rcases Int.natAbs_eq r.num with h' | h'
      · rw [← natCast_zsmul, ← h', ← h2]
      · rw [← natCast_zsmul, show (r.num.natAbs : ℤ) = -r.num by linarith, neg_zsmul, ← h2,
            neg_zero]
    exact hw₀ r.num.natAbs (Int.natAbs_pos.mpr hnum) h3
  obtain ⟨ρQ, hρQ⟩ := extend_hom_of_divisible isDivisible_rat ιQ hιQ_inj (AddMonoidHom.id ℚ)
  let pF : G →+ Q := QuotientAddGroup.mk' F
  let Φ : BGroup ℚ →+ BGroup G := (bMap pF).comp (bMap ρQ)
  have ⟨hBQ_div, hBQ_tf⟩ := bGroup_ratModule_divTF ℚ
  have hΦ_not_tor : ∃ b₀ : BGroup ℚ, ∀ (n : ℕ), 0 < n → n • Φ b₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hexF : F.subtype.range = pF.ker := by
      ext x
      change x ∈ F.subtype.range ↔ QuotientAddGroup.mk x = (0 : Q)
      rw [AddSubgroup.range_subtype, QuotientAddGroup.eq_zero_iff]
    have hkerF : (bMap pF).ker = (bDelta F.subtype pF Subtype.val_injective
        (QuotientAddGroup.mk'_surjective F) hexF).range :=
      (bDelta_range_eq_ker F.subtype pF Subtype.val_injective
        (QuotientAddGroup.mk'_surjective F) hexF).symm
    have hker_pF_count : Countable (bMap pF).ker := by
      rw [hkerF]
      exact (bDelta F.subtype pF Subtype.val_injective
        (QuotientAddGroup.mk'_surjective F) hexF).rangeRestrict_surjective.countable
    have hker_count : Countable Φ.ker := by
      have h1 : Function.Injective (fun x : Φ.ker => (⟨bMap ρQ x.1, x.2⟩ : (bMap pF).ker)) := by
        intro x₁ x₂ h
        ext
        have h2 : bMap ρQ x₁.1 = bMap ρQ x₂.1 := congrArg Subtype.val h
        have hc : (bMap ιQ).comp (bMap ρQ) = AddMonoidHom.id (BGroup ℚ) := by
          rw [← bMap_comp, hρQ, bMap_id]
        have e1 : bMap ιQ (bMap ρQ x₁.1) = x₁.1 := DFunLike.congr_fun hc x₁.1
        have e2 : bMap ιQ (bMap ρQ x₂.1) = x₂.1 := DFunLike.congr_fun hc x₂.1
        rw [← e1, ← e2, h2]
      exact Function.Injective.countable h1
    let ψ : BGroup ℚ → ℕ × Φ.ker := fun b =>
      let n := (hall b).choose
      (n, ⟨n • b, by change Φ (n • b) = 0; rw [map_nsmul]; exact (hall b).choose_spec.2⟩)
    have hψ_inj : Function.Injective ψ := by
      intro b₁ b₂ h
      have hn : (hall b₁).choose = (hall b₂).choose := congrArg Prod.fst h
      have hk : (hall b₁).choose • b₁ = (hall b₂).choose • b₂ :=
        congrArg (fun q : ℕ × Φ.ker => q.2.1) h
      rw [hn] at hk
      exact sub_eq_zero.mp (hBQ_tf _ (hall b₂).choose_spec.1 (b₁ - b₂)
        (by rw [smul_sub, hk, sub_self]))
    have hBQ_count : Countable (BGroup ℚ) := Function.Injective.countable hψ_inj
    exact not_le_of_gt (lt_of_lt_of_le (Cardinal.cantor Cardinal.aleph0) card_BGroup_rat_ge)
      (Cardinal.mk_le_aleph0_iff.mpr hBQ_count)
  obtain ⟨b₀, hb₀⟩ := hΦ_not_tor
  have hΦ_div : IsDivisible Φ.range := by
    rintro n hn ⟨_, b, rfl⟩
    obtain ⟨r, hr⟩ := hBQ_div n hn b
    exact ⟨⟨Φ r, r, rfl⟩, Subtype.ext (by change n • Φ r = Φ b; rw [← map_zsmul, hr])⟩
  have hΦ_le : Φ.range ≤ maxDiv (BGroup G) := le_maxDiv_of_divisible Φ.range hΦ_div
  let z : divTF (BGroup G) := QuotientAddGroup.mk ⟨Φ b₀, hΦ_le ⟨b₀, rfl⟩⟩
  have hz_ne : z ≠ 0 := by
    intro hz0
    have hmem : (⟨Φ b₀, hΦ_le ⟨b₀, rfl⟩⟩ : maxDiv (BGroup G)) ∈ torsMaxDiv (BGroup G) :=
      (QuotientAddGroup.eq_zero_iff _).mp hz0
    obtain ⟨n, hn, hnz⟩ := hmem
    exact hb₀ n hn (congrArg Subtype.val hnz)
  exact ⟨⟨z, 0, hz_ne⟩⟩

/-- Prüfer p-group as a subgroup of RatModInt. -/
def prufer (p : ℕ) [Fact p.Prime] : AddSubgroup RatModInt where
  carrier := {x : RatModInt | ∃ k : ℕ, (p ^ k : ℕ) • x = 0}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨k, hk⟩ ⟨m, hm⟩
    refine ⟨k + m, ?_⟩
    rw [smul_add, pow_add, mul_comm (p ^ k), mul_smul, hk, smul_zero, zero_add,
        mul_comm (p ^ m), mul_smul, hm, smul_zero]
  neg_mem' := by
    rintro x ⟨k, hk⟩
    exact ⟨k, by rw [smul_neg, hk, neg_zero]⟩

lemma isDivisible_prufer (p : ℕ) [Fact p.Prime] : IsDivisible (prufer p) := by
  have hp : p.Prime := Fact.out
  intro n hn ⟨x, k, hk⟩
  obtain ⟨r, hr⟩ : ∃ r : prufer p, n.natAbs • r = ⟨x, k, hk⟩ := by
    have hnpos : 0 < n.natAbs := Int.natAbs_pos.mpr hn
    let e := n.natAbs.factorization p
    let m := n.natAbs / p ^ e
    have hpe_dvd : p ^ e ∣ n.natAbs := Nat.ordProj_dvd n.natAbs p
    have hm_eq : p ^ e * m = n.natAbs := Nat.mul_div_cancel' hpe_dvd
    have hm_not : ¬ p ∣ m := by
      intro hd
      have h1 : p ^ (e + 1) ∣ n.natAbs := by
        rw [pow_succ, ← hm_eq]; exact Nat.mul_dvd_mul_left (p ^ e) hd
      have h2 := (hp.pow_dvd_iff_le_factorization hnpos.ne').mp h1
      omega
    have hcop : Nat.Coprime m (p ^ k) := (hp.coprime_iff_not_dvd.mpr hm_not).symm.pow_right k
    obtain ⟨u, v, huv⟩ := bezout_of_coprime hcop
    let y : RatModInt := u • x
    have hy_k : (p ^ k : ℕ) • y = 0 := by
      change (p ^ k : ℕ) • (u • x) = 0
      rw [← natCast_zsmul, ← mul_zsmul, mul_comm, mul_zsmul, natCast_zsmul, hk, smul_zero]
    have hmy : m • y = x := by
      change m • (u • x) = x
      rw [← natCast_zsmul, ← mul_zsmul, mul_comm (m : ℤ)]
      have h1 : (u * (m : ℤ)) • x = (1 - v * ((p ^ k : ℕ) : ℤ)) • x := by congr 1; linarith
      rw [h1, sub_zsmul, one_zsmul, mul_zsmul, natCast_zsmul, hk, smul_zero]
      abel
    obtain ⟨z, hz⟩ := isDivisible_ratModInt ((p ^ e : ℕ) : ℤ)
      (by exact_mod_cast (pow_pos hp.pos e).ne') y
    rw [natCast_zsmul] at hz
    have hz_mem : z ∈ prufer p := ⟨k + e, by rw [pow_add, mul_smul, hz, hy_k]⟩
    refine ⟨⟨z, hz_mem⟩, ?_⟩
    ext
    change n.natAbs • z = x
    rw [← hm_eq, mul_comm, mul_smul, hz, hmy]
  rcases Int.natAbs_eq n with h | h
  · exact ⟨r, by rw [h, natCast_zsmul, hr]⟩
  · refine ⟨-r, ?_⟩
    rw [show n = -((n.natAbs : ℕ) : ℤ) by linarith, neg_zsmul, smul_neg, neg_neg,
        natCast_zsmul, hr]

lemma prufer_rep (q : ℕ) [Fact q.Prime] (u : prufer q) :
    ∃ (k : ℕ) (a : ℤ), u.1 = ratToModInt ((a : ℚ) / ((q ^ k : ℕ) : ℚ)) := by
  have hq : q.Prime := Fact.out
  rcases u with ⟨u, k, hk⟩
  obtain ⟨r, rfl⟩ := ratToModInt_surjective u
  rw [← map_nsmul, nsmul_eq_mul, ratToModInt_eq_zero_iff] at hk
  obtain ⟨a, ha⟩ := hk
  refine ⟨k, a, ?_⟩
  have hqk : ((q ^ k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_pos hq.pos k).ne'
  change ratToModInt r = ratToModInt ((a : ℚ) / ((q ^ k : ℕ) : ℚ))
  congr 1
  apply mul_left_cancel₀ hqk
  rw [mul_div_cancel₀ _ hqk, ha]

lemma prufer_eq_rat_cross {q : ℕ} (hq : q.Prime) {k₁ k₂ : ℕ} {a₁ a₂ : ℤ}
    (h : ratToModInt ((a₁ : ℚ) / ((q ^ k₁ : ℕ) : ℚ)) =
         ratToModInt ((a₂ : ℚ) / ((q ^ k₂ : ℕ) : ℚ))) :
    ∃ z : ℤ, z * ((q ^ (k₁ + k₂) : ℕ) : ℤ) =
      a₁ * ((q ^ k₂ : ℕ) : ℤ) - a₂ * ((q ^ k₁ : ℕ) : ℤ) := by
  have h0 : ratToModInt ((a₁ : ℚ) / ((q ^ k₁ : ℕ) : ℚ) - (a₂ : ℚ) / ((q ^ k₂ : ℕ) : ℚ)) = 0 := by
    rw [map_sub, h, sub_self]
  obtain ⟨z, hz⟩ := (ratToModInt_eq_zero_iff _).mp h0
  have hq1 : ((q ^ k₁ : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_pos hq.pos k₁).ne'
  have hq2 : ((q ^ k₂ : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_pos hq.pos k₂).ne'
  have h1 := congrArg (· * (((q ^ k₁ : ℕ) : ℚ) * ((q ^ k₂ : ℕ) : ℚ))) hz
  have hQ : (z : ℚ) * ((q ^ (k₁ + k₂) : ℕ) : ℚ) =
      (a₁ : ℚ) * ((q ^ k₂ : ℕ) : ℚ) - (a₂ : ℚ) * ((q ^ k₁ : ℕ) : ℚ) := by
    calc (z : ℚ) * ((q ^ (k₁ + k₂) : ℕ) : ℚ)
        = (z : ℚ) * (((q ^ k₁ : ℕ) : ℚ) * ((q ^ k₂ : ℕ) : ℚ)) := by rw [pow_add, Nat.cast_mul]
      _ = ((a₁ : ℚ) / ((q ^ k₁ : ℕ) : ℚ) - (a₂ : ℚ) / ((q ^ k₂ : ℕ) : ℚ)) *
          (((q ^ k₁ : ℕ) : ℚ) * ((q ^ k₂ : ℕ) : ℚ)) := h1
      _ = (a₁ : ℚ) * ((q ^ k₂ : ℕ) : ℚ) - (a₂ : ℚ) * ((q ^ k₁ : ℕ) : ℚ) := by
          field_simp [hq1, hq2]
  exact ⟨z, by exact_mod_cast hQ⟩

lemma prufer_retract_of_maxDiv_nontrivial {X : Type} [AddCommGroup X]
    [Subsingleton (divTF X)] [Nontrivial (maxDiv X)] :
    ∃ (q : ℕ) (_ : Fact q.Prime) (ιX : prufer q →+ X) (ρX : X →+ prufer q),
      ρX.comp ιX = AddMonoidHom.id (prufer q) := by
  classical
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : maxDiv X)
  have htor : x₀ ∈ torsMaxDiv X := by
    rw [← QuotientAddGroup.eq_zero_iff]; exact Subsingleton.elim _ 0
  obtain ⟨n₀, hn₀, hnx₀⟩ := htor
  have hpos : ∃ k : ℕ, 0 < k ∧ k • x₀ = 0 := ⟨n₀, hn₀, hnx₀⟩
  let d := Nat.find hpos
  have hd : 0 < d ∧ d • x₀ = 0 := Nat.find_spec hpos
  have hd_ne1 : d ≠ 1 := by intro h1; rw [h1, one_smul] at hd; exact hx₀ hd.2
  obtain ⟨q, hq, m, hm⟩ := Nat.exists_prime_and_dvd hd_ne1
  have : Fact q.Prime := ⟨hq⟩
  let y₁ : maxDiv X := m • x₀
  have hy₁_ne : y₁ ≠ 0 := by
    intro h0
    have hm_pos : 0 < m := by
      by_contra h
      have hm0 : m = 0 := by omega
      rw [hm0, mul_zero] at hm
      omega
    have hm_lt : m < d := by have := hq.two_le; nlinarith
    exact Nat.find_min hpos hm_lt ⟨hm_pos, h0⟩
  have hy₁_q : q • y₁ = 0 := by change q • (m • x₀) = 0; rw [← mul_smul, ← hm, hd.2]
  have hdiv_q : ∀ y : maxDiv X, ∃ z : maxDiv X, q • z = y := by
    intro y
    obtain ⟨z, hz⟩ := isDivisible_maxDiv X (q : ℤ) (by exact_mod_cast hq.pos.ne') y
    exact ⟨z, by rwa [natCast_zsmul] at hz⟩
  let yseq : ℕ → maxDiv X := fun k =>
    match k with
    | 0 => 0
    | k + 1 => Nat.rec y₁ (fun _ y => (hdiv_q y).choose) k
  have hy_step : ∀ k : ℕ, q • yseq (k + 1) = yseq k := by
    intro k; cases k with
    | zero => exact hy₁_q
    | succ k => exact (hdiv_q (yseq (k + 1))).choose_spec
  have hy_pow : ∀ k : ℕ, (q ^ k : ℕ) • yseq k = 0 := by
    intro k; induction k with
    | zero => simp [yseq]
    | succ k ih => rw [pow_succ, mul_smul, hy_step k, ih]
  have hstep_iter : ∀ (k d : ℕ), (q ^ d : ℕ) • yseq (k + d) = yseq k := by
    intro k d; induction d with
    | zero => simp
    | succ d ih => rw [pow_succ, mul_smul, show k + (d + 1) = (k + d) + 1 by omega, hy_step, ih]
  have hwd : ∀ (k₁ k₂ : ℕ) (a₁ a₂ : ℤ),
      ratToModInt ((a₁ : ℚ) / ((q ^ k₁ : ℕ) : ℚ)) =
      ratToModInt ((a₂ : ℚ) / ((q ^ k₂ : ℕ) : ℚ)) →
      a₁ • yseq k₁ = a₂ • yseq k₂ := by
    intro k₁ k₂ a₁ a₂ h
    obtain ⟨z, hZ⟩ := prufer_eq_rat_cross hq h
    have hkill : (a₁ * ((q ^ k₂ : ℕ) : ℤ) - a₂ * ((q ^ k₁ : ℕ) : ℤ)) • yseq (k₁ + k₂) = 0 := by
      rw [← hZ, mul_zsmul, natCast_zsmul, hy_pow (k₁ + k₂), smul_zero]
    rw [sub_zsmul, mul_zsmul, mul_zsmul, natCast_zsmul, natCast_zsmul, hstep_iter k₁ k₂,
        show k₁ + k₂ = k₂ + k₁ by omega, hstep_iter k₂ k₁] at hkill
    exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact hkill)
  let hrep := prufer_rep q
  let ιP : prufer q →+ maxDiv X :=
    { toFun := fun u => (hrep u).choose_spec.choose • yseq (hrep u).choose
      map_zero' := by
        have h0 := hwd (hrep 0).choose 0 (hrep 0).choose_spec.choose 0 (by
          rw [← (hrep 0).choose_spec.choose_spec]; simp)
        simpa [yseq] using h0
      map_add' := fun u₁ u₂ => by
        let k₁ := (hrep u₁).choose; let a₁ := (hrep u₁).choose_spec.choose
        let k₂ := (hrep u₂).choose; let a₂ := (hrep u₂).choose_spec.choose
        have hu₁ : u₁.1 = ratToModInt ((a₁ : ℚ) / ((q ^ k₁ : ℕ) : ℚ)) :=
          (hrep u₁).choose_spec.choose_spec
        have hu₂ : u₂.1 = ratToModInt ((a₂ : ℚ) / ((q ^ k₂ : ℕ) : ℚ)) :=
          (hrep u₂).choose_spec.choose_spec
        have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.pos.ne'
        have hsum : (u₁ + u₂).1 =
            ratToModInt (((a₁ * ((q ^ k₂ : ℕ) : ℤ) + a₂ * ((q ^ k₁ : ℕ) : ℤ) : ℤ) : ℚ) /
              ((q ^ (k₁ + k₂) : ℕ) : ℚ)) := by
          change u₁.1 + u₂.1 = _
          rw [hu₁, hu₂, ← map_add]
          congr 1; push_cast [pow_add]; field_simp [hq0]
        have hEq := hwd (hrep (u₁ + u₂)).choose (k₁ + k₂)
          (hrep (u₁ + u₂)).choose_spec.choose
          (a₁ * ((q ^ k₂ : ℕ) : ℤ) + a₂ * ((q ^ k₁ : ℕ) : ℤ))
          (by rw [← (hrep (u₁ + u₂)).choose_spec.choose_spec, hsum])
        rw [hEq, add_zsmul, mul_zsmul, mul_zsmul, natCast_zsmul, natCast_zsmul,
            hstep_iter k₁ k₂, show k₁ + k₂ = k₂ + k₁ by omega, hstep_iter k₂ k₁] }
  have hιP_inj : Function.Injective ιP := by
    intro u₁ u₂ h
    rw [← sub_eq_zero]
    set u := u₁ - u₂
    have hu : ιP u = 0 := by rw [map_sub, h, sub_self]
    by_contra hu_ne
    have hpos_u : ∃ k : ℕ, (q ^ k : ℕ) • u.1 = 0 := u.2
    let m' := Nat.find hpos_u
    have hm_spec : (q ^ m' : ℕ) • u.1 = 0 := Nat.find_spec hpos_u
    have hm_pos : 0 < m' := by
      by_contra h0; have : m' = 0 := by omega
      rw [this, pow_zero, one_smul] at hm_spec; exact hu_ne (Subtype.ext hm_spec)
    let v : prufer q := (q ^ (m' - 1) : ℕ) • u
    have hv_ne : v ≠ 0 := fun hv0 =>
      Nat.find_min hpos_u (show m' - 1 < m' by omega) (congrArg Subtype.val hv0)
    have hv_q : q • v.1 = 0 := by
      change q • ((q ^ (m' - 1) : ℕ) • u.1) = 0
      rw [← mul_smul, mul_comm q, ← pow_succ, show m' - 1 + 1 = m' by omega, hm_spec]
    have hv_mem : v.1 ∈ (jP q).range := by rw [jP_range_eq_ker]; exact hv_q
    obtain ⟨c, hc⟩ := hv_mem
    have hc_ne : c ≠ 0 := fun hc0 => by
      rw [hc0, map_zero] at hc; exact hv_ne (Subtype.ext hc.symm)
    have hιv : ιP v = 0 := by change ιP ((q ^ (m' - 1) : ℕ) • u) = 0; rw [map_nsmul, hu, smul_zero]
    have hιv' : ιP v = (c.val : ℤ) • y₁ := by
      have h1 := hwd (hrep v).choose 1 (hrep v).choose_spec.choose (c.val : ℤ) (by
        rw [← (hrep v).choose_spec.choose_spec, ← hc]
        change ratToModInt ((c.val : ℚ) / (q : ℚ)) = ratToModInt ((c.val : ℚ) / ((q ^ 1 : ℕ) : ℚ))
        simp)
      simpa [ιP, yseq] using h1
    rw [hιv'] at hιv
    have : NeZero q := ⟨hq.pos.ne'⟩
    have hcop : Nat.Coprime c.val q := by
      apply (hq.coprime_iff_not_dvd.mpr ?_).symm
      intro hd'
      have hz0 := Nat.eq_zero_of_dvd_of_lt hd' (ZMod.val_lt c)
      exact hc_ne (by rw [← ZMod.natCast_zmod_val c, hz0, Nat.cast_zero])
    obtain ⟨a, b, hab⟩ := bezout_of_coprime hcop
    have hy1_zero : y₁ = 0 := by
      calc y₁ = (1 : ℤ) • y₁ := (one_zsmul y₁).symm
        _ = (a * (c.val : ℤ) + b * (q : ℤ)) • y₁ := by rw [hab]
        _ = a • ((c.val : ℤ) • y₁) + b • ((q : ℤ) • y₁) := by rw [add_zsmul, mul_zsmul, mul_zsmul]
        _ = 0 := by rw [hιv, natCast_zsmul, hy₁_q, smul_zero, smul_zero, add_zero]
    exact hy₁_ne hy1_zero
  let ιX : prufer q →+ X := (maxDiv X).subtype.comp ιP
  have hιX_inj : Function.Injective ιX := Subtype.val_injective.comp hιP_inj
  obtain ⟨ρX, hρX⟩ := extend_hom_of_divisible (isDivisible_prufer q) ιX hιX_inj
    (AddMonoidHom.id (prufer q))
  exact ⟨q, ⟨hq⟩, ιX, ρX, hρX⟩

noncomputable def bGroupPruferEquiv (q : ℕ) [Fact q.Prime] :
    BGroup (prufer q) ≃+ (prufer q →+ RatModInt) := by
  have hq : q.Prime := Fact.out
  have hpiP : piStar (prufer q) = 0 := by
    ext f u
    change ratToModInt (f u) = 0
    obtain ⟨k, hk⟩ := u.2
    have hf0 : f u = 0 := by
      have h1 : ((q ^ k : ℕ) : ℚ) * f u = 0 := by
        rw [← nsmul_eq_mul, ← map_nsmul, show (q ^ k : ℕ) • u = 0 from Subtype.ext hk, map_zero]
      exact (mul_eq_zero.mp h1).resolve_left (Nat.cast_ne_zero.mpr (pow_pos hq.pos k).ne')
    rw [hf0, map_zero]
  exact AddEquiv.ofBijective
    (QuotientAddGroup.lift (piStar (prufer q)).range (AddMonoidHom.id _) (by
      rintro _ ⟨f, rfl⟩; rw [hpiP]; rfl))
    ⟨by
      intro a b h
      obtain ⟨g₁, rfl⟩ := bQuot_surjective (prufer q) a
      obtain ⟨g₂, rfl⟩ := bQuot_surjective (prufer q) b
      exact congrArg (bQuot (prufer q)) h,
     fun g => ⟨bQuot (prufer q) g, rfl⟩⟩

lemma bGroup_prufer_tf_uncountable (q : ℕ) [Fact q.Prime] :
    (∀ (n : ℕ), 0 < n → ∀ h : BGroup (prufer q), n • h = 0 → h = 0) ∧
    Cardinal.aleph0 < Cardinal.mk (BGroup (prufer q)) := by
  have hq : q.Prime := Fact.out
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.pos.ne'
  let eH := bGroupPruferEquiv q
  constructor
  · intro n hn h hnh
    apply eH.injective
    rw [map_zero]
    have h1 : n • eH h = 0 := by rw [← map_nsmul, hnh, map_zero]
    ext u
    obtain ⟨v, hv⟩ := isDivisible_prufer q (n : ℤ) (by exact_mod_cast hn.ne') u
    rw [natCast_zsmul] at hv
    rw [← hv, map_nsmul]
    exact DFunLike.congr_fun h1 v
  · rw [Cardinal.mk_congr eH.toEquiv]
    let partSum (ε : ℕ → Bool) (k : ℕ) : ℤ :=
      ∑ j ∈ Finset.range k, (if ε j then (1 : ℤ) else 0) * ((q ^ j : ℕ) : ℤ)
    have hps_wd : ∀ (ε : ℕ → Bool) (k₁ k₂ : ℕ) (a₁ a₂ : ℤ),
        ratToModInt ((a₁ : ℚ) / ((q ^ k₁ : ℕ) : ℚ)) =
        ratToModInt ((a₂ : ℚ) / ((q ^ k₂ : ℕ) : ℚ)) →
        ratToModInt (((a₁ * partSum ε k₁ : ℤ) : ℚ) / ((q ^ k₁ : ℕ) : ℚ)) =
        ratToModInt (((a₂ * partSum ε k₂ : ℤ) : ℚ) / ((q ^ k₂ : ℕ) : ℚ)) := by
      intro ε k₁ k₂ a₁ a₂ h
      have hstep_ps : ∀ (k d : ℕ), ((q ^ k : ℕ) : ℤ) ∣ (partSum ε (k + d) - partSum ε k) := by
        intro k d
        have hsub : partSum ε (k + d) - partSum ε k =
            ∑ j ∈ Finset.Ico k (k + d), (if ε j then (1 : ℤ) else 0) * ((q ^ j : ℕ) : ℤ) := by
          simp only [partSum]
          have h1 := Finset.sum_range_add_sum_Ico
            (fun j => (if ε j then (1 : ℤ) else 0) * ((q ^ j : ℕ) : ℤ))
            (show k ≤ k + d by omega)
          linarith
        rw [hsub]
        apply Finset.dvd_sum
        intro j hj
        have hdvdZ : ((q ^ k : ℕ) : ℤ) ∣ ((q ^ j : ℕ) : ℤ) :=
          Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow q (Finset.mem_Ico.mp hj).1)
        exact dvd_mul_of_dvd_right hdvdZ _
      obtain ⟨z, hZ⟩ := prufer_eq_rat_cross hq h
      obtain ⟨c₁, hc₁⟩ := hstep_ps k₁ k₂
      obtain ⟨c₂, hc₂⟩ := hstep_ps k₂ k₁
      rw [← sub_eq_zero, ← map_sub, ratToModInt_eq_zero_iff]
      refine ⟨z * partSum ε (k₁ + k₂) - a₁ * c₁ + a₂ * c₂, ?_⟩
      have hnumZ : (z * partSum ε (k₁ + k₂) - a₁ * c₁ + a₂ * c₂) * ((q ^ (k₁ + k₂) : ℕ) : ℤ) =
          (a₁ * partSum ε k₁) * ((q ^ k₂ : ℕ) : ℤ) -
          (a₂ * partSum ε k₂) * ((q ^ k₁ : ℕ) : ℤ) := by
        have hpow : ((q ^ (k₁ + k₂) : ℕ) : ℤ) = ((q ^ k₁ : ℕ) : ℤ) * ((q ^ k₂ : ℕ) : ℤ) := by
          exact_mod_cast pow_add q k₁ k₂
        have hc₂' : partSum ε (k₁ + k₂) - partSum ε k₂ = ((q ^ k₂ : ℕ) : ℤ) * c₂ := by
          rw [show k₁ + k₂ = k₂ + k₁ by omega]; exact hc₂
        calc (z * partSum ε (k₁ + k₂) - a₁ * c₁ + a₂ * c₂) * ((q ^ (k₁ + k₂) : ℕ) : ℤ)
            = (z * ((q ^ (k₁ + k₂) : ℕ) : ℤ)) * partSum ε (k₁ + k₂) -
              a₁ * (((q ^ k₁ : ℕ) : ℤ) * c₁) * ((q ^ k₂ : ℕ) : ℤ) +
              a₂ * (((q ^ k₂ : ℕ) : ℤ) * c₂) * ((q ^ k₁ : ℕ) : ℤ) := by rw [hpow]; ring
          _ = (a₁ * ((q ^ k₂ : ℕ) : ℤ) - a₂ * ((q ^ k₁ : ℕ) : ℤ)) * partSum ε (k₁ + k₂) -
              a₁ * (partSum ε (k₁ + k₂) - partSum ε k₁) * ((q ^ k₂ : ℕ) : ℤ) +
              a₂ * (partSum ε (k₁ + k₂) - partSum ε k₂) * ((q ^ k₁ : ℕ) : ℤ) := by
                rw [hZ, ← hc₁, ← hc₂']
          _ = (a₁ * partSum ε k₁) * ((q ^ k₂ : ℕ) : ℤ) -
              (a₂ * partSum ε k₂) * ((q ^ k₁ : ℕ) : ℤ) := by ring
      have hnumQ : ((z * partSum ε (k₁ + k₂) - a₁ * c₁ + a₂ * c₂ : ℤ) : ℚ) *
          ((q ^ (k₁ + k₂) : ℕ) : ℚ) =
          ((a₁ * partSum ε k₁ : ℤ) : ℚ) * ((q ^ k₂ : ℕ) : ℚ) -
          ((a₂ * partSum ε k₂ : ℤ) : ℚ) * ((q ^ k₁ : ℕ) : ℚ) := by exact_mod_cast hnumZ
      have hqk12 : ((q ^ (k₁ + k₂) : ℕ) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (pow_pos hq.pos (k₁ + k₂)).ne'
      apply mul_right_cancel₀ hqk12
      rw [hnumQ]
      push_cast [pow_add]
      field_simp [hq0]
    let hrep := prufer_rep q
    let gEps (ε : ℕ → Bool) : prufer q →+ RatModInt :=
      { toFun := fun u => ratToModInt ((((hrep u).choose_spec.choose *
          partSum ε (hrep u).choose : ℤ) : ℚ) / ((q ^ (hrep u).choose : ℕ) : ℚ))
        map_zero' := by
          have h0 := hps_wd ε (hrep 0).choose 0 (hrep 0).choose_spec.choose 0 (by
            rw [← (hrep 0).choose_spec.choose_spec]; simp)
          simpa [partSum] using h0
        map_add' := fun u₁ u₂ => by
          let k₁ := (hrep u₁).choose; let a₁ := (hrep u₁).choose_spec.choose
          let k₂ := (hrep u₂).choose; let a₂ := (hrep u₂).choose_spec.choose
          have hu₁ : u₁.1 = ratToModInt ((a₁ : ℚ) / ((q ^ k₁ : ℕ) : ℚ)) :=
            (hrep u₁).choose_spec.choose_spec
          have hu₂ : u₂.1 = ratToModInt ((a₂ : ℚ) / ((q ^ k₂ : ℕ) : ℚ)) :=
            (hrep u₂).choose_spec.choose_spec
          have hsum : (u₁ + u₂).1 =
              ratToModInt (((a₁ * ((q ^ k₂ : ℕ) : ℤ) + a₂ * ((q ^ k₁ : ℕ) : ℤ) : ℤ) : ℚ) /
                ((q ^ (k₁ + k₂) : ℕ) : ℚ)) := by
            change u₁.1 + u₂.1 = _
            rw [hu₁, hu₂, ← map_add]
            congr 1; push_cast [pow_add]; field_simp [hq0]
          have hEq := hps_wd ε (hrep (u₁ + u₂)).choose (k₁ + k₂)
            (hrep (u₁ + u₂)).choose_spec.choose
            (a₁ * ((q ^ k₂ : ℕ) : ℤ) + a₂ * ((q ^ k₁ : ℕ) : ℤ))
            (by rw [← (hrep (u₁ + u₂)).choose_spec.choose_spec, hsum])
          have h1 := hps_wd ε k₁ (k₁ + k₂) a₁ (a₁ * ((q ^ k₂ : ℕ) : ℤ)) (by
            congr 1; push_cast [pow_add]; field_simp [hq0])
          have h2 := hps_wd ε k₂ (k₁ + k₂) a₂ (a₂ * ((q ^ k₁ : ℕ) : ℤ)) (by
            congr 1; push_cast [pow_add]; field_simp [hq0])
          rw [hEq, h1, h2, ← map_add]
          congr 1; push_cast; ring }
    have hgEps_inj : Function.Injective gEps := by
      classical
      intro ε₁ ε₂ h
      by_contra hne
      have hex : ∃ n : ℕ, ε₁ n ≠ ε₂ n := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      let n := Nat.find hex
      have hn : ε₁ n ≠ ε₂ n := Nat.find_spec hex
      have hlt : ∀ j < n, ε₁ j = ε₂ j := fun j hj => by
        by_contra hne'; exact Nat.find_min hex hj hne'
      let u : prufer q := ⟨ratToModInt (1 / ((q ^ (n + 1) : ℕ) : ℚ)), n + 1, by
        rw [← map_nsmul, nsmul_eq_mul, mul_one_div_cancel
          (Nat.cast_ne_zero.mpr (pow_pos hq.pos (n + 1)).ne')]
        exact (ratToModInt_eq_zero_iff _).mpr ⟨1, by simp⟩⟩
      have hgu1 : gEps ε₁ u = ratToModInt ((partSum ε₁ (n + 1) : ℚ) / ((q ^ (n + 1) : ℕ) : ℚ)) := by
        have h1 := hps_wd ε₁ (hrep u).choose (n + 1) (hrep u).choose_spec.choose 1 (by
          rw [← (hrep u).choose_spec.choose_spec]; simp [u])
        simpa [gEps] using h1
      have hgu2 : gEps ε₂ u = ratToModInt ((partSum ε₂ (n + 1) : ℚ) / ((q ^ (n + 1) : ℕ) : ℚ)) := by
        have h2 := hps_wd ε₂ (hrep u).choose (n + 1) (hrep u).choose_spec.choose 1 (by
          rw [← (hrep u).choose_spec.choose_spec]; simp [u])
        simpa [gEps] using h2
      have heq : gEps ε₁ u = gEps ε₂ u := DFunLike.congr_fun h u
      rw [hgu1, hgu2, ← sub_eq_zero, ← map_sub, ratToModInt_eq_zero_iff] at heq
      obtain ⟨z, hz⟩ := heq
      have hdiff : partSum ε₁ (n + 1) - partSum ε₂ (n + 1) =
          ((if ε₁ n then (1 : ℤ) else 0) - (if ε₂ n then (1 : ℤ) else 0)) * ((q ^ n : ℕ) : ℤ) := by
        simp only [partSum, Finset.sum_range_succ]
        have hpre : ∑ j ∈ Finset.range n, (if ε₁ j then (1 : ℤ) else 0) * ((q ^ j : ℕ) : ℤ) =
            ∑ j ∈ Finset.range n, (if ε₂ j then (1 : ℤ) else 0) * ((q ^ j : ℕ) : ℤ) :=
          Finset.sum_congr rfl fun j hj => by rw [hlt j (Finset.mem_range.mp hj)]
        rw [hpre]; ring
      have hqn1 : ((q ^ (n + 1) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_pos hq.pos (n + 1)).ne'
      have hQ : (z : ℚ) * ((q ^ (n + 1) : ℕ) : ℚ) =
          ((partSum ε₁ (n + 1) - partSum ε₂ (n + 1) : ℤ) : ℚ) := by
        have h1 := congrArg (· * ((q ^ (n + 1) : ℕ) : ℚ)) hz
        rw [h1, Int.cast_sub]
        field_simp [hqn1]
      have hZ : z * ((q ^ (n + 1) : ℕ) : ℤ) =
          ((if ε₁ n then (1 : ℤ) else 0) - (if ε₂ n then (1 : ℤ) else 0)) * ((q ^ n : ℕ) : ℤ) := by
        rw [← hdiff]; exact_mod_cast hQ
      have hqn_ne : ((q ^ n : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (pow_pos hq.pos n).ne'
      have hZ' : z * (q : ℤ) = (if ε₁ n then (1 : ℤ) else 0) - (if ε₂ n then (1 : ℤ) else 0) := by
        apply mul_right_cancel₀ hqn_ne
        rw [mul_assoc, show (q : ℤ) * ((q ^ n : ℕ) : ℤ) = ((q ^ (n + 1) : ℕ) : ℤ) by
          rw [pow_succ', Nat.cast_mul]]
        exact hZ
      cases h1 : ε₁ n <;> cases h2 : ε₂ n
      · exact hn (h1.trans h2.symm)
      · simp [h1, h2] at hZ'
        have : (q : ℤ) ∣ -1 := ⟨z, by linarith⟩
        exact hq.not_dvd_one (Int.natCast_dvd_natCast.mp (dvd_neg.mp this))
      · simp [h1, h2] at hZ'
        have : (q : ℤ) ∣ 1 := ⟨z, by linarith⟩
        exact hq.not_dvd_one (Int.natCast_dvd_natCast.mp this)
      · exact hn (h1.trans h2.symm)
    have hB : Cardinal.mk (ℕ → Bool) = (2 : Cardinal) ^ Cardinal.aleph0 := by
      rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_fintype,
          Fintype.card_bool, Cardinal.mk_nat]
      norm_num
    exact lt_of_lt_of_le (Cardinal.cantor Cardinal.aleph0)
      (hB ▸ Cardinal.mk_le_of_injective hgEps_inj)

lemma prufer_coprime_div (q : ℕ) [Fact q.Prime] {m : ℕ} (hcop : Nat.Coprime m q) :
    (∀ u : prufer q, ∃ v : prufer q, m • v = u) ∧
    (∀ v₁ v₂ : prufer q, m • v₁ = m • v₂ → v₁ = v₂) := by
  have hq : q.Prime := Fact.out
  have hm_pos : 0 < m := by
    by_contra h0; have : m = 0 := by omega
    rw [this, Nat.coprime_zero_left] at hcop; exact hq.ne_one hcop
  constructor
  · intro u
    obtain ⟨v, hv⟩ := isDivisible_prufer q (m : ℤ) (by exact_mod_cast hm_pos.ne') u
    exact ⟨v, by rwa [natCast_zsmul] at hv⟩
  · intro v₁ v₂ h
    have hd : m • (v₁ - v₂) = 0 := by rw [smul_sub, h, sub_self]
    obtain ⟨k, hk⟩ := (v₁ - v₂).2
    obtain ⟨a, b, hab⟩ := bezout_of_coprime (hcop.pow_right k)
    have h0 : v₁ - v₂ = 0 := by
      calc v₁ - v₂ = (1 : ℤ) • (v₁ - v₂) := (one_zsmul _).symm
        _ = (a * (m : ℤ) + b * ((q ^ k : ℕ) : ℤ)) • (v₁ - v₂) := by rw [hab]
        _ = a • ((m : ℤ) • (v₁ - v₂)) + b • (((q ^ k : ℕ) : ℤ) • (v₁ - v₂)) := by
            rw [add_zsmul, mul_zsmul, mul_zsmul]
        _ = 0 := by
            have hk' : (q ^ k : ℕ) • (v₁ - v₂) = 0 := Subtype.ext hk
            rw [natCast_zsmul, hd, smul_zero, zero_add, natCast_zsmul, hk', smul_zero]
    exact sub_eq_zero.mp h0

lemma nontrivial_divTF_bGroup_bGroup_prufer (q : ℕ) [Fact q.Prime] :
    Nontrivial (divTF (BGroup (BGroup (prufer q)))) := by
  have hq : q.Prime := Fact.out
  let H := BGroup (prufer q)
  let eH := bGroupPruferEquiv q
  have ⟨hH_tf, hH_unc⟩ := bGroup_prufer_tf_uncountable q
  let incl : H := eH.symm (prufer q).subtype
  let F : AddSubgroup H := AddSubgroup.zmultiples incl
  let Q_H := H ⧸ F
  have hF_count : Countable F := by
    have hsurj : Function.Surjective (fun z : ℤ => (⟨z • incl, ⟨z, rfl⟩⟩ : F)) := by
      rintro ⟨_, z, rfl⟩; exact ⟨z, rfl⟩
    exact hsurj.countable
  have hFhom_count : Countable (F →+ ℤ) := by
    let inclF : F := ⟨incl, 1, one_zsmul incl⟩
    have hinj : Function.Injective (fun φ : F →+ ℤ => φ inclF) := by
      intro φ₁ φ₂ h
      have h' : φ₁ inclF = φ₂ inclF := h
      ext ⟨_, z, rfl⟩
      have h1 : (⟨z • incl, ⟨z, rfl⟩⟩ : F) = z • inclF := by ext; simp [inclF]
      rw [h1, map_zsmul, map_zsmul, h']
    exact Function.Injective.countable hinj
  have hdiv_cop : ∀ (m : ℕ), Nat.Coprime m q → ∀ h : H, ∃ h' : H, m • h' = h := by
    intro m hcop h
    have ⟨hex, huniq⟩ := prufer_coprime_div q hcop
    let g := eH h
    let g' : prufer q →+ RatModInt :=
      { toFun := fun u => g (hex u).choose
        map_zero' := by
          have h0 : (hex 0).choose = 0 := huniq _ _ ((hex 0).choose_spec.trans (nsmul_zero m).symm)
          rw [h0, map_zero]
        map_add' := fun u₁ u₂ => by
          have h12 : (hex (u₁ + u₂)).choose = (hex u₁).choose + (hex u₂).choose :=
            huniq _ _ (by rw [(hex (u₁ + u₂)).choose_spec, smul_add,
              (hex u₁).choose_spec, (hex u₂).choose_spec])
          rw [h12, map_add] }
    refine ⟨eH.symm g', ?_⟩
    apply eH.injective
    rw [map_nsmul, AddEquiv.apply_symm_apply]
    ext u
    change m • g (hex u).choose = g u
    rw [← map_nsmul, (hex u).choose_spec]
  have hdiv_q_QH : ∀ w : Q_H, ∃ w' : Q_H, q • w' = w := by
    intro w
    obtain ⟨h, rfl⟩ := QuotientAddGroup.mk'_surjective F w
    let g := eH h
    have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.pos.ne'
    have hu1_kill : q • ratToModInt (1 / (q : ℚ)) = 0 := by
      rw [← map_nsmul, nsmul_eq_mul, mul_one_div_cancel hq_ne]
      exact (ratToModInt_eq_zero_iff _).mpr ⟨1, by simp⟩
    let u₁ : prufer q := ⟨ratToModInt (1 / (q : ℚ)), 1, by rw [pow_one]; exact hu1_kill⟩
    have hgu1 : g u₁ ∈ (jP q).range := by
      rw [jP_range_eq_ker]
      change q • g u₁ = 0
      rw [← map_nsmul, show q • u₁ = 0 from Subtype.ext hu1_kill, map_zero]
    obtain ⟨c, hc⟩ := hgu1
    let g₁ : prufer q →+ RatModInt := g - (c.val : ℤ) • (prufer q).subtype
    have hg₁_ker : ∀ v : prufer q, q • v = 0 → g₁ v = 0 := by
      intro v hv
      have hv_mem : v.1 ∈ (jP q).range := by
        rw [jP_range_eq_ker]; exact congrArg Subtype.val hv
      obtain ⟨d, hd⟩ := hv_mem
      have hv_eq : v = (d.val : ℤ) • u₁ := by
        ext
        change v.1 = (d.val : ℤ) • ratToModInt (1 / (q : ℚ))
        rw [← hd, ← map_zsmul, zsmul_eq_mul, Int.cast_natCast, mul_one_div]; rfl
      rw [hv_eq, map_zsmul]
      have h0 : g₁ u₁ = 0 := by
        change g u₁ - (c.val : ℤ) • ratToModInt (1 / (q : ℚ)) = 0
        rw [← hc, ← map_zsmul, zsmul_eq_mul, Int.cast_natCast, mul_one_div]; exact sub_self _
      rw [h0, smul_zero]
    have hlift : ∀ u : prufer q, ∃ v : prufer q, q • v = u := fun u => by
      obtain ⟨v, hv⟩ := isDivisible_prufer q (q : ℤ) (by exact_mod_cast hq.pos.ne') u
      exact ⟨v, by rwa [natCast_zsmul] at hv⟩
    let g' : prufer q →+ RatModInt :=
      { toFun := fun u => g₁ (hlift u).choose
        map_zero' := hg₁_ker _ (hlift 0).choose_spec
        map_add' := fun u₁' u₂' => by
          have hd : q • ((hlift (u₁' + u₂')).choose -
              ((hlift u₁').choose + (hlift u₂').choose)) = 0 := by
            rw [smul_sub, smul_add, (hlift (u₁' + u₂')).choose_spec,
                (hlift u₁').choose_spec, (hlift u₂').choose_spec, sub_self]
          have h0 := hg₁_ker _ hd
          rw [map_sub, map_add, sub_eq_zero] at h0
          exact h0 }
    refine ⟨QuotientAddGroup.mk (eH.symm g'), ?_⟩
    change q • QuotientAddGroup.mk (eH.symm g') = QuotientAddGroup.mk h
    rw [← QuotientAddGroup.mk_nsmul, ← sub_eq_zero, ← QuotientAddGroup.mk_sub,
        QuotientAddGroup.eq_zero_iff]
    refine ⟨-(c.val : ℤ), ?_⟩
    change -(c.val : ℤ) • incl = q • eH.symm g' - h
    apply eH.injective
    rw [map_zsmul, map_sub, map_nsmul, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    ext u
    have h1 : q • g' u = g₁ u := by
      change q • g₁ (hlift u).choose = g₁ u
      rw [← map_nsmul, (hlift u).choose_spec]
    change (-(c.val : ℤ)) • u.1 = q • g' u - g u
    rw [h1]
    change (-(c.val : ℤ)) • u.1 = (g u - (c.val : ℤ) • u.1) - g u
    rw [neg_zsmul]; abel
  have hQH_div : IsDivisible Q_H := by
    intro n hn w
    have hnpos : 0 < n.natAbs := Int.natAbs_pos.mpr hn
    let e := n.natAbs.factorization q
    let m := n.natAbs / q ^ e
    have hm_eq : q ^ e * m = n.natAbs := Nat.mul_div_cancel' (Nat.ordProj_dvd n.natAbs q)
    have hm_cop : Nat.Coprime m q := by
      apply (hq.coprime_iff_not_dvd.mpr ?_).symm
      intro hd
      have h1 : q ^ (e + 1) ∣ n.natAbs := by
        rw [pow_succ, ← hm_eq]; exact Nat.mul_dvd_mul_left (q ^ e) hd
      have h2 := (hq.pow_dvd_iff_le_factorization hnpos.ne').mp h1
      omega
    have hdiv_qe : ∀ (k : ℕ) (w₀ : Q_H), ∃ w' : Q_H, (q ^ k : ℕ) • w' = w₀ := by
      intro k; induction k with
      | zero => intro w₀; exact ⟨w₀, by simp⟩
      | succ k ih =>
        intro w₀; obtain ⟨w₁, hw₁⟩ := hdiv_q_QH w₀; obtain ⟨w₂, hw₂⟩ := ih w₁
        exact ⟨w₂, by rw [pow_succ', mul_smul, hw₂, hw₁]⟩
    obtain ⟨w₁, hw₁⟩ := hdiv_qe e w
    obtain ⟨h₁, rfl⟩ := QuotientAddGroup.mk'_surjective F w₁
    obtain ⟨h₂, hh₂⟩ := hdiv_cop m hm_cop h₁
    have hnat : n.natAbs • (QuotientAddGroup.mk h₂ : Q_H) = w := by
      rw [← hm_eq, mul_smul, ← QuotientAddGroup.mk_nsmul, hh₂]; exact hw₁
    rcases Int.natAbs_eq n with h | h
    · exact ⟨QuotientAddGroup.mk h₂, by rw [h, natCast_zsmul, hnat]⟩
    · refine ⟨-(QuotientAddGroup.mk h₂), ?_⟩
      rw [show n = -((n.natAbs : ℕ) : ℤ) by linarith, neg_zsmul, zsmul_neg, neg_neg,
          natCast_zsmul, hnat]
  have hQH_inf : ∃ w : Q_H, ∀ (n : ℕ), 0 < n → n • w ≠ 0 := by
    by_contra hall
    push Not at hall
    let φ : H → ℕ × F := fun h =>
      let n := (hall (QuotientAddGroup.mk h)).choose
      (n, ⟨n • h, by
        have hnh := (hall (QuotientAddGroup.mk h)).choose_spec.2
        rwa [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hnh⟩)
    have hφ_inj : Function.Injective φ := by
      intro h₁ h₂ heq
      have hn : (hall (QuotientAddGroup.mk h₁)).choose = (hall (QuotientAddGroup.mk h₂)).choose :=
        congrArg Prod.fst heq
      have hf : (hall (QuotientAddGroup.mk h₁)).choose • h₁ =
          (hall (QuotientAddGroup.mk h₂)).choose • h₂ :=
        congrArg (fun p : ℕ × F => p.2.1) heq
      rw [hn] at hf
      exact sub_eq_zero.mp (hH_tf _ (hall (QuotientAddGroup.mk h₂)).choose_spec.1 (h₁ - h₂)
        (by rw [smul_sub, hf, sub_self]))
    have hH_count : Countable H := Function.Injective.countable hφ_inj
    exact not_le_of_gt hH_unc (Cardinal.mk_le_aleph0_iff.mpr hH_count)
  exact nontrivial_divTF_bGroup_of_quot F hFhom_count hQH_div hQH_inf

lemma maxDiv_subsingleton_of_divTF_subsingleton {T B : Type} [AddCommGroup T] [AddCommGroup B]
    (eTB : T ≃+ BGroup B) (eBT : B ≃+ BGroup T)
    (hT : Subsingleton (divTF T)) (hB : Subsingleton (divTF B)) :
    Subsingleton (maxDiv T) ∧ Subsingleton (maxDiv B) := by
  have hKill : ∀ {X : Type} [AddCommGroup X] [Subsingleton (divTF X)],
      Nontrivial (maxDiv X) → Nontrivial (divTF (BGroup (BGroup X))) := by
    intro X _ _ _
    obtain ⟨q, hq, ιX, ρX, hρX⟩ := prufer_retract_of_maxDiv_nontrivial (X := X)
    have : Nontrivial (divTF (BGroup (BGroup (prufer q)))) :=
      nontrivial_divTF_bGroup_bGroup_prufer q
    let embBB : BGroup (BGroup (prufer q)) →+ BGroup (BGroup X) := bMap (bMap ιX)
    have hembBB_inj : Function.Injective embBB := by
      intro a₁ a₂ h
      have hc : (bMap (bMap ρX)).comp (bMap (bMap ιX)) =
          AddMonoidHom.id (BGroup (BGroup (prufer q))) := by
        rw [← bMap_comp, ← bMap_comp, hρX, bMap_id, bMap_id]
      have e1 : bMap (bMap ρX) (embBB a₁) = a₁ := DFunLike.congr_fun hc a₁
      have e2 : bMap (bMap ρX) (embBB a₂) = a₂ := DFunLike.congr_fun hc a₂
      rw [← e1, ← e2, h]
    exact nontrivial_divTF_of_inj_hom embBB hembBB_inj
  have eBBT : BGroup (BGroup T) ≃+ T := (bEquivOfAddEquiv eBT).trans eTB.symm
  have eBBB : BGroup (BGroup B) ≃+ B := (bEquivOfAddEquiv eTB).trans eBT.symm
  obtain ⟨eDT⟩ := divTF_equiv_of_addEquiv eBBT
  obtain ⟨eDB⟩ := divTF_equiv_of_addEquiv eBBB
  have hmaxT : Subsingleton (maxDiv T) := by
    by_contra h
    have : Nontrivial (divTF (BGroup (BGroup T))) := hKill (not_subsingleton_iff_nontrivial.mp h)
    have : Nontrivial (divTF T) := eDT.symm.toEquiv.nontrivial
    exact (not_subsingleton_iff_nontrivial.mpr this) hT
  have hmaxB : Subsingleton (maxDiv B) := by
    by_contra h
    have : Nontrivial (divTF (BGroup (BGroup B))) := hKill (not_subsingleton_iff_nontrivial.mp h)
    have : Nontrivial (divTF B) := eDB.symm.toEquiv.nontrivial
    exact (not_subsingleton_iff_nontrivial.mpr this) hB
  exact ⟨hmaxT, hmaxB⟩

/-! ### Section 9: Z-adic completion, finiteness of T, and main theorem -/

lemma modN_torN_finite (T : Type) [AddCommGroup T]
    (hP : ∀ (p : ℕ) [Fact p.Prime], Finite (ModP T p) ∧ Finite (TorP T p)) :
    ∀ n : ℕ, 0 < n → Finite (ModP T n) ∧ Finite (TorP T n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h1 : n = 1
    · subst h1
      have hsubM : Subsingleton (ModP T 1) := ⟨fun u v => by
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ u
        obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective _ v
        rw [← sub_eq_zero]
        change QuotientAddGroup.mk (x - y) = 0
        rw [QuotientAddGroup.eq_zero_iff]
        exact ⟨x - y, one_smul ℕ (x - y)⟩⟩
      have hsubT : Subsingleton (TorP T 1) := ⟨fun x y => by
        ext
        have hx : 1 • x.1 = 0 := x.2
        have hy : 1 • y.1 = 0 := y.2
        rw [one_smul] at hx hy; rw [hx, hy]⟩
      exact ⟨inferInstance, inferInstance⟩
    · obtain ⟨p, hp, m, rfl⟩ := Nat.exists_prime_and_dvd h1
      have : Fact p.Prime := ⟨hp⟩
      have hm_pos : 0 < m := by
        by_contra h0; have : m = 0 := by omega
        rw [this, mul_zero] at hn; omega
      have hm_lt : m < p * m := by have := hp.two_le; nlinarith
      have ⟨hModM, hTorM⟩ := ih m hm_lt hm_pos
      have ⟨hModP, hTorP⟩ := hP p
      constructor
      · let π : ModP T (p * m) →+ ModP T m :=
          QuotientAddGroup.lift (mulP T (p * m)).range (QuotientAddGroup.mk' (mulP T m).range) (by
            rintro _ ⟨x, rfl⟩
            change QuotientAddGroup.mk ((p * m) • x) = 0
            rw [QuotientAddGroup.eq_zero_iff]
            exact ⟨p • x, by rw [mulP_apply, ← mul_smul, mul_comm m p]⟩)
        have hπ_surj : Function.Surjective π := fun u => by
          obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ u
          exact ⟨QuotientAddGroup.mk x, rfl⟩
        let ψ : ModP T p →+ π.ker :=
          QuotientAddGroup.lift (mulP T p).range
            { toFun := fun x => ⟨QuotientAddGroup.mk (m • x), by
                change QuotientAddGroup.mk (m • x) = (0 : ModP T m)
                rw [QuotientAddGroup.eq_zero_iff]; exact ⟨x, rfl⟩⟩
              map_zero' := by ext; simp
              map_add' := fun x₁ x₂ => by ext; simp [smul_add] }
            (by
              rintro _ ⟨x, rfl⟩
              ext
              change QuotientAddGroup.mk (m • (p • x)) = (0 : ModP T (p * m))
              rw [← mul_smul, mul_comm m p, QuotientAddGroup.eq_zero_iff]
              exact ⟨x, rfl⟩)
        have hψ_surj : Function.Surjective ψ := by
          rintro ⟨u, hu⟩
          obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ u
          obtain ⟨y, hy⟩ := (QuotientAddGroup.eq_zero_iff _).mp hu
          refine ⟨QuotientAddGroup.mk y, ?_⟩
          ext
          change QuotientAddGroup.mk (m • y) = QuotientAddGroup.mk x
          rw [show m • y = x from hy]
        have : Finite π.ker := Finite.of_surjective ψ hψ_surj
        have e := equivProdOfShortExact π.ker.subtype π Subtype.val_injective hπ_surj
          (AddSubgroup.range_subtype π.ker)
        exact Finite.of_equiv _ e.symm
      · let μ : TorP T (p * m) →+ TorP T m :=
          { toFun := fun x => ⟨p • x.1, by
              rw [AddMonoidHom.mem_ker, mulP_apply, ← mul_smul, mul_comm m p]
              exact x.2⟩
            map_zero' := by ext; simp
            map_add' := fun x₁ x₂ => by ext; simp [smul_add] }
        have hker_inj : Function.Injective (fun x : μ.ker =>
            (⟨x.1.1, congrArg Subtype.val x.2⟩ : TorP T p)) := by
          intro x₁ x₂ h
          have h1 : x₁.1.1 = x₂.1.1 := congrArg (fun z : TorP T p => z.1) h
          exact Subtype.ext (Subtype.ext h1)
        have : Finite μ.ker := Finite.of_injective _ hker_inj
        have : Finite μ.range := Finite.of_injective Subtype.val Subtype.val_injective
        have e := equivProdOfShortExact μ.ker.subtype μ.rangeRestrict Subtype.val_injective
          μ.rangeRestrict_surjective (by
            ext x
            change x ∈ μ.ker.subtype.range ↔ μ.rangeRestrict x = 0
            rw [AddSubgroup.range_subtype]
            exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩)
        exact Finite.of_equiv _ e.symm

lemma infDiv_eq_zero_of_maxDiv_subsingleton {T : Type} [AddCommGroup T]
    (hRed : Subsingleton (maxDiv T))
    (hTor : ∀ n : ℕ, 0 < n → Finite (TorP T n)) :
    ∀ x : T, (∀ n : ℕ, 0 < n → ∃ y : T, n • y = x) → x = 0 := by
  classical
  let K : AddSubgroup T :=
    { carrier := {x : T | ∀ n : ℕ, 0 < n → ∃ y : T, n • y = x}
      zero_mem' := fun n _ => ⟨0, nsmul_zero n⟩
      add_mem' := fun hx hy n hn => by
        obtain ⟨a, ha⟩ := hx n hn
        obtain ⟨b, hb⟩ := hy n hn
        exact ⟨a + b, by rw [smul_add, ha, hb]⟩
      neg_mem' := fun hx n hn => by
        obtain ⟨a, ha⟩ := hx n hn
        exact ⟨-a, by rw [smul_neg, ha]⟩ }
  have hK_div : IsDivisible K := by
    intro d hd ⟨x, hx⟩
    let a := d.natAbs
    have ha : 0 < a := Int.natAbs_pos.mpr hd
    let S₁ : Set T := {y : T | a • y = x}
    obtain ⟨y₀, hy₀⟩ := hx a ha
    have hS₁_fin : S₁.Finite := by
      have : Finite (TorP T a) := hTor a ha
      have hinj : Function.Injective (fun y : S₁ => (⟨y.1 - y₀, by
          rw [AddMonoidHom.mem_ker, mulP_apply, smul_sub, y.2, hy₀, sub_self]⟩ : TorP T a)) := by
        intro u₁ u₂ h
        ext
        have h1 : u₁.1 - y₀ = u₂.1 - y₀ := congrArg Subtype.val h
        exact sub_left_inj.mp h1
      exact Set.finite_coe_iff.mp (Finite.of_injective _ hinj)
    have hEx : ∃ y : T, y ∈ S₁ ∧ y ∈ K := by
      by_contra hall
      push Not at hall
      have hbad : ∀ y ∈ S₁, ∃ m : ℕ, 0 < m ∧ ∀ z : T, m • z ≠ y := by
        intro y hy
        have hnk := hall y hy
        change ¬ (∀ n : ℕ, 0 < n → ∃ z : T, n • z = y) at hnk
        push Not at hnk
        exact hnk
      let F := hS₁_fin.toFinset
      let mfn : T → ℕ := fun y => if hy : y ∈ S₁ then (hbad y hy).choose else 1
      let M : ℕ := ∏ y ∈ F, mfn y
      have hM_pos : 0 < M := by
        apply Finset.prod_pos
        intro y _
        simp only [mfn]
        split_ifs with h
        · exact (hbad y h).choose_spec.1
        · exact Nat.one_pos
      obtain ⟨z₀, hz₀⟩ := hx (a * M) (Nat.mul_pos ha hM_pos)
      let ystar : T := M • z₀
      have hystar_S1 : ystar ∈ S₁ := by change a • (M • z₀) = x; rw [← mul_smul, hz₀]
      have hystar_F : ystar ∈ F := hS₁_fin.mem_toFinset.mpr hystar_S1
      obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem mfn hystar_F
      have hm_eq : mfn ystar = (hbad ystar hystar_S1).choose := dif_pos hystar_S1
      apply (hbad ystar hystar_S1).choose_spec.2 (k • z₀)
      rw [← hm_eq, ← mul_smul, ← hk]
    obtain ⟨y, hyS1, hyK⟩ := hEx
    rcases Int.natAbs_eq d with h | h
    · exact ⟨⟨y, hyK⟩, Subtype.ext (by change d • y = x; rw [h, natCast_zsmul]; exact hyS1)⟩
    · refine ⟨-⟨y, hyK⟩, Subtype.ext ?_⟩
      change d • (-y) = x
      rw [show d = -((a : ℕ) : ℤ) by linarith, neg_zsmul, smul_neg, neg_neg, natCast_zsmul]
      exact hyS1
  have hK_le : K ≤ maxDiv T := le_maxDiv_of_divisible K hK_div
  intro x hx
  have hmem : (⟨x, hK_le hx⟩ : maxDiv T) = 0 := Subsingleton.elim _ 0
  exact congrArg Subtype.val hmem

/-- König's lemma for an inverse system of nonempty finite types. -/
lemma koenig_invLim (V : ℕ → Type) (hFin : ∀ k, Finite (V k)) (hNe : ∀ k, Nonempty (V k))
    (f : ∀ k, V (k + 1) → V k) :
    ∃ x : ∀ k, V k, ∀ k, f k (x (k + 1)) = x k := by
  classical
  let iter : ∀ (a b : ℕ), a ≤ b → V b → V a := fun a b =>
    Nat.rec (fun h v => cast (congrArg V (Nat.eq_zero_of_le_zero h).symm) v)
      (fun b ih h v =>
        if h' : a = b + 1 then cast (congrArg V h'.symm) v
        else ih (by omega) (f b v)) b
  have hiter_refl : ∀ (a : ℕ) (h : a ≤ a) (v : V a), iter a a h v = v := by
    intro a h v; cases a with
    | zero => rfl
    | succ a => simp [iter]
  have hiter_step : ∀ (a b : ℕ) (h : a ≤ b) (v : V (b + 1)),
      iter a (b + 1) (Nat.le_succ_of_le h) v = iter a b h (f b v) := by
    intro a b h v
    have hne : a ≠ b + 1 := by omega
    simp [iter, hne]
  have hiter_comp : ∀ (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) (v : V c),
      iter a b hab (iter b c hbc v) = iter a c (le_trans hab hbc) v := by
    intro a b c hab hbc v
    induction c with
    | zero =>
      have ha0 : a = 0 := by omega
      have hb0 : b = 0 := by omega
      subst ha0; subst hb0; simp [hiter_refl]
    | succ c ih =>
      by_cases hbc' : b = c + 1
      · subst hbc'; rw [hiter_refl (c + 1) hbc v]
      · have hbc1 : b ≤ c := by omega
        have hac1 : a ≤ c := le_trans hab hbc1
        rw [hiter_step b c hbc1 v, hiter_step a c hac1 v, ih hbc1 (f c v)]
  have hiter_left : ∀ (a c : ℕ) (h : a + 1 ≤ c) (v : V c),
      f a (iter (a + 1) c h v) = iter a c (le_trans (Nat.le_succ a) h) v := by
    intro a c h v
    have h1 := hiter_comp a (a + 1) c (Nat.le_succ a) h v
    rw [hiter_step a a (le_refl a), hiter_refl] at h1
    exact h1
  let Good (k : ℕ) (u : V k) : Prop := ∀ (m : ℕ) (h : k ≤ m), ∃ v : V m, iter k m h v = u
  have hGood0 : ∃ u : V 0, Good 0 u := by
    apply Classical.byContradiction
    intro hall
    push Not at hall
    let : Fintype (V 0) := Fintype.ofFinite (V 0)
    have hbad : ∀ u : V 0, ∃ m : ℕ, ∀ v : V m, iter 0 m (Nat.zero_le m) v ≠ u := by
      intro u; have hu := hall u; simp only [Good] at hu; push Not at hu
      obtain ⟨m, _, hm⟩ := hu; exact ⟨m, hm⟩
    let M : ℕ := ∑ u : V 0, (hbad u).choose
    obtain ⟨w⟩ := hNe M
    let u₀ : V 0 := iter 0 M (Nat.zero_le M) w
    have hle : (hbad u₀).choose ≤ M :=
      Finset.single_le_sum (f := fun u : V 0 => (hbad u).choose) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ u₀)
    exact (hbad u₀).choose_spec _ (hiter_comp 0 (hbad u₀).choose M (Nat.zero_le _) hle w)
  have hGood_step : ∀ (k : ℕ) (u : V k), Good k u →
      ∃ u' : V (k + 1), f k u' = u ∧ Good (k + 1) u' := by
    intro k u hGu
    apply Classical.byContradiction
    intro hall
    push Not at hall
    let : Fintype (V (k + 1)) := Fintype.ofFinite (V (k + 1))
    have hbad : ∀ u' : V (k + 1), f k u' = u →
        ∃ m : ℕ, ∃ hm : k + 1 ≤ m, ∀ v : V m, iter (k + 1) m hm v ≠ u' := by
      intro u' hu'; have h1 := hall u' hu'; simp only [Good] at h1; push Not at h1; exact h1
    let mfn : V (k + 1) → ℕ := fun u' => if h : f k u' = u then (hbad u' h).choose else k + 1
    let M : ℕ := (k + 1) + ∑ u' : V (k + 1), mfn u'
    obtain ⟨w, hw⟩ := hGu M (by omega)
    let u' : V (k + 1) := iter (k + 1) M (by omega) w
    have hfu' : f k u' = u := by rw [hiter_left k M (by omega) w]; exact hw
    have hle : (hbad u' hfu').choose ≤ M := by
      have h1 : mfn u' ≤ ∑ v' : V (k + 1), mfn v' :=
        Finset.single_le_sum (f := mfn) (fun _ _ => Nat.zero_le _) (Finset.mem_univ u')
      have h2 : mfn u' = (hbad u' hfu').choose := dif_pos hfu'
      omega
    have hm_le := (hbad u' hfu').choose_spec.choose
    exact (hbad u' hfu').choose_spec.choose_spec _
      (hiter_comp (k + 1) (hbad u' hfu').choose M hm_le hle w)
  let seq : ∀ k, {u : V k // Good k u} :=
    Nat.rec ⟨hGood0.choose, hGood0.choose_spec⟩
      (fun k p => ⟨(hGood_step k p.1 p.2).choose, (hGood_step k p.1 p.2).choose_spec.2⟩)
  exact ⟨fun k => (seq k).1, fun k => (hGood_step k (seq k).1 (seq k).2).choose_spec.1⟩

/-- Transition map ModP T (p ^ (k + 1)) →+ ModP T (p ^ k). -/
noncomputable def modPowProj (T : Type) [AddCommGroup T] (p k : ℕ) :
    ModP T (p ^ (k + 1)) →+ ModP T (p ^ k) :=
  QuotientAddGroup.lift (mulP T (p ^ (k + 1))).range
    (QuotientAddGroup.mk' (mulP T (p ^ k)).range) (by
      rintro _ ⟨x, rfl⟩
      change QuotientAddGroup.mk ((p ^ (k + 1) : ℕ) • x) = 0
      rw [pow_succ, mul_smul, QuotientAddGroup.eq_zero_iff]
      exact ⟨p • x, rfl⟩)

/-- p-adic completion of T as the compatible inverse limit of ModP T (p ^ k). -/
def PAdicComp (T : Type) [AddCommGroup T] (p : ℕ) :
    AddSubgroup (∀ k : ℕ, ModP T (p ^ k)) where
  carrier := {x | ∀ k : ℕ, modPowProj T p k (x (k + 1)) = x k}
  zero_mem' := fun k => map_zero (modPowProj T p k)
  add_mem' := fun {x y} hx hy k => by
    change modPowProj T p k (x (k + 1) + y (k + 1)) = x k + y k
    rw [map_add, hx k, hy k]
  neg_mem' := fun {x} hx k => by
    change modPowProj T p k (-x (k + 1)) = -x k
    rw [map_neg, hx k]

abbrev ZAdicComp (T : Type) [AddCommGroup T] : Type :=
  ∀ p : {p : ℕ // p.Prime}, PAdicComp T p.1

noncomputable def zAdicIncl (T : Type) [AddCommGroup T] : T →+ ZAdicComp T :=
  { toFun := fun t p => ⟨fun k => QuotientAddGroup.mk t, fun _ => rfl⟩
    map_zero' := by ext p k; rfl
    map_add' := fun _ _ => by ext p k; rfl }

lemma coprime_div_modP {T : Type} [AddCommGroup T] {m n : ℕ} (hcop : Nat.Coprime m n) :
    (∀ u : ModP T n, ∃ v : ModP T n, m • v = u) ∧
    (∀ v₁ v₂ : ModP T n, m • v₁ = m • v₂ → v₁ = v₂) := by
  obtain ⟨a, b, hab⟩ := bezout_of_coprime hcop
  have hkill : ∀ w : ModP T n, n • w = 0 := by
    intro w
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk'_surjective _ w
    change n • QuotientAddGroup.mk t = 0
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    exact ⟨t, rfl⟩
  have hmul : ∀ w : ModP T n, m • (a • w) = w := by
    intro w
    rw [← natCast_zsmul, ← mul_zsmul, mul_comm (m : ℤ)]
    have h1 : (a * (m : ℤ)) • w = (1 - b * (n : ℤ)) • w := by congr 1; linarith
    rw [h1, sub_zsmul, one_zsmul, mul_zsmul, natCast_zsmul, hkill w, smul_zero]
    abel
  refine ⟨fun u => ⟨a • u, hmul u⟩, fun v₁ v₂ h => ?_⟩
  have hcomm : ∀ w : ModP T n, a • (m • w) = w := fun w => by
    calc a • (m • w) = m • (a • w) := by
          rw [← natCast_zsmul, ← mul_zsmul, mul_comm a, mul_zsmul, natCast_zsmul]
      _ = w := hmul w
  calc v₁ = a • (m • v₁) := (hcomm v₁).symm
    _ = a • (m • v₂) := by rw [h]
    _ = v₂ := hcomm v₂

lemma pAdicComp_coprime_div {T : Type} [AddCommGroup T] {p m : ℕ} (hcop : Nat.Coprime m p) :
    (∀ x : PAdicComp T p, ∃ y : PAdicComp T p, m • y = x) ∧
    (∀ y₁ y₂ : PAdicComp T p, m • y₁ = m • y₂ → y₁ = y₂) := by
  constructor
  · intro x
    have hk : ∀ k : ℕ, ∃ v : ModP T (p ^ k), m • v = x.1 k :=
      fun k => (coprime_div_modP (hcop.pow_right k)).1 (x.1 k)
    let y : PAdicComp T p :=
      ⟨fun k => (hk k).choose, fun k =>
        (coprime_div_modP (hcop.pow_right k)).2 _ _ (by
          rw [← map_nsmul, (hk (k + 1)).choose_spec, x.2 k, (hk k).choose_spec])⟩
    exact ⟨y, Subtype.ext (funext fun k => (hk k).choose_spec)⟩
  · intro y₁ y₂ h
    ext k
    exact (coprime_div_modP (hcop.pow_right k)).2 (y₁.1 k) (y₂.1 k)
      (congrFun (congrArg Subtype.val h) k)

lemma zAdicIncl_equiv (T : Type) [AddCommGroup T]
    (hSolv : IsFactorialSolvable T) (hRed : Subsingleton (maxDiv T))
    (hP : ∀ (p : ℕ) [Fact p.Prime], Finite (ModP T p) ∧ Finite (TorP T p)) :
    Nonempty (T ≃+ ZAdicComp T) := by
  have hNT := modN_torN_finite T hP
  have hinj : Function.Injective (zAdicIncl T) := by
    intro t₁ t₂ h
    rw [← sub_eq_zero]
    set t := t₁ - t₂
    have ht : zAdicIncl T t = 0 := by rw [map_sub, h, sub_self]
    have hprimePow : ∀ (p : ℕ), p.Prime → ∀ k : ℕ, ∃ y : T, (p ^ k : ℕ) • y = t := by
      intro p hp k
      have h0 : (zAdicIncl T t ⟨p, hp⟩).1 k = 0 :=
        congrFun (congrArg Subtype.val (congrFun ht ⟨p, hp⟩)) k
      exact (QuotientAddGroup.eq_zero_iff _).mp h0
    have hcop_mul : ∀ {a b : ℕ}, Nat.Coprime a b →
        (∃ y : T, a • y = t) → (∃ y : T, b • y = t) → ∃ y : T, (a * b) • y = t := by
      rintro a b hcop ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩
      obtain ⟨u, v, huv⟩ := bezout_of_coprime hcop
      refine ⟨u • y₂ + v • y₁, ?_⟩
      calc (a * b) • (u • y₂ + v • y₁)
          = ((a : ℤ) * (b : ℤ)) • (u • y₂ + v • y₁) := by rw [← natCast_zsmul, Nat.cast_mul]
        _ = (u * (a : ℤ)) • (b • y₂) + (v * (b : ℤ)) • (a • y₁) := by
            rw [smul_add, ← natCast_zsmul, ← natCast_zsmul, ← mul_zsmul, ← mul_zsmul,
                ← mul_zsmul, ← mul_zsmul]
            congr 1 <;> (congr 1; ring)
        _ = (u * (a : ℤ) + v * (b : ℤ)) • t := by rw [hy₁, hy₂, add_zsmul]
        _ = t := by rw [huv, one_zsmul]
    have hall : ∀ n : ℕ, 0 < n → ∃ y : T, n • y = t := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro hn
        by_cases h1 : n = 1
        · subst h1; exact ⟨t, one_smul ℕ t⟩
        · obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd h1
          let e := n.factorization p
          let m := n / p ^ e
          have hm_eq : p ^ e * m = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
          have he_pos : 0 < e := by
            have := (hp.pow_dvd_iff_le_factorization hn.ne').mp (pow_one p ▸ hpdvd); omega
          have hpe_gt1 : 1 < p ^ e := by
            calc 1 < p := hp.one_lt
              _ = p ^ 1 := (pow_one p).symm
              _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he_pos
          have hm_pos : 0 < m := by
            by_contra h0
            have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
            rw [hm0, mul_zero] at hm_eq
            exact hn.ne' hm_eq.symm
          have hm_lt : m < n := by nlinarith
          have hm_cop : Nat.Coprime (p ^ e) m := by
            apply (hp.coprime_iff_not_dvd.mpr ?_).pow_left e
            intro hd
            have h2 : p ^ (e + 1) ∣ n := by
              rw [pow_succ, ← hm_eq]; exact Nat.mul_dvd_mul_left (p ^ e) hd
            have h3 := (hp.pow_dvd_iff_le_factorization hn.ne').mp h2
            omega
          rw [← hm_eq]
          exact hcop_mul hm_cop (hprimePow p hp e) (ih m hm_lt hm_pos)
    exact infDiv_eq_zero_of_maxDiv_subsingleton hRed (fun n hn => (hNT n hn).2) t hall
  have hEred : ∀ e : ZAdicComp T, (∀ d : ℕ, 0 < d → ∃ e' : ZAdicComp T, d • e' = e) → e = 0 := by
    intro e he
    ext p k
    obtain ⟨e', he'⟩ := he (p.1 ^ k) (pow_pos p.2.pos k)
    have h1 : (p.1 ^ k : ℕ) • (e' p).1 k = (e p).1 k :=
      congrFun (congrArg Subtype.val (congrFun he' p)) k
    rw [← h1]
    obtain ⟨t, ht⟩ := QuotientAddGroup.mk'_surjective _ ((e' p).1 k)
    rw [← ht]
    change (p.1 ^ k : ℕ) • QuotientAddGroup.mk t = 0
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    exact ⟨t, rfl⟩
  let QZ := ZAdicComp T ⧸ (zAdicIncl T).range
  have hQZ_div : IsDivisible QZ := by
    have hdiv_prime : ∀ (q : ℕ), q.Prime → ∀ w : QZ, ∃ w' : QZ, q • w' = w := by
      intro q hq w
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective _ w
      obtain ⟨a, ha⟩ := QuotientAddGroup.mk'_surjective (mulP T (q ^ 1)).range
        ((y ⟨q, hq⟩).1 1)
      let y' : ZAdicComp T := y - zAdicIncl T a
      have hy'_q1 : (y' ⟨q, hq⟩).1 1 = 0 := by
        change (y ⟨q, hq⟩).1 1 - QuotientAddGroup.mk' (mulP T (q ^ 1)).range a = 0
        rw [← ha, sub_self]
      have hsolve_p : ∀ p : {p : ℕ // p.Prime}, ∃ z : PAdicComp T p.1, q • z = y' p := by
        intro p
        by_cases hpq : p.1 = q
        · have hp_eq : p = ⟨q, hq⟩ := Subtype.ext hpq
          subst hp_eq
          let V : ℕ → Type := fun k =>
            {u : ModP T (q ^ (k + 1)) // q • u = (y' ⟨q, hq⟩).1 (k + 1)}
          have hV_fin : ∀ k, Finite (V k) := fun k => by
            have : Finite (ModP T (q ^ (k + 1))) := (hNT (q ^ (k + 1)) (pow_pos hq.pos (k + 1))).1
            exact Subtype.finite
          have hV_ne : ∀ k, Nonempty (V k) := fun k => by
            obtain ⟨t, ht⟩ := QuotientAddGroup.mk'_surjective _ ((y' ⟨q, hq⟩).1 (k + 1))
            have hproj_iter : ∀ (d : ℕ) (x : PAdicComp T q) (t₀ : T),
                QuotientAddGroup.mk t₀ = x.1 (d + 1) →
                QuotientAddGroup.mk t₀ = (x.1 1 : ModP T (q ^ 1)) := by
              intro d x t₀ ht₀
              induction d with
              | zero => exact ht₀
              | succ d ih => apply ih; rw [← x.2 (d + 1), ← ht₀]; rfl
            have ht1 : (QuotientAddGroup.mk t : ModP T (q ^ 1)) = 0 := by
              rw [hproj_iter k (y' ⟨q, hq⟩) t ht, hy'_q1]
            obtain ⟨s, hs⟩ := (QuotientAddGroup.eq_zero_iff _).mp ht1
            have hqs : q • s = t := by simpa [pow_one] using hs
            refine ⟨⟨QuotientAddGroup.mk s, ?_⟩⟩
            change q • QuotientAddGroup.mk s = (y' ⟨q, hq⟩).1 (k + 1)
            rw [← QuotientAddGroup.mk_nsmul, hqs]
            exact ht
          let trans : ∀ k, V (k + 1) → V k := fun k v =>
            ⟨modPowProj T q (k + 1) v.1, by rw [← map_nsmul, v.2, (y' ⟨q, hq⟩).2 (k + 1)]⟩
          obtain ⟨vseq, hvseq⟩ := koenig_invLim V hV_fin hV_ne trans
          let z : PAdicComp T q :=
            ⟨fun k => modPowProj T q k (vseq k).1, fun k => by
              have h1 : modPowProj T q (k + 1) (vseq (k + 1)).1 = (vseq k).1 :=
                congrArg Subtype.val (hvseq k)
              change modPowProj T q k (modPowProj T q (k + 1) (vseq (k + 1)).1) =
                modPowProj T q k (vseq k).1
              rw [h1]⟩
          refine ⟨z, ?_⟩
          ext k
          cases k with
          | zero =>
            have hsub0 : Subsingleton (ModP T (q ^ 0)) := ⟨fun u₁ u₂ => by
              obtain ⟨x₁, rfl⟩ := QuotientAddGroup.mk'_surjective _ u₁
              obtain ⟨x₂, rfl⟩ := QuotientAddGroup.mk'_surjective _ u₂
              rw [← sub_eq_zero]
              change QuotientAddGroup.mk (x₁ - x₂) = 0
              rw [QuotientAddGroup.eq_zero_iff]
              exact ⟨x₁ - x₂, by simp⟩⟩
            exact Subsingleton.elim _ _
          | succ k =>
            have h1 : modPowProj T q (k + 1) (vseq (k + 1)).1 = (vseq k).1 :=
              congrArg Subtype.val (hvseq k)
            change q • modPowProj T q (k + 1) (vseq (k + 1)).1 = (y' ⟨q, hq⟩).1 (k + 1)
            rw [h1, (vseq k).2]
        · have hcop : Nat.Coprime q p.1 :=
            hq.coprime_iff_not_dvd.mpr fun hd =>
              hpq ((Nat.prime_dvd_prime_iff_eq hq p.2).mp hd).symm
          exact (pAdicComp_coprime_div hcop).1 (y' p)
      let z : ZAdicComp T := fun p => (hsolve_p p).choose
      refine ⟨QuotientAddGroup.mk z, ?_⟩
      change q • QuotientAddGroup.mk z = QuotientAddGroup.mk y
      rw [← QuotientAddGroup.mk_nsmul, ← sub_eq_zero, ← QuotientAddGroup.mk_sub,
          QuotientAddGroup.eq_zero_iff]
      refine ⟨-a, ?_⟩
      rw [map_neg]
      have hqz : q • z = y - zAdicIncl T a := funext fun p => (hsolve_p p).choose_spec
      rw [hqz]; abel
    have hdiv_nat : ∀ (n : ℕ), 0 < n → ∀ w : QZ, ∃ w' : QZ, n • w' = w := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro hn w
        by_cases h1 : n = 1
        · subst h1; exact ⟨w, one_smul ℕ w⟩
        · obtain ⟨q, hq, m, rfl⟩ := Nat.exists_prime_and_dvd h1
          have hm_pos : 0 < m := by
            by_contra h0
            have hm0 : m = 0 := by omega
            rw [hm0, mul_zero] at hn
            omega
          have hm_lt : m < q * m := by have := hq.two_le; nlinarith
          obtain ⟨w₁, hw₁⟩ := hdiv_prime q hq w
          obtain ⟨w₂, hw₂⟩ := ih m hm_lt hm_pos w₁
          exact ⟨w₂, by rw [mul_smul, hw₂, hw₁]⟩
    intro d hd w
    obtain ⟨w', hw'⟩ := hdiv_nat d.natAbs (Int.natAbs_pos.mpr hd) w
    rcases Int.natAbs_eq d with h | h
    · exact ⟨w', by rw [h, natCast_zsmul, hw']⟩
    · refine ⟨-w', ?_⟩
      rw [show d = -((d.natAbs : ℕ) : ℤ) by linarith, neg_zsmul, zsmul_neg, neg_neg,
          natCast_zsmul, hw']
  have hQZ_zero := eq_zero_of_isFactorialSolvable_extension (zAdicIncl T)
    (QuotientAddGroup.mk' (zAdicIncl T).range)
    (QuotientAddGroup.mk'_surjective _)
    (by
      ext y
      change y ∈ (zAdicIncl T).range ↔ QuotientAddGroup.mk y = (0 : QZ)
      rw [QuotientAddGroup.eq_zero_iff])
    hSolv hQZ_div hEred
  have hsurj : Function.Surjective (zAdicIncl T) := fun y =>
    (QuotientAddGroup.eq_zero_iff _).mp (hQZ_zero (QuotientAddGroup.mk y))
  exact ⟨AddEquiv.ofBijective (zAdicIncl T) ⟨hinj, hsurj⟩⟩

lemma pAdicComp_uncountable_of_infinite {T : Type} [AddCommGroup T]
    (p : {p : ℕ // p.Prime})
    (hModFin : ∀ k : ℕ, Finite (ModP T (p.1 ^ k)))
    (hInf : ¬ Finite (PAdicComp T p.1)) :
    Cardinal.aleph0 < Cardinal.mk (PAdicComp T p.1) := by
  classical
  have hExists_vanish : ∀ k : ℕ, ∃ u : PAdicComp T p.1, u ≠ 0 ∧ u.1 k = 0 := by
    intro k
    by_contra hall
    push Not at hall
    have hinj : Function.Injective (fun u : PAdicComp T p.1 => u.1 k) := by
      intro u₁ u₂ h
      dsimp only at h
      rw [← sub_eq_zero]
      by_contra hne
      exact hall (u₁ - u₂) hne (by change u₁.1 k - u₂.1 k = 0; rw [h, sub_self])
    have : Finite (ModP T (p.1 ^ k)) := hModFin k
    exact hInf (Finite.of_injective _ hinj)
  have hExists_step : ∀ k : ℕ, ∃ (u : PAdicComp T p.1) (k' : ℕ),
      k < k' ∧ u.1 k = 0 ∧ u.1 k' ≠ 0 := by
    intro k
    obtain ⟨u, hu_ne, huk⟩ := hExists_vanish k
    have hex : ∃ m : ℕ, u.1 m ≠ 0 := by
      by_contra h0; push Not at h0; exact hu_ne (Subtype.ext (funext h0))
    obtain ⟨m, hm⟩ := hex
    have hlt : k < m := by
      by_contra hle
      have hmk : m ≤ k := by omega
      have hdown : ∀ d : ℕ, u.1 (m + d) = 0 → u.1 m = 0 := by
        intro d; induction d with
        | zero => exact id
        | succ d ih =>
          intro h
          rw [← Nat.add_assoc] at h
          apply ih; rw [← u.2 (m + d), h, map_zero]
      exact hm (hdown (k - m) (by rwa [Nat.add_sub_cancel' hmk]))
    exact ⟨u, m, hlt, huk, hm⟩
  let kseq : ℕ → ℕ := Nat.rec 0 (fun _ k => (hExists_step k).choose_spec.choose)
  let useq : ℕ → PAdicComp T p.1 := fun j => (hExists_step (kseq j)).choose
  have hk_lt : ∀ j, kseq j < kseq (j + 1) :=
    fun j => (hExists_step (kseq j)).choose_spec.choose_spec.1
  have hu_zero : ∀ j, (useq j).1 (kseq j) = 0 :=
    fun j => (hExists_step (kseq j)).choose_spec.choose_spec.2.1
  have hu_ne : ∀ j, (useq j).1 (kseq (j + 1)) ≠ 0 :=
    fun j => (hExists_step (kseq j)).choose_spec.choose_spec.2.2
  have hk_ge : ∀ j, j ≤ kseq j := by
    intro j; induction j with
    | zero => exact Nat.zero_le _
    | succ j ih => have := hk_lt j; omega
  have hu_zero_le : ∀ (j m : ℕ), m ≤ kseq j → (useq j).1 m = 0 := by
    intro j m hm
    have hdown : ∀ d : ℕ, (useq j).1 (m + d) = 0 → (useq j).1 m = 0 := by
      intro d; induction d with
      | zero => exact id
      | succ d ih =>
        intro h
        rw [← Nat.add_assoc] at h
        apply ih; rw [← (useq j).2 (m + d), h, map_zero]
    exact hdown (kseq j - m) (by rw [Nat.add_sub_cancel' hm]; exact hu_zero j)
  let sEps (ε : ℕ → Bool) : PAdicComp T p.1 :=
    ⟨fun m => ∑ j ∈ Finset.range m, if ε j then (useq j).1 m else 0, fun m => by
      rw [map_sum, Finset.sum_range_succ]
      have hlast : modPowProj T p.1 m (if ε m then (useq m).1 (m + 1) else 0) = 0 := by
        split_ifs
        · rw [(useq m).2 m, hu_zero_le m m (hk_ge m)]
        · exact map_zero _
      rw [hlast, add_zero]
      apply Finset.sum_congr rfl
      intro j _; split_ifs
      · exact (useq j).2 m
      · exact map_zero _⟩
  have hsEps_inj : Function.Injective sEps := by
    intro ε₁ ε₂ h
    by_contra hne
    have hex : ∃ j : ℕ, ε₁ j ≠ ε₂ j := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    let j₀ := Nat.find hex
    have hj₀ : ε₁ j₀ ≠ ε₂ j₀ := Nat.find_spec hex
    have hlt : ∀ j < j₀, ε₁ j = ε₂ j := fun j hj => by
      by_contra h'; exact Nat.find_min hex hj h'
    let m := kseq (j₀ + 1)
    have hjm : j₀ < m := lt_of_le_of_lt (hk_ge j₀) (hk_lt j₀)
    have hm_eq : (sEps ε₁).1 m = (sEps ε₂).1 m := congrFun (congrArg Subtype.val h) m
    have hsub : (sEps ε₁).1 m - (sEps ε₂).1 m = 0 := by rw [hm_eq, sub_self]
    have hsum_sub : (sEps ε₁).1 m - (sEps ε₂).1 m =
        ∑ j ∈ Finset.range m,
          ((if ε₁ j then (useq j).1 m else 0) - (if ε₂ j then (useq j).1 m else 0)) := by
      change (∑ j ∈ Finset.range m, _) - (∑ j ∈ Finset.range m, _) = _
      rw [← Finset.sum_sub_distrib]
    rw [hsum_sub] at hsub
    have honly : ∀ j ∈ Finset.range m, j ≠ j₀ →
        (if ε₁ j then (useq j).1 m else 0) - (if ε₂ j then (useq j).1 m else 0) = 0 := by
      intro j _ hne_j
      by_cases hlt' : j < j₀
      · rw [hlt j hlt', sub_self]
      · have hge' : j₀ + 1 ≤ j := by omega
        have hk_mono : ∀ a b, a ≤ b → kseq a ≤ kseq b := by
          intro a b hab
          induction b with
          | zero =>
            have ha0 : a = 0 := by omega
            subst ha0
            exact le_refl _
          | succ b ih =>
            by_cases h' : a = b + 1
            · subst h'; exact le_refl _
            · exact le_trans (ih (by omega)) (le_of_lt (hk_lt b))
        have hzero : (useq j).1 m = 0 := hu_zero_le j m (hk_mono (j₀ + 1) j hge')
        simp [hzero]
    rw [Finset.sum_eq_single j₀ honly (fun hnot => (hnot (Finset.mem_range.mpr hjm)).elim)] at hsub
    cases h1 : ε₁ j₀ <;> cases h2 : ε₂ j₀
    · exact hj₀ (h1.trans h2.symm)
    · simp [h1, h2] at hsub; exact hu_ne j₀ hsub
    · simp [h1, h2] at hsub; exact hu_ne j₀ hsub
    · exact hj₀ (h1.trans h2.symm)
  have hB : Cardinal.mk (ℕ → Bool) = (2 : Cardinal) ^ Cardinal.aleph0 := by
    rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_fintype,
        Fintype.card_bool, Cardinal.mk_nat]
    norm_num
  exact lt_of_lt_of_le (Cardinal.cantor Cardinal.aleph0)
    (hB ▸ Cardinal.mk_le_of_injective hsEps_inj)

lemma pAdicComp_finite {T B : Type} [AddCommGroup T] [AddCommGroup B]
    (eTZ : T ≃+ ZAdicComp T) (eBT : B ≃+ BGroup T) (hDivB : Subsingleton (divTF B))
    (hP : ∀ (p : ℕ) [Fact p.Prime], Finite (ModP T p) ∧ Finite (TorP T p))
    (p : {p : ℕ // p.Prime}) :
    Finite (PAdicComp T p.1) := by
  classical
  have hNT := modN_torN_finite T hP
  have : Fact p.1.Prime := ⟨p.2⟩
  by_contra hInf
  have hP_unc : Cardinal.aleph0 < Cardinal.mk (PAdicComp T p.1) :=
    pAdicComp_uncountable_of_infinite p
      (fun k => (hNT (p.1 ^ k) (pow_pos p.2.pos k)).1) hInf
  let ιP : PAdicComp T p.1 →+ ZAdicComp T :=
    { toFun := fun x q => if h : q = p then h ▸ x else 0
      map_zero' := by
        ext q k
        by_cases h : q = p
        · subst h; simp
        · simp [h]
      map_add' := fun x₁ x₂ => by
        ext q k
        by_cases h : q = p
        · subst h; simp
        · simp [h] }
  let ρP : ZAdicComp T →+ PAdicComp T p.1 :=
    { toFun := fun z => z p, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hretP : ρP.comp ιP = AddMonoidHom.id (PAdicComp T p.1) := by
    ext x k; simp [ιP, ρP]
  have hModP_fin : Finite (ModP (PAdicComp T p.1) p.1) := by
    have : Finite (ModP T p.1) := (hP p.1).1
    let g : ModP T p.1 →+ ModP (PAdicComp T p.1) p.1 :=
      QuotientAddGroup.lift (mulP T p.1).range
        ((QuotientAddGroup.mk' _).comp (ρP.comp eTZ.toAddMonoidHom)) (by
          rintro _ ⟨t, rfl⟩
          change QuotientAddGroup.mk (ρP (eTZ (p.1 • t))) = 0
          rw [map_nsmul, map_nsmul, QuotientAddGroup.eq_zero_iff]
          exact ⟨ρP (eTZ t), rfl⟩)
    have hg_surj : Function.Surjective g := fun u => by
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ u
      refine ⟨QuotientAddGroup.mk (eTZ.symm (ιP x)), ?_⟩
      change QuotientAddGroup.mk (ρP (eTZ (eTZ.symm (ιP x)))) = QuotientAddGroup.mk x
      have h1 : ρP (ιP x) = x := DFunLike.congr_fun hretP x
      rw [eTZ.apply_symm_apply, h1]
    exact Finite.of_surjective g hg_surj
  let : Fintype (ModP (PAdicComp T p.1) p.1) := Fintype.ofFinite _
  let qMod : PAdicComp T p.1 →+ ModP (PAdicComp T p.1) p.1 :=
    QuotientAddGroup.mk' (mulP (PAdicComp T p.1) p.1).range
  have hqMod : Function.Surjective qMod := QuotientAddGroup.mk'_surjective _
  let gen : ModP (PAdicComp T p.1) p.1 → PAdicComp T p.1 := fun u => (hqMod u).choose
  let F : AddSubgroup (PAdicComp T p.1) := AddSubgroup.closure (Set.range gen)
  have hF_count : Countable F := by
    let φ : (ModP (PAdicComp T p.1) p.1 → ℤ) →+ PAdicComp T p.1 :=
      { toFun := fun v => ∑ u, v u • gen u
        map_zero' := by simp
        map_add' := fun v₁ v₂ => by simp only [Pi.add_apply, add_zsmul, Finset.sum_add_distrib] }
    have hF_le : F ≤ φ.range := by
      rw [AddSubgroup.closure_le]
      rintro _ ⟨u, rfl⟩
      refine ⟨fun w => if w = u then (1 : ℤ) else 0, ?_⟩
      change ∑ w, (if w = u then (1 : ℤ) else 0) • gen w = gen u
      simp
    have hrange_count : Countable φ.range := φ.rangeRestrict_surjective.countable
    exact Function.Injective.countable (f := fun x : F => (⟨x.1, hF_le x.2⟩ : φ.range))
      (fun a b h => by
        have h1 : a.1 = b.1 := congrArg (fun z : φ.range => z.1) h
        exact Subtype.ext h1)
  have hFhom_count : Countable (F →+ ℤ) := by
    let genF : ModP (PAdicComp T p.1) p.1 → F := fun u =>
      ⟨gen u, AddSubgroup.subset_closure ⟨u, rfl⟩⟩
    have hinj : Function.Injective (fun (ψ : F →+ ℤ) (u : ModP (PAdicComp T p.1) p.1) =>
        ψ (genF u)) := by
      intro ψ₁ ψ₂ h
      rw [← sub_eq_zero]
      set ψ := ψ₁ - ψ₂
      have hψ : ∀ u, ψ (genF u) = 0 := fun u => by
        have h1 : ψ₁ (genF u) = ψ₂ (genF u) := congrFun h u
        change ψ₁ (genF u) - ψ₂ (genF u) = 0
        rw [h1, sub_self]
      ext ⟨x, hx⟩
      have hle : F ≤ AddSubgroup.map F.subtype ψ.ker := by
        rw [AddSubgroup.closure_le]
        rintro _ ⟨u, rfl⟩
        exact ⟨genF u, hψ u, rfl⟩
      obtain ⟨⟨y, hy⟩, hyker, hyx⟩ := hle hx
      have heq : (⟨y, hy⟩ : F) = ⟨x, hx⟩ := Subtype.ext hyx
      rw [← heq]; exact hyker
    exact Function.Injective.countable hinj
  let Qp := PAdicComp T p.1 ⧸ F
  have hQp_div : IsDivisible Qp := by
    have hdiv_p : ∀ w : Qp, ∃ w' : Qp, p.1 • w' = w := by
      intro w
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective F w
      have hmem : x - gen (qMod x) ∈ (mulP (PAdicComp T p.1) p.1).range := by
        rw [← QuotientAddGroup.eq_zero_iff]
        change qMod (x - gen (qMod x)) = 0
        rw [map_sub, (hqMod (qMod x)).choose_spec, sub_self]
      obtain ⟨y, hy⟩ := hmem
      refine ⟨QuotientAddGroup.mk y, ?_⟩
      change p.1 • QuotientAddGroup.mk y = QuotientAddGroup.mk x
      rw [← QuotientAddGroup.mk_nsmul, ← sub_eq_zero, ← QuotientAddGroup.mk_sub,
          QuotientAddGroup.eq_zero_iff]
      have heq : p.1 • y - x = -gen (qMod x) := by
        have h1 : p.1 • y = x - gen (qMod x) := hy; rw [h1]; abel
      rw [heq]
      exact neg_mem (AddSubgroup.subset_closure ⟨qMod x, rfl⟩)
    intro n hn w
    have hnpos : 0 < n.natAbs := Int.natAbs_pos.mpr hn
    let e := n.natAbs.factorization p.1
    let m := n.natAbs / p.1 ^ e
    have hm_eq : p.1 ^ e * m = n.natAbs := Nat.mul_div_cancel' (Nat.ordProj_dvd n.natAbs p.1)
    have hm_cop : Nat.Coprime m p.1 := by
      apply (p.2.coprime_iff_not_dvd.mpr ?_).symm
      intro hd
      have h1 : p.1 ^ (e + 1) ∣ n.natAbs := by
        rw [pow_succ, ← hm_eq]; exact Nat.mul_dvd_mul_left (p.1 ^ e) hd
      have h2 := (p.2.pow_dvd_iff_le_factorization hnpos.ne').mp h1
      omega
    have hdiv_pe : ∀ (k : ℕ) (w₀ : Qp), ∃ w' : Qp, (p.1 ^ k : ℕ) • w' = w₀ := by
      intro k; induction k with
      | zero => intro w₀; exact ⟨w₀, by simp⟩
      | succ k ih =>
        intro w₀; obtain ⟨w₁, hw₁⟩ := hdiv_p w₀; obtain ⟨w₂, hw₂⟩ := ih w₁
        exact ⟨w₂, by rw [pow_succ', mul_smul, hw₂, hw₁]⟩
    obtain ⟨w₁, hw₁⟩ := hdiv_pe e w
    obtain ⟨x₁, rfl⟩ := QuotientAddGroup.mk'_surjective F w₁
    obtain ⟨x₂, hx₂⟩ := (pAdicComp_coprime_div hm_cop).1 x₁
    have hnat : n.natAbs • (QuotientAddGroup.mk x₂ : Qp) = w := by
      rw [← hm_eq, mul_smul, ← QuotientAddGroup.mk_nsmul, hx₂]; exact hw₁
    rcases Int.natAbs_eq n with h | h
    · exact ⟨QuotientAddGroup.mk x₂, by rw [h, natCast_zsmul, hnat]⟩
    · refine ⟨-(QuotientAddGroup.mk x₂), ?_⟩
      rw [show n = -((n.natAbs : ℕ) : ℤ) by linarith, neg_zsmul, zsmul_neg, neg_neg,
          natCast_zsmul, hnat]
  have hTorP_fin : ∀ (m : ℕ), 0 < m → Finite (TorP (PAdicComp T p.1) m) := by
    intro m hm
    have : Finite (TorP T m) := (hNT m hm).2
    have hinj : Function.Injective (fun x : TorP (PAdicComp T p.1) m =>
        (⟨eTZ.symm (ιP x.1), by
          rw [AddMonoidHom.mem_ker, mulP_apply, ← map_nsmul, ← map_nsmul]
          have hx : m • x.1 = 0 := x.2
          rw [hx, map_zero, map_zero]⟩ : TorP T m)) := by
      intro x₁ x₂ h
      ext
      have h2 : ιP x₁.1 = ιP x₂.1 := eTZ.symm.injective (congrArg Subtype.val h)
      have e1 : ρP (ιP x₁.1) = x₁.1 := DFunLike.congr_fun hretP x₁.1
      have e2 : ρP (ιP x₂.1) = x₂.1 := DFunLike.congr_fun hretP x₂.1
      rw [← e1, ← e2, h2]
    exact Finite.of_injective _ hinj
  have hQp_inf : ∃ w : Qp, ∀ (m : ℕ), 0 < m → m • w ≠ 0 := by
    by_contra hall
    push Not at hall
    have hFiber_count : ∀ (m : ℕ) (f : F), 0 < m →
        Countable {x : PAdicComp T p.1 // m • x = f.1} := by
      intro m f hm
      by_cases hne : Nonempty {x : PAdicComp T p.1 // m • x = f.1}
      · obtain ⟨⟨x₀, hx₀⟩⟩ := hne
        have : Finite (TorP (PAdicComp T p.1) m) := hTorP_fin m hm
        have hinj : Function.Injective (fun x : {x : PAdicComp T p.1 // m • x = f.1} =>
            (⟨x.1 - x₀, by rw [AddMonoidHom.mem_ker, mulP_apply, smul_sub, x.2, hx₀, sub_self]⟩ :
              TorP (PAdicComp T p.1) m)) := by
          intro a b h
          have h1 : a.1 - x₀ = b.1 - x₀ := congrArg Subtype.val h
          exact Subtype.ext (sub_left_inj.mp h1)
        exact Function.Injective.countable hinj
      · have : Subsingleton {x : PAdicComp T p.1 // m • x = f.1} :=
          ⟨fun a _ => (hne ⟨a⟩).elim⟩
        infer_instance
    let idx := Σ (m : {m : ℕ // 0 < m}) (f : F), {x : PAdicComp T p.1 // m.1 • x = f.1}
    have : Countable idx := by
      have : ∀ (m : {m : ℕ // 0 < m}) (f : F),
          Countable {x : PAdicComp T p.1 // m.1 • x = f.1} := fun m f => hFiber_count m.1 f m.2
      infer_instance
    have hsurj : Function.Surjective (fun t : idx => t.2.2.1) := by
      intro x
      obtain ⟨m, hm, hmx⟩ := hall (QuotientAddGroup.mk x)
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hmx
      exact ⟨⟨⟨m, hm⟩, ⟨m • x, hmx⟩, ⟨x, rfl⟩⟩, rfl⟩
    exact not_le_of_gt hP_unc (Cardinal.mk_le_aleph0_iff.mpr hsurj.countable)
  have : Nontrivial (divTF (BGroup (PAdicComp T p.1))) :=
    nontrivial_divTF_bGroup_of_quot F hFhom_count hQp_div hQp_inf
  let embB : BGroup (PAdicComp T p.1) →+ B :=
    eBT.symm.toAddMonoidHom.comp (bMap (ρP.comp eTZ.toAddMonoidHom))
  have hembB_inj : Function.Injective embB := by
    intro a₁ a₂ h
    have h1 := eBT.symm.injective h
    have hcomp : (ρP.comp eTZ.toAddMonoidHom).comp (eTZ.symm.toAddMonoidHom.comp ιP) =
        AddMonoidHom.id (PAdicComp T p.1) := by
      ext x k
      change (ρP (eTZ (eTZ.symm (ιP x)))).1 k = x.1 k
      rw [eTZ.apply_symm_apply]
      exact congrFun (congrArg Subtype.val (DFunLike.congr_fun hretP x)) k
    have hc : (bMap (eTZ.symm.toAddMonoidHom.comp ιP)).comp
        (bMap (ρP.comp eTZ.toAddMonoidHom)) = AddMonoidHom.id (BGroup (PAdicComp T p.1)) := by
      rw [← bMap_comp, hcomp, bMap_id]
    have e1 := DFunLike.congr_fun hc a₁
    have e2 := DFunLike.congr_fun hc a₂
    change bMap _ (bMap _ a₁) = a₁ at e1
    change bMap _ (bMap _ a₂) = a₂ at e2
    rw [← e1, ← e2, h1]
  have hntB : Nontrivial (divTF B) := nontrivial_divTF_of_inj_hom embB hembB_inj
  exact (not_subsingleton_iff_nontrivial.mpr hntB) hDivB

lemma zAdicComp_finite {T B : Type} [AddCommGroup T] [AddCommGroup B]
    (eTZ : T ≃+ ZAdicComp T) (eBT : B ≃+ BGroup T) (hDivB : Subsingleton (divTF B))
    (hP : ∀ (p : ℕ) [Fact p.Prime], Finite (ModP T p) ∧ Finite (TorP T p)) :
    Finite (ZAdicComp T) := by
  classical
  have hEachFin : ∀ p : {p : ℕ // p.Prime}, Finite (PAdicComp T p.1) :=
    fun p => pAdicComp_finite eTZ eBT hDivB hP p
  let S : Set {p : ℕ // p.Prime} := {p | Nontrivial (PAdicComp T p.1)}
  have hS_fin : S.Finite := by
    by_contra hS_inf
    let D : AddSubgroup (ZAdicComp T) :=
      { carrier := {x | {p : {p : ℕ // p.Prime} | x p ≠ 0}.Finite}
        zero_mem' := by simp
        add_mem' := fun {x y} hx hy => by
          apply (hx.union hy).subset
          intro p hp
          by_contra hnot
          have h1 : x p = 0 := by by_contra h; exact hnot (Or.inl h)
          have h2 : y p = 0 := by by_contra h; exact hnot (Or.inr h)
          exact hp (by change x p + y p = 0; rw [h1, h2, add_zero])
        neg_mem' := fun {x} hx => by simpa using hx }
    have hD_hom0 : ∀ f : D →+ ℤ, f = 0 := by
      intro f
      ext ⟨x, hx⟩
      let F := hx.toFinset
      have hord : ∀ p : {p : ℕ // p.Prime}, ∃ n : ℕ, 0 < n ∧ n • (x p) = 0 := by
        intro p
        have : Finite (PAdicComp T p.1) := hEachFin p
        exact ⟨addOrderOf (x p), addOrderOf_pos (x p), addOrderOf_nsmul_eq_zero (x p)⟩
      let N : ℕ := ∏ p ∈ F, (hord p).choose
      have hN_pos : 0 < N := Finset.prod_pos fun p _ => (hord p).choose_spec.1
      have hNx : N • (⟨x, hx⟩ : D) = 0 := by
        ext p k
        change (N • x p).1 k = 0
        by_cases hp : x p = 0
        · rw [hp, smul_zero]; rfl
        · obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun q => (hord q).choose)
            (hx.mem_toFinset.mpr hp)
          have h0 : N • x p = 0 := by
            change (∏ i ∈ F, (hord i).choose) • x p = 0
            rw [hc, mul_comm, mul_smul, (hord p).choose_spec.2, smul_zero]
          rw [h0]; rfl
      have hfN : (N : ℤ) * f ⟨x, hx⟩ = 0 := by
        rw [← nsmul_eq_mul, ← map_nsmul, hNx, map_zero]
      exact (mul_eq_zero.mp hfN).resolve_left (Nat.cast_ne_zero.mpr hN_pos.ne')
    have hDhom_count : Countable (D →+ ℤ) := by
      have : Subsingleton (D →+ ℤ) := ⟨fun f₁ f₂ => by rw [hD_hom0 f₁, hD_hom0 f₂]⟩
      infer_instance
    let Q := ZAdicComp T ⧸ D
    let u₀ : ZAdicComp T := fun p =>
      if h : Nontrivial (PAdicComp T p.1) then (exists_ne (0 : PAdicComp T p.1)).choose else 0
    have hu₀_notD : u₀ ∉ D := fun huD => hS_inf (huD.subset fun p hp => by
      have hnt : Nontrivial (PAdicComp T p.1) := hp
      change (if h : Nontrivial (PAdicComp T p.1) then
        (exists_ne (0 : PAdicComp T p.1)).choose else 0) ≠ 0
      rw [dif_pos hnt]
      exact (exists_ne (0 : PAdicComp T p.1)).choose_spec)
    have hQ_tf : ∀ (m : ℕ), 0 < m → ∀ w : Q, m • w = 0 → w = 0 := by
      intro m hm w hw
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective D w
      change QuotientAddGroup.mk x = 0
      rw [QuotientAddGroup.eq_zero_iff]
      change m • QuotientAddGroup.mk x = 0 at hw
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hw
      have hfin_le : {p : {p : ℕ // p.Prime} | p.1 ≤ m}.Finite :=
        (Set.finite_Iic m).preimage Subtype.val_injective.injOn
      apply (hw.union hfin_le).subset
      intro p hp
      by_contra hnot
      have hm0 : m • x p = 0 := by by_contra h; exact hnot (Or.inl h)
      have hgt : m < p.1 := by have : ¬ p.1 ≤ m := fun h => hnot (Or.inr h); omega
      have hcop : Nat.Coprime m p.1 :=
        (p.2.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hm hgt)).symm
      exact hp ((pAdicComp_coprime_div hcop).2 (x p) 0 (hm0.trans (nsmul_zero m).symm))
    have hQ_div : IsDivisible Q := by
      have hdiv_nat : ∀ (m : ℕ), 0 < m → ∀ w : Q, ∃ w' : Q, m • w' = w := by
        intro m hm w
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective D w
        let y : ZAdicComp T := fun p =>
          if h : m < p.1 then
            ((pAdicComp_coprime_div
              (p.2.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hm h)).symm).1 (x p)).choose
          else 0
        refine ⟨QuotientAddGroup.mk y, ?_⟩
        change m • QuotientAddGroup.mk y = QuotientAddGroup.mk x
        rw [← QuotientAddGroup.mk_nsmul, ← sub_eq_zero, ← QuotientAddGroup.mk_sub,
            QuotientAddGroup.eq_zero_iff]
        have hfin_le : {p : {p : ℕ // p.Prime} | p.1 ≤ m}.Finite :=
          (Set.finite_Iic m).preimage Subtype.val_injective.injOn
        apply hfin_le.subset
        intro p hp
        by_contra hnot
        have hnot' : ¬ p.1 ≤ m := hnot
        have hgt : m < p.1 := by omega
        have h1 : m • y p = x p := by
          simp only [y, dif_pos hgt]
          exact ((pAdicComp_coprime_div
            (p.2.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hm hgt)).symm).1
            (x p)).choose_spec
        exact hp (by change m • y p - x p = 0; rw [h1, sub_self])
      intro d hd w
      obtain ⟨w', hw'⟩ := hdiv_nat d.natAbs (Int.natAbs_pos.mpr hd) w
      rcases Int.natAbs_eq d with h | h
      · exact ⟨w', by rw [h, natCast_zsmul, hw']⟩
      · refine ⟨-w', ?_⟩
        rw [show d = -((d.natAbs : ℕ) : ℤ) by linarith, neg_zsmul, zsmul_neg, neg_neg,
            natCast_zsmul, hw']
    have hQ_inf : ∃ w₀ : Q, ∀ m : ℕ, 0 < m → m • w₀ ≠ 0 :=
      ⟨QuotientAddGroup.mk u₀, fun m hm h0 =>
        hu₀_notD ((QuotientAddGroup.eq_zero_iff _).mp (hQ_tf m hm _ h0))⟩
    have : Nontrivial (divTF (BGroup (ZAdicComp T))) :=
      nontrivial_divTF_bGroup_of_quot D hDhom_count hQ_div hQ_inf
    let embB : BGroup (ZAdicComp T) →+ B :=
      eBT.symm.toAddMonoidHom.comp (bEquivOfAddEquiv eTZ).toAddMonoidHom
    have hntB : Nontrivial (divTF B) :=
      nontrivial_divTF_of_inj_hom embB (eBT.symm.injective.comp (bEquivOfAddEquiv eTZ).injective)
    exact (not_subsingleton_iff_nontrivial.mpr hntB) hDivB
  have : Finite S := hS_fin
  have hinj : Function.Injective (fun (z : ZAdicComp T) (p : S) => z p.1) := by
    intro z₁ z₂ h
    funext p
    by_cases hp : p ∈ S
    · exact congrFun h ⟨p, hp⟩
    · have : Subsingleton (PAdicComp T p.1) := not_nontrivial_iff_subsingleton.mp hp
      exact Subsingleton.elim _ _
  exact Finite.of_injective _ hinj

theorem main_proof :
    ∀ (M : Type) [AddCommGroup M], IsDerivedReflexive M ↔ IsPseudoCoherent M := by
  intro M _
  rw [isPseudoCoherent_iff_finite]
  constructor
  · intro hM
    obtain ⟨r, ⟨eM⟩, ⟨eB⟩⟩ := derivedReflexive_split hM
    let T := BGroup (BGroup M)
    let B := BGroup M
    have hP : ∀ (p : ℕ) [Fact p.Prime], Finite (ModP T p) ∧ Finite (TorP T p) := fun p _ =>
      let h := derivedReflexive_modP_finite hM p
      ⟨h.2.2.2.1, h.2.2.2.2⟩
    have ⟨hDivT, hDivB⟩ := divTF_subsingleton_of_mutual_BGroup (AddEquiv.refl T) eB
    have ⟨hMaxT, _⟩ := maxDiv_subsingleton_of_divTF_subsingleton (AddEquiv.refl T) eB hDivT hDivB
    obtain ⟨eTZ⟩ := zAdicIncl_equiv T (isFactorialSolvable_BGroup B) hMaxT hP
    have hFinZ : Finite (ZAdicComp T) := zAdicComp_finite eTZ eB hDivB hP
    have hFinT : Finite T := Finite.of_equiv _ eTZ.symm.toEquiv
    have : Module.Finite ℤ T := Module.Finite.of_finite
    have : Module.Finite ℤ (T × (Fin r → ℤ)) := inferInstance
    let eLin : (T × (Fin r → ℤ)) ≃ₗ[ℤ] M :=
      { toFun := eM.symm
        invFun := eM
        left_inv := eM.apply_symm_apply
        right_inv := eM.symm_apply_apply
        map_add' := map_add eM.symm
        map_smul' := fun n x => map_zsmul eM.symm n x }
    exact Module.Finite.equiv eLin
  · exact isDerivedReflexive_of_finite M

end Mo360422Proof

theorem OMA.solution : type_of% @OMA.S_mo_360422.main :=
  Mo360422Proof.main_proof
