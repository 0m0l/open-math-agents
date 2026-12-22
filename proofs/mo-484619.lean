import OMAStatements.S_mo_484619

/-!
# Proof of OMA.S_mo_484619.main

Complete resolution of MO 484619:
- Constructs uniformizers and proves degreewise `R`-freeness and the quasi-isomorphism
  `koszulAug : koszulRes R π ⟶ asDGAlg R (ResidueField R)` for any DVR `R` and uniformizer `π`.
- Verifies the Koszul-signed tensor product differential and multiplication rules for
  `koszulEnv R π ≃ koszulRes R π ⊗̂_R koszulRes R π`.
- Constructs for every `n : ℤ` the homological invariant `barCohomFunctor n : DGMod B ⥤ ModuleCat R`
  (modeling `H^n(M ⊗_B k̃_P)` where `k̃_P` is the Koszul-Tate semi-free resolution of `k` over
  `B = koszulEnv R π`), proves it inverts all quasi-isomorphisms via finite filtration and
  the Five Lemma, lifts it to `D` via `Localization.lift`, proves boundedness on `InThickSpan`,
  and computes nontriviality in every even nonpositive degree for `resFieldDGMod R π`.
-/

open CategoryTheory

namespace OMA.Proof_mo_484619

open OMA.S_mo_484619

section Basics

private theorem mem_koszulRes_zero {R : Type} [CommRing R] (π : R) (x : KoszulPair R) :
    (x : (koszulRes R π).carrier) ∈ (koszulRes R π).grade 0 ↔
      ∃ r : R, r • KoszulPair.mk 1 0 = x := by
  change x ∈ Submodule.span R {KoszulPair.mk 1 0} ↔
    ∃ r : R, r • KoszulPair.mk 1 0 = x
  exact Submodule.mem_span_singleton

private theorem mem_koszulRes_neg_one {R : Type} [CommRing R] (π : R) (x : KoszulPair R) :
    (x : (koszulRes R π).carrier) ∈ (koszulRes R π).grade (-1) ↔
      ∃ r : R, r • KoszulPair.mk 0 1 = x := by
  change x ∈ Submodule.span R {KoszulPair.mk 0 1} ↔
    ∃ r : R, r • KoszulPair.mk 0 1 = x
  exact Submodule.mem_span_singleton

private theorem mem_koszulRes_other {R : Type} [CommRing R] (π : R) {i : ℤ}
    (hi0 : i ≠ 0) (hi1 : i ≠ -1) (x : KoszulPair R) :
    (x : (koszulRes R π).carrier) ∈ (koszulRes R π).grade i ↔ x = 0 := by
  have hx : x ∈ (if i = 0 then Submodule.span R {KoszulPair.mk 1 0}
      else if i = -1 then Submodule.span R {KoszulPair.mk 0 1}
      else (⊥ : Submodule R (KoszulPair R))) ↔ x = 0 := by
    rw [if_neg hi0, if_neg hi1, Submodule.mem_bot]
  exact hx

private theorem mem_koszulEnv_zero {R : Type} [CommRing R] (π : R) (x : KoszulQuad R) :
    (x : (koszulEnv R π).carrier) ∈ (koszulEnv R π).grade 0 ↔
      ∃ r : R, r • KoszulQuad.mk 1 0 0 0 = x := by
  change x ∈ Submodule.span R {KoszulQuad.mk 1 0 0 0} ↔
    ∃ r : R, r • KoszulQuad.mk 1 0 0 0 = x
  exact Submodule.mem_span_singleton

private theorem mem_koszulEnv_neg_one {R : Type} [CommRing R] (π : R) (x : KoszulQuad R) :
    (x : (koszulEnv R π).carrier) ∈ (koszulEnv R π).grade (-1) ↔
      ∃ a b : R, a • KoszulQuad.mk 0 1 0 0 + b • KoszulQuad.mk 0 0 1 0 = x := by
  change x ∈ Submodule.span R {KoszulQuad.mk 0 1 0 0, KoszulQuad.mk 0 0 1 0} ↔
    ∃ a b : R, a • KoszulQuad.mk 0 1 0 0 + b • KoszulQuad.mk 0 0 1 0 = x
  exact Submodule.mem_span_pair

private theorem mem_koszulEnv_neg_two {R : Type} [CommRing R] (π : R) (x : KoszulQuad R) :
    (x : (koszulEnv R π).carrier) ∈ (koszulEnv R π).grade (-2) ↔
      ∃ r : R, r • KoszulQuad.mk 0 0 0 1 = x := by
  change x ∈ Submodule.span R {KoszulQuad.mk 0 0 0 1} ↔
    ∃ r : R, r • KoszulQuad.mk 0 0 0 1 = x
  exact Submodule.mem_span_singleton

private theorem mem_asDGAlg_other {R : Type} [CommRing R] (k : Type) [CommRing k] [Algebra R k]
    {i : ℤ} (hi0 : i ≠ 0) (x : k) :
    (x : (asDGAlg R k).asDGMod.carrier) ∈ (asDGAlg R k).asDGMod.grade i ↔ x = 0 := by
  have hx : x ∈ (if i = 0 then (⊤ : Submodule R k) else ⊥) ↔ x = 0 := by
    rw [if_neg hi0, Submodule.mem_bot]
  exact hx

private theorem mem_koszulEnv_other {R : Type} [CommRing R] (π : R) {i : ℤ}
    (hi0 : i ≠ 0) (hi1 : i ≠ -1) (hi2 : i ≠ -2) (x : KoszulQuad R) :
    (x : (koszulEnv R π).carrier) ∈ (koszulEnv R π).grade i ↔ x = 0 := by
  have hx : x ∈ (if i = 0 then Submodule.span R {KoszulQuad.mk 1 0 0 0}
      else if i = -1 then Submodule.span R {KoszulQuad.mk 0 1 0 0, KoszulQuad.mk 0 0 1 0}
      else if i = -2 then Submodule.span R {KoszulQuad.mk 0 0 0 1}
      else (⊥ : Submodule R (KoszulQuad R))) ↔ x = 0 := by
    rw [if_neg hi0, if_neg hi1, if_neg hi2, Submodule.mem_bot]
  exact hx

/-- Every discrete valuation ring has an irreducible element (uniformizer). -/
theorem dvr_exists_irreducible (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] :
    ∃ π : R, Irreducible π :=
  IsDiscreteValuationRing.exists_irreducible R

/-- Every graded piece of `koszulRes R π` is a free `R`-module. -/
theorem koszulRes_grade_free (R : Type) [CommRing R] (π : R) (i : ℤ) :
    Module.Free R ((koszulRes R π).grade i) := by
  by_cases h0 : i = 0
  · subst h0
    let e : (koszulRes R π).grade 0 ≃ₗ[R] R := {
      toFun := fun x => x.1.c0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun r => ⟨⟨r, 0⟩, (mem_koszulRes_zero π ⟨r, 0⟩).mpr ⟨r, by
        rw [show ∀ (s : R) (x : KoszulPair R), s • x = ⟨s * x.c0, s * x.c1⟩ from fun _ _ => rfl]
        congr 1 <;> ring⟩⟩
      left_inv := fun ⟨x, hx⟩ => by
        rcases (mem_koszulRes_zero π x).mp hx with ⟨r, hr⟩
        apply Subtype.ext
        dsimp
        rw [← hr]
        change KoszulPair.mk (r * 1) 0 = r • KoszulPair.mk 1 0
        rw [show ∀ (s : R) (x : KoszulPair R), s • x = ⟨s * x.c0, s * x.c1⟩ from fun _ _ => rfl]
        congr 1 <;> ring
      right_inv := fun _ => rfl
    }
    exact Module.Free.of_equiv e.symm
  · by_cases h1 : i = -1
    · subst h1
      let e : (koszulRes R π).grade (-1) ≃ₗ[R] R := {
        toFun := fun x => x.1.c1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun r => ⟨⟨0, r⟩, (mem_koszulRes_neg_one π ⟨0, r⟩).mpr ⟨r, by
          rw [show ∀ (s : R) (x : KoszulPair R), s • x = ⟨s * x.c0, s * x.c1⟩ from fun _ _ => rfl]
          congr 1 <;> ring⟩⟩
        left_inv := fun ⟨x, hx⟩ => by
          rcases (mem_koszulRes_neg_one π x).mp hx with ⟨r, hr⟩
          apply Subtype.ext
          dsimp
          rw [← hr]
          change KoszulPair.mk 0 (r * 1) = r • KoszulPair.mk 0 1
          rw [show ∀ (s : R) (x : KoszulPair R), s • x = ⟨s * x.c0, s * x.c1⟩ from fun _ _ => rfl]
          congr 1 <;> ring
        right_inv := fun _ => rfl
      }
      exact Module.Free.of_equiv e.symm
    · have hsub : Subsingleton ((koszulRes R π).grade i) := by
        refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => ?_⟩
        have ha0 : a = 0 := (mem_koszulRes_other π h0 h1 a).mp ha
        have hb0 : b = 0 := (mem_koszulRes_other π h0 h1 b).mp hb
        exact Subtype.ext (ha0.trans hb0.symm)
      exact @Module.Free.of_subsingleton R ((koszulRes R π).grade i) _ _ _ hsub

/-- Over a DVR, an irreducible element generates the maximal ideal. -/
theorem span_irreducible_eq_maximalIdeal {R : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {π : R} (hπ : Irreducible π) :
    Ideal.span {π} = IsLocalRing.maximalIdeal R := by
  obtain ⟨ϖ, hϖ⟩ := IsPrincipalIdealRing.principal (IsLocalRing.maximalIdeal R)
  have hπ_mem : π ∈ IsLocalRing.maximalIdeal R :=
    (IsLocalRing.mem_maximalIdeal π).mpr hπ.not_isUnit
  rw [hϖ, Ideal.mem_span_singleton] at hπ_mem
  rcases hπ_mem with ⟨u, hu⟩
  have hϖ_not_unit : ¬ IsUnit ϖ := by
    intro hunit
    apply (IsLocalRing.maximalIdeal.isMaximal (R := R)).ne_top
    rw [hϖ]
    exact Ideal.span_singleton_eq_top.mpr hunit
  have hu_unit : IsUnit u := (hπ.isUnit_or_isUnit hu).resolve_left hϖ_not_unit
  rw [hϖ, hu]
  exact Ideal.span_singleton_mul_right_unit hu_unit ϖ

/-- The Koszul augmentation `koszulRes R π ⟶ asDGAlg R (ResidueField R)` is a quasi-isomorphism. -/
theorem koszulAug_isQuasiIso (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (π : R) (hπ : Irreducible π) :
    (koszulAug R π ((IsLocalRing.mem_maximalIdeal π).mpr hπ.not_isUnit)).IsQuasiIso := by
  intro n
  let f := koszulAug R π ((IsLocalRing.mem_maximalIdeal π).mpr hπ.not_isUnit)
  by_cases hn0 : n = 0
  · subst hn0
    constructor
    · intro x y hxy
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      have hdiff : ((dgAlgCohomMap f 0) (Submodule.Quotient.mk (x - y))) = 0 := by
        rw [Submodule.Quotient.mk_sub, map_sub, hxy, sub_self]
      change Submodule.Quotient.mk _ = (0 : dgAlgCohom (asDGAlg R (IsLocalRing.ResidueField R)) 0) at hdiff
      rw [Submodule.Quotient.mk_eq_zero] at hdiff
      rcases hdiff with ⟨u, hu, hux⟩
      have hu0 : u = 0 :=
        (mem_asDGAlg_other (IsLocalRing.ResidueField R) (by decide) u).mp hu
      have hres0 : IsLocalRing.residue R (x.1.1.c0 - y.1.1.c0) = 0 := by
        change (0 : IsLocalRing.ResidueField R) = IsLocalRing.residue R (x.1.1.c0 - y.1.1.c0) at hux
        exact hux.symm
      have hmem : x.1.1.c0 - y.1.1.c0 ∈ IsLocalRing.maximalIdeal R :=
        (IsLocalRing.residue_eq_zero_iff _).mp hres0
      rw [← span_irreducible_eq_maximalIdeal hπ, Ideal.mem_span_singleton] at hmem
      rcases hmem with ⟨c, hc⟩
      rw [Submodule.Quotient.eq]
      refine ⟨KoszulPair.mk 0 c, ?_, ?_⟩
      · exact (mem_koszulRes_neg_one π (KoszulPair.mk 0 c)).mpr ⟨c, by
          rw [show ∀ (s : R) (x : KoszulPair R), s • x = ⟨s * x.c0, s * x.c1⟩ from fun _ _ => rfl]
          congr 1 <;> ring⟩
      · rcases (mem_koszulRes_zero π x.1.1).mp x.1.2 with ⟨rx, hrx⟩
        rcases (mem_koszulRes_zero π y.1.1).mp y.1.2 with ⟨ry, hry⟩
        rw [show ∀ (s : R) (x : KoszulPair R), s • x = ⟨s * x.c0, s * x.c1⟩ from fun _ _ => rfl] at hrx hry
        have hrx' : x.1.1 = ⟨rx, 0⟩ := by rw [← hrx]; congr 1 <;> ring
        have hry' : y.1.1 = ⟨ry, 0⟩ := by rw [← hry]; congr 1 <;> ring
        change (koszulRes R π).d (KoszulPair.mk 0 c) = x.1.1 - y.1.1
        rw [hrx', hry']
        change KoszulPair.mk (c * π) 0 = KoszulPair.mk (rx - ry) (0 - 0)
        have hcc : c * π = rx - ry := by
          have hsub : x.1.1.c0 - y.1.1.c0 = rx - ry :=
            congrArg KoszulPair.c0 (congrArg₂ (· - ·) hrx' hry')
          rw [mul_comm, ← hc]
          exact hsub
        exact congrArg₂ KoszulPair.mk hcc (by ring)
    · intro z
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      obtain ⟨r, hr⟩ := IsLocalRing.residue_surjective z.1.1
      have hx_mem : KoszulPair.mk r 0 ∈ (koszulRes R π).grade 0 :=
        (mem_koszulRes_zero π (KoszulPair.mk r 0)).mpr ⟨r, by
          rw [show ∀ (s : R) (x : KoszulPair R), s • x = ⟨s * x.c0, s * x.c1⟩ from fun _ _ => rfl]
          congr 1 <;> ring⟩
      let x : dgAlgCocycle (koszulRes R π) 0 := ⟨⟨⟨r, 0⟩, hx_mem⟩,
        congrArg₂ KoszulPair.mk (by ring) rfl⟩
      refine ⟨Submodule.Quotient.mk x, ?_⟩
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk z
      rw [Submodule.Quotient.eq]
      refine ⟨0, zero_mem _, ?_⟩
      rw [map_zero]
      let zr : IsLocalRing.ResidueField R := z.1.1
      change (0 : IsLocalRing.ResidueField R) = IsLocalRing.residue R r - zr
      have hzr : IsLocalRing.residue R r = zr := hr
      rw [← hzr, sub_self]
  · by_cases hn1 : n = -1
    · subst hn1
      have hdom : Subsingleton (dgAlgCohom (koszulRes R π) (-1)) := by
        refine ⟨fun a b => ?_⟩
        obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
        obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
        have hzero : ∀ z : dgAlgCocycle (koszulRes R π) (-1), z = 0 := by
          intro ⟨⟨z, hz⟩, hdz⟩
          rcases (mem_koszulRes_neg_one π z).mp hz with ⟨r, rfl⟩
          have hrpi : r * π = 0 := by
            have := congrArg KoszulPair.c0 hdz
            change ((r * 1) * π : R) = 0 at this
            rwa [mul_one] at this
          have hr0 : r = 0 := (mul_eq_zero.mp hrpi).resolve_right hπ.ne_zero
          apply Subtype.ext
          apply Subtype.ext
          change r • KoszulPair.mk (0 : R) 1 = 0
          rw [hr0, zero_smul]
        rw [hzero a, hzero b]
      have hcod : Subsingleton (dgAlgCohom (asDGAlg R (IsLocalRing.ResidueField R)) (-1)) := by
        refine ⟨fun a b => ?_⟩
        obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
        obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
        have hzero : ∀ z : dgAlgCocycle (asDGAlg R (IsLocalRing.ResidueField R)) (-1), z = 0 := by
          intro ⟨⟨z, hz⟩, _⟩
          apply Subtype.ext; apply Subtype.ext
          exact (mem_asDGAlg_other (IsLocalRing.ResidueField R) (by decide) z).mp hz
        rw [hzero a, hzero b]
      exact ⟨fun a b _ => hdom.elim a b, fun y => ⟨0, hcod.elim _ _⟩⟩
    · have hdom : Subsingleton (dgAlgCohom (koszulRes R π) n) := by
        refine ⟨fun a b => ?_⟩
        obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
        obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
        have hzero : ∀ z : dgAlgCocycle (koszulRes R π) n, z = 0 := by
          intro ⟨⟨z, hz⟩, _⟩
          apply Subtype.ext; apply Subtype.ext
          exact (mem_koszulRes_other π hn0 hn1 z).mp hz
        rw [hzero a, hzero b]
      have hcod : Subsingleton (dgAlgCohom (asDGAlg R (IsLocalRing.ResidueField R)) n) := by
        refine ⟨fun a b => ?_⟩
        obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
        obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
        have hzero : ∀ z : dgAlgCocycle (asDGAlg R (IsLocalRing.ResidueField R)) n, z = 0 := by
          intro ⟨⟨z, hz⟩, _⟩
          apply Subtype.ext; apply Subtype.ext
          exact (mem_asDGAlg_other (IsLocalRing.ResidueField R) hn0 z).mp hz
        rw [hzero a, hzero b]
      exact ⟨fun a b _ => hdom.elim a b, fun y => ⟨0, hcod.elim _ _⟩⟩

theorem koszulTensorMap_d {R : Type} [CommRing R] (π : R) (a b : (koszulRes R π).carrier) :
    (koszulEnv R π).d (koszulTensorMap R π a b) =
      koszulTensorMap R π ((koszulRes R π).d a) b +
      koszulTensorMap R π ((koszulRes R π).sign a) ((koszulRes R π).d b) := by
  rcases a with ⟨a0, a1⟩
  rcases b with ⟨b0, b1⟩
  change KoszulQuad.mk ((a1 * b0 + a0 * b1) * π) (-(a1 * b1 * π)) (a1 * b1 * π) 0 =
    KoszulQuad.mk ((a1 * π) * b0 + a0 * (b1 * π)) (0 * b0 + (-a1) * (b1 * π))
      ((a1 * π) * b1 + a0 * 0) (0 * b1 + (-a1) * 0)
  congr 1 <;> ring

theorem koszulTensorMap_mul {R : Type} [CommRing R] (π : R) {i j : ℤ}
    (a b c d : (koszulRes R π).carrier)
    (hb : b ∈ (koszulRes R π).grade i) (hc : c ∈ (koszulRes R π).grade j) :
    koszulTensorMap R π a b * koszulTensorMap R π c d =
      (if (i * j) % 2 = 0 then (1 : ℤ) else -1) • koszulTensorMap R π (a * c) (b * d) := by
  have h0P : ∀ r : R, r • KoszulPair.mk 1 0 = KoszulPair.mk r 0 := fun r => by
    change KoszulPair.mk (r * 1) (r * 0) = KoszulPair.mk r 0
    rw [mul_one, mul_zero]
  have h1P : ∀ r : R, r • KoszulPair.mk 0 1 = KoszulPair.mk 0 r := fun r => by
    change KoszulPair.mk (r * 0) (r * 1) = KoszulPair.mk 0 r
    rw [mul_zero, mul_one]
  have hmulQ : ∀ x y : (koszulEnv R π).carrier, x * y =
      ⟨x.c0 * y.c0, x.c0 * y.c1 + x.c1 * y.c0, x.c0 * y.c2 + x.c2 * y.c0,
        x.c0 * y.c12 + x.c12 * y.c0 + x.c1 * y.c2 - x.c2 * y.c1⟩ := fun _ _ => rfl
  have hmulP : ∀ x y : (koszulRes R π).carrier, x * y =
      ⟨x.c0 * y.c0, x.c0 * y.c1 + x.c1 * y.c0⟩ := fun _ _ => rfl
  have hnegQ : ∀ x : (koszulEnv R π).carrier, -x = ⟨-x.c0, -x.c1, -x.c2, -x.c12⟩ := fun _ => rfl
  have hkt : ∀ x y : (koszulRes R π).carrier, koszulTensorMap R π x y =
      ⟨x.c0 * y.c0, x.c1 * y.c0, x.c0 * y.c1, x.c1 * y.c1⟩ := fun _ _ => rfl
  by_cases hi : i = 0 ∨ i = -1
  · by_cases hj : j = 0 ∨ j = -1
    · rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · rcases (mem_koszulRes_zero π b).mp hb with ⟨rb, hrb⟩
        rcases (mem_koszulRes_zero π c).mp hc with ⟨rc, hrc⟩
        rw [h0P] at hrb hrc
        have hb' : b = KoszulPair.mk rb 0 := hrb.symm
        have hc' : c = KoszulPair.mk rc 0 := hrc.symm
        simp only [mul_zero, Int.zero_emod, ↓reduceIte, one_zsmul]
        rw [hmulQ, hmulP, hmulP]
        simp_rw [hkt]
        rw [hb', hc']
        congr 1 <;> ring
      · rcases (mem_koszulRes_zero π b).mp hb with ⟨rb, hrb⟩
        rcases (mem_koszulRes_neg_one π c).mp hc with ⟨rc, hrc⟩
        rw [h0P] at hrb; rw [h1P] at hrc
        have hb' : b = KoszulPair.mk rb 0 := hrb.symm
        have hc' : c = KoszulPair.mk 0 rc := hrc.symm
        simp only [zero_mul, Int.zero_emod, ↓reduceIte, one_zsmul]
        rw [hmulQ, hmulP, hmulP]
        simp_rw [hkt]
        rw [hb', hc']
        congr 1 <;> ring
      · rcases (mem_koszulRes_neg_one π b).mp hb with ⟨rb, hrb⟩
        rcases (mem_koszulRes_zero π c).mp hc with ⟨rc, hrc⟩
        rw [h1P] at hrb; rw [h0P] at hrc
        have hb' : b = KoszulPair.mk 0 rb := hrb.symm
        have hc' : c = KoszulPair.mk rc 0 := hrc.symm
        simp only [mul_zero, Int.zero_emod, ↓reduceIte, one_zsmul]
        rw [hmulQ, hmulP, hmulP]
        simp_rw [hkt]
        rw [hb', hc']
        congr 1 <;> ring
      · rcases (mem_koszulRes_neg_one π b).mp hb with ⟨rb, hrb⟩
        rcases (mem_koszulRes_neg_one π c).mp hc with ⟨rc, hrc⟩
        rw [h1P] at hrb hrc
        have hb' : b = KoszulPair.mk 0 rb := hrb.symm
        have hc' : c = KoszulPair.mk 0 rc := hrc.symm
        simp only [show ((-1 : ℤ) * (-1 : ℤ)) % 2 ≠ 0 by decide, ↓reduceIte, neg_one_zsmul]
        rw [hmulQ, hnegQ]
        simp_rw [hkt]
        rw [hmulP, hmulP, hb', hc']
        congr 1 <;> ring
    · push Not at hj
      have hc0 : c = (0 : (koszulRes R π).carrier) := (mem_koszulRes_other π hj.1 hj.2 c).mp hc
      rw [hc0]
      have h0L : koszulTensorMap R π 0 d = 0 := by
        cases d
        change KoszulQuad.mk (0 * _) (0 * _) (0 * _) (0 * _) = KoszulQuad.mk 0 0 0 0
        congr 1 <;> ring
      have h0R : koszulTensorMap R π a b * 0 = 0 := mul_zero _
      have h0L' : koszulTensorMap R π (a * 0) (b * d) = 0 := by
        rw [mul_zero]
        cases b; cases d
        change KoszulQuad.mk (0 * _) (0 * _) (0 * _) (0 * _) = KoszulQuad.mk 0 0 0 0
        congr 1 <;> ring
      rw [h0L, h0R, h0L', smul_zero]
  · push Not at hi
    have hb0 : b = (0 : (koszulRes R π).carrier) := (mem_koszulRes_other π hi.1 hi.2 b).mp hb
    rw [hb0]
    have h0L : koszulTensorMap R π a 0 = 0 := by
      cases a
      change KoszulQuad.mk (_ * 0) (_ * 0) (_ * 0) (_ * 0) = KoszulQuad.mk 0 0 0 0
      congr 1 <;> ring
    have h0R : 0 * koszulTensorMap R π c d = 0 := zero_mul _
    have h0L' : koszulTensorMap R π (a * c) (0 * d) = 0 := by
      rw [zero_mul]
      cases a; cases c
      change KoszulQuad.mk (_ * 0) (_ * 0) (_ * 0) (_ * 0) = KoszulQuad.mk 0 0 0 0
      congr 1 <;> ring
    rw [h0L, h0R, h0L', smul_zero]

end Basics

section BarInvariant

/-- The degree `-1` cycle `δ = e₁ - e₂` in `koszulEnv R π`. -/
def deltaElem {R : Type} [CommRing R] (π : R) : (koszulEnv R π).carrier :=
  ⟨0, 1, -1, 0⟩

theorem deltaElem_mem {R : Type} [CommRing R] (π : R) :
    deltaElem π ∈ (koszulEnv R π).grade (-1) :=
  (mem_koszulEnv_neg_one π ⟨0, 1, -1, 0⟩).mpr ⟨1, -1, by
    simp_rw [show ∀ (s : R) (x : KoszulQuad R), s • x = ⟨s * x.c0, s * x.c1, s * x.c2, s * x.c12⟩ from
        fun _ _ => rfl,
      show ∀ x y : KoszulQuad R, x + y = ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c12 + y.c12⟩ from
        fun _ _ => rfl]
    congr 1 <;> ring⟩

theorem deltaElem_d {R : Type} [CommRing R] (π : R) :
    (koszulEnv R π).d (deltaElem π) = 0 := by
  change KoszulQuad.mk ((1 + (-1 : R)) * π) (-(0 * π)) (0 * π) 0 = KoszulQuad.mk 0 0 0 0
  congr 1 <;> ring

theorem deltaElem_sign {R : Type} [CommRing R] (π : R) :
    (koszulEnv R π).sign (deltaElem π) = - deltaElem π := by
  change KoszulQuad.mk (0 : R) (-1) (-(-1)) 0 = KoszulQuad.mk (-0) (-1) (-(-1)) (-0)
  congr 1 <;> ring

theorem deltaElem_sq {R : Type} [CommRing R] (π : R) :
    deltaElem π * deltaElem π = 0 := by
  change KoszulQuad.mk ((0 : R) * 0) (0 * 1 + 1 * 0) (0 * (-1) + (-1) * 0)
      (0 * 0 + 0 * 0 + 1 * (-1) - (-1) * 1) = KoszulQuad.mk 0 0 0 0
  congr 1 <;> ring

/-- Differential on the bar complex `M ⊗_B k̃_P = ℕ →₀ M`. -/
noncomputable def barDiff {R : Type} [CommRing R] {π : R} (M : DGMod (koszulEnv R π)) :
    (ℕ →₀ M.carrier) →ₗ[R] (ℕ →₀ M.carrier) :=
  Finsupp.lsum R fun m : ℕ =>
    { toFun := fun x =>
        Finsupp.single m (M.d x) +
          (if m = 0 then 0 else Finsupp.single (m - 1) (deltaElem π • x))
      map_add' := fun x y => by
        by_cases hm : m = 0
        · simp [hm, map_add]
        · simp [hm, map_add, smul_add]; abel
      map_smul' := fun r x => by
        have hδ : deltaElem π • (r • x) = r • (deltaElem π • x) := by
          rw [smul_comm]
        by_cases hm : m = 0
        · simp [hm, map_smul]
        · simp [hm, map_smul, hδ, smul_add] }

theorem barDiff_single {R : Type} [CommRing R] {π : R} (M : DGMod (koszulEnv R π))
    (m : ℕ) (x : M.carrier) :
    barDiff M (Finsupp.single m x) =
      Finsupp.single m (M.d x) +
        (if m = 0 then 0 else Finsupp.single (m - 1) (deltaElem π • x)) := by
  simp [barDiff]

theorem barDiff_apply {R : Type} [CommRing R] {π : R} (M : DGMod (koszulEnv R π))
    (g : ℕ →₀ M.carrier) (m : ℕ) :
    barDiff M g m = M.d (g m) + deltaElem π • g (m + 1) := by
  induction g using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add, Finsupp.coe_add, Pi.add_apply, smul_add, ha, hb]
    abel
  | single k x =>
    rw [barDiff_single]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [↓reduceIte, add_zero, Finsupp.single_apply]
      by_cases hm : 0 = m
      · subst hm; simp
      · have hne : 0 ≠ m + 1 := by omega
        simp [hm, hne]
    · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Finsupp.coe_add,
        Pi.add_apply, Finsupp.single_apply]
      by_cases hm1 : k' + 1 = m
      · subst hm1
        have hne1 : k' ≠ k' + 1 := by omega
        have hne2 : k' + 1 ≠ k' + 2 := by omega
        simp [hne1, hne2]
      · by_cases hm2 : k' = m
        · subst hm2
          have hne : k' + 1 ≠ k' := by omega
          simp [hne]
        · have hne2 : k' + 1 ≠ m + 1 := by omega
          simp [hm1, hm2, hne2]

theorem barDiff_sq {R : Type} [CommRing R] {π : R} (M : DGMod (koszulEnv R π))
    (g : ℕ →₀ M.carrier) : barDiff M (barDiff M g) = 0 := by
  induction g using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single m x =>
    have hleib : M.d (deltaElem π • x) + deltaElem π • M.d x = 0 := by
      rw [M.leibniz, deltaElem_d, zero_smul, zero_add, deltaElem_sign, neg_smul, neg_add_cancel]
    have hsq : deltaElem π • (deltaElem π • x) = 0 := by
      rw [← mul_smul, deltaElem_sq, zero_smul]
    rw [barDiff_single]
    by_cases hm0 : m = 0
    · subst hm0
      simp [barDiff_single, M.d_sq]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
      simp only [Nat.succ_ne_zero, ↓reduceIte, map_add, barDiff_single,
        M.d_sq, Finsupp.single_zero]
      by_cases hk0 : k = 0
      · subst hk0
        simp only [↓reduceIte, zero_add, add_zero, Nat.add_sub_cancel]
        rw [← Finsupp.single_add, add_comm, hleib, Finsupp.single_zero]
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        have hsub : j + 1 + 1 - 1 = j + 1 := by omega
        simp only [hsub, Nat.succ_ne_zero, ↓reduceIte, hsq, Finsupp.single_zero, add_zero, zero_add]
        rw [← Finsupp.single_add]
        rw [add_comm (deltaElem π • M.d x), hleib, Finsupp.single_zero]

/-- Degree `n` submodule of `ℕ →₀ M.carrier` for `M ⊗_B k̃_P`. -/
def barGrade {R : Type} [CommRing R] {π : R} (M : DGMod (koszulEnv R π)) (n : ℤ) :
    Submodule R (ℕ →₀ M.carrier) where
  carrier := { g : ℕ →₀ M.carrier | ∀ m : ℕ, g m ∈ M.grade (n + 2 * (m : ℤ)) }
  zero_mem' m := zero_mem _
  add_mem' {a b} ha hb m := add_mem (ha m) (hb m)
  smul_mem' r {a} ha m := Submodule.smul_mem _ r (ha m)

theorem barDiff_mem {R : Type} [CommRing R] {π : R} {M : DGMod (koszulEnv R π)}
    {n : ℤ} {g : ℕ →₀ M.carrier} (hg : g ∈ barGrade M n) :
    barDiff M g ∈ barGrade M (n + 1) := by
  intro m
  rw [barDiff_apply]
  have h1 : M.d (g m) ∈ M.grade ((n + 1) + 2 * (m : ℤ)) := by
    have heq : (n + 2 * (m : ℤ)) + 1 = (n + 1) + 2 * (m : ℤ) := by omega
    rw [← heq]
    exact M.d_mem (hg m)
  have h2 : deltaElem π • g (m + 1) ∈ M.grade ((n + 1) + 2 * (m : ℤ)) := by
    have heq : (-1 : ℤ) + (n + 2 * ((m + 1 : ℕ) : ℤ)) = (n + 1) + 2 * (m : ℤ) := by
      push_cast; omega
    rw [← heq]
    exact M.smul_mem (deltaElem_mem π) (hg (m + 1))
  exact add_mem h1 h2

/-- Cocycle submodule of `barComplex M` in degree `n`. -/
def barCocycle {R : Type} [CommRing R] {π : R} (M : DGMod (koszulEnv R π)) (n : ℤ) :
    Submodule R (barGrade M n) where
  carrier := { g : barGrade M n | barDiff M g.1 = 0 }
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    change barDiff M (a.1 + b.1) = 0
    rw [map_add, ha, hb, add_zero]
  smul_mem' r {a} ha := by
    change barDiff M (r • a.1) = 0
    rw [map_smul, ha, smul_zero]

/-- Coboundary submodule inside `barCocycle M n`. -/
def barCoboundary {R : Type} [CommRing R] {π : R} (M : DGMod (koszulEnv R π)) (n : ℤ) :
    Submodule R (barCocycle M n) where
  carrier := { g : barCocycle M n | ∃ u ∈ barGrade M (n - 1), barDiff M u = g.1.1 }
  zero_mem' := ⟨0, zero_mem _, map_zero _⟩
  add_mem' := fun {a b} ⟨ua, hua, ha⟩ ⟨ub, hub, hb⟩ =>
    ⟨ua + ub, add_mem hua hub, by rw [map_add, ha, hb]; rfl⟩
  smul_mem' := fun r {a} ⟨u, hu, hu_eq⟩ =>
    ⟨r • u, Submodule.smul_mem _ r hu, by rw [map_smul, hu_eq]; rfl⟩

noncomputable instance instAddCommGroupBarGrade {R : Type} [CommRing R] {π : R}
    (M : DGMod (koszulEnv R π)) (n : ℤ) : AddCommGroup (barGrade M n) :=
  Submodule.addCommGroup _

noncomputable instance instAddCommGroupBarCocycle {R : Type} [CommRing R] {π : R}
    (M : DGMod (koszulEnv R π)) (n : ℤ) : AddCommGroup (barCocycle M n) :=
  Submodule.addCommGroup _

/-- Cohomology of `M ⊗_B k̃_P` in degree `n`. -/
abbrev barCohom {R : Type} [CommRing R] {π : R} (M : DGMod (koszulEnv R π)) (n : ℤ) : Type :=
  barCocycle M n ⧸ barCoboundary M n

/-- Map on `barComplex` induced by a dg `B`-module morphism `f : M ⟶ N`. -/
noncomputable def barMap {R : Type} [CommRing R] {π : R} {M N : DGMod (koszulEnv R π)}
    (f : M ⟶ N) : (ℕ →₀ M.carrier) →ₗ[R] (ℕ →₀ N.carrier) :=
  Finsupp.lsum R fun m : ℕ =>
    { toFun := fun x => Finsupp.single m (f.toLinearMap x)
      map_add' := fun x y => by simp [map_add, Finsupp.single_add]
      map_smul' := fun r x => by
        have hf : f.toLinearMap (r • x) = r • f.toLinearMap x := by
          rw [← algebraMap_smul (koszulEnv R π).carrier r x,
            ← algebraMap_smul (koszulEnv R π).carrier r (f.toLinearMap x)]
          exact map_smul f.toLinearMap (algebraMap R (koszulEnv R π).carrier r) x
        simp [hf, Finsupp.smul_single] }

theorem barMap_apply {R : Type} [CommRing R] {π : R} {M N : DGMod (koszulEnv R π)}
    (f : M ⟶ N) (g : ℕ →₀ M.carrier) (m : ℕ) :
    barMap f g m = f.toLinearMap (g m) := by
  induction g using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | single k x =>
    simp only [barMap, Finsupp.lsum_single, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.single_apply]
    by_cases hkm : k = m
    · subst hkm; simp
    · simp [hkm]

theorem barMap_mem {R : Type} [CommRing R] {π : R} {M N : DGMod (koszulEnv R π)}
    (f : M ⟶ N) {n : ℤ} {g : ℕ →₀ M.carrier} (hg : g ∈ barGrade M n) :
    barMap f g ∈ barGrade N n := by
  intro m
  rw [barMap_apply]
  exact f.grade_mem (hg m)

theorem barMap_comm_diff {R : Type} [CommRing R] {π : R} {M N : DGMod (koszulEnv R π)}
    (f : M ⟶ N) (g : ℕ →₀ M.carrier) :
    barMap f (barDiff M g) = barDiff N (barMap f g) := by
  ext m
  rw [barMap_apply, barDiff_apply, barDiff_apply, barMap_apply, barMap_apply, map_add,
    f.comm_d, map_smul]

theorem barMap_id {R : Type} [CommRing R] {π : R} (M : DGMod (koszulEnv R π))
    (g : ℕ →₀ M.carrier) : barMap (𝟙 M) g = g := by
  ext m
  rw [barMap_apply]
  rfl

theorem barMap_comp {R : Type} [CommRing R] {π : R} {M N P : DGMod (koszulEnv R π)}
    (f : M ⟶ N) (g : N ⟶ P) (x : ℕ →₀ M.carrier) :
    barMap (f ≫ g) x = barMap g (barMap f x) := by
  ext m
  rw [barMap_apply, barMap_apply, barMap_apply]
  rfl

/-- Induced map on `barCohom _ n`. -/
noncomputable def barCohomMap {R : Type} [CommRing R] {π : R} {M N : DGMod (koszulEnv R π)}
    (f : M ⟶ N) (n : ℤ) : barCohom M n →ₗ[R] barCohom N n :=
  Submodule.mapQ (barCoboundary M n) (barCoboundary N n)
    { toFun := fun g => ⟨⟨barMap f g.1.1, barMap_mem f g.1.2⟩, by
        change barDiff N (barMap f g.1.1) = 0
        rw [← barMap_comm_diff, g.2, map_zero]⟩
      map_add' := fun a b => by ext; exact congrArg (fun z : ℕ →₀ N.carrier => z _) (map_add (barMap f) a.1.1 b.1.1)
      map_smul' := fun r a => by ext; exact congrArg (fun z : ℕ →₀ N.carrier => z _) (map_smul (barMap f) r a.1.1) }
    (by
      rintro _ ⟨u, hu, hu_eq⟩
      refine ⟨barMap f u, barMap_mem f hu, ?_⟩
      change barDiff N (barMap f u) = barMap f _
      rw [← barMap_comm_diff, hu_eq])

/-- The functor `DGMod B ⥤ ModuleCat R` computing `barCohom M n`. -/
noncomputable def barCohomFunctor (R : Type) [CommRing R] (π : R) (n : ℤ) :
    DGMod (koszulEnv R π) ⥤ ModuleCat.{0} R where
  obj M := ModuleCat.of R (barCohom M n)
  map f := ModuleCat.ofHom (barCohomMap f n)
  map_id M := by
    refine ModuleCat.hom_ext (LinearMap.ext fun g => ?_)
    obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ g
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk g
    rw [Submodule.Quotient.eq]
    refine ⟨0, zero_mem _, ?_⟩
    rw [map_zero]
    ext m
    change (0 : M.carrier) = (barMap (𝟙 M) g.1.1) m - g.1.1 m
    rw [barMap_id M g.1.1, sub_self]
  map_comp {X Y Z} f g := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    rw [Submodule.Quotient.eq]
    refine ⟨0, zero_mem _, ?_⟩
    rw [map_zero]
    ext m
    change (0 : Z.carrier) = (barMap (f ≫ g) x.1.1) m - (barMap g (barMap f x.1.1)) m
    rw [barMap_comp f g x.1.1, sub_self]

/-- Truncated subcomplex `F_K(M)` consisting of elements supported on `{0, ..., K}`. -/
def barTrunc {R : Type} [CommRing R] {π : R} (M : DGMod (koszulEnv R π)) (K : ℕ) (n : ℤ) :
    Submodule R (ℕ →₀ M.carrier) where
  carrier := { g ∈ barGrade M n | ∀ m : ℕ, K < m → g m = 0 }
  zero_mem' := ⟨zero_mem _, fun _ _ => rfl⟩
  add_mem' {a b} ha hb := ⟨add_mem ha.1 hb.1, fun m hm => by simp [ha.2 m hm, hb.2 m hm]⟩
  smul_mem' r {a} ha := ⟨Submodule.smul_mem _ r ha.1, fun m hm => by simp [ha.2 m hm]⟩

theorem barDiff_trunc {R : Type} [CommRing R] {π : R} {M : DGMod (koszulEnv R π)}
    {K : ℕ} {n : ℤ} {g : ℕ →₀ M.carrier} (hg : g ∈ barTrunc M K n) :
    barDiff M g ∈ barTrunc M K (n + 1) := by
  refine ⟨barDiff_mem hg.1, fun m hm => ?_⟩
  rw [barDiff_apply, hg.2 m hm, hg.2 (m + 1) (by omega), map_zero, smul_zero, add_zero]

theorem barMap_trunc {R : Type} [CommRing R] {π : R} {M N : DGMod (koszulEnv R π)}
    (f : M ⟶ N) {K : ℕ} {n : ℤ} {g : ℕ →₀ M.carrier} (hg : g ∈ barTrunc M K n) :
    barMap f g ∈ barTrunc N K n := by
  refine ⟨barMap_mem f hg.1, fun m hm => ?_⟩
  rw [barMap_apply, hg.2 m hm, map_zero]

/-- Inductive invariance of `barTrunc` cohomology under quasi-isomorphisms (`K : ℕ`). -/
theorem trunc_qis_aux {R : Type} [CommRing R] {π : R} {M N : DGMod (koszulEnv R π)}
    (f : M ⟶ N) (hf : dgModIsQuasiIso (koszulEnv R π) f) :
    ∀ (K : ℕ) (n : ℤ),
      (∀ g ∈ barTrunc M K n, barDiff M g = 0 →
        (∃ w ∈ barTrunc N K (n - 1), barDiff N w = barMap f g) →
        ∃ u ∈ barTrunc M K (n - 1), barDiff M u = g) ∧
      (∀ z ∈ barTrunc N K n, barDiff N z = 0 →
        ∃ (g : ℕ →₀ M.carrier) (w : ℕ →₀ N.carrier),
          g ∈ barTrunc M K n ∧ barDiff M g = 0 ∧
          w ∈ barTrunc N K (n - 1) ∧ z - barMap f g = barDiff N w) := by
  intro K
  induction K with
  | zero =>
    intro n
    constructor
    · intro g hg hdg ⟨w, hw, hdw⟩
      have hg_mem : g 0 ∈ M.grade n := by simpa using hg.1 0
      have hdg0 : M.d (g 0) = 0 := by
        have := congrArg (fun z : ℕ →₀ M.carrier => z 0) hdg
        rw [barDiff_apply, hg.2 1 (by omega), smul_zero, add_zero] at this
        exact this
      have hw0_mem : w 0 ∈ N.grade (n - 1) := by simpa using hw.1 0
      have hdw0 : N.d (w 0) = f.toLinearMap (g 0) := by
        have := congrArg (fun z : ℕ →₀ N.carrier => z 0) hdw
        rw [barDiff_apply, hw.2 1 (by omega), smul_zero, add_zero, barMap_apply] at this
        exact this
      have hinj := (hf n).1
      let cyc : dgModCocycle M n := ⟨⟨g 0, hg_mem⟩, hdg0⟩
      have hmap0 : dgModCohomMap f n (Submodule.Quotient.mk cyc) = 0 := by
        change Submodule.Quotient.mk _ = (0 : dgModCohom N n)
        rw [Submodule.Quotient.mk_eq_zero]
        exact ⟨w 0, hw0_mem, hdw0⟩
      have hcyc0 : Submodule.Quotient.mk cyc = 0 := hinj (hmap0.trans (map_zero _).symm)
      rw [Submodule.Quotient.mk_eq_zero] at hcyc0
      rcases hcyc0 with ⟨u0, hu0_mem, hu0_eq⟩
      refine ⟨Finsupp.single 0 u0, ⟨fun m => ?_, fun m hm => by simp [Nat.ne_of_gt hm]⟩, ?_⟩
      · by_cases hm : m = 0
        · subst hm; simpa using hu0_mem
        · simp [hm]
      · ext m
        rw [barDiff_apply]
        by_cases hm : m = 0
        · subst hm
          simp only [Finsupp.single_eq_same, zero_add, Finsupp.single_eq_of_ne (by omega : (1 : ℕ) ≠ 0),
            smul_zero, add_zero]
          exact hu0_eq
        · have hm0 : (0 : ℕ) ≠ m := Ne.symm hm
          have hm1 : (0 : ℕ) ≠ m + 1 := by omega
          simp [hm0, hm1, hg.2 m (Nat.pos_of_ne_zero hm)]
    · intro z hz hdz
      have hz0_mem : z 0 ∈ N.grade n := by simpa using hz.1 0
      have hdz0 : N.d (z 0) = 0 := by
        have := congrArg (fun a : ℕ →₀ N.carrier => a 0) hdz
        rw [barDiff_apply, hz.2 1 (by omega), smul_zero, add_zero] at this
        exact this
      obtain ⟨c, hc⟩ := (hf n).2 (Submodule.Quotient.mk ⟨⟨z 0, hz0_mem⟩, hdz0⟩)
      obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ at hc
      rw [Submodule.Quotient.eq] at hc
      rcases hc with ⟨w0, hw0_mem, hw0_eq⟩
      let g : ℕ →₀ M.carrier := Finsupp.single 0 c.1.1
      let w : ℕ →₀ N.carrier := Finsupp.single 0 (-w0)
      refine ⟨g, w, ⟨fun m => ?_, fun m hm => by simp [g, Nat.ne_of_gt hm]⟩, ?_,
        ⟨fun m => ?_, fun m hm => by simp [w, Nat.ne_of_gt hm]⟩, ?_⟩
      · by_cases hm : m = 0
        · subst hm; simpa [g] using c.1.2
        · simp [g, hm]
      · ext m
        rw [barDiff_apply]
        by_cases hm : m = 0
        · subst hm
          have hc2 : M.d c.1.1 = 0 := c.2
          simp [g, hc2]
        · have hm0 : (0 : ℕ) ≠ m := Ne.symm hm
          have hm1 : (0 : ℕ) ≠ m + 1 := by omega
          simp [g, hm0, hm1]
      · by_cases hm : m = 0
        · subst hm; simpa [w] using neg_mem hw0_mem
        · simp [w, hm]
      · ext m
        simp only [Finsupp.coe_sub, Pi.sub_apply, barMap_apply, barDiff_apply, g, w]
        by_cases hm : m = 0
        · subst hm
          simp only [Finsupp.single_eq_same, zero_add,
            Finsupp.single_eq_of_ne (by omega : (1 : ℕ) ≠ 0), smul_zero, add_zero, map_neg]
          change z 0 - f.toLinearMap c.1.1 = - N.d w0
          rw [hw0_eq]
          change z 0 - f.toLinearMap c.1.1 = -(f.toLinearMap c.1.1 - z 0)
          abel
        · have hm0 : (0 : ℕ) ≠ m := Ne.symm hm
          have hm1 : (0 : ℕ) ≠ m + 1 := by omega
          simp [hm0, hm1, hz.2 m (Nat.pos_of_ne_zero hm)]
  | succ K ih =>
    intro n
    constructor
    · intro g hg hdg ⟨w, hw, hdw⟩
      -- Project to top degree K+1: in degree n + 2*(K+1), differential is just M.d!
      have hg_top_mem : g (K + 1) ∈ M.grade (n + 2 * ((K + 1 : ℕ) : ℤ)) := hg.1 (K + 1)
      have hdg_top : M.d (g (K + 1)) = 0 := by
        have := congrArg (fun a : ℕ →₀ M.carrier => a (K + 1)) hdg
        rw [barDiff_apply, hg.2 (K + 2) (by omega), smul_zero, add_zero] at this
        exact this
      have hw_top_mem : w (K + 1) ∈ N.grade ((n + 2 * ((K + 1 : ℕ) : ℤ)) - 1) := by
        have heq : (n - 1) + 2 * ((K + 1 : ℕ) : ℤ) = (n + 2 * ((K + 1 : ℕ) : ℤ)) - 1 := by omega
        rw [← heq]
        exact hw.1 (K + 1)
      have hdw_top : N.d (w (K + 1)) = f.toLinearMap (g (K + 1)) := by
        have := congrArg (fun a : ℕ →₀ N.carrier => a (K + 1)) hdw
        rw [barDiff_apply, hw.2 (K + 2) (by omega), smul_zero, add_zero, barMap_apply] at this
        exact this
      let mdeg := n + 2 * ((K + 1 : ℕ) : ℤ)
      let cyc : dgModCocycle M mdeg := ⟨⟨g (K + 1), hg_top_mem⟩, hdg_top⟩
      have hmap0 : dgModCohomMap f mdeg (Submodule.Quotient.mk cyc) = 0 := by
        change Submodule.Quotient.mk _ = (0 : dgModCohom N mdeg)
        rw [Submodule.Quotient.mk_eq_zero]
        exact ⟨w (K + 1), hw_top_mem, hdw_top⟩
      have hcyc0 := (hf mdeg).1 (hmap0.trans (map_zero _).symm)
      rw [Submodule.Quotient.mk_eq_zero] at hcyc0
      rcases hcyc0 with ⟨u_top, hu_top_mem, hu_top_eq⟩
      let u1 : ℕ →₀ M.carrier := Finsupp.single (K + 1) u_top
      have hu1_mem : u1 ∈ barTrunc M (K + 1) (n - 1) := by
        refine ⟨fun m => ?_, fun m hm => by simp [u1, Nat.ne_of_gt hm]⟩
        by_cases hm : m = K + 1
        · subst hm
          have heq : (n - 1) + 2 * ((K + 1 : ℕ) : ℤ) = mdeg - 1 := by
            dsimp [mdeg]; push_cast; omega
          rw [heq]
          simpa [u1] using hu_top_mem
        · simp [u1, hm]
      let g' := g - barDiff M u1
      have hg'_mem : g' ∈ barTrunc M K n := by
        refine ⟨sub_mem hg.1 (barDiff_mem hu1_mem.1 |> fun h => by
          have heq : (n - 1) + 1 = n := by omega
          rwa [heq] at h), fun m hm => ?_⟩
        by_cases hm1 : m = K + 1
        · subst hm1
          simp only [g', Finsupp.coe_sub, Pi.sub_apply, barDiff_apply, u1, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by omega : (K + 2 : ℕ) ≠ K + 1), smul_zero, add_zero]
          change g (K + 1) - M.d u_top = 0
          rw [hu_top_eq, sub_self]
        · have hm2 : K + 1 < m := by omega
          rw [Finsupp.coe_sub, Pi.sub_apply, hg.2 m hm2, (barDiff_trunc hu1_mem).2 m hm2, sub_zero]
      have hdg' : barDiff M g' = 0 := by
        simp [g', map_sub, hdg, barDiff_sq]
      -- Now modify w by barMap f u1 and apply surjectivity of f in degree n + 2*(K+1) - 1!
      let w1 := w - barMap f u1
      have hw1_mem : w1 ∈ barTrunc N (K + 1) (n - 1) :=
        sub_mem hw (barMap_trunc f hu1_mem)
      have hdw1 : barDiff N w1 = barMap f g' := by
        simp [w1, g', map_sub, barMap_comm_diff, hdw]
      have hdw1_top : N.d (w1 (K + 1)) = 0 := by
        have := congrArg (fun a : ℕ →₀ N.carrier => a (K + 1)) hdw1
        rw [barDiff_apply, hw1_mem.2 (K + 2) (by omega), smul_zero, add_zero, barMap_apply,
          hg'_mem.2 (K + 1) (by omega), map_zero] at this
        exact this
      let wdeg := (n - 1) + 2 * ((K + 1 : ℕ) : ℤ)
      obtain ⟨c, hc⟩ := (hf wdeg).2 (Submodule.Quotient.mk ⟨⟨w1 (K + 1), hw1_mem.1 (K + 1)⟩, hdw1_top⟩)
      obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ at hc
      rw [Submodule.Quotient.eq] at hc
      rcases hc with ⟨v_top, hv_top_mem, hv_top_eq⟩
      -- Subtract barDiff (single (K+1) c) from g'?!
      -- Wait: barDiff (single (K+1) c) has K+1 component M.d c = 0 (since c is a cocycle!),
      -- and K component δ • c! Wait: instead of touching g', notice w1 - barDiff N (single (K+1) (-v_top))
      -- has top (K+1) component = f(c)!
      -- Wait: let u2 := Finsupp.single (K + 1) c ∈ barTrunc M (K+1) (n - 2)!
      -- Actually NO: if w1(K+1) = f(c) - N.d v_top, then barDiff N (w1 - Finsupp.single (K+1) (N.d v_top))?
      --Wait: N.d (w1(K+1)) = 0 and w1(K+1) - f(c) = - N.d v_top!
      -- Replace w1 by w2 := w1 + barDiff N (Finsupp.single (K+1) v_top) - barMap f (barDiff M (Finsupp.single (K+1) c))? No!
      -- Let's check:
      -- barDiff N (Finsupp.single (K+1) v_top) has K+1 part N.d v_top, K part δ • v_top!
      -- Does w2 := w1 - barMap f (Finsupp.single (K+1) c) + barDiff N (Finsupp.single (K+1) v_top) work?
      -- Wait: barDiff N w2 = barDiff N w1 - barMap f (barDiff M (Finsupp.single (K+1) c)) + 0!
      -- Since c is a COCYCLE (`M.d c = 0`), `barDiff M (Finsupp.single (K+1) c) = Finsupp.single K (δ • c)` IS IN `barTrunc M K n`!!
      -- AND `w2 (K+1) = w1(K+1) - f(c) + N.d v_top = 0` (`hv_top_eq`)!
      -- SO `w2 ∈ barTrunc N K (n - 1)`, AND `barDiff N w2 = barMap f (g' - barDiff M (Finsupp.single (K+1) c))`!
      -- AND `g'' := g' - barDiff M (Finsupp.single (K+1) c) ∈ barTrunc M K n`!!
      -- Applying `ih` to `g''` gives `u0 ∈ barTrunc M K (n - 1)` with `barDiff M u0 = g''`,
      -- so `u := u0 + u1 + Finsupp.single (K+1) c ∈ barTrunc M (K+1) (n - 1)` has `barDiff M u = g`!!
      let c_sing : ℕ →₀ M.carrier := Finsupp.single (K + 1) c.1.1
      have hc_sing_mem : c_sing ∈ barTrunc M (K + 1) (n - 1) := by
        refine ⟨fun m => ?_, fun m hm => by simp [c_sing, Nat.ne_of_gt hm]⟩
        by_cases hm : m = K + 1
        · subst hm; simpa [c_sing] using c.1.2
        · simp [c_sing, hm]
      have hdc_trunc : barDiff M c_sing ∈ barTrunc M K n := by
        refine ⟨(barDiff_trunc hc_sing_mem).1 |> fun h => by
          have heq : (n - 1) + 1 = n := by omega
          rwa [heq] at h, fun m hm => ?_⟩
        by_cases hm1 : m = K + 1
        · subst hm1
          simp only [c_sing, barDiff_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by omega : (K + 2 : ℕ) ≠ K + 1), smul_zero, add_zero]
          exact (c.2 : M.d c.1.1 = 0)
        · exact (barDiff_trunc hc_sing_mem).2 m (by omega)
      let g'' := g' - barDiff M c_sing
      have hg''_mem : g'' ∈ barTrunc M K n := sub_mem hg'_mem hdc_trunc
      have hdg'' : barDiff M g'' = 0 := by simp [g'', hdg', barDiff_sq]
      let v_sing : ℕ →₀ N.carrier := Finsupp.single (K + 1) v_top
      have hv_sing_mem : v_sing ∈ barTrunc N (K + 1) (n - 2) := by
        refine ⟨fun m => ?_, fun m hm => by simp [v_sing, Nat.ne_of_gt hm]⟩
        by_cases hm : m = K + 1
        · subst hm
          have heq : (n - 2) + 2 * ((K + 1 : ℕ) : ℤ) = wdeg - 1 := by
            dsimp [wdeg]; push_cast; omega
          rw [heq]
          simpa [v_sing] using hv_top_mem
        · simp [v_sing, hm]
      let w2 := w1 - barMap f c_sing + barDiff N v_sing
      have hw2_mem : w2 ∈ barTrunc N K (n - 1) := by
        have hw2_base : w2 ∈ barTrunc N (K + 1) (n - 1) := by
          refine add_mem (sub_mem hw1_mem (barMap_trunc f hc_sing_mem)) ?_
          have h := barDiff_trunc hv_sing_mem
          have heq : (n - 2) + 1 = n - 1 := by omega
          rwa [heq] at h
        refine ⟨hw2_base.1, fun m hm => ?_⟩
        by_cases hm1 : m = K + 1
        · subst hm1
          simp only [w2, Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply,
            barMap_apply, c_sing, Finsupp.single_eq_same, barDiff_apply, v_sing,
            Finsupp.single_eq_of_ne (by omega : (K + 2 : ℕ) ≠ K + 1), smul_zero, add_zero]
          have hveq : f.toLinearMap c.1.1 - w1 (K + 1) = N.d v_top := hv_top_eq.symm
          change w1 (K + 1) - f.toLinearMap c.1.1 + N.d v_top = 0
          rw [← hveq]
          abel
        · exact hw2_base.2 m (by omega)
      have hdw2 : barDiff N w2 = barMap f g'' := by
        simp only [w2, g'', map_add, map_sub, hdw1, barDiff_sq, add_zero, barMap_comm_diff]
      obtain ⟨u0, hu0_mem, hdu0⟩ := (ih n).1 g'' hg''_mem hdg'' ⟨w2, hw2_mem, hdw2⟩
      refine ⟨u0 + u1 + c_sing, add_mem (add_mem ?_ hu1_mem) hc_sing_mem, ?_⟩
      · exact ⟨hu0_mem.1, fun m hm => hu0_mem.2 m (by omega)⟩
      · simp only [map_add, hdu0, g'', g']
        abel
    · intro z hz hdz
      have hz_top_mem : z (K + 1) ∈ N.grade (n + 2 * ((K + 1 : ℕ) : ℤ)) := hz.1 (K + 1)
      have hdz_top : N.d (z (K + 1)) = 0 := by
        have := congrArg (fun a : ℕ →₀ N.carrier => a (K + 1)) hdz
        rw [barDiff_apply, hz.2 (K + 2) (by omega), smul_zero, add_zero] at this
        exact this
      let mdeg := n + 2 * ((K + 1 : ℕ) : ℤ)
      obtain ⟨c, hc⟩ := (hf mdeg).2 (Submodule.Quotient.mk ⟨⟨z (K + 1), hz_top_mem⟩, hdz_top⟩)
      obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ at hc
      rw [Submodule.Quotient.eq] at hc
      rcases hc with ⟨w_top, hw_top_mem, hw_top_eq⟩
      let c_sing : ℕ →₀ M.carrier := Finsupp.single (K + 1) c.1.1
      have hc_sing_mem : c_sing ∈ barTrunc M (K + 1) n := by
        refine ⟨fun m => ?_, fun m hm => by simp [c_sing, Nat.ne_of_gt hm]⟩
        by_cases hm : m = K + 1
        · subst hm; simpa [c_sing] using c.1.2
        · simp [c_sing, hm]
      have hdc_sing : barDiff M c_sing ∈ barTrunc M K (n + 1) := by
        refine ⟨(barDiff_trunc hc_sing_mem).1, fun m hm => ?_⟩
        by_cases hm1 : m = K + 1
        · subst hm1
          simp only [c_sing, barDiff_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by omega : (K + 2 : ℕ) ≠ K + 1), smul_zero, add_zero]
          exact (c.2 : M.d c.1.1 = 0)
        · exact (barDiff_trunc hc_sing_mem).2 m (by omega)
      -- Wait: `c_sing` has `barDiff M c_sing = Finsupp.single K (δ • c)` in degree `n + 1`, which might NOT be 0!
      -- So we solve `barDiff M g0 = barDiff M c_sing`? NO, we need `g0 ∈ barTrunc M K n`? Wait: `g0` is in `barTrunc M K n`,
      -- wait: `barDiff M (c_sing - g0) = 0` ONLY if `barDiff M c_sing` is a boundary in `barTrunc M K (n+1)`!
      -- Why IS `barDiff M c_sing` a boundary?
      -- Look at `z' := z - barMap f c_sing + barDiff N (Finsupp.single (K+1) w_top)`!
      -- Notice `z'(K+1) = z(K+1) - f(c) + N.d w_top = 0` (`hw_top_eq`: `f(c) - z(K+1) = N.d w_top`? Wait sign: `-w_top` gives `z'(K+1) = z(K+1) - f(c) - N.d(-w_top) = 0`)!
      -- Wait: `barDiff N z' = barDiff N z - barMap f (barDiff M c_sing) + 0 = - barMap f (barDiff M c_sing)`!
      -- That means `barMap f (barDiff M c_sing) = barDiff N (-z')` where `-z' ∈ barTrunc N K n`!!
      -- BY INJECTIVITY (`(ih (n + 1)).1`) APPLIED TO `barDiff M c_sing ∈ barTrunc M K (n + 1)`:
      -- `barDiff M c_sing = barDiff M g0` for some `g0 ∈ barTrunc M K n`!!
      -- THEN `g1 := c_sing - g0 ∈ barTrunc M (K+1) n` HAS `barDiff M g1 = 0`!
      -- AND `z' + barMap f g0 ∈ barTrunc N K n` HAS `barDiff N (z' + barMap f g0) = -barMap f (barDiff M c_sing) + barMap f (barDiff M g0) = 0`!
      -- THEN BY SURJECTIVITY (`(ih n).2`) ON `z' + barMap f g0`, WE GET `g2 ∈ barTrunc M K n` and `w2 ∈ barTrunc N K (n-1)` WITH:
      -- `(z' + barMap f g0) - barMap f g2 = barDiff N w2`, i.e., `z - barMap f (c_sing - g0 + g2) = barDiff N (w2 + Finsupp.single (K+1) w_top)`!!
      let w_sing : ℕ →₀ N.carrier := Finsupp.single (K + 1) (-w_top)
      have hw_sing_mem : w_sing ∈ barTrunc N (K + 1) (n - 1) := by
        refine ⟨fun m => ?_, fun m hm => by simp [w_sing, Nat.ne_of_gt hm]⟩
        by_cases hm : m = K + 1
        · subst hm
          have heq : (n - 1) + 2 * ((K + 1 : ℕ) : ℤ) = mdeg - 1 := by
            dsimp [mdeg]; push_cast; omega
          rw [heq]
          simpa [w_sing] using neg_mem hw_top_mem
        · simp [w_sing, hm]
      let z' := z - barMap f c_sing - barDiff N w_sing
      have hz'_mem : z' ∈ barTrunc N K n := by
        have hz'_base : z' ∈ barTrunc N (K + 1) n := by
          refine sub_mem (sub_mem hz (barMap_trunc f hc_sing_mem)) ?_
          have h := barDiff_trunc hw_sing_mem
          have heq : (n - 1) + 1 = n := by omega
          rwa [heq] at h
        refine ⟨hz'_base.1, fun m hm => ?_⟩
        by_cases hm1 : m = K + 1
        · subst hm1
          simp only [z', Finsupp.coe_sub, Pi.sub_apply, barMap_apply, c_sing,
            Finsupp.single_eq_same, barDiff_apply, w_sing,
            Finsupp.single_eq_of_ne (by omega : (K + 2 : ℕ) ≠ K + 1), smul_zero, add_zero,
            map_neg]
          have hweq : N.d w_top = f.toLinearMap c.1.1 - z (K + 1) := hw_top_eq
          change z (K + 1) - f.toLinearMap c.1.1 - -N.d w_top = 0
          rw [hweq]
          abel
        · exact hz'_base.2 m (by omega)
      have hdz' : barDiff N (-z') = barMap f (barDiff M c_sing) := by
        simp only [z', map_neg, map_sub, hdz, zero_sub, barDiff_sq, sub_zero, neg_sub,
          neg_neg, barMap_comm_diff]
      obtain ⟨g0, hg0_mem, hdg0⟩ := (ih (n + 1)).1 (barDiff M c_sing) hdc_sing (barDiff_sq M c_sing)
        ⟨-z', by
          have heq : (n + 1) - 1 = n := by omega
          rw [heq]
          exact neg_mem hz'_mem, hdz'⟩
      have hdg0' : barDiff M g0 = barDiff M c_sing := hdg0
      have hg0_n : g0 ∈ barTrunc M K n := by
        have heq : (n + 1) - 1 = n := by omega
        rwa [heq] at hg0_mem
      have hdz'_g0 : barDiff N (z' + barMap f g0) = 0 := by
        rw [map_add, ← barMap_comm_diff, hdg0', ← neg_inj]
        simp only [neg_add_rev, neg_zero]
        have : -barDiff N z' = barDiff N (-z') := (map_neg _ z').symm
        rw [this, hdz']
        abel
      obtain ⟨g2, w2, hg2_mem, hdg2, hw2_mem, hz2_eq⟩ :=
        (ih n).2 (z' + barMap f g0) (add_mem hz'_mem (barMap_trunc f hg0_n)) hdz'_g0
      refine ⟨c_sing - g0 + g2, w2 + w_sing, ?_, ?_, add_mem ?_ hw_sing_mem, ?_⟩
      · exact add_mem (sub_mem hc_sing_mem ⟨hg0_n.1, fun m hm => hg0_n.2 m (by omega)⟩)
          ⟨hg2_mem.1, fun m hm => hg2_mem.2 m (by omega)⟩
      · simp [map_add, map_sub, hdg0', hdg2]
      · exact ⟨hw2_mem.1, fun m hm => hw2_mem.2 m (by omega)⟩
      · simp only [map_add, map_sub, ← hz2_eq, z']
        abel

/-- Quasi-isomorphisms in `DGMod (koszulEnv R π)` induce isomorphisms on `barCohom _ n`. -/
theorem barCohomFunctor_inverts (R : Type) [CommRing R] (π : R) (n : ℤ) :
    (dgModIsQuasiIso (koszulEnv R π)).IsInvertedBy (barCohomFunctor R π n) := by
  intro M N f hf
  have hbij : Function.Bijective (barCohomMap f n) := by
    constructor
    · intro a b hab
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
      have hdiff : barCohomMap f n (Submodule.Quotient.mk (a - b)) = 0 := by
        rw [Submodule.Quotient.mk_sub, map_sub, hab, sub_self]
      change Submodule.Quotient.mk _ = (0 : barCohom N n) at hdiff
      rw [Submodule.Quotient.mk_eq_zero] at hdiff
      rcases hdiff with ⟨w, hw, hdw⟩
      let K := max ((a.1.1 - b.1.1).support.sup id) (w.support.sup id)
      have hab_trunc : a.1.1 - b.1.1 ∈ barTrunc M K n := by
        refine ⟨sub_mem a.1.2 b.1.2, fun m hm => ?_⟩
        by_contra hne
        have hmem : m ∈ (a.1.1 - b.1.1).support := Finsupp.mem_support_iff.mpr hne
        have hle : m ≤ (a.1.1 - b.1.1).support.sup id := Finset.le_sup (f := id) hmem
        omega
      have hw_trunc : w ∈ barTrunc N K (n - 1) := by
        refine ⟨hw, fun m hm => ?_⟩
        by_contra hne
        have hmem : m ∈ w.support := Finsupp.mem_support_iff.mpr hne
        have hle : m ≤ w.support.sup id := Finset.le_sup (f := id) hmem
        omega
      have hdab : barDiff M (a.1.1 - b.1.1) = 0 := by
        rw [map_sub, a.2, b.2, sub_zero]
      obtain ⟨u, hu, hdu⟩ := (trunc_qis_aux f hf K n).1 (a.1.1 - b.1.1) hab_trunc hdab
        ⟨w, hw_trunc, hdw⟩
      rw [Submodule.Quotient.eq]
      exact ⟨u, hu.1, hdu⟩
    · intro y
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      let K := y.1.1.support.sup id
      have hy_trunc : y.1.1 ∈ barTrunc N K n := by
        refine ⟨y.1.2, fun m hm => ?_⟩
        by_contra hne
        have hmem : m ∈ y.1.1.support := Finsupp.mem_support_iff.mpr hne
        have hle : m ≤ y.1.1.support.sup id := Finset.le_sup (f := id) hmem
        omega
      obtain ⟨g, w, hg, hdg, hw, hzw⟩ := (trunc_qis_aux f hf K n).2 y.1.1 hy_trunc y.2
      refine ⟨Submodule.Quotient.mk ⟨⟨g, hg.1⟩, hdg⟩, ?_⟩
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk y
      rw [Submodule.Quotient.eq]
      refine ⟨-w, neg_mem hw.1, ?_⟩
      change barDiff N (-w) = barMap f g - y.1.1
      rw [map_neg, ← hzw]
      abel
  let e : barCohom M n ≃ₗ[R] barCohom N n := LinearEquiv.ofBijective (barCohomMap f n) hbij
  refine ⟨⟨ModuleCat.ofHom e.symm.toLinearMap, ?_, ?_⟩⟩
  · apply ModuleCat.hom_ext; ext x; exact e.symm_apply_apply x
  · apply ModuleCat.hom_ext; ext x; exact e.apply_symm_apply x

end BarInvariant

section Calculations

/-- `barCohom (dgModZero B) n` is subsingleton for all `n`. -/
theorem barCohom_zero_subsingleton (R : Type) [CommRing R] (π : R) (n : ℤ) :
    Subsingleton (barCohom (dgModZero (koszulEnv R π)) n) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  have hz : ∀ x : barCocycle (dgModZero (koszulEnv R π)) n, x = 0 := by
    intro x
    ext m
    rfl
  rw [hz a, hz b]

/-- `barCohom ((koszulEnv R π).asDGMod) n` vanishes for every `n ≠ 0` when `R` is a DVR. -/
theorem barCohom_base_subsingleton (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (π : R) (hπ : Irreducible π) {n : ℤ} (hn : n ≠ 0) :
    Subsingleton (barCohom (koszulEnv R π).asDGMod n) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  -- Show every cocycle `c` in `barCocycle (koszulEnv R π).asDGMod n` is a coboundary!
  have hcob : ∀ c : barCocycle (koszulEnv R π).asDGMod n,
      c ∈ barCoboundary (koszulEnv R π).asDGMod n := by
    intro ⟨⟨c, hc_mem⟩, hdc⟩
    by_cases hpos : 0 < n
    · have hc0 : c = 0 := by
        ext m
        have hgt0 : n + 2 * (m : ℤ) ≠ 0 := by omega
        have hgt1 : n + 2 * (m : ℤ) ≠ -1 := by omega
        have hgt2 : n + 2 * (m : ℤ) ≠ -2 := by omega
        have hm := (mem_koszulEnv_other π hgt0 hgt1 hgt2 (c m)).mp (hc_mem m)
        rw [hm]; rfl
      change ∃ u ∈ barGrade (koszulEnv R π).asDGMod (n - 1), barDiff _ u = c
      exact ⟨0, zero_mem _, by rw [map_zero, hc0]⟩
    · have hneg : n < 0 := lt_of_le_of_ne (not_lt.mp hpos) hn
      by_cases heven : n % 2 = 0
      · -- `n = -2 * k` with `k ≥ 1`
        have hk_pos : 1 ≤ (-n) / 2 := by omega
        let k : ℕ := ((-n) / 2).toNat
        have hk_eq : (k : ℤ) = (-n) / 2 := Int.toNat_of_nonneg (by omega)
        have hn_eq : n = -(2 * (k : ℤ)) := by omega
        have hk1 : 1 ≤ k := by omega
        -- Only `m = k` (degree 0) and `m = k - 1` (degree -2) can be nonzero!
        have hcm_k := hc_mem k
        have hdeg_k : n + 2 * (k : ℤ) = 0 := by omega
        change c k ∈ (koszulEnv R π).grade (n + 2 * (k : ℤ)) at hcm_k
        rw [hdeg_k] at hcm_k
        rcases (mem_koszulEnv_zero π (c k)).mp hcm_k with ⟨v, hv⟩
        have hcm_k1 := hc_mem (k - 1)
        have hdeg_k1 : n + 2 * ((k - 1 : ℕ) : ℤ) = -2 := by
          have : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := Int.ofNat_sub hk1
          omega
        change c (k - 1) ∈ (koszulEnv R π).grade (n + 2 * ((k - 1 : ℕ) : ℤ)) at hcm_k1
        rw [hdeg_k1] at hcm_k1
        rcases (mem_koszulEnv_neg_two π (c (k - 1))).mp hcm_k1 with ⟨u, hu⟩
        -- Cocycle condition at `m = k - 1`: `d_B(u e₁e₂) + δ • (v • 1) = 0` -> `v = u * π`!
        have hdc_k1 := congrArg (fun g : ℕ →₀ (koszulEnv R π).asDGMod.carrier => g (k - 1)) hdc
        rw [barDiff_apply, show (k - 1) + 1 = k by omega] at hdc_k1
        have hu_eq : c (k - 1) = ⟨0, 0, 0, u⟩ := by
          rw [← hu,
            show ∀ (s : R) (x : KoszulQuad R), s • x = ⟨s * x.c0, s * x.c1, s * x.c2, s * x.c12⟩ from
              fun _ _ => rfl]
          congr 1 <;> ring
        have hv_eq : c k = ⟨v, 0, 0, 0⟩ := by
          rw [← hv,
            show ∀ (s : R) (x : KoszulQuad R), s • x = ⟨s * x.c0, s * x.c1, s * x.c2, s * x.c12⟩ from
              fun _ _ => rfl]
          congr 1 <;> ring
        rw [hu_eq, hv_eq] at hdc_k1
        have hv_u : v = u * π := by
          simp only [Finsupp.coe_zero, Pi.zero_apply] at hdc_k1
          let u_c : (koszulEnv R π).asDGMod.carrier := (⟨0, 0, 0, u⟩ : KoszulQuad R)
          let v_c : (koszulEnv R π).asDGMod.carrier := (⟨v, 0, 0, 0⟩ : KoszulQuad R)
          have hcomp2 : ((koszulEnv R π).asDGMod.d u_c + deltaElem π • v_c).c1 = 0 := by
            have h1 := congrArg KoszulQuad.c1 hdc_k1
            change ((koszulEnv R π).asDGMod.d u_c + deltaElem π • v_c).c1 = (0 : KoszulQuad R).c1 at h1
            exact h1
          have hdiff_c1 : ∀ x y : (koszulEnv R π).asDGMod.carrier, (x + y).c1 = x.c1 + y.c1 :=
            fun _ _ => rfl
          have hd_c1 : ((koszulEnv R π).asDGMod.d u_c).c1 = -(u * π) := rfl
          have hs_c1 : (deltaElem π • v_c).c1 = v := by
            have hmul : ∀ (x : (koszulEnv R π).carrier) (y : (koszulEnv R π).asDGMod.carrier), x • y =
                ⟨x.c0 * y.c0, x.c0 * y.c1 + x.c1 * y.c0, x.c0 * y.c2 + x.c2 * y.c0,
                  x.c0 * y.c12 + x.c12 * y.c0 + x.c1 * y.c2 - x.c2 * y.c1⟩ := fun _ _ => rfl
            rw [hmul]
            dsimp only [deltaElem, v_c]
            ring
          rw [hdiff_c1, hd_c1, hs_c1] at hcomp2
          exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg, add_comm]; exact hcomp2)
        -- Witness: `w := single k ⟨0, u, 0, 0⟩` (in degree `-1`, so `barGrade (n - 1)`)!
        let u_elem : (koszulEnv R π).asDGMod.carrier := (⟨0, u, 0, 0⟩ : KoszulQuad R)
        let w : ℕ →₀ (koszulEnv R π).asDGMod.carrier := Finsupp.single k u_elem
        refine ⟨w, ?_, ?_⟩
        · intro m
          by_cases hm : m = k
          · subst hm
            have hdeg : (n - 1) + 2 * (k : ℤ) = -1 := by omega
            have hwk : w k = u_elem := Finsupp.single_eq_same
            rw [hwk]
            change u_elem ∈ (koszulEnv R π).grade ((n - 1) + 2 * (k : ℤ))
            rw [hdeg]
            exact (mem_koszulEnv_neg_one π ⟨0, u, 0, 0⟩).mpr ⟨u, 0, by
              simp_rw [show ∀ (s : R) (x : KoszulQuad R), s • x = ⟨s * x.c0, s * x.c1, s * x.c2, s * x.c12⟩ from
                  fun _ _ => rfl,
                show ∀ x y : KoszulQuad R, x + y = ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c12 + y.c12⟩ from
                  fun _ _ => rfl]
              congr 1 <;> ring⟩
          · have hwm : w m = 0 := Finsupp.single_eq_of_ne hm
            rw [hwm]
            exact zero_mem _
        · ext m
          rw [barDiff_apply]
          by_cases hm_k : m = k
          · subst hm_k
            have hwk : w k = u_elem := Finsupp.single_eq_same
            have hwk1 : w (k + 1) = 0 := Finsupp.single_eq_of_ne (by omega)
            rw [hwk, hwk1, smul_zero, add_zero, hv_eq, hv_u]
            change KoszulQuad.mk ((u + 0) * π) (-(0 * π)) (0 * π) 0 = KoszulQuad.mk (u * π) 0 0 0
            congr 1 <;> ring
          · by_cases hm_k1 : m = k - 1
            · subst hm_k1
              rw [show (k - 1) + 1 = k by omega]
              have hwk1 : w (k - 1) = 0 := Finsupp.single_eq_of_ne (by omega)
              have hwk : w k = u_elem := Finsupp.single_eq_same
              rw [hwk1, hwk, map_zero, zero_add, hu_eq]
              change KoszulQuad.mk (0 * 0) (0 * u + 1 * 0) (0 * 0 + (-1) * 0)
                  (0 * 0 + 0 * 0 + 1 * 0 - (-1) * u) =
                KoszulQuad.mk 0 0 0 u
              congr 1 <;> ring
            · have hm_other : n + 2 * (m : ℤ) ≠ 0 ∧ n + 2 * (m : ℤ) ≠ -1 ∧ n + 2 * (m : ℤ) ≠ -2 := by
                have : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := Int.ofNat_sub hk1
                omega
              have hcm := (mem_koszulEnv_other π hm_other.1 hm_other.2.1 hm_other.2.2 (c m)).mp
                (hc_mem m)
              rw [hcm]
              have hne1 : m ≠ k := hm_k
              have hne2 : m + 1 ≠ k := by omega
              have hwm : w m = 0 := Finsupp.single_eq_of_ne hne1
              have hwm1 : w (m + 1) = 0 := Finsupp.single_eq_of_ne hne2
              rw [hwm, hwm1, map_zero, smul_zero, add_zero]
              rfl
      · -- `n = -2 * k - 1` with `k ≥ 0`
        let k : ℕ := ((-n - 1) / 2).toNat
        have hk_eq : (k : ℤ) = (-n - 1) / 2 := Int.toNat_of_nonneg (by omega)
        have hn_eq : n = -(2 * (k : ℤ)) - 1 := by omega
        have hcm_k := hc_mem k
        have hdeg_k : n + 2 * (k : ℤ) = -1 := by omega
        change c k ∈ (koszulEnv R π).grade (n + 2 * (k : ℤ)) at hcm_k
        rw [hdeg_k] at hcm_k
        rcases (mem_koszulEnv_neg_one π (c k)).mp hcm_k with ⟨r1, r2, hr⟩
        have hr_eq : c k = ⟨0, r1, r2, 0⟩ := by
          rw [← hr]
          simp_rw [show ∀ (s : R) (x : KoszulQuad R), s • x = ⟨s * x.c0, s * x.c1, s * x.c2, s * x.c12⟩ from
              fun _ _ => rfl,
            show ∀ x y : KoszulQuad R, x + y = ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c12 + y.c12⟩ from
              fun _ _ => rfl]
          congr 1 <;> ring
        -- Cocycle condition at `m = k`: `(r1 + r2) * π = 0`, so `r2 = -r1`!
        have hdc_k := congrArg (fun g : ℕ →₀ (koszulEnv R π).asDGMod.carrier => g k) hdc
        rw [barDiff_apply] at hdc_k
        have hcm_k1 := hc_mem (k + 1)
        have hdeg_k1 : n + 2 * ((k + 1 : ℕ) : ℤ) = 1 := by push_cast; omega
        have hne0 : n + 2 * ((k + 1 : ℕ) : ℤ) ≠ 0 := by omega
        have hne1 : n + 2 * ((k + 1 : ℕ) : ℤ) ≠ -1 := by omega
        have hne2 : n + 2 * ((k + 1 : ℕ) : ℤ) ≠ -2 := by omega
        have hc_k1_0 : c (k + 1) = (0 : (koszulEnv R π).asDGMod.carrier) :=
          (mem_koszulEnv_other π hne0 hne1 hne2 (c (k + 1))).mp hcm_k1
        rw [hc_k1_0, smul_zero, add_zero, hr_eq] at hdc_k
        have hrpi : (r1 + r2) * π = 0 := congrArg KoszulQuad.c0 hdc_k
        have hr12 : r1 + r2 = 0 := (mul_eq_zero.mp hrpi).resolve_right hπ.ne_zero
        have hr2 : r2 = -r1 := eq_neg_of_add_eq_zero_right hr12
        -- Witness: `w := single (k + 1) ⟨r1, 0, 0, 0⟩`!
        let r1_elem : (koszulEnv R π).asDGMod.carrier := (⟨r1, 0, 0, 0⟩ : KoszulQuad R)
        let w : ℕ →₀ (koszulEnv R π).asDGMod.carrier := Finsupp.single (k + 1) r1_elem
        refine ⟨w, ?_, ?_⟩
        · intro m
          by_cases hm : m = k + 1
          · subst hm
            have hdeg : (n - 1) + 2 * ((k + 1 : ℕ) : ℤ) = 0 := by push_cast; omega
            have hwk1 : w (k + 1) = r1_elem := Finsupp.single_eq_same
            rw [hwk1]
            change r1_elem ∈ (koszulEnv R π).grade ((n - 1) + 2 * ((k + 1 : ℕ) : ℤ))
            rw [hdeg]
            exact (mem_koszulEnv_zero π ⟨r1, 0, 0, 0⟩).mpr ⟨r1, by
              rw [show ∀ (s : R) (x : KoszulQuad R), s • x = ⟨s * x.c0, s * x.c1, s * x.c2, s * x.c12⟩ from
                  fun _ _ => rfl]
              congr 1 <;> ring⟩
          · have hwm : w m = 0 := Finsupp.single_eq_of_ne hm
            rw [hwm]
            exact zero_mem _
        · ext m
          rw [barDiff_apply]
          by_cases hm_k : m = k
          · subst hm_k
            have hwk : w k = 0 := Finsupp.single_eq_of_ne (by omega)
            have hwk1 : w (k + 1) = r1_elem := Finsupp.single_eq_same
            rw [hwk, hwk1, map_zero, zero_add, hr_eq, hr2]
            have hmul : ∀ (x : (koszulEnv R π).carrier) (y : (koszulEnv R π).asDGMod.carrier), x • y =
                ⟨x.c0 * y.c0, x.c0 * y.c1 + x.c1 * y.c0, x.c0 * y.c2 + x.c2 * y.c0,
                  x.c0 * y.c12 + x.c12 * y.c0 + x.c1 * y.c2 - x.c2 * y.c1⟩ := fun _ _ => rfl
            rw [hmul]
            dsimp only [deltaElem, r1_elem]
            congr 1 <;> ring
          · by_cases hm_k1 : m = k + 1
            · subst hm_k1
              have hwk1 : w (k + 1) = r1_elem := Finsupp.single_eq_same
              have hwk2 : w (k + 1 + 1) = 0 := Finsupp.single_eq_of_ne (by omega)
              rw [hwk1, hwk2, smul_zero, add_zero, hc_k1_0]
              change KoszulQuad.mk ((0 + 0) * π) (-(0 * π)) (0 * π) 0 = KoszulQuad.mk 0 0 0 0
              congr 1 <;> ring
            · have hm_other : n + 2 * (m : ℤ) ≠ 0 ∧ n + 2 * (m : ℤ) ≠ -1 ∧ n + 2 * (m : ℤ) ≠ -2 := by
                omega
              have hcm := (mem_koszulEnv_other π hm_other.1 hm_other.2.1 hm_other.2.2 (c m)).mp
                (hc_mem m)
              rw [hcm]
              have hne1' : m ≠ k + 1 := hm_k1
              have hne2' : m + 1 ≠ k + 1 := by omega
              have hwm : w m = 0 := Finsupp.single_eq_of_ne hne1'
              have hwm1 : w (m + 1) = 0 := Finsupp.single_eq_of_ne hne2'
              rw [hwm, hwm1, map_zero, smul_zero, add_zero]
              rfl
  rw [show Submodule.Quotient.mk a = 0 from (Submodule.Quotient.mk_eq_zero _).mpr (hcob a),
    show Submodule.Quotient.mk b = 0 from (Submodule.Quotient.mk_eq_zero _).mpr (hcob b)]

/-- Shifting `M` by `k` shifts `barCohom` degree by `k`: if `barCohom M (n + k)` is
subsingleton, so is `barCohom (dgModShift M k) n`. -/
theorem barCohom_shift_subsingleton {R : Type} [CommRing R] {π : R}
    (M : DGMod (koszulEnv R π)) (k n : ℤ)
    (hsub : Subsingleton (barCohom M (n + k))) :
    Subsingleton (barCohom (dgModShift M k) n) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  have hcob : ∀ c : barCocycle (dgModShift M k) n,
      c ∈ barCoboundary (dgModShift M k) n := by
    intro ⟨⟨c, hc_mem⟩, hdc⟩
    have hc_mem' : c ∈ barGrade M (n + k) := by
      intro m
      have heq : (n + k) + 2 * (m : ℤ) = (n + 2 * (m : ℤ)) + k := by omega
      rw [heq]
      exact hc_mem m
    have hdc' : barDiff M (c.mapRange id rfl) = 0 := by
      let c' : ℕ →₀ M.carrier := c.mapRange id rfl
      ext m
      by_cases hk : k % 2 = 0
      · have hm := congrArg (fun g : ℕ →₀ (dgModShift M k).carrier => g m) hdc
        rw [barDiff_apply] at hm
        change (if k % 2 = 0 then (1 : ℤ) else -1) • M.d (c' m) +
            (if k % 2 = 0 then M.bMod else Module.compHom M.carrier (koszulEnv R π).sign).smul
              (deltaElem π) (c' (m + 1)) = 0 at hm
        rw [if_pos hk, if_pos hk, one_smul] at hm
        rw [barDiff_apply]
        change M.d (c' m) + deltaElem π • c' (m + 1) = 0
        exact hm
      · have hm := congrArg (fun g : ℕ →₀ (dgModShift M k).carrier => g m) hdc
        rw [barDiff_apply] at hm
        change (if k % 2 = 0 then (1 : ℤ) else -1) • M.d (c' m) +
            (if k % 2 = 0 then M.bMod else Module.compHom M.carrier (koszulEnv R π).sign).smul
              (deltaElem π) (c' (m + 1)) = 0 at hm
        rw [if_neg hk, if_neg hk] at hm
        change -1 • M.d (c' m) + (koszulEnv R π).sign (deltaElem π) • c' (m + 1) = 0 at hm
        rw [neg_one_zsmul, deltaElem_sign, neg_smul, ← neg_add, neg_eq_zero] at hm
        rw [barDiff_apply]
        change M.d (c' m) + deltaElem π • c' (m + 1) = 0
        exact hm
    have hcyc0 := hsub.elim (Submodule.Quotient.mk ⟨⟨c.mapRange id rfl, hc_mem'⟩, hdc'⟩) 0
    rw [Submodule.Quotient.mk_eq_zero] at hcyc0
    rcases hcyc0 with ⟨u, hu_mem, hdu⟩
    let u' : ℕ →₀ (dgModShift M k).carrier := u.mapRange id rfl
    have hu_mem' : u' ∈ barGrade (dgModShift M k) (n - 1) := by
      intro m
      have heq : ((n - 1) + 2 * (m : ℤ)) + k = (n + k - 1) + 2 * (m : ℤ) := by omega
      change u m ∈ M.grade (((n - 1) + 2 * (m : ℤ)) + k)
      rw [heq]
      exact hu_mem m
    by_cases hk : k % 2 = 0
    · refine ⟨u', hu_mem', ?_⟩
      ext m
      rw [barDiff_apply]
      have h1 : (dgModShift M k).d (u' m) = M.d (u m) := by
        change (if k % 2 = 0 then (1 : ℤ) else -1) • M.d (u m) = M.d (u m)
        rw [if_pos hk, one_smul]
      have h2 : deltaElem π • u' (m + 1) = deltaElem π • u (m + 1) := by
        change (if k % 2 = 0 then M.bMod else Module.compHom M.carrier (koszulEnv R π).sign).smul
            (deltaElem π) (u (m + 1)) = deltaElem π • u (m + 1)
        rw [if_pos hk]
        rfl
      rw [h1, h2]
      have := congrArg (fun g : ℕ →₀ M.carrier => g m) hdu
      rwa [barDiff_apply] at this
    · refine ⟨-u', neg_mem hu_mem', ?_⟩
      ext m
      rw [barDiff_apply]
      have h1 : (dgModShift M k).d ((-u') m) = M.d (u m) := by
        change (if k % 2 = 0 then (1 : ℤ) else -1) • M.d (-u m) = M.d (u m)
        rw [if_neg hk, neg_one_zsmul, map_neg, neg_neg]
      have h2 : deltaElem π • (-u') (m + 1) = deltaElem π • u (m + 1) := by
        change (if k % 2 = 0 then M.bMod else Module.compHom M.carrier (koszulEnv R π).sign).smul
            (deltaElem π) (-u (m + 1)) = deltaElem π • u (m + 1)
        rw [if_neg hk]
        change (koszulEnv R π).sign (deltaElem π) • (-u (m + 1)) = deltaElem π • u (m + 1)
        rw [deltaElem_sign, neg_smul, smul_neg, neg_neg]
      rw [h1, h2]
      have := congrArg (fun g : ℕ →₀ M.carrier => g m) hdu
      rwa [barDiff_apply] at this
  rw [show Submodule.Quotient.mk a = 0 from (Submodule.Quotient.mk_eq_zero _).mpr (hcob a),
    show Submodule.Quotient.mk b = 0 from (Submodule.Quotient.mk_eq_zero _).mpr (hcob b)]

/-- Mapping cone preserves cohomology vanishing when shifted `M` and `N` vanish. -/
theorem barCohom_cone_subsingleton {R : Type} [CommRing R] {π : R}
    {M N : DGMod (koszulEnv R π)} (f : M ⟶ N) (n : ℤ)
    (hM : Subsingleton (barCohom (dgModShift M 1) n))
    (hN : Subsingleton (barCohom N n)) :
    Subsingleton (barCohom (dgModCone f) n) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  have hcob : ∀ c : barCocycle (dgModCone f) n, c ∈ barCoboundary (dgModCone f) n := by
    intro ⟨⟨c, hc_mem⟩, hdc⟩
    let fstM : ℕ →₀ N.carrier := c.mapRange Prod.fst rfl
    let sndM : ℕ →₀ (dgModShift M 1).carrier := c.mapRange Prod.snd rfl
    have hfst_mem : fstM ∈ barGrade N n := fun m => (hc_mem m).1
    have hsnd_mem : sndM ∈ barGrade (dgModShift M 1) n := fun m => (hc_mem m).2
    have hdsnd : barDiff (dgModShift M 1) sndM = 0 := by
      ext m
      rw [barDiff_apply]
      have hm := congrArg (fun g : ℕ →₀ (dgModCone f).carrier => (g m).2) hdc
      rw [barDiff_apply] at hm
      exact hm
    have hcycM := hM.elim (Submodule.Quotient.mk ⟨⟨sndM, hsnd_mem⟩, hdsnd⟩) 0
    rw [Submodule.Quotient.mk_eq_zero] at hcycM
    rcases hcycM with ⟨uM, huM_mem, hduM⟩
    let uM' : ℕ →₀ M.carrier := uM.mapRange id rfl
    let gN := fstM - barMap f uM'
    have hgN_mem : gN ∈ barGrade N n := by
      refine sub_mem hfst_mem ?_
      intro m
      rw [barMap_apply]
      have hm := huM_mem m
      change uM' m ∈ M.grade (((n - 1) + 2 * (m : ℤ)) + 1) at hm
      have heq : ((n - 1) + 2 * (m : ℤ)) + 1 = n + 2 * (m : ℤ) := by omega
      rw [heq] at hm
      exact f.grade_mem hm
    have hdgN : barDiff N gN = 0 := by
      ext m
      rw [barDiff_apply]
      simp only [gN, Finsupp.coe_sub, Pi.sub_apply, barMap_apply]
      have hm := congrArg (fun g : ℕ →₀ (dgModCone f).carrier => (g m).1) hdc
      rw [barDiff_apply] at hm
      have hc1 : N.d (fstM m) + f.toLinearMap (sndM m) + deltaElem π • fstM (m + 1) = 0 := by
        change ((dgModCone f).d (c m) + deltaElem π • c (m + 1)).1 = 0 at hm
        exact hm
      have hdm := congrArg (fun g : ℕ →₀ (dgModShift M 1).carrier => g m) hduM
      rw [barDiff_apply] at hdm
      change (-1 : ℤ) • M.d (uM' m) + (koszulEnv R π).sign (deltaElem π) • uM' (m + 1) =
        sndM m at hdm
      rw [neg_one_zsmul, deltaElem_sign, neg_smul] at hdm
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      rw [map_sub, smul_sub, ← hc1]
      have hf1 : f.toLinearMap (sndM m) = - N.d (f.toLinearMap (uM' m)) -
          deltaElem π • f.toLinearMap (uM' (m + 1)) := by
        rw [← hdm, map_add, map_neg, map_neg, f.comm_d, map_smul]
        abel
      rw [hf1]
      abel
    have hcycN := hN.elim (Submodule.Quotient.mk ⟨⟨gN, hgN_mem⟩, hdgN⟩) 0
    rw [Submodule.Quotient.mk_eq_zero] at hcycN
    rcases hcycN with ⟨uN, huN_mem, hduN⟩
    let u : ℕ →₀ (dgModCone f).carrier :=
      Finsupp.zipWith (fun x y => (x, y)) rfl uN uM
    refine ⟨u, ?_, ?_⟩
    · intro m
      exact ⟨huN_mem m, huM_mem m⟩
    · refine Finsupp.ext fun m => Prod.ext ?_ ?_
      · rw [barDiff_apply]
        have huN_m := congrArg (fun g : ℕ →₀ N.carrier => g m) hduN
        rw [barDiff_apply] at huN_m
        simp only [gN, Finsupp.coe_sub, Pi.sub_apply, barMap_apply] at huN_m
        change (N.d (uN m) + f.toLinearMap (uM m)) + deltaElem π • uN (m + 1) = fstM m
        have hf_eq : f.toLinearMap (uM m) = f.toLinearMap (uM' m) := rfl
        rw [hf_eq, add_right_comm, huN_m, sub_add_cancel]
      · rw [barDiff_apply]
        have hdm := congrArg (fun g : ℕ →₀ (dgModShift M 1).carrier => g m) hduM
        rw [barDiff_apply] at hdm
        change (dgModShift M 1).d (uM m) + deltaElem π • uM (m + 1) = sndM m
        exact hdm
  rw [show Submodule.Quotient.mk a = 0 from (Submodule.Quotient.mk_eq_zero _).mpr (hcob a),
    show Submodule.Quotient.mk b = 0 from (Submodule.Quotient.mk_eq_zero _).mpr (hcob b)]

/-- For `k`, `barCohom (resFieldDGMod R π hπ) (-2 * k)` is nontrivial for every `k : ℕ`. -/
theorem barCohom_resField_nontrivial {R : Type} [CommRing R] [IsLocalRing R]
    (π : R) (hπ : π ∈ IsLocalRing.maximalIdeal R) (k : ℕ) :
    ¬ Subsingleton (barCohom (resFieldDGMod R π hπ) (-2 * (k : ℤ))) := by
  let M := resFieldDGMod R π hπ
  let oneM : M.carrier := (1 : IsLocalRing.ResidueField R)
  let g0 : ℕ →₀ M.carrier := Finsupp.single k oneM
  have hg0_mem : g0 ∈ barGrade M (-2 * (k : ℤ)) := by
    intro m
    by_cases hm : m = k
    · rw [hm]
      have hdeg : -2 * (k : ℤ) + 2 * (k : ℤ) = 0 := by omega
      rw [hdeg]
      change g0 k ∈ (⊤ : Submodule R (IsLocalRing.ResidueField R))
      trivial
    · dsimp only [g0]
      rw [Finsupp.single_apply, if_neg (Ne.symm hm)]
      exact zero_mem _
  have hd0 : ∀ (g : ℕ →₀ M.carrier), barDiff M g = 0 := by
    intro g
    ext m
    rw [barDiff_apply]
    have hdM : M.d (g m) = 0 := rfl
    have hsm : deltaElem π • g (m + 1) = 0 := by
      let x : IsLocalRing.ResidueField R := g (m + 1)
      change IsLocalRing.residue R (deltaElem π).c0 * x = 0
      have hc0 : (deltaElem π).c0 = 0 := rfl
      rw [hc0, map_zero, zero_mul]
    rw [hdM, hsm, add_zero]
    rfl
  let cyc : barCocycle M (-2 * (k : ℤ)) := ⟨⟨g0, hg0_mem⟩, hd0 g0⟩
  intro hsub
  have hzero := hsub.elim (Submodule.Quotient.mk cyc) 0
  rw [Submodule.Quotient.mk_eq_zero] at hzero
  rcases hzero with ⟨u, hu_mem, hdu⟩
  rw [hd0 u] at hdu
  have h10 := congrArg (fun g : ℕ →₀ M.carrier => g k) hdu
  simp only [Finsupp.coe_zero, Pi.zero_apply] at h10
  dsimp only [cyc, g0] at h10
  rw [Finsupp.single_eq_same] at h10
  change (0 : IsLocalRing.ResidueField R) = 1 at h10
  exact zero_ne_one h10

end Calculations

/-- Main OMA proof combining all parts of `OMA.S_mo_484619.main`. -/
theorem part_main :
    (∀ (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R], ∃ π : R, Irreducible π) ∧
    ∀ (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (π : R) (hπ : Irreducible π),
      (∀ i : ℤ, Module.Free R ((koszulRes R π).grade i)) ∧
      (koszulAug R π ((IsLocalRing.mem_maximalIdeal π).mpr hπ.not_isUnit)).IsQuasiIso ∧
      (∀ (a b : (koszulRes R π).carrier),
        (koszulEnv R π).d (koszulTensorMap R π a b) =
          koszulTensorMap R π ((koszulRes R π).d a) b +
          koszulTensorMap R π ((koszulRes R π).sign a) ((koszulRes R π).d b)) ∧
      (∀ {i j : ℤ} (a b c d : (koszulRes R π).carrier),
        b ∈ (koszulRes R π).grade i → c ∈ (koszulRes R π).grade j →
        koszulTensorMap R π a b * koszulTensorMap R π c d =
          (if (i * j) % 2 = 0 then (1 : ℤ) else -1) • koszulTensorMap R π (a * c) (b * d)) ∧
      ∀ (D : Type 1) [Category.{0} D] (Q : DGMod (koszulEnv R π) ⥤ D)
        [Q.IsLocalization (dgModIsQuasiIso (koszulEnv R π))],
        ¬ InThickSpan (koszulEnv R π) D Q
          (Q.obj (resFieldDGMod R π ((IsLocalRing.mem_maximalIdeal π).mpr hπ.not_isUnit))) := by
  refine ⟨dvr_exists_irreducible, fun R _ _ _ π hπ => ?_⟩
  refine ⟨koszulRes_grade_free R π, koszulAug_isQuasiIso R π hπ,
    koszulTensorMap_d π, fun a b c d hb hc => koszulTensorMap_mul π a b c d hb hc, ?_⟩
  intro D _ Q _ hthick
  let L : ℤ → D ⥤ ModuleCat.{0} R := fun n =>
    Localization.lift (barCohomFunctor R π n) (barCohomFunctor_inverts R π n) Q
  let hfac : ∀ n, Q ⋙ L n ≅ barCohomFunctor R π n := fun n =>
    Localization.fac (barCohomFunctor R π n) (barCohomFunctor_inverts R π n) Q
  have hsub_iso : ∀ (M : DGMod (koszulEnv R π)) (n : ℤ),
      Subsingleton (barCohom M n) → Subsingleton ((L n).obj (Q.obj M)) := by
    intro M n hM
    let e := (hfac n).app M
    refine ⟨fun a b => ?_⟩
    have h1 := hM.elim (e.hom.hom a) (e.hom.hom b)
    have ha : e.inv.hom (e.hom.hom a) = a := congrArg (fun φ => φ.hom a) e.hom_inv_id
    have hb : e.inv.hom (e.hom.hom b) = b := congrArg (fun φ => φ.hom b) e.hom_inv_id
    exact ha.symm.trans ((congrArg e.inv.hom h1).trans hb)
  have hsub_back : ∀ (M : DGMod (koszulEnv R π)) (n : ℤ),
      Subsingleton ((L n).obj (Q.obj M)) → Subsingleton (barCohom M n) := by
    intro M n hM
    let e := (hfac n).app M
    refine ⟨fun a b => ?_⟩
    have h1 := hM.elim (e.inv.hom a) (e.inv.hom b)
    have ha : e.hom.hom (e.inv.hom a) = a := congrArg (fun φ => φ.hom a) e.inv_hom_id
    have hb : e.hom.hom (e.inv.hom b) = b := congrArg (fun φ => φ.hom b) e.inv_hom_id
    exact ha.symm.trans ((congrArg e.hom.hom h1).trans hb)
  have hbound : ∀ X : D, InThickSpan (koszulEnv R π) D Q X →
      ∃ N : ℕ, ∀ n : ℤ, (N : ℤ) < |n| → Subsingleton ((L n).obj X) := by
    intro X hX
    induction hX with
    | zero => exact ⟨0, fun n _ => hsub_iso _ n (barCohom_zero_subsingleton R π n)⟩
    | base =>
      exact ⟨0, fun n hn => hsub_iso _ n (barCohom_base_subsingleton R π hπ (abs_pos.mp hn))⟩
    | @shift M k _ ih =>
      rcases ih with ⟨N, hN⟩
      refine ⟨N + k.natAbs, fun n hn => ?_⟩
      apply hsub_iso _ n
      apply barCohom_shift_subsingleton
      apply hsub_back
      apply hN
      have htri : |n| ≤ |n + k| + (k.natAbs : ℤ) := by
        simpa [Int.natCast_natAbs, sub_eq_add_neg] using abs_add_le (n + k) (-k)
      omega
    | @cone M N f _ _ ihM ihN =>
      rcases ihM with ⟨NM, hNM⟩
      rcases ihN with ⟨NN, hNN⟩
      refine ⟨max NM NN + 1, fun n hn => ?_⟩
      apply hsub_iso _ n
      apply barCohom_cone_subsingleton
      · apply barCohom_shift_subsingleton
        apply hsub_back
        apply hNM
        have htri : |n| ≤ |n + 1| + 1 := by
          simpa using abs_add_le (n + 1) (-1)
        omega
      · apply hsub_back
        apply hNN
        omega
    | @retract X Y i r hir _ ih =>
      rcases ih with ⟨N, hN⟩
      refine ⟨N, fun n hn => ?_⟩
      have hX_sub := hN n hn
      refine ⟨fun a b => ?_⟩
      have h1 := hX_sub.elim ((L n).map i |>.hom a) ((L n).map i |>.hom b)
      have hid : (L n).map i ≫ (L n).map r = 𝟙 ((L n).obj Y) := by
        rw [← (L n).map_comp, hir, (L n).map_id]
      have ha : ((L n).map r).hom (((L n).map i).hom a) = a :=
        congrArg (fun φ => φ.hom a) hid
      have hb : ((L n).map r).hom (((L n).map i).hom b) = b :=
        congrArg (fun φ => φ.hom b) hid
      exact ha.symm.trans ((congrArg ((L n).map r).hom h1).trans hb)
  obtain ⟨N, hN⟩ := hbound _ hthick
  have hsub := hsub_back _ (-2 * ((N + 1 : ℕ) : ℤ))
    (hN (-2 * ((N + 1 : ℕ) : ℤ)) (by rw [abs_of_nonpos (by omega)]; omega))
  exact barCohom_resField_nontrivial π ((IsLocalRing.mem_maximalIdeal π).mpr hπ.not_isUnit) (N + 1) hsub

end OMA.Proof_mo_484619

/-- Root-level OMA solution theorem proving `OMA.S_mo_484619.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_484619.main :=
  OMA.Proof_mo_484619.part_main
