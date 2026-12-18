import OMAStatements.S_mo_472821

open AlgebraicGeometry CategoryTheory RingTheory.Sequence
open scoped Pointwise

namespace OMA.S_mo_472821_Proof

private lemma le_localRingDepth_iff (R : Type*) [CommRing R] [IsLocalRing R] (n : ℕ) :
    (n : ℕ∞) ≤ OMA.S_mo_472821.localRingDepth R ↔
      ∃ rs : List R, rs.length = n ∧ (∀ r ∈ rs, r ∈ IsLocalRing.maximalIdeal R) ∧
        IsRegular R rs := by
  constructor
  · intro h
    cases n with
    | zero =>
      exact ⟨[], rfl, by simp, IsRegular.nil R R⟩
    | succ m =>
      have hex : ∃ rs : { rs : List R // (∀ r ∈ rs, r ∈ IsLocalRing.maximalIdeal R) ∧
          IsRegular R rs }, m + 1 ≤ rs.1.length := by
        by_contra hno
        push Not at hno
        have hle : OMA.S_mo_472821.localRingDepth R ≤ (m : ℕ∞) := by
          refine iSup_le fun rs ↦ ?_
          exact_mod_cast Nat.le_of_lt_succ (hno rs)
        have hbad : ((m + 1 : ℕ) : ℕ∞) ≤ (m : ℕ∞) := h.trans hle
        exact absurd (Nat.cast_le.mp hbad) (by omega)
      obtain ⟨⟨rs, hmem, hreg⟩, hlen⟩ := hex
      refine ⟨rs.take (m + 1), List.length_take_of_le hlen,
        fun r hr ↦ hmem r (List.mem_of_mem_take hr), ?_⟩
      have hw' : IsWeaklyRegular R (rs.take (m + 1) ++ rs.drop (m + 1)) := by
        rw [List.take_append_drop]
        exact hreg.toIsWeaklyRegular
      have hw : IsWeaklyRegular R (rs.take (m + 1)) :=
        ((isWeaklyRegular_append_iff R (rs.take (m + 1)) (rs.drop (m + 1))).mp hw').1
      exact IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal R
        (fun r hr ↦ hmem r (List.mem_of_mem_take hr)) hw
  · rintro ⟨rs, hlen, hmem, hreg⟩
    rw [← hlen]
    exact le_iSup (fun x : { rs : List R // (∀ r ∈ rs, r ∈ IsLocalRing.maximalIdeal R) ∧
      IsRegular R rs } ↦ (x.1.length : ℕ∞)) ⟨rs, hmem, hreg⟩

private lemma exists_isSMulRegular_of_flat_of_map_maximalIdeal {A B : Type*}
    [CommRing A] [CommRing B] [Algebra A B] [IsNoetherianRing A]
    [IsLocalRing A] [IsLocalRing B] [IsLocalHom (algebraMap A B)] [Module.Flat A B]
    (hm : (IsLocalRing.maximalIdeal A).map (algebraMap A B) = IsLocalRing.maximalIdeal B)
    {b : B} (hb_mem : b ∈ IsLocalRing.maximalIdeal B) (hb : IsSMulRegular B b) :
    ∃ a ∈ IsLocalRing.maximalIdeal A, IsSMulRegular A a := by
  have : Module.FaithfullyFlat A B := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hinj : Function.Injective (algebraMap A B) := FaithfulSMul.algebraMap_injective A B
  have hann : Module.annihilator A (A ⧸ IsLocalRing.maximalIdeal A) =
      IsLocalRing.maximalIdeal A := by
    rw [Ideal.annihilator_quotient]
  rw [← hann, ← IsSMulRegular.subsingleton_linearMap_iff]
  by_contra hns
  have : Nontrivial ((A ⧸ IsLocalRing.maximalIdeal A) →ₗ[A] A) :=
    not_subsingleton_iff_nontrivial.mp hns
  obtain ⟨f, hf⟩ := exists_ne (0 : (A ⧸ IsLocalRing.maximalIdeal A) →ₗ[A] A)
  set a : A := f 1
  have ha0 : a ≠ 0 := by
    intro h0
    have hf1 : f 1 = 0 := h0
    apply hf
    refine LinearMap.ext fun x ↦ ?_
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hmk : Ideal.Quotient.mk (IsLocalRing.maximalIdeal A) r =
        r • (1 : A ⧸ IsLocalRing.maximalIdeal A) := by
      rw [Algebra.smul_def, mul_one]; rfl
    rw [hmk, map_smul, hf1, smul_zero, LinearMap.zero_apply]
  have hma : ∀ r ∈ IsLocalRing.maximalIdeal A, r * a = 0 := by
    intro r hr
    have h0 : r • (1 : A ⧸ IsLocalRing.maximalIdeal A) = 0 := by
      have : r • (1 : A ⧸ IsLocalRing.maximalIdeal A) =
          Ideal.Quotient.mk (IsLocalRing.maximalIdeal A) r := by
        rw [Algebra.smul_def, mul_one]; rfl
      rw [this, Ideal.Quotient.eq_zero_iff_mem]
      exact hr
    calc
      r * a = r • f 1 := rfl
      _ = f (r • (1 : A ⧸ IsLocalRing.maximalIdeal A)) := (map_smul f r 1).symm
      _ = f 0 := by rw [h0]
      _ = 0 := map_zero f
  let J : Ideal B := LinearMap.ker (LinearMap.mulRight B (algebraMap A B a))
  have hle : IsLocalRing.maximalIdeal A ≤ J.comap (algebraMap A B) := by
    intro r hr
    change algebraMap A B r * algebraMap A B a = 0
    rw [← map_mul, hma r hr, map_zero]
  have hJ : IsLocalRing.maximalIdeal B ≤ J := by
    rw [← hm]
    exact Ideal.map_le_iff_le_comap.mpr hle
  have hba : b * algebraMap A B a = 0 := hJ hb_mem
  have hba0 : algebraMap A B a = 0 := hb (by simpa [smul_eq_mul] using hba)
  exact ha0 (hinj (by rw [hba0, map_zero]))

private lemma exists_isRegular_quotient_of_exists_isRegular.{u} {B : Type u}
    [CommRing B] [IsNoetherianRing B] [IsLocalRing B]
    {b₀ : B} (hb₀_mem : b₀ ∈ IsLocalRing.maximalIdeal B) (hb₀ : IsSMulRegular B b₀)
    {Ib : Ideal B} (hIb : Ib = Ideal.span {b₀}) [IsLocalRing (B ⧸ Ib)]
    {n : ℕ} (hB : ∃ ss : List B, ss.length = n + 1 ∧
      (∀ s ∈ ss, s ∈ IsLocalRing.maximalIdeal B) ∧ IsRegular B ss) :
    ∃ tt : List (B ⧸ Ib), tt.length = n ∧
      (∀ t ∈ tt, t ∈ IsLocalRing.maximalIdeal (B ⧸ Ib)) ∧
      IsRegular (B ⧸ Ib) tt := by
  let I : Ideal B := IsLocalRing.maximalIdeal B
  have smul_lt_B : I • (⊤ : Submodule B (ModuleCat.of B B)) < ⊤ := by
    change I • (⊤ : Submodule B B) < ⊤
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
    exact (IsLocalRing.maximalIdeal.isMaximal B).ne_top.lt_top
  have h_ext : ∀ i < n + 1,
      Subsingleton (Abelian.Ext (ModuleCat.of B (Shrink.{u} (B ⧸ I))) (ModuleCat.of B B) i) :=
    ((ModuleCat.exists_isRegular_tfae.{u, u} I (n + 1) (ModuleCat.of B B) smul_lt_B).out 3 1).mp hB
  have h_ext_Q : ∀ i < n,
      Subsingleton (Abelian.Ext (ModuleCat.of B (Shrink.{u} (B ⧸ I)))
        (ModuleCat.of B (QuotSMulTop b₀ B)) i) := by
    intro i hi
    have zero1 := AddCommGrpCat.isZero_of_iff_subsingleton.mpr (h_ext i (by omega))
    have zero2 := AddCommGrpCat.isZero_of_iff_subsingleton.mpr (h_ext (i + 1) (by omega))
    exact AddCommGrpCat.subsingleton_of_isZero <| ShortComplex.Exact.isZero_of_both_zeros
      ((Abelian.Ext.covariant_sequence_exact₃' (ModuleCat.of B (Shrink.{u} (B ⧸ I)))
        (IsSMulRegular.smulShortComplex_shortExact (M := ModuleCat.of B B) hb₀)) i (i + 1) rfl)
      (zero1.eq_zero_of_src _) (zero2.eq_zero_of_tgt _)
  have : Nontrivial (QuotSMulTop b₀ B) :=
    nontrivial_quotSMulTop_of_mem_maximalIdeal B hb₀_mem
  have smul_lt_Q : I • (⊤ : Submodule B (ModuleCat.of B (QuotSMulTop b₀ B))) < ⊤ := by
    change I • (⊤ : Submodule B (QuotSMulTop b₀ B)) < ⊤
    exact (Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator
      (IsLocalRing.maximalIdeal_le_jacobson _)).symm.lt_top
  obtain ⟨rs, hlen, hmem, hreg⟩ :=
    ((ModuleCat.exists_isRegular_tfae.{u, u} I n
      (ModuleCat.of B (QuotSMulTop b₀ B)) smul_lt_Q).out 1 3).mp h_ext_Q
  have heq : b₀ • (⊤ : Submodule B B) = Ib := by
    rw [hIb, ← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top]
  let e : QuotSMulTop b₀ B ≃ₗ[B] (B ⧸ Ib) :=
    Submodule.quotEquivOfEq (b₀ • (⊤ : Submodule B B)) Ib heq
  have hregB : IsRegular (B ⧸ Ib) rs :=
    (e.isRegular_congr rs).mp hreg
  have hwQ : IsWeaklyRegular (B ⧸ Ib) (rs.map (Ideal.Quotient.mk Ib)) :=
    (isWeaklyRegular_map_algebraMap_iff (B ⧸ Ib) (B ⧸ Ib) rs).mpr
      hregB.toIsWeaklyRegular
  have : IsLocalHom (Ideal.Quotient.mk Ib) :=
    IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  have hmemQ : ∀ t ∈ rs.map (Ideal.Quotient.mk Ib),
      t ∈ IsLocalRing.maximalIdeal (B ⧸ Ib) := by
    intro t ht
    rcases List.mem_map.mp ht with ⟨r, hr, rfl⟩
    exact map_nonunit (Ideal.Quotient.mk Ib) r (hmem r hr)
  exact ⟨rs.map (Ideal.Quotient.mk Ib), by simp [hlen], hmemQ,
    IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal (B ⧸ Ib) hmemQ hwQ⟩

private lemma exists_isRegular_of_flat_of_map_maximalIdeal.{u} :
    ∀ (n : ℕ) {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
      [IsNoetherianRing A] [IsNoetherianRing B]
      [IsLocalRing A] [IsLocalRing B] [IsLocalHom (algebraMap A B)] [Module.Flat A B],
      (IsLocalRing.maximalIdeal A).map (algebraMap A B) = IsLocalRing.maximalIdeal B →
      (∃ ss : List B, ss.length = n ∧ (∀ s ∈ ss, s ∈ IsLocalRing.maximalIdeal B) ∧
        IsRegular B ss) →
      ∃ rs : List A, rs.length = n ∧ (∀ r ∈ rs, r ∈ IsLocalRing.maximalIdeal A) ∧
        IsRegular A rs := by
  intro n
  induction n with
  | zero =>
    intro A B _ _ _ _ _ _ _ _ _ _ _
    exact ⟨[], rfl, by simp, IsRegular.nil A A⟩
  | succ n ih =>
    intro A B _ _ _ _ _ _ _ _ _ hm hB
    obtain ⟨ss, hlen, hmem, hreg⟩ := hB
    cases ss with
    | nil => simp at hlen
    | cons b ss' =>
      have hb_mem : b ∈ IsLocalRing.maximalIdeal B := hmem b List.mem_cons_self
      have hb : IsSMulRegular B b := ((isRegular_cons_iff B b ss').mp hreg).1
      obtain ⟨a, ha_mem, ha⟩ := exists_isSMulRegular_of_flat_of_map_maximalIdeal hm hb_mem hb
      have hb₀_mem : algebraMap A B a ∈ IsLocalRing.maximalIdeal B :=
        map_nonunit (algebraMap A B) a ha_mem
      have hb₀ : IsSMulRegular B (algebraMap A B a) := by
        have hw : IsWeaklyRegular A [a] := (isWeaklyRegular_singleton_iff A a).mpr ha
        have hwB := hw.of_flat (S := B)
        exact (isWeaklyRegular_singleton_iff B (algebraMap A B a)).mp (by simpa using hwB)
      let Ia : Ideal A := Ideal.span {a}
      let Ib : Ideal B := Ia.map (algebraMap A B)
      have hIb_eq : Ib = Ideal.span {algebraMap A B a} := by
        simp [Ib, Ia, Ideal.map_span]
      have hIa_ne : Ia ≠ ⊤ :=
        ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal A).ne_top
          ((Ideal.span_singleton_le_iff_mem _).mpr ha_mem)
      have hIb_ne : Ib ≠ ⊤ := by
        rw [hIb_eq]
        exact ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal B).ne_top
          ((Ideal.span_singleton_le_iff_mem _).mpr hb₀_mem)
      have : Nontrivial (A ⧸ Ia) := Ideal.Quotient.nontrivial_iff.mpr hIa_ne
      have : Nontrivial (B ⧸ Ib) := Ideal.Quotient.nontrivial_iff.mpr hIb_ne
      have : IsLocalRing (A ⧸ Ia) :=
        IsLocalRing.of_surjective' (Ideal.Quotient.mk Ia) Ideal.Quotient.mk_surjective
      have : IsLocalRing (B ⧸ Ib) :=
        IsLocalRing.of_surjective' (Ideal.Quotient.mk Ib) Ideal.Quotient.mk_surjective
      have : Module.Flat (A ⧸ Ia) (B ⧸ Ib) :=
        Module.Flat.of_linearEquiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B Ia).toLinearEquiv
      have hcomp : (algebraMap (A ⧸ Ia) (B ⧸ Ib)).comp (Ideal.Quotient.mk Ia) =
          (Ideal.Quotient.mk Ib).comp (algebraMap A B) := by
        ext x
        rfl
      have hm' : (IsLocalRing.maximalIdeal (A ⧸ Ia)).map (algebraMap (A ⧸ Ia) (B ⧸ Ib)) =
          IsLocalRing.maximalIdeal (B ⧸ Ib) := by
        rw [← IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk Ia)
            Ideal.Quotient.mk_surjective,
          Ideal.map_map, hcomp, ← Ideal.map_map, hm,
          IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk Ib)
            Ideal.Quotient.mk_surjective]
      have : IsLocalHom (algebraMap (A ⧸ Ia) (B ⧸ Ib)) :=
        ((IsLocalRing.local_hom_TFAE (algebraMap (A ⧸ Ia) (B ⧸ Ib))).out 2 0).mp hm'.le
      have hB' : ∃ tt : List (B ⧸ Ib), tt.length = n ∧
          (∀ t ∈ tt, t ∈ IsLocalRing.maximalIdeal (B ⧸ Ib)) ∧ IsRegular (B ⧸ Ib) tt :=
        exists_isRegular_quotient_of_exists_isRegular hb₀_mem hb₀ hIb_eq ⟨b :: ss', hlen, hmem, hreg⟩
      obtain ⟨rs', hrs'_len, hrs'_mem, hrs'_reg⟩ := ih hm' hB'
      have hlift : ∃ rs : List A, rs.map (Ideal.Quotient.mk Ia) = rs' := by
        clear hrs'_len hrs'_mem hrs'_reg
        induction rs' with
        | nil => exact ⟨[], rfl⟩
        | cons r' t ih_l =>
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r'
          obtain ⟨l, rfl⟩ := ih_l
          exact ⟨r :: l, rfl⟩
      obtain ⟨rs, hrs_map⟩ := hlift
      have : IsLocalHom (Ideal.Quotient.mk Ia) :=
        IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
      have hrs_mem : ∀ r ∈ rs, r ∈ IsLocalRing.maximalIdeal A := by
        intro r hr
        have hmr : Ideal.Quotient.mk Ia r ∈ IsLocalRing.maximalIdeal (A ⧸ Ia) :=
          hrs'_mem _ (hrs_map ▸ List.mem_map_of_mem hr)
        rw [← IsLocalRing.maximalIdeal_comap (Ideal.Quotient.mk Ia)]
        exact hmr
      have heqA : Ia = a • (⊤ : Submodule A A) := by
        rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top]
      let eA : (A ⧸ Ia) ≃ₗ[A] QuotSMulTop a A := Submodule.quotEquivOfEq Ia (a • (⊤ : Submodule A A)) heqA
      have hregQ : IsRegular (QuotSMulTop a A) (rs.map (Ideal.Quotient.mk Ia)) := by
        rw [hrs_map]
        refine (eA.toAddEquiv.isRegular_congr ?_).mp hrs'_reg
        refine List.forall₂_same.mpr fun r' _ x ↦ ?_
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r'
        change eA ((Ideal.Quotient.mk Ia r) • x) = (Ideal.Quotient.mk Ia r) • eA x
        have h1 : (Ideal.Quotient.mk Ia r) • x = r • x := rfl
        have h2 : (Ideal.Quotient.mk Ia r) • eA x = r • eA x := rfl
        rw [h1, h2, map_smul]
      refine ⟨a :: rs, by simpa [← hrs_map] using congrArg Nat.succ hrs'_len, ?_,
        IsRegular.cons' ha hregQ⟩
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ha_mem
      · exact hrs_mem r hr

private lemma localRingDepth_eq_of_flat_of_map_maximalIdeal.{u} {A B : Type u}
    [CommRing A] [CommRing B] [Algebra A B]
    [IsNoetherianRing A] [IsNoetherianRing B]
    [IsLocalRing A] [IsLocalRing B] [IsLocalHom (algebraMap A B)] [Module.Flat A B]
    (hm : (IsLocalRing.maximalIdeal A).map (algebraMap A B) = IsLocalRing.maximalIdeal B) :
    OMA.S_mo_472821.localRingDepth A = OMA.S_mo_472821.localRingDepth B := by
  have : Module.FaithfullyFlat A B := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hiff : ∀ n : ℕ, (n : ℕ∞) ≤ OMA.S_mo_472821.localRingDepth A ↔
      (n : ℕ∞) ≤ OMA.S_mo_472821.localRingDepth B := by
    intro n
    rw [le_localRingDepth_iff, le_localRingDepth_iff]
    constructor
    · rintro ⟨rs, hlen, hmem, hreg⟩
      refine ⟨rs.map (algebraMap A B), by simp [hlen], ?_, hreg.of_faithfullyFlat⟩
      intro s hs
      rcases List.mem_map.mp hs with ⟨r, hr, rfl⟩
      exact map_nonunit (algebraMap A B) r (hmem r hr)
    · exact exists_isRegular_of_flat_of_map_maximalIdeal n hm
  cases hA : OMA.S_mo_472821.localRingDepth A with
  | top =>
    cases hB : OMA.S_mo_472821.localRingDepth B with
    | top => rfl
    | coe b =>
      have hbad : ((b + 1 : ℕ) : ℕ∞) ≤ (b : ℕ∞) := by
        rw [← hB, ← hiff (b + 1), hA]
        exact le_top
      exact absurd (Nat.cast_le.mp hbad) (by omega)
  | coe a =>
    cases hB : OMA.S_mo_472821.localRingDepth B with
    | top =>
      have hbad : ((a + 1 : ℕ) : ℕ∞) ≤ (a : ℕ∞) := by
        rw [← hA, hiff (a + 1), hB]
        exact le_top
      exact absurd (Nat.cast_le.mp hbad) (by omega)
    | coe b =>
      have hab : a ≤ b := Nat.cast_le.mp (hB ▸ (hiff a).mp (hA ▸ le_rfl))
      have hba : b ≤ a := Nat.cast_le.mp (hA ▸ (hiff b).mpr (hB ▸ le_rfl))
      exact congrArg Nat.cast (le_antisymm hab hba)

private lemma ringKrullDim_eq_of_flat_of_map_maximalIdeal.{u} {A B : Type u}
    [CommRing A] [CommRing B] [Algebra A B]
    [IsNoetherianRing A] [IsNoetherianRing B]
    [IsLocalRing A] [IsLocalRing B] [IsLocalHom (algebraMap A B)] [Module.Flat A B]
    (hm : (IsLocalRing.maximalIdeal A).map (algebraMap A B) = IsLocalRing.maximalIdeal B) :
    ringKrullDim A = ringKrullDim B := by
  have : (IsLocalRing.maximalIdeal B).LiesOver (IsLocalRing.maximalIdeal A) :=
    ⟨(IsLocalRing.maximalIdeal_comap (algebraMap A B)).symm⟩
  have hht := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown
    (R := A) (S := B) (IsLocalRing.maximalIdeal A) (IsLocalRing.maximalIdeal B)
  rw [hm] at hht
  have hbot : (IsLocalRing.maximalIdeal B).map
      (Ideal.Quotient.mk (IsLocalRing.maximalIdeal B)) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hx
    rcases hx with ⟨y, hy, rfl⟩
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hy
  rw [hbot, Ideal.height_bot, add_zero] at hht
  rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim,
    ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, hht]

private lemma stalk_dim_and_depth_eq_of_etale.{u} {X Y : Scheme.{u}} [IsLocallyNoetherian X]
    (f : Y ⟶ X) [Etale f] (y : Y) :
    ringKrullDim (X.presheaf.stalk (f y)) = ringKrullDim (Y.presheaf.stalk y) ∧
    OMA.S_mo_472821.localRingDepth (X.presheaf.stalk (f y)) =
      OMA.S_mo_472821.localRingDepth (Y.presheaf.stalk y) := by
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian f
  algebraize [(f.stalkMap y).hom]
  have : IsLocalHom (algebraMap (X.presheaf.stalk (f y)) (Y.presheaf.stalk y)) :=
    inferInstanceAs (IsLocalHom (f.stalkMap y).hom)
  have : Module.Flat (X.presheaf.stalk (f y)) (Y.presheaf.stalk y) :=
    Flat.stalkMap f y
  have : Algebra.EssFiniteType (X.presheaf.stalk (f y)) (Y.presheaf.stalk y) := by
    rw [← RingHom.essFiniteType_algebraMap, RingHom.algebraMap_toAlgebra]
    exact LocallyOfFiniteType.stalkMap f y
  have : Algebra.FormallyUnramified (X.presheaf.stalk (f y)) (Y.presheaf.stalk y) := by
    rw [← RingHom.formallyUnramified_algebraMap, RingHom.algebraMap_toAlgebra]
    exact FormallyUnramified.stalkMap f y
  have hm : (IsLocalRing.maximalIdeal (X.presheaf.stalk (f y))).map
      (algebraMap (X.presheaf.stalk (f y)) (Y.presheaf.stalk y)) =
      IsLocalRing.maximalIdeal (Y.presheaf.stalk y) :=
    Algebra.FormallyUnramified.map_maximalIdeal
  exact ⟨ringKrullDim_eq_of_flat_of_map_maximalIdeal hm,
    localRingDepth_eq_of_flat_of_map_maximalIdeal hm⟩

end OMA.S_mo_472821_Proof

theorem OMA.solution : type_of% @OMA.S_mo_472821.main := by
  intro k X _
  constructor
  · intro Y f _ hX y
    have ⟨hdim, hdep⟩ := OMA.S_mo_472821_Proof.stalk_dim_and_depth_eq_of_etale f y
    rw [← hdim, ← hdep]
    exact hX (f y)
  · intro 𝒰 h𝒰 x
    have hmem : (∀ x : X, ∃ i, x ∈ Set.range (𝒰.f i)) ∧ ∀ i, Etale (𝒰.f i) :=
      (Scheme.presieve₀_mem_precoverage_iff (P := @Etale) 𝒰.toPreZeroHypercover).mp 𝒰.mem₀
    obtain ⟨i, y, rfl⟩ := hmem.1 x
    have : Etale (𝒰.f i) := hmem.2 i
    have ⟨hdim, hdep⟩ := OMA.S_mo_472821_Proof.stalk_dim_and_depth_eq_of_etale (𝒰.f i) y
    rw [hdim, hdep]
    exact h𝒰 i y
