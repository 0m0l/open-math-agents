import OMAStatements.S_mo_71956
import Mathlib
-- Credit: @pankajarm

open IsLocalRing

namespace X289A

variable {B : Type} [CommRing B] [IsLocalRing B] [IsNoetherianRing B]

lemma quot_nontriv {t : B} (ht : t ∈ maximalIdeal B) : Nontrivial (B ⧸ Ideal.span {t}) :=
  Ideal.Quotient.nontrivial_iff.mpr (by
    intro h
    exact (maximalIdeal.isMaximal B).ne_top (top_le_iff.mp (h ▸ (Ideal.span_singleton_le_iff_mem _).mpr ht)))

lemma quot_local {t : B} (ht : t ∈ maximalIdeal B) : IsLocalRing (B ⧸ Ideal.span {t}) := by
  haveI := quot_nontriv ht
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective

lemma map_max {t : B} (ht : t ∈ maximalIdeal B) [IsLocalRing (B ⧸ Ideal.span {t})] :
    (maximalIdeal B).map (Ideal.Quotient.mk (Ideal.span {t})) = maximalIdeal (B ⧸ Ideal.span {t}) := by
  have hI : Ideal.span {t} ≠ ⊤ := fun h =>
    (maximalIdeal.isMaximal B).ne_top (top_le_iff.mp (h ▸ (Ideal.span_singleton_le_iff_mem _).mpr ht))
  ext x
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  have : IsLocalHom (Ideal.Quotient.mk (Ideal.span {t})) :=
    IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  simp [sup_eq_left.mpr (le_maximalIdeal hI), isUnit_map_iff]

/-- lifting generators -/
lemma lift_gens {t : B} (ht : t ∈ maximalIdeal B) [IsLocalRing (B ⧸ Ideal.span {t})] :
    ∃ L : Finset B, L.card ≤ (maximalIdeal (B ⧸ Ideal.span {t})).spanFinrank ∧
      (L : Set B) ⊆ maximalIdeal B ∧
      maximalIdeal B = Ideal.span (L : Set B) ⊔ Ideal.span {t} := by
  have hfg : (maximalIdeal (B ⧸ Ideal.span {t})).FG := (maximalIdeal _).fg_of_isNoetherianRing
  obtain ⟨S, hS, hspan⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank hfg
  classical
  choose f hf using fun s : B ⧸ Ideal.span {t} => Ideal.Quotient.mk_surjective s
  have hsub : ((S.image f : Finset B) : Set B) ⊆ maximalIdeal B := by
    intro x hx
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx
    obtain ⟨s, hs, rfl⟩ := hx
    have hs' : s ∈ maximalIdeal (B ⧸ Ideal.span {t}) := by
      rw [← hspan]; exact Submodule.subset_span hs
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hs'
    rw [SetLike.mem_coe, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu; apply hs'; rw [← hf s]; exact hu.map _
  refine ⟨S.image f, (Finset.card_image_le).trans hS.le, hsub, ?_⟩
  apply le_antisymm
  · intro x hx
    have hx' : Ideal.Quotient.mk (Ideal.span {t}) x ∈ maximalIdeal (B ⧸ Ideal.span {t}) := by
      rw [← map_max ht]; exact Ideal.mem_map_of_mem _ hx
    have hmap : Ideal.map (Ideal.Quotient.mk (Ideal.span {t})) (Ideal.span ((S.image f : Finset B) : Set B))
        = maximalIdeal (B ⧸ Ideal.span {t}) := by
      rw [Ideal.map_span, ← hspan]
      congr 1
      ext y; simp [hf]
    rw [← hmap, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hx'
    obtain ⟨y, hy, hyx⟩ := hx'
    rw [Ideal.Quotient.eq] at hyx
    have : x = y - (y - x) := by ring
    rw [this]
    exact Ideal.sub_mem _ (Ideal.mem_sup_left hy) (Ideal.mem_sup_right hyx)
  · exact sup_le ((Ideal.span_le).mpr hsub) ((Ideal.span_singleton_le_iff_mem _).mpr ht)

lemma G1 {t : B} (ht : t ∈ maximalIdeal B) [IsLocalRing (B ⧸ Ideal.span {t})] :
    (maximalIdeal B).spanFinrank ≤ (maximalIdeal (B ⧸ Ideal.span {t})).spanFinrank + 1 := by
  classical
  obtain ⟨L, hL, -, heq⟩ := lift_gens ht
  have : maximalIdeal B = Ideal.span ((insert t L : Finset B) : Set B) := by
    rw [heq, Finset.coe_insert, Ideal.span_insert, sup_comm]
  rw [this]
  refine (Submodule.spanFinrank_span_le_ncard_of_finite (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  exact (Finset.card_insert_le _ _).trans (by omega)

lemma G2 {t : B} (ht : t ∈ maximalIdeal B) [IsLocalRing (B ⧸ Ideal.span {t})]
    (ht2 : t ∈ maximalIdeal B ^ 2) :
    (maximalIdeal B).spanFinrank ≤ (maximalIdeal (B ⧸ Ideal.span {t})).spanFinrank := by
  classical
  obtain ⟨L, hL, hsub, heq⟩ := lift_gens ht
  have hle : maximalIdeal B ≤ Ideal.span (L : Set B) := by
    apply Submodule.le_of_le_smul_of_le_jacobson_bot (maximalIdeal B).fg_of_isNoetherianRing
      (IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top).ge
    conv_lhs => rw [heq]
    apply sup_le_sup_left
    rw [Ideal.span_singleton_le_iff_mem, smul_eq_mul, ← pow_two]
    exact ht2
  have : maximalIdeal B = Ideal.span (L : Set B) :=
    le_antisymm hle ((Ideal.span_le).mpr hsub)
  rw [this]
  refine (Submodule.spanFinrank_span_le_ncard_of_finite (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  exact hL

lemma G3 {t : B} (ht : t ∈ maximalIdeal B) [IsLocalRing (B ⧸ Ideal.span {t})]
    (ht2 : t ∉ maximalIdeal B ^ 2) :
    (maximalIdeal (B ⧸ Ideal.span {t})).spanFinrank + 1 ≤ (maximalIdeal B).spanFinrank := by
  classical
  set K := ResidueField B
  set V := CotangentSpace B
  set v : V := (maximalIdeal B).toCotangent ⟨t, ht⟩ with hvdef
  have hv : v ≠ 0 := by
    rw [hvdef, Ne, Ideal.toCotangent_eq_zero]; exact ht2
  set W := V ⧸ (K ∙ v)
  have hdim : Module.finrank K W + 1 = (maximalIdeal B).spanFinrank := by
    rw [IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace,
      ← Submodule.finrank_quotient_add_finrank (K ∙ v), finrank_span_singleton hv]
  set n := Module.finrank K W
  let b := Module.finBasis K W
  choose l hl using fun i => Submodule.mkQ_surjective (K ∙ v) (b i)
  choose g hg using fun i => (maximalIdeal B).toCotangent_surjective (l i)
  let s : Set (maximalIdeal B) := insert ⟨t, ht⟩ (Set.range g)
  have hN : Submodule.span K ((maximalIdeal B).toCotangent '' s) = ⊤ := by
    set N := Submodule.span K ((maximalIdeal B).toCotangent '' s)
    have hvN : (K ∙ v) ≤ N := by
      rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.subset_span ⟨⟨t, ht⟩, Set.mem_insert _ _, rfl⟩
    have hmap : Submodule.map (K ∙ v).mkQ N = ⊤ := by
      rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine ⟨l i, ?_, hl i⟩
      rw [← hg i]
      exact Submodule.subset_span ⟨g i, Set.mem_insert_of_mem _ ⟨i, rfl⟩, rfl⟩
    have := Submodule.comap_map_mkQ (K ∙ v) N
    rw [hmap, Submodule.comap_top, sup_eq_right.mpr hvN] at this
    exact this.symm
  rw [IsLocalRing.CotangentSpace.span_image_eq_top_iff] at hN
  have hm : maximalIdeal B = Ideal.span (Subtype.val '' s) := by
    have := congrArg (Submodule.map (maximalIdeal B).subtype) hN
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype] at this
    exact this.symm
  have hm' : maximalIdeal (B ⧸ Ideal.span {t}) =
      Ideal.span (Set.range (fun i => Ideal.Quotient.mk (Ideal.span {t}) (g i : B))) := by
    rw [← map_max ht, congrArg (Ideal.map (Ideal.Quotient.mk (Ideal.span {t}))) hm, Ideal.map_span]
    have : (Ideal.Quotient.mk (Ideal.span {t})) '' (Subtype.val '' s) =
        insert 0 (Set.range (fun i => Ideal.Quotient.mk (Ideal.span {t}) (g i : B))) := by
      have h0 : Ideal.Quotient.mk (Ideal.span {t}) t = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self t)
      simp only [s, Set.image_insert_eq, ← Set.range_comp, h0]
      rfl
    rw [this, Ideal.span_insert, Ideal.span_singleton_eq_bot.mpr rfl, bot_sup_eq]
  rw [hm', ← hdim, add_le_add_iff_right]
  have hfin : (Set.range (fun i => Ideal.Quotient.mk (Ideal.span {t}) (g i : B))) =
      ((Finset.univ.image (fun i => Ideal.Quotient.mk (Ideal.span {t}) (g i : B))) : Set _) := by
    simp
  rw [hfin]
  refine (Submodule.spanFinrank_span_le_ncard_of_finite (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  exact Finset.card_image_le.trans (by simp [n])

omit [CommRing B] [IsLocalRing B] [IsNoetherianRing B] in
lemma fin_of (x : WithBot ℕ∞) (a : ℕ) (h1 : x ≤ (a : WithBot ℕ∞)) (h2 : 0 ≤ x) :
    ∃ n : ℕ, x = (n : WithBot ℕ∞) := by
  induction x using WithBot.recBotCoe with
  | bot => exact absurd h2 (by simp)
  | coe y =>
    induction y using ENat.recTopCoe with
    | top =>
      exfalso
      have : ((⊤ : ℕ∞) : WithBot ℕ∞) ≤ ((a : ℕ∞) : WithBot ℕ∞) := h1
      rw [WithBot.coe_le_coe] at this
      exact ENat.coe_ne_top a (top_le_iff.mp this)
    | coe n => exact ⟨n, rfl⟩

theorem part1 (t : B) (hreg : t ∈ nonZeroDivisors B) (ht : t ∈ maximalIdeal B) :
    (IsRegularLocalRing (B ⧸ Ideal.span {t}) ↔
          IsRegularLocalRing B ∧ t ∉ maximalIdeal B ^ 2) := by
  haveI := quot_nontriv ht
  haveI : IsLocalRing (B ⧸ Ideal.span {t}) := quot_local ht
  have hdim := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors hreg ht
  have hB := ringKrullDim_le_spanFinrank_maximalIdeal B
  have hQ := ringKrullDim_le_spanFinrank_maximalIdeal (B ⧸ Ideal.span {t})
  obtain ⟨D, hD⟩ := fin_of _ _ hQ (ringKrullDim_nonneg_of_nontrivial)
  rw [hD] at hdim hQ
  rw [← hdim] at hB
  have g1 := G1 ht
  rw [isRegularLocalRing_iff, isRegularLocalRing_iff, hD, ← hdim]
  set e := (maximalIdeal B).spanFinrank
  set e' := (maximalIdeal (B ⧸ Ideal.span {t})).spanFinrank
  have hQ' : D ≤ e' := by exact_mod_cast hQ
  have hB' : D + 1 ≤ e := by exact_mod_cast hB
  constructor
  · intro h
    have h' : e' = D := by exact_mod_cast h
    have hne : t ∉ maximalIdeal B ^ 2 := by
      intro h2
      have := G2 ht h2
      omega
    refine ⟨?_, hne⟩
    have : e = D + 1 := by omega
    rw [this]; push_cast; rfl
  · rintro ⟨h, hne⟩
    have h' : e = D + 1 := by exact_mod_cast h
    have := G3 ht hne
    have : e' = D := by omega
    rw [this]

end X289A


open OMA.S_mo_71956

namespace X289B

noncomputable def weqv {A : Type} [CommRing A] {g : Polynomial A} {I : Ideal A}
    (H : g.IsDistinguishedAt I) [IsAdicComplete I A] :
    (Polynomial A ⧸ Ideal.span {g}) ≃+* (PowerSeries A ⧸ Ideal.span {(g : PowerSeries A)}) :=
  H.algEquivQuotient.toRingEquiv

lemma weqv_C {A : Type} [CommRing A] {g : Polynomial A} {I : Ideal A}
    (H : g.IsDistinguishedAt I) [IsAdicComplete I A] (a : A) :
    weqv H (Ideal.Quotient.mk _ (Polynomial.C a)) = Ideal.Quotient.mk _ (PowerSeries.C a) := by
  simp [weqv]

lemma weqv_X {A : Type} [CommRing A] {g : Polynomial A} {I : Ideal A}
    (H : g.IsDistinguishedAt I) [IsAdicComplete I A] :
    weqv H (Ideal.Quotient.mk _ Polynomial.X) = Ideal.Quotient.mk _ PowerSeries.X := by
  simp [weqv]

noncomputable def iotaG (R : Type) [CommRing R] : PowerSeries R →+* PowerSeries R :=
  (PowerSeries.substAlgHom (R := R) (S := R)
    (PowerSeries.HasSubst.X_pow (R := R) two_ne_zero)).toRingHom

lemma iotaG_coeff (R : Type) [CommRing R] (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (iotaG R f) = if 2 ∣ n then PowerSeries.coeff (n / 2) f else 0 := by
  simp [iotaG, PowerSeries.coe_substAlgHom]

lemma locIntClosed {R : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] {S : Type} [CommRing S]
    [Algebra R S] (M : Submonoid R) (hM : M ≤ nonZeroDivisors R) [IsLocalization M S]
    (z : S) (hz : IsIntegral R z) : ∃ r : R, algebraMap R S r = z := by
  let K := FractionRing R
  have hu : ∀ y : M, IsUnit (algebraMap R K y) := fun y =>
    IsUnit.mk0 _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (hM y.2))
  let σ : S →+* K := IsLocalization.lift hu
  have hσ : σ.comp (algebraMap R S) = algebraMap R K := IsLocalization.lift_comp hu
  have hinj : Function.Injective σ := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    obtain ⟨⟨a, m⟩, rfl⟩ := IsLocalization.mk'_surjective M w
    rw [IsLocalization.lift_mk'_spec] at hw
    rw [mul_zero] at hw
    have ha : a = 0 := IsFractionRing.injective R K (by rw [map_zero]; exact hw)
    show IsLocalization.mk' S a m = 0
    rw [ha, IsLocalization.mk'_zero]
  have hzK : IsIntegral R (σ z) :=
    IsIntegral.map_of_comp_eq (RingHom.id R) σ (by rw [hσ]; rfl) hz
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp hzK
  refine ⟨r, hinj ?_⟩
  rw [← hr, ← hσ]; rfl

variable (k : Type) [Field k]

abbrev OO := PowerSeries k
abbrev AA := PowerSeries (OO k)

noncomputable def tA : AA k := PowerSeries.C (PowerSeries.X : OO k)

noncomputable def g1 : Polynomial (AA k) :=
  Polynomial.X ^ 2 - Polynomial.C (tA k ^ 2 * PowerSeries.X)

lemma g1_monic : (g1 k).Monic := Polynomial.monic_X_pow_sub_C _ two_ne_zero

lemma g1_natDegree : (g1 k).natDegree = 2 := by
  rw [g1, Polynomial.natDegree_X_pow_sub_C]

lemma g1_dist : (g1 k).IsDistinguishedAt (Ideal.span {PowerSeries.X}) := by
  refine ⟨⟨fun {n} hn => ?_⟩, g1_monic k⟩
  rw [g1_natDegree] at hn
  interval_cases n
  · simp only [g1, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C_zero]
    simp only [OfNat.zero_ne_ofNat, ↓reduceIte, zero_sub, neg_mem_iff]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  · simp [g1, Polynomial.coeff_X_pow, ← map_pow]

lemma g1_coe : ((g1 k : Polynomial (AA k)) : PowerSeries (AA k)) =
    varY k ^ 2 - unifT k ^ 2 * varX k := by
  simp [g1, varY, unifT, varX, tA, map_mul, map_pow]

lemma g1_span : Ideal.span {varY k ^ 2 - unifT k ^ 2 * varX k} =
    Ideal.span {((g1 k : Polynomial (AA k)) : PowerSeries (AA k))} := by rw [g1_coe]

noncomputable def e1' : (Polynomial (AA k) ⧸ Ideal.span {g1 k}) ≃+*
    (PowerSeries (AA k) ⧸ Ideal.span {((g1 k : Polynomial (AA k)) : PowerSeries (AA k))}) :=
  weqv (g1_dist k)

noncomputable def e1 : RingEx1 k ≃+* (Polynomial (AA k) ⧸ Ideal.span {g1 k}) :=
  (Ideal.quotEquivOfEq (g1_span k)).trans (e1' k).symm

noncomputable def iota : AA k →+* AA k := iotaG (OO k)

lemma iota_coeff (f : AA k) (n : ℕ) :
    PowerSeries.coeff n (iota k f) = if 2 ∣ n then PowerSeries.coeff (n / 2) f else 0 :=
  iotaG_coeff _ f n

lemma iota_C (c : OO k) : iota k (PowerSeries.C c) = PowerSeries.C c := by
  ext n
  rw [iota_coeff, PowerSeries.coeff_C, PowerSeries.coeff_C]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h1 : n ≠ 0 := by omega
    by_cases h2 : 2 ∣ n
    · have : n / 2 ≠ 0 := by omega
      simp [h1, h2, this]
    · simp [h1, h2]

lemma iota_X : iota k PowerSeries.X = PowerSeries.X ^ 2 := by
  ext n
  rw [iota_coeff, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
  by_cases h2 : 2 ∣ n
  · by_cases h3 : n = 2
    · subst h3; simp
    · have : n / 2 ≠ 1 := by omega
      simp [h2, h3, this]
  · have h3 : n ≠ 2 := by omega
    simp [h2, h3]

lemma iota_tA : iota k (tA k) = tA k := iota_C k _

noncomputable def phi1 : Polynomial (AA k) →+* AA k :=
  Polynomial.eval₂RingHom (iota k) (tA k * PowerSeries.X)

lemma phi1_g1 : phi1 k (g1 k) = 0 := by
  simp [phi1, g1, iota_tA, iota_X, Polynomial.eval₂_mul, Polynomial.eval₂_pow]
  ring

noncomputable def phibar : (Polynomial (AA k) ⧸ Ideal.span {g1 k}) →+* AA k :=
  Ideal.Quotient.lift _ (phi1 k) (fun p hp => by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp hp
    rw [map_mul, phi1_g1, mul_zero])

lemma tA_ne : tA k ≠ 0 := by
  intro h
  have := congrArg (PowerSeries.coeff 0) h
  rw [tA, PowerSeries.coeff_C] at this
  simp at this

lemma phibar_inj : Function.Injective (phibar k) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hmod : Ideal.Quotient.mk (Ideal.span {g1 k}) p =
      Ideal.Quotient.mk (Ideal.span {g1 k}) (p %ₘ g1 k) := by
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton']
    refine ⟨p /ₘ g1 k, ?_⟩
    have := Polynomial.modByMonic_add_div p (g1 k)
    linear_combination this
  rw [hmod] at hx ⊢
  set r := p %ₘ g1 k
  have hdeg : r.natDegree ≤ 1 := by
    have h1 : r.natDegree < (g1 k).natDegree := Polynomial.natDegree_modByMonic_lt p (g1_monic k) (by
      intro h; have := g1_natDegree k; rw [h] at this; simp at this)
    rw [g1_natDegree] at h1
    omega
  have hr := Polynomial.eq_X_add_C_of_natDegree_le_one hdeg
  set a := r.coeff 0
  set b := r.coeff 1
  have hx' : iota k a + PowerSeries.X * (PowerSeries.C (PowerSeries.X : OO k) * iota k b) = 0 := by
    have : phibar k (Ideal.Quotient.mk _ r) = phi1 k r := rfl
    rw [this, hr] at hx
    simp only [phi1, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_X] at hx
    rw [← hx, tA]; ring
  have hX : (PowerSeries.X : OO k) ≠ 0 := PowerSeries.X_ne_zero
  have hab : a = 0 ∧ b = 0 := by
    constructor
    · refine PowerSeries.ext fun n => ?_
      have := congrArg (PowerSeries.coeff (2 * n)) hx'
      rw [map_add, iota_coeff, if_pos (dvd_mul_right 2 n), Nat.mul_div_cancel_left _ two_pos] at this
      rcases n with _ | m
      · rw [PowerSeries.coeff_zero_X_mul] at this; simpa using this
      · rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, PowerSeries.coeff_succ_X_mul,
          PowerSeries.coeff_C_mul, iota_coeff, if_neg (by omega)] at this
        simpa using this
    · refine PowerSeries.ext fun n => ?_
      have := congrArg (PowerSeries.coeff (2 * n + 1)) hx'
      rw [map_add, iota_coeff, if_neg (by omega), PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_C_mul, iota_coeff, if_pos (dvd_mul_right 2 n),
        Nat.mul_div_cancel_left _ two_pos] at this
      simpa [hX] using this
  rw [hr, hab.1, hab.2]
  simp

noncomputable def Phi1 : RingEx1 k →+* AA k := (phibar k).comp (e1 k).toRingHom

lemma Phi1_inj : Function.Injective (Phi1 k) := (phibar_inj k).comp (e1 k).injective

lemma e1_C (a : AA k) : e1 k (Ideal.Quotient.mk _ (PowerSeries.C a)) =
    Ideal.Quotient.mk _ (Polynomial.C a) := by
  simp only [e1, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk]
  rw [RingEquiv.symm_apply_eq]
  exact (weqv_C (g1_dist k) a).symm

lemma e1_Y : e1 k (Ideal.Quotient.mk _ PowerSeries.X) =
    Ideal.Quotient.mk _ Polynomial.X := by
  simp only [e1, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk]
  rw [RingEquiv.symm_apply_eq]
  exact (weqv_X (g1_dist k)).symm

lemma Phi1_C (a : AA k) : Phi1 k (Ideal.Quotient.mk _ (PowerSeries.C a)) = iota k a := by
  simp only [Phi1, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, e1_C]
  simp [phibar, phi1]

lemma Phi1_Y : Phi1 k (Ideal.Quotient.mk _ PowerSeries.X) = tA k * PowerSeries.X := by
  simp only [Phi1, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, e1_Y]
  simp [phibar, phi1]

lemma Phi1_Yv : Phi1 k (Ideal.Quotient.mk (Ideal.span {varY k ^ 2 - unifT k ^ 2 * varX k}) (varY k))
    = tA k * PowerSeries.X := Phi1_Y k

lemma Phi1_t : Phi1 k (t1 k) = tA k := by
  have : t1 k = Ideal.Quotient.mk _ (PowerSeries.C (tA k)) := rfl
  rw [this, Phi1_C, iota_tA]

lemma Phi1_Xv : Phi1 k (Ideal.Quotient.mk _ (varX k)) = PowerSeries.X ^ 2 := by
  have : (Ideal.Quotient.mk (Ideal.span {varY k ^ 2 - unifT k ^ 2 * varX k}) (varX k) : RingEx1 k)
    = Ideal.Quotient.mk _ (PowerSeries.C PowerSeries.X) := rfl
  rw [this, Phi1_C, iota_X]

instance A1_dom : IsDomain (RingEx1 k) := (Phi1_inj k).isDomain _

lemma t1_ne : t1 k ≠ 0 := by
  intro h; have := Phi1_t k; rw [h, map_zero] at this; exact tA_ne k this.symm

lemma t1_nzd : t1 k ∈ nonZeroDivisors (RingEx1 k) := mem_nonZeroDivisors_of_ne_zero (t1_ne k)

abbrev QL := Localization.Away (tA k)

lemma tA_unit : IsUnit (algebraMap (AA k) (QL k) (tA k)) :=
  IsLocalization.Away.algebraMap_isUnit _

noncomputable def Lam : Localization.Away (t1 k) →+* QL k :=
  IsLocalization.Away.lift (t1 k) (g := (algebraMap (AA k) (QL k)).comp (Phi1 k))
    (by rw [RingHom.comp_apply, Phi1_t]; exact tA_unit k)

lemma Lam_alg (a : RingEx1 k) :
    Lam k (algebraMap _ (Localization.Away (t1 k)) a) = algebraMap (AA k) (QL k) (Phi1 k a) := by
  rw [Lam, IsLocalization.Away.lift_eq]; rfl

lemma Q_inj : Function.Injective (algebraMap (AA k) (QL k)) :=
  IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors (tA_ne k))

lemma Lam_inj : Function.Injective (Lam k) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨⟨a, m⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (t1 k)) z
  have hspec := IsLocalization.mk'_spec (Localization.Away (t1 k)) a m
  have := congrArg (Lam k) hspec
  rw [map_mul, Lam_alg, Lam_alg] at this
  simp only at hz
  rw [hz, zero_mul, eq_comm] at this
  have ha : Phi1 k a = 0 := Q_inj k (by rw [this, map_zero])
  have ha' : a = 0 := Phi1_inj k (by rw [ha, map_zero])
  simp only
  rw [ha', IsLocalization.mk'_zero]

lemma int_to_Q (z : Localization.Away (t1 k)) (hz : IsIntegral (RingEx1 k) z) :
    ∃ q : AA k, algebraMap (AA k) (QL k) q = Lam k z :=
  locIntClosed (Submonoid.powers (tA k)) (powers_le_nonZeroDivisors_of_noZeroDivisors (tA_ne k))
    (Lam k z) (IsIntegral.map_of_comp_eq (Phi1 k) (Lam k)
      (by ext a; simp only [RingHom.comp_apply]; rw [Lam_alg]) hz)

lemma even_odd (q : AA k) :
    q = iota k (PowerSeries.mk fun n => PowerSeries.coeff (2 * n) q) +
      PowerSeries.X * iota k (PowerSeries.mk fun n => PowerSeries.coeff (2 * n + 1) q) := by
  refine PowerSeries.ext fun n => ?_
  rw [map_add]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [iota_coeff, if_pos (dvd_mul_right 2 m), Nat.mul_div_cancel_left _ two_pos,
      PowerSeries.coeff_mk]
    rcases m with _ | m
    · simp
    · rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, PowerSeries.coeff_succ_X_mul, iota_coeff,
        if_neg (by omega), add_zero]
  · rw [iota_coeff, if_neg (by omega), PowerSeries.coeff_succ_X_mul, iota_coeff,
      if_pos (dvd_mul_right 2 m), Nat.mul_div_cancel_left _ two_pos, PowerSeries.coeff_mk, zero_add]

lemma Q_to_int (q : AA k) : ∃ z : Localization.Away (t1 k),
    IsIntegral (RingEx1 k) z ∧ Lam k z = algebraMap (AA k) (QL k) q := by
  set G0 : AA k := PowerSeries.mk fun n => PowerSeries.coeff (2 * n) q
  set G1 : AA k := PowerSeries.mk fun n => PowerSeries.coeff (2 * n + 1) q
  have hq := even_odd k q
  let I := Ideal.span {varY k ^ 2 - unifT k ^ 2 * varX k}
  set Yc : RingEx1 k := Ideal.Quotient.mk I (varY k)
  set Xc : RingEx1 k := Ideal.Quotient.mk I (varX k)
  let L := Localization.Away (t1 k)
  set y : L := IsLocalization.mk' L Yc (⟨t1 k, Submonoid.mem_powers _⟩ : Submonoid.powers (t1 k))
  have hy : y * algebraMap _ L (t1 k) = algebraMap _ L Yc := IsLocalization.mk'_spec L _ _
  have hrel : Yc ^ 2 = t1 k ^ 2 * Xc := by
    have h0 : Ideal.Quotient.mk I (varY k ^ 2 - unifT k ^ 2 * varX k) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [map_sub, map_mul, map_pow, map_pow, sub_eq_zero] at h0
    exact h0
  have htu : IsUnit (algebraMap _ L (t1 k)) := IsLocalization.Away.algebraMap_isUnit _
  have hy2 : y ^ 2 = algebraMap _ L Xc := by
    have h1 : (y * algebraMap _ L (t1 k)) ^ 2 = algebraMap _ L (t1 k) ^ 2 * algebraMap _ L Xc := by
      rw [hy, ← map_pow, hrel, map_mul, map_pow]
    rw [mul_pow, mul_comm] at h1
    exact (htu.pow 2).mul_left_cancel h1
  have hyi : IsIntegral (RingEx1 k) y := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C Xc, Polynomial.monic_X_pow_sub_C _ two_ne_zero, ?_⟩
    simp [hy2]
  refine ⟨algebraMap _ L (Ideal.Quotient.mk I (PowerSeries.C G0)) +
    y * algebraMap _ L (Ideal.Quotient.mk I (PowerSeries.C G1)), ?_, ?_⟩
  · exact (isIntegral_algebraMap).add (hyi.mul isIntegral_algebraMap)
  · have hLy : Lam k y = algebraMap (AA k) (QL k) PowerSeries.X := by
      have := congrArg (Lam k) hy
      rw [map_mul, Lam_alg, Lam_alg, Phi1_t, Phi1_Yv, map_mul, mul_comm] at this
      exact (tA_unit k).mul_left_cancel this
    rw [map_add, map_mul, hLy, Lam_alg, Lam_alg, Phi1_C, Phi1_C, ← map_mul, ← map_add, ← hq]

noncomputable def Fz (z : NormEx1 k) : AA k := Classical.choose (int_to_Q k z.1 z.2)

lemma Fz_spec (z : NormEx1 k) : algebraMap (AA k) (QL k) (Fz k z) = Lam k z.1 :=
  Classical.choose_spec (int_to_Q k z.1 z.2)

noncomputable def Fhom : NormEx1 k →+* AA k where
  toFun := Fz k
  map_one' := Q_inj k (by rw [Fz_spec, map_one]; exact (map_one (Lam k)))
  map_mul' z w := Q_inj k (by rw [Fz_spec, map_mul, Fz_spec, Fz_spec]; exact map_mul (Lam k) _ _)
  map_zero' := Q_inj k (by rw [Fz_spec, map_zero]; exact (map_zero (Lam k)))
  map_add' z w := Q_inj k (by rw [Fz_spec, map_add, Fz_spec, Fz_spec]; exact map_add (Lam k) _ _)

lemma Fhom_bij : Function.Bijective (Fhom k) := by
  constructor
  · intro z w h
    have h' : Fz k z = Fz k w := h
    have := congrArg (algebraMap (AA k) (QL k)) h'
    rw [Fz_spec, Fz_spec] at this
    exact Subtype.ext (Lam_inj k this)
  · intro q
    obtain ⟨z, hz, hzq⟩ := Q_to_int k q
    refine ⟨⟨z, hz⟩, Q_inj k ?_⟩
    show algebraMap (AA k) (QL k) (Fz k ⟨z, hz⟩) = _
    rw [Fz_spec]; exact hzq

noncomputable def Feq : NormEx1 k ≃+* AA k := RingEquiv.ofBijective (Fhom k) (Fhom_bij k)

lemma Feq_t : Feq k (algebraMap (RingEx1 k) (NormEx1 k) (t1 k)) = tA k := by
  apply Q_inj k
  show algebraMap (AA k) (QL k) (Fz k _) = _
  rw [Fz_spec]
  show Lam k (algebraMap _ (Localization.Away (t1 k)) (t1 k)) = _
  rw [Lam_alg, Phi1_t]

noncomputable def cmap : AA k →+* PowerSeries k :=
  PowerSeries.map (PowerSeries.constantCoeff : PowerSeries k →+* k)

lemma cmap_surj : Function.Surjective (cmap k) := by
  intro g
  refine ⟨PowerSeries.map (PowerSeries.C : k →+* PowerSeries k) g, ?_⟩
  refine PowerSeries.ext fun n => ?_
  simp [cmap, PowerSeries.coeff_map]

lemma cmap_ker : RingHom.ker (cmap k) = Ideal.span {tA k} := by
  ext f
  rw [RingHom.mem_ker, Ideal.mem_span_singleton']
  constructor
  · intro hf
    have hc : ∀ n, PowerSeries.constantCoeff (PowerSeries.coeff n f) = 0 := by
      intro n
      have := congrArg (PowerSeries.coeff n) hf
      simpa [cmap, PowerSeries.coeff_map] using this
    choose h hh using fun n => (PowerSeries.X_dvd_iff).mpr (hc n)
    refine ⟨PowerSeries.mk h, ?_⟩
    refine PowerSeries.ext fun n => ?_
    rw [tA, mul_comm, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, hh n]
  · rintro ⟨a, rfl⟩
    rw [map_mul]
    have : cmap k (tA k) = 0 := by
      refine PowerSeries.ext fun n => ?_
      simp [cmap, tA, PowerSeries.coeff_map, PowerSeries.coeff_C]
    rw [this, mul_zero]

noncomputable def SF1 : SpecialFiberEx1 k ≃+* PowerSeries k :=
  (Ideal.quotientEquiv _ (Ideal.span {tA k}) (Feq k)
    (by rw [Ideal.map_span, Set.image_singleton]; congr 2; exact (Feq_t k).symm)).trans
    ((Ideal.quotEquivOfEq (cmap_ker k).symm).trans
      (RingHom.quotientKerEquivOfSurjective (cmap_surj k)))

lemma SF1_reg : IsRegularLocalRing (SpecialFiberEx1 k) :=
  IsRegularLocalRing.of_ringEquiv (SF1 k).symm

end X289B


open OMA.S_mo_71956

namespace X289C

variable (k : Type) [Field k]

abbrev TT := PowerSeries (PowerSeries k)

noncomputable def c3 (f : PowerSeries2 k) (j i a : ℕ) : k :=
  PowerSeries.coeff a (PowerSeries.coeff i (PowerSeries.coeff j f))

noncomputable def c2 (g : TT k) (j i : ℕ) : k :=
  PowerSeries.coeff i (PowerSeries.coeff j g)

lemma ext3 {f g : PowerSeries2 k} (h : ∀ j i a, c3 k f j i a = c3 k g j i a) : f = g := by
  refine PowerSeries.ext fun j => PowerSeries.ext fun i => PowerSeries.ext fun a => h j i a

noncomputable def eta : TT k →+* PowerSeries2 k :=
  PowerSeries.map (PowerSeries.map (PowerSeries.C (R := k)))

lemma c3_eta (g : TT k) (j i a : ℕ) :
    c3 k (eta k g) j i a = if a = 0 then c2 k g j i else 0 := by
  simp [c3, c2, eta, PowerSeries.coeff_map, PowerSeries.coeff_C]

lemma c3_sub (f g : PowerSeries2 k) (j i a : ℕ) : c3 k (f - g) j i a = c3 k f j i a - c3 k g j i a := by
  simp [c3]

lemma c3_t (h : PowerSeries2 k) (j i a : ℕ) :
    c3 k (unifT k * h) j i (a + 1) = c3 k h j i a := by
  simp [c3, unifT, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]

lemma c3_t0 (h : PowerSeries2 k) (j i : ℕ) :
    c3 k (unifT k * h) j i 0 = 0 := by
  simp [c3, unifT, PowerSeries.coeff_C_mul]

lemma c3_xy (h : PowerSeries2 k) (j i a : ℕ) :
    c3 k (varX k * varY k * h) (j + 1) (i + 1) a = c3 k h j i a := by
  simp [c3, varX, varY, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]

lemma c3_xy0 (h : PowerSeries2 k) (j i a : ℕ) (hji : j = 0 ∨ i = 0) :
    c3 k (varX k * varY k * h) j i a = 0 := by
  rcases hji with rfl | rfl
  · simp [c3, varX, varY, mul_assoc, PowerSeries.coeff_C_mul]
  · rcases j with _ | j
    · simp [c3, varX, varY, mul_assoc, PowerSeries.coeff_C_mul]
    · simp [c3, varX, varY, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]

noncomputable def etabar : TT k →+* RingEx2 k := (Ideal.Quotient.mk _).comp (eta k)

lemma etabar_inj : Function.Injective (etabar k) := by
  rw [injective_iff_map_eq_zero]
  intro g hg
  have hm : eta k g ∈ Ideal.span {varX k * varY k - unifT k} := Ideal.Quotient.eq_zero_iff_mem.mp hg
  obtain ⟨h, hh⟩ := Ideal.mem_span_singleton'.mp hm
  have key : ∀ j i a, c3 k h j i a = c3 k (varX k * varY k * h) j i (a + 1) := by
    intro j i a
    have hh' : eta k g = varX k * varY k * h - unifT k * h := by rw [← hh]; ring
    have := congrArg (fun F => c3 k F j i (a + 1)) hh'
    simp only [c3_eta, if_neg (show a + 1 ≠ 0 by omega), c3_sub, c3_t] at this
    linear_combination this
  have h0 : ∀ j i a, c3 k h j i a = 0 := by
    intro j
    induction j with
    | zero => intro i a; rw [key, c3_xy0 _ _ _ _ _ (Or.inl rfl)]
    | succ j ih =>
      intro i a
      rcases i with _ | i
      · rw [key, c3_xy0 _ _ _ _ _ (Or.inr rfl)]
      · rw [key, c3_xy, ih]
  have hz : h = 0 := ext3 k (fun j i a => by rw [h0]; simp [c3])
  rw [hz, zero_mul] at hh
  refine PowerSeries.ext fun j => PowerSeries.ext fun i => ?_
  have := congrArg (fun F => c3 k F j i 0) hh
  simp only [c3_eta] at this
  simpa [c3, c2] using this.symm

noncomputable def Sf (f : PowerSeries2 k) (j i a : ℕ) : k :=
  ∑ m ∈ Finset.range (a + 1), c3 k f (j + m) (i + m) (a - m)

noncomputable def gS (f : PowerSeries2 k) : TT k :=
  PowerSeries.mk fun j => PowerSeries.mk fun i =>
    Sf k f (j - min j i) (i - min j i) (min j i)

lemma c2_gS (f : PowerSeries2 k) (j i : ℕ) :
    c2 k (gS k f) j i = Sf k f (j - min j i) (i - min j i) (min j i) := by
  simp [c2, gS]

noncomputable def hS (f : PowerSeries2 k) : PowerSeries2 k :=
  PowerSeries.mk fun j => PowerSeries.mk fun i => PowerSeries.mk fun a =>
    ∑ m ∈ Finset.range (a + 1), c3 k (f - eta k (gS k f)) (j + 1 + m) (i + 1 + m) (a - m)

lemma c3_hS (f : PowerSeries2 k) (j i a : ℕ) : c3 k (hS k f) j i a =
    ∑ m ∈ Finset.range (a + 1), c3 k (f - eta k (gS k f)) (j + 1 + m) (i + 1 + m) (a - m) := by
  simp [c3, hS]

lemma c3_r (f : PowerSeries2 k) (j i a : ℕ) : c3 k (f - eta k (gS k f)) j i a =
    c3 k f j i a - if a = 0 then c2 k (gS k f) j i else 0 := by
  rw [c3_sub, c3_eta]

lemma decomp (f : PowerSeries2 k) :
    f - eta k (gS k f) = hS k f * (varX k * varY k - unifT k) := by
  apply ext3
  intro j i a
  rw [mul_sub, mul_comm (hS k f), mul_comm (hS k f), c3_sub k (varX k * varY k * hS k f)]
  by_cases hji : j = 0 ∨ i = 0
  · rw [c3_xy0 _ _ _ _ _ hji, zero_sub]
    rcases a with _ | a
    · rw [c3_t0, neg_zero, c3_r, if_pos rfl, c2_gS]
      have hmin : min j i = 0 := by omega
      simp [hmin, Sf]
    · rw [c3_t, c3_hS]
      have e1 : ∑ m ∈ Finset.range (a + 1 + 1), c3 k (f - eta k (gS k f)) (j + m) (i + m) (a + 1 - m)
          = ∑ m ∈ Finset.range (a + 1 + 1), c3 k f (j + m) (i + m) (a + 1 - m) -
            ∑ m ∈ Finset.range (a + 1 + 1),
              (if a + 1 - m = 0 then c2 k (gS k f) (j + m) (i + m) else 0) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro m _
        rw [c3_r]
      have e2 : ∑ m ∈ Finset.range (a + 1 + 1),
              (if a + 1 - m = 0 then c2 k (gS k f) (j + m) (i + m) else 0) =
            c2 k (gS k f) (j + (a + 1)) (i + (a + 1)) := by
        rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun m hm => by
          rw [Finset.mem_range] at hm; rw [if_neg (by omega)]), if_pos (by omega), zero_add]
      have e3 : c2 k (gS k f) (j + (a + 1)) (i + (a + 1)) = Sf k f j i (a + 1) := by
        rw [c2_gS]
        have hmin : min (j + (a + 1)) (i + (a + 1)) = a + 1 := by omega
        rw [hmin, Nat.add_sub_cancel, Nat.add_sub_cancel]
      have hsum : ∑ m ∈ Finset.range (a + 1 + 1),
          c3 k (f - eta k (gS k f)) (j + m) (i + m) (a + 1 - m) = 0 := by
        rw [e1, e2, e3]; simp [Sf]
      rw [Finset.sum_range_succ'] at hsum
      simp only [add_zero, Nat.sub_zero] at hsum
      have : ∑ m ∈ Finset.range (a + 1),
            c3 k (f - eta k (gS k f)) (j + (m + 1)) (i + (m + 1)) (a + 1 - (m + 1)) =
          ∑ m ∈ Finset.range (a + 1), c3 k (f - eta k (gS k f)) (j + 1 + m) (i + 1 + m) (a - m) := by
        apply Finset.sum_congr rfl
        intro m _
        congr 1 <;> omega
      rw [this] at hsum
      linear_combination hsum
  · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    rw [c3_xy, c3_hS]
    rcases a with _ | a
    · rw [c3_t0]; simp
    · rw [c3_t, c3_hS, Finset.sum_range_succ']
      have : ∑ m ∈ Finset.range (a + 1),
            c3 k (f - eta k (gS k f)) (j + 1 + (m + 1)) (i + 1 + (m + 1)) (a + 1 - (m + 1)) =
          ∑ m ∈ Finset.range (a + 1),
            c3 k (f - eta k (gS k f)) (j + 1 + 1 + m) (i + 1 + 1 + m) (a - m) := by
        apply Finset.sum_congr rfl
        intro m _
        congr 1 <;> omega
      rw [this]
      simp

lemma etabar_surj : Function.Surjective (etabar k) := by
  intro x
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine ⟨gS k f, ?_⟩
  show Ideal.Quotient.mk _ (eta k (gS k f)) = Ideal.Quotient.mk _ f
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton']
  exact ⟨-hS k f, by rw [neg_mul, ← decomp]; ring⟩

noncomputable def E2 : TT k ≃+* RingEx2 k :=
  RingEquiv.ofBijective (etabar k) ⟨etabar_inj k, etabar_surj k⟩

lemma locIntClosed {R : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] {S : Type}
    [CommRing S] [Algebra R S] (M : Submonoid R) (hM : M ≤ nonZeroDivisors R) [IsLocalization M S]
    (z : S) (hz : IsIntegral R z) : ∃ r : R, algebraMap R S r = z := by
  let K := FractionRing R
  have hu : ∀ y : M, IsUnit (algebraMap R K y) := fun y =>
    IsUnit.mk0 _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (hM y.2))
  let σ : S →+* K := IsLocalization.lift hu
  have hσ : σ.comp (algebraMap R S) = algebraMap R K := IsLocalization.lift_comp hu
  have hinj : Function.Injective σ := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    obtain ⟨⟨a, m⟩, rfl⟩ := IsLocalization.mk'_surjective M w
    rw [IsLocalization.lift_mk'_spec] at hw
    rw [mul_zero] at hw
    have ha : a = 0 := IsFractionRing.injective R K (by rw [map_zero]; exact hw)
    show IsLocalization.mk' S a m = 0
    rw [ha, IsLocalization.mk'_zero]
  have hzK : IsIntegral R (σ z) :=
    IsIntegral.map_of_comp_eq (RingHom.id R) σ (by rw [hσ]; rfl) hz
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp hzK
  refine ⟨r, hinj ?_⟩
  rw [← hr, ← hσ]; rfl

noncomputable def xy : TT k := PowerSeries.C PowerSeries.X * PowerSeries.X

lemma E2_xy : E2 k (xy k) = t2 k := by
  show Ideal.Quotient.mk _ (eta k (xy k)) = Ideal.Quotient.mk _ (unifT k)
  have : eta k (xy k) = varX k * varY k := by
    simp [eta, xy, varX, varY]
  rw [this, Ideal.Quotient.eq]
  exact Ideal.subset_span rfl

lemma xy_ne : xy k ≠ 0 := by
  rw [xy]
  exact mul_ne_zero (by
    intro h
    have := congrArg (PowerSeries.coeff 0) h
    rw [PowerSeries.coeff_C] at this
    simp at this) PowerSeries.X_ne_zero

instance A2_dom : IsDomain (RingEx2 k) := (E2 k).symm.injective.isDomain ((E2 k).symm : RingEx2 k →+* TT k)

lemma t2_ne : t2 k ≠ 0 := by
  rw [← E2_xy]; intro h
  exact xy_ne k ((E2 k).injective (by rw [h, map_zero]))

lemma t2_nzd : t2 k ∈ nonZeroDivisors (RingEx2 k) := mem_nonZeroDivisors_of_ne_zero (t2_ne k)

lemma A2_ufd : UniqueFactorizationMonoid (RingEx2 k) :=
  (E2 k).toMulEquiv.uniqueFactorizationMonoid inferInstance

lemma A2_ic : IsIntegrallyClosed (RingEx2 k) := by
  have := A2_ufd k
  exact UniqueFactorizationMonoid.instIsIntegrallyClosed

lemma alg2_inj : Function.Injective (algebraMap (RingEx2 k) (Localization.Away (t2 k))) :=
  IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors (t2_ne k))

lemma N2_bij : Function.Bijective (algebraMap (RingEx2 k) (NormEx2 k)) := by
  constructor
  · intro a b h
    exact alg2_inj k (congrArg Subtype.val h)
  · intro z
    have := A2_ic k
    obtain ⟨r, hr⟩ := locIntClosed (Submonoid.powers (t2 k))
      (powers_le_nonZeroDivisors_of_noZeroDivisors (t2_ne k)) z.1 z.2
    exact ⟨r, Subtype.ext hr⟩

noncomputable def G2 : NormEx2 k ≃+* TT k :=
  (RingEquiv.ofBijective _ (N2_bij k)).symm.trans (E2 k).symm

lemma G2_t : G2 k (algebraMap (RingEx2 k) (NormEx2 k) (t2 k)) = xy k := by
  simp only [G2, RingEquiv.trans_apply]
  rw [show algebraMap (RingEx2 k) (NormEx2 k) (t2 k) = RingEquiv.ofBijective _ (N2_bij k) (t2 k)
    from rfl, RingEquiv.symm_apply_apply, RingEquiv.symm_apply_eq, E2_xy]

noncomputable def SF2 : SpecialFiberEx2 k ≃+* (TT k ⧸ Ideal.span {xy k}) :=
  Ideal.quotientEquiv _ (Ideal.span {xy k}) (G2 k)
    (by rw [Ideal.map_span, Set.image_singleton]; congr 2; exact (G2_t k).symm)

lemma not_dom2 : ¬ IsDomain (TT k ⧸ Ideal.span {xy k}) := by
  intro hd
  have h0 : (Ideal.Quotient.mk (Ideal.span {xy k}) (PowerSeries.C PowerSeries.X)) *
      Ideal.Quotient.mk (Ideal.span {xy k}) PowerSeries.X = 0 := by
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span rfl
  rcases mul_eq_zero.mp h0 with h | h
  · rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at h
    obtain ⟨a, ha⟩ := h
    have hC : (PowerSeries.C PowerSeries.X : TT k) ≠ 0 := by
      intro h; have := congrArg (PowerSeries.coeff 0) h; rw [PowerSeries.coeff_C] at this; simp at this
    have : a * PowerSeries.X = 1 := by
      apply mul_right_cancel₀ hC
      calc a * PowerSeries.X * PowerSeries.C PowerSeries.X = a * xy k := by rw [xy]; ring
        _ = _ := ha
        _ = _ := (one_mul _).symm
    have := congrArg (PowerSeries.coeff 0) this
    simp at this
  · rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at h
    obtain ⟨a, ha⟩ := h
    have : a * PowerSeries.C PowerSeries.X = 1 := by
      apply mul_right_cancel₀ (PowerSeries.X_ne_zero (R := PowerSeries k))
      calc a * PowerSeries.C PowerSeries.X * PowerSeries.X = a * xy k := by rw [xy]; ring
        _ = _ := ha
        _ = _ := (one_mul _).symm
    have := congrArg (fun F => PowerSeries.constantCoeff (PowerSeries.constantCoeff F)) this
    simp at this

lemma not_reg2 : ¬ IsRegularLocalRing (TT k ⧸ Ideal.span {xy k}) := by
  intro hr
  have hnzd : xy k ∈ nonZeroDivisors (TT k) := mem_nonZeroDivisors_of_ne_zero (xy_ne k)
  have hX : (PowerSeries.X : TT k) ∈ IsLocalRing.maximalIdeal (TT k) := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff]
    simp
  have hC : (PowerSeries.C PowerSeries.X : TT k) ∈ IsLocalRing.maximalIdeal (TT k) := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff]
    simp [PowerSeries.isUnit_iff_constantCoeff]
  have hm : xy k ∈ IsLocalRing.maximalIdeal (TT k) := Ideal.mul_mem_left _ _ hX
  have hm2 : xy k ∈ IsLocalRing.maximalIdeal (TT k) ^ 2 := by
    rw [pow_two]; exact Ideal.mul_mem_mul hC hX
  exact ((X289A.part1 (xy k) hnzd hm).mp hr).2 hm2

end X289C

theorem OMA.solution : type_of% @OMA.S_mo_71956.main := by
  refine ⟨fun B _ _ _ t h1 h2 => X289A.part1 t h1 h2,
    fun k _ => ⟨inferInstance, X289B.A1_dom k, X289B.t1_nzd k, ⟨X289B.Feq k⟩, X289B.SF1_reg k,
      ⟨X289B.SF1 k⟩⟩,
    fun k _ => ⟨X289C.A2_dom k, X289C.t2_nzd k, ⟨X289C.G2 k⟩, fun hd => X289C.not_dom2 k ?_,
      fun hr => X289C.not_reg2 k ?_⟩⟩
  · exact Function.Injective.isDomain (X289C.SF2 k).symm.toRingHom
      (by exact (X289C.SF2 k).symm.injective)
  · exact IsRegularLocalRing.of_ringEquiv (R := SpecialFiberEx2 k) (X289C.SF2 k)
