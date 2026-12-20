import OMAStatements.S_mo_449275

open OMA.S_mo_449275

namespace OMA.P_mo_449275

universe u

section Helpers
open AlgebraicGeometry CategoryTheory TopologicalSpace
open IsLocalRing Ideal
open RingTheory.Sequence Pointwise
open Ideal Module
open CategoryTheory Abelian RingTheory.Sequence Ideal LinearMap TensorProduct IsLocalRing
open Module

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/eb9aef3e661c0d546be63dca87658b2c8d80e17a/proofs/mo-271642.lean lines 41-131 (via LTS Wiki)
lemma regularQuotientSingleton {R : Type*} [CommRing R] [IsRegularLocalRing R]
    {x : R} (hx : x ∈ maximalIdeal R) (hx2 : x ∉ maximalIdeal R ^ 2) :
    IsRegularLocalRing (R ⧸ Ideal.span ({x} : Set R)) ∧
      ringKrullDim (R ⧸ Ideal.span ({x} : Set R)) + 1 ≤ ringKrullDim R := by
  classical
  let m := maximalIdeal R
  let k := ResidueField R
  let S := R ⧸ Ideal.span ({x} : Set R)
  haveI : Nontrivial S := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx)))
  haveI : IsLocalRing S := IsLocalRing.of_surjective' (Ideal.Quotient.mk _)
    Ideal.Quotient.mk_surjective
  let y : CotangentSpace R := m.toCotangent ⟨x, hx⟩
  have hy : y ≠ 0 := by simpa [y, Ideal.toCotangent_eq_zero] using hx2
  have hind : LinearIndepOn k id ({y} : Set (CotangentSpace R)) := by
    exact LinearIndepOn.singleton hy
  let b := Module.Basis.extend hind
  obtain ⟨i, hi⟩ : y ∈ Set.range b := by
    rw [Module.Basis.range_extend]
    exact Module.Basis.subset_extend hind (by simp)
  choose a ha using fun j ↦ m.toCotangent_surjective (b j)
  let a' (j : _) : R := if j = i then x else (a j).1
  let aM (j : _) : m := if j = i then ⟨x, hx⟩ else a j
  have haM (j : _) : m.toCotangent (aM j) = b j := by
    by_cases h : j = i
    · subst j
      simpa [aM, y] using hi.symm
    · simpa [aM, h] using ha j
  have hspan' : Submodule.span R (Set.range aM) = ⊤ := by
    apply CotangentSpace.span_image_eq_top_iff.mp
    rw [← Set.range_comp, show m.toCotangent ∘ aM = ⇑b from funext haM]
    exact b.span_eq
  have hm : Ideal.span (Set.range a') = m := by
    have e := congrArg (Submodule.map m.subtype) hspan'
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype] at e
    convert e using 1
    congr 1
    exact congrArg Set.range (funext fun j => by
      by_cases h : j = i <;> simp [a', aM, h, Function.comp_def])
  let f : R →+* S := Ideal.Quotient.mk _
  have hf : (maximalIdeal S) = Ideal.span (Set.range (f ∘ a')) := by
    rw [Set.range_comp, ← Ideal.map_span, hm]
    exact (IsLocalRing.map_maximalIdeal_of_surjective f Ideal.Quotient.mk_surjective).symm
  let c (j : {j // j ≠ i}) : S := f (a' j.1)
  have hfc : Ideal.span (Set.range (f ∘ a')) = Ideal.span (Set.range c) := by
    apply le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_mono ?_)
    · rintro _ ⟨j, rfl⟩
      by_cases h : j = i
      · subst j
        have : f (a' i) = 0 := by
          apply Ideal.Quotient.eq_zero_iff_mem.mpr
          simpa [a'] using (Ideal.subset_span (Set.mem_singleton x))
        simp [this]
      · exact Ideal.subset_span ⟨⟨j, h⟩, rfl⟩
    · rintro _ ⟨j, rfl⟩
      exact ⟨j.1, rfl⟩
  haveI := Module.Finite.finite_basis b
  letI : Fintype (hind.extend (Set.subset_univ _)) := Fintype.ofFinite _
  have hgen : (maximalIdeal S).spanFinrank ≤ Fintype.card {j // j ≠ i} := by
    rw [hf, hfc]
    exact (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range c)).trans
      (by simpa [Set.image_univ] using (Set.ncard_image_le (f := c) (s := Set.univ)))
  have hd : ringKrullDim R = (Fintype.card (hind.extend (Set.subset_univ _)) : ℕ) := by
    rw [← IsRegularLocalRing.spanFinrank_maximalIdeal, spanFinrank_maximalIdeal_eq_finrank_cotangentSpace]
    norm_cast
    exact Module.finrank_eq_card_basis b
  have hdim := Ideal.height_le_ringKrullDim_quotient_add_one (p := m) hx
  rw [IsLocalRing.maximalIdeal_height_eq_ringKrullDim] at hdim
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq] at hgen
  have hpos : 0 < Fintype.card (hind.extend (Set.subset_univ _)) := Fintype.card_pos_iff.mpr ⟨i⟩
  have hcard : Fintype.card (hind.extend (Set.subset_univ _)) - 1 + 1 = _ :=
    Nat.sub_add_cancel hpos
  let d := Fintype.card (hind.extend (Set.subset_univ _)) - 1
  have hd' : ringKrullDim R = ((d + 1 : ℕ) : WithBot ℕ∞) := by rw [hd, hcard]
  have hds : (d : WithBot ℕ∞) ≤ ringKrullDim S := by
    have hdle : ((d + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim S + 1 := hd' ▸ hdim
    cases hS : ringKrullDim S with
    | bot => exact (ringKrullDim_ne_bot hS).elim
    | coe e =>
      have hv : ((d : ℕ∞) + 1) ≤ e + 1 := by
        change (↑((d + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ _ at hdle
        rw [hS] at hdle
        simpa only [← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_le_coe,
          Nat.cast_add, Nat.cast_one] using hdle
      exact WithBot.coe_le_coe.mpr ((ENat.add_le_add_iff_right (by simp)).mp hv)
  have hreg : IsRegularLocalRing S := IsRegularLocalRing.of_spanFinrank_maximalIdeal_le S
    ((show ((maximalIdeal S).spanFinrank : WithBot ℕ∞) ≤ (d : WithBot ℕ∞) by exact_mod_cast hgen).trans hds)
  refine ⟨hreg, ?_⟩
  letI := hreg
  rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := S), hd']
  exact_mod_cast (Nat.add_le_add_right hgen 1)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/eb9aef3e661c0d546be63dca87658b2c8d80e17a/proofs/mo-271642.lean lines 133-198 (via LTS Wiki)
lemma regularLocalDomainOfRank (n : ℕ) (R : Type*) [CommRing R]
    [IsRegularLocalRing R] (hn : (maximalIdeal R).spanFinrank = n) : IsDomain R := by
  induction n using Nat.strong_induction_on generalizing R with
  | h n ih =>
    let m := maximalIdeal R
    by_cases hnz : n = 0
    · have hm : m = ⊥ := (Submodule.spanFinrank_eq_zero_iff_eq_bot
        m.fg_of_isNoetherianRing).mp (hn.trans hnz)
      exact IsField.isDomain ((IsLocalRing.isField_iff_maximalIdeal_eq (R := R)).mpr hm)
    have hmne : m ≠ ⊥ := by
      intro he
      exact hnz (hn.symm.trans ((Submodule.spanFinrank_eq_zero_iff_eq_bot
        m.fg_of_isNoetherianRing).mpr he))
    have hm2 : ¬ m ≤ m ^ 2 := by
      intro h
      apply hmne
      apply Submodule.eq_bot_of_le_smul_of_le_jacobson_bot m m m.fg_of_isNoetherianRing
      · simpa [pow_two, Ideal.smul_eq_mul] using h
      · rw [IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal R) bot_ne_top]
    have hmin : m ∉ minimalPrimes R := by
      intro h
      have he : ((maximalIdeal R).height : WithBot ℕ∞) = 0 := by
        exact_mod_cast (Ideal.height_eq_zero_iff.mpr h)
      rw [IsLocalRing.maximalIdeal_height_eq_ringKrullDim, ← IsRegularLocalRing.spanFinrank_maximalIdeal,
        hn] at he
      exact hnz (by exact_mod_cast he)
    let E := insert (m ^ 2) (minimalPrimes R)
    have hE : E.Finite := (minimalPrimes.finite_of_isNoetherianRing R).insert _
    have havoid : ¬ (m : Set R) ⊆ ⋃ p ∈ E, (p : Set R) := by
      intro h
      obtain ⟨p, hp, hmp⟩ := (Ideal.subset_union_prime_finite (f := id) hE
        (m ^ 2) (m ^ 2) (by
          intro p hp hne _
          exact (show p ∈ minimalPrimes R from (Set.mem_insert_iff.mp hp).resolve_left hne).isPrime)).mp h
      rcases Set.mem_insert_iff.mp hp with rfl | hp
      · exact hm2 hmp
      · exact hmin ((le_antisymm hmp
          (IsLocalRing.le_maximalIdeal hp.isPrime.ne_top)) ▸ hp)
    obtain ⟨x, hx, hxa⟩ := Set.not_subset.mp havoid
    have hxa' (p : Ideal R) (hp : p ∈ E) : x ∉ p := by
      intro hh
      exact hxa (Set.mem_iUnion₂.mpr ⟨p, hp, hh⟩)
    have hx₂ : x ∉ m ^ 2 := hxa' _ (Set.mem_insert _ _)
    let J := Ideal.span ({x} : Set R)
    obtain ⟨hS, hdS⟩ := regularQuotientSingleton hx hx₂
    letI : IsRegularLocalRing (R ⧸ J) := hS
    rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R ⧸ J),
      ← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R), hn] at hdS
    have hlt : (maximalIdeal (R ⧸ J)).spanFinrank < n := by
      exact Nat.lt_of_succ_le (by exact_mod_cast hdS)
    letI : IsDomain (R ⧸ J) := ih _ hlt (R ⧸ J) rfl
    letI : J.IsPrime := (Ideal.Quotient.isDomain_iff_prime J).mp inferInstance
    obtain ⟨p, hp, hpJ⟩ := Ideal.exists_minimalPrimes_le (J := J) bot_le
    have hxp : x ∉ p := hxa' p (Set.mem_insert_of_mem _ hp)
    have hpbot : p = ⊥ := by
      apply Submodule.eq_bot_of_le_smul_of_le_jacobson_bot J p p.fg_of_isNoetherianRing
      · intro y hy
        obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp (hpJ hy)
        have hz' : x * z = y := hz.symm
        have hzm : z ∈ p := (hp.isPrime.mem_or_mem (hz' ▸ hy)).resolve_left hxp
        rw [Ideal.smul_eq_mul]
        exact Ideal.mem_span_singleton_mul.mpr ⟨z, hzm, hz'⟩
      · rw [IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal R) bot_ne_top]
        exact (m.span_singleton_le_iff_mem).mpr hx
    letI : (⊥ : Ideal R).IsPrime := hpbot ▸ hp.isPrime
    exact IsDomain.of_bot_isPrime R

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/eb9aef3e661c0d546be63dca87658b2c8d80e17a/proofs/mo-271642.lean lines 301-355 (via LTS Wiki)
lemma smoothQuotient_conormal {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    (m I : Ideal R) (hI : I ≤ m) [Algebra.FormallySmooth k (R ⧸ I)] :
    I ⊓ m ^ 2 = m * I := by
  let K := m * I
  have hKI : K ≤ I := Ideal.mul_le_right
  let f := Ideal.Quotient.mkₐ k K
  let g := Ideal.Quotient.mkₐ k I
  let q := Ideal.Quotient.factorₐ k hKI
  have hq : Function.Surjective q := Ideal.Quotient.factor_surjective hKI
  have hker : RingHom.ker q = I.map f := Ideal.Quotient.factor_ker hKI
  have hkernil : IsNilpotent (RingHom.ker q) := by
    refine ⟨2, ?_⟩
    rw [hker, ← Ideal.map_pow]
    exact le_antisymm ((Ideal.map_le_iff_le_comap).mpr
      (by
        change I ^ 2 ≤ Ideal.comap (Ideal.Quotient.mk K) ⊥
        rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker, pow_two]
        exact Ideal.mul_mono hI le_rfl)) bot_le
  let s := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id k _) q hq hkernil
  have hqs (a : R ⧸ I) : q (s a) = a :=
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id k _) q hq hkernil a
  have diff (a : R) : f a - s (g a) ∈ I.map f := by
    rw [← hker, RingHom.mem_ker, map_sub, hqs]
    exact sub_self _
  have annihilate (a b : R ⧸ K) (ha : a ∈ m.map f) (hb : b ∈ I.map f) : a * b = 0 := by
    have e : m.map f * I.map f = (⊥ : Ideal (R ⧸ K)) := by
      rw [← Ideal.map_mul]
      exact le_antisymm ((Ideal.map_le_iff_le_comap).mpr
        (by
          change K ≤ Ideal.comap (Ideal.Quotient.mk K) ⊥
          rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker])) bot_le
    have hm := Ideal.mul_mem_mul ha hb
    rwa [e, Ideal.mem_bot] at hm
  have agree (a : R) (ha : a ∈ m ^ 2) : f a = s (g a) := by
    rw [pow_two] at ha
    refine Submodule.mul_induction_on ha ?_ ?_
    · intro a ha b hb
      have hfa : f a ∈ m.map f := Ideal.mem_map_of_mem f ha
      have hfb : f b ∈ m.map f := Ideal.mem_map_of_mem f hb
      have hsa : s (g a) ∈ m.map f := by
        rw [show s (g a) = f a - (f a - s (g a)) by ring]
        exact (m.map f).sub_mem hfa (Ideal.map_mono hI (diff a))
      have e₁ := annihilate (f b) (f a - s (g a)) hfb (diff a)
      have e₂ := annihilate (s (g a)) (f b - s (g b)) hsa (diff b)
      simp only [map_mul]
      linear_combination e₁ + e₂
    · intro a b ha hb
      simp [map_add, ha, hb]
  apply le_antisymm
  · intro a ha
    have hs := agree a ha.2
    change f a = s (g a) at hs
    rw [show g a = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr ha.1, map_zero] at hs
    exact Ideal.Quotient.eq_zero_iff_mem.mp hs
  · exact le_inf Ideal.mul_le_right (by rw [pow_two]; exact Ideal.mul_mono le_rfl hI)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/eb9aef3e661c0d546be63dca87658b2c8d80e17a/proofs/mo-271642.lean lines 447-478 (via LTS Wiki)
lemma conormal_quotient {R : Type*} [CommRing R] [IsLocalRing R] (I J : Ideal R)
    (hI : I ≤ maximalIdeal R) (hJ : J ≤ I)
    (hcon : I ⊓ (maximalIdeal R) ^ 2 = maximalIdeal R * I) :
    let f := Ideal.Quotient.mk J
    letI : Nontrivial (R ⧸ J) :=
      Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top (hJ.trans hI))
    letI : IsLocalRing (R ⧸ J) := IsLocalRing.of_surjective' f Ideal.Quotient.mk_surjective
    I.map f ⊓ (maximalIdeal (R ⧸ J)) ^ 2 = maximalIdeal (R ⧸ J) * I.map f := by
  dsimp only
  let f := Ideal.Quotient.mk J
  let m := maximalIdeal R
  letI : Nontrivial (R ⧸ J) :=
    Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top (hJ.trans hI))
  letI : IsLocalRing (R ⧸ J) := IsLocalRing.of_surjective' f Ideal.Quotient.mk_surjective
  rw [← IsLocalRing.map_maximalIdeal_of_surjective f Ideal.Quotient.mk_surjective,
    ← Ideal.map_pow, ← Ideal.map_mul]
  apply le_antisymm
  · intro y hy
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hxi : x ∈ I := by simpa [f, Ideal.comap_map_mk hJ] using
      (show x ∈ (I.map f).comap f from hy.1)
    have hxj : x ∈ J ⊔ m ^ 2 := by simpa [f] using
      (show x ∈ ((m ^ 2).map f).comap f from hy.2)
    obtain ⟨a, ha, b, hb, he⟩ := Submodule.mem_sup.mp hxj
    have hbi : b ∈ I := by
      rw [show b = x - a by rw [← he]; ring]
      exact I.sub_mem hxi (hJ ha)
    have hb' : b ∈ m * I := hcon ▸ (show b ∈ I ⊓ m ^ 2 from ⟨hbi, hb⟩)
    rw [← he, map_add, show f a = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_add]
    exact Ideal.mem_map_of_mem f hb'
  · rw [← hcon]
    exact le_inf (Ideal.map_mono inf_le_left) (Ideal.map_mono inf_le_right)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/eb9aef3e661c0d546be63dca87658b2c8d80e17a/proofs/mo-271642.lean lines 480-542 (via LTS Wiki)
lemma regularQuotientOfConormal (n : ℕ) (R : Type*) [CommRing R]
    [IsRegularLocalRing R] (hn : (maximalIdeal R).spanFinrank = n) (I : Ideal R)
    (hI : I ≤ maximalIdeal R) (hcon : I ⊓ (maximalIdeal R) ^ 2 = maximalIdeal R * I) :
    IsRegularLocalRing (R ⧸ I) ∧ ∃ rs : List R, Ideal.ofList rs = I ∧ IsWeaklyRegular R rs := by
  induction n using Nat.strong_induction_on generalizing R with
  | h n ih =>
    by_cases hbot : I = ⊥
    · subst I
      exact ⟨IsRegularLocalRing.of_ringEquiv (RingEquiv.quotientBot R).symm, [],
        Ideal.ofList_nil, IsWeaklyRegular.nil R R⟩
    have hsmall : ¬ I ≤ (maximalIdeal R) ^ 2 := by
      intro h
      apply hbot
      apply Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R) I I.fg_of_isNoetherianRing
      · rw [Ideal.smul_eq_mul, ← hcon, inf_eq_left.mpr h]
      · rw [IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal R) bot_ne_top]
    obtain ⟨x, hx, hx₂⟩ := Set.not_subset.mp hsmall
    have hxM := hI hx
    let J := Ideal.span ({x} : Set R)
    let S := R ⧸ J
    let f := Ideal.Quotient.mk J
    let K : Ideal S := I.map f
    have hJI : J ≤ I := (I.span_singleton_le_iff_mem).mpr hx
    obtain ⟨hS, hdS⟩ := regularQuotientSingleton hxM hx₂
    letI : IsRegularLocalRing S := hS
    have hlt : (maximalIdeal S).spanFinrank < n := by
      rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := S),
        ← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R), hn] at hdS
      exact Nat.lt_of_succ_le (by exact_mod_cast hdS)
    have hK : K ≤ maximalIdeal S := by
      rw [← IsLocalRing.map_maximalIdeal_of_surjective f Ideal.Quotient.mk_surjective]
      exact Ideal.map_mono hI
    have hconi : K ⊓ (maximalIdeal S) ^ 2 = maximalIdeal S * K :=
      conormal_quotient I J hI hJI hcon
    obtain ⟨hQ, rs, hspan, hreg⟩ := ih _ hlt S rfl K hK hconi
    letI := hQ
    refine ⟨IsRegularLocalRing.of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hJI), ?_⟩
    let lift := Function.surjInv (Ideal.Quotient.mk_surjective (I := J))
    have hlift : ∀ y, f (lift y) = y :=
      Function.rightInverse_surjInv (Ideal.Quotient.mk_surjective (I := J))
    let ls := rs.map lift
    have hls : ls.map f = rs := by simp [ls, List.map_map, Function.comp_def, hlift]
    refine ⟨x :: ls, ?_, ?_⟩
    · have hmap : (Ideal.ofList (x :: ls)).map f = I.map f := by
        rw [Ideal.map_ofList, List.map_cons, hls, Ideal.ofList_cons]
        have hx0 : f x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
          (show x ∈ J from Ideal.subset_span (Set.mem_singleton x))
        rw [hx0, Ideal.span_singleton_zero, bot_sup_eq]
        exact hspan
      have he := congrArg (Ideal.comap f) hmap
      rw [Ideal.comap_map_mk hJI, Ideal.comap_map_mk (by
        rw [Ideal.ofList_cons]; exact le_sup_left)] at he
      exact he
    · apply (isWeaklyRegular_cons_iff R x ls).mpr
      haveI := regularLocalDomainOfRank n R hn
      refine ⟨?_, ?_⟩
      · exact (isSMulRegular_iff_right_eq_zero_of_smul).mpr fun y hy =>
          (mul_eq_zero.mp hy).resolve_left (fun h => hx₂ (h ▸ ((maximalIdeal R) ^ 2).zero_mem))
      · have e : QuotSMulTop x R ≃ₗ[R] S :=
          Submodule.quotEquivOfEq _ _ (by
            rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top])
        apply (e.isWeaklyRegular_congr ls).mpr
        exact (isWeaklyRegular_map_algebraMap_iff S S ls).mp (hls.symm ▸ hreg)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/eb9aef3e661c0d546be63dca87658b2c8d80e17a/proofs/mo-271642.lean lines 881-893 (via LTS Wiki)
lemma smoothLocalizedQuotient {k A S : Type*}
    [CommRing k] [CommRing A] [CommRing S] [Algebra k A] [Algebra A S] [Algebra k S]
    [IsScalarTower k A S] (M : Submonoid A) [IsLocalization M S] (I : Ideal A)
    [Algebra.FormallySmooth k (A ⧸ I)] :
    Algebra.FormallySmooth k (S ⧸ I.map (algebraMap A S)) := by
  letI : Algebra.FormallySmooth (A ⧸ I) (S ⧸ I.map (algebraMap A S)) :=
    Algebra.FormallySmooth.of_isLocalization (Algebra.algebraMapSubmonoid (A ⧸ I) M)
  letI : IsScalarTower k (A ⧸ I) (S ⧸ I.map (algebraMap A S)) :=
    IsScalarTower.of_algebraMap_eq fun x => by
      change Ideal.Quotient.mk _ (algebraMap k S x) =
        Ideal.Quotient.mk _ (algebraMap A S (algebraMap k A x))
      rw [IsScalarTower.algebraMap_apply k A S]
  exact Algebra.FormallySmooth.comp k (A ⧸ I) (S ⧸ I.map (algebraMap A S))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/eb9aef3e661c0d546be63dca87658b2c8d80e17a/proofs/mo-271642.lean lines 895-922 (via LTS Wiki)
lemma regularRingOfSmoothQuotient {k A : Type*} [CommRing k] [CommRing A]
    [Algebra k A] [IsRegularRing A] (I : Ideal A) [Algebra.FormallySmooth k (A ⧸ I)] :
    IsRegularRing (A ⧸ I) := by
  apply isRegularRing_iff.mpr
  intro q hq
  let p := q.comap (Ideal.Quotient.mk I)
  letI : p.IsPrime := Ideal.IsPrime.comap _
  let S := Localization.AtPrime p
  let J := I.map (algebraMap A S)
  have hIp : I ≤ p := by
    intro x hx
    change Ideal.Quotient.mk I x ∈ q
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact q.zero_mem
  have hJ : J ≤ maximalIdeal S := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal (I := p)]
    exact Ideal.map_mono hIp
  letI : Algebra.FormallySmooth k (S ⧸ J) := smoothLocalizedQuotient p.primeCompl I
  letI : IsRegularLocalRing (S ⧸ J) :=
    (regularQuotientOfConormal _ S rfl J hJ (smoothQuotient_conormal (k := k) _ J hJ)).1
  have hM : Algebra.algebraMapSubmonoid (A ⧸ I) p.primeCompl = q.primeCompl :=
    Ideal.map_primeCompl_comap_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective q
  letI : IsLocalization.AtPrime (S ⧸ J) q := by
    change IsLocalization q.primeCompl (S ⧸ J)
    rw [← hM]
    infer_instance
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv q.primeCompl (S ⧸ J) (Localization.AtPrime q)).toRingEquiv

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/eb9aef3e661c0d546be63dca87658b2c8d80e17a/proofs/mo-271642.lean lines 924-931 (via LTS Wiki)
lemma regularRingOfSmooth {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    [Algebra.Smooth k A] : IsRegularRing A := by
  obtain ⟨n, g, hg⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType k A)
  let e := Ideal.quotientKerAlgEquivOfSurjective hg
  letI := Algebra.FormallySmooth.of_equiv e.symm
  letI := regularRingOfSmoothQuotient (k := k) (RingHom.ker g)
  exact IsRegularRing.of_ringEquiv e.toRingEquiv

end Helpers

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

lemma stalk_regular {Y : Scheme.{u}} (k : Type u) [Field k]
    (g : Y ⟶ Spec (CommRingCat.of k)) [Smooth g] (y : Y) :
    IsRegularLocalRing (Y.presheaf.stalk y) := by
  obtain ⟨U, hU, V, hV, hx, e, hf⟩ := Smooth.exists_isStandardSmooth g y
  have hUtop : U = ⊤ := eq_top_iff.mpr fun z _ ↦
    (Subsingleton.elim (g y) z) ▸ e hx
  subst U
  have hY : IsField Γ(Spec (CommRingCat.of k), ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.toMulEquiv.isField
      (Field.toIsField _)
  letI := hY.toField
  have hs := hf.smooth
  letI : Algebra Γ(Spec (CommRingCat.of k), ⊤) Γ(Y, V) := (g.appLE ⊤ V e).hom.toAlgebra
  haveI : Algebra.Smooth Γ(Spec (CommRingCat.of k), ⊤) Γ(Y, V) := hs
  haveI : IsRegularRing Γ(Y, V) := regularRingOfSmooth (k := Γ(Spec (CommRingCat.of k), ⊤))
  let S := Y.presheaf.stalk y
  let p := hV.primeIdealOf ⟨y, hx⟩
  letI : Algebra Γ(Y, V) S := Y.presheaf.algebra_section_stalk ⟨y, hx⟩
  haveI : IsLocalization.AtPrime S p.asIdeal := hV.isLocalization_stalk ⟨y, hx⟩
  haveI : IsRegularLocalRing (Localization.AtPrime p.asIdeal) :=
    (isRegularRing_iff.mp inferInstance) p.asIdeal
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv p.asIdeal.primeCompl (Localization.AtPrime p.asIdeal) S).toRingEquiv

lemma crossings_of_unit {B : Type u} [CommRing B] [IsLocalRing B] [IsRegularLocalRing B]
    (a : B) (ha : IsUnit a) : Crossings a := by
  refine ⟨inferInstance, ?_⟩
  have hfg : (IsLocalRing.maximalIdeal B).FG := (IsLocalRing.maximalIdeal B).fg_of_isNoetherianRing
  obtain ⟨s, hs, hspan⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank hfg
  refine ⟨s.card, fun i => (s.equivFin.symm i : B), ∅, hs, ?_, ?_⟩
  · rw [← hspan]
    congr 1
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      exact (s.equivFin.symm i).2
    · intro hz
      exact ⟨s.equivFin ⟨z, hz⟩, by simp⟩
  · simpa [Finset.prod_empty] using (associated_one_iff_isUnit.mpr ha)

end OMA.P_mo_449275

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OMA.P_mo_449275 in
theorem OMA.solution : type_of% @OMA.S_mo_449275.main := by
  intro R K _ _ _ _ _ _ _ V v hv
  haveI : Smooth v := hv
  let E : SubExt K := ⊥
  let A := integralClosure R E
  have hinjRE : Function.Injective (algebraMap R E) := by
    rw [IsScalarTower.algebraMap_eq R K E]
    exact (algebraMap K E).injective.comp (IsFractionRing.injective R K)
  have hbij : Function.Bijective (algebraMap R A) := by
    constructor
    · intro a b h
      apply hinjRE
      have := congrArg (fun x : A => (x : E)) h
      simpa using this
    · rintro ⟨x, hx⟩
      obtain ⟨y, hy⟩ := IntermediateField.mem_bot.mp x.2
      have hint : IsIntegral R ((x : E) : AlgebraicClosure K) :=
        (mem_integralClosure_iff R E).mp hx |>.map ((IntermediateField.val E).restrictScalars R)
      rw [← hy] at hint
      have hint' : IsIntegral R y :=
        (isIntegral_algHom_iff (IsScalarTower.toAlgHom R K (AlgebraicClosure K))
          (algebraMap K (AlgebraicClosure K)).injective).mp hint
      obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint'
      refine ⟨r, ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      change algebraMap R (AlgebraicClosure K) r = (x : AlgebraicClosure K)
      rw [IsScalarTower.algebraMap_apply R K (AlgebraicClosure K), hr, hy]
  let eRA : R ≃+* A := RingEquiv.ofBijective (algebraMap R A) hbij
  haveI hdvr : IsDiscreteValuationRing A := IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing eRA
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible R
  let π : A := algebraMap R A t
  have hπ : Irreducible π := (MulEquiv.irreducible_iff eRA.toMulEquiv).mpr ht
  have hFTR : FiniteTotallyRamified R K E := by
    refine ⟨inferInstance, hdvr, t, π, ht, hπ, ?_⟩
    rw [IntermediateField.finrank_bot, pow_one]
  have hModel : HasModel R v E := by
    haveI : IsFractionRing A E := integralClosure.isFractionRing_of_finite_extension K E
    let φ : CommRingCat.of A ⟶ CommRingCat.of E := CommRingCat.ofHom (algebraMap A E)
    let i := Spec.map φ
    let j := Spec.map (CommRingCat.ofHom (algebraMap K E))
    haveI : Epi φ := IsLocalization.epi (nonZeroDivisors A) E
    haveI : Scheme.Spec.IsRightAdjoint := ΓSpec.adjunction.isRightAdjoint
    haveI : Mono i := Scheme.Spec.map_mono φ.op
    let g := pullback.snd v j
    refine ⟨pullback v j, g ≫ i, π, hπ, ⟨?_, ?_⟩, ?_⟩
    · haveI : Flat g := inferInstance
      haveI : Flat i := by
        rw [HasRingHomProperty.Spec_iff (P := @Flat)]
        exact RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat E (nonZeroDivisors A))
      infer_instance
    · intro x
      haveI : IsRegularLocalRing ((pullback v j).presheaf.stalk x) := stalk_regular E g x
      apply crossings_of_unit
      have hb0 : π ∉ ((g ≫ i).base x : PrimeSpectrum A).asIdeal := by
        intro hmem
        let y : PrimeSpectrum E := g.base x
        haveI : y.asIdeal.IsPrime := y.2
        have hz : y.asIdeal = ⊥ := Ideal.eq_bot_of_prime _
        have h0 : algebraMap A E π = 0 := by
          have h1 : algebraMap A E π ∈ y.asIdeal := hmem
          rw [hz] at h1
          exact Ideal.mem_bot.mp h1
        exact hπ.ne_zero ((IsFractionRing.injective A E) (by rw [h0, map_zero]))
      let P : PrimeSpectrum.Top A := (g ≫ i).base x
      haveI : P.asIdeal.IsPrime := P.2
      have hu : IsUnit (algebraMap A ((structurePresheafInCommRingCat A).stalk P) π) :=
        IsLocalization.map_units (M := P.asIdeal.primeCompl) _ ⟨π, hb0⟩
      exact hu.map (Scheme.Hom.stalkMap (g ≫ i) x).hom
    · exact ⟨asIso (pullback.fst (g ≫ i) i), by
        simp only [asIso_hom]
        rw [← cancel_mono i, Category.assoc]
        exact pullback.condition⟩
  exact ⟨⟨E, hFTR, hModel⟩, fun L _ => ⟨E, bot_le, hFTR, hModel⟩⟩
