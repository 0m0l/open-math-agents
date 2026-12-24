import OMAReductions.R_mo_115253_R1
import Mathlib

-- Step mo-115253.R1.H1: hypothesis H1 of reduction mo-115253.R1
-- Credit: @seionwon

open Filter Ideal UniqueFactorizationMonoid
open scoped Topology NumberField BigOperators

namespace MO115253H1Proof

section IdealCounting

variable {F : Type*} [Field F] [NumberField F]

private noncomputable def idealCount (F : Type*) [Field F] [NumberField F] (n : ℕ) : ℕ :=
  Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = n}

private noncomputable def idealFinset (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    Finset (Ideal (𝓞 F)) := by
  classical
  letI : Fintype {I : Ideal (𝓞 F) // Ideal.absNorm I = n} :=
    (Ideal.finite_setOfPred_absNorm_eq n).fintype
  exact (Finset.univ (α := {I : Ideal (𝓞 F) // Ideal.absNorm I = n})).image Subtype.val

private lemma mem_idealFinset {n : ℕ} {I : Ideal (𝓞 F)} :
    I ∈ idealFinset F n ↔ Ideal.absNorm I = n := by
  classical
  unfold idealFinset
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists, exists_prop,
    exists_eq_right]

private lemma card_idealFinset (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    (idealFinset F n).card = idealCount F n := by
  classical
  let : Fintype {I : Ideal (𝓞 F) // Ideal.absNorm I = n} :=
    (Ideal.finite_setOfPred_absNorm_eq n).fintype
  unfold idealFinset idealCount
  rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ,
    Nat.card_eq_fintype_card]

private lemma idealCount_pos_iff {n : ℕ} :
    0 < idealCount F n ↔ ∃ I : Ideal (𝓞 F), Ideal.absNorm I = n := by
  have hfin : Finite {I : Ideal (𝓞 F) // Ideal.absNorm I = n} :=
    Ideal.finite_setOfPred_absNorm_eq n
  rw [idealCount, Nat.card_pos_iff]
  exact ⟨fun ⟨⟨I, hI⟩, _⟩ => ⟨I, hI⟩, fun ⟨I, hI⟩ => ⟨⟨I, hI⟩, hfin⟩⟩

private lemma ideal_isPrime_of_absNorm_prime {I : Ideal (𝓞 F)} {p : ℕ}
    (hp : p.Prime) (hI : Ideal.absNorm I = p) :
    I.IsPrime ∧ I ≠ ⊥ ∧ I.IsMaximal := by
  have hI0 : I ≠ ⊥ := by
    intro hbot
    rw [hbot, Ideal.absNorm_bot] at hI
    exact hp.ne_zero hI.symm
  have hfac := Ideal.prod_normalizedFactors_eq_self hI0
  have hnorm : ((normalizedFactors I).map Ideal.absNorm).prod = p := by
    rw [← map_multiset_prod, hfac, hI]
  have hcard : (normalizedFactors I).card = 1 := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hemp : normalizedFactors I = 0 := Multiset.card_eq_zero.mp (by omega)
      rw [hemp, Multiset.map_zero, Multiset.prod_zero] at hnorm
      exact hp.ne_one hnorm.symm
    · obtain ⟨P, hP⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < (normalizedFactors I).card)
      obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hP
      have ht_ne : t ≠ 0 := by
        intro ht0
        rw [ht, ht0] at hgt
        simp at hgt
      obtain ⟨Q, hQ⟩ := Multiset.exists_mem_of_ne_zero ht_ne
      have hPprime : P.IsPrime := (Ideal.mem_normalizedFactors_iff hI0).mp hP |>.1
      have hP0 : P ≠ ⊥ := ne_zero_of_mem_normalizedFactors hP
      have hQmem : Q ∈ normalizedFactors I := by rw [ht]; exact Multiset.mem_cons_of_mem hQ
      have hQprime : Q.IsPrime := (Ideal.mem_normalizedFactors_iff hI0).mp hQmem |>.1
      have hQ0 : Q ≠ ⊥ := ne_zero_of_mem_normalizedFactors hQmem
      have hPa : 1 < Ideal.absNorm P := by
        have h0 : Ideal.absNorm P ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp hP0
        have h1 : Ideal.absNorm P ≠ 1 := mt Ideal.absNorm_eq_one_iff.mp hPprime.ne_top
        omega
      have hQa : 1 < Ideal.absNorm Q := by
        have h0 : Ideal.absNorm Q ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp hQ0
        have h1 : Ideal.absNorm Q ≠ 1 := mt Ideal.absNorm_eq_one_iff.mp hQprime.ne_top
        omega
      rw [ht, Multiset.map_cons, Multiset.prod_cons] at hnorm
      have hdvd : Ideal.absNorm Q ∣ (t.map Ideal.absNorm).prod :=
        Multiset.dvd_prod (Multiset.mem_map_of_mem Ideal.absNorm hQ)
      have ht_gt : 1 < (t.map Ideal.absNorm).prod := by
        have hpos : 0 < (t.map Ideal.absNorm).prod := by
          by_contra h0
          push Not at h0
          have heq0 : (t.map Ideal.absNorm).prod = 0 := by omega
          rw [heq0, mul_zero] at hnorm
          exact hp.ne_zero hnorm.symm
        exact lt_of_lt_of_le hQa (Nat.le_of_dvd hpos hdvd)
      rcases hp.eq_one_or_self_of_dvd (Ideal.absNorm P) ⟨(t.map Ideal.absNorm).prod, hnorm.symm⟩ with h1 | hself
      · omega
      · rw [hself] at hnorm
        have : (t.map Ideal.absNorm).prod = 1 := by nlinarith [hp.pos]
        omega
  obtain ⟨P, hPeq⟩ := Multiset.card_eq_one.mp hcard
  have hPI : P = I := by
    rw [← hfac, hPeq, Multiset.prod_singleton]
  have hPmem : P ∈ normalizedFactors I := by rw [hPeq]; simp
  have hPprime : P.IsPrime := (Ideal.mem_normalizedFactors_iff hI0).mp hPmem |>.1
  rw [← hPI] at hI0 ⊢
  exact ⟨hPprime, hI0, Ring.DimensionLEOne.maximalOfPrime hI0 hPprime⟩

private lemma no_norm_of_idealCount_eq_zero {q : ℕ} (hq : q.Prime) (hzero : idealCount F q = 0) :
    ∀ n : ℕ, q ∣ n → ¬ q ^ 2 ∣ n → ¬ ∃ x : 𝓞 F, Algebra.norm ℤ x = (n : ℤ) := by
  rintro n hq_dvd hq2 ⟨x, hx⟩
  have hn0 : n ≠ 0 := by
    intro h0
    subst h0
    exact hq2 (dvd_zero _)
  have hspan_norm : Ideal.absNorm (Ideal.span ({x} : Set (𝓞 F))) = n := by
    rw [Ideal.absNorm_span_singleton, hx]
    exact Int.natAbs_natCast n
  have hspan0 : Ideal.span ({x} : Set (𝓞 F)) ≠ ⊥ := by
    intro hbot
    rw [hbot, Ideal.absNorm_bot] at hspan_norm
    exact hn0 hspan_norm.symm
  have hfac := Ideal.prod_normalizedFactors_eq_self hspan0
  have hprod : ((normalizedFactors (Ideal.span ({x} : Set (𝓞 F)))).map Ideal.absNorm).prod = n := by
    rw [← map_multiset_prod, hfac, hspan_norm]
  rw [← hprod] at hq_dvd
  obtain ⟨a, ha_mem, hq_a⟩ := hq.prime.exists_mem_multiset_dvd hq_dvd
  obtain ⟨P, hP_mem, rfl⟩ := Multiset.mem_map.mp ha_mem
  have hP_prime : P.IsPrime := (Ideal.mem_normalizedFactors_iff hspan0).mp hP_mem |>.1
  have hP0 : P ≠ ⊥ := ne_zero_of_mem_normalizedFactors hP_mem
  have : P.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hP0 hP_prime
  obtain ⟨p, f, hf_pos, _, hp_prime, hP_norm⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
  rw [hP_norm] at hq_a
  have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp_prime).mp (hq.dvd_of_dvd_pow hq_a)
  subst hqp
  by_cases hf1 : f = 1
  · subst hf1
    rw [pow_one] at hP_norm
    have hpos : 0 < idealCount F q := idealCount_pos_iff.mpr ⟨P, hP_norm⟩
    omega
  · have hf2 : 2 ≤ f := by omega
    have hP_dvd_n : P.absNorm ∣ n := by
      rw [← hprod]
      exact Multiset.dvd_prod (Multiset.mem_map_of_mem Ideal.absNorm hP_mem)
    have hq2_dvd_P : q ^ 2 ∣ P.absNorm := by
      rw [hP_norm]
      exact pow_dvd_pow q hf2
    exact hq2 (hq2_dvd_P.trans hP_dvd_n)

private lemma prod_finset_dvd_of_prime_le {I : Ideal (𝓞 F)} (hI : I ≠ ⊥)
    {A : Finset (Ideal (𝓞 F))}
    (hA : ∀ P ∈ A, P.IsPrime ∧ I ≤ P) :
    (∏ P ∈ A, P) ∣ I := by
  have hsub : A.val ≤ normalizedFactors I := by
    rw [Multiset.le_iff_count]
    intro P
    by_cases hP : P ∈ A
    · have h1 : Multiset.count P A.val = 1 := Multiset.count_eq_one_of_mem A.nodup hP
      rw [h1]
      have hmem : P ∈ normalizedFactors I := (Ideal.mem_normalizedFactors_iff hI).mpr (hA P hP)
      exact Multiset.one_le_count_iff_mem.mpr hmem
    · have h0 : Multiset.count P A.val = 0 := Multiset.count_eq_zero_of_notMem hP
      rw [h0]
      exact Nat.zero_le _
  obtain ⟨s, hs⟩ := Multiset.le_iff_exists_add.mp hsub
  refine ⟨s.prod, ?_⟩
  calc I = (normalizedFactors I).prod := (Ideal.prod_normalizedFactors_eq_self hI).symm
    _ = (A.val + s).prod := by rw [hs]
    _ = (∏ P ∈ A, P) * s.prod := by
        rw [Multiset.prod_add, Finset.prod_eq_multiset_prod, Multiset.map_id']

private lemma finrank_ringOfIntegers (F : Type*) [Field F] [NumberField F] :
    Module.finrank ℤ (𝓞 F) = Module.finrank ℚ F :=
  NumberField.RingOfIntegers.rank F

private lemma card_primes_over_nat_le (F : Type*) [Field F] [NumberField F] {p : ℕ} (hp : p.Prime)
    {A : Finset (Ideal (𝓞 F))} (hA : ∀ P ∈ A, P.IsPrime ∧ (p : 𝓞 F) ∈ P) :
    A.card ≤ Module.finrank ℚ F := by
  let I : Ideal (𝓞 F) := Ideal.span {(p : 𝓞 F)}
  have hI0 : I ≠ ⊥ := by
    intro hbot
    have hp0 : (p : 𝓞 F) = 0 := Ideal.span_singleton_eq_bot.mp hbot
    exact hp.ne_zero (Nat.cast_eq_zero.mp hp0)
  have hdvd : (∏ P ∈ A, P) ∣ I := prod_finset_dvd_of_prime_le hI0 fun P hP =>
    ⟨(hA P hP).1, (Ideal.span_singleton_le_iff_mem P).mpr (hA P hP).2⟩
  have hnorm_dvd : Ideal.absNorm (∏ P ∈ A, P) ∣ Ideal.absNorm I := map_dvd Ideal.absNorm hdvd
  have hI_norm : Ideal.absNorm I = p ^ Module.finrank ℚ F := by
    dsimp [I]
    rw [Ideal.absNorm_span_natCast, finrank_ringOfIntegers]
  have hprod_ge : p ^ A.card ≤ Ideal.absNorm (∏ P ∈ A, P) := by
    rw [map_prod]
    calc p ^ A.card = ∏ _P ∈ A, p := by simp
      _ ≤ ∏ P ∈ A, Ideal.absNorm P := by
          refine Finset.prod_le_prod' fun P hP => ?_
          have hPprime : P.IsPrime := (hA P hP).1
          have hP0 : P ≠ ⊥ := by
            intro hbot
            have : (p : 𝓞 F) = 0 := by simpa [hbot] using (hA P hP).2
            exact hp.ne_zero (Nat.cast_eq_zero.mp this)
          have : P.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hP0 hPprime
          obtain ⟨q, f, hf_pos, _, hq_prime, hPn⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
          have hqp : p = q := by
            have hd : P.absNorm ∣ Ideal.absNorm I :=
              Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem P).mpr (hA P hP).2)
            rw [hPn, hI_norm] at hd
            have hq_dvd : q ∣ p ^ Module.finrank ℚ F :=
              (dvd_pow_self q hf_pos.ne').trans hd
            exact ((Nat.prime_dvd_prime_iff_eq hq_prime hp).mp (hq_prime.dvd_of_dvd_pow hq_dvd)).symm
          subst hqp
          rw [hPn]
          exact Nat.le_self_pow hf_pos.ne' p
  rw [hI_norm] at hnorm_dvd
  have hle : p ^ A.card ≤ p ^ Module.finrank ℚ F :=
    hprod_ge.trans (Nat.le_of_dvd (pow_pos hp.pos _) hnorm_dvd)
  exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hle

private lemma idealCount_prime_le_finrank (F : Type*) [Field F] [NumberField F] {p : ℕ}
    (hp : p.Prime) : idealCount F p ≤ Module.finrank ℚ F := by
  rw [← card_idealFinset F p]
  refine card_primes_over_nat_le F hp fun P hP => ?_
  have hI : Ideal.absNorm P = p := mem_idealFinset.mp hP
  refine ⟨(ideal_isPrime_of_absNorm_prime hp hI).1, ?_⟩
  rw [← hI]
  exact Ideal.absNorm_mem P

private lemma idealCount_rat_prime {p : ℕ} (hp : p.Prime) : idealCount ℚ p = 1 := by
  have hle : idealCount ℚ p ≤ 1 := by
    simpa using idealCount_prime_le_finrank ℚ hp
  have hpos : 0 < idealCount ℚ p := by
    refine idealCount_pos_iff.mpr ⟨Ideal.span {(p : 𝓞 ℚ)}, ?_⟩
    rw [Ideal.absNorm_span_natCast, finrank_ringOfIntegers]
    simp
  omega

end IdealCounting

section ExtensionRelation

private lemma idealCount_le_finrank_mul_idealCount
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsScalarTower ℚ K L] {p : ℕ} (hp : p.Prime) :
    idealCount L p ≤ Module.finrank K L * idealCount K p := by
  classical
  let φ : 𝓞 K →+* 𝓞 L := NumberField.RingOfIntegers.mapRingHom (IsScalarTower.toAlgHom ℚ K L)
  let : Algebra (𝓞 K) (𝓞 L) := RingHom.toAlgebra φ
  have : IsScalarTower ℤ (𝓞 K) (𝓞 L) := IsScalarTower.of_algebraMap_eq fun z => by
    simp [RingHom.algebraMap_toAlgebra]
  have : IsScalarTower (𝓞 K) (𝓞 L) L := IsScalarTower.of_algebraMap_eq fun x => by
    change algebraMap K L (x : K) = (φ x : L)
    rfl
  have : IsScalarTower (𝓞 K) K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Module.Finite (𝓞 K) (𝓞 L) := Module.Finite.of_restrictScalars_finite ℤ (𝓞 K) (𝓞 L)
  have hφ_inj : Function.Injective φ := fun a b hab => by
    apply Subtype.ext
    exact (algebraMap K L).injective (congrArg Subtype.val hab)
  have : NoZeroSMulDivisors (𝓞 K) (𝓞 L) :=
    ⟨fun {r x} h => by
      rw [Algebra.smul_def, mul_eq_zero] at h
      exact h.imp (fun hr => hφ_inj (hr.trans (map_zero φ).symm)) id⟩
  have : Module.IsTorsionFree (𝓞 K) (𝓞 L) := inferInstance
  have hfinrank_int : Module.finrank (𝓞 K) (𝓞 L) = Module.finrank K L :=
    (IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L).symm
  let : Fintype {Q : Ideal (𝓞 L) // Ideal.absNorm Q = p} :=
    (Ideal.finite_setOfPred_absNorm_eq p).fintype
  let : Fintype {P : Ideal (𝓞 K) // Ideal.absNorm P = p} :=
    (Ideal.finite_setOfPred_absNorm_eq p).fintype
  let underMap : {Q : Ideal (𝓞 L) // Ideal.absNorm Q = p} →
      {P : Ideal (𝓞 K) // Ideal.absNorm P = p} := fun Q =>
    ⟨Ideal.under (𝓞 K) Q.1, by
      have hQ := ideal_isPrime_of_absNorm_prime hp Q.2
      have : Q.1.IsPrime := hQ.1
      have : Q.1.IsMaximal := hQ.2.2
      let P := Ideal.under (𝓞 K) Q.1
      have hP_prime : P.IsPrime := Ideal.IsPrime.comap (algebraMap (𝓞 K) (𝓞 L))
      have hpQ : (p : 𝓞 L) ∈ Q.1 := by have h := Ideal.absNorm_mem Q.1; rwa [Q.2] at h
      have hpP : (p : 𝓞 K) ∈ P := by
        show algebraMap (𝓞 K) (𝓞 L) (p : 𝓞 K) ∈ Q.1
        simpa using hpQ
      have hP0 : P ≠ ⊥ := by
        intro hbot
        have : (p : 𝓞 K) = 0 := by simpa [hbot] using hpP
        exact hp.ne_zero (Nat.cast_eq_zero.mp this)
      have : P.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hP0 hP_prime
      have : Q.1.LiesOver P := ⟨rfl⟩
      have hpow : P.absNorm ^ Q.1.inertiaDeg (𝓞 K) = Q.1.absNorm :=
        Ideal.absNorm_pow_inertiaDeg P Q.1
      rw [Q.2] at hpow
      have hpos_deg : 0 < Q.1.inertiaDeg (𝓞 K) := Ideal.inertiaDeg_pos Q.1 (𝓞 K)
      have hP_gt1 : 1 < P.absNorm := by
        have h0 : P.absNorm ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp hP0
        have h1 : P.absNorm ≠ 1 := mt Ideal.absNorm_eq_one_iff.mp hP_prime.ne_top
        omega
      have hdvd : P.absNorm ∣ p := by
        rw [← hpow]
        exact dvd_pow_self _ hpos_deg.ne'
      rcases hp.eq_one_or_self_of_dvd P.absNorm hdvd with h1 | hself
      · omega
      · exact hself⟩
  have hfiber : ∀ P : {P : Ideal (𝓞 K) // Ideal.absNorm P = p},
      (Finset.univ.filter fun Q => underMap Q = P).card ≤ Module.finrank K L := by
    intro P
    let A : Finset (Ideal (𝓞 L)) :=
      (Finset.univ.filter fun Q => underMap Q = P).image Subtype.val
    have hcard_eq : (Finset.univ.filter fun Q => underMap Q = P).card = A.card := by
      rw [Finset.card_image_of_injective _ Subtype.val_injective]
    rw [hcard_eq]
    let I : Ideal (𝓞 L) := P.1.map (algebraMap (𝓞 K) (𝓞 L))
    have hI_norm : Ideal.absNorm I = p ^ Module.finrank K L := by
      dsimp [I]
      rw [Ideal.absNorm_algebraMap, P.2, hfinrank_int]
    have hI0 : I ≠ ⊥ := by
      intro hbot
      rw [hbot, Ideal.absNorm_bot] at hI_norm
      exact (pow_ne_zero _ hp.ne_zero) hI_norm.symm
    have hdvd : (∏ Q ∈ A, Q) ∣ I := by
      refine prod_finset_dvd_of_prime_le hI0 fun Q hQ => ?_
      obtain ⟨⟨Q', hQ'norm⟩, hQ'mem, rfl⟩ := Finset.mem_image.mp hQ
      have hQ'eq : Ideal.under (𝓞 K) Q' = P.1 :=
        congrArg Subtype.val (Finset.mem_filter.mp hQ'mem).2
      refine ⟨(ideal_isPrime_of_absNorm_prime hp hQ'norm).1, ?_⟩
      dsimp [I]
      rw [Ideal.map_le_iff_le_comap, ← hQ'eq]
    have hnorm_dvd : Ideal.absNorm (∏ Q ∈ A, Q) ∣ Ideal.absNorm I := map_dvd Ideal.absNorm hdvd
    have hprod_eq : Ideal.absNorm (∏ Q ∈ A, Q) = p ^ A.card := by
      rw [map_prod]
      calc ∏ Q ∈ A, Ideal.absNorm Q = ∏ _Q ∈ A, p := by
            refine Finset.prod_congr rfl fun Q hQ => ?_
            obtain ⟨⟨Q', hQ'norm⟩, _, rfl⟩ := Finset.mem_image.mp hQ
            exact hQ'norm
        _ = p ^ A.card := by simp
    rw [hprod_eq, hI_norm] at hnorm_dvd
    exact (Nat.pow_le_pow_iff_right hp.one_lt).mp (Nat.le_of_dvd (pow_pos hp.pos _) hnorm_dvd)
  rw [idealCount, idealCount, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  calc Fintype.card {Q : Ideal (𝓞 L) // Ideal.absNorm Q = p}
      = ∑ P : {P : Ideal (𝓞 K) // Ideal.absNorm P = p},
          (Finset.univ.filter fun Q => underMap Q = P).card := by
        rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := underMap)
          (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    _ ≤ ∑ _P : {P : Ideal (𝓞 K) // Ideal.absNorm P = p}, Module.finrank K L :=
        Finset.sum_le_sum fun P _ => hfiber P
    _ = Fintype.card {P : Ideal (𝓞 K) // Ideal.absNorm P = p} * Module.finrank K L := by simp
    _ = Module.finrank K L * Fintype.card {P : Ideal (𝓞 K) // Ideal.absNorm P = p} := mul_comm _ _

private lemma idealCount_galois_eq_zero_or_finrank
    (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    {p : ℕ} (hp : p.Prime) (hunram : ¬ (p : ℤ) ∣ NumberField.discr L) :
    idealCount L p = 0 ∨ idealCount L p = Module.finrank ℚ L := by
  by_cases h0 : idealCount L p = 0
  · exact Or.inl h0
  · right
    obtain ⟨Q₀, hQ₀⟩ := idealCount_pos_iff.mp (Nat.pos_of_ne_zero h0)
    have hQ₀p := ideal_isPrime_of_absNorm_prime hp hQ₀
    have : Q₀.IsPrime := hQ₀p.1
    have : Q₀.IsMaximal := hQ₀p.2.2
    let pIdeal : Ideal ℤ := Ideal.span {(p : ℤ)}
    have hpInt : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have : pIdeal.IsPrime := (Ideal.span_singleton_prime hpInt.ne_zero).mpr hpInt
    have : pIdeal.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hpInt.irreducible
    have hp_norm : pIdeal.absNorm = p := by
      dsimp [pIdeal]
      rw [Ideal.absNorm_span_singleton]
      simp
    have hQ₀_over : Q₀ ∈ pIdeal.primesOver (𝓞 L) := by
      refine ⟨hQ₀p.1, ⟨?_⟩⟩
      have hpQ₀ : (p : 𝓞 L) ∈ Q₀ := by rw [← hQ₀]; exact Ideal.absNorm_mem Q₀
      have hle : pIdeal ≤ Q₀.under ℤ :=
        (Ideal.span_singleton_le_iff_mem (Q₀.under ℤ)).mpr (by simpa using hpQ₀)
      exact ((Ideal.IsMaximal.eq_of_le inferInstance
        (Ideal.IsPrime.comap (algebraMap ℤ (𝓞 L)) (hK := hQ₀p.1)).ne_top hle).symm ▸ rfl)
    have : Q₀.LiesOver pIdeal := hQ₀_over.2
    let : MulSemiringAction Gal(L/ℚ) (𝓞 L) := IsIntegralClosure.MulSemiringAction ℤ ℚ L (𝓞 L)
    have : IsGaloisGroup Gal(L/ℚ) ℤ (𝓞 L) := IsGaloisGroup.of_isFractionRing Gal(L/ℚ) ℤ (𝓞 L) ℚ L
    have hunr : Algebra.IsUnramifiedIn (𝓞 L) pIdeal :=
      (NumberField.not_dvd_discr_iff_isUnramifiedIn L (𝓞 L) hpInt).mp hunram
    have : Algebra.IsUnramifiedAt ℤ Q₀ :=
      (Algebra.isUnramifiedIn_iff_forall_of_isDedekindDomain.mp hunr) Q₀ inferInstance hQ₀_over.2
    have he1 : Ideal.ramificationIdxIn pIdeal (𝓞 L) = 1 := by
      rw [Ideal.ramificationIdxIn_eq_ramificationIdx pIdeal Q₀ Gal(L/ℚ),
        Ideal.ramificationIdx_eq_one]
    have hf1 : Ideal.inertiaDegIn pIdeal (𝓞 L) = 1 := by
      rw [Ideal.inertiaDegIn_eq_inertiaDeg pIdeal Q₀ Gal(L/ℚ)]
      have hpow : pIdeal.absNorm ^ Q₀.inertiaDeg ℤ = Q₀.absNorm :=
        Ideal.absNorm_pow_inertiaDeg pIdeal Q₀
      rw [hp_norm, hQ₀] at hpow
      exact Nat.pow_right_injective hp.two_le (by simpa using hpow)
    have hgal_card : (pIdeal.primesOver (𝓞 L)).ncard = Module.finrank ℚ L := by
      have hmain := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn pIdeal (𝓞 L) Gal(L/ℚ)
      rw [he1, hf1, mul_one, mul_one, IsGalois.card_aut_eq_finrank ℚ L] at hmain
      exact hmain
    have hset_eq : {Q : Ideal (𝓞 L) | Ideal.absNorm Q = p} = pIdeal.primesOver (𝓞 L) := by
      ext Q
      constructor
      · intro hQn
        have hQp := ideal_isPrime_of_absNorm_prime hp hQn
        refine ⟨hQp.1, ⟨?_⟩⟩
        have hpQ : (p : 𝓞 L) ∈ Q := by rw [← hQn]; exact Ideal.absNorm_mem Q
        have hle : pIdeal ≤ Q.under ℤ :=
          (Ideal.span_singleton_le_iff_mem (Q.under ℤ)).mpr (by simpa using hpQ)
        exact ((Ideal.IsMaximal.eq_of_le inferInstance
          (Ideal.IsPrime.comap (algebraMap ℤ (𝓞 L)) (hK := hQp.1)).ne_top hle).symm ▸ rfl)
      · intro hQmem
        have : Q.IsPrime := hQmem.1
        have : Q.LiesOver pIdeal := hQmem.2
        have hdeg : Q.inertiaDeg ℤ = 1 := by
          rw [← Ideal.inertiaDegIn_eq_inertiaDeg pIdeal Q Gal(L/ℚ), hf1]
        have hpow : pIdeal.absNorm ^ Q.inertiaDeg ℤ = Q.absNorm :=
          Ideal.absNorm_pow_inertiaDeg pIdeal Q
        rw [hp_norm, hdeg, pow_one] at hpow
        exact hpow.symm
    change Set.ncard {Q : Ideal (𝓞 L) | Ideal.absNorm Q = p} = Module.finrank ℚ L
    rw [hset_eq, hgal_card]

end ExtensionRelation

section RealZetaAnalysis

private noncomputable def realZeta (F : Type*) [Field F] [NumberField F] (s : ℝ) : ℝ :=
  ∑' n : ℕ, if n = 0 then 0 else (idealCount F n : ℝ) * (n : ℝ) ^ (-s)

private noncomputable def primeSum (F : Type*) [Field F] [NumberField F] (s : ℝ) : ℝ :=
  ∑' p : ℕ, if p.Prime then (idealCount F p : ℝ) * (p : ℝ) ^ (-s) else 0

private lemma summable_realZeta (F : Type*) [Field F] [NumberField F] {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (idealCount F n : ℝ) * (n : ℝ) ^ (-s)) := by
  have hlim : Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, (idealCount F k : ℝ)) / (n : ℝ))
      atTop (𝓝 (NumberField.dedekindZeta_residue F)) := by
    have h0 := (NumberField.Ideal.tendsto_norm_le_div_atTop₀ F).comp tendsto_natCast_atTop_atTop
    refine h0.congr fun n => ?_
    simp only [Function.comp_apply, Nat.cast_le, ← Nat.cast_sum]
    congr
    unfold idealCount
    rw [← add_left_inj 1, ← Ideal.card_norm_le_eq_card_norm_le_add_one,
      show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
      show 1 = Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = 0} by simp [Ideal.absNorm_eq_zero_iff],
      Finset.sum_Ioc_add_eq_sum_Icc n.zero_le,
      ← Finset.card_preimage_eq_sum_card_image_eq (fun k _ => Ideal.finite_setOfPred_absNorm_eq k)]
    simp [Set.coe_eq_subtype]
  have hLS : LSeriesSummable (fun n => (idealCount F n : ℂ)) (s : ℂ) := by
    refine LSeriesSummable_of_sum_norm_bigO_and_nonneg (f := fun n => (idealCount F n : ℝ)) ?_
      (fun _ => Nat.cast_nonneg _) zero_le_one hs
    exact Asymptotics.isBigO_atTop_natCast_rpow_of_tendsto_div_rpow (by simpa using hlim)
  have hnorm : Summable (fun n : ℕ => ‖LSeries.term (fun k => (idealCount F k : ℂ)) (s : ℂ) n‖) :=
    hLS.norm
  refine hnorm.congr fun n => ?_
  by_cases hn : n = 0
  · simp [hn, LSeries.term]
  · simp only [hn, ↓reduceIte, LSeries.term, norm_div, Complex.norm_natCast]
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hnpos, Complex.ofReal_re,
      Real.rpow_neg hnpos.le, div_eq_mul_inv]

private lemma realZeta_eq_re_dedekindZeta (F : Type*) [Field F] [NumberField F] {s : ℝ}
    (hs : 1 < s) :
    realZeta F s = (NumberField.dedekindZeta F (s : ℂ)).re := by
  have hsum : Summable (fun n : ℕ => LSeries.term (fun k => (idealCount F k : ℂ)) (s : ℂ) n) := by
    have hreal := summable_realZeta F hs
    refine Summable.of_norm ?_
    refine hreal.congr fun n => ?_
    by_cases hn : n = 0
    · simp [hn, LSeries.term]
    · simp only [hn, ↓reduceIte, LSeries.term, norm_div, Complex.norm_natCast]
      have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hnpos, Complex.ofReal_re,
        Real.rpow_neg hnpos.le, div_eq_mul_inv]
  change realZeta F s = (LSeries (fun k => (idealCount F k : ℂ)) (s : ℂ)).re
  rw [LSeries, Complex.re_tsum hsum]
  unfold realZeta
  refine tsum_congr fun n => ?_
  by_cases hn : n = 0
  · simp [hn, LSeries.term]
  · simp only [hn, ↓reduceIte, LSeries.term]
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hcp : ((n : ℂ) ^ (s : ℂ)) = (((n : ℝ) ^ s : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hnpos.le]
    rw [hcp, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re,
      Real.rpow_neg hnpos.le, div_eq_mul_inv]

private lemma realZeta_pos (F : Type*) [Field F] [NumberField F] {s : ℝ} (hs : 1 < s) :
    0 < realZeta F s := by
  have h1 : (1 : ℝ) ≤ realZeta F s := by
    have hterm1 : (1 : ℝ) ≤ (if (1 : ℕ) = 0 then (0 : ℝ) else (idealCount F 1 : ℝ) * ((1 : ℕ) : ℝ) ^ (-s)) := by
      have hc1 : 1 ≤ idealCount F 1 := idealCount_pos_iff.mpr ⟨⊤, Ideal.absNorm_top⟩
      simp only [one_ne_zero, ↓reduceIte, Nat.cast_one, Real.one_rpow, mul_one]
      exact_mod_cast hc1
    calc (1 : ℝ) ≤ (if (1 : ℕ) = 0 then (0 : ℝ) else (idealCount F 1 : ℝ) * ((1 : ℕ) : ℝ) ^ (-s)) := hterm1
      _ ≤ realZeta F s := Summable.le_tsum (summable_realZeta F hs) 1 fun k _ => by
          split_ifs
          · exact le_rfl
          · positivity
  linarith

private lemma log_realZeta_asymp (F : Type*) [Field F] [NumberField F] :
    ∃ C : ℝ, ∀ᶠ s : ℝ in 𝓝[>] 1,
      |Real.log (realZeta F s) - Real.log (1 / (s - 1))| ≤ C := by
  let r := NumberField.dedekindZeta_residue F
  have hr : 0 < r := NumberField.dedekindZeta_residue_pos F
  have ht := (Complex.continuous_re.continuousAt.tendsto).comp
    (NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT F)
  have ht' : Tendsto (fun s : ℝ => (s - 1) * realZeta F s) (𝓝[>] 1) (𝓝 r) := by
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [Function.comp_apply, Complex.mul_re, Complex.sub_re, Complex.ofReal_re,
      Complex.one_re, Complex.sub_im, Complex.ofReal_im, Complex.one_im, sub_self, zero_mul,
      sub_zero, realZeta_eq_re_dedekindZeta F hs]
  have hlog := (Real.continuousAt_log hr.ne').tendsto.comp ht'
  have hev := (Metric.tendsto_nhds.mp hlog) 1 zero_lt_one
  refine ⟨|Real.log r| + 1, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hev] with s hs hdist
  have hs1 : 0 < s - 1 := sub_pos.mpr hs
  have hzpos : 0 < realZeta F s := realZeta_pos F hs
  have hlog_eq : Real.log ((s - 1) * realZeta F s) =
      Real.log (realZeta F s) - Real.log (1 / (s - 1)) := by
    rw [Real.log_mul hs1.ne' hzpos.ne', one_div, Real.log_inv]
    ring
  rw [Function.comp_apply, Real.dist_eq, hlog_eq] at hdist
  have htri : |Real.log (realZeta F s) - Real.log (1 / (s - 1))| ≤
      |(Real.log (realZeta F s) - Real.log (1 / (s - 1))) - Real.log r| + |Real.log r| := by
    calc |Real.log (realZeta F s) - Real.log (1 / (s - 1))|
        = |((Real.log (realZeta F s) - Real.log (1 / (s - 1))) - Real.log r) + Real.log r| := by ring_nf
      _ ≤ |(Real.log (realZeta F s) - Real.log (1 / (s - 1))) - Real.log r| + |Real.log r| :=
          abs_add_le _ _
  linarith

private lemma summable_primeSum (F : Type*) [Field F] [NumberField F] {s : ℝ} (hs : 1 < s) :
    Summable (fun p : ℕ => if p.Prime then (idealCount F p : ℝ) * (p : ℝ) ^ (-s) else 0) := by
  have hp : Summable (fun n : ℕ => ((Module.finrank ℚ F : ℝ) * ((n : ℝ) ^ s)⁻¹)) :=
    (Real.summable_nat_rpow_inv.mpr hs).mul_left _
  refine Summable.of_nonneg_of_le (fun p => by split_ifs <;> positivity) (fun p => ?_) hp
  split_ifs with hpr
  · have hle : (idealCount F p : ℝ) ≤ (Module.finrank ℚ F : ℝ) := by
      exact_mod_cast idealCount_prime_le_finrank F hpr
    rw [Real.rpow_neg (Nat.cast_nonneg p)]
    exact mul_le_mul_of_nonneg_right hle (by positivity)
  · positivity

private lemma log_one_add_ge_sub_sq {x : ℝ} (hx : 0 ≤ x) : x - x ^ 2 ≤ Real.log (1 + x) := by
  have hpos : 0 < 1 + x := by linarith
  have hinv_pos : 0 < (1 + x)⁻¹ := inv_pos.mpr hpos
  have hle : Real.log ((1 + x)⁻¹) ≤ (1 + x)⁻¹ - 1 := Real.log_le_sub_one_of_pos hinv_pos
  rw [Real.log_inv] at hle
  have h1 : x / (1 + x) ≤ Real.log (1 + x) := by
    have : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp [hpos.ne']; ring
    linarith
  have h2 : x - x ^ 2 ≤ x / (1 + x) := by
    rw [le_div_iff₀ hpos]
    nlinarith [sq_nonneg x]
  exact h2.trans h1

private lemma log_inv_one_sub_le {r : ℝ} (_hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) :
    Real.log ((1 - r)⁻¹) ≤ r + 2 * r ^ 2 := by
  have hpos : 0 < 1 - r := by linarith
  have hle : Real.log ((1 - r)⁻¹) ≤ (1 - r)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  have h2 : (1 - r)⁻¹ - 1 ≤ r + 2 * r ^ 2 := by
    have heq : (1 - r)⁻¹ - 1 = r / (1 - r) := by field_simp [hpos.ne']; ring
    rw [heq, div_le_iff₀ hpos]
    nlinarith [sq_nonneg r]
  exact hle.trans h2

private lemma primeSum_le_log_realZeta (F : Type*) [Field F] [NumberField F] :
    ∃ C₁ : ℝ, ∀ s : ℝ, 1 < s → primeSum F s ≤ Real.log (realZeta F s) + C₁ := by
  let S2 : ℝ := ∑' n : ℕ, ((n : ℝ) ^ (2 : ℝ))⁻¹
  refine ⟨(Module.finrank ℚ F : ℝ) * S2, fun s hs => ?_⟩
  have hsum_p := summable_primeSum F hs
  have hsum_z := summable_realZeta F hs
  have hsum_sq : Summable (fun n : ℕ => ((n : ℝ) ^ (2 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  have hpartial : ∀ M : ℕ,
      ∑ p ∈ Finset.range M, (if p.Prime then (idealCount F p : ℝ) * (p : ℝ) ^ (-s) else 0) ≤
        Real.log (realZeta F s) + (Module.finrank ℚ F : ℝ) * S2 := by
    intro M
    classical
    let Pset : Finset ℕ := (Finset.range M).filter Nat.Prime
    let T : Finset (Ideal (𝓞 F)) := Pset.biUnion fun p => idealFinset F p
    have hT_prime : ∀ P ∈ T, P.IsPrime ∧ P ≠ ⊥ ∧ (Ideal.absNorm P).Prime ∧ Ideal.absNorm P ∈ Pset := by
      intro P hP
      obtain ⟨p, hp, hPmem⟩ := Finset.mem_biUnion.mp hP
      have hPnorm : Ideal.absNorm P = p := mem_idealFinset.mp hPmem
      have hp_pr : p.Prime := (Finset.mem_filter.mp hp).2
      have hpr := ideal_isPrime_of_absNorm_prime hp_pr hPnorm
      exact ⟨hpr.1, hpr.2.1, hPnorm ▸ hp_pr, hPnorm ▸ hp⟩
    have hinj : Set.InjOn (fun A : Finset (Ideal (𝓞 F)) => ∏ P ∈ A, P) (T.powerset : Set _) := by
      intro A hA B hB hEq
      dsimp only at hEq
      have hAsub : A ⊆ T := Finset.mem_powerset.mp hA
      have hBsub : B ⊆ T := Finset.mem_powerset.mp hB
      have hnfA : normalizedFactors (∏ P ∈ A, P) = A.val := by
        have hpr : ∀ P ∈ A.val, Irreducible P := fun P hP =>
          ((Ideal.isPrime_iff_bot_or_prime.mp (hT_prime P (hAsub hP)).1).resolve_left
            (hT_prime P (hAsub hP)).2.1).irreducible
        rw [Finset.prod_eq_multiset_prod, Multiset.map_id', normalizedFactors_prod_eq A.val hpr]
        simp
      have hnfB : normalizedFactors (∏ P ∈ B, P) = B.val := by
        have hpr : ∀ P ∈ B.val, Irreducible P := fun P hP =>
          ((Ideal.isPrime_iff_bot_or_prime.mp (hT_prime P (hBsub hP)).1).resolve_left
            (hT_prime P (hBsub hP)).2.1).irreducible
        rw [Finset.prod_eq_multiset_prod, Multiset.map_id', normalizedFactors_prod_eq B.val hpr]
        simp
      have hval : A.val = B.val := by rw [← hnfA, ← hnfB, hEq]
      exact Finset.val_injective hval
    let idealsImg : Finset (Ideal (𝓞 F)) := T.powerset.image (fun A => ∏ P ∈ A, P)
    let Nset : Finset ℕ := idealsImg.image Ideal.absNorm
    have hprod_le_zeta : ∏ P ∈ T, (1 + (Ideal.absNorm P : ℝ) ^ (-s)) ≤ realZeta F s := by
      rw [Finset.prod_one_add]
      have hrew : ∑ A ∈ T.powerset, ∏ P ∈ A, (Ideal.absNorm P : ℝ) ^ (-s) =
          ∑ I ∈ idealsImg, (Ideal.absNorm I : ℝ) ^ (-s) := by
        rw [Finset.sum_image (fun A hA B hB h => hinj hA hB h)]
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [map_prod, Nat.cast_prod, Real.finsetProd_rpow _ _ (fun _ _ => Nat.cast_nonneg _)]
      rw [hrew]
      have hgroup : ∑ I ∈ idealsImg, (Ideal.absNorm I : ℝ) ^ (-s) ≤
          ∑ n ∈ Nset, if n = 0 then (0 : ℝ) else (idealCount F n : ℝ) * (n : ℝ) ^ (-s) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := Ideal.absNorm) (t := Nset)
          (fun I hI => Finset.mem_image_of_mem _ hI)]
        refine Finset.sum_le_sum fun n hn => ?_
        obtain ⟨I₀, hI₀img, hI₀n⟩ := Finset.mem_image.mp hn
        obtain ⟨A₀, hA₀, rfl⟩ := Finset.mem_image.mp hI₀img
        have hn0 : n ≠ 0 := by
          rw [← hI₀n, map_prod]
          refine Finset.prod_ne_zero_iff.mpr fun P hP => ?_
          exact (hT_prime P (Finset.mem_powerset.mp hA₀ hP)).2.2.1.ne_zero
        simp only [hn0, ↓reduceIte]
        have hfib_le : ((idealsImg.filter fun I => Ideal.absNorm I = n).card : ℝ) ≤ (idealCount F n : ℝ) := by
          rw [← card_idealFinset F n]
          norm_cast
          exact Finset.card_le_card fun I hI => mem_idealFinset.mpr (Finset.mem_filter.mp hI).2
        calc ∑ I ∈ idealsImg.filter fun I => Ideal.absNorm I = n, (Ideal.absNorm I : ℝ) ^ (-s)
            = ∑ _I ∈ idealsImg.filter fun I => Ideal.absNorm I = n, (n : ℝ) ^ (-s) :=
              Finset.sum_congr rfl fun I hI => by rw [(Finset.mem_filter.mp hI).2]
          _ = ((idealsImg.filter fun I => Ideal.absNorm I = n).card : ℝ) * (n : ℝ) ^ (-s) := by simp
          _ ≤ (idealCount F n : ℝ) * (n : ℝ) ^ (-s) :=
              mul_le_mul_of_nonneg_right hfib_le (by positivity)
      exact hgroup.trans (Summable.sum_le_tsum Nset (fun n _ => by split_ifs <;> positivity) hsum_z)
    have hprod_pos : 0 < ∏ P ∈ T, (1 + (Ideal.absNorm P : ℝ) ^ (-s)) :=
      Finset.prod_pos fun P _ => by positivity
    have hlog_le : ∑ P ∈ T, Real.log (1 + (Ideal.absNorm P : ℝ) ^ (-s)) ≤ Real.log (realZeta F s) := by
      rw [← Real.log_prod fun P _ => by positivity]
      exact Real.log_le_log hprod_pos hprod_le_zeta
    have hdisj : Set.PairwiseDisjoint (Pset : Set ℕ) (fun p => idealFinset F p) := by
      intro p₁ _ p₂ _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro P h1 h2
      exact hne ((mem_idealFinset.mp h1).symm.trans (mem_idealFinset.mp h2))
    have hsum_T_eq : ∑ P ∈ T, (Ideal.absNorm P : ℝ) ^ (-s) =
        ∑ p ∈ Finset.range M, (if p.Prime then (idealCount F p : ℝ) * (p : ℝ) ^ (-s) else 0) := by
      rw [← Finset.sum_filter]
      change ∑ P ∈ T, (Ideal.absNorm P : ℝ) ^ (-s) = ∑ p ∈ Pset, (idealCount F p : ℝ) * (p : ℝ) ^ (-s)
      rw [Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun p _ => ?_
      calc ∑ P ∈ idealFinset F p, (Ideal.absNorm P : ℝ) ^ (-s)
          = ∑ _P ∈ idealFinset F p, (p : ℝ) ^ (-s) :=
            Finset.sum_congr rfl fun P hP => by rw [mem_idealFinset.mp hP]
        _ = ((idealFinset F p).card : ℝ) * (p : ℝ) ^ (-s) := by simp
        _ = (idealCount F p : ℝ) * (p : ℝ) ^ (-s) := by rw [card_idealFinset]
    have hsq_le : ∑ P ∈ T, ((Ideal.absNorm P : ℝ) ^ (-s)) ^ 2 ≤ (Module.finrank ℚ F : ℝ) * S2 := by
      have hstep : ∑ P ∈ T, ((Ideal.absNorm P : ℝ) ^ (-s)) ^ 2 ≤
          ∑ p ∈ Pset, (Module.finrank ℚ F : ℝ) * ((p : ℝ) ^ (2 : ℝ))⁻¹ := by
        rw [Finset.sum_biUnion hdisj]
        refine Finset.sum_le_sum fun p hp => ?_
        have hp_pr : p.Prime := (Finset.mem_filter.mp hp).2
        have hcard_le : ((idealFinset F p).card : ℝ) ≤ (Module.finrank ℚ F : ℝ) := by
          rw [card_idealFinset]
          exact_mod_cast idealCount_prime_le_finrank F hp_pr
        have hpow_le : ((p : ℝ) ^ (-s)) ^ 2 ≤ ((p : ℝ) ^ (2 : ℝ))⁻¹ := by
          have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.one_lt.le
          rw [← Real.rpow_natCast ((p : ℝ) ^ (-s)) 2, ← Real.rpow_mul (by positivity),
            ← Real.rpow_neg (by positivity)]
          exact Real.rpow_le_rpow_of_exponent_le hp1 (by push_cast; linarith)
        calc ∑ P ∈ idealFinset F p, ((Ideal.absNorm P : ℝ) ^ (-s)) ^ 2
            = ∑ _P ∈ idealFinset F p, ((p : ℝ) ^ (-s)) ^ 2 :=
              Finset.sum_congr rfl fun P hP => by rw [mem_idealFinset.mp hP]
          _ = ((idealFinset F p).card : ℝ) * ((p : ℝ) ^ (-s)) ^ 2 := by simp
          _ ≤ (Module.finrank ℚ F : ℝ) * ((p : ℝ) ^ (2 : ℝ))⁻¹ :=
              mul_le_mul hcard_le hpow_le (by positivity) (Nat.cast_nonneg _)
      calc ∑ P ∈ T, ((Ideal.absNorm P : ℝ) ^ (-s)) ^ 2
          ≤ ∑ p ∈ Pset, (Module.finrank ℚ F : ℝ) * ((p : ℝ) ^ (2 : ℝ))⁻¹ := hstep
        _ = (Module.finrank ℚ F : ℝ) * ∑ p ∈ Pset, ((p : ℝ) ^ (2 : ℝ))⁻¹ := (Finset.mul_sum _ _ _).symm
        _ ≤ (Module.finrank ℚ F : ℝ) * S2 :=
            mul_le_mul_of_nonneg_left (Summable.sum_le_tsum Pset (fun _ _ => by positivity) hsum_sq)
              (Nat.cast_nonneg _)
    have hlog_bd : ∑ P ∈ T, (Ideal.absNorm P : ℝ) ^ (-s) - ∑ P ∈ T, ((Ideal.absNorm P : ℝ) ^ (-s)) ^ 2 ≤
        ∑ P ∈ T, Real.log (1 + (Ideal.absNorm P : ℝ) ^ (-s)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun P _ => log_one_add_ge_sub_sq (by positivity)
    rw [hsum_T_eq] at hlog_bd
    linarith
  exact le_of_tendsto (hsum_p.hasSum.tendsto_sum_nat) (Filter.Eventually.of_forall hpartial)

private lemma log_realZeta_le_primeSum (F : Type*) [Field F] [NumberField F] :
    ∃ C₂ : ℝ, ∀ s : ℝ, 1 < s → Real.log (realZeta F s) ≤ primeSum F s + C₂ := by
  let S2 : ℝ := ∑' n : ℕ, ((n : ℝ) ^ (2 : ℝ))⁻¹
  refine ⟨3 * (Module.finrank ℚ F : ℝ) * S2, fun s hs => ?_⟩
  have hsum_p := summable_primeSum F hs
  have hsum_z := summable_realZeta F hs
  have hsum_sq : Summable (fun n : ℕ => ((n : ℝ) ^ (2 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  have hpartial : ∀ N : ℕ, 1 ≤ N →
      Real.log (∑ n ∈ Finset.range (N + 1),
        if n = 0 then (0 : ℝ) else (idealCount F n : ℝ) * (n : ℝ) ^ (-s)) ≤
        primeSum F s + 3 * (Module.finrank ℚ F : ℝ) * S2 := by
    intro N hN
    classical
    let idealsN : Finset (Ideal (𝓞 F)) := (Finset.Icc 1 N).biUnion fun n => idealFinset F n
    let T : Finset (Ideal (𝓞 F)) := idealsN.filter (fun P => P.IsPrime)
    have hT_props : ∀ P ∈ T, P.IsPrime ∧ P ≠ ⊥ ∧ 2 ≤ Ideal.absNorm P ∧ Ideal.absNorm P ≤ N := by
      intro P hP
      obtain ⟨hPmem, hPpr⟩ := Finset.mem_filter.mp hP
      obtain ⟨n, hn, hPn⟩ := Finset.mem_biUnion.mp hPmem
      have hPnorm : Ideal.absNorm P = n := mem_idealFinset.mp hPn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
      have hP0 : P ≠ ⊥ := by
        intro hbot
        rw [hbot, Ideal.absNorm_bot] at hPnorm
        omega
      have hP1 : Ideal.absNorm P ≠ 1 := mt Ideal.absNorm_eq_one_iff.mp hPpr.ne_top
      exact ⟨hPpr, hP0, by omega, by omega⟩
    have hsum_ideals : (∑ n ∈ Finset.range (N + 1),
        if n = 0 then (0 : ℝ) else (idealCount F n : ℝ) * (n : ℝ) ^ (-s)) =
        ∑ I ∈ idealsN, (Ideal.absNorm I : ℝ) ^ (-s) := by
      have hr : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hr, Finset.sum_insert (by simp), if_pos rfl, zero_add]
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun n hn => ?_
        have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
        simp only [hn0, ↓reduceIte]
        calc (idealCount F n : ℝ) * (n : ℝ) ^ (-s)
            = ((idealFinset F n).card : ℝ) * (n : ℝ) ^ (-s) := by rw [card_idealFinset]
          _ = ∑ _I ∈ idealFinset F n, (n : ℝ) ^ (-s) := by simp
          _ = ∑ I ∈ idealFinset F n, (Ideal.absNorm I : ℝ) ^ (-s) :=
              Finset.sum_congr rfl fun I hI => by rw [mem_idealFinset.mp hI]
      · intro n₁ _ n₂ _ hne
        dsimp [Function.onFun]
        rw [Finset.disjoint_left]
        intro I h1 h2
        exact hne ((mem_idealFinset.mp h1).symm.trans (mem_idealFinset.mp h2))
    have hsum_le_prod : ∑ I ∈ idealsN, (Ideal.absNorm I : ℝ) ^ (-s) ≤
        ∏ P ∈ T, (1 - (Ideal.absNorm P : ℝ) ^ (-s))⁻¹ := by
      have hind : ∀ T₀ : Finset (Ideal (𝓞 F)), (∀ P ∈ T₀, P.IsPrime ∧ P ≠ ⊥ ∧ 2 ≤ Ideal.absNorm P) →
          ∑ I ∈ idealsN.filter (fun I => ∀ P ∈ normalizedFactors I, P ∈ T₀),
            (Ideal.absNorm I : ℝ) ^ (-s) ≤
          ∏ P ∈ T₀, (1 - (Ideal.absNorm P : ℝ) ^ (-s))⁻¹ := by
        intro T₀
        induction T₀ using Finset.induction_on with
        | empty =>
          intro _
          rw [Finset.prod_empty]
          have hsub : idealsN.filter (fun I => ∀ P ∈ normalizedFactors I, P ∈ (∅ : Finset _)) ⊆ {⊤} := by
            intro I hI
            have hI' : I ∈ idealsN ∧ ∀ P ∈ normalizedFactors I, P ∈ (∅ : Finset _) := by
              simpa only [Finset.mem_filter] using hI
            obtain ⟨hImem, hIemp⟩ := hI'
            obtain ⟨n, hn, hIn⟩ := Finset.mem_biUnion.mp hImem
            have hInorm : Ideal.absNorm I = n := mem_idealFinset.mp hIn
            have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
            have hI0 : I ≠ ⊥ := by intro hbot; rw [hbot, Ideal.absNorm_bot] at hInorm; omega
            have hnf0 : normalizedFactors I = 0 := Multiset.eq_zero_of_forall_notMem fun P hP => by
              simpa using hIemp P hP
            have hItop : I = ⊤ := by
              rw [← Ideal.prod_normalizedFactors_eq_self hI0, hnf0, Multiset.prod_zero]
              exact Ideal.one_eq_top
            exact Finset.mem_singleton.mpr hItop
          calc ∑ I ∈ idealsN.filter (fun I => ∀ P ∈ normalizedFactors I, P ∈ (∅ : Finset _)),
                (Ideal.absNorm I : ℝ) ^ (-s)
              ≤ ∑ I ∈ ({⊤} : Finset (Ideal (𝓞 F))), (Ideal.absNorm I : ℝ) ^ (-s) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
            _ = 1 := by simp
        | insert P₀ T₀ hP₀not ih =>
          intro hT₀
          have hP₀ := hT₀ P₀ (Finset.mem_insert_self P₀ T₀)
          have hih := ih fun P hP => hT₀ P (Finset.mem_insert_of_mem hP)
          rw [Finset.prod_insert hP₀not]
          let S_ins := idealsN.filter (fun I => ∀ P ∈ normalizedFactors I, P ∈ insert P₀ T₀)
          let S_sub := idealsN.filter (fun I => ∀ P ∈ normalizedFactors I, P ∈ T₀)
          let decomp : Ideal (𝓞 F) → ℕ × Ideal (𝓞 F) := fun I =>
            (Multiset.count P₀ (normalizedFactors I), ((normalizedFactors I).filter (· ≠ P₀)).prod)
          have hsplit_I : ∀ I ∈ S_ins, I ≠ ⊥ ∧
              P₀ ^ (decomp I).1 * (decomp I).2 = I ∧
              (decomp I).1 ≤ N ∧ (decomp I).2 ∈ S_sub := by
            intro I hI
            have hI' : I ∈ idealsN ∧ ∀ P ∈ normalizedFactors I, P ∈ insert P₀ T₀ := by
              simpa only [S_ins, Finset.mem_filter] using hI
            obtain ⟨hImem, hIsupp⟩ := hI'
            obtain ⟨n, hn, hIn⟩ := Finset.mem_biUnion.mp hImem
            have hInorm : Ideal.absNorm I = n := mem_idealFinset.mp hIn
            have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
            have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
            have hI0 : I ≠ ⊥ := by intro hbot; rw [hbot, Ideal.absNorm_bot] at hInorm; omega
            have hfilt : normalizedFactors I =
                Multiset.replicate (Multiset.count P₀ (normalizedFactors I)) P₀ +
                (normalizedFactors I).filter (· ≠ P₀) := by
              have h1 := (Multiset.filter_add_not (· = P₀) (normalizedFactors I)).symm
              rw [Multiset.filter_eq'] at h1
              exact h1
            have hmul : P₀ ^ (decomp I).1 * (decomp I).2 = I := by
              dsimp [decomp]
              rw [← Multiset.prod_replicate, ← Multiset.prod_add, ← hfilt,
                Ideal.prod_normalizedFactors_eq_self hI0]
            have hnorm_mul : (Ideal.absNorm P₀) ^ (decomp I).1 * Ideal.absNorm (decomp I).2 = n := by
              rw [← map_pow, ← map_mul, hmul, hInorm]
            have h2k : 2 ^ (decomp I).1 ≤ n := by
              have hdvd : (Ideal.absNorm P₀) ^ (decomp I).1 ∣ n := ⟨Ideal.absNorm (decomp I).2, hnorm_mul.symm⟩
              calc 2 ^ (decomp I).1 ≤ (Ideal.absNorm P₀) ^ (decomp I).1 := Nat.pow_le_pow_left hP₀.2.2 _
                _ ≤ n := Nat.le_of_dvd (by omega) hdvd
            have hk_le : (decomp I).1 ≤ N := by
              have := Nat.lt_two_pow_self (n := (decomp I).1); omega
            have hJ_mem : (decomp I).2 ∈ S_sub := by
              have hJ_pos : 1 ≤ Ideal.absNorm (decomp I).2 := by
                by_contra h0
                have hJ0 : Ideal.absNorm (decomp I).2 = 0 := by omega
                rw [hJ0, mul_zero] at hnorm_mul
                omega
              have hJ_leN : Ideal.absNorm (decomp I).2 ≤ N := by
                have hdvd : Ideal.absNorm (decomp I).2 ∣ n := ⟨(Ideal.absNorm P₀) ^ (decomp I).1, by rw [mul_comm]; exact hnorm_mul.symm⟩
                exact (Nat.le_of_dvd (by omega) hdvd).trans hnN
              have hJ_in : (decomp I).2 ∈ idealsN :=
                Finset.mem_biUnion.mpr ⟨Ideal.absNorm (decomp I).2,
                  Finset.mem_Icc.mpr ⟨hJ_pos, hJ_leN⟩, mem_idealFinset.mpr rfl⟩
              have hnfJ : normalizedFactors (decomp I).2 = (normalizedFactors I).filter (· ≠ P₀) := by
                have hpr : ∀ Q ∈ (normalizedFactors I).filter (· ≠ P₀), Irreducible Q := fun Q hQ =>
                  irreducible_of_normalized_factor Q (Multiset.mem_of_mem_filter hQ)
                dsimp [decomp]
                rw [normalizedFactors_prod_eq _ hpr]
                simp
              simpa only [S_sub, Finset.mem_filter] using ⟨hJ_in, fun Q hQ => by
                rw [hnfJ] at hQ
                obtain ⟨hQmem, hQne⟩ := Multiset.mem_filter.mp hQ
                exact (Finset.mem_insert.mp (hIsupp Q hQmem)).resolve_left hQne⟩
            exact ⟨hI0, hmul, hk_le, hJ_mem⟩
          have hinj_d : Set.InjOn decomp (S_ins : Set _) := by
            intro I hI J hJ hEq
            have h1 := (hsplit_I I hI).2.1
            have h2 := (hsplit_I J hJ).2.1
            rw [← h1, ← h2, hEq]
          set r : ℝ := (Ideal.absNorm P₀ : ℝ) ^ (-s)
          have hP₀2 : (2 : ℝ) ≤ (Ideal.absNorm P₀ : ℝ) := by exact_mod_cast hP₀.2.2
          have hr_half : r ≤ 1 / 2 := by
            dsimp [r]
            rw [Real.rpow_neg (by linarith), one_div]
            refine inv_anti₀ (by norm_num) ?_
            calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
              _ ≤ (2 : ℝ) ^ s := Real.rpow_le_rpow_of_exponent_le (by norm_num) hs.le
              _ ≤ (Ideal.absNorm P₀ : ℝ) ^ s := Real.rpow_le_rpow (by norm_num) hP₀2 (by linarith)
          have hr1 : r < 1 := by linarith
          have hgeom : ∑ k ∈ Finset.range (N + 1), r ^ k ≤ (1 - r)⁻¹ := by
            rw [geom_sum_eq hr1.ne, ← neg_div_neg_eq, neg_sub, neg_sub, ← one_div,
              div_le_div_iff₀ (by linarith) (by linarith)]
            have : r ^ (N + 1) ≥ 0 := pow_nonneg (by positivity) _
            nlinarith
          have hsum_eq : ∑ I ∈ S_ins, (Ideal.absNorm I : ℝ) ^ (-s) =
              ∑ p ∈ S_ins.image decomp, r ^ p.1 * (Ideal.absNorm p.2 : ℝ) ^ (-s) := by
            rw [Finset.sum_image (fun I hI J hJ h => hinj_d hI hJ h)]
            refine Finset.sum_congr rfl fun I hI => ?_
            have hmul := (hsplit_I I hI).2.1
            conv_lhs => rw [← hmul, map_mul, map_pow, Nat.cast_mul, Nat.cast_pow]
            rw [Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_natCast (Ideal.absNorm P₀ : ℝ), ← Real.rpow_mul (Nat.cast_nonneg _),
              mul_comm ((decomp I).1 : ℝ) (-s), Real.rpow_mul (Nat.cast_nonneg _),
              Real.rpow_natCast]
          have hsub_prod : S_ins.image decomp ⊆ Finset.range (N + 1) ×ˢ S_sub := by
            intro p hp
            obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hp
            have hsp := hsplit_I I hI
            exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hsp.2.2.1), hsp.2.2.2⟩
          calc ∑ I ∈ S_ins, (Ideal.absNorm I : ℝ) ^ (-s)
              = ∑ p ∈ S_ins.image decomp, r ^ p.1 * (Ideal.absNorm p.2 : ℝ) ^ (-s) := hsum_eq
            _ ≤ ∑ p ∈ Finset.range (N + 1) ×ˢ S_sub, r ^ p.1 * (Ideal.absNorm p.2 : ℝ) ^ (-s) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_prod fun _ _ _ => by positivity
            _ = (∑ k ∈ Finset.range (N + 1), r ^ k) * (∑ J ∈ S_sub, (Ideal.absNorm J : ℝ) ^ (-s)) := by
                rw [Finset.sum_product, Finset.sum_mul]
                refine Finset.sum_congr rfl fun k _ => by simp only [Finset.mul_sum]
            _ ≤ (1 - r)⁻¹ * ∏ P ∈ T₀, (1 - (Ideal.absNorm P : ℝ) ^ (-s))⁻¹ :=
                mul_le_mul hgeom hih (Finset.sum_nonneg fun _ _ => by positivity)
                  (inv_nonneg.mpr (by linarith))
      have hall_mem : ∀ I ∈ idealsN, ∀ P ∈ normalizedFactors I, P ∈ T := by
        intro I hI P hP
        obtain ⟨n, hn, hIn⟩ := Finset.mem_biUnion.mp hI
        have hInorm : Ideal.absNorm I = n := mem_idealFinset.mp hIn
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
        have hI0 : I ≠ ⊥ := by intro hbot; rw [hbot, Ideal.absNorm_bot] at hInorm; omega
        have hPpr : P.IsPrime := (Ideal.mem_normalizedFactors_iff hI0).mp hP |>.1
        have hP0 : P ≠ ⊥ := ne_zero_of_mem_normalizedFactors hP
        have hPdvd : Ideal.absNorm P ∣ n := by
          rw [← hInorm, ← Ideal.prod_normalizedFactors_eq_self hI0, map_multiset_prod]
          exact Multiset.dvd_prod (Multiset.mem_map_of_mem Ideal.absNorm hP)
        have hPpos : 1 ≤ Ideal.absNorm P := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hP0)
        have hPleN : Ideal.absNorm P ≤ N := (Nat.le_of_dvd (by omega) hPdvd).trans hnN
        exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨Ideal.absNorm P,
          Finset.mem_Icc.mpr ⟨hPpos, hPleN⟩, mem_idealFinset.mpr rfl⟩, hPpr⟩
      have hT_res := hind T fun P hP => ⟨(hT_props P hP).1, (hT_props P hP).2.1, (hT_props P hP).2.2.1⟩
      have hfilt_eq : idealsN.filter (fun I => ∀ P ∈ normalizedFactors I, P ∈ T) = idealsN := by
        ext I
        simp only [Finset.mem_filter, and_iff_left_iff_imp]
        exact hall_mem I
      convert hT_res using 2
      exact hfilt_eq.symm
    have hsum_pos : 0 < ∑ I ∈ idealsN, (Ideal.absNorm I : ℝ) ^ (-s) := by
      have htop : (⊤ : Ideal (𝓞 F)) ∈ idealsN :=
        Finset.mem_biUnion.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩, mem_idealFinset.mpr Ideal.absNorm_top⟩
      calc (0 : ℝ) < (Ideal.absNorm (⊤ : Ideal (𝓞 F)) : ℝ) ^ (-s) := by simp
        _ ≤ ∑ I ∈ idealsN, (Ideal.absNorm I : ℝ) ^ (-s) :=
            Finset.single_le_sum (f := fun I : Ideal (𝓞 F) => (Ideal.absNorm I : ℝ) ^ (-s))
              (fun _ _ => by positivity) htop
    have hlog_le : Real.log (∑ I ∈ idealsN, (Ideal.absNorm I : ℝ) ^ (-s)) ≤
        ∑ P ∈ T, ((Ideal.absNorm P : ℝ) ^ (-s) + 2 * ((Ideal.absNorm P : ℝ) ^ (-s)) ^ 2) := by
      have hhalf : ∀ P ∈ T, (Ideal.absNorm P : ℝ) ^ (-s) ≤ 1 / 2 := fun P hP => by
        have hP2 : (2 : ℝ) ≤ (Ideal.absNorm P : ℝ) := by exact_mod_cast (hT_props P hP).2.2.1
        rw [Real.rpow_neg (by linarith), one_div]
        refine inv_anti₀ (by norm_num) ?_
        calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
          _ ≤ (2 : ℝ) ^ s := Real.rpow_le_rpow_of_exponent_le (by norm_num) hs.le
          _ ≤ (Ideal.absNorm P : ℝ) ^ s := Real.rpow_le_rpow (by norm_num) hP2 (by linarith)
      have hprod_pos : 0 < ∏ P ∈ T, (1 - (Ideal.absNorm P : ℝ) ^ (-s))⁻¹ :=
        Finset.prod_pos fun P hP => inv_pos.mpr (by linarith [hhalf P hP])
      calc Real.log (∑ I ∈ idealsN, (Ideal.absNorm I : ℝ) ^ (-s))
          ≤ Real.log (∏ P ∈ T, (1 - (Ideal.absNorm P : ℝ) ^ (-s))⁻¹) :=
            Real.log_le_log hsum_pos hsum_le_prod
        _ = ∑ P ∈ T, Real.log ((1 - (Ideal.absNorm P : ℝ) ^ (-s))⁻¹) :=
            Real.log_prod fun P hP => inv_ne_zero (by linarith [hhalf P hP])
        _ ≤ ∑ P ∈ T, ((Ideal.absNorm P : ℝ) ^ (-s) + 2 * ((Ideal.absNorm P : ℝ) ^ (-s)) ^ 2) :=
            Finset.sum_le_sum fun P hP => log_inv_one_sub_le (by positivity) (hhalf P hP)
    let T1 := T.filter fun P => (Ideal.absNorm P).Prime
    let T2 := T.filter fun P => ¬ (Ideal.absNorm P).Prime
    have hsplit : ∑ P ∈ T, (Ideal.absNorm P : ℝ) ^ (-s) =
        ∑ P ∈ T1, (Ideal.absNorm P : ℝ) ^ (-s) + ∑ P ∈ T2, (Ideal.absNorm P : ℝ) ^ (-s) :=
      (Finset.sum_filter_add_sum_filter_not T (fun P => (Ideal.absNorm P).Prime) _).symm
    have hT1_le : ∑ P ∈ T1, (Ideal.absNorm P : ℝ) ^ (-s) ≤ primeSum F s := by
      let Pimg := T1.image Ideal.absNorm
      rw [← Finset.sum_fiberwise_of_maps_to (g := Ideal.absNorm) (t := Pimg)
        (fun P hP => Finset.mem_image_of_mem _ hP)]
      have hterm : ∑ p ∈ Pimg, ∑ P ∈ T1.filter (fun P => Ideal.absNorm P = p), (Ideal.absNorm P : ℝ) ^ (-s) ≤
          ∑ p ∈ Pimg, if p.Prime then (idealCount F p : ℝ) * (p : ℝ) ^ (-s) else 0 := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨P₀, hP₀, rfl⟩ := Finset.mem_image.mp hp
        have hpr : (Ideal.absNorm P₀).Prime := (Finset.mem_filter.mp hP₀).2
        simp only [hpr, ↓reduceIte]
        have hcard_le : ((T1.filter fun P => Ideal.absNorm P = Ideal.absNorm P₀).card : ℝ) ≤
            (idealCount F (Ideal.absNorm P₀) : ℝ) := by
          rw [← card_idealFinset F (Ideal.absNorm P₀)]
          norm_cast
          exact Finset.card_le_card fun P hP => mem_idealFinset.mpr (Finset.mem_filter.mp hP).2
        calc ∑ P ∈ T1.filter fun P => Ideal.absNorm P = Ideal.absNorm P₀, (Ideal.absNorm P : ℝ) ^ (-s)
            = ∑ _P ∈ T1.filter fun P => Ideal.absNorm P = Ideal.absNorm P₀, (Ideal.absNorm P₀ : ℝ) ^ (-s) :=
              Finset.sum_congr rfl fun P hP => by rw [(Finset.mem_filter.mp hP).2]
          _ = ((T1.filter fun P => Ideal.absNorm P = Ideal.absNorm P₀).card : ℝ) * (Ideal.absNorm P₀ : ℝ) ^ (-s) := by simp
          _ ≤ (idealCount F (Ideal.absNorm P₀) : ℝ) * (Ideal.absNorm P₀ : ℝ) ^ (-s) :=
              mul_le_mul_of_nonneg_right hcard_le (by positivity)
      exact hterm.trans (Summable.sum_le_tsum Pimg (fun _ _ => by split_ifs <;> positivity) hsum_p)
    have hprime_base : ∀ P ∈ T, ∃ p f : ℕ, 0 < f ∧ (p : 𝓞 F) ∈ P ∧ p.Prime ∧ Ideal.absNorm P = p ^ f := by
      intro P hP
      have hPpr := hT_props P hP
      have : P.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hPpr.2.1 hPpr.1
      exact Ideal.exists_prime_and_absNorm_eq_pow P
    let basePrime : Ideal (𝓞 F) → ℕ := fun P =>
      if hP : P ∈ T then Classical.choose (hprime_base P hP) else 0
    have hbase_spec : ∀ P (hP : P ∈ T), ∃ f : ℕ, 0 < f ∧ (basePrime P : 𝓞 F) ∈ P ∧
        (basePrime P).Prime ∧ Ideal.absNorm P = (basePrime P) ^ f := fun P hP => by
      simpa [basePrime, hP] using Classical.choose_spec (hprime_base P hP)
    have hsum_base_sq : ∀ A : Finset (Ideal (𝓞 F)), A ⊆ T →
        ∑ P ∈ A, ((basePrime P : ℝ) ^ (2 : ℝ))⁻¹ ≤ (Module.finrank ℚ F : ℝ) * S2 := by
      intro A hAT
      let B := A.image basePrime
      rw [← Finset.sum_fiberwise_of_maps_to (g := basePrime) (t := B)
        (fun P hP => Finset.mem_image_of_mem _ hP)]
      calc ∑ p ∈ B, ∑ P ∈ A.filter (fun P => basePrime P = p), ((basePrime P : ℝ) ^ (2 : ℝ))⁻¹
          ≤ ∑ p ∈ B, (Module.finrank ℚ F : ℝ) * ((p : ℝ) ^ (2 : ℝ))⁻¹ := by
            refine Finset.sum_le_sum fun p hp => ?_
            obtain ⟨P₀, hP₀A, rfl⟩ := Finset.mem_image.mp hp
            obtain ⟨_, _, _, hp_pr, _⟩ := hbase_spec P₀ (hAT hP₀A)
            have hcard : (A.filter (fun P => basePrime P = basePrime P₀)).card ≤ Module.finrank ℚ F := by
              refine card_primes_over_nat_le F hp_pr fun P hP => ?_
              obtain ⟨hPA, hPeq⟩ := Finset.mem_filter.mp hP
              obtain ⟨_, _, hmem, _, _⟩ := hbase_spec P (hAT hPA)
              exact ⟨(hT_props P (hAT hPA)).1, hPeq ▸ hmem⟩
            calc ∑ P ∈ A.filter (fun P => basePrime P = basePrime P₀), ((basePrime P : ℝ) ^ (2 : ℝ))⁻¹
                = ∑ _P ∈ A.filter (fun P => basePrime P = basePrime P₀), ((basePrime P₀ : ℝ) ^ (2 : ℝ))⁻¹ :=
                  Finset.sum_congr rfl fun P hP => by rw [(Finset.mem_filter.mp hP).2]
              _ = ((A.filter (fun P => basePrime P = basePrime P₀)).card : ℝ) * ((basePrime P₀ : ℝ) ^ (2 : ℝ))⁻¹ := by simp
              _ ≤ (Module.finrank ℚ F : ℝ) * ((basePrime P₀ : ℝ) ^ (2 : ℝ))⁻¹ :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
        _ = (Module.finrank ℚ F : ℝ) * ∑ p ∈ B, ((p : ℝ) ^ (2 : ℝ))⁻¹ := (Finset.mul_sum _ _ _).symm
        _ ≤ (Module.finrank ℚ F : ℝ) * S2 :=
            mul_le_mul_of_nonneg_left (Summable.sum_le_tsum B (fun _ _ => by positivity) hsum_sq)
              (Nat.cast_nonneg _)
    have hT2_le : ∑ P ∈ T2, (Ideal.absNorm P : ℝ) ^ (-s) ≤ (Module.finrank ℚ F : ℝ) * S2 := by
      calc ∑ P ∈ T2, (Ideal.absNorm P : ℝ) ^ (-s)
          ≤ ∑ P ∈ T2, ((basePrime P : ℝ) ^ (2 : ℝ))⁻¹ := by
            refine Finset.sum_le_sum fun P hP => ?_
            have hPT : P ∈ T := (Finset.mem_filter.mp hP).1
            have hnotpr : ¬ (Ideal.absNorm P).Prime := (Finset.mem_filter.mp hP).2
            obtain ⟨f, hf_pos, _, hp_pr, hPnorm⟩ := hbase_spec P hPT
            have hf2 : 2 ≤ f := by
              by_contra hlt
              have hf1 : f = 1 := by omega
              rw [hf1, pow_one] at hPnorm
              exact hnotpr (hPnorm ▸ hp_pr)
            have hp_ge1 : (1 : ℝ) ≤ (basePrime P : ℝ) := by exact_mod_cast hp_pr.one_lt.le
            have hP_ge : (basePrime P : ℝ) ^ (2 : ℝ) ≤ (Ideal.absNorm P : ℝ) ^ s := by
              rw [hPnorm, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
              exact Real.rpow_le_rpow_of_exponent_le hp_ge1 (by
                have hf2' : (2 : ℝ) ≤ (f : ℝ) := by exact_mod_cast hf2
                nlinarith)
            rw [Real.rpow_neg (Nat.cast_nonneg _)]
            exact inv_anti₀ (by positivity) hP_ge
        _ ≤ (Module.finrank ℚ F : ℝ) * S2 := hsum_base_sq T2 (Finset.filter_subset _ _)
    have hsq_term_le : ∑ P ∈ T, 2 * ((Ideal.absNorm P : ℝ) ^ (-s)) ^ 2 ≤
        2 * (Module.finrank ℚ F : ℝ) * S2 := by
      rw [← Finset.mul_sum]
      have h1 : ∑ P ∈ T, ((Ideal.absNorm P : ℝ) ^ (-s)) ^ 2 ≤
          ∑ P ∈ T, ((basePrime P : ℝ) ^ (2 : ℝ))⁻¹ := by
        refine Finset.sum_le_sum fun P hP => ?_
        obtain ⟨f, hf_pos, _, hp_pr, hPnorm⟩ := hbase_spec P hP
        have hPge : (basePrime P : ℝ) ≤ (Ideal.absNorm P : ℝ) := by
          rw [hPnorm]
          exact_mod_cast Nat.le_self_pow hf_pos.ne' (basePrime P)
        have hp_ge1 : (1 : ℝ) ≤ (basePrime P : ℝ) := by exact_mod_cast hp_pr.one_lt.le
        rw [← Real.rpow_natCast ((Ideal.absNorm P : ℝ) ^ (-s)) 2,
          ← Real.rpow_mul (Nat.cast_nonneg _), neg_mul, Real.rpow_neg (Nat.cast_nonneg _)]
        refine inv_anti₀ (by positivity) ?_
        calc (basePrime P : ℝ) ^ (2 : ℝ)
            ≤ (basePrime P : ℝ) ^ (s * (2 : ℕ)) :=
              Real.rpow_le_rpow_of_exponent_le hp_ge1 (by push_cast; linarith)
          _ ≤ (Ideal.absNorm P : ℝ) ^ (s * (2 : ℕ)) :=
              Real.rpow_le_rpow (by positivity) hPge (by positivity)
      calc (2 : ℝ) * ∑ P ∈ T, ((Ideal.absNorm P : ℝ) ^ (-s)) ^ 2
          ≤ 2 * ((Module.finrank ℚ F : ℝ) * S2) :=
            mul_le_mul_of_nonneg_left (h1.trans (hsum_base_sq T (Finset.Subset.refl _))) (by norm_num)
        _ = 2 * (Module.finrank ℚ F : ℝ) * S2 := by ring
    rw [hsum_ideals]
    rw [Finset.sum_add_distrib, hsplit] at hlog_le
    linarith
  have htend : Tendsto (fun N : ℕ => Real.log (∑ n ∈ Finset.range (N + 1),
      if n = 0 then (0 : ℝ) else (idealCount F n : ℝ) * (n : ℝ) ^ (-s)))
      atTop (𝓝 (Real.log (realZeta F s))) := by
    have h1 := hsum_z.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    exact (Real.continuousAt_log (realZeta_pos F hs).ne').tendsto.comp h1
  exact le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨1, hpartial⟩)

private lemma primeSum_asymp (F : Type*) [Field F] [NumberField F] :
    ∃ C : ℝ, ∀ᶠ s : ℝ in 𝓝[>] 1,
      |primeSum F s - Real.log (1 / (s - 1))| ≤ C := by
  obtain ⟨C₀, hC₀⟩ := log_realZeta_asymp F
  obtain ⟨C₁, hC₁⟩ := primeSum_le_log_realZeta F
  obtain ⟨C₂, hC₂⟩ := log_realZeta_le_primeSum F
  refine ⟨C₀ + |C₁| + |C₂|, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hC₀] with s hs h0
  have h1 := hC₁ s hs
  have h2 := hC₂ s hs
  rw [abs_le] at h0 ⊢
  constructor <;> linarith [le_abs_self C₁, neg_le_abs C₁, le_abs_self C₂, neg_le_abs C₂]

end RealZetaAnalysis

end MO115253H1Proof

theorem OMA.solution : OMA.R_mo_115253_R1.H1 := by
  intro K _ _ hK B
  classical
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) := Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
  have : IsAlgClosure ℚ (AlgebraicClosure K) := ⟨inferInstance, inferInstance⟩
  have : IsGalois ℚ (AlgebraicClosure K) := IsAlgClosure.isGalois ℚ (AlgebraicClosure K)
  let L := IntermediateField.normalClosure ℚ K (AlgebraicClosure K)
  have : FiniteDimensional ℚ L := inferInstance
  have : IsGalois ℚ L := IsGalois.normalClosure ℚ K (AlgebraicClosure K)
  have : NumberField L := {}
  have hd : 1 < Module.finrank ℚ K := hK
  have hm_pos : 0 < Module.finrank ℚ L := Module.finrank_pos
  have htower : Module.finrank ℚ K * Module.finrank K L = Module.finrank ℚ L :=
    Module.finrank_mul_finrank ℚ K L
  let d : ℕ := Module.finrank ℚ K
  let m : ℕ := Module.finrank ℚ L
  let α : ℝ := ((d - 1 : ℕ) : ℝ) / (m : ℝ)
  have hα_pos : 0 < α := by
    dsimp [α]
    have hd1 : 0 < d - 1 := by omega
    exact div_pos (Nat.cast_pos.mpr hd1) (Nat.cast_pos.mpr hm_pos)
  let D : ℕ := (NumberField.discr L).natAbs
  have hD_pos : 0 < D := Int.natAbs_pos.mpr (NumberField.discr_ne_zero L)
  let R : Finset ℕ := (Finset.range (D + 1)).filter Nat.Prime
  have hram_mem : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ NumberField.discr L → p ∈ R := by
    intro p hp hdvd
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hp⟩
    have hnat : p ∣ D := Int.natCast_dvd.mp hdvd
    exact Nat.lt_succ_of_le (Nat.le_of_dvd hD_pos hnat)
  have hpointwise : ∀ p : ℕ, p.Prime → p ∉ R →
      α * (MO115253H1Proof.idealCount L p : ℝ) -
        (MO115253H1Proof.idealCount K p : ℝ) + (MO115253H1Proof.idealCount ℚ p : ℝ) ≤
      (if MO115253H1Proof.idealCount K p = 0 then (1 : ℝ) else 0) := by
    intro p hp hpR
    have hunram : ¬ (p : ℤ) ∣ NumberField.discr L := fun h => hpR (hram_mem p hp h)
    have hrat : MO115253H1Proof.idealCount ℚ p = 1 := MO115253H1Proof.idealCount_rat_prime hp
    rw [hrat, Nat.cast_one]
    have hrel := MO115253H1Proof.idealCount_le_finrank_mul_idealCount K L hp
    rcases MO115253H1Proof.idealCount_galois_eq_zero_or_finrank L hp hunram with hL0 | hLm
    · rw [hL0, Nat.cast_zero, mul_zero, zero_sub]
      by_cases hK0 : MO115253H1Proof.idealCount K p = 0
      · simp [hK0]
      · simp only [hK0, ↓reduceIte]
        have hK1 : (1 : ℝ) ≤ (MO115253H1Proof.idealCount K p : ℝ) := by
          exact_mod_cast Nat.pos_of_ne_zero hK0
        linarith
    · rw [hLm]
      have hKd : d ≤ MO115253H1Proof.idealCount K p := by
        rw [hLm] at hrel
        have hLK_pos : 0 < Module.finrank K L := Module.finrank_pos
        have : d * Module.finrank K L ≤ Module.finrank K L * MO115253H1Proof.idealCount K p := by
          simpa [d, htower] using hrel
        rw [mul_comm (Module.finrank K L)] at this
        exact Nat.le_of_mul_le_mul_right this hLK_pos
      have hK0 : MO115253H1Proof.idealCount K p ≠ 0 := by omega
      simp only [hK0, ↓reduceIte]
      have hαm : α * (m : ℝ) = ((d - 1 : ℕ) : ℝ) := by
        dsimp [α]
        exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hm_pos.ne')
      have hKd' : (d : ℝ) ≤ (MO115253H1Proof.idealCount K p : ℝ) := by exact_mod_cast hKd
      have hd_cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        simpa using Nat.cast_sub (R := ℝ) (show 1 ≤ d by omega)
      change α * (m : ℝ) - (MO115253H1Proof.idealCount K p : ℝ) + 1 ≤ 0
      rw [hαm, hd_cast]
      linarith
  obtain ⟨CQ, hCQ⟩ := MO115253H1Proof.primeSum_asymp ℚ
  obtain ⟨CK, hCK⟩ := MO115253H1Proof.primeSum_asymp K
  obtain ⟨CL, hCL⟩ := MO115253H1Proof.primeSum_asymp L
  let C_ram : ℝ := (R.card : ℝ) * (α * (m : ℝ) + 1)
  let C_tot : ℝ := α * CL + CK + CQ + C_ram
  have htend_log : Tendsto (fun s : ℝ => α * Real.log (1 / (s - 1)) - C_tot) (𝓝[>] 1) atTop := by
    have h1 : Tendsto (fun s : ℝ => s - 1) (𝓝[>] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Continuous (fun s : ℝ => s - 1) := continuous_id.sub continuous_const
        simpa using (hc.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact sub_pos.mpr (Set.mem_Ioi.mp hs)
    have h2 : Tendsto (fun s : ℝ => 1 / (s - 1)) (𝓝[>] 1) atTop := by
      simpa only [Function.comp_def, one_div] using tendsto_inv_nhdsGT_zero.comp h1
    have h3 : Tendsto (fun s : ℝ => Real.log (1 / (s - 1))) (𝓝[>] 1) atTop :=
      Real.tendsto_log_atTop.comp h2
    exact (h3.const_mul_atTop hα_pos).atTop_add tendsto_const_nhds
  have hev_big := (tendsto_atTop.mp htend_log) (B + 1)
  have hev_all : ∀ᶠ s : ℝ in 𝓝[>] 1,
      1 < s ∧
      |MO115253H1Proof.primeSum ℚ s - Real.log (1 / (s - 1))| ≤ CQ ∧
      |MO115253H1Proof.primeSum K s - Real.log (1 / (s - 1))| ≤ CK ∧
      |MO115253H1Proof.primeSum L s - Real.log (1 / (s - 1))| ≤ CL ∧
      B + 1 ≤ α * Real.log (1 / (s - 1)) - C_tot := by
    filter_upwards [self_mem_nhdsWithin, hCQ, hCK, hCL, hev_big] with s hs h1 h2 h3 h4
    exact ⟨hs, h1, h2, h3, h4⟩
  obtain ⟨s, hs, hQ_bd, hK_bd, hL_bd, hbig⟩ := hev_all.exists
  let badTerm : ℕ → ℝ := fun p =>
    if p.Prime ∧ MO115253H1Proof.idealCount K p = 0 then (p : ℝ) ^ (-s) else 0
  have hsum_bad : Summable badTerm := by
    refine Summable.of_nonneg_of_le (fun p => by dsimp [badTerm]; split_ifs <;> positivity)
      (fun p => ?_) (Real.summable_nat_rpow_inv.mpr hs)
    dsimp [badTerm]
    split_ifs
    · rw [Real.rpow_neg (Nat.cast_nonneg p)]
    · positivity
  have hsum_Q := MO115253H1Proof.summable_primeSum ℚ hs
  have hsum_K := MO115253H1Proof.summable_primeSum K hs
  have hsum_L := MO115253H1Proof.summable_primeSum L hs
  let combTerm : ℕ → ℝ := fun p =>
    α * (if p.Prime then (MO115253H1Proof.idealCount L p : ℝ) * (p : ℝ) ^ (-s) else 0) -
      (if p.Prime then (MO115253H1Proof.idealCount K p : ℝ) * (p : ℝ) ^ (-s) else 0) +
      (if p.Prime then (MO115253H1Proof.idealCount ℚ p : ℝ) * (p : ℝ) ^ (-s) else 0)
  have hsum_comb : Summable combTerm :=
    ((hsum_L.mul_left α).sub hsum_K).add hsum_Q
  let ramTerm : ℕ → ℝ := fun p => if p ∈ R then α * (m : ℝ) + 1 else 0
  have hsum_ram : Summable ramTerm :=
    summable_of_ne_finset_zero (s := R) fun p hp => if_neg hp
  have hcomb_le : ∀ p : ℕ, combTerm p ≤ badTerm p + ramTerm p := by
    intro p
    dsimp [combTerm, badTerm, ramTerm]
    by_cases hp : p.Prime
    · by_cases hpR : p ∈ R
      · simp only [hp, hpR, ↓reduceIte, true_and]
        have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
        have hps_le1 : (p : ℝ) ^ (-s) ≤ 1 := by
          rw [Real.rpow_neg (by linarith)]
          exact inv_le_one_of_one_le₀ (Real.one_le_rpow hp1 (by linarith))
        have hL_le : (MO115253H1Proof.idealCount L p : ℝ) ≤ (m : ℝ) := by
          exact_mod_cast MO115253H1Proof.idealCount_prime_le_finrank L hp
        have hQ_eq : (MO115253H1Proof.idealCount ℚ p : ℝ) = 1 := by
          exact_mod_cast MO115253H1Proof.idealCount_rat_prime hp
        have hbad_nn : 0 ≤ if MO115253H1Proof.idealCount K p = 0 then (p : ℝ) ^ (-s) else 0 := by
          split_ifs <;> positivity
        have hK_nn : 0 ≤ (MO115253H1Proof.idealCount K p : ℝ) * (p : ℝ) ^ (-s) := by positivity
        rw [hQ_eq, one_mul]
        have h1 : α * ((MO115253H1Proof.idealCount L p : ℝ) * (p : ℝ) ^ (-s)) ≤ α * (m : ℝ) := by
          calc α * ((MO115253H1Proof.idealCount L p : ℝ) * (p : ℝ) ^ (-s))
              ≤ α * ((m : ℝ) * 1) := by gcongr
            _ = α * (m : ℝ) := by ring
        linarith
      · simp only [hp, hpR, ↓reduceIte, true_and, add_zero]
        have hpw := hpointwise p hp hpR
        have hmul := mul_le_mul_of_nonneg_right hpw (Real.rpow_nonneg (Nat.cast_nonneg p) (-s))
        have hrhs : (if MO115253H1Proof.idealCount K p = 0 then (1 : ℝ) else 0) * (p : ℝ) ^ (-s) =
            (if MO115253H1Proof.idealCount K p = 0 then (p : ℝ) ^ (-s) else 0) := by
          split_ifs <;> simp
        rw [hrhs] at hmul
        linarith
    · simp only [hp, false_and, ↓reduceIte, mul_zero, sub_self, add_zero]
      split_ifs <;> positivity
  have htsum_le : ∑' p, combTerm p ≤ (∑' p, badTerm p) + ∑' p, ramTerm p := by
    rw [← Summable.tsum_add hsum_bad hsum_ram]
    exact Summable.tsum_le_tsum hcomb_le hsum_comb (hsum_bad.add hsum_ram)
  have htsum_comb_eq : ∑' p, combTerm p =
      α * MO115253H1Proof.primeSum L s - MO115253H1Proof.primeSum K s + MO115253H1Proof.primeSum ℚ s := by
    unfold combTerm MO115253H1Proof.primeSum
    rw [Summable.tsum_add ((hsum_L.mul_left α).sub hsum_K) hsum_Q,
      Summable.tsum_sub (hsum_L.mul_left α) hsum_K, tsum_mul_left]
  have htsum_ram_eq : ∑' p, ramTerm p = C_ram := by
    rw [tsum_eq_sum (s := R) (fun p hp => if_neg hp)]
    simp [C_ram]
    ring
  have hbad_gt_B : B < ∑' p, badTerm p := by
    rw [abs_le] at hQ_bd hK_bd hL_bd
    rw [htsum_comb_eq, htsum_ram_eq] at htsum_le
    have hL' : α * (Real.log (1 / (s - 1)) - CL) ≤ α * MO115253H1Proof.primeSum L s :=
      mul_le_mul_of_nonneg_left (by linarith) hα_pos.le
    dsimp [C_tot] at hbig
    linarith
  have htend_bad := hsum_bad.hasSum.tendsto_sum_nat
  obtain ⟨N, hN⟩ := (tendsto_order.mp htend_bad).1 B hbad_gt_B |>.exists
  let S : Finset ℕ := (Finset.range N).filter fun q =>
    q.Prime ∧ MO115253H1Proof.idealCount K q = 0
  refine ⟨S, ?_, ?_⟩
  · intro q hq
    obtain ⟨hq_pr, hq_zero⟩ := (Finset.mem_filter.mp hq).2
    exact ⟨hq_pr, MO115253H1Proof.no_norm_of_idealCount_eq_zero hq_pr hq_zero⟩
  · calc B < ∑ q ∈ Finset.range N, badTerm q := hN
      _ = ∑ q ∈ S, (q : ℝ) ^ (-s) := by
          dsimp [badTerm, S]
          rw [Finset.sum_filter]
      _ ≤ ∑ q ∈ S, (q : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun q hq => ?_
          have hq_pr : q.Prime := (Finset.mem_filter.mp hq).2.1
          have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pr.one_lt.le
          rw [Real.rpow_neg (by linarith)]
          refine inv_anti₀ (by linarith) ?_
          calc (q : ℝ) = (q : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ (q : ℝ) ^ s := Real.rpow_le_rpow_of_exponent_le hq1 hs.le
