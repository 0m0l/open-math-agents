import OMAStatements.S_mo_112484

open OMA.S_mo_112484
open scoped nonZeroDivisors

section core

variable {A B K : Type*} [CommRing A] [IsDomain A] [CommRing B] [IsDedekindDomain B]
  [Field K] [Algebra A B] [Algebra B K] [Algebra A K] [IsScalarTower A B K]
  [IsFractionRing B K] [IsFractionRing A K]

lemma key_mem (c : Ideal B) (hcA : ∀ x ∈ c, ∃ a : A, algebraMap A B a = x)
    (J : Ideal B) (hJ : J ≠ ⊥)
    (hle : J ≤ Ideal.map (algebraMap A B) (J.comap (algebraMap A B))) (t : B) (ht : t ∈ c) :
    algebraMap B K t ∈ ((J.comap (algebraMap A B) : Ideal A) : FractionalIdeal A⁰ K) *
      ((J.comap (algebraMap A B) : Ideal A) : FractionalIdeal A⁰ K)⁻¹ := by
  have hJ0 : ((J : Ideal B) : FractionalIdeal B⁰ K) ≠ 0 := by
    simpa using hJ
  have hI0 : ((J.comap (algebraMap A B) : Ideal A) : FractionalIdeal A⁰ K) ≠ 0 := by
    intro h
    have h2 : J.comap (algebraMap A B) = ⊥ := by simpa using h
    rw [h2, Ideal.map_bot] at hle
    exact hJ (le_bot_iff.mp hle)
  have h1 : ((J : Ideal B) : FractionalIdeal B⁰ K) * ((J : Ideal B) : FractionalIdeal B⁰ K)⁻¹ = 1 :=
    mul_inv_cancel₀ hJ0
  have h1' : (1 : K) ∈ (((J : Ideal B) : FractionalIdeal B⁰ K) *
      ((J : Ideal B) : FractionalIdeal B⁰ K)⁻¹ : FractionalIdeal B⁰ K) := by
    rw [h1]; exact (FractionalIdeal.mem_one_iff B⁰).2 ⟨1, by simp⟩
  rw [← FractionalIdeal.mem_coe, FractionalIdeal.coe_mul] at h1'
  set I : FractionalIdeal A⁰ K := ((J.comap (algebraMap A B) : Ideal A) : FractionalIdeal A⁰ K)
    with hI
  have hmem : ∀ (j : B), j ∈ Ideal.map (algebraMap A B) (J.comap (algebraMap A B)) →
      ∀ z ∈ ((J : Ideal B) : FractionalIdeal B⁰ K)⁻¹, ∀ t ∈ c,
        algebraMap B K t * (algebraMap B K j * z) ∈ I * I⁻¹ := by
    intro j hj
    induction hj using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      intro z hz t ht
      have e : algebraMap B K t * (algebraMap B K (algebraMap A B i) * z) =
          algebraMap A K i * (algebraMap B K t * z) := by
        rw [← IsScalarTower.algebraMap_apply]; ring
      rw [e]
      refine FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_coeIdeal_of_mem A⁰ hi) ?_
      rw [FractionalIdeal.mem_inv_iff hI0]
      intro y hy
      obtain ⟨i', hi', rfl⟩ := (FractionalIdeal.mem_coeIdeal A⁰).1 hy
      have hi'J : algebraMap B K (algebraMap A B i') ∈ ((J : Ideal B) : FractionalIdeal B⁰ K) :=
        FractionalIdeal.mem_coeIdeal_of_mem B⁰ hi'
      have := (FractionalIdeal.mem_inv_iff hJ0).1 hz _ hi'J
      obtain ⟨b, hb⟩ := (FractionalIdeal.mem_one_iff B⁰).1 this
      obtain ⟨a, ha⟩ := hcA (t * b) (c.mul_mem_right b ht)
      refine (FractionalIdeal.mem_one_iff A⁰).2 ⟨a, ?_⟩
      rw [IsScalarTower.algebraMap_apply A B K, ha, map_mul, hb, ← IsScalarTower.algebraMap_apply]
      ring
    | zero =>
      intro z hz t ht
      rw [map_zero, zero_mul, mul_zero]
      exact Submodule.zero_mem (I * I⁻¹ : FractionalIdeal A⁰ K).coeToSubmodule
    | add x y _ _ hx hy =>
      intro z hz t ht
      rw [map_add, add_mul, mul_add]
      exact Submodule.add_mem (I * I⁻¹ : FractionalIdeal A⁰ K).coeToSubmodule
        (hx z hz t ht) (hy z hz t ht)
    | smul b x _ hx =>
      intro z hz t ht
      have := hx z hz (t * b) (c.mul_mem_right b ht)
      rw [smul_eq_mul, map_mul]
      rw [map_mul] at this
      have e : algebraMap B K t * (algebraMap B K b * algebraMap B K x * z) =
          algebraMap B K t * algebraMap B K b * (algebraMap B K x * z) := by ring
      rw [e]; exact this
  have := Submodule.mul_induction_on (C := fun w => ∀ t ∈ c, algebraMap B K t * w ∈ I * I⁻¹) h1'
    (fun m hm n hn t ht => by
      obtain ⟨j, hj, rfl⟩ := (FractionalIdeal.mem_coeIdeal B⁰).1 hm
      exact hmem j (hle hj) n hn t ht)
    (fun x y hx hy t ht => by
      rw [mul_add]
      exact Submodule.add_mem (I * I⁻¹ : FractionalIdeal A⁰ K).coeToSubmodule (hx t ht) (hy t ht))
  simpa using this t ht

omit [IsDomain A] [IsDedekindDomain B] in
lemma le_map_comap (c : Ideal B) (hcA : ∀ x ∈ c, ∃ a : A, algebraMap A B a = x)
    (J : Ideal B) (hJc : J ⊔ c = ⊤) :
    J ≤ Ideal.map (algebraMap A B) (J.comap (algebraMap A B)) := by
  intro j hj
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1 ((Ideal.eq_top_iff_one _).1 hJc)
  obtain ⟨a, ha⟩ := hcA y hy
  have hxa : x = algebraMap A B (1 - a) := by
    rw [map_sub, map_one, ha]; rw [← hxy]; ring
  have hmem : algebraMap A B (1 - a) ∈ Ideal.map (algebraMap A B) (J.comap (algebraMap A B)) := by
    refine Ideal.mem_map_of_mem _ ?_
    rw [Ideal.mem_comap, ← hxa]; exact hx
  have hjy : j * y ∈ c := c.mul_mem_left j hy
  obtain ⟨a', ha'⟩ := hcA (j * y) hjy
  have hj' : algebraMap A B a' ∈ Ideal.map (algebraMap A B) (J.comap (algebraMap A B)) := by
    refine Ideal.mem_map_of_mem _ ?_
    rw [Ideal.mem_comap, ha']; exact J.mul_mem_right y hj
  have : j = j * algebraMap A B (1 - a) + algebraMap A B a' := by
    rw [ha', ← hxa]; calc j = j * (x + y) := by rw [hxy]; ring
      _ = _ := by ring
  rw [this]
  exact add_mem (Ideal.mul_mem_left _ _ hmem) hj'

lemma isUnit_comap (c : Ideal B) (hcA : ∀ x ∈ c, ∃ a : A, algebraMap A B a = x)
    (J : Ideal B) (hJ : J ≠ ⊥) (hJc : J ⊔ c = ⊤) :
    IsUnit ((J.comap (algebraMap A B) : Ideal A) : FractionalIdeal A⁰ K) := by
  have hle := le_map_comap c hcA J hJc
  have hI0 : ((J.comap (algebraMap A B) : Ideal A) : FractionalIdeal A⁰ K) ≠ 0 := by
    intro h
    have h2 : J.comap (algebraMap A B) = ⊥ := by simpa using h
    rw [h2, Ideal.map_bot] at hle
    exact hJ (le_bot_iff.mp hle)
  set I : FractionalIdeal A⁰ K := ((J.comap (algebraMap A B) : Ideal A) : FractionalIdeal A⁰ K)
    with hI
  rw [← FractionalIdeal.mul_inv_cancel_iff_isUnit K]
  refine le_antisymm FractionalIdeal.mul_one_div_le_one ?_
  have h1 : (1 : K) ∈ I * I⁻¹ := by
    obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1 ((Ideal.eq_top_iff_one _).1 hJc)
    obtain ⟨a, ha⟩ := hcA y hy
    have hxa : x = algebraMap A B (1 - a) := by
      rw [map_sub, map_one, ha]; rw [← hxy]; ring
    have e : (1 : K) = algebraMap A K (1 - a) * 1 + algebraMap B K y := by
      rw [← ha, ← IsScalarTower.algebraMap_apply, map_sub, map_one]; ring
    rw [e]
    refine Submodule.add_mem (I * I⁻¹ : FractionalIdeal A⁰ K).coeToSubmodule ?_
      (key_mem c hcA J hJ hle y hy)
    refine FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_coeIdeal_of_mem A⁰ ?_) ?_
    · rw [Ideal.mem_comap, ← hxa]; exact hx
    · rw [FractionalIdeal.mem_inv_iff hI0]
      intro w hw
      rw [one_mul]
      exact (FractionalIdeal.coeIdeal_le_one hw)
  intro x hx
  obtain ⟨a, rfl⟩ := (FractionalIdeal.mem_one_iff A⁰).1 hx
  have : algebraMap A K a = a • (1 : K) := Algebra.algebraMap_eq_smul_one a
  rw [this]
  exact Submodule.smul_mem (I * I⁻¹ : FractionalIdeal A⁰ K).coeToSubmodule a h1

end core


section cop

variable {B : Type*} [CommRing B] [IsDedekindDomain B]

lemma exists_coprime (c : Ideal B) (hc : c ≠ ⊥) (hc1 : c ≠ ⊤) (J : Ideal B) (hJ : J ≠ ⊥) :
    ∃ (a : B) (L : Ideal B), a ∈ J ∧ a ≠ 0 ∧ Ideal.span {a} = J * L ∧ L ⊔ c = ⊤ := by
  classical
  set S : Finset (Ideal B) := (UniqueFactorizationMonoid.normalizedFactors c).toFinset with hS
  have hmemS : ∀ P, P ∈ S ↔ P.IsPrime ∧ c ≤ P := by
    intro P
    rw [hS, Multiset.mem_toFinset]
    exact Ideal.mem_normalizedFactors_iff hc
  have hPne : ∀ P ∈ S, P ≠ ⊥ := by
    intro P hP h
    have := ((hmemS P).1 hP).2
    rw [h] at this
    exact hc (le_bot_iff.mp this)
  have hPprime : ∀ P ∈ S, Prime P := fun P hP =>
    Ideal.prime_of_isPrime (hPne P hP) ((hmemS P).1 hP).1
  -- an element of J not in J * P
  have hx : ∀ P : Ideal B, ∃ x : B, P ∈ S → (x ∈ J ∧ x ∉ J * P) := by
    intro P
    by_cases hP : P ∈ S
    · by_cases hJP : J ≤ J * P
      · exfalso
        have heq : J * P = J := le_antisymm Ideal.mul_le_left hJP
        have : J * P = J * ⊤ := by rw [heq, Ideal.mul_top]
        have hPtop : P = ⊤ := mul_left_cancel₀ hJ this
        exact ((hmemS P).1 hP).1.ne_top hPtop
      · obtain ⟨y, hyJ, hyn⟩ := SetLike.not_le_iff_exists.1 hJP
        exact ⟨y, fun _ => ⟨hyJ, hyn⟩⟩
    · exact ⟨0, fun h => absurd h hP⟩
  choose x hxJ using hx
  -- CRT idempotent-like elements
  have he : ∀ P : Ideal B, ∃ e : B, P ∈ S → (e - 1 ∈ P ∧ ∀ Q ∈ S, Q ≠ P → e ∈ Q) := by
    intro P
    by_cases hP : P ∈ S
    · obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := S) (fun P => P)
        (fun _ => 1) (fun i hi => hPprime i hi)
        (fun i hi j hj hij => hij) (fun i => if i.1 = P then (1 : B) else 0)
      refine ⟨y, fun _ => ⟨?_, ?_⟩⟩
      · have := hy P hP
        simpa using this
      · intro Q hQ hQP
        have := hy Q hQ
        simpa [hQP] using this
    · exact ⟨0, fun h => absurd h hP⟩
  choose e heP using he
  set a : B := ∑ P ∈ S, x P * e P with ha
  have haJ : a ∈ J := Ideal.sum_mem _ (fun P hP => J.mul_mem_right _ (hxJ P hP).1)
  have haQ : ∀ Q ∈ S, a ∉ J * Q := by
    intro Q hQ hmem
    have hdiff : a - x Q ∈ J * Q := by
      have h1 : a = x Q * e Q + ∑ P ∈ S.erase Q, x P * e P := by
        rw [ha, ← Finset.add_sum_erase S _ hQ]
      have h2 : a - x Q = x Q * (e Q - 1) + ∑ P ∈ S.erase Q, x P * e P := by
        rw [h1]; ring
      rw [h2]
      refine add_mem (Ideal.mul_mem_mul (hxJ Q hQ).1 (heP Q hQ).1) (Ideal.sum_mem _ ?_)
      intro P hP
      have hPQ : P ≠ Q := Finset.ne_of_mem_erase hP
      exact Ideal.mul_mem_mul (hxJ P (Finset.mem_of_mem_erase hP)).1
        ((heP P (Finset.mem_of_mem_erase hP)).2 Q hQ hPQ.symm)
    have : x Q ∈ J * Q := by
      have := sub_mem hmem hdiff
      simpa using this
    exact (hxJ Q hQ).2 this
  obtain ⟨M0, hM0, hM0le⟩ := Ideal.exists_le_maximal c hc1
  have hSne : S.Nonempty := ⟨M0, (hmemS M0).2 ⟨hM0.isPrime, hM0le⟩⟩
  obtain ⟨Q0, hQ0⟩ := hSne
  have ha0 : a ≠ 0 := by
    intro h
    exact haQ Q0 hQ0 (by rw [h]; exact Submodule.zero_mem _)
  have hdvd : J ∣ Ideal.span {a} := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 haJ)
  obtain ⟨L, hL⟩ := hdvd
  refine ⟨a, L, haJ, ha0, hL, ?_⟩
  by_contra hne
  obtain ⟨M, hM, hLM⟩ := Ideal.exists_le_maximal _ hne
  have hcM : c ≤ M := le_trans le_sup_right hLM
  have hMS : M ∈ S := (hmemS M).2 ⟨hM.isPrime, hcM⟩
  apply haQ M hMS
  have : Ideal.span {a} ≤ J * M := by
    rw [hL]; exact Ideal.mul_mono_right (le_trans le_sup_left hLM)
  exact this (Ideal.mem_span_singleton_self a)

end cop


section cls

variable {B : Type*} [CommRing B] [IsDedekindDomain B]

lemma exists_class_rep (c : Ideal B) (hc : c ≠ ⊥) (g : ClassGroup B) :
    ∃ (L : Ideal B) (h : L ∈ (Ideal B)⁰), L ⊔ c = ⊤ ∧ ClassGroup.mk0 ⟨L, h⟩ = g := by
  by_cases hc1 : c = ⊤
  · obtain ⟨⟨L, hL⟩, rfl⟩ := ClassGroup.mk0_surjective g
    exact ⟨L, hL, by rw [hc1, sup_top_eq], rfl⟩
  · obtain ⟨⟨J, hJ⟩, hJg⟩ := ClassGroup.mk0_surjective g⁻¹
    have hJ0 : J ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.1 hJ
    obtain ⟨a, L, haJ, ha0, hL, hLc⟩ := exists_coprime c hc hc1 J hJ0
    have hL0 : L ≠ ⊥ := by
      rintro rfl
      rw [Ideal.mul_bot] at hL
      exact ha0 (by simpa using hL)
    have hLm : L ∈ (Ideal B)⁰ := mem_nonZeroDivisors_iff_ne_zero.2 hL0
    refine ⟨L, hLm, hLc, ?_⟩
    have h1 : ClassGroup.mk0 (⟨J, hJ⟩ * ⟨L, hLm⟩ : (Ideal B)⁰) = 1 := by
      have : (⟨J, hJ⟩ * ⟨L, hLm⟩ : (Ideal B)⁰) = ⟨J * L, Submonoid.mul_mem _ hJ hLm⟩ := rfl
      rw [this, ClassGroup.mk0_eq_one_iff]
      rw [← hL]
      exact ⟨⟨a, rfl⟩⟩
    rw [map_mul, hJg] at h1
    exact (inv_mul_eq_one.1 h1).symm

end cls

section asm

variable {A B : Type*} [CommRing A] [IsDomain A] [CommRing B] [IsDedekindDomain B]
  [Algebra A B] [Module.IsTorsionFree A B]

lemma isFractionRing_of_conductor (c : Ideal B) (hc : c ≠ ⊥)
    (hcA : ∀ x ∈ c, ∃ a : A, algebraMap A B a = x) :
    IsFractionRing A (FractionRing B) := by
  have hinj : Function.Injective (algebraMap A B) := FaithfulSMul.algebraMap_injective A B
  have hinjK : Function.Injective (algebraMap A (FractionRing B)) := by
    rw [IsScalarTower.algebraMap_eq A B (FractionRing B)]
    exact (IsFractionRing.injective B (FractionRing B)).comp hinj
  obtain ⟨x, hxc, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hc
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨y, hy⟩
    refine isUnit_iff_ne_zero.2 ?_
    intro h
    have : y = 0 := hinjK (by simpa using h)
    exact (mem_nonZeroDivisors_iff_ne_zero.1 hy) this
  · intro z
    obtain ⟨b1, b2, hb2, rfl⟩ := IsFractionRing.div_surjective (A := B) z
    obtain ⟨a1, ha1⟩ := hcA (x * b1) (c.mul_mem_right b1 hxc)
    obtain ⟨a2, ha2⟩ := hcA (x * b2) (c.mul_mem_right b2 hxc)
    have ha20 : a2 ≠ 0 := by
      rintro rfl
      rw [map_zero] at ha2
      exact (mul_ne_zero hx0 (mem_nonZeroDivisors_iff_ne_zero.1 hb2)) ha2.symm
    refine ⟨⟨a1, ⟨a2, mem_nonZeroDivisors_iff_ne_zero.2 ha20⟩⟩, ?_⟩
    simp only
    have hxK : algebraMap B (FractionRing B) x ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective B (FractionRing B))).2 hx0
    rw [IsScalarTower.algebraMap_apply A B (FractionRing B),
      IsScalarTower.algebraMap_apply A B (FractionRing B), ha1, ha2]
    have hb20 : algebraMap B (FractionRing B) b2 ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective B (FractionRing B))).2
        (mem_nonZeroDivisors_iff_ne_zero.1 hb2)
    simp only [map_mul]
    field_simp
  · intro a b h
    refine ⟨1, ?_⟩
    have : a = b := hinjK h
    rw [this]

lemma extendedHom_surjective (c : Ideal B) (hc : c ≠ ⊥)
    (hcA : ∀ x ∈ c, ∃ a : A, algebraMap A B a = x) :
    Function.Surjective (ClassGroup.extendedHom A B) := by
  have : IsFractionRing A (FractionRing B) := isFractionRing_of_conductor c hc hcA
  intro g
  obtain ⟨L, hL, hLc, rfl⟩ := exists_class_rep c hc g
  have hL0 : L ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.1 hL
  have hle := le_map_comap c hcA L hLc
  have hmap : Ideal.map (algebraMap A B) (L.comap (algebraMap A B)) = L :=
    le_antisymm (Ideal.map_comap_le) hle
  have hU := isUnit_comap (A := A) (K := FractionRing B) c hcA L hL0 hLc
  refine ⟨ClassGroup.mk (FractionRing B) hU.unit, ?_⟩
  rw [← ClassGroup.mk_canonicalEquiv (FractionRing B) (FractionRing A) hU.unit,
    ClassGroup.extendedHom_mk, ← ClassGroup.mk_mk0 (FractionRing B)]
  congr 1
  refine Units.ext ?_
  simp only [Units.coe_map, MonoidHom.coe_coe, IsUnit.unit_spec, FractionalIdeal.coe_mk0]
  rw [FractionalIdeal.canonicalEquiv_coeIdeal]
  have := FractionalIdeal.extendedHom_coeIdeal_eq_map (K := FractionRing A) (L := FractionRing B)
    (B := B) (L.comap (algebraMap A B))
  rw [hmap] at this
  exact this

end asm


section nf

open NumberField

lemma denom_adjoin {K : Type*} [Field K] [NumberField K] (θ : 𝓞 K)
    (h : IntermediateField.adjoin ℚ {(θ : K)} = ⊤) (w : K) :
    ∃ n : ℕ, 0 < n ∧ (n : K) * w ∈ Algebra.adjoin ℤ {(θ : K)} := by
  have hθ : IsAlgebraic ℚ (θ : K) := Algebra.IsAlgebraic.isAlgebraic _
  have hw : w ∈ Algebra.adjoin ℚ {(θ : K)} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hθ, h]
    exact Algebra.mem_top
  induction hw using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    refine ⟨1, one_pos, ?_⟩
    rw [hx, Nat.cast_one, one_mul]
    exact Algebra.subset_adjoin rfl
  | algebraMap q =>
    refine ⟨q.den, q.den_pos, ?_⟩
    have : (q.den : K) * algebraMap ℚ K q = ((q.num : ℤ) : K) := by
      rw [eq_ratCast, Rat.cast_def]
      have : (q.den : K) ≠ 0 := by exact_mod_cast q.den_nz
      field_simp
    rw [this]
    exact intCast_mem _ _
  | add x y _ _ hx hy =>
    obtain ⟨n, hn, hx⟩ := hx
    obtain ⟨m, hm, hy⟩ := hy
    refine ⟨n * m, Nat.mul_pos hn hm, ?_⟩
    have : ((n * m : ℕ) : K) * (x + y) = (m : K) * ((n : K) * x) + (n : K) * ((m : K) * y) := by
      push_cast; ring
    rw [this]
    refine add_mem (mul_mem (natCast_mem _ _) hx) (mul_mem (natCast_mem _ _) hy)
  | mul x y _ _ hx hy =>
    obtain ⟨n, hn, hx⟩ := hx
    obtain ⟨m, hm, hy⟩ := hy
    refine ⟨n * m, Nat.mul_pos hn hm, ?_⟩
    have : ((n * m : ℕ) : K) * (x * y) = ((n : K) * x) * ((m : K) * y) := by
      push_cast; ring
    rw [this]
    exact mul_mem hx hy

lemma exists_conductor {K : Type*} [Field K] [NumberField K] (θ : 𝓞 K)
    (h : IntermediateField.adjoin ℚ {(θ : K)} = ⊤) :
    ∃ c : Ideal (𝓞 K), c ≠ ⊥ ∧ ∀ x ∈ c, ∃ a : Algebra.adjoin ℤ {θ}, algebraMap _ (𝓞 K) a = x := by
  classical
  choose n hn using denom_adjoin θ h
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top (R := ℤ) (M := 𝓞 K))
  set d : ℕ := ∏ g ∈ s, n (g : K) with hd
  have hdpos : 0 < d := Finset.prod_pos (fun g _ => (hn (g : K)).1)
  -- d times any element of the ring of integers lies in `ℤ[θ]` (inside K)
  have hgen : ∀ g ∈ s, (d : K) * (g : K) ∈ Algebra.adjoin ℤ {(θ : K)} := by
    intro g hg
    have hdv : n (g : K) ∣ d := Finset.dvd_prod_of_mem _ hg
    obtain ⟨m, hm⟩ := hdv
    have : (d : K) * (g : K) = (m : K) * ((n (g : K) : K) * (g : K)) := by
      rw [hm]; push_cast; ring
    rw [this]
    exact mul_mem (natCast_mem _ _) (hn (g : K)).2
  have hall : ∀ b : 𝓞 K, (d : K) * (b : K) ∈ Algebra.adjoin ℤ {(θ : K)} := by
    intro b
    have hb : b ∈ Submodule.span ℤ (s : Set (𝓞 K)) := by rw [hs]; trivial
    induction hb using Submodule.span_induction with
    | mem x hx => exact hgen x hx
    | zero => simp
    | add x y _ _ hx hy =>
      push_cast; rw [mul_add]; exact add_mem hx hy
    | smul m x _ hx =>
      have h1 : ((m • x : 𝓞 K) : K) = m • (x : K) := by simp
      rw [h1, mul_smul_comm]
      exact Subalgebra.smul_mem _ hx m
  refine ⟨Ideal.span {((d : ℕ) : 𝓞 K)}, ?_, ?_⟩
  · intro hbot
    rw [Ideal.span_singleton_eq_bot] at hbot
    exact hdpos.ne' (by exact_mod_cast hbot)
  · intro x hx
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 hx
    have hmem : (((b * (d : 𝓞 K) : 𝓞 K)) : K) ∈ Algebra.adjoin ℤ {(θ : K)} := by
      have : (((b * (d : 𝓞 K) : 𝓞 K)) : K) = (d : K) * (b : K) := by
        push_cast; ring
      rw [this]; exact hall b
    set z : 𝓞 K := b * (d : 𝓞 K) with hz
    let f : 𝓞 K →ₐ[ℤ] K := IsScalarTower.toAlgHom ℤ (𝓞 K) K
    have hmap := Algebra.adjoin_image ℤ f {θ}
    rw [Set.image_singleton] at hmap
    have hz' : f z ∈ Algebra.adjoin ℤ {f θ} := hmem
    rw [hmap] at hz'
    obtain ⟨a, ha, hfa⟩ := Subalgebra.mem_map.1 hz'
    have haz : a = z := (IsFractionRing.injective (𝓞 K) K) hfa
    exact ⟨⟨a, ha⟩, haz⟩

end nf

theorem OMA.solution : type_of% @OMA.S_mo_112484.main := by
  intro K _ _ θ h
  obtain ⟨c, hc, hcA⟩ := exists_conductor θ h
  exact extendedHom_surjective c hc hcA
