import OMAStatements.S_mo_38179

open scoped Pointwise

namespace OMA.S_mo_38179_Proof

universe u


lemma dim_succ_cancel (d' : ℕ) (a : WithBot ℕ∞)
    (h : a + 1 = ((d' + 1 : ℕ) : WithBot ℕ∞)) : a = (d' : WithBot ℕ∞) := by
  have ha_bot : a ≠ ⊥ := by
    intro hbot
    rw [hbot] at h
    have : ((d' + 1 : ℕ) : WithBot ℕ∞) = ⊥ := by simpa using h.symm
    exact WithBot.coe_ne_bot this
  obtain ⟨b, rfl⟩ := WithBot.ne_bot_iff_exists.mp ha_bot
  have hco : b + 1 = ((d' + 1 : ℕ) : ℕ∞) := by
    apply WithBot.coe_injective
    rw [WithBot.coe_add, WithBot.coe_one, Nat.cast_add, Nat.cast_one]
    simpa using h
  have htop : b ≠ ⊤ := by
    intro htop
    rw [htop, top_add] at hco
    exact ENat.natCast_ne_top _ hco.symm
  obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp htop
  norm_num [Nat.cast_add, Nat.cast_one] at hco
  subst hco
  norm_num

lemma test_quot_dim {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    {x : R}
    (hn : ∀ p ∈ minimalPrimes R, x ∉ p) (hx : x ∈ IsLocalRing.maximalIdeal R) :
    ringKrullDim (R ⧸ Ideal.span {x}) + 1 = ringKrullDim R := by
  have hann : Module.annihilator R R = ⊥ := by
    rw [Module.annihilator_eq_bot]
    exact (faithfulSMul_iff_algebraMap_injective R R).mpr fun {a b} h => h
  have h := Module.supportDim_quotSMulTop_succ_eq_of_notMem_minimalPrimes_of_mem_maximalIdeal
    (M := R) (x := x) (by simpa [hann] using hn) hx
  rw [Module.supportDim_self_eq_ringKrullDim] at h
  have hq : ringKrullDim (R ⧸ x • (⊤ : Ideal R)) + 1 = ringKrullDim R := by
    have hsd : Module.supportDim R (R ⧸ x • (⊤ : Ideal R)) + 1 = ringKrullDim R := by
      change Module.supportDim R (R ⧸ x • (⊤ : Ideal R)) + 1 = ringKrullDim R
      exact h
    rwa [Module.supportDim_quotient_eq_ringKrullDim] at hsd
  have hspan : Ideal.span {x} = x • (⊤ : Ideal R) := by
    simp [← Submodule.ideal_span_singleton_smul]
  have e := Ideal.quotientEquivAlgOfEq R hspan.symm
  have he : ringKrullDim (R ⧸ x • (⊤ : Ideal R)) = ringKrullDim (R ⧸ Ideal.span {x}) :=
    ringKrullDim_eq_of_ringEquiv e.toRingEquiv
  rw [he] at hq
  exact hq

lemma exists_avoid_minimal (R : Type*) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (hpos : ringKrullDim R ≠ 0) :
    ∃ x ∈ IsLocalRing.maximalIdeal R, ∀ p ∈ minimalPrimes R, x ∉ p := by
  classical
  have hnot : ¬ ((IsLocalRing.maximalIdeal R : Set R) ⊆
      ⋃ p ∈ (minimalPrimes R : Set (Ideal R)), (p : Set R)) := by
    intro hsub
    have hp := (Ideal.subset_union_prime_finite (minimalPrimes.finite_of_isNoetherianRing R)
      (f := id) ⊤ ⊤ (by
        intro i hi _ _
        exact hi.isPrime)).mp hsub
    obtain ⟨p, hpmin, hMp⟩ := hp
    have hpM : p ≤ IsLocalRing.maximalIdeal R := IsLocalRing.le_maximalIdeal hpmin.isPrime.ne_top
    have hpeq : p = IsLocalRing.maximalIdeal R := le_antisymm hpM hMp
    haveI : p.IsPrime := hpmin.isPrime
    have hheight : (IsLocalRing.maximalIdeal R).height = 0 := by
      rw [← hpeq]
      exact Ideal.height_eq_zero_iff.mpr hpmin
    have hdim := (IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := R))
    have : ringKrullDim R = 0 := by
      rw [← hdim]
      simp [hheight]
    exact hpos this
  rw [Set.not_subset] at hnot
  obtain ⟨x, hxM, hxnot⟩ := hnot
  refine ⟨x, hxM, ?_⟩
  intro p hpmin hxp
  exact hxnot (Set.mem_iUnion₂.mpr ⟨p, hpmin, hxp⟩)

lemma exists_system_of_parameters {R : Type*} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] (d : ℕ) (hrdim : ringKrullDim R = (d : WithBot ℕ∞)) :
    ∃ x : Fin d → R, (∀ i, x i ∈ IsLocalRing.maximalIdeal R) ∧
      ringKrullDim (R ⧸ Ideal.span (Set.range x)) = 0 ∧
      IsArtinianRing (R ⧸ Ideal.span (Set.range x)) := by
  induction d generalizing R with
  | zero =>
    refine ⟨Fin.elim0, by intro i; exact i.elim0, ?_, ?_⟩
    · have hq : Ideal.span (Set.range (Fin.elim0 : Fin 0 → R)) = ⊥ := by simp
      rw [hq]
      have e := RingEquiv.quotientBot R
      have hd := ringKrullDim_eq_of_ringEquiv e
      rw [hd, hrdim]
      rfl
    · have hq : Ideal.span (Set.range (Fin.elim0 : Fin 0 → R)) = ⊥ := by simp
      rw [hq]
      have hd : ringKrullDim (R ⧸ (⊥ : Ideal R)) = 0 := by
        have e := RingEquiv.quotientBot R
        have hd := ringKrullDim_eq_of_ringEquiv e
        rw [hd, hrdim]
        rfl
      haveI : Ring.KrullDimLE 0 (R ⧸ (⊥ : Ideal R)) := (Ring.krullDimLE_iff).mpr (by simpa using le_of_eq hd)
      exact isArtinianRing_iff_krullDimLE_zero.mpr ‹_›
  | succ d' ih =>
    have hpos : ringKrullDim R ≠ 0 := by
      rw [hrdim]
      intro h0
      have h1 : ((d' + 1 : ℕ) : ℕ∞) = 0 := WithBot.coe_inj.mp h0
      norm_num at h1
    obtain ⟨x0, hx0M, hx0avoid⟩ := exists_avoid_minimal R hpos
    let I0 : Ideal R := Ideal.span {x0}
    have hI0leM : I0 ≤ IsLocalRing.maximalIdeal R := by
      rw [Ideal.span_singleton_le_iff_mem]
      exact hx0M
    have hMne : IsLocalRing.maximalIdeal R ≠ ⊤ :=
      (IsLocalRing.maximalIdeal.isMaximal R).ne_top
    have hI0ne : I0 ≠ ⊤ := by
      intro hI
      exact hMne (top_unique (hI ▸ hI0leM))
    haveI : Nontrivial (R ⧸ I0) := Ideal.Quotient.nontrivial_iff.mpr hI0ne
    haveI : IsLocalRing (R ⧸ I0) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk I0) Ideal.Quotient.mk_surjective
    have hquot := test_quot_dim hx0avoid hx0M
    have hquot_dim : ringKrullDim (R ⧸ I0) = (d' : WithBot ℕ∞) := by
      apply dim_succ_cancel d'
      rw [hquot, hrdim]
    obtain ⟨y, hyM, hyqdim, hyart⟩ := ih hquot_dim
    choose z hz using fun i : Fin d' => Ideal.Quotient.mk_surjective (y i)
    have hzM : ∀ i, z i ∈ IsLocalRing.maximalIdeal R := by
      intro i
      by_contra hzi
      have hunit : IsUnit (z i) := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hzi
        exact Classical.not_not.mp hzi
      have hyunit : IsUnit (y i) := by
        rw [← hz i]
        exact hunit.map (Ideal.Quotient.mk I0)
      have hmem := hyM i
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hmem
      exact hmem hyunit
    let x : Fin (d' + 1) → R := Fin.cons x0 z
    refine ⟨x, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · simpa [x] using hx0M
      · intro j
        simpa [x] using hzM j
    · have hmapq : Ideal.map (Ideal.Quotient.mk I0) (Ideal.span (Set.range x)) =
          Ideal.span (Set.range y) := by
        rw [Ideal.map_span]
        apply le_antisymm
        · rw [Ideal.span_le]
          rintro a ⟨r, hr, rfl⟩
          rcases hr with ⟨i, rfl⟩
          refine Fin.cases ?_ ?_ i
          · change Ideal.Quotient.mk I0 x0 ∈ (Ideal.span (Set.range y) : Set _)
            have h0 : Ideal.Quotient.mk I0 x0 = 0 := by
              rw [Ideal.Quotient.eq_zero_iff_mem]
              exact Ideal.mem_span_singleton_self x0
            rw [h0]
            exact Ideal.zero_mem _
          · intro j
            exact Ideal.subset_span ⟨j, by simpa [x] using (hz j).symm⟩
        · rw [Ideal.span_le]
          rintro a ⟨i, rfl⟩
          exact Ideal.subset_span ⟨z i, ⟨i.succ, by simp [x]⟩, hz i⟩
      have hle : I0 ≤ Ideal.span (Set.range x) := by
        rw [Ideal.span_singleton_le_iff_mem]
        exact Ideal.subset_span ⟨0, by simp [x]⟩
      have e : (R ⧸ I0) ⧸ Ideal.map (Ideal.Quotient.mk I0) (Ideal.span (Set.range x))
          ≃+* R ⧸ Ideal.span (Set.range x) :=
        DoubleQuot.quotQuotEquivQuotOfLE hle
      have hdim_eq := ringKrullDim_eq_of_ringEquiv e
      rw [hmapq, hyqdim] at hdim_eq
      exact hdim_eq.symm
    · have hmapq : Ideal.map (Ideal.Quotient.mk I0) (Ideal.span (Set.range x)) =
          Ideal.span (Set.range y) := by
        rw [Ideal.map_span]
        apply le_antisymm
        · rw [Ideal.span_le]
          rintro a ⟨r, hr, rfl⟩
          rcases hr with ⟨i, rfl⟩
          refine Fin.cases ?_ ?_ i
          · change Ideal.Quotient.mk I0 x0 ∈ (Ideal.span (Set.range y) : Set _)
            have h0 : Ideal.Quotient.mk I0 x0 = 0 := by
              rw [Ideal.Quotient.eq_zero_iff_mem]
              exact Ideal.mem_span_singleton_self x0
            rw [h0]
            exact Ideal.zero_mem _
          · intro j
            exact Ideal.subset_span ⟨j, by simpa [x] using (hz j).symm⟩
        · rw [Ideal.span_le]
          rintro a ⟨i, rfl⟩
          exact Ideal.subset_span ⟨z i, ⟨i.succ, by simp [x]⟩, hz i⟩
      have hle : I0 ≤ Ideal.span (Set.range x) := by
        rw [Ideal.span_singleton_le_iff_mem]
        exact Ideal.subset_span ⟨0, by simp [x]⟩
      have e : (R ⧸ I0) ⧸ Ideal.map (Ideal.Quotient.mk I0) (Ideal.span (Set.range x))
          ≃+* R ⧸ Ideal.span (Set.range x) :=
        DoubleQuot.quotQuotEquivQuotOfLE hle
      have hdim_eq := ringKrullDim_eq_of_ringEquiv e
      rw [hmapq, hyqdim] at hdim_eq
      have hdim : ringKrullDim (R ⧸ Ideal.span (Set.range x)) = 0 := hdim_eq.symm
      have hLE : Ring.KrullDimLE 0 (R ⧸ Ideal.span (Set.range x)) :=
        Ring.krullDimLE_iff.mpr (by rw [hdim]; rfl)
      exact isArtinianRing_iff_krullDimLE_zero.mpr hLE

lemma sym_exists_listFn {α : Type*} {k : ℕ} (s : Sym α k) :
    ∃ g : Fin k → α, (List.ofFn g : Multiset α) = s.toMultiset := by
  let l := s.toMultiset.toList
  have hl : l.length = k := by
    rw [Multiset.length_toList, Sym.card_coe]
  let g : Fin k → α := fun i => l.get (Fin.cast hl.symm i)
  refine ⟨g, ?_⟩
  have hofn : List.ofFn g = l := by
    apply List.ext_getElem
    · simp [g, hl]
    · intro i hi1 hi2
      simp [g]
  rw [← Multiset.coe_toList s.toMultiset]
  change (↑(List.ofFn g) : Multiset α) = ↑l
  rw [hofn]

lemma span_monomials {R : Type*} [CommRing R] {d : ℕ} (x : Fin d → R) (k : ℕ)
    (q : Ideal R) (hq : q = Ideal.span (Set.range x)) :
    Ideal.span (Set.range (fun s : Sym (Fin d) k => (s.toMultiset.map x).prod)) = q ^ k := by
  rw [hq]
  change Ideal.span (Set.range (fun s : Sym (Fin d) k => (s.toMultiset.map x).prod)) =
    Submodule.span R (Set.range x) ^ k
  rw [Submodule.span_pow]
  apply le_antisymm
  · rw [Ideal.span_le]
    intro a ha
    rcases ha with ⟨s, rfl⟩
    apply Submodule.subset_span
    rw [Set.mem_pow_iff_prod]
    obtain ⟨g, hg⟩ := sym_exists_listFn s
    refine ⟨fun i => x (g i), fun i => ⟨g i, rfl⟩, ?_⟩
    simp only
    rw [← hg]
    simp [Multiset.map_coe, List.map_ofFn, List.prod_ofFn]
  · rw [Ideal.span_le]
    intro a ha
    rw [Set.mem_pow_iff_prod] at ha
    obtain ⟨f, hf, rfl⟩ := ha
    choose g hg using fun i => hf i
    let m : Multiset (Fin d) := List.ofFn g
    have hmcard : m.card = k := by simp [m]
    let s : Sym (Fin d) k := Sym.mk m hmcard
    apply Submodule.subset_span
    refine ⟨s, ?_⟩
    simp only
    change (m.map x).prod = ∏ i, f i
    simp [m, hg, Multiset.map_coe, List.map_ofFn, List.prod_ofFn]

lemma length_le_card_mul_length_quot {R : Type u} [CommRing R] {I : Ideal R}
    {M : Type v} [AddCommGroup M] [Module R M]
    (hI : ∀ a ∈ I, ∀ m : M, a • m = 0)
    {ι : Type w} [Fintype ι] (m : ι → M)
    (hspan : Submodule.span R (Set.range m) = ⊤) :
    Module.length R M ≤ (Fintype.card ι : ℕ∞) * Module.length R (R ⧸ I) := by
  classical
  let ψ : M → (R ⧸ I) →ₗ[R] M := fun x =>
    Submodule.liftQ (I : Submodule R R) (LinearMap.toSpanSingleton R M x) (by
      intro a ha
      rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
      exact hI a ha x)
  let F : (ι → R ⧸ I) →ₗ[R] M :=
    ∑ i : ι, (ψ (m i)).comp (LinearMap.proj i)
  have hsurj : Function.Surjective F := by
    intro x
    have hx : x ∈ Submodule.span R (Set.range m) := hspan ▸ Submodule.mem_top
    rw [Submodule.mem_span_range_iff_exists_fun] at hx
    obtain ⟨c, hc⟩ := hx
    refine ⟨fun i => Submodule.Quotient.mk (c i), ?_⟩
    have hF : F (fun i => Submodule.Quotient.mk (c i)) = ∑ i, c i • m i := by
      dsimp [F]
      rw [LinearMap.sum_apply]
      apply Finset.sum_congr rfl
      intro i hi
      dsimp [ψ]
      change (Submodule.liftQ (I : Submodule R R) (LinearMap.toSpanSingleton R M (m i)) _)
        (Submodule.Quotient.mk (p := (I : Submodule R R)) (c i)) = c i • m i
      rw [Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply]
    rw [hF, hc]
  have hlen := Module.length_le_of_surjective F hsurj
  have hpi : Module.length R (ι → R ⧸ I) =
      (Fintype.card ι : ℕ∞) * Module.length R (R ⧸ I) := by
    rw [Module.length_pi_of_fintype]
    simp [Finset.sum_const, nsmul_eq_mul]
  rwa [hpi] at hlen

lemma ringKrullDim_quot_pow_eq_zero {R : Type u} [CommRing R]
    (q : Ideal R) (hqdim : ringKrullDim (R ⧸ q) = 0) (n : ℕ) (hn : 1 ≤ n) :
    ringKrullDim (R ⧸ q ^ n) = 0 := by
  have hzero : PrimeSpectrum.zeroLocus (R := R) ((q ^ n : Ideal R) : Set R) =
      PrimeSpectrum.zeroLocus (R := R) (q : Set R) := by
    simpa using (PrimeSpectrum.zeroLocus_pow (R := R) q (Nat.ne_of_gt hn))
  calc ringKrullDim (R ⧸ q ^ n)
      = Order.krullDim (PrimeSpectrum.zeroLocus (R := R) ((q ^ n : Ideal R) : Set R)) := by
        rw [ringKrullDim_quotient]
    _ = Order.krullDim (PrimeSpectrum.zeroLocus (R := R) (q : Set R)) := by rw [hzero]
    _ = ringKrullDim (R ⧸ q) := by rw [ringKrullDim_quotient]
    _ = 0 := hqdim

lemma finite_length_quot_pow {R : Type u} [CommRing R] [IsNoetherianRing R]
    (q : Ideal R) (hqdim : ringKrullDim (R ⧸ q) = 0) (n : ℕ) :
    Module.length R (R ⧸ q ^ n) ≠ ⊤ := by
  by_cases hn : n = 0
  · subst hn
    have htop : (q ^ 0 : Ideal R) = ⊤ := by simp
    rw [htop]
    have : Subsingleton (R ⧸ (⊤ : Ideal R)) := by infer_instance
    simp
  · have hdim : ringKrullDim (R ⧸ q ^ n) = 0 :=
      ringKrullDim_quot_pow_eq_zero q hqdim n (Nat.one_le_iff_ne_zero.mpr hn)
    have hLE : Ring.KrullDimLE 0 (R ⧸ q ^ n) :=
      Ring.krullDimLE_iff.mpr (by rw [hdim]; rfl)
    have : IsArtinianRing (R ⧸ q ^ n) :=
      isArtinianRing_iff_krullDimLE_zero.mpr hLE
    have : IsNoetherianRing (R ⧸ q ^ n) := inferInstance
    have hlen : Module.length (R ⧸ q ^ n) (R ⧸ q ^ n) = Module.length R (R ⧸ q ^ n) :=
      (Module.length_eq_of_surjective (S := R) (R := R ⧸ q ^ n) (M := R ⧸ q ^ n)
        Ideal.Quotient.mk_surjective).symm
    rw [← hlen]
    exact Module.length_ne_top

lemma exists_step_upper {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R]
    [IsNoetherianRing R] (d : ℕ) (hd : 1 ≤ d) (x : Fin d → R)
    (hx : ∀ i, x i ∈ IsLocalRing.maximalIdeal R)
    (q : Ideal R) (hq : q = Ideal.span (Set.range x))
    (hqdim : ringKrullDim (R ⧸ q) = 0) :
    ∃ C3 : ℝ, 0 < C3 ∧ ∀ n : ℕ, 1 ≤ n →
      (((Module.length R (R ⧸ q ^ n)).toNat : ℝ) -
        ((Module.length R (R ⧸ q ^ (n - 1))).toNat : ℝ)) ≤
        C3 * (n : ℝ) ^ (d - 1) := by
  classical
  have hqle : q ≤ IsLocalRing.maximalIdeal R := by
    rw [hq, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact hx i
  have hqne : q ≠ ⊤ := fun h => (IsLocalRing.maximalIdeal.isMaximal R).ne_top
    (top_unique (h ▸ hqle))
  have hq0_nontriv : Nontrivial (R ⧸ q) := Ideal.Quotient.nontrivial_iff.mpr hqne
  have hfin0 : Module.length R (R ⧸ q) ≠ ⊤ := by
    have h1 := finite_length_quot_pow q hqdim 1
    rw [pow_one] at h1
    exact h1
  have hℓpos_enat : 0 < Module.length R (R ⧸ q) := Module.length_pos
  let ℓ : ℕ := (Module.length R (R ⧸ q)).toNat
  have hℓpos : 0 < ℓ := by
    by_contra h0
    have hℓ0 : ℓ = 0 := Nat.eq_zero_of_not_pos h0
    have hzero : Module.length R (R ⧸ q) = 0 := by
      rw [← ENat.natCast_toNat hfin0]
      change ((ℓ : ℕ) : ℕ∞) = 0
      rw [hℓ0]
      rfl
    exact (ne_of_gt hℓpos_enat) hzero
  let C3 : ℝ := (ℓ : ℝ) * (d : ℝ) ^ (d - 1)
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hC3 : 0 < C3 := mul_pos (by exact_mod_cast hℓpos) (pow_pos hdpos _)
  refine ⟨C3, hC3, ?_⟩
  intro n hn
  -- map q^n -> q^(n-1)
  have hle : (q ^ n : Submodule R R) ≤ (q ^ (n - 1) : Submodule R R) :=
    Ideal.pow_le_pow_right (Nat.sub_le n 1)
  let g : (R ⧸ q ^ n) →ₗ[R] (R ⧸ q ^ (n - 1)) := Submodule.factor hle
  have hsplit := Module.length_eq_add_of_exact (LinearMap.ker g).subtype g
    (Submodule.subtype_injective _) (Submodule.factor_surjective hle) (LinearMap.exact_subtype_ker_map g)
  have hfin_n : Module.length R (R ⧸ q ^ n) ≠ ⊤ := finite_length_quot_pow q hqdim n
  have hfin_prev : Module.length R (R ⧸ q ^ (n - 1)) ≠ ⊤ :=
    finite_length_quot_pow q hqdim (n - 1)
  have hfin_ker : Module.length R (LinearMap.ker g) ≠ ⊤ := by
    intro htop
    rw [htop, top_add] at hsplit
    exact hfin_n hsplit
  have hnat_split : (Module.length R (R ⧸ q ^ n)).toNat =
      (Module.length R (LinearMap.ker g)).toNat +
        (Module.length R (R ⧸ q ^ (n - 1))).toNat := by
    rw [hsplit]
    exact ENat.toNat_add hfin_ker hfin_prev
  have hker : LinearMap.ker g = Submodule.map (Submodule.mkQ (q ^ n : Submodule R R))
      (q ^ (n - 1) : Submodule R R) := by
    dsimp [g, Submodule.factor]
    rw [Submodule.ker_mapQ]
    simp
  let mon : Sym (Fin d) (n - 1) → R := fun s => (s.toMultiset.map x).prod
  have hmon_span : Ideal.span (Set.range mon) = q ^ (n - 1) :=
    span_monomials x (n - 1) q hq
  let s0 : Sym (Fin d) (n - 1) → (R ⧸ q ^ n) :=
    fun s => Submodule.mkQ (q ^ n : Submodule R R) (mon s)
  have hs0_mem : ∀ s : Sym (Fin d) (n - 1), s0 s ∈ LinearMap.ker g := by
    intro s
    rw [hker]
    refine Submodule.mem_map.mpr ⟨mon s, ?_, rfl⟩
    rw [← hmon_span]
    exact Ideal.subset_span ⟨s, rfl⟩
  let m : Sym (Fin d) (n - 1) → (LinearMap.ker g) :=
    fun s => ⟨s0 s, hs0_mem s⟩
  have hspan_ker : Submodule.span R (Set.range m) = ⊤ := by
    apply (Submodule.span_range_subtype_eq_top_iff (LinearMap.ker g) hs0_mem).mpr
    rw [hker, ← hmon_span, Submodule.map_span]
    congr 1
    ext y
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨mon s, ⟨s, rfl⟩, rfl⟩
    · rintro ⟨r, ⟨s, rfl⟩, rfl⟩
      exact ⟨s, rfl⟩
  have hann : ∀ a ∈ q, ∀ y : LinearMap.ker g, a • y = 0 := by
    intro a ha y
    apply Subtype.ext
    change a • (y : R ⧸ q ^ n) = 0
    have hy : (y : R ⧸ q ^ n) ∈ Submodule.map (Submodule.mkQ (q ^ n : Submodule R R))
        (q ^ (n - 1) : Submodule R R) := by
      rw [← hker]
      exact y.2
    rw [Submodule.mem_map] at hy
    obtain ⟨r, hr, hreq⟩ := hy
    rw [← hreq]
    have hqpow : q ^ n = q * q ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn]
      rw [pow_succ']
    have har : a * r ∈ q ^ n := by
      rw [hqpow]
      exact Ideal.mul_mem_mul ha hr
    change a • (Submodule.Quotient.mk r) = 0
    rw [← Submodule.Quotient.mk_smul (p := (q ^ n : Submodule R R)) a r]
    rw [Submodule.Quotient.mk_eq_zero]
    exact har
  have hlen_enat := length_le_card_mul_length_quot hann m hspan_ker
  have hconv : Module.length R (R ⧸ q) = (ℓ : ℕ∞) := by
    change Module.length R (R ⧸ q) =
      (((Module.length R (R ⧸ q)).toNat : ℕ) : ℕ∞)
    exact (ENat.natCast_toNat hfin0).symm
  rw [hconv] at hlen_enat
  have hlen_nat : (Module.length R (LinearMap.ker g)).toNat ≤
      (Fintype.card (Sym (Fin d) (n - 1))) * ℓ := by
    exact ENat.toNat_le_of_le_natCast (n := (Fintype.card (Sym (Fin d) (n - 1))) * ℓ)
      (by simpa [Nat.cast_mul] using hlen_enat)
  have hcard : Fintype.card (Sym (Fin d) (n - 1)) =
      (n - 1 + d - 1).choose (d - 1) := by
    rw [Sym.card_sym_eq_choose]
    simp only [Fintype.card_fin]
    have h1 : d + (n - 1) - 1 = n - 1 + d - 1 := by omega
    rw [h1]
    have hsymm := Nat.choose_symm (n := n - 1 + d - 1) (k := d - 1) (by omega)
    rwa [show n - 1 + d - 1 - (d - 1) = n - 1 by omega] at hsymm
  rw [hcard] at hlen_nat
  have hchoose_le : (n - 1 + d - 1).choose (d - 1) ≤
      d ^ (d - 1) * n ^ (d - 1) := by
    calc (n - 1 + d - 1).choose (d - 1)
        ≤ (n - 1 + d - 1) ^ (d - 1) := Nat.choose_le_pow _ _
      _ ≤ (d * n) ^ (d - 1) := by
        apply Nat.pow_le_pow_left
        have hle1 : d - 1 ≤ (d - 1) * n := by
          rw [mul_comm]
          exact Nat.le_mul_of_pos_left (d - 1) (by omega)
        have hdn : d * n = n + (d - 1) * n := by
          conv_lhs => rw [← Nat.sub_add_cancel hd]
          rw [Nat.add_mul, one_mul, add_comm]
        have hadd := Nat.add_le_add (Nat.sub_le n 1) hle1
        omega
      _ = d ^ (d - 1) * n ^ (d - 1) := by rw [mul_pow]
  have hlen_nat2 : (Module.length R (LinearMap.ker g)).toNat ≤
      ℓ * (d ^ (d - 1) * n ^ (d - 1)) := by
    have hstep : (n - 1 + d - 1).choose (d - 1) * ℓ ≤
        ℓ * (d ^ (d - 1) * n ^ (d - 1)) := by
      rw [Nat.mul_comm ((n - 1 + d - 1).choose (d - 1)) ℓ]
      exact Nat.mul_le_mul_left ℓ hchoose_le
    exact hlen_nat.trans hstep
  have hdiff_real : ((Module.length R (R ⧸ q ^ n)).toNat : ℝ) -
      ((Module.length R (R ⧸ q ^ (n - 1))).toNat : ℝ) =
      ((Module.length R (LinearMap.ker g)).toNat : ℝ) := by
    have hcast : ((Module.length R (R ⧸ q ^ n)).toNat : ℝ) =
        ((Module.length R (LinearMap.ker g)).toNat : ℝ) +
          ((Module.length R (R ⧸ q ^ (n - 1))).toNat : ℝ) := by
      exact_mod_cast hnat_split
    linarith
  have hb_real : ((Module.length R (LinearMap.ker g)).toNat : ℝ) ≤
      (ℓ : ℝ) * ((d : ℝ) ^ (d - 1) * (n : ℝ) ^ (d - 1)) := by
    have hb : ((ℓ * (d ^ (d - 1) * n ^ (d - 1)) : ℕ) : ℝ) =
        (ℓ : ℝ) * ((d : ℝ) ^ (d - 1) * (n : ℝ) ^ (d - 1)) := by
      push_cast
      ring
    rw [← hb]
    exact_mod_cast hlen_nat2
  rw [hdiff_real]
  refine le_trans hb_real ?_
  dsimp only [C3]
  rw [mul_assoc]

lemma ideal_smul_top_eq {R : Type u} [CommRing R] (I : Ideal R) (n : ℕ) :
    I ^ n • (⊤ : Submodule R R) = (I ^ n : Ideal R) := by
  have h := Ideal.smul_top_eq_map (R := R) (S := R) (I := I ^ n)
  simpa using h

lemma ideal_smul_eq_mul {R : Type u} [CommRing R] (I J : Ideal R) :
    I • (J : Submodule R R) = ((I * J : Ideal R) : Submodule R R) :=
  Ideal.smul_eq_mul I J

lemma inf_submodule_eq {R : Type u} [CommRing R] (I J : Ideal R) :
    ((I ⊓ J : Ideal R) : Submodule R R) = (I : Submodule R R) ⊓ (J : Submodule R R) := rfl

lemma ar_ideal {R : Type u} [CommRing R] [IsNoetherianRing R] (I J : Ideal R) :
    ∃ k : ℕ, ∀ n ≥ k, I ^ n ⊓ J = I ^ (n - k) * (I ^ k ⊓ J) := by
  obtain ⟨k, hk⟩ := Ideal.exists_pow_inf_eq_pow_smul (I := I) (M := R) (N := (J : Submodule R R))
  refine ⟨k, fun n hn => ?_⟩
  have h := hk n hn
  rw [ideal_smul_top_eq, ideal_smul_top_eq] at h
  have h' : ((I ^ n ⊓ J : Ideal R) : Submodule R R) =
      ((I ^ (n - k) * (I ^ k ⊓ J) : Ideal R) : Submodule R R) := by
    rw [← ideal_smul_eq_mul (I ^ (n-k)) (I ^ k ⊓ J)]
    rw [show ((I ^ n ⊓ J : Ideal R) : Submodule R R) =
        ((I ^ n : Ideal R) : Submodule R R) ⊓ (J : Submodule R R) from rfl]
    exact h
  exact_mod_cast h'

lemma length_quot_le_length_ker_factor
    {R : Type u} [CommRing R] (x0 : R) (q : Ideal R) (c n : ℕ)
    (hcolon : ∀ r : R, x0 * r ∈ q ^ n → r ∈ q ^ (n - c)) :
    let A : Ideal R := q ^ n + Ideal.span {x0}
    let g : (R ⧸ q ^ n) →ₗ[R] (R ⧸ A) :=
      Submodule.factor (p := (q ^ n : Submodule R R)) (p' := (A : Submodule R R))
        (by
          change (q ^ n : Ideal R) ≤ A
          exact le_sup_left)
    Module.length R (R ⧸ q ^ (n - c)) ≤ Module.length R (LinearMap.ker g) := by
  intro A g
  let φ : R →ₗ[R] (R ⧸ q ^ n) :=
    (Submodule.mkQ (q ^ n : Submodule R R)).comp (LinearMap.toSpanSingleton R R x0)
  have hkerφ : LinearMap.ker φ ≤ (q ^ (n - c) : Submodule R R) := by
    intro r hr
    have hzero : φ r = 0 := LinearMap.mem_ker.mp hr
    change (Submodule.mkQ (q ^ n : Submodule R R)) (r • x0) = 0 at hzero
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hzero
    have hx : x0 * r ∈ q ^ n := by
      simpa [mul_comm] using hzero
    exact hcolon r hx
  have hrange_le : LinearMap.range φ ≤ LinearMap.ker g := by
    rintro y hy
    obtain ⟨r, rfl⟩ := LinearMap.mem_range.mp hy
    have hkerg : LinearMap.ker g = Submodule.map (Submodule.mkQ (q ^ n : Submodule R R))
        (A : Submodule R R) := by
      dsimp [g, Submodule.factor]
      rw [Submodule.ker_mapQ]
      simp
    rw [hkerg]
    refine Submodule.mem_map.mpr ⟨r • x0, ?_, rfl⟩
    change r * x0 ∈ A
    have hJ : r * x0 ∈ Ideal.span {x0} := by
      rw [Ideal.mem_span_singleton]
      exact ⟨r, mul_comm r x0⟩
    exact (show Ideal.span {x0} ≤ A from le_sup_right) hJ
  have h1 : Module.length R (R ⧸ q ^ (n - c)) ≤
      Module.length R (R ⧸ LinearMap.ker φ) :=
    Module.length_le_of_surjective (Submodule.factor hkerφ) (Submodule.factor_surjective hkerφ)
  have h2 : Module.length R (R ⧸ LinearMap.ker φ) =
      Module.length R (LinearMap.range φ) :=
    (LinearMap.quotKerEquivRange φ).length_eq
  have h3 : Module.length R (LinearMap.range φ) ≤ Module.length R (LinearMap.ker g) :=
    Module.length_le_of_injective (Submodule.inclusion hrange_le)
      (Submodule.inclusion_injective hrange_le)
  calc Module.length R (R ⧸ q ^ (n - c))
      ≤ Module.length R (R ⧸ LinearMap.ker φ) := h1
    _ = Module.length R (LinearMap.range φ) := h2
    _ ≤ Module.length R (LinearMap.ker g) := h3


lemma ar_colon {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (x0 : R) (hx0 : x0 ≠ 0) (q : Ideal R) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ n ≥ c, ∀ r : R, x0 * r ∈ q ^ n → r ∈ q ^ (n - c) := by
  obtain ⟨k, hk⟩ := ar_ideal q (Ideal.span {x0})
  let c : ℕ := max k 1
  refine ⟨c, le_max_right _ _, ?_⟩
  intro n hn r hr
  have hnk : k ≤ n := le_trans (le_max_left _ _) hn
  have hAR := hk n hnk
  have hmem : x0 * r ∈ q ^ n ⊓ Ideal.span {x0} := by
    constructor
    · exact hr
    · change x0 * r ∈ Ideal.span {x0}
      rw [Ideal.mem_span_singleton]
      exact ⟨r, rfl⟩
  rw [hAR] at hmem
  have hmem2 : x0 * r ∈ q ^ (n - k) * Ideal.span {x0} := by
    exact (Ideal.mul_mono_right (inf_le_right : q ^ k ⊓ Ideal.span {x0} ≤ Ideal.span {x0})) hmem
  rw [Ideal.mem_mul_span_singleton] at hmem2
  obtain ⟨z, hz, hzx⟩ := hmem2
  rw [mul_comm x0 r] at hzx
  have hzr : z = r := mul_right_cancel₀ hx0 hzx
  rw [hzr] at hz
  have hsub : n - c ≤ n - k := Nat.sub_le_sub_left (le_max_left k 1) n
  exact (Ideal.pow_le_pow_right hsub) hz


lemma finite_length_quot_of_dim_zero {R : Type u} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) (hI : ringKrullDim (R ⧸ I) = 0) :
    Module.length R (R ⧸ I) ≠ ⊤ := by
  have hLE : Ring.KrullDimLE 0 (R ⧸ I) :=
    Ring.krullDimLE_iff.mpr (by rw [hI]; rfl)
  have : IsArtinianRing (R ⧸ I) :=
    isArtinianRing_iff_krullDimLE_zero.mpr hLE
  have : IsNoetherianRing (R ⧸ I) := inferInstance
  have hlen : Module.length (R ⧸ I) (R ⧸ I) = Module.length R (R ⧸ I) :=
    (Module.length_eq_of_surjective (S := R) (R := R ⧸ I) (M := R ⧸ I)
      Ideal.Quotient.mk_surjective).symm
  rw [← hlen]
  exact Module.length_ne_top

lemma ringKrullDim_quot_eq_zero_of_pow_le_le {R : Type u} [CommRing R]
    (q A : Ideal R) (n : ℕ) (hn : 1 ≤ n)
    (h1 : q ^ n ≤ A) (h2 : A ≤ q) (hqdim : ringKrullDim (R ⧸ q) = 0) :
    ringKrullDim (R ⧸ A) = 0 := by
  have hzero_pow : PrimeSpectrum.zeroLocus (R := R) ((q ^ n : Ideal R) : Set R) =
      PrimeSpectrum.zeroLocus (R := R) (q : Set R) := by
    simpa using (PrimeSpectrum.zeroLocus_pow (R := R) q (Nat.ne_of_gt hn))
  have hzeroA : PrimeSpectrum.zeroLocus (R := R) (A : Set R) =
      PrimeSpectrum.zeroLocus (R := R) (q : Set R) := by
    apply Set.Subset.antisymm
    · intro P hP
      rw [PrimeSpectrum.mem_zeroLocus] at hP ⊢
      have hPpow : P ∈ PrimeSpectrum.zeroLocus (R := R) ((q ^ n : Ideal R) : Set R) := by
        rw [PrimeSpectrum.mem_zeroLocus]
        intro x hx
        exact hP (h1 hx)
      rw [hzero_pow] at hPpow
      exact (PrimeSpectrum.mem_zeroLocus P (q : Set R)).mp hPpow
    · intro P hP
      rw [PrimeSpectrum.mem_zeroLocus] at hP ⊢
      intro x hx
      exact hP (h2 hx)
  calc ringKrullDim (R ⧸ A)
      = Order.krullDim (PrimeSpectrum.zeroLocus (R := R) (A : Set R)) := by
        rw [ringKrullDim_quotient]
    _ = Order.krullDim (PrimeSpectrum.zeroLocus (R := R) (q : Set R)) := by rw [hzeroA]
    _ = ringKrullDim (R ⧸ q) := by rw [ringKrullDim_quotient]
    _ = 0 := hqdim

lemma ringKrullDim_quot_pow_eq_zero_aux {R : Type u} [CommRing R]
    (q : Ideal R) (hqdim : ringKrullDim (R ⧸ q) = 0) (n : ℕ) (hn : 1 ≤ n) :
    ringKrullDim (R ⧸ q ^ n) = 0 := by
  have hzero : PrimeSpectrum.zeroLocus (R := R) ((q ^ n : Ideal R) : Set R) =
      PrimeSpectrum.zeroLocus (R := R) (q : Set R) := by
    simpa using (PrimeSpectrum.zeroLocus_pow (R := R) q (Nat.ne_of_gt hn))
  calc ringKrullDim (R ⧸ q ^ n)
      = Order.krullDim (PrimeSpectrum.zeroLocus (R := R) ((q ^ n : Ideal R) : Set R)) := by
        rw [ringKrullDim_quotient]
    _ = Order.krullDim (PrimeSpectrum.zeroLocus (R := R) (q : Set R)) := by rw [hzero]
    _ = ringKrullDim (R ⧸ q) := by rw [ringKrullDim_quotient]
    _ = 0 := hqdim

lemma finite_length_quot_pow_aux {R : Type u} [CommRing R] [IsNoetherianRing R]
    (q : Ideal R) (hqdim : ringKrullDim (R ⧸ q) = 0) (n : ℕ) :
    Module.length R (R ⧸ q ^ n) ≠ ⊤ := by
  by_cases hn : n = 0
  · subst hn
    have htop : (q ^ 0 : Ideal R) = ⊤ := by simp
    rw [htop]
    have : Subsingleton (R ⧸ (⊤ : Ideal R)) := by infer_instance
    simp
  · have hdim := ringKrullDim_quot_pow_eq_zero_aux q hqdim n (Nat.one_le_iff_ne_zero.mpr hn)
    have hLE : Ring.KrullDimLE 0 (R ⧸ q ^ n) :=
      Ring.krullDimLE_iff.mpr (by rw [hdim]; rfl)
    have : IsArtinianRing (R ⧸ q ^ n) :=
      isArtinianRing_iff_krullDimLE_zero.mpr hLE
    have : IsNoetherianRing (R ⧸ q ^ n) := inferInstance
    have hlen : Module.length (R ⧸ q ^ n) (R ⧸ q ^ n) = Module.length R (R ⧸ q ^ n) :=
      (Module.length_eq_of_surjective (S := R) (R := R ⧸ q ^ n) (M := R ⧸ q ^ n)
        Ideal.Quotient.mk_surjective).symm
    rw [← hlen]
    exact Module.length_ne_top

lemma lower_step {R : Type u} [CommRing R] [IsNoetherianRing R]
    (x0 : R) (q : Ideal R) (c n : ℕ) (hn : c ≤ n) (hnpos : 1 ≤ n)
    (hqdim : ringKrullDim (R ⧸ q) = 0)
    (hJq : Ideal.span {x0} ≤ q)
    (hcolon : ∀ r : R, x0 * r ∈ q ^ n → r ∈ q ^ (n - c)) :
    (Module.length R (R ⧸ q ^ (n - c))).toNat +
      (Module.length R (R ⧸ (q ^ n + Ideal.span {x0}))).toNat ≤
    (Module.length R (R ⧸ q ^ n)).toNat := by
  let J : Ideal R := Ideal.span {x0}
  let A : Ideal R := q ^ n + J
  have hqpow_le : q ^ n ≤ q := by
    have hpow : q ^ n ≤ q ^ 1 := Ideal.pow_le_pow_right (I := q) (m := 1) (n := n) hnpos
    simpa using hpow
  have hAn_le_q : A ≤ q := sup_le hqpow_le hJq
  have hqpow_le_A : q ^ n ≤ A := le_sup_left
  have hdimA : ringKrullDim (R ⧸ A) = 0 :=
    ringKrullDim_quot_eq_zero_of_pow_le_le q A n hnpos hqpow_le_A hAn_le_q hqdim
  have hfin_n : Module.length R (R ⧸ q ^ n) ≠ ⊤ := finite_length_quot_pow_aux q hqdim n
  have hfin_prev : Module.length R (R ⧸ q ^ (n - c)) ≠ ⊤ :=
    finite_length_quot_pow_aux q hqdim (n - c)
  have hfin_A : Module.length R (R ⧸ A) ≠ ⊤ :=
    finite_length_quot_of_dim_zero A hdimA
  let g : (R ⧸ q ^ n) →ₗ[R] (R ⧸ A) :=
    Submodule.factor (p := (q ^ n : Submodule R R)) (p' := (A : Submodule R R))
      (by
        change (q ^ n : Ideal R) ≤ A
        exact le_sup_left)
  have hsplit := Module.length_eq_add_of_exact (LinearMap.ker g).subtype g
    (Submodule.subtype_injective _) (Submodule.factor_surjective _) (LinearMap.exact_subtype_ker_map g)
  have hfin_ker : Module.length R (LinearMap.ker g) ≠ ⊤ := by
    intro htop
    rw [htop, top_add] at hsplit
    exact hfin_n hsplit
  have hnat_split : (Module.length R (R ⧸ q ^ n)).toNat =
      (Module.length R (LinearMap.ker g)).toNat +
        (Module.length R (R ⧸ A)).toNat := by
    rw [hsplit]
    exact ENat.toNat_add hfin_ker hfin_A
  have hker_ge := length_quot_le_length_ker_factor x0 q c n hcolon
  change Module.length R (R ⧸ q ^ (n - c)) ≤ Module.length R (LinearMap.ker g) at hker_ge
  have hprev_ker : (Module.length R (R ⧸ q ^ (n - c))).toNat ≤
      (Module.length R (LinearMap.ker g)).toNat :=
    ENat.toNat_le_toNat hker_ge hfin_ker
  change (Module.length R (R ⧸ q ^ (n - c))).toNat +
      (Module.length R (R ⧸ A)).toNat ≤
      (Module.length R (R ⧸ q ^ n)).toNat
  calc (Module.length R (R ⧸ q ^ (n - c))).toNat +
        (Module.length R (R ⧸ A)).toNat
      ≤ (Module.length R (LinearMap.ker g)).toNat +
        (Module.length R (R ⧸ A)).toNat := by gcongr
    _ = (Module.length R (R ⧸ q ^ n)).toNat := hnat_split.symm

lemma exists_prime_over_span_dim {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R]
    [IsNoetherianRing R] (d : ℕ) (hd : 1 ≤ d)
    (hrdim : ringKrullDim R = (d : WithBot ℕ∞))
    (x0 : R) (hx0M : x0 ∈ IsLocalRing.maximalIdeal R) (hx0 : x0 ≠ 0) :
    ∃ P : Ideal R, P.IsPrime ∧ Ideal.span {x0} ≤ P ∧
      ringKrullDim (R ⧸ P) = ((d - 1 : ℕ) : WithBot ℕ∞) := by
  let J : Ideal R := Ideal.span {x0}
  have hJleM : J ≤ IsLocalRing.maximalIdeal R := by
    rw [Ideal.span_singleton_le_iff_mem]
    exact hx0M
  have hMne : IsLocalRing.maximalIdeal R ≠ ⊤ :=
    (IsLocalRing.maximalIdeal.isMaximal R).ne_top
  have hJne : J ≠ ⊤ := fun h => hMne (top_unique (h ▸ hJleM))
  haveI : Nontrivial (R ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJne
  haveI : IsLocalRing (R ⧸ J) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  have hx0nz : x0 ∈ nonZeroDivisors R := mem_nonZeroDivisors_of_ne_zero hx0
  have hquot1 := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
    (R := R) (x := x0) hx0nz hx0M
  have hdimJ : ringKrullDim (R ⧸ J) = ((d - 1 : ℕ) : WithBot ℕ∞) := by
    apply dim_succ_cancel (d - 1)
    have hd' : d - 1 + 1 = d := Nat.sub_add_cancel hd
    rw [hquot1, hrdim, hd']
  -- maximal ideal of A
  let A := R ⧸ J
  let mA := IsLocalRing.maximalIdeal A
  haveI : mA.IsPrime := (IsLocalRing.maximalIdeal.isMaximal A).isPrime
  haveI : mA.FiniteHeight := Ideal.finiteHeight_of_isNoetherianRing mA
  have hmheight : mA.height = ((d - 1 : ℕ) : ℕ∞) := by
    have h := (IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := A))
    rw [hdimJ] at h
    exact WithBot.coe_inj.mp h
  obtain ⟨l, hlast, hlen⟩ := Ideal.exists_ltSeries_length_eq_height mA
  have hlen_nat : l.length = d - 1 := by
    -- hlen : ↑l.length = mA.height
    rw [hmheight] at hlen
    exact_mod_cast hlen
  let p0 : Ideal A := l.head.asIdeal
  haveI : p0.IsPrime := l.head.2
  have hdimA : ringKrullDim A = ((d - 1 : ℕ) : WithBot ℕ∞) := hdimJ
  have hdim_p0 : ringKrullDim (A ⧸ p0) = ((d - 1 : ℕ) : WithBot ℕ∞) := by
    apply le_antisymm
    · calc ringKrullDim (A ⧸ p0) ≤ ringKrullDim A := ringKrullDim_quotient_le p0
        _ = ((d - 1 : ℕ) : WithBot ℕ∞) := hdimA
    · have hmem : ∀ i : Fin (l.length + 1), l i ∈ PrimeSpectrum.zeroLocus (R := A) (p0 : Set A) := by
        intro i
        rw [PrimeSpectrum.mem_zeroLocus]
        change l.head.asIdeal ≤ (l i).asIdeal
        exact l.monotone (Fin.zero_le i)
      let s : LTSeries ↑(PrimeSpectrum.zeroLocus (R := A) (p0 : Set A)) := {
        length := l.length
        toFun := fun i => ⟨l i, hmem i⟩
        step := fun i => l.strictMono (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
      }
      have hle := Order.LTSeries.length_le_krullDim s
      rw [hlen_nat] at hle
      rw [ringKrullDim_quotient]
      -- hle : ↑(d-1) ≤ Order.krullDim zeroLocus
      exact hle
  -- P = comap mk J p0
  let P : Ideal R := p0.comap (Ideal.Quotient.mk J)
  have hPprime : P.IsPrime := Ideal.comap_isPrime (Ideal.Quotient.mk J) p0
  have hJP : J ≤ P := by
    intro x hx
    change Ideal.Quotient.mk J x ∈ p0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact p0.zero_mem
  have hmapP : Ideal.map (Ideal.Quotient.mk J) P = p0 := by
    exact Ideal.map_comap_of_surjective (Ideal.Quotient.mk J)
      Ideal.Quotient.mk_surjective p0
  have e : (R ⧸ J) ⧸ Ideal.map (Ideal.Quotient.mk J) P ≃+* R ⧸ P :=
    DoubleQuot.quotQuotEquivQuotOfLE hJP
  have hdimRP : ringKrullDim (R ⧸ P) = ((d - 1 : ℕ) : WithBot ℕ∞) := by
    have he := ringKrullDim_eq_of_ringEquiv e
    -- he : ringKrullDim ((R/J)/map) = ringKrullDim (R/P)
    rw [hmapP, hdim_p0] at he
    exact he.symm
  refine ⟨P, hPprime, hJP, hdimRP⟩

lemma x0_ne_zero {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (d : ℕ) [NeZero d] (hd : 1 ≤ d) (hrdim : ringKrullDim R = (d : WithBot ℕ∞))
    (x : Fin d → R) (hx : ∀ i, x i ∈ IsLocalRing.maximalIdeal R)
    (q : Ideal R) (hq : q = Ideal.span (Set.range x))
    (hqdim : ringKrullDim (R ⧸ q) = 0) : x 0 ≠ 0 := by
  intro hzero
  classical
  let s : Finset R := (Finset.univ.erase (0 : Fin d)).image x
  have hq_eq : Ideal.span (s : Set R) = q := by
    rw [hq]
    apply le_antisymm
    · rw [Ideal.span_le]
      intro y hy
      rw [Finset.mem_coe, Finset.mem_image] at hy
      obtain ⟨i, hi, rfl⟩ := hy
      exact Ideal.subset_span ⟨i, rfl⟩
    · rw [Ideal.span_le]
      rintro y ⟨i, rfl⟩
      by_cases hi0 : i = 0
      · subst hi0
        rw [hzero]
        exact Ideal.zero_mem _
      · apply Ideal.subset_span
        rw [Finset.mem_coe, Finset.mem_image]
        exact ⟨i, by simp [hi0], rfl⟩
  have hs_jac : (s : Set R) ⊆ Ring.jacobson R := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
    intro y hy
    rw [Finset.mem_coe, Finset.mem_image] at hy
    obtain ⟨i, _, rfl⟩ := hy
    exact hx i
  have hineq := ringKrullDim_le_ringKrullDim_quotient_add_card s hs_jac
  rw [hq_eq, hqdim] at hineq
  have hcard : s.card ≤ d - 1 := by
    calc s.card ≤ (Finset.univ.erase (0 : Fin d)).card := Finset.card_image_le
      _ = d - 1 := by simp
  have hle : (d : WithBot ℕ∞) ≤ ((d - 1 : ℕ) : WithBot ℕ∞) := by
    calc (d : WithBot ℕ∞) = ringKrullDim R := hrdim.symm
      _ ≤ 0 + (s.card : WithBot ℕ∞) := hineq
      _ = (s.card : WithBot ℕ∞) := by simp
      _ ≤ ((d - 1 : ℕ) : WithBot ℕ∞) := by exact_mod_cast hcard
  have hlt : ((d - 1 : ℕ) : WithBot ℕ∞) < (d : WithBot ℕ∞) := by
    have hdpos : 0 < d := lt_of_lt_of_le Nat.zero_lt_one hd
    have hlt_nat : d - 1 < d := Nat.sub_lt hdpos Nat.one_pos
    exact_mod_cast hlt_nat
  exact not_le_of_gt hlt hle

lemma length_ring_eq_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B) :
    Module.length A A = Module.length B B := by
  letI : Algebra A B := e.toRingHom.toAlgebra
  have hlin : A ≃ₗ[A] B :=
    e.toAddEquiv.toLinearEquiv (by
      intro c x
      change e (c * x) = e c * e x
      exact map_mul e c x)
  have h1 : Module.length A A = Module.length A B := hlin.length_eq
  have h2 : Module.length A B = Module.length B B :=
    Module.length_eq_of_surjective (S := A) (R := B) (M := B) e.surjective
  exact h1.trans h2

lemma length_quot_comap_eq {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Surjective f) (J : Ideal S) :
    Module.length R (R ⧸ J.comap f) = Module.length S (S ⧸ J) := by
  let I : Ideal R := J.comap f
  let qhom : R ⧸ I →+* S ⧸ J := Ideal.quotientMap J f le_rfl
  have hqinj : Function.Injective qhom := Ideal.quotientMap_injective' le_rfl
  have hqsurj : Function.Surjective qhom := Ideal.quotientMap_surjective hf
  let e : (R ⧸ I) ≃+* (S ⧸ J) := RingEquiv.ofBijective qhom ⟨hqinj, hqsurj⟩
  calc Module.length R (R ⧸ I)
      = Module.length (R ⧸ I) (R ⧸ I) :=
        Module.length_eq_of_surjective (S := R) (R := R ⧸ I) (M := R ⧸ I)
          Ideal.Quotient.mk_surjective
    _ = Module.length (S ⧸ J) (S ⧸ J) := length_ring_eq_of_ringEquiv e
    _ = Module.length S (S ⧸ J) :=
        (Module.length_eq_of_surjective (S := S) (R := S ⧸ J) (M := S ⧸ J)
          Ideal.Quotient.mk_surjective).symm

lemma toNat_length_quot_ge_one {R : Type u} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) (hI : I ≠ ⊤) (hfin : Module.length R (R ⧸ I) ≠ ⊤) :
    1 ≤ (Module.length R (R ⧸ I)).toNat := by
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  have hpos : 0 < Module.length R (R ⧸ I) := Module.length_pos
  by_contra hle
  have h0 : (Module.length R (R ⧸ I)).toNat = 0 := by omega
  rw [ENat.toNat_eq_zero] at h0
  rcases h0 with h | h
  · exact (ne_of_gt hpos) h
  · exact hfin h

lemma real_pow_sub_pow_le (d n c : ℕ) (hnc : c ≤ n) :
    (n : ℝ) ^ d - ((n - c : ℕ) : ℝ) ^ d ≤
      (d : ℝ) * (c : ℝ) * (n : ℝ) ^ (d - 1) := by
  have h := abs_pow_sub_pow_le (n : ℝ) (((n - c : ℕ) : ℝ)) d
  have hdiff : (n : ℝ) - ((n - c : ℕ) : ℝ) = (c : ℝ) := by
    have : ((n - c : ℕ) : ℝ) + (c : ℝ) = (n : ℝ) := by
      exact_mod_cast (Nat.sub_add_cancel hnc)
    linarith
  have hmax : max |(n : ℝ)| |((n - c : ℕ) : ℝ)| = (n : ℝ) := by
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    exact max_eq_left (by exact_mod_cast Nat.sub_le n c)
  have hlepow : ((n - c : ℕ) : ℝ) ^ d ≤ (n : ℝ) ^ d := by
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast Nat.sub_le n c
  have habs : |(n : ℝ) ^ d - ((n - c : ℕ) : ℝ) ^ d| =
      (n : ℝ) ^ d - ((n - c : ℕ) : ℝ) ^ d := by
    exact abs_of_nonneg (sub_nonneg.mpr hlepow)
  rw [habs] at h
  rw [hdiff, hmax, abs_of_nonneg (by positivity : (0:ℝ) ≤ (c:ℝ))] at h
  calc (n : ℝ) ^ d - ((n - c : ℕ) : ℝ) ^ d
      ≤ (c : ℝ) * (d : ℝ) * (n : ℝ) ^ (d - 1) := h
    _ = (d : ℝ) * (c : ℝ) * (n : ℝ) ^ (d - 1) := by ring

set_option maxHeartbeats 1000000 in
lemma length_quot_pow_lower {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R]
    [IsNoetherianRing R] (d : ℕ) (hd : 1 ≤ d)
    (hrdim : ringKrullDim R = (d : WithBot ℕ∞))
    (x : Fin d → R) (hx : ∀ i, x i ∈ IsLocalRing.maximalIdeal R)
    (q : Ideal R) (hq : q = Ideal.span (Set.range x))
    (hqdim : ringKrullDim (R ⧸ q) = 0) :
    ∃ C1 : ℝ, 0 < C1 ∧ ∀ n : ℕ, 1 ≤ n →
      C1 * (n : ℝ) ^ d ≤
        ((Module.length R (R ⧸ q ^ n)).toNat : ℝ) := by
  haveI : NeZero d := ⟨by omega⟩
  induction d using Nat.strong_induction_on generalizing R q with
  | h d ih =>
    have hx0M : x 0 ∈ IsLocalRing.maximalIdeal R := hx 0
    have hx0_ne : x 0 ≠ 0 := x0_ne_zero d hd hrdim x hx q hq hqdim
    have hJq : Ideal.span {x 0} ≤ q := by
      rw [hq, Ideal.span_singleton_le_iff_mem]
      exact Ideal.subset_span ⟨0, rfl⟩
    have hqleM : q ≤ IsLocalRing.maximalIdeal R := by
      rw [hq, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact hx i
    obtain ⟨c, hcpos, hcolon⟩ := ar_colon (x 0) hx0_ne q
    have hcposR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hcpos
    have hqpow_le_q : ∀ m : ℕ, 1 ≤ m → q ^ m ≤ q := by
      intro m hm
      have hpow : q ^ m ≤ q ^ (1 : ℕ) := Ideal.pow_le_pow_right (I := q) (m := 1) (n := m) hm
      simpa using hpow
    have hLn_ge_one : ∀ n : ℕ, 1 ≤ n →
        1 ≤ (Module.length R (R ⧸ q ^ n)).toNat := by
      intro n hn
      have hpowle := hqpow_le_q n hn
      have hqne : q ≠ ⊤ := fun h => (IsLocalRing.maximalIdeal.isMaximal R).ne_top
        (top_unique (h ▸ hqleM))
      have hne : q ^ n ≠ ⊤ := fun h => hqne (top_unique (h ▸ hpowle))
      exact toNat_length_quot_ge_one (q ^ n) hne (finite_length_quot_pow_aux q hqdim n)
    rcases d with _ | d'
    · omega
    · rcases d' with _ | d''
      · -- d = 1
        have hstep_nat : ∀ n : ℕ, c ≤ n →
            (Module.length R (R ⧸ q ^ n)).toNat ≥
              (Module.length R (R ⧸ q ^ (n - c))).toNat + 1 := by
          intro n hcn
          have hnpos : 1 ≤ n := le_trans hcpos hcn
          have hlow := lower_step (x0 := x 0) (q := q) (c := c) (n := n) hcn hnpos
            hqdim hJq (hcolon n hcn)
          have hqpowle := hqpow_le_q n hnpos
          have hAq : q ^ n + Ideal.span {x 0} ≤ q := by
            exact sup_le hqpowle hJq
          have hqne : q ≠ ⊤ := fun h => (IsLocalRing.maximalIdeal.isMaximal R).ne_top
            (top_unique (h ▸ hqleM))
          have hneA : q ^ n + Ideal.span {x 0} ≠ ⊤ :=
            fun h => hqne (top_unique (h ▸ hAq))
          have hdimA : ringKrullDim (R ⧸ (q ^ n + Ideal.span {x 0})) = 0 :=
            ringKrullDim_quot_eq_zero_of_pow_le_le q (q ^ n + Ideal.span {x 0}) n hnpos
              le_sup_left hAq hqdim
          have hApos := toNat_length_quot_ge_one (q ^ n + Ideal.span {x 0}) hneA
            (finite_length_quot_of_dim_zero _ hdimA)
          omega
        have hfloor : ∀ n : ℕ, (Module.length R (R ⧸ q ^ n)).toNat ≥ n / c := by
          intro n
          induction n using Nat.strong_induction_on with
          | h n ihn =>
            by_cases hnc : n < c
            · rw [Nat.div_eq_of_lt hnc]
              exact Nat.zero_le _
            · have hcn : c ≤ n := Nat.le_of_not_gt hnc
              have hst := hstep_nat n hcn
              have ihp := ihn (n - c) (Nat.sub_lt (by omega) hcpos)
              have hdiv : n / c = (n - c) / c + 1 := Nat.div_eq_sub_div hcpos hcn
              rw [hdiv]
              omega
        refine ⟨(1 : ℝ) / (4 * (c : ℝ)), by positivity, ?_⟩
        intro n hn
        by_cases hnc : n < c
        · have hLn1 := hLn_ge_one n hn
          have hL1 : (1 : ℝ) ≤ ((Module.length R (R ⧸ q ^ n)).toNat : ℝ) := by
            exact_mod_cast hLn1
          have hnR : (n : ℝ) < (c : ℝ) := by exact_mod_cast hnc
          have hle : (n : ℝ) / (4 * (c : ℝ)) ≤ 1 := by
            rw [div_le_iff₀ (by positivity)]
            linarith [hcposR]
          rw [pow_one]
          have hleft : ((1 : ℝ) / (4 * (c : ℝ))) * (n : ℝ) = (n : ℝ) / (4 * (c : ℝ)) := by ring
          rw [hleft]
          exact le_trans hle hL1
        · have hcn : c ≤ n := Nat.le_of_not_gt hnc
          have hfl := hfloor n
          have hflR : ((n / c : ℕ) : ℝ) ≤ ((Module.length R (R ⧸ q ^ n)).toNat : ℝ) := by
            exact_mod_cast hfl
          have hfl_ge : (n : ℝ) / (4 * (c : ℝ)) ≤ ((n / c : ℕ) : ℝ) := by
            have hfloor_pos : 1 ≤ n / c := (Nat.le_div_iff_mul_le hcpos).mpr (by simpa using hcn)
            have hmodlt := Nat.mod_lt n hcpos
            have hdivmod := Nat.div_add_mod n c
            have hlt : n < (n / c + 1) * c := by
              have h : c * (n / c) + n % c = n := hdivmod
              nlinarith
            have hle_mul : (n / c + 1) * c ≤ 4 * c * (n / c) := by
              have h1 : n / c + 1 ≤ 4 * (n / c) := by omega
              calc (n / c + 1) * c ≤ (4 * (n / c)) * c := Nat.mul_le_mul_right c h1
                _ = 4 * c * (n / c) := by ring
            have hle_nat : n ≤ 4 * c * (n / c) := le_trans (Nat.le_of_lt hlt) hle_mul
            have hle_real : (n : ℝ) ≤ 4 * (c : ℝ) * ((n / c : ℕ) : ℝ) := by
              exact_mod_cast hle_nat
            rw [div_le_iff₀ (by positivity)]
            linarith
          rw [pow_one]
          have hleft : ((1 : ℝ) / (4 * (c : ℝ))) * (n : ℝ) = (n : ℝ) / (4 * (c : ℝ)) := by ring
          rw [hleft]
          exact le_trans hfl_ge hflR
      · -- d = d'' + 2
        have hd2 : 1 ≤ d'' + 2 := by omega
        obtain ⟨P, hPprime, hJleP, hdimRP⟩ :=
          exists_prime_over_span_dim (d'' + 2) hd2 hrdim (x 0) hx0M hx0_ne
        let S := R ⧸ P
        haveI : P.IsPrime := hPprime
        have hPne : P ≠ ⊤ := hPprime.ne_top
        have hPleM : P ≤ IsLocalRing.maximalIdeal R := IsLocalRing.le_maximalIdeal hPne
        haveI : Nontrivial S := Ideal.Quotient.nontrivial_iff.mpr hPne
        haveI : IsLocalRing S :=
          IsLocalRing.of_surjective' (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective
        haveI : IsDomain S := inferInstance
        let xtail : Fin (d'' + 1) → R := fun i => x i.succ
        let y : Fin (d'' + 1) → S := fun i => Ideal.Quotient.mk P (x i.succ)
        have hyM : ∀ i, y i ∈ IsLocalRing.maximalIdeal S := by
          have hmapM : (IsLocalRing.maximalIdeal R).map (Ideal.Quotient.mk P) =
              IsLocalRing.maximalIdeal S :=
            IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk P)
              Ideal.Quotient.mk_surjective
          intro i
          rw [← hmapM]
          exact Ideal.mem_map_of_mem (Ideal.Quotient.mk P) (hx i.succ)
        let qbar : Ideal S := Ideal.span (Set.range y)
        let J : Ideal R := Ideal.span {x 0}
        have hrange_x : Set.range x =
            insert (x 0) (Set.range xtail) := by
          ext z
          constructor
          · rintro ⟨i, rfl⟩
            refine Fin.cases ?_ ?_ i
            · exact Or.inl rfl
            · intro j
              exact Or.inr ⟨j, rfl⟩
          · rintro (hz | ⟨j, rfl⟩)
            · exact ⟨0, hz.symm⟩
            · exact ⟨j.succ, rfl⟩
        have hq_sup : q = J ⊔ Ideal.span (Set.range xtail) := by
          rw [hq, show J = Ideal.span {x 0} from rfl]
          change Ideal.span (Set.range x) =
            Ideal.span {x 0} ⊔ Ideal.span (Set.range xtail)
          rw [hrange_x, Ideal.span_insert]
        have hmapq : Ideal.map (Ideal.Quotient.mk P) q = qbar := by
          rw [hq_sup, Ideal.map_sup]
          have hJmap0 : Ideal.map (Ideal.Quotient.mk P) J = ⊥ := by
            apply le_antisymm ?_ bot_le
            rw [Ideal.map_le_iff_le_comap]
            have hkerP : Ideal.comap (Ideal.Quotient.mk P) (⊥ : Ideal S) = P := by
              rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
            rw [hkerP]
            exact hJleP
          have htailmap : Ideal.map (Ideal.Quotient.mk P)
              (Ideal.span (Set.range xtail)) = qbar := by
            rw [Ideal.map_span]
            congr 1
            ext a
            constructor
            · rintro ⟨r, ⟨i, rfl⟩, rfl⟩
              exact ⟨i, rfl⟩
            · rintro ⟨i, rfl⟩
              exact ⟨x i.succ, ⟨i, rfl⟩, rfl⟩
          rw [hJmap0, htailmap, bot_sup_eq]
        have hqbar_dim : ringKrullDim (S ⧸ qbar) = 0 := by
          have e := DoubleQuot.quotQuotEquivQuotSup P q
          have hdim_sup : ringKrullDim (R ⧸ P ⊔ q) = 0 := by
            have hle_dim : ringKrullDim (R ⧸ P ⊔ q) ≤ ringKrullDim (R ⧸ q) := by
              apply ringKrullDim_le_of_surjective
                (Ideal.Quotient.factor (le_sup_right : q ≤ P ⊔ q))
              exact Ideal.Quotient.factor_surjective (le_sup_right : q ≤ P ⊔ q)
            have hle_supM : P ⊔ q ≤ IsLocalRing.maximalIdeal R := sup_le hPleM hqleM
            have hne : P ⊔ q ≠ ⊤ := fun h => (IsLocalRing.maximalIdeal.isMaximal R).ne_top
              (top_unique (h ▸ hle_supM))
            haveI : Nontrivial (R ⧸ P ⊔ q) := Ideal.Quotient.nontrivial_iff.mpr hne
            have hnonneg : 0 ≤ ringKrullDim (R ⧸ P ⊔ q) :=
              ringKrullDim_nonneg_of_nontrivial
            rw [hqdim] at hle_dim
            exact le_antisymm hle_dim hnonneg
          have he := ringKrullDim_eq_of_ringEquiv e
          rw [hmapq, hdim_sup] at he
          exact he
        have hdS : 1 ≤ d'' + 1 := by omega
        haveI : NeZero (d'' + 1) := ⟨by omega⟩
        have hdimS : ringKrullDim S = ((d'' + 1 : ℕ) : WithBot ℕ∞) := by
          simpa using hdimRP
        obtain ⟨C', hC'pos, hC'low⟩ :=
          ih (d'' + 1) (by omega) (R := S) hdS hdimS y hyM qbar rfl hqbar_dim ⟨by omega⟩
        have hmap_pow : ∀ n : ℕ, Ideal.map (Ideal.Quotient.mk P) (q ^ n) = qbar ^ n := by
          intro n
          rw [Ideal.map_pow, hmapq]
        have hcomap : ∀ n : ℕ,
            (qbar ^ n).comap (Ideal.Quotient.mk P) = q ^ n + P := by
          intro n
          rw [← hmap_pow n]
          rw [Ideal.comap_map_of_surjective (Ideal.Quotient.mk P)
            Ideal.Quotient.mk_surjective (q ^ n)]
          have hkerP : Ideal.comap (Ideal.Quotient.mk P) (⊥ : Ideal S) = P := by
            rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
          rw [hkerP]
          exact (Ideal.add_eq_sup).symm
        have hlen_eq : ∀ n : ℕ,
            Module.length R (R ⧸ q ^ n + P) =
              Module.length S (S ⧸ qbar ^ n) := by
          intro n
          rw [← hcomap n]
          exact length_quot_comap_eq (Ideal.Quotient.mk P)
            Ideal.Quotient.mk_surjective (qbar ^ n)
        have hstep_real : ∀ n : ℕ, 1 ≤ n → c ≤ n →
            C' * (n : ℝ) ^ (d'' + 1) ≤
              ((Module.length R (R ⧸ q ^ n)).toNat : ℝ) -
                ((Module.length R (R ⧸ q ^ (n - c))).toNat : ℝ) := by
          intro n hn hcn
          have hlow := lower_step (x0 := x 0) (q := q) (c := c) (n := n) hcn hn
            hqdim hJq (hcolon n hcn)
          have hpowle := hqpow_le_q n hn
          have hAq : q ^ n + J ≤ q := sup_le hpowle hJq
          have hqne : q ≠ ⊤ := fun h => (IsLocalRing.maximalIdeal.isMaximal R).ne_top
            (top_unique (h ▸ hqleM))
          have hneA : q ^ n + J ≠ ⊤ := fun h => hqne (top_unique (h ▸ hAq))
          have hdimA : ringKrullDim (R ⧸ q ^ n + J) = 0 :=
            ringKrullDim_quot_eq_zero_of_pow_le_le q (q ^ n + J) n hn
              le_sup_left hAq hqdim
          have hfinA : Module.length R (R ⧸ q ^ n + J) ≠ ⊤ :=
            finite_length_quot_of_dim_zero _ hdimA
          have hsurj : Module.length R (R ⧸ q ^ n + P) ≤
              Module.length R (R ⧸ q ^ n + J) := by
            have hleIdeals : q ^ n + J ≤ q ^ n + P := by
              rw [add_comm (q ^ n) J, add_comm (q ^ n) P]
              exact add_le_add_left hJleP (q ^ n)
            exact Module.length_le_of_surjective (Submodule.factor hleIdeals)
              (Submodule.factor_surjective hleIdeals)
          have h_toNat_le : (Module.length S (S ⧸ qbar ^ n)).toNat ≤
              (Module.length R (R ⧸ q ^ n + J)).toNat := by
            have hle' : Module.length S (S ⧸ qbar ^ n) ≤
                Module.length R (R ⧸ q ^ n + J) := by
              rw [← hlen_eq n]
              exact hsurj
            exact ENat.toNat_le_toNat hle' hfinA
          have hC'le_S : C' * (n : ℝ) ^ (d'' + 1) ≤
              ((Module.length S (S ⧸ qbar ^ n)).toNat : ℝ) := hC'low n hn
          have hLA_real : C' * (n : ℝ) ^ (d'' + 1) ≤
              ((Module.length R (R ⧸ q ^ n + J)).toNat : ℝ) :=
            le_trans hC'le_S (by exact_mod_cast h_toNat_le)
          have hsumR : ((Module.length R (R ⧸ q ^ (n - c))).toNat : ℝ) +
              ((Module.length R (R ⧸ q ^ n + J)).toNat : ℝ) ≤
              ((Module.length R (R ⧸ q ^ n)).toNat : ℝ) := by
            exact_mod_cast hlow
          linarith
        have hLzero : ((Module.length R (R ⧸ q ^ 0)).toNat : ℝ) = 0 := by
          have htop : (q ^ 0 : Ideal R) = ⊤ := by simp
          have hsub : Subsingleton (R ⧸ q ^ 0) := by rw [htop]; infer_instance
          have : Module.length R (R ⧸ q ^ 0) = 0 := Module.length_eq_zero
          rw [this]
          simp
        let C1 : ℝ := min (C' / (2 * ((d'' + 2 : ℕ) : ℝ) * (c : ℝ)))
          (1 / (c : ℝ) ^ (d'' + 2))
        have hC1pos : 0 < C1 := by
          dsimp [C1]
          apply lt_min
          · apply div_pos hC'pos
            have hDpos : (0 : ℝ) < ((d'' + 2 : ℕ) : ℝ) := by positivity
            exact mul_pos (mul_pos (by norm_num) hDpos) hcposR
          · exact one_div_pos.mpr (pow_pos hcposR _)
        have hC1_le1 : C1 ≤ 1 / (c : ℝ) ^ (d'' + 2) := min_le_right _ _
        have hC1_le2 : C1 ≤ C' / (2 * ((d'' + 2 : ℕ) : ℝ) * (c : ℝ)) :=
          min_le_left _ _
        have hC1_step_const : C1 * (((d'' + 2 : ℕ) : ℝ) * (c : ℝ)) ≤ C' := by
          have hDcpos : (0 : ℝ) < ((d'' + 2 : ℕ) : ℝ) * (c : ℝ) :=
            mul_pos (by positivity) hcposR
          calc C1 * (((d'' + 2 : ℕ) : ℝ) * (c : ℝ))
              ≤ (C' / (2 * ((d'' + 2 : ℕ) : ℝ) * (c : ℝ))) *
                  (((d'' + 2 : ℕ) : ℝ) * (c : ℝ)) := by gcongr
            _ = C' / 2 := by
                field_simp
            _ ≤ C' := by linarith
        refine ⟨C1, hC1pos, ?_⟩
        intro n hn
        induction n using Nat.strong_induction_on with
        | h n ihn =>
          by_cases hnc : n < c
          · have hLn1 := hLn_ge_one n hn
            have hL1R : (1 : ℝ) ≤
                ((Module.length R (R ⧸ q ^ n)).toNat : ℝ) := by
              exact_mod_cast hLn1
            have hnle_c : (n : ℝ) ≤ (c : ℝ) := by
              exact_mod_cast Nat.le_of_lt hnc
            have hnpow_le : (n : ℝ) ^ (d'' + 2) ≤ (c : ℝ) ^ (d'' + 2) :=
              pow_le_pow_left₀ (by positivity) hnle_c _
            have hcpow_pos : 0 < (c : ℝ) ^ (d'' + 2) := pow_pos hcposR _
            calc C1 * (n : ℝ) ^ (d'' + 2)
                ≤ (1 / (c : ℝ) ^ (d'' + 2)) * (n : ℝ) ^ (d'' + 2) := by gcongr
              _ ≤ (1 / (c : ℝ) ^ (d'' + 2)) * (c : ℝ) ^ (d'' + 2) := by gcongr
              _ = 1 := by field_simp
              _ ≤ ((Module.length R (R ⧸ q ^ n)).toNat : ℝ) := hL1R
          · have hcn : c ≤ n := Nat.le_of_not_gt hnc
            have hdiff := hstep_real n hn hcn
            by_cases hne : n = c
            · have hnsub : n - c = 0 := by omega
              have hprev0 : ((Module.length R (R ⧸ q ^ (n - c))).toNat : ℝ) = 0 := by
                rw [hnsub]
                exact hLzero
              have hstepn : C' * (n : ℝ) ^ (d'' + 1) ≤
                  ((Module.length R (R ⧸ q ^ n)).toNat : ℝ) := by
                linarith
              have hc_le : C1 * (n : ℝ) ≤ C' := by
                have hn_eq_c : (n : ℝ) = (c : ℝ) := by exact_mod_cast hne
                rw [hn_eq_c]
                calc C1 * (c : ℝ) ≤ C1 * (((d'' + 2 : ℕ) : ℝ) * (c : ℝ)) := by
                      have hD_ge : (1 : ℝ) ≤ ((d'' + 2 : ℕ) : ℝ) := by
                        exact_mod_cast (by omega : 1 ≤ d'' + 2)
                      have hDc : (c : ℝ) ≤ ((d'' + 2 : ℕ) : ℝ) * (c : ℝ) := by
                        nlinarith [hD_ge, hcposR]
                      exact mul_le_mul_of_nonneg_left hDc (le_of_lt hC1pos)
                  _ ≤ C' := hC1_step_const
              have hpow_split : C1 * (n : ℝ) ^ (d'' + 2) =
                  (C1 * (n : ℝ)) * (n : ℝ) ^ (d'' + 1) := by
                rw [show d'' + 2 = (d'' + 1) + 1 by omega, pow_succ]
                ring
              rw [hpow_split]
              exact le_trans (mul_le_mul_of_nonneg_right hc_le (by positivity)) hstepn
            · have hncpos : 1 ≤ n - c := by omega
              have hsub_lt : n - c < n := by omega
              have ihprev := ihn (n - c) hsub_lt hncpos
              have hpowdiff : (n : ℝ) ^ (d'' + 2) -
                  ((n - c : ℕ) : ℝ) ^ (d'' + 2) ≤
                  ((d'' + 2 : ℕ) : ℝ) * (c : ℝ) * (n : ℝ) ^ (d'' + 1) := by
                simpa using real_pow_sub_pow_le (d'' + 2) n c hcn
              have hpowdiffC1 : C1 * ((n : ℝ) ^ (d'' + 2) -
                  ((n - c : ℕ) : ℝ) ^ (d'' + 2)) ≤
                  C' * (n : ℝ) ^ (d'' + 1) := by
                have h1 : C1 * ((n : ℝ) ^ (d'' + 2) -
                    ((n - c : ℕ) : ℝ) ^ (d'' + 2)) ≤
                    C1 * (((d'' + 2 : ℕ) : ℝ) * (c : ℝ) * (n : ℝ) ^ (d'' + 1)) :=
                  mul_le_mul_of_nonneg_left hpowdiff (le_of_lt hC1pos)
                have h2 : C1 * (((d'' + 2 : ℕ) : ℝ) * (c : ℝ) * (n : ℝ) ^ (d'' + 1)) =
                    (C1 * (((d'' + 2 : ℕ) : ℝ) * (c : ℝ))) * (n : ℝ) ^ (d'' + 1) := by
                  ring
                rw [h2] at h1
                exact le_trans h1 (mul_le_mul_of_nonneg_right hC1_step_const (by positivity))
              have hsplit : C1 * (n : ℝ) ^ (d'' + 2) =
                  C1 * ((n - c : ℕ) : ℝ) ^ (d'' + 2) +
                    C1 * ((n : ℝ) ^ (d'' + 2) -
                      ((n - c : ℕ) : ℝ) ^ (d'' + 2)) := by ring
              rw [hsplit]
              linarith

lemma length_quot_pow_total_upper {R : Type u} [CommRing R] [IsNoetherianRing R]
    (d : ℕ) (hd : 1 ≤ d) (q : Ideal R)
    (C3 : ℝ) (hC3 : 0 < C3)
    (hstep : ∀ n : ℕ, 1 ≤ n →
      ((Module.length R (R ⧸ q ^ n)).toNat : ℝ) -
        ((Module.length R (R ⧸ q ^ (n - 1))).toNat : ℝ) ≤
          C3 * (n : ℝ) ^ (d - 1)) :
    ∃ C2 : ℝ, 0 < C2 ∧ ∀ n : ℕ, 1 ≤ n →
      ((Module.length R (R ⧸ q ^ n)).toNat : ℝ) ≤ C2 * (n : ℝ) ^ d := by
  refine ⟨C3, hC3, ?_⟩
  have hL0 : ((Module.length R (R ⧸ q ^ 0)).toNat : ℝ) = 0 := by
    have htop : (q ^ 0 : Ideal R) = ⊤ := by simp
    have hsub : Subsingleton (R ⧸ q ^ 0) := by rw [htop]; infer_instance
    have : Module.length R (R ⧸ q ^ 0) = 0 := Module.length_eq_zero
    rw [this]
    simp
  have hpow_step : ∀ m : ℕ, (m : ℝ) ^ d + ((m + 1 : ℕ) : ℝ) ^ (d - 1) ≤
      ((m + 1 : ℕ) : ℝ) ^ d := by
    intro m
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := by positivity
    have hbase : (m : ℝ) ^ (d - 1) ≤ ((m + 1 : ℕ) : ℝ) ^ (d - 1) := by
      apply pow_le_pow_left₀ hm0
      exact_mod_cast Nat.le_succ m
    have hd_eq : d = (d - 1) + 1 := by omega
    have h1 : (m : ℝ) ^ d = (m : ℝ) ^ (d - 1) * (m : ℝ) := by
      calc (m : ℝ) ^ d = (m : ℝ) ^ ((d - 1) + 1) :=
            congrArg (fun k => (m : ℝ) ^ k) hd_eq
        _ = (m : ℝ) ^ (d - 1) * (m : ℝ) := pow_succ _ _
    have h2 : ((m + 1 : ℕ) : ℝ) ^ d =
        ((m + 1 : ℕ) : ℝ) ^ (d - 1) * ((m : ℝ) + 1) := by
      calc ((m + 1 : ℕ) : ℝ) ^ d =
            ((m + 1 : ℕ) : ℝ) ^ ((d - 1) + 1) :=
            congrArg (fun k => ((m + 1 : ℕ) : ℝ) ^ k) hd_eq
        _ = ((m + 1 : ℕ) : ℝ) ^ (d - 1) * ((m + 1 : ℕ) : ℝ) := pow_succ _ _
        _ = ((m + 1 : ℕ) : ℝ) ^ (d - 1) * ((m : ℝ) + 1) := by
            norm_num [Nat.cast_add]
    rw [h1, h2]
    have hmul : (m : ℝ) ^ (d - 1) * (m : ℝ) ≤
        ((m + 1 : ℕ) : ℝ) ^ (d - 1) * (m : ℝ) :=
      mul_le_mul_of_nonneg_right hbase hm0
    have hthree : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by norm_num [Nat.cast_add]
    have hexpand : ((m + 1 : ℕ) : ℝ) ^ (d - 1) * ((m : ℝ) + 1) =
        ((m + 1 : ℕ) : ℝ) ^ (d - 1) * (m : ℝ) + ((m + 1 : ℕ) : ℝ) ^ (d - 1) := by
      ring
    linarith
  have hmain : ∀ n : ℕ, ((Module.length R (R ⧸ q ^ n)).toNat : ℝ) ≤
      C3 * (n : ℝ) ^ d := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ihn =>
      rcases n with _ | m
      · have hdne : d ≠ 0 := by omega
        simp [hL0, Nat.cast_zero, zero_pow hdne]
      · have hn1 : 1 ≤ m + 1 := by omega
        have hst := hstep (m + 1) hn1
        have hst' : ((Module.length R (R ⧸ q ^ (m + 1))).toNat : ℝ) -
            ((Module.length R (R ⧸ q ^ m)).toNat : ℝ) ≤
            C3 * ((m + 1 : ℕ) : ℝ) ^ (d - 1) := by
          simpa using hst
        have ihprev := ihn m (by omega)
        have hpow := hpow_step m
        have hst2 : ((Module.length R (R ⧸ q ^ (m + 1))).toNat : ℝ) ≤
            ((Module.length R (R ⧸ q ^ m)).toNat : ℝ) +
              C3 * ((m + 1 : ℕ) : ℝ) ^ (d - 1) := by linarith
        calc ((Module.length R (R ⧸ q ^ (m + 1))).toNat : ℝ)
            ≤ ((Module.length R (R ⧸ q ^ m)).toNat : ℝ) +
                C3 * ((m + 1 : ℕ) : ℝ) ^ (d - 1) := hst2
          _ ≤ C3 * (m : ℝ) ^ d + C3 * ((m + 1 : ℕ) : ℝ) ^ (d - 1) := by
              nlinarith
          _ = C3 * ((m : ℝ) ^ d + ((m + 1 : ℕ) : ℝ) ^ (d - 1)) := by ring
          _ ≤ C3 * ((m + 1 : ℕ) : ℝ) ^ d := by
              exact mul_le_mul_of_nonneg_left hpow (le_of_lt hC3)
  intro n hn
  exact hmain n

theorem length_quot_pow_growth {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R]
    [IsNoetherianRing R] (d : ℕ) (hd : 1 ≤ d)
    (hrdim : ringKrullDim R = (d : WithBot ℕ∞))
    (x : Fin d → R) (hx : ∀ i, x i ∈ IsLocalRing.maximalIdeal R)
    (q : Ideal R) (hq : q = Ideal.span (Set.range x))
    (hqdim : ringKrullDim (R ⧸ q) = 0) :
    let L : ℕ → ℕ := fun n => (Module.length R (R ⧸ q ^ n)).toNat
    (∀ n, Module.length R (R ⧸ q ^ n) ≠ ⊤) ∧
    (∃ C3 : ℝ, 0 < C3 ∧ ∀ n : ℕ, 1 ≤ n →
      (L n : ℝ) - (L (n - 1) : ℝ) ≤ C3 * (n : ℝ) ^ (d - 1)) ∧
    (∃ C2 : ℝ, 0 < C2 ∧ ∀ n : ℕ, 1 ≤ n →
      (L n : ℝ) ≤ C2 * (n : ℝ) ^ d) ∧
    (∃ C1 : ℝ, 0 < C1 ∧ ∀ n : ℕ, 1 ≤ n →
      C1 * (n : ℝ) ^ d ≤ (L n : ℝ)) := by
  dsimp only
  have hfin : ∀ n : ℕ, Module.length R (R ⧸ q ^ n) ≠ ⊤ :=
    fun n => finite_length_quot_pow q hqdim n
  obtain ⟨C3, hC3, hC3b⟩ := exists_step_upper d hd x hx q hq hqdim
  obtain ⟨C2, hC2, hC2b⟩ := length_quot_pow_total_upper d hd q C3 hC3 hC3b
  obtain ⟨C1, hC1, hC1b⟩ := length_quot_pow_lower d hd hrdim x hx q hq hqdim
  refine ⟨hfin, ⟨C3, hC3, hC3b⟩, ⟨C2, hC2, hC2b⟩, ⟨C1, hC1, hC1b⟩⟩

open OMA.S_mo_38179


-- ===== helper: unit from power =====
lemma isUnit_of_isUnit_pow {R : Type*} [CommMonoid R] {a : R} {n : ℕ}
    (hn : 0 < n) (h : IsUnit (a ^ n)) : IsUnit a := by
  obtain ⟨u, hu⟩ := h
  have hu1 : a ^ n * (↑u⁻¹ : R) = 1 := by
    rw [← hu, Units.mul_inv]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [hm, pow_succ] at hu1
  refine IsUnit.of_mul_eq_one (a ^ m * (↑u⁻¹ : R)) ?_
  calc a * (a ^ m * (↑u⁻¹ : R)) = (a * a ^ m) * (↑u⁻¹ : R) := (mul_assoc _ _ _).symm
    _ = (a ^ m * a) * (↑u⁻¹ : R) := by rw [mul_comm a (a ^ m)]
    _ = 1 := hu1

-- ===== Frobenius local hom =====
lemma frobenius_isLocalHom {R : Type*} [CommRing R] (p : ℕ) [ExpChar R p]
    [Fact p.Prime] : IsLocalHom (frobenius R p) := by
  refine ⟨fun a ha => ?_⟩
  rw [frobenius_def] at ha
  exact isUnit_of_isUnit_pow (Fact.out : p.Prime).pos ha

lemma iterateFrobenius_isLocalHom {R : Type*} [CommRing R] (p : ℕ) [ExpChar R p]
    [Fact p.Prime] (e : ℕ) : IsLocalHom (iterateFrobenius R p e) := by
  induction e with
  | zero =>
      have h0 : iterateFrobenius R p 0 = RingHom.id R := iterateFrobenius_zero R p
      rw [h0]
      exact isLocalHom_id R
  | succ n ih =>
      have hcomp : iterateFrobenius R p (n + 1) =
          (iterateFrobenius R p n).comp (frobenius R p) := by
        rw [iterateFrobenius_add]
        rw [iterateFrobenius_one]
      rw [hcomp]
      have := ih
      have := frobenius_isLocalHom (R := R) p
      exact RingHom.isLocalHom_comp (iterateFrobenius R p n) (frobenius R p)

-- ===== first root extension =====
noncomputable def firstRootRingHom {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (p : ℕ) [Fact p.Prime] [CharP R p] (hroot : IsFirstRootExtension R S p) : S →+* R where
  toFun x := Classical.choose (hroot.pow_mem_range x)
  map_one' := by
    apply hroot.injective_algebraMap
    rw [Classical.choose_spec (hroot.pow_mem_range 1)]
    simp
  map_mul' x y := by
    apply hroot.injective_algebraMap
    rw [map_mul, Classical.choose_spec (hroot.pow_mem_range x),
      Classical.choose_spec (hroot.pow_mem_range y),
      Classical.choose_spec (hroot.pow_mem_range (x * y))]
    rw [mul_pow]
  map_zero' := by
    apply hroot.injective_algebraMap
    rw [Classical.choose_spec (hroot.pow_mem_range 0), map_zero]
    have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
    rw [zero_pow hp]
  map_add' x y := by
    haveI : CharP S p := charP_of_injective_algebraMap hroot.injective_algebraMap p
    apply hroot.injective_algebraMap
    rw [map_add, Classical.choose_spec (hroot.pow_mem_range x),
      Classical.choose_spec (hroot.pow_mem_range y),
      Classical.choose_spec (hroot.pow_mem_range (x + y))]
    rw [add_pow_char]

lemma firstRootRingHom_apply {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (p : ℕ) [Fact p.Prime] [CharP R p] (hroot : IsFirstRootExtension R S p) (x : S) :
    algebraMap R S (firstRootRingHom p hroot x) = x ^ p :=
  Classical.choose_spec (hroot.pow_mem_range x)

noncomputable def firstRootRingEquiv {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [IsDomain S] (p : ℕ) [Fact p.Prime] [CharP R p]
    (hroot : IsFirstRootExtension R S p) : S ≃+* R := by
  haveI : CharP S p := charP_of_injective_algebraMap hroot.injective_algebraMap p
  have hp_inj : Function.Injective (fun x : S => x ^ p) := by
    exact frobenius_inj S p
  refine { firstRootRingHom (R := R) (S := S) p hroot with
    invFun := fun r => Classical.choose (hroot.exists_pow_eq_algebraMap r)
    left_inv := ?_
    right_inv := ?_ }
  · intro x
    apply hp_inj
    change (Classical.choose (hroot.exists_pow_eq_algebraMap
      (Classical.choose (hroot.pow_mem_range x)))) ^ p = x ^ p
    rw [Classical.choose_spec (hroot.exists_pow_eq_algebraMap
      (Classical.choose (hroot.pow_mem_range x))),
      Classical.choose_spec (hroot.pow_mem_range x)]
  · intro r
    apply hroot.injective_algebraMap
    change algebraMap R S (Classical.choose (hroot.pow_mem_range
      (Classical.choose (hroot.exists_pow_eq_algebraMap r)))) = algebraMap R S r
    rw [Classical.choose_spec (hroot.pow_mem_range
      (Classical.choose (hroot.exists_pow_eq_algebraMap r))),
      Classical.choose_spec (hroot.exists_pow_eq_algebraMap r)]

lemma firstRootRingEquiv_apply {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [IsDomain S] (p : ℕ) [Fact p.Prime] [CharP R p]
    (hroot : IsFirstRootExtension R S p) (x : S) :
    algebraMap R S (firstRootRingEquiv p hroot x) = x ^ p := by
  change algebraMap R S (firstRootRingHom p hroot x) = x ^ p
  exact firstRootRingHom_apply p hroot x

lemma firstRootRingEquiv_algebraMap {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [IsDomain S] (p : ℕ) [Fact p.Prime] [CharP R p]
    (hroot : IsFirstRootExtension R S p) (r : R) :
    firstRootRingEquiv p hroot (algebraMap R S r) = r ^ p := by
  apply hroot.injective_algebraMap
  rw [firstRootRingEquiv_apply]
  rw [map_pow]

-- ===== FrobMod wrapper =====
structure FrobMod (R : Type u) where
  val : R

def frobModEquiv (R : Type u) : FrobMod R ≃ R where
  toFun x := x.val
  invFun r := ⟨r⟩
  left_inv x := by cases x; rfl
  right_inv r := rfl

instance frobModCommRing (R : Type u) [CommRing R] : CommRing (FrobMod R) :=
  (frobModEquiv R).commRing

noncomputable def frobModRingEquiv (R : Type u) [CommRing R] : FrobMod R ≃+* R where
  __ := frobModEquiv R
  map_mul' x y := by cases x; cases y; rfl
  map_add' x y := by cases x; cases y; rfl

lemma frobModRingEquiv_apply (R : Type u) [CommRing R] (x : FrobMod R) :
    frobModRingEquiv R x = x.val := rfl

lemma frobModRingEquiv_symm_apply (R : Type u) [CommRing R] (r : R) :
    (frobModRingEquiv R).symm r = ⟨r⟩ := rfl

instance frobModIsLocalRing (R : Type u) [CommRing R] [IsLocalRing R] :
    IsLocalRing (FrobMod R) :=
  RingEquiv.isLocalRing (frobModRingEquiv R).symm

noncomputable def frobModAlgebraMap (R : Type u) [CommRing R] (p e : ℕ) [ExpChar R p] :
    R →+* FrobMod R :=
  (frobModRingEquiv R).symm.toRingHom.comp (iterateFrobenius R p e)

lemma frobModAlgebraMap_apply (R : Type u) [CommRing R] (p e : ℕ) [ExpChar R p] (r : R) :
    (frobModAlgebraMap R p e r).val = r ^ p ^ e := by
  simp [frobModAlgebraMap, frobModRingEquiv_symm_apply, iterateFrobenius_def]

lemma frobModAlgebraMap_isLocalHom (R : Type u) [CommRing R] [IsLocalRing R]
    (p e : ℕ) [ExpChar R p] [Fact p.Prime] :
    IsLocalHom (frobModAlgebraMap R p e) := by
  unfold frobModAlgebraMap
  haveI : IsLocalHom (iterateFrobenius R p e) := iterateFrobenius_isLocalHom p e
  haveI : IsLocalHom (frobModRingEquiv R).symm.toRingHom := by
    refine ⟨fun a ha => ?_⟩
    have hmap := ha.map (frobModRingEquiv R).toRingHom
    simpa using hmap
  exact RingHom.isLocalHom_comp _ _

-- ===== field finrank lemmas =====
noncomputable def twistFinrank (F : Type u) [Field F] (f : F →+* F) : ℕ :=
  letI : Algebra F F := f.toAlgebra
  @Module.finrank F F _ _ (Algebra.toModule)

lemma twistFinrank_eq_relfinrank {F : Type u} [Field F] (f : F →+* F) :
    twistFinrank F f = Subfield.relfinrank f.fieldRange ⊤ := by
  unfold twistFinrank
  letI : Algebra F F := f.toAlgebra
  have hc : (algebraMap F F).comp (RingHom.rangeRestrictFieldEquiv f).symm.toRingHom =
      (RingEquiv.refl F).toRingHom.comp (algebraMap (f.fieldRange) F) := by
    ext x
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.algebraMap_toAlgebra,
      Subfield.algebraMap_ofSubfield]
    exact RingHom.rangeRestrictFieldEquiv_apply_symm_apply f x
  have h := Algebra.finrank_eq_of_equiv_equiv
    (i := (RingHom.rangeRestrictFieldEquiv f).symm) (j := RingEquiv.refl F) hc
  rw [Subfield.relfinrank_top_right]
  exact h.symm

lemma relfinrank_fieldRange_iterate {F : Type u} [Field F] (p : ℕ) [ExpChar F p] (e : ℕ) :
    Subfield.relfinrank ((iterateFrobenius F p e).fieldRange) ⊤ =
      (Subfield.relfinrank ((frobenius F p).fieldRange) ⊤) ^ e := by
  induction e with
  | zero =>
      have h0 : (iterateFrobenius F p 0).fieldRange = (⊤ : Subfield F) := by
        ext x
        simp [RingHom.mem_fieldRange]
      rw [h0, Subfield.relfinrank_self]
      simp
  | succ e ih =>
      let f := iterateFrobenius F p e
      let S1 := (frobenius F p).fieldRange
      let Se := f.fieldRange
      let Se1 := (iterateFrobenius F p (e + 1)).fieldRange
      have hSe1_eq : Se1 = Subfield.map f S1 := by
        dsimp [Se1, S1, f]
        rw [RingHom.map_fieldRange]
        congr 1
        rw [iterateFrobenius_add]
        rw [iterateFrobenius_one]
      have hSe_eq : Se = Subfield.map f ⊤ := by
        dsimp [Se, f]
        exact RingHom.fieldRange_eq_map _
      have hle : Se1 ≤ Se := by
        rw [hSe1_eq, hSe_eq]
        intro x hx
        rcases hx with ⟨y, hy, rfl⟩
        exact ⟨y, trivial, rfl⟩
      have hdeg : Subfield.relfinrank Se1 Se =
          Subfield.relfinrank S1 ⊤ := by
        rw [hSe1_eq, hSe_eq]
        exact Subfield.relfinrank_map_map S1 ⊤ f
      have htower := Subfield.relfinrank_mul_relfinrank (A := Se1) (B := Se) (C := ⊤)
        hle le_top
      have hmul : Subfield.relfinrank Se1 Se * Subfield.relfinrank Se ⊤ =
          Subfield.relfinrank Se1 ⊤ := htower
      have hSe_rel : Subfield.relfinrank Se ⊤ =
          Subfield.relfinrank ((iterateFrobenius F p e).fieldRange) ⊤ := rfl
      rw [hmul.symm, hdeg, hSe_rel, ih]
      rw [pow_succ]
      ring

lemma twistFinrank_iterate {F : Type u} [Field F] (p : ℕ) [ExpChar F p] (e : ℕ) :
    twistFinrank F (iterateFrobenius F p e) = (twistFinrank F (frobenius F p)) ^ e := by
  rw [twistFinrank_eq_relfinrank, relfinrank_fieldRange_iterate,
    ← twistFinrank_eq_relfinrank]

lemma twistFinrank_frobenius_eq_subfield {F : Type u} [Field F] (p : ℕ) [ExpChar F p] :
    twistFinrank F (frobenius F p) = Module.finrank (frobeniusPowerSubfield F p) F := by
  rw [twistFinrank_eq_relfinrank]
  rw [Subfield.relfinrank_top_right]
  rfl

lemma finrank_frobMod_field {K : Type u} [Field K] (p e : ℕ) [ExpChar K p] :
    letI : Algebra K (FrobMod K) := (frobModAlgebraMap K p e).toAlgebra
    Module.finrank K (FrobMod K) =
      (Module.finrank (frobeniusPowerSubfield K p) K) ^ e := by
  letI : Algebra K (FrobMod K) := (frobModAlgebraMap K p e).toAlgebra
  letI : Algebra K K := (iterateFrobenius K p e).toAlgebra
  have hc : (algebraMap K K).comp (RingEquiv.refl K).toRingHom =
      (frobModRingEquiv K).toRingHom.comp (algebraMap K (FrobMod K)) := by
    ext r
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.algebraMap_toAlgebra,
      RingHom.algebraMap_toAlgebra]
    change iterateFrobenius K p e r = frobModRingEquiv K (frobModAlgebraMap K p e r)
    rw [frobModRingEquiv_apply, frobModAlgebraMap_apply, iterateFrobenius_def]
  have h := Algebra.finrank_eq_of_equiv_equiv
    (i := RingEquiv.refl K) (j := frobModRingEquiv K) hc
  rw [h]
  change twistFinrank K (iterateFrobenius K p e) =
    (Module.finrank (frobeniusPowerSubfield K p) K) ^ e
  rw [twistFinrank_iterate, twistFinrank_frobenius_eq_subfield]

-- ===== finite Frobenius from first root =====
lemma frobenius_finite_of_firstRoot {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [IsDomain R] [IsDomain S] (p : ℕ) [Fact p.Prime] [CharP R p] [Module.Finite R S]
    (hroot : IsFirstRootExtension R S p) : (frobenius R p).Finite := by
  have halg : (algebraMap R S).Finite := RingHom.finite_algebraMap.mpr inferInstance
  have hθ : (firstRootRingEquiv (R := R) (S := S) p hroot).toRingHom.Finite :=
    RingEquiv.finite _
  have hcomp : (firstRootRingEquiv p hroot).toRingHom.comp (algebraMap R S) =
      frobenius R p := by
    ext r
    rw [RingHom.comp_apply]
    change firstRootRingEquiv p hroot (algebraMap R S r) = frobenius R p r
    rw [firstRootRingEquiv_algebraMap]
    rfl
  rw [← hcomp]
  exact RingHom.Finite.comp hθ halg

lemma iterateFrobenius_finite {R : Type u} [CommRing R] (p : ℕ) [ExpChar R p]
    (hF : (frobenius R p).Finite) (e : ℕ) :
    (iterateFrobenius R p e).Finite := by
  induction e with
  | zero =>
      have h0 : iterateFrobenius R p 0 = RingHom.id R := iterateFrobenius_zero R p
      rw [h0]
      exact RingHom.Finite.id R
  | succ e ih =>
      have hcomp : iterateFrobenius R p (e + 1) =
          (iterateFrobenius R p e).comp (frobenius R p) := by
        rw [iterateFrobenius_add]
        rw [iterateFrobenius_one]
      rw [hcomp]
      exact RingHom.Finite.comp ih hF

lemma frobModAlgebraMap_finite {R : Type u} [CommRing R] (p e : ℕ) [ExpChar R p]
    (hF : (frobenius R p).Finite) :
    (frobModAlgebraMap R p e).Finite := by
  unfold frobModAlgebraMap
  have hiter : (iterateFrobenius R p e).Finite := iterateFrobenius_finite p hF e
  have hue : (frobModRingEquiv R).symm.toRingHom.Finite :=
    RingEquiv.finite (frobModRingEquiv R).symm
  exact RingHom.Finite.comp hue hiter


-- ===== tensor product FrobMod over fraction field =====
lemma frobModRingEquiv_algebraMap (R : Type u) [CommRing R] (p e : ℕ) [ExpChar R p] (r : R) :
    frobModRingEquiv R (frobModAlgebraMap R p e r) = iterateFrobenius R p e r := by
  rw [frobModRingEquiv_apply, frobModAlgebraMap_apply, iterateFrobenius_def]

lemma frobModRingEquiv_frobModAlgebraMap (R : Type u) [CommRing R] (p e : ℕ) [ExpChar R p] (r : R) :
    frobModRingEquiv R (frobModAlgebraMap R p e r) = iterateFrobenius R p e r :=
  frobModRingEquiv_algebraMap R p e r

set_option maxHeartbeats 1000000 in
lemma tensor_frobMod_finrank {R K : Type u} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (p e : ℕ) [ExpChar R p] [ExpChar K p] [Fact p.Prime] :
    letI : Algebra R (FrobMod R) := (frobModAlgebraMap R p e).toAlgebra
    letI : Algebra K (FrobMod K) := (frobModAlgebraMap K p e).toAlgebra
    Module.finrank K (TensorProduct R K (FrobMod R)) =
      Module.finrank K (FrobMod K) := by
  classical
  letI : Algebra R (FrobMod R) := (frobModAlgebraMap R p e).toAlgebra
  letI : Algebra K (FrobMod K) := (frobModAlgebraMap K p e).toAlgebra
  letI : Module R (FrobMod K) := Module.restrictScalars R K (FrobMod K)
  let eB : FrobMod R ≃+* R := frobModRingEquiv R
  let eK : FrobMod K ≃+* K := frobModRingEquiv K
  let FKe : K →+* K := iterateFrobenius K p e
  let β : K → FrobMod R → FrobMod K := fun k b =>
    eK.symm (FKe k * algebraMap R K (eB b))
  have hE_smul : ∀ (r : R) (t : FrobMod K),
      eK (r • t) = FKe (algebraMap R K r) * eK t := by
    intro r t
    change eK ((algebraMap R K r) • t) = FKe (algebraMap R K r) * eK t
    rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra]
    rw [map_mul, frobModRingEquiv_algebraMap]
  have hEβ : ∀ (k : K) (b : FrobMod R),
      eK (β k b) = FKe k * algebraMap R K (eB b) := by
    intro k b
    dsimp [β]
    rw [RingEquiv.apply_symm_apply]
  have hβ_add_left : ∀ (k₁ k₂ : K) (b : FrobMod R),
      β (k₁ + k₂) b = β k₁ b + β k₂ b := by
    intro k₁ k₂ b
    apply eK.injective
    rw [map_add, hEβ, hEβ, hEβ, map_add]
    ring
  have hβ_smul_left : ∀ (r : R) (k : K) (b : FrobMod R),
      β (r • k) b = r • β k b := by
    intro r k b
    apply eK.injective
    rw [hE_smul, hEβ, hEβ]
    change FKe (r • k) * algebraMap R K (eB b) =
      FKe (algebraMap R K r) * (FKe k * algebraMap R K (eB b))
    have hrk : r • k = algebraMap R K r * k := by rw [Algebra.smul_def]
    rw [hrk, map_mul]
    ring
  have hβ_add_right : ∀ (k : K) (b₁ b₂ : FrobMod R),
      β k (b₁ + b₂) = β k b₁ + β k b₂ := by
    intro k b₁ b₂
    apply eK.injective
    rw [map_add, hEβ, hEβ, hEβ, map_add, map_add, mul_add]
  have hβ_smul_right : ∀ (r : R) (k : K) (b : FrobMod R),
      β k (r • b) = r • β k b := by
    intro r k b
    apply eK.injective
    rw [hE_smul, hEβ, hEβ]
    have hrb : eB (r • b) = iterateFrobenius R p e r * eB b := by
      rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, map_mul,
        frobModRingEquiv_frobModAlgebraMap]
    change FKe k * algebraMap R K (eB (r • b)) =
      FKe (algebraMap R K r) * (FKe k * algebraMap R K (eB b))
    rw [hrb, map_mul, RingHom.map_iterateFrobenius]
    ring
  let f' : K →ₗ[R] FrobMod R →ₗ[R] FrobMod K :=
    LinearMap.mk₂ R β hβ_add_left hβ_smul_left hβ_add_right hβ_smul_right
  let L : TensorProduct R K (FrobMod R) →ₗ[R] FrobMod K := TensorProduct.lift f'
  have hL_tmul : ∀ (k : K) (b : FrobMod R), L (k ⊗ₜ[R] b) = β k b := by
    intro k b
    simp [L, f']
  have hL_smul : ∀ (a : K) (z : TensorProduct R K (FrobMod R)),
      L (a • z) = a • L z := by
    intro a z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul k b =>
        -- a • (k ⊗ b) = (a*k) ⊗ b
        rw [TensorProduct.smul_tmul']
        rw [hL_tmul, hL_tmul]
        apply eK.injective
        change FKe (a * k) * algebraMap R K (eB b) =
          FKe a * (FKe k * algebraMap R K (eB b))
        rw [map_mul]
        ring
    | add x y hx hy =>
        rw [smul_add, map_add, map_add, smul_add, hx, hy]
  let LK : TensorProduct R K (FrobMod R) →ₗ[K] FrobMod K :=
    { toFun := L
      map_add' := L.map_add
      map_smul' := hL_smul }
  have hsurj : Function.Surjective LK := by
    intro y
    have hdiv := IsFractionRing.div_surjective R (eK y)
    obtain ⟨a, s, hs, hys⟩ := hdiv
    let P : ℕ := p ^ e
    have hPpos : 0 < P := pow_pos (Fact.out : p.Prime).pos e
    let sinv : K := (algebraMap R K (s : R))⁻¹
    let bR : R := a * (s : R) ^ (P - 1)
    let bB : FrobMod R := eB.symm bR
    let z : TensorProduct R K (FrobMod R) := sinv ⊗ₜ[R] bB
    refine ⟨z, ?_⟩
    apply eK.injective
    change FKe sinv * algebraMap R K (eB bB) = eK y
    have hbB : eB bB = bR := eB.apply_symm_apply bR
    rw [hbB]
    have hsinv : algebraMap R K (s : R) ≠ 0 := by
      exact IsFractionRing.to_map_eq_zero_iff.not.mpr (nonZeroDivisors.ne_zero hs)
    change (algebraMap R K (s : R))⁻¹ ^ P * algebraMap R K (a * (s : R) ^ (P - 1)) = eK y
    rw [map_mul, map_pow]
    have hP1 : 1 ≤ P := Nat.succ_le_of_lt hPpos
    have hpow : (algebraMap R K (s : R)) ^ P =
        (algebraMap R K (s : R)) ^ (P - 1) * (algebraMap R K (s : R)) := by
      rw [← pow_succ, Nat.sub_add_cancel hP1]
    rw [← hys, inv_pow, hpow]
    field_simp [hsinv]
  have hker : ∀ z : TensorProduct R K (FrobMod R), LK z = 0 → z = 0 := by
    intro z hz
    let f : FrobMod R →ₗ[R] TensorProduct R K (FrobMod R) :=
      (TensorProduct.mk R K (FrobMod R)) 1
    haveI : IsLocalizedModule (nonZeroDivisors R) f :=
      IsLocalization.tensorProduct_isLocalizedModule (nonZeroDivisors R) K
    obtain ⟨⟨b, s⟩, hbs⟩ := IsLocalizedModule.mk'_surjective (nonZeroDivisors R) f z
    have hsz : (s : R) • z = f b := by
      have h := (IsLocalizedModule.mk'_eq_iff (f := f)).mp hbs
      simpa [Submonoid.smul_def] using h.symm
    have hzL : L z = 0 := hz
    have hLfb : L (f b) = 0 := by
      rw [← hsz]
      change L ((s : R) • z) = 0
      rw [L.map_smul, hzL, smul_zero]
    have hfb1 : f b = (1 : K) ⊗ₜ[R] b := by
      change ((TensorProduct.mk R K (FrobMod R)) 1) b = _
      rw [TensorProduct.mk_apply]
    have hbeta : β 1 b = 0 := by
      have h := hLfb
      rw [hfb1, hL_tmul] at h
      exact h
    have hval : algebraMap R K (eB b) = 0 := by
      have h := congrArg eK hbeta
      change eK (β 1 b) = eK 0 at h
      rw [hEβ, map_zero] at h
      simpa using h
    have heBb : eB b = 0 := IsFractionRing.to_map_eq_zero_iff.mp hval
    have hb0 : b = 0 := by
      apply eB.injective
      rw [heBb, map_zero]
    have hfb0 : f b = 0 := by rw [hb0, map_zero]
    have hsz0 : (s : R) • z = 0 := by rw [hsz, hfb0]
    have hs0 : s • z = s • (0 : TensorProduct R K (FrobMod R)) := by
      rw [smul_zero]
      change (s : R) • z = 0
      exact hsz0
    exact (IsLocalizedModule.smul_inj f s z 0).mp hs0
  have hinj : Function.Injective LK := by
    intro z₁ z₂ h12
    have hz12 : LK (z₁ - z₂) = 0 := by
      rw [map_sub, h12, sub_self]
    have hzero := hker (z₁ - z₂) hz12
    exact sub_eq_zero.mp hzero
  have hbij : Function.Bijective LK := ⟨hinj, hsurj⟩
  let eLK : TensorProduct R K (FrobMod R) ≃ₗ[K] FrobMod K :=
    LinearEquiv.ofBijective LK hbij
  exact eLK.finrank_eq


-- ===== first root extension vs FrobMod =====
noncomputable def firstRootFrobModLinearEquiv {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] [IsDomain S] (p : ℕ) [Fact p.Prime] [CharP R p]
    (hroot : IsFirstRootExtension R S p) :
    letI : Algebra R (FrobMod R) := (frobModAlgebraMap R p 1).toAlgebra
    S ≃ₗ[R] FrobMod R := by
  letI : Algebra R (FrobMod R) := (frobModAlgebraMap R p 1).toAlgebra
  let eIso : S ≃+* FrobMod R :=
    (firstRootRingEquiv p hroot).trans (frobModRingEquiv R).symm
  have he_alg : ∀ r : R, eIso (algebraMap R S r) = frobModAlgebraMap R p 1 r := by
    intro r
    change (frobModRingEquiv R).symm (firstRootRingEquiv p hroot (algebraMap R S r)) =
      (frobModRingEquiv R).symm (iterateFrobenius R p 1 r)
    rw [firstRootRingEquiv_algebraMap, iterateFrobenius_def]
    simp
  refine { eIso with
    map_smul' := ?_ }
  intro r s
  change eIso (r • s) = r • eIso s
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, he_alg,
    RingHom.algebraMap_toAlgebra]

lemma finrank_tensor_firstRoot_eq_frob {R S K : Type u} [CommRing R] [CommRing S]
    [IsDomain S] [Algebra R S] [Field K] [Algebra R K]
    (p : ℕ) [Fact p.Prime] [CharP R p] (hroot : IsFirstRootExtension R S p) :
    letI : Algebra R (FrobMod R) := (frobModAlgebraMap R p 1).toAlgebra
    Module.finrank K (TensorProduct R K S) =
      Module.finrank K (TensorProduct R K (FrobMod R)) := by
  letI : Algebra R (FrobMod R) := (frobModAlgebraMap R p 1).toAlgebra
  let e : S ≃ₗ[R] FrobMod R := firstRootFrobModLinearEquiv (R := R) (S := S) p hroot
  let eb : TensorProduct R K S ≃ₗ[K] TensorProduct R K (FrobMod R) :=
    LinearEquiv.baseChange R K S (FrobMod R) e
  exact eb.finrank_eq


-- ===== residue field of FrobMod =====
set_option maxHeartbeats 1000000 in
noncomputable def residue_frobMod_linearEquiv {R : Type u} [CommRing R] [IsLocalRing R]
    (p e : ℕ) [CharP R p] [CharP (IsLocalRing.ResidueField R) p] [Fact p.Prime] :
    letI : Algebra R (FrobMod R) := (frobModAlgebraMap R p e).toAlgebra
    letI : IsLocalHom (algebraMap R (FrobMod R)) := by
      rw [RingHom.algebraMap_toAlgebra]
      exact frobModAlgebraMap_isLocalHom R p e
    letI : Algebra (IsLocalRing.ResidueField R) (FrobMod (IsLocalRing.ResidueField R)) :=
      (frobModAlgebraMap (IsLocalRing.ResidueField R) p e).toAlgebra
    IsLocalRing.ResidueField (FrobMod R) ≃ₗ[IsLocalRing.ResidueField R]
      FrobMod (IsLocalRing.ResidueField R) := by
  classical
  let k := IsLocalRing.ResidueField R
  haveI : ExpChar R p := inferInstance
  haveI : ExpChar k p := inferInstance
  letI : Algebra R (FrobMod R) := (frobModAlgebraMap R p e).toAlgebra
  letI : IsLocalHom (algebraMap R (FrobMod R)) := by
    rw [RingHom.algebraMap_toAlgebra]
    exact frobModAlgebraMap_isLocalHom R p e
  letI : Algebra k (FrobMod k) := (frobModAlgebraMap k p e).toAlgebra
  let φ : R →+* FrobMod R := frobModAlgebraMap R p e
  let eRes : IsLocalRing.ResidueField (FrobMod R) ≃+* k :=
    IsLocalRing.ResidueField.mapEquiv (frobModRingEquiv R)
  let eK : k ≃+* FrobMod k := (frobModRingEquiv k).symm
  let eIso := eRes.trans eK
  have hres_alg : ∀ a : k, eIso (algebraMap k (IsLocalRing.ResidueField (FrobMod R)) a) =
      algebraMap k (FrobMod k) a := by
    intro a
    obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective (R := R) a
    -- a = residue R r
    change eK (eRes (algebraMap k (IsLocalRing.ResidueField (FrobMod R)) (IsLocalRing.residue R r))) =
      frobModAlgebraMap k p e (IsLocalRing.residue R r)
    have halg : algebraMap k (IsLocalRing.ResidueField (FrobMod R)) (IsLocalRing.residue R r) =
        IsLocalRing.residue (FrobMod R) (φ r) := by
      rw [IsLocalRing.ResidueField.algebraMap_residue, RingHom.algebraMap_toAlgebra]
    rw [halg]
    change eK (eRes (IsLocalRing.residue (FrobMod R) (φ r))) = frobModAlgebraMap k p e (IsLocalRing.residue R r)
    rw [show eRes (IsLocalRing.residue (FrobMod R) (φ r)) =
      IsLocalRing.residue R (frobModRingEquiv R (φ r)) from rfl]
    have hφ : frobModRingEquiv R (φ r) = iterateFrobenius R p e r :=
      frobModRingEquiv_frobModAlgebraMap R p e r
    rw [hφ]
    have hmapres : IsLocalRing.residue R (iterateFrobenius R p e r) =
        iterateFrobenius k p e (IsLocalRing.residue R r) := by
      exact RingHom.map_iterateFrobenius (IsLocalRing.residue R) p r e
    rw [hmapres]
    change (frobModRingEquiv k).symm (iterateFrobenius k p e (IsLocalRing.residue R r)) =
      (frobModRingEquiv k).symm (iterateFrobenius k p e (IsLocalRing.residue R r))
    rfl
  refine { eIso with
    map_smul' := ?_ }
  intro a x
  change eIso (a • x) = a • eIso x
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, hres_alg,
    RingHom.algebraMap_toAlgebra]


set_option maxHeartbeats 1000000 in
lemma residue_length_frobMod {R : Type u} [CommRing R] [IsLocalRing R]
    (p e : ℕ) [CharP R p] [CharP (IsLocalRing.ResidueField R) p] [Fact p.Prime]
    (hF : (frobenius R p).Finite) :
    letI : Algebra R (FrobMod R) := (frobModAlgebraMap R p e).toAlgebra
    letI : IsLocalHom (algebraMap R (FrobMod R)) := by
      rw [RingHom.algebraMap_toAlgebra]
      exact frobModAlgebraMap_isLocalHom R p e
    Module.length (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField (FrobMod R)) =
      (Module.finrank (frobeniusPowerSubfield (IsLocalRing.ResidueField R) p)
        (IsLocalRing.ResidueField R)) ^ e := by
  classical
  let k := IsLocalRing.ResidueField R
  haveI : ExpChar R p := inferInstance
  haveI : ExpChar k p := inferInstance
  letI : Algebra R (FrobMod R) := (frobModAlgebraMap R p e).toAlgebra
  letI : IsLocalHom (algebraMap R (FrobMod R)) := by
    rw [RingHom.algebraMap_toAlgebra]
    exact frobModAlgebraMap_isLocalHom R p e
  letI : Algebra k (FrobMod k) := (frobModAlgebraMap k p e).toAlgebra
  have hfinB : (frobModAlgebraMap R p e).Finite := frobModAlgebraMap_finite (R := R) p e hF
  haveI : Module.Finite R (FrobMod R) := hfinB
  let lin := residue_frobMod_linearEquiv (R := R) p e
  haveI : Module.Finite k (IsLocalRing.ResidueField (FrobMod R)) := inferInstance
  haveI : Module.Finite k (FrobMod k) := Module.Finite.equiv lin
  rw [lin.length_eq, Module.length_eq_finrank k (FrobMod k)]
  exact_mod_cast finrank_frobMod_field (K := k) p e


set_option maxHeartbeats 1000000 in
lemma length_frobMod_tensor {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (p e : ℕ) [CharP R p] [CharP (IsLocalRing.ResidueField R) p] [Fact p.Prime]
    (hF : (frobenius R p).Finite) (J : Ideal R) :
    letI : Algebra R (FrobMod R) := (frobModAlgebraMap R p e).toAlgebra
    letI : IsLocalHom (algebraMap R (FrobMod R)) := by
      rw [RingHom.algebraMap_toAlgebra]
      exact frobModAlgebraMap_isLocalHom R p e
    Module.length R (TensorProduct R (FrobMod R) (R ⧸ J)) =
      Module.length R (R ⧸ J.map (iterateFrobenius R p e)) *
        (Module.finrank (frobeniusPowerSubfield (IsLocalRing.ResidueField R) p)
          (IsLocalRing.ResidueField R)) ^ e := by
  classical
  let B := FrobMod R
  let k := IsLocalRing.ResidueField R
  haveI : ExpChar R p := inferInstance
  letI : Algebra R B := (frobModAlgebraMap R p e).toAlgebra
  letI : IsLocalHom (algebraMap R B) := by
    rw [RingHom.algebraMap_toAlgebra]
    exact frobModAlgebraMap_isLocalHom R p e
  let M := TensorProduct R B (R ⧸ J)
  let U : B ≃+* R := frobModRingEquiv R
  have hlen_main := @IsLocalRing.length_restrictScalars R B M _ _ _ _ _ _ _ _ _ _
  -- compute B-length of M
  let J' : Ideal B := Ideal.map (algebraMap R B) J
  have hlin : (B ⧸ J') ≃ₗ[B] M :=
    (Algebra.TensorProduct.quotIdealMapEquivTensorQuot (A := R) B J).toLinearEquiv
  have hlenB : Module.length B M = Module.length B (B ⧸ J') := hlin.length_eq.symm
  have hJ' : J' = Ideal.map ((frobModRingEquiv R).symm.toRingHom)
      (J.map (iterateFrobenius R p e)) := by
    dsimp [J']
    have hφ : algebraMap R B =
        (frobModRingEquiv R).symm.toRingHom.comp (iterateFrobenius R p e) :=
      RingHom.algebraMap_toAlgebra _
    rw [hφ]
    exact (Ideal.map_map (iterateFrobenius R p e)
      (frobModRingEquiv R).symm.toRingHom).symm
  have hcomap : Ideal.comap (frobModRingEquiv R).symm.toRingHom J' =
      J.map (iterateFrobenius R p e) := by
    rw [hJ']
    rw [Ideal.comap_map_of_surjective ((frobModRingEquiv R).symm.toRingHom)
      (frobModRingEquiv R).symm.surjective]
    rw [Ideal.comap_bot_of_injective ((frobModRingEquiv R).symm.toRingHom)
      (frobModRingEquiv R).symm.injective]
    simp
  have hlenq : Module.length R (R ⧸ J.map (iterateFrobenius R p e)) =
      Module.length B (B ⧸ J') := by
    have h := length_quot_comap_eq (R := R) (S := B)
      ((frobModRingEquiv R).symm.toRingHom)
      (frobModRingEquiv R).symm.surjective J'
    rw [hcomap] at h
    exact h
  have hres : Module.length k (IsLocalRing.ResidueField B) =
      (Module.finrank (frobeniusPowerSubfield k p) k) ^ e :=
    residue_length_frobMod (R := R) p e hF
  rw [hlenB, ← hlenq, hres] at hlen_main
  -- need hlen_main lhs length R M matches goal
  exact hlen_main


-- ===== ideal sandwich =====
lemma multiset_map_prod_eq_prod_count {R α : Type*} [CommRing R] [Fintype α] [DecidableEq α]
    (m : Multiset α) (x : α → R) :
    (m.map x).prod = ∏ i : α, x i ^ Multiset.count i m := by
  rw [Finset.prod_multiset_map_count m x]
  rw [Finset.prod_subset (Finset.subset_univ m.toFinset)]
  intro i _ hnot
  have hc0 : Multiset.count i m = 0 := by
    rw [Multiset.count_eq_zero]
    intro hm
    exact hnot (Multiset.mem_toFinset.mpr hm)
  simp [hc0]

lemma sum_count_eq_card {α : Type*} [Fintype α] [DecidableEq α] (m : Multiset α) :
    ∑ i : α, Multiset.count i m = m.card := by
  rw [← Finset.sum_subset (Finset.subset_univ m.toFinset)]
  · exact Multiset.toFinset_sum_count_eq m
  · intro i _ hnot
    have hc0 : Multiset.count i m = 0 := by
      rw [Multiset.count_eq_zero]
      intro hm
      exact hnot (Multiset.mem_toFinset.mpr hm)
    simp [hc0]

lemma prod_pow_mem_ideal_pow {R : Type*} [CommRing R] {d : ℕ}
    (I : Ideal R) (f : Fin d → R) (hf : ∀ i, f i ∈ I) (b : Fin d → ℕ) :
    (∏ i, f i ^ b i) ∈ I ^ (∑ i, b i) := by
  have h : ∀ t : Finset (Fin d),
      (∏ i ∈ t, f i ^ b i) ∈ I ^ (∑ i ∈ t, b i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        have h1 : f a ^ b a ∈ I ^ b a := Ideal.pow_mem_pow (hf a) (b a)
        have h2 := Ideal.mul_mem_mul h1 ih
        rwa [← pow_add] at h2
  simpa using h Finset.univ

set_option maxHeartbeats 1000000 in
lemma frob_ideal_sandwich {R : Type u} [CommRing R] (p e : ℕ) [ExpChar R p]
    [Fact p.Prime] (d : ℕ) (x : Fin d → R) (n : ℕ) :
    let P := p ^ e
    let q := Ideal.span (Set.range x)
    q ^ (P * n + d * (P - 1)) ≤ (q ^ n).map (iterateFrobenius R p e) ∧
      (q ^ n).map (iterateFrobenius R p e) ≤ q ^ (P * n) := by
  classical
  let P := p ^ e
  let q := Ideal.span (Set.range x)
  have hPpos : 0 < P := pow_pos (Fact.out : p.Prime).pos e
  let q' := Ideal.span (Set.range fun i : Fin d => x i ^ P)
  have hqmap : q.map (iterateFrobenius R p e) = q' := by
    dsimp [q, q', P]
    rw [Ideal.map_span]
    congr 1
    ext y
    simp [Set.mem_image, Set.mem_range, iterateFrobenius_def]
  have hJ_eq : (q ^ n).map (iterateFrobenius R p e) = q' ^ n := by
    rw [Ideal.map_pow, hqmap]
  have hupper : (q ^ n).map (iterateFrobenius R p e) ≤ q ^ (P * n) := by
    rw [hJ_eq]
    have hle : q' ≤ q ^ P := by
      dsimp [q', q]
      rw [Ideal.span_le]
      rintro y ⟨i, rfl⟩
      exact Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) P
    have hpowle : ∀ m : ℕ, q' ^ m ≤ (q ^ P) ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
          rw [pow_succ, pow_succ]
          exact Ideal.mul_mono ih hle
    rw [pow_mul]
    exact hpowle n
  have hlower : q ^ (P * n + d * (P - 1)) ≤ (q ^ n).map (iterateFrobenius R p e) := by
    rw [hJ_eq]
    let N := P * n + d * (P - 1)
    have hN_span : q ^ N =
        Ideal.span (Set.range fun s : Sym (Fin d) N => (s.toMultiset.map x).prod) :=
      (span_monomials x N q rfl).symm
    rw [hN_span, Ideal.span_le]
    rintro y ⟨s, rfl⟩
    let a : Fin d → ℕ := fun i => Multiset.count i s.toMultiset
    let b : Fin d → ℕ := fun i => a i / P
    let r : Fin d → ℕ := fun i => a i % P
    have hM_eq : (s.toMultiset.map x).prod = ∏ i : Fin d, x i ^ a i :=
      multiset_map_prod_eq_prod_count s.toMultiset x
    have hcard : ∑ i : Fin d, a i = N := by
      dsimp [a]
      rw [sum_count_eq_card]
      exact Sym.card_coe
    have hN_eq : N = P * n + d * (P - 1) := rfl
    have hdecomp : ∀ i : Fin d, P * b i + r i = a i := by
      intro i
      dsimp [b, r]
      exact Nat.div_add_mod (a i) P
    have hRle : ∑ i : Fin d, r i ≤ d * (P - 1) := by
      have hrle : ∀ i : Fin d, r i ≤ P - 1 := by
        intro i
        dsimp [r]
        have := Nat.mod_lt (a i) hPpos
        omega
      calc ∑ i : Fin d, r i ≤ ∑ _i : Fin d, (P - 1) :=
            Finset.sum_le_sum (fun i _ => hrle i)
        _ = d * (P - 1) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
            simp
    have hsum_decomp : P * (∑ i : Fin d, b i) + (∑ i : Fin d, r i) = N := by
      calc P * (∑ i : Fin d, b i) + (∑ i : Fin d, r i)
          = (∑ i : Fin d, P * b i) + (∑ i : Fin d, r i) := by
              rw [Finset.mul_sum]
        _ = ∑ i : Fin d, (P * b i + r i) := by rw [Finset.sum_add_distrib]
        _ = ∑ i : Fin d, a i := Finset.sum_congr rfl (fun i _ => hdecomp i)
        _ = N := hcard
    have hsum_eq : P * (∑ i : Fin d, b i) + (∑ i : Fin d, r i) =
        P * n + d * (P - 1) := by
      rw [hsum_decomp, hN_eq]
    have hleR : P * n + (∑ i : Fin d, r i) ≤
        P * (∑ i : Fin d, b i) + (∑ i : Fin d, r i) := by
      calc P * n + (∑ i : Fin d, r i) ≤ P * n + d * (P - 1) :=
            Nat.add_le_add_left hRle (P * n)
        _ = P * (∑ i : Fin d, b i) + (∑ i : Fin d, r i) := hsum_eq.symm
    have hBge : n ≤ ∑ i : Fin d, b i :=
      Nat.le_of_mul_le_mul_left (le_of_add_le_add_right hleR) hPpos
    have hm_factor : (s.toMultiset.map x).prod =
        (∏ i : Fin d, (x i ^ P) ^ b i) * (∏ i : Fin d, x i ^ r i) := by
      rw [hM_eq]
      calc ∏ i : Fin d, x i ^ a i
          = ∏ i : Fin d, ((x i ^ P) ^ b i * x i ^ r i) := by
              apply Finset.prod_congr rfl
              intro i _
              rw [← hdecomp i, pow_add, pow_mul]
        _ = (∏ i : Fin d, (x i ^ P) ^ b i) * (∏ i : Fin d, x i ^ r i) := by
              rw [Finset.prod_mul_distrib]
    have hfirst : (∏ i : Fin d, (x i ^ P) ^ b i) ∈ q' ^ (∑ i : Fin d, b i) := by
      exact prod_pow_mem_ideal_pow (I := q') (f := fun i : Fin d => x i ^ P)
        (fun i => Ideal.subset_span ⟨i, rfl⟩) b
    have hfirstn : (∏ i : Fin d, (x i ^ P) ^ b i) ∈ q' ^ n :=
      (Ideal.pow_le_pow_right hBge) hfirst
    have hmem : (∏ i : Fin d, (x i ^ P) ^ b i) * (∏ i : Fin d, x i ^ r i) ∈ q' ^ n :=
      Ideal.mul_mem_right (∏ i : Fin d, x i ^ r i) (q' ^ n) hfirstn
    change (s.toMultiset.map x).prod ∈ (q' ^ n : Ideal R)
    rw [hm_factor]
    exact hmem
  exact ⟨hlower, hupper⟩


-- ===== length helpers =====
set_option maxHeartbeats 1000000 in
lemma linearEquiv_map_ideal_smul_top {R M N : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) (I : Ideal R) :
    Submodule.map e.toLinearMap (I • (⊤ : Submodule R M)) =
      I • (⊤ : Submodule R N) := by
  apply le_antisymm
  · rintro y ⟨x, hx, rfl⟩
    refine Submodule.smul_induction_on hx ?_ ?_
    · intro r hr n hn
      change (e : M →ₗ[R] N) (r • n) ∈ I • (⊤ : Submodule R N)
      rw [show (e : M →ₗ[R] N) (r • n) = r • (e : M →ₗ[R] N) n from map_smul _ r n]
      exact Submodule.smul_mem_smul hr trivial
    · intro x z ihx ihz
      change (e : M →ₗ[R] N) (x + z) ∈ I • (⊤ : Submodule R N)
      rw [map_add]
      exact Submodule.add_mem _ ihx ihz
  · intro y hy
    refine Submodule.smul_induction_on hy ?_ ?_
    · intro r hr n hn
      obtain ⟨x, hx⟩ := e.surjective n
      have hx' : (e : M →ₗ[R] N) x = n := hx
      apply Submodule.mem_map.mpr
      refine ⟨r • x, Submodule.smul_mem_smul hr trivial, ?_⟩
      change (e : M →ₗ[R] N) (r • x) = r • n
      rw [show (e : M →ₗ[R] N) (r • x) = r • (e : M →ₗ[R] N) x from map_smul _ r x, hx']
    · intro y z ihy ihz
      obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.mp ihy
      obtain ⟨b, hb, rfl⟩ := Submodule.mem_map.mp ihz
      exact Submodule.mem_map.mpr
        ⟨a + b, Submodule.add_mem _ ha hb, by rw [map_add]⟩

set_option maxHeartbeats 1000000 in
lemma length_quot_pi_smul_top {R : Type u} [CommRing R] (I : Ideal R) (ρ : ℕ) :
    Module.length R ((Fin ρ → R) ⧸ I • (⊤ : Submodule R (Fin ρ → R))) =
      (ρ : ℕ∞) * Module.length R (R ⧸ I) := by
  classical
  have hpi : I • (⊤ : Submodule R (Fin ρ → R)) =
      Submodule.pi Set.univ (fun _ : Fin ρ => (I : Submodule R R)) := by
    apply le_antisymm
    · rw [Submodule.smul_le]
      intro r hr v hv i hi
      have h1 : r * v i ∈ I := Ideal.mul_mem_right (v i) (I : Ideal R) hr
      simpa [Pi.smul_apply] using h1
    · intro f hf
      have hfi : ∀ i : Fin ρ, f i ∈ I := fun i => (Submodule.mem_pi.mp hf) i trivial
      have hsum : (∑ i : Fin ρ, f i • (Pi.single i (1 : R) : Fin ρ → R)) = f := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      rw [← hsum]
      refine Submodule.sum_mem _ ?_
      intro i _
      exact Submodule.smul_mem_smul (hfi i) trivial
  let eQ := Submodule.quotientPi (fun _ : Fin ρ => (I : Submodule R R))
  have hlen := eQ.length_eq
  calc Module.length R ((Fin ρ → R) ⧸ I • (⊤ : Submodule R (Fin ρ → R)))
      = Module.length R ((Fin ρ → R) ⧸
          Submodule.pi Set.univ (fun _ : Fin ρ => (I : Submodule R R))) := by
            rw [hpi]
    _ = Module.length R ((Fin ρ → R ⧸ I)) := hlen
    _ = (ρ : ℕ∞) * Module.length R (R ⧸ I) := by
          rw [Module.length_pi_of_fintype R (fun _ : Fin ρ => R ⧸ I)]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          change (ρ : ℕ) • Module.length R (R ⧸ I) = (ρ : ℕ∞) * Module.length R (R ⧸ I)
          rw [nsmul_eq_mul]


set_option maxHeartbeats 1000000 in
lemma length_quot_lower_of_submodule {R M : Type*} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    (I : Ideal R) (N : Submodule R M) (ρ : ℕ) (e : (Fin ρ → R) ≃ₗ[R] N) :
    ∃ c : ℕ, ∀ n : ℕ, c ≤ n →
      (ρ : ℕ∞) * Module.length R (R ⧸ I ^ (n - c)) ≤
        Module.length R (M ⧸ I ^ n • (⊤ : Submodule R M)) := by
  classical
  obtain ⟨c, hc⟩ := Ideal.exists_pow_inf_eq_pow_smul (M := M) I N
  refine ⟨c, fun n hn => ?_⟩
  let D := Fin ρ → R
  let P : Submodule R M := I ^ n • (⊤ : Submodule R M)
  let QN : Submodule R N := Submodule.comap N.subtype P
  let SN : Submodule R N := I ^ (n - c) • (⊤ : Submodule R N)
  have hleN : QN ≤ SN := by
    intro x hx
    have hxM : (x : M) ∈ I ^ (n - c) • N := by
      have hxMN : (x : M) ∈ P ⊓ N := ⟨hx, x.2⟩
      rw [show P = I ^ n • (⊤ : Submodule R M) from rfl, hc n hn] at hxMN
      exact (Submodule.smul_mono (le_refl (I ^ (n - c)))
        (inf_le_right : (I ^ c • (⊤ : Submodule R M) ⊓ N) ≤ N)) hxMN
    change x ∈ I ^ (n - c) • (⊤ : Submodule R N)
    rw [Submodule.mem_smul_top_iff]
    exact hxM
  have hlen_factor : Module.length R (N ⧸ SN) ≤ Module.length R (N ⧸ QN) :=
    Module.length_le_of_surjective (Submodule.factor hleN)
      (Submodule.factor_surjective hleN)
  let g : N ⧸ QN →ₗ[R] M ⧸ P := Submodule.mapQ QN P N.subtype le_rfl
  have hker : g.ker = ⊥ := by
    rw [Submodule.ker_mapQ]
    change Submodule.map (Submodule.mkQ QN) QN = ⊥
    apply le_antisymm
    · intro x hx
      rw [Submodule.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      rw [Submodule.mem_bot]
      exact (Submodule.Quotient.mk_eq_zero QN).mpr hy
    · exact bot_le
  have hinj : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot]
    exact hker
  have hlen_embed : Module.length R (N ⧸ QN) ≤
      Module.length R (M ⧸ P) :=
    Module.length_le_of_injective g hinj
  have hmap : Submodule.map (e : D →ₗ[R] N) (I ^ (n - c) • (⊤ : Submodule R D)) =
      SN := by
    exact linearEquiv_map_ideal_smul_top e (I ^ (n - c))
  let eQ : (D ⧸ I ^ (n - c) • (⊤ : Submodule R D)) ≃ₗ[R] (N ⧸ SN) :=
    Submodule.Quotient.equiv (I ^ (n - c) • (⊤ : Submodule R D)) SN e hmap
  have hlen_SN : Module.length R (N ⧸ SN) =
      (ρ : ℕ∞) * Module.length R (R ⧸ I ^ (n - c)) := by
    rw [← eQ.length_eq]
    exact length_quot_pi_smul_top (I ^ (n - c)) ρ
  calc (ρ : ℕ∞) * Module.length R (R ⧸ I ^ (n - c))
      = Module.length R (N ⧸ SN) := hlen_SN.symm
    _ ≤ Module.length R (N ⧸ QN) := hlen_factor
    _ ≤ Module.length R (M ⧸ P) := hlen_embed


-- ===== upper length bound with annihilator =====
set_option maxHeartbeats 1000000 in
lemma length_quot_add_span_add_le {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (q : Ideal R) (a : R) (ha : a ≠ 0) :
    ∃ k : ℕ, ∀ n : ℕ, k ≤ n →
      Module.length R (R ⧸ (Ideal.span {a} + q ^ n)) +
        Module.length R (R ⧸ q ^ (n - k)) ≤
      Module.length R (R ⧸ q ^ n) := by
  classical
  let A : Ideal R := Ideal.span {a}
  obtain ⟨k, hk⟩ := ar_ideal q A
  refine ⟨k, fun n hn => ?_⟩
  let IA : Submodule R ↥A := Submodule.comap A.subtype (q ^ n : Submodule R R)
  let SN : Submodule R ↥A := q ^ (n - k) • (⊤ : Submodule R ↥A)
  have hle_IA_SN : IA ≤ SN := by
    intro x hx
    have hxM : (x : R) ∈ (q ^ n ⊓ A : Ideal R) := ⟨hx, x.2⟩
    have hsub : (x : R) ∈ q ^ (n - k) * A := by
      rw [show q ^ n ⊓ A = q ^ (n - k) * (q ^ k ⊓ A) from hk n hn] at hxM
      exact (Ideal.mul_mono_right (inf_le_right : q ^ k ⊓ A ≤ A)) hxM
    change x ∈ q ^ (n - k) • (⊤ : Submodule R ↥A)
    rw [Submodule.mem_smul_top_iff]
    rw [show (q ^ (n - k) : Ideal R) • (A : Submodule R R) = q ^ (n - k) * A from
      Ideal.smul_eq_mul (q ^ (n - k)) A]
    exact hsub
  have hlen_factor : Module.length R (↥A ⧸ SN) ≤ Module.length R (↥A ⧸ IA) :=
    Module.length_le_of_surjective (Submodule.factor hle_IA_SN)
      (Submodule.factor_surjective hle_IA_SN)
  let aA : ↥A := ⟨a, Ideal.mem_span_singleton_self a⟩
  let mulA : R →ₗ[R] ↥A := LinearMap.toSpanSingleton R ↥A aA
  have hmulA_inj : Function.Injective mulA := by
    intro r1 r2 h
    have hval : r1 * a = r2 * a := by
      have := congrArg Subtype.val h
      simpa [mulA, aA, LinearMap.toSpanSingleton_apply, smul_eq_mul] using this
    exact mul_right_cancel₀ ha hval
  have hmulA_surj : Function.Surjective mulA := by
    intro y
    have hy : (y : R) ∈ Ideal.span {a} := y.2
    rw [Ideal.mem_span_singleton'] at hy
    obtain ⟨r, hr⟩ := hy
    refine ⟨r, ?_⟩
    apply Subtype.ext
    simpa [mulA, LinearMap.toSpanSingleton_apply, aA, smul_eq_mul] using hr
  let eA : R ≃ₗ[R] ↥A := LinearEquiv.ofBijective mulA ⟨hmulA_inj, hmulA_surj⟩
  have hmapA : Submodule.map (eA : R →ₗ[R] ↥A)
      (q ^ (n - k) • (⊤ : Submodule R R)) = SN := by
    exact linearEquiv_map_ideal_smul_top eA (q ^ (n - k))
  let eQA : (R ⧸ q ^ (n - k) • (⊤ : Submodule R R)) ≃ₗ[R] (↥A ⧸ SN) :=
    Submodule.Quotient.equiv (q ^ (n - k) • (⊤ : Submodule R R)) SN eA hmapA
  have hsmul_top : q ^ (n - k) • (⊤ : Submodule R R) = (q ^ (n - k) : Ideal R) := by
    rw [Ideal.smul_eq_mul]
    simp
  have hlen_R_SN : Module.length R (↥A ⧸ SN) = Module.length R (R ⧸ q ^ (n - k)) := by
    rw [← eQA.length_eq, hsmul_top]
  have hlen_ge : Module.length R (R ⧸ q ^ (n - k)) ≤
      Module.length R (↥A ⧸ IA) := by
    rw [← hlen_R_SN]
    exact hlen_factor
  let B : Ideal R := A + q ^ n
  have hleQ : (q ^ n : Ideal R) ≤ B := by
    dsimp [B]
    exact le_sup_right
  let g : (R ⧸ q ^ n) →ₗ[R] (R ⧸ B) := Submodule.factor hleQ
  have hg_surj : Function.Surjective g := Submodule.factor_surjective hleQ
  have hker_g : LinearMap.ker g =
      Submodule.map (Submodule.mkQ (q ^ n : Submodule R R)) (B : Submodule R R) := by
    dsimp [g, Submodule.factor]
    rw [Submodule.ker_mapQ]
    simp
  let f : ↥A →ₗ[R] (R ⧸ q ^ n) :=
    (Submodule.mkQ (q ^ n : Submodule R R)).comp A.subtype
  have hker_f : f.ker = IA := by
    dsimp [f, IA]
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  have hrange_f : f.range = LinearMap.ker g := by
    apply le_antisymm
    · rw [LinearMap.range_eq_map]
      intro x hx
      rw [Submodule.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      rw [hker_g]
      exact Submodule.mem_map.mpr
        ⟨(y : R), Submodule.mem_sup_left y.2, rfl⟩
    · intro x hx
      rw [hker_g, Submodule.mem_map] at hx
      obtain ⟨b, hb, rfl⟩ := hx
      have hb' : b ∈ A ⊔ (q ^ n : Ideal R) := by
        rw [← Ideal.add_eq_sup]; exact hb
      rw [Submodule.mem_sup] at hb'
      obtain ⟨a1, ha1, q1, hq1, hsum⟩ := hb'
      rw [LinearMap.mem_range]
      refine ⟨⟨a1, ha1⟩, ?_⟩
      have hqzero : (Submodule.mkQ (q ^ n : Submodule R R)) q1 = 0 := by
        change Submodule.Quotient.mk (p := (q ^ n : Submodule R R)) q1 = 0
        exact (Submodule.Quotient.mk_eq_zero _).mpr hq1
      rw [← hsum]
      change (Submodule.mkQ (q ^ n : Submodule R R)) a1 =
        (Submodule.mkQ (q ^ n : Submodule R R)) (a1 + q1)
      rw [map_add, hqzero, add_zero]
  have hlen_ker : Module.length R (↥(LinearMap.ker g)) =
      Module.length R (↥A ⧸ IA) := by
    have h1 : Module.length R (↥A ⧸ IA) = Module.length R (↥A ⧸ f.ker) := by
      rw [hker_f]
    have h2 : Module.length R (↥A ⧸ f.ker) = Module.length R (↥f.range) :=
      (LinearMap.quotKerEquivRange f).length_eq
    have h3 : Module.length R (↥f.range) = Module.length R (↥(LinearMap.ker g)) := by
      rw [hrange_f]
    exact (h1.trans (h2.trans h3)).symm
  have hsplit := Module.length_eq_add_of_exact (LinearMap.ker g).subtype g
    (Submodule.subtype_injective _) hg_surj (LinearMap.exact_subtype_ker_map g)
  have hsplit' : Module.length R (R ⧸ q ^ n) =
      Module.length R (↥A ⧸ IA) + Module.length R (R ⧸ B) := by
    rw [← hlen_ker]
    exact hsplit
  have hplus : Module.length R (R ⧸ q ^ (n - k)) +
        Module.length R (R ⧸ B) ≤
      Module.length R (↥A ⧸ IA) + Module.length R (R ⧸ B) :=
    add_le_add hlen_ge (le_refl (Module.length R (R ⧸ B)))
  calc Module.length R (R ⧸ (Ideal.span {a} + q ^ n)) +
        Module.length R (R ⧸ q ^ (n - k))
      = Module.length R (R ⧸ q ^ (n - k)) + Module.length R (R ⧸ B) := by
          dsimp [B, A]
          rw [add_comm]
    _ ≤ Module.length R (↥A ⧸ IA) + Module.length R (R ⧸ B) := hplus
    _ = Module.length R (R ⧸ q ^ n) := hsplit'.symm


-- ===== generic upper bound for quotient by annihilated submodule =====
set_option maxHeartbeats 1000000 in
lemma length_quot_upper_of_annihilated {R M : Type u} [CommRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    (N : Submodule R M) (a : R) (haN : ∀ x : M, a • x ∈ N) :
    ∃ m : ℕ, ∀ (I : Ideal R),
      Module.length R (M ⧸ (N ⊔ I • (⊤ : Submodule R M))) ≤
        (m : ℕ∞) * Module.length R (R ⧸ (Ideal.span {a} + I)) := by
  classical
  obtain ⟨m, t, ht⟩ := Module.Finite.exists_fin (R := R) (M := M ⧸ N)
  choose x hx using fun i : Fin m => Submodule.Quotient.mk_surjective N (t i)
  refine ⟨m, fun I => ?_⟩
  let Qbar : Submodule R M := N ⊔ I • (⊤ : Submodule R M)
  let y : Fin m → M ⧸ Qbar := fun i => Submodule.Quotient.mk (x i)
  have hann : ∀ r ∈ (Ideal.span {a} + I : Ideal R), ∀ w : M ⧸ Qbar, r • w = 0 := by
    intro r hr w
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective Qbar w
    have hr' : r ∈ (Ideal.span {a} : Submodule R R) ⊔ (I : Submodule R R) := by
      rw [← Ideal.add_eq_sup]; exact hr
    rw [Submodule.mem_sup] at hr'
    obtain ⟨r1, hr1, r2, hr2, hsum⟩ := hr'
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hr1
    have h1mem : r1 • z ∈ N := by
      rw [← hs, mul_smul]
      exact Submodule.smul_mem N s (haN z)
    have h2mem : r2 • z ∈ I • (⊤ : Submodule R M) :=
      Submodule.smul_mem_smul hr2 trivial
    have htotal : (r1 • z + r2 • z) ∈ Qbar :=
      Submodule.add_mem Qbar (Submodule.mem_sup_left h1mem)
        (Submodule.mem_sup_right h2mem)
    have hzmk : r • Submodule.Quotient.mk (p := Qbar) z =
        Submodule.Quotient.mk (p := Qbar) (r • z) :=
      (Submodule.Quotient.mk_smul (p := Qbar) (S := R) r z).symm
    rw [hzmk, ← hsum, add_smul]
    exact (Submodule.Quotient.mk_eq_zero Qbar).mpr htotal
  have hspan : Submodule.span R (Set.range y) = ⊤ := by
    rw [eq_top_iff]
    intro w hw
    obtain ⟨z0, rfl⟩ := Submodule.Quotient.mk_surjective Qbar w
    have hzN : (Submodule.mkQ N) z0 ∈ Submodule.span R (Set.range t) := by
      rw [ht]; trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at hzN
    obtain ⟨c, hc⟩ := hzN
    have hsumN : (Submodule.mkQ N) (∑ i : Fin m, c i • x i) =
        ∑ i : Fin m, c i • t i := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul, Submodule.mkQ_apply]
      rw [hx i]
    have hmemN : (∑ i : Fin m, c i • x i) - z0 ∈ N := by
      rw [← Submodule.Quotient.mk_eq_zero N]
      change (Submodule.mkQ N) ((∑ i : Fin m, c i • x i) - z0) = 0
      rw [map_sub, hsumN, hc, sub_self]
    have hmemQbar : (∑ i : Fin m, c i • x i) - z0 ∈ Qbar :=
      Submodule.mem_sup_left hmemN
    have hsumQ : (Submodule.mkQ Qbar) (∑ i : Fin m, c i • x i) =
        ∑ i : Fin m, c i • y i := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul]
      rfl
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨c, ?_⟩
    rw [← hsumQ]
    change (Submodule.mkQ Qbar) (∑ i : Fin m, c i • x i) =
      (Submodule.mkQ Qbar) z0
    have hzero : (Submodule.mkQ Qbar) ((∑ i : Fin m, c i • x i) - z0) = 0 := by
      change Submodule.Quotient.mk ((∑ i : Fin m, c i • x i) - z0) = 0
      exact (Submodule.Quotient.mk_eq_zero Qbar).mpr hmemQbar
    rw [map_sub] at hzero
    exact sub_eq_zero.mp hzero
  have hlen := length_le_card_mul_length_quot hann y hspan
  simpa using hlen


set_option maxHeartbeats 1000000 in
lemma length_quot_eq_add_submodule {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (Q N : Submodule R M) :
    Module.length R (M ⧸ Q) =
      Module.length R (N ⧸ Submodule.comap N.subtype Q) +
      Module.length R (M ⧸ (N ⊔ Q)) := by
  classical
  let QN : Submodule R N := Submodule.comap N.subtype Q
  have hle : Q ≤ N ⊔ Q := le_sup_right
  let g : M ⧸ Q →ₗ[R] M ⧸ (N ⊔ Q) := Submodule.factor hle
  have hg_surj : Function.Surjective g := Submodule.factor_surjective hle
  have hker_g : LinearMap.ker g =
      Submodule.map (Submodule.mkQ Q) (N ⊔ Q) := by
    dsimp [g, Submodule.factor]
    rw [Submodule.ker_mapQ]
    simp
  let f : N →ₗ[R] M ⧸ Q := (Submodule.mkQ Q).comp N.subtype
  have hker_f : f.ker = QN := by
    dsimp [f, QN]
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  have hrange_f : f.range = LinearMap.ker g := by
    apply le_antisymm
    · intro x hx
      rw [LinearMap.mem_range] at hx
      obtain ⟨y, rfl⟩ := hx
      rw [hker_g]
      exact Submodule.mem_map.mpr
        ⟨(y : M), Submodule.mem_sup_left y.2, rfl⟩
    · intro x hx
      rw [hker_g, Submodule.mem_map] at hx
      obtain ⟨b, hb, rfl⟩ := hx
      rw [Submodule.mem_sup] at hb
      obtain ⟨n, hn, q, hq, hsum⟩ := hb
      rw [LinearMap.mem_range]
      refine ⟨⟨n, hn⟩, ?_⟩
      have hqzero : (Submodule.mkQ Q) q = 0 := by
        change Submodule.Quotient.mk (p := Q) q = 0
        exact (Submodule.Quotient.mk_eq_zero Q).mpr hq
      rw [← hsum]
      change (Submodule.mkQ Q) n = (Submodule.mkQ Q) (n + q)
      rw [map_add, hqzero, add_zero]
  have hlen_ker : Module.length R (↥(LinearMap.ker g)) =
      Module.length R (N ⧸ QN) := by
    have h1 : Module.length R (N ⧸ QN) = Module.length R (N ⧸ f.ker) := by
      rw [hker_f]
    have h2 : Module.length R (N ⧸ f.ker) = Module.length R (↥f.range) :=
      (LinearMap.quotKerEquivRange f).length_eq
    have h3 : Module.length R (↥f.range) = Module.length R (↥(LinearMap.ker g)) := by
      rw [hrange_f]
    exact (h1.trans (h2.trans h3)).symm
  have hsplit := Module.length_eq_add_of_exact (LinearMap.ker g).subtype g
    (Submodule.subtype_injective _) hg_surj (LinearMap.exact_subtype_ker_map g)
  rw [← hlen_ker]
  exact hsplit


-- ===== injective lift of generic rank =====
set_option maxHeartbeats 1000000 in
lemma exists_injective_finrank_lift {R K B : Type u} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] [AddCommGroup B] [Module R B]
    [Module.Finite R B] [Module.IsTorsionFree R B] :
    ∃ (φ : (Fin (Module.finrank K (TensorProduct R K B)) → R) →ₗ[R] B),
      Function.Injective φ ∧ Module.IsTorsion R (B ⧸ LinearMap.range φ) := by
  classical
  let ρ := Module.finrank K (TensorProduct R K B)
  let β : Module.Basis (Fin ρ) K (TensorProduct R K B) :=
    Module.finBasis K (TensorProduct R K B)
  let f : B →ₗ[R] TensorProduct R K B := (TensorProduct.mk R K B) 1
  haveI : IsLocalizedModule (nonZeroDivisors R) f :=
    IsLocalization.tensorProduct_isLocalizedModule (nonZeroDivisors R) K
  choose p hp using fun j : Fin ρ =>
    IsLocalizedModule.mk'_surjective (nonZeroDivisors R) f (β j)
  let b : Fin ρ → B := fun j => (p j).1
  let s : Fin ρ → nonZeroDivisors R := fun j => (p j).2
  have hbs : ∀ j : Fin ρ, IsLocalizedModule.mk' f (b j) (s j) = β j := fun j => hp j
  have hsb : ∀ j : Fin ρ, f (b j) = (s j : R) • β j := by
    intro j
    have h := (IsLocalizedModule.mk'_eq_iff (f := f)).mp (hbs j)
    simpa [Submonoid.smul_def] using h
  let dS : nonZeroDivisors R := ∏ j : Fin ρ, s j
  let D : R := (dS : R)
  let c : Fin ρ → B := fun j =>
    (∏ l ∈ Finset.univ.erase j, (s l : R)) • b j
  have hD_eq : ∀ j : Fin ρ, D =
      (∏ l ∈ Finset.univ.erase j, (s l : R)) * (s j : R) := by
    intro j
    dsimp [D, dS]
    rw [Submonoid.coe_finsetProd]
    exact (Finset.prod_erase_mul Finset.univ (fun l => (s l : R))
      (Finset.mem_univ j)).symm
  have hD_ne : D ≠ 0 := by
    dsimp [D]
    exact nonZeroDivisors.coe_ne_zero dS
  have hf_smul : ∀ (r : R) (x : B), f (r • x) = (algebraMap R K r) • f x := by
    intro r x
    rw [LinearMap.map_smul]
    exact (IsScalarTower.algebraMap_smul K r (f x)).symm
  have hc_tensor : ∀ j : Fin ρ, f (c j) = (algebraMap R K D) • β j := by
    intro j
    have hc_apply : f (c j) =
        (∏ l ∈ Finset.univ.erase j, (s l : R)) • f (b j) := by
      dsimp [c]
      rw [LinearMap.map_smul]
    rw [hc_apply, hsb j, smul_smul, ← hD_eq j]
    exact (IsScalarTower.algebraMap_smul K D (β j)).symm
  let φ : (Fin ρ → R) →ₗ[R] B := Fintype.linearCombination R c
  have hφ_apply : ∀ x : Fin ρ → R, φ x = ∑ j, x j • c j := by
    intro x
    exact Fintype.linearCombination_apply R c x
  have hφ_ker_zero : ∀ x : Fin ρ → R, φ x = 0 → x = 0 := by
    intro x hx0
    have hφx : φ x = ∑ j : Fin ρ, x j • c j := hφ_apply x
    have hf_sum : f (φ x) =
        ∑ j : Fin ρ, (algebraMap R K (x j)) • f (c j) := by
      rw [hφx, map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [LinearMap.map_smul]
      exact (IsScalarTower.algebraMap_smul K (x j) (f (c j))).symm
    have hzero : ∑ j : Fin ρ, (algebraMap R K (x j)) • f (c j) = 0 := by
      rw [← hf_sum, hx0, map_zero]
    have hzero2 : ∑ j : Fin ρ,
        (algebraMap R K (x j) * algebraMap R K D) • β j = 0 := by
      calc ∑ j : Fin ρ, (algebraMap R K (x j) * algebraMap R K D) • β j
          = ∑ j : Fin ρ, (algebraMap R K (x j)) • ((algebraMap R K D) • β j) := by
              apply Finset.sum_congr rfl
              intro j _
              rw [smul_smul]
        _ = ∑ j : Fin ρ, (algebraMap R K (x j)) • f (c j) := by
              apply Finset.sum_congr rfl
              intro j _
              rw [← hc_tensor j]
        _ = 0 := hzero
    have hcoeff := (Fintype.linearIndependent_iff.mp β.linearIndependent)
      (fun j => algebraMap R K (x j) * algebraMap R K D) hzero2
    have hDmap : algebraMap R K D ≠ 0 := IsFractionRing.to_map_eq_zero_iff.not.mpr hD_ne
    funext j
    have hxj : algebraMap R K (x j) = 0 := by
      exact (mul_eq_zero.mp (hcoeff j)).resolve_right hDmap
    exact IsFractionRing.to_map_eq_zero_iff.mp hxj
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    have hsub : φ (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hzero := hφ_ker_zero (x - y) hsub
    exact sub_eq_zero.mp hzero
  refine ⟨φ, hφ_inj, ?_⟩
  intro w
  obtain ⟨b0, rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range φ) w
  let eD : K := algebraMap R K D
  have heD : eD ≠ 0 := IsFractionRing.to_map_eq_zero_iff.not.mpr hD_ne
  let ac : Fin ρ → K := fun j => β.repr (f b0) j
  have hrepr : ∑ j : Fin ρ, ac j • β j = f b0 := β.sum_repr (f b0)
  have hsurj2 : ∀ j : Fin ρ, ∃ q : R × nonZeroDivisors R,
      (ac j * eD⁻¹) * algebraMap R K (q.2 : R) = algebraMap R K q.1 := by
    intro j
    exact IsLocalization.surj (nonZeroDivisors R) (ac j * eD⁻¹)
  choose q2 hq2 using hsurj2
  let x2 : Fin ρ → R := fun j => (q2 j).1
  let s2 : Fin ρ → nonZeroDivisors R := fun j => (q2 j).2
  have hfrac : ∀ j : Fin ρ,
      (ac j * eD⁻¹) * algebraMap R K (s2 j : R) = algebraMap R K (x2 j) := hq2
  let d2S : nonZeroDivisors R := ∏ j : Fin ρ, s2 j
  let d2 : R := (d2S : R)
  let yv : Fin ρ → R := fun j =>
    x2 j * ∏ l ∈ Finset.univ.erase j, (s2 l : R)
  have hd2_eq : ∀ j : Fin ρ, d2 =
      (∏ l ∈ Finset.univ.erase j, (s2 l : R)) * (s2 j : R) := by
    intro j
    dsimp [d2, d2S]
    rw [Submonoid.coe_finsetProd]
    exact (Finset.prod_erase_mul Finset.univ (fun l => (s2 l : R))
      (Finset.mem_univ j)).symm
  have hrel : ∀ j : Fin ρ, algebraMap R K (yv j) * eD =
      algebraMap R K d2 * ac j := by
    intro j
    let rest : R := ∏ l ∈ Finset.univ.erase j, (s2 l : R)
    have hrestmap : algebraMap R K rest =
        ∏ l ∈ Finset.univ.erase j, algebraMap R K (s2 l : R) := by
      dsimp [rest]
      rw [map_prod]
    have hd2map : algebraMap R K d2 =
        algebraMap R K (s2 j : R) * algebraMap R K rest := by
      rw [hd2_eq j, map_mul, mul_comm (algebraMap R K (s2 j : R))]
    have hfracj := hfrac j
    calc algebraMap R K (yv j) * eD
        = (algebraMap R K (x2 j) * algebraMap R K rest) * eD := by
            dsimp [yv, rest]
            rw [map_mul, mul_assoc]
      _ = (((ac j * eD⁻¹) * algebraMap R K (s2 j : R)) * algebraMap R K rest) * eD := by
            rw [hfracj]
      _ = (ac j * eD⁻¹) * (algebraMap R K (s2 j : R) * algebraMap R K rest) * eD := by
            ring
      _ = (ac j * eD⁻¹) * algebraMap R K d2 * eD := by
            rw [hd2map]
      _ = algebraMap R K d2 * ac j := by
            field_simp [heD]
  have hd2_repr : (algebraMap R K d2) • f b0 =
      ∑ j : Fin ρ, (algebraMap R K (yv j)) • f (c j) := by
    rw [← hrepr, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    calc (algebraMap R K d2) • (ac j • β j)
        = (algebraMap R K d2 * ac j) • β j := by rw [smul_smul]
      _ = ((algebraMap R K (yv j)) * eD) • β j := by rw [← hrel j]
      _ = (algebraMap R K (yv j)) • (eD • β j) := by rw [smul_smul]
      _ = (algebraMap R K (yv j)) • f (c j) := by rw [← hc_tensor j]
  have hfd2 : f (d2 • b0) =
      ∑ j : Fin ρ, (algebraMap R K (yv j)) • f (c j) := by
    rw [hf_smul, hd2_repr]
  have hfφy : f (φ yv) =
      ∑ j : Fin ρ, (algebraMap R K (yv j)) • f (c j) := by
    rw [hφ_apply, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [LinearMap.map_smul]
    exact (IsScalarTower.algebraMap_smul K (yv j) (f (c j))).symm
  have hzero_f : f (d2 • b0 - φ yv) = 0 := by
    rw [map_sub, hfd2, hfφy, sub_self]
  obtain ⟨t, ht⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors R) f).mp hzero_f
  have hmem : ((t : R) * d2) • b0 ∈ LinearMap.range φ := by
    have hsmul : (t : R) • (d2 • b0 - φ yv) = 0 := ht
    rw [smul_sub] at hsmul
    have heq : (t : R) • (d2 • b0) = (t : R) • φ yv := sub_eq_zero.mp hsmul
    have hsmulφ : (t : R) • φ yv = φ ((t : R) • yv) :=
      (LinearMap.map_smul φ (t : R) yv).symm
    rw [show ((t : R) * d2) • b0 = (t : R) • (d2 • b0) from (mul_smul (t : R) d2 b0),
      heq, hsmulφ]
    exact LinearMap.mem_range_self φ ((t : R) • yv)
  refine ⟨t * d2S, ?_⟩
  change (((t : R) * d2)) • Submodule.Quotient.mk (p := LinearMap.range φ) b0 = 0
  rw [← Submodule.Quotient.mk_smul (p := LinearMap.range φ) (S := R)
    (((t : R) * d2)) b0]
  exact (Submodule.Quotient.mk_eq_zero (LinearMap.range φ)).mpr hmem


-- ===== d = 0 field degree comparisons =====
lemma subfield_frobPower_relfinrank_ringEquiv {F F' : Type u} [Field F] [Field F']
    (p : ℕ) [ExpChar F p] [ExpChar F' p] (e : F ≃+* F')
    (he : ∀ x : F, e (frobenius F p x) = frobenius F' p (e x)) :
    Subfield.relfinrank (frobeniusPowerSubfield F p) ⊤ =
      Subfield.relfinrank (frobeniusPowerSubfield F' p) ⊤ := by
  have hmap : (frobeniusPowerSubfield F p).map e.toRingHom =
      frobeniusPowerSubfield F' p := by
    ext y
    constructor
    · intro hy
      rw [Subfield.mem_map] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      dsimp [frobeniusPowerSubfield] at hx ⊢
      rw [RingHom.mem_fieldRange] at hx ⊢
      obtain ⟨z, rfl⟩ := hx
      exact ⟨e z, by rw [he z]⟩
    · intro hy
      rw [Subfield.mem_map]
      dsimp [frobeniusPowerSubfield] at hy ⊢
      rw [RingHom.mem_fieldRange] at hy
      obtain ⟨w, rfl⟩ := hy
      obtain ⟨z, rfl⟩ := e.surjective w
      refine ⟨frobenius F p z, ?_, ?_⟩
      · rw [RingHom.mem_fieldRange]
        exact ⟨z, rfl⟩
      · rw [he z]
  have htop : (⊤ : Subfield F).map e.toRingHom = ⊤ := by
    ext y
    constructor
    · intro _; trivial
    · intro _
      rw [Subfield.mem_map]
      obtain ⟨x, rfl⟩ := e.surjective y
      exact ⟨x, trivial, rfl⟩
  have hrel := Subfield.relfinrank_map_map (frobeniusPowerSubfield F p)
    (⊤ : Subfield F) e.toRingHom
  rw [hmap, htop] at hrel
  exact hrel.symm

lemma finrank_frobPower_eq_of_ringEquiv {F F' : Type u} [Field F] [Field F']
    (p : ℕ) [ExpChar F p] [ExpChar F' p] (e : F ≃+* F')
    (he : ∀ x : F, e (frobenius F p x) = frobenius F' p (e x)) :
    Module.finrank (frobeniusPowerSubfield F p) F =
      Module.finrank (frobeniusPowerSubfield F' p) F' := by
  have hrel := subfield_frobPower_relfinrank_ringEquiv p e he
  rw [← Subfield.relfinrank_top_right (frobeniusPowerSubfield F p),
    hrel, Subfield.relfinrank_top_right (frobeniusPowerSubfield F' p)]

lemma frobMod_isTorsionFree {R : Type u} [CommRing R] [IsDomain R]
    (p e : ℕ) [ExpChar R p] [Fact p.Prime] :
    letI : Algebra R (FrobMod R) := (frobModAlgebraMap R p e).toAlgebra
    Module.IsTorsionFree R (FrobMod R) := by
  letI : Algebra R (FrobMod R) := (frobModAlgebraMap R p e).toAlgebra
  refine Module.IsTorsionFree.of_smul_eq_zero fun r m h => ?_
  have hval : frobModRingEquiv R (r • m) = 0 := by rw [h, map_zero]
  have hsmul : frobModRingEquiv R (r • m) =
      r ^ p ^ e * frobModRingEquiv R m := by
    rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, map_mul,
      frobModRingEquiv_frobModAlgebraMap, iterateFrobenius_def]
  rw [hsmul] at hval
  rcases mul_eq_zero.mp hval with hp | hm
  · left
    exact eq_zero_of_pow_eq_zero hp
  · right
    apply (frobModRingEquiv R).injective
    rw [hm, map_zero]


lemma length_tensor_eq_length_quot_smul {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    (J : Ideal R) :
    Module.length R (TensorProduct R B (R ⧸ J)) =
      Module.length R (B ⧸ J • (⊤ : Submodule R B)) := by
  let e1 : TensorProduct R B (R ⧸ J) ≃ₗ[R] TensorProduct R (R ⧸ J) B :=
    TensorProduct.comm R B (R ⧸ J)
  let e2 : TensorProduct R (R ⧸ J) B ≃ₗ[R] B ⧸ J • (⊤ : Submodule R B) :=
    TensorProduct.quotTensorEquivQuotSMul B J
  exact (e1.trans e2).length_eq

set_option maxHeartbeats 1000000 in
lemma length_comap_smul_top_le {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (N : Submodule R M) (I : Ideal R) (ρ : ℕ) (e : (Fin ρ → R) ≃ₗ[R] N) :
    Module.length R (N ⧸ Submodule.comap N.subtype (I • (⊤ : Submodule R M))) ≤
      (ρ : ℕ∞) * Module.length R (R ⧸ I) := by
  let Q : Submodule R N := Submodule.comap N.subtype (I • (⊤ : Submodule R M))
  let P : Submodule R N := I • (⊤ : Submodule R N)
  have hle : P ≤ Q := by
    intro x hx
    change x ∈ I • (⊤ : Submodule R N) at hx
    rw [Submodule.mem_smul_top_iff] at hx
    change (x : M) ∈ I • (⊤ : Submodule R M)
    exact (Submodule.smul_mono (le_refl I) (le_top : N ≤ (⊤ : Submodule R M))) hx
  have hfactor : Module.length R (N ⧸ Q) ≤ Module.length R (N ⧸ P) :=
    Module.length_le_of_surjective (Submodule.factor hle)
      (Submodule.factor_surjective hle)
  have hmap : Submodule.map (e : (Fin ρ → R) →ₗ[R] N)
      (I • (⊤ : Submodule R (Fin ρ → R))) = P := by
    exact linearEquiv_map_ideal_smul_top e I
  let eQ : ((Fin ρ → R) ⧸ I • (⊤ : Submodule R (Fin ρ → R))) ≃ₗ[R] (N ⧸ P) :=
    Submodule.Quotient.equiv (I • (⊤ : Submodule R (Fin ρ → R))) P e hmap
  have hlenP : Module.length R (N ⧸ P) = (ρ : ℕ∞) * Module.length R (R ⧸ I) := by
    rw [← eQ.length_eq]
    exact length_quot_pi_smul_top I ρ
  rw [← hlenP]
  exact hfactor


-- ===== elementary analytic limits =====
lemma tendsto_nat_sub_div (c : ℕ) :
    Filter.Tendsto (fun n : ℕ => ((n - c : ℕ) : ℝ) / (n : ℝ))
      Filter.atTop (nhds 1) := by
  have hbase := tendsto_add_mul_div_add_mul_atTop_nhds (-(c : ℝ)) 0 1
    (d := 1) one_ne_zero
  -- hbase : Tendsto (fun k => (-c + 1*k)/(0+1*k)) atTop (nhds (1/1))
  have hlim : Filter.Tendsto
      (fun k : ℕ => (-(c : ℝ) + 1 * (k : ℝ)) / (0 + 1 * (k : ℝ)))
      Filter.atTop (nhds (1 : ℝ)) := by
    simpa using hbase
  refine Filter.Tendsto.congr' ?_ hlim
  filter_upwards [Filter.eventually_ge_atTop (max c 1)] with n hn
  have hcn : c ≤ n := le_trans (le_max_left c 1) hn
  have h1n : 1 ≤ n := le_trans (le_max_right c 1) hn
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [Nat.cast_sub hcn]
  field_simp [hnR]
  ring

lemma tendsto_nat_affine_div (P D : ℕ) :
    Filter.Tendsto (fun n : ℕ => ((P * n + D : ℕ) : ℝ) / (n : ℝ))
      Filter.atTop (nhds (P : ℝ)) := by
  have hbase := tendsto_add_mul_div_add_mul_atTop_nhds (D : ℝ) 0 (P : ℝ)
    (d := 1) one_ne_zero
  have hlim : Filter.Tendsto
      (fun k : ℕ => ((D : ℝ) + (P : ℝ) * (k : ℝ)) / (0 + 1 * (k : ℝ)))
      Filter.atTop (nhds (P : ℝ)) := by
    simpa using hbase
  refine Filter.Tendsto.congr' ?_ hlim
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hcast : ((P * n + D : ℕ) : ℝ) = (P : ℝ) * (n : ℝ) + (D : ℝ) := by
    push_cast; ring
  rw [hcast]
  field_simp [hnR]
  ring

lemma analytic_lim1 {A B C1 C2 : ℝ} {P d c D : ℕ}
    (hineq : ∀ᶠ n : ℕ in Filter.atTop,
      A * C1 * (((n - c : ℕ) : ℝ) ^ d) ≤
        B * C2 * (((P * n + D : ℕ) : ℝ) ^ d)) :
    A * C1 ≤ B * C2 * (P : ℝ) ^ d := by
  let f : ℕ → ℝ := fun n =>
    A * C1 * ((((n - c : ℕ) : ℝ) / (n : ℝ)) ^ d)
  let g : ℕ → ℝ := fun n =>
    B * C2 * ((((P * n + D : ℕ) : ℝ) / (n : ℝ)) ^ d)
  have hratio1 := (tendsto_nat_sub_div c).pow d
  have hratio2 := (tendsto_nat_affine_div P D).pow d
  have hf_lim : Filter.Tendsto f Filter.atTop (nhds (A * C1)) := by
    have := (tendsto_const_nhds (x := A * C1)).mul hratio1
    simpa [f, one_pow] using this
  have hg_lim : Filter.Tendsto g Filter.atTop
      (nhds (B * C2 * (P : ℝ) ^ d)) := by
    have := (tendsto_const_nhds (x := B * C2)).mul hratio2
    simpa [g] using this
  refine le_of_tendsto_of_tendsto hf_lim hg_lim ?_
  filter_upwards [hineq, Filter.eventually_ge_atTop 1] with n hn h1
  have hnRpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hndpos : (0 : ℝ) < (n : ℝ) ^ d := pow_pos hnRpos d
  have hdiv := div_le_div_of_nonneg_right hn hndpos.le
  dsimp [f, g]
  -- rewrite both sides using div_pow
  have hx : ((((n - c : ℕ) : ℝ) / (n : ℝ)) ^ d) =
      (((n - c : ℕ) : ℝ) ^ d) / ((n : ℝ) ^ d) := by rw [div_pow]
  have hy : ((((P * n + D : ℕ) : ℝ) / (n : ℝ)) ^ d) =
      (((P * n + D : ℕ) : ℝ) ^ d) / ((n : ℝ) ^ d) := by rw [div_pow]
  rw [hx, hy]
  have hleft : A * C1 * ((((n - c : ℕ) : ℝ) ^ d) / ((n : ℝ) ^ d)) =
      (A * C1 * (((n - c : ℕ) : ℝ) ^ d)) / ((n : ℝ) ^ d) := by ring
  have hright : B * C2 * ((((P * n + D : ℕ) : ℝ) ^ d) / ((n : ℝ) ^ d)) =
      (B * C2 * (((P * n + D : ℕ) : ℝ) ^ d)) / ((n : ℝ) ^ d) := by ring
  rw [hleft, hright]
  exact hdiv

lemma limit_const_le_of_eventually {L A E : ℝ}
    (h : ∀ᶠ n : ℕ in Filter.atTop, L ≤ A + E / (n : ℝ)) :
    L ≤ A := by
  have hg : Filter.Tendsto (fun n : ℕ => A + E / (n : ℝ))
      Filter.atTop (nhds (A + 0)) := by
    exact tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) E)
  have hg' : Filter.Tendsto (fun n : ℕ => A + E / (n : ℝ))
      Filter.atTop (nhds A) := by simpa using hg
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hg' h



lemma eq_of_pow_bounds {a M : ℝ} (ha : 0 < a) (hM : 0 < M)
    (h1 : ∀ e : ℕ, a ^ e ≤ M) (h2 : ∀ e : ℕ, (a⁻¹) ^ e ≤ M) : a = 1 := by
  rcases lt_trichotomy a 1 with ha1 | ha1 | ha1
  · exfalso
    have hinv : 1 < a⁻¹ := (one_lt_inv₀ ha).mpr ha1
    have hlim : Filter.Tendsto (fun e : ℕ => (a⁻¹) ^ e)
        Filter.atTop Filter.atTop := tendsto_pow_atTop_atTop_of_one_lt hinv
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim.eventually_gt_atTop M)
    exact not_le_of_gt (hN N le_rfl) (h2 N)
  · exact ha1
  · exfalso
    have hlim : Filter.Tendsto (fun e : ℕ => a ^ e)
        Filter.atTop Filter.atTop := tendsto_pow_atTop_atTop_of_one_lt ha1
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim.eventually_gt_atTop M)
    exact not_le_of_gt (hN N le_rfl) (h1 N)

lemma analytic_lim2 {B C1 A C2 E : ℝ} {P d : ℕ} (hd : 1 ≤ d)
    (h : ∀ᶠ n : ℕ in Filter.atTop,
      B * C1 * (((P * n : ℕ) : ℝ) ^ d) ≤
        A * C2 * (n : ℝ) ^ d + E * (n : ℝ) ^ (d - 1)) :
    B * C1 * (P : ℝ) ^ d ≤ A * C2 := by
  refine limit_const_le_of_eventually (E := E) ?_
  filter_upwards [h, Filter.eventually_ge_atTop 1] with n hn h1
  have hnRpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnpowpos : (0 : ℝ) < (n : ℝ) ^ d := pow_pos hnRpos d
  have hndne : (n : ℝ) ^ d ≠ 0 := ne_of_gt hnpowpos
  have hdiv := div_le_div_of_nonneg_right hn hnpowpos.le
  have hleft : (B * C1 * (((P * n : ℕ) : ℝ) ^ d)) / ((n : ℝ) ^ d) =
      B * C1 * (P : ℝ) ^ d := by
    have hPn : ((P * n : ℕ) : ℝ) = (P : ℝ) * (n : ℝ) := by push_cast; ring
    rw [hPn, mul_pow]
    field_simp [hndne]
  have hright : (A * C2 * (n : ℝ) ^ d + E * (n : ℝ) ^ (d - 1)) / ((n : ℝ) ^ d) =
      A * C2 + E / (n : ℝ) := by
    rw [add_div]
    have h1 : (A * C2 * (n : ℝ) ^ d) / ((n : ℝ) ^ d) = A * C2 := by
      field_simp [hndne]
    have hsub : d - 1 + 1 = d := Nat.sub_add_cancel hd
    have hpow : (n : ℝ) ^ d = (n : ℝ) ^ (d - 1) * (n : ℝ) := by
      conv_lhs => rw [← hsub]
      rw [pow_succ]
    have hnd1ne : (n : ℝ) ^ (d - 1) ≠ 0 := ne_of_gt (pow_pos hnRpos (d - 1))
    have h2 : (E * (n : ℝ) ^ (d - 1)) / ((n : ℝ) ^ d) = E / (n : ℝ) := by
      rw [hpow]
      field_simp [hnRpos.ne', hnd1ne]
    rw [h1, h2]
  rw [← hleft, ← hright]
  exact hdiv

lemma real_diff_L_le {L : ℕ → ℕ} {C3 : ℝ} {d : ℕ} (hC3 : 0 < C3)
    (hstep : ∀ m : ℕ, 1 ≤ m →
      (L m : ℝ) - (L (m - 1) : ℝ) ≤ C3 * (m : ℝ) ^ (d - 1))
    (k n : ℕ) (hkn : k + 1 ≤ n) :
    (L n : ℝ) - (L (n - k) : ℝ) ≤ (k : ℝ) * C3 * (n : ℝ) ^ (d - 1) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
      have hn1 : 1 ≤ n := by omega
      have hstepn := hstep n hn1
      have hnm : k + 1 ≤ n - 1 := by omega
      have hsub : n - (k + 1) = (n - 1) - k := by omega
      have ihm := ih (n - 1) hnm
      have hbase : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub hn1]; norm_num
      have hpow_le : ((n - 1 : ℕ) : ℝ) ^ (d - 1) ≤ (n : ℝ) ^ (d - 1) := by
        apply pow_le_pow_left₀ (by positivity)
        exact_mod_cast Nat.sub_le n 1
      have hcoeff : 0 ≤ (k : ℝ) * C3 := mul_nonneg (Nat.cast_nonneg k) hC3.le
      have ihm2 : (L (n - 1) : ℝ) - (L ((n - 1) - k) : ℝ) ≤
          (k : ℝ) * C3 * (n : ℝ) ^ (d - 1) := by
        refine le_trans ihm ?_
        exact mul_le_mul_of_nonneg_left hpow_le hcoeff
      have hsplit : (L n : ℝ) - (L (n - (k + 1)) : ℝ) =
          ((L n : ℝ) - (L (n - 1) : ℝ)) +
            ((L (n - 1) : ℝ) - (L ((n - 1) - k) : ℝ)) := by
        rw [hsub]; ring
      rw [hsplit]
      calc ((L n : ℝ) - (L (n - 1) : ℝ)) +
            ((L (n - 1) : ℝ) - (L ((n - 1) - k) : ℝ))
          ≤ C3 * (n : ℝ) ^ (d - 1) + (k : ℝ) * C3 * (n : ℝ) ^ (d - 1) :=
              add_le_add hstepn ihm2
        _ = ((k + 1 : ℕ) : ℝ) * C3 * (n : ℝ) ^ (d - 1) := by
              push_cast; ring


-- ===== main d >= 1 proof =====
set_option maxHeartbeats 4000000 in
lemma s2_main {R S K : Type u} [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]
    [CommRing S] [IsDomain S] [Algebra R S] [Module.Finite R S]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (p d : ℕ) [Fact p.Prime] [CharP R p] [CharP (IsLocalRing.ResidueField R) p]
    (hd : 1 ≤ d) (hrdim : ringKrullDim R = (d : WithBot ℕ∞))
    (hroot : IsFirstRootExtension R S p) :
    Module.finrank K (TensorProduct R K S) =
      Module.finrank (frobeniusPowerSubfield (IsLocalRing.ResidueField R) p)
        (IsLocalRing.ResidueField R) * p ^ d := by
  classical
  let k := IsLocalRing.ResidueField R
  let kdeg : ℕ := Module.finrank (frobeniusPowerSubfield k p) k
  let r : ℕ := Module.finrank K (TensorProduct R K S)
  haveI : ExpChar R p := inferInstance
  haveI : ExpChar K p := expChar_of_injective_ringHom (IsFractionRing.injective R K) p
  have hF : (frobenius R p).Finite :=
    frobenius_finite_of_firstRoot (R := R) (S := S) p hroot
  have hr_subfield : r = Module.finrank (frobeniusPowerSubfield K p) K := by
    dsimp [r]
    letI : Algebra R (FrobMod R) := (frobModAlgebraMap R p 1).toAlgebra
    have h1 : Module.finrank K (TensorProduct R K S) =
        Module.finrank K (TensorProduct R K (FrobMod R)) :=
      finrank_tensor_firstRoot_eq_frob (R := R) (S := S) (K := K) p hroot
    rw [h1]
    letI : Algebra K (FrobMod K) := (frobModAlgebraMap K p 1).toAlgebra
    have h2 : Module.finrank K (TensorProduct R K (FrobMod R)) =
        Module.finrank K (FrobMod K) :=
      tensor_frobMod_finrank (R := R) (K := K) p 1
    rw [h2]
    have h3 : Module.finrank K (FrobMod K) =
        (Module.finrank (frobeniusPowerSubfield K p) K) ^ 1 :=
      finrank_frobMod_field (K := K) p 1
    simpa using h3
  have hkdeg_pos : 0 < kdeg := by
    dsimp [kdeg]
    letI : Algebra R (FrobMod R) := (frobModAlgebraMap R p 1).toAlgebra
    letI : IsLocalHom (algebraMap R (FrobMod R)) := by
      rw [RingHom.algebraMap_toAlgebra]
      exact frobModAlgebraMap_isLocalHom R p 1
    have hlen := residue_length_frobMod (R := R) p 1 hF
    have hpos : (0 : ℕ∞) < Module.length k
        (IsLocalRing.ResidueField (FrobMod R)) := Module.length_pos
    rw [hlen] at hpos
    simpa using hpos
  have hr_pos : 0 < r := by
    dsimp [r]
    haveI : Nontrivial (TensorProduct R K S) := by
      let f : S →ₗ[R] TensorProduct R K S := (TensorProduct.mk R K S) 1
      haveI : IsLocalizedModule (nonZeroDivisors R) f :=
        IsLocalization.tensorProduct_isLocalizedModule (nonZeroDivisors R) K
      have hne : (1 : K) ⊗ₜ[R] (1 : S) ≠ 0 := by
        intro hzero
        obtain ⟨s, hs⟩ :=
          (IsLocalizedModule.eq_zero_iff (nonZeroDivisors R) f).mp hzero
        have hsval : algebraMap R S (s : R) = 0 := by
          simpa [f, TensorProduct.mk_apply, Algebra.smul_def,
            Submonoid.smul_def] using hs
        have hsne : (s : R) ≠ 0 := nonZeroDivisors.coe_ne_zero s
        apply hsne
        apply hroot.injective_algebraMap
        rw [hsval, map_zero]
      exact ⟨⟨(1 : K) ⊗ₜ[R] (1 : S), 0, hne⟩⟩
    exact Module.finrank_pos
  obtain ⟨x, hx, hqdim, _⟩ := exists_system_of_parameters d hrdim
  let q : Ideal R := Ideal.span (Set.range x)
  let L : ℕ → ℕ := fun n => (Module.length R (R ⧸ q ^ n)).toNat
  have hgrowth := length_quot_pow_growth (R := R) d hd hrdim x hx q rfl hqdim
  obtain ⟨hfinL, ⟨C3, hC3, hstep⟩, ⟨C2, hC2, hC2b⟩, ⟨C1, hC1, hC1b⟩⟩ := hgrowth
  have hbounds : ∀ e : ℕ, ∃ c k0 mT N : ℕ, ∀ n : ℕ, N ≤ n →
      (r : ℝ) ^ e * (L (n - c) : ℝ) ≤
        (kdeg : ℝ) ^ e * (L (p ^ e * n + d * (p ^ e - 1)) : ℝ) ∧
      (kdeg : ℝ) ^ e * (L (p ^ e * n) : ℝ) ≤
        (r : ℝ) ^ e * (L n : ℝ) +
          (mT : ℝ) * ((L n : ℝ) - (L (n - k0) : ℝ)) := by
    intro e
    let P : ℕ := p ^ e
    have hPpos : 0 < P := pow_pos (Fact.out : p.Prime).pos e
    letI : Algebra R (FrobMod R) := (frobModAlgebraMap R p e).toAlgebra
    letI : IsLocalHom (algebraMap R (FrobMod R)) := by
      rw [RingHom.algebraMap_toAlgebra]
      exact frobModAlgebraMap_isLocalHom R p e
    haveI : Module.Finite R (FrobMod R) :=
      frobModAlgebraMap_finite (R := R) p e hF
    haveI : Module.IsTorsionFree R (FrobMod R) :=
      frobMod_isTorsionFree (R := R) p e
    let B := FrobMod R
    let ρe : ℕ := Module.finrank K (TensorProduct R K B)
    have hρe : ρe = r ^ e := by
      dsimp [ρe, B]
      letI : Algebra K (FrobMod K) := (frobModAlgebraMap K p e).toAlgebra
      have h2 : Module.finrank K (TensorProduct R K (FrobMod R)) =
          Module.finrank K (FrobMod K) :=
        tensor_frobMod_finrank (R := R) (K := K) p e
      rw [h2]
      have h3 : Module.finrank K (FrobMod K) =
          (Module.finrank (frobeniusPowerSubfield K p) K) ^ e :=
        finrank_frobMod_field (K := K) p e
      rw [h3, ← hr_subfield]
    obtain ⟨φ, hφinj, htors⟩ :=
      exists_injective_finrank_lift (R := R) (K := K) (B := B)
    let N : Submodule R B := LinearMap.range φ
    have hquot_tors : Module.IsTorsion R (B ⧸ N) := htors
    haveI : Module.Finite R (B ⧸ N) := Module.Finite.quotient R N
    have hann_nonempty := Submodule.annihilator_top_inter_nonZeroDivisors
      (R := R) (M := B ⧸ N) hquot_tors
    obtain ⟨a, ha⟩ := hann_nonempty
    have ha_ann : a ∈ (⊤ : Submodule R (B ⧸ N)).annihilator := ha.1
    have ha_nzd : a ∈ nonZeroDivisors R := ha.2
    have ha_all : ∀ w : B ⧸ N, a • w = 0 := by
      intro w
      exact (Submodule.mem_annihilator.mp ha_ann) w trivial
    have haN : ∀ y : B, a • y ∈ N := by
      intro y
      have hw : a • Submodule.Quotient.mk (p := N) y = 0 := ha_all _
      have hsmul : a • Submodule.Quotient.mk (p := N) y =
          Submodule.Quotient.mk (p := N) (a • y) :=
        (Submodule.Quotient.mk_smul (p := N) (S := R) a y).symm
      rw [hsmul] at hw
      exact (Submodule.Quotient.mk_eq_zero N).mp hw
    have ha_ne : a ≠ 0 := nonZeroDivisors.coe_ne_zero ⟨a, ha_nzd⟩
    let eRange : (Fin ρe → R) ≃ₗ[R] N := LinearEquiv.ofInjective φ hφinj
    obtain ⟨c1, hlower⟩ := length_quot_lower_of_submodule (R := R) (M := B)
      (I := q) (N := N) (ρ := ρe) eRange
    have hupperN : ∀ n : ℕ,
        Module.length R (N ⧸ Submodule.comap N.subtype (q ^ n • (⊤ : Submodule R B))) ≤
          (ρe : ℕ∞) * Module.length R (R ⧸ q ^ n) := by
      intro n
      exact length_comap_smul_top_le N (q ^ n) ρe eRange
    obtain ⟨mT, hupperT⟩ := length_quot_upper_of_annihilated (R := R) (M := B)
      (N := N) (a := a) haN
    obtain ⟨k0, hadd⟩ := length_quot_add_span_add_le (R := R) q a ha_ne
    have hLcast_all : ∀ m : ℕ, Module.length R (R ⧸ q ^ m) = (L m : ℕ∞) := by
      intro m
      dsimp [L]
      exact (ENat.natCast_toNat (hfinL m)).symm
    have hB_eq : ∀ n : ℕ,
        Module.length R (B ⧸ q ^ n • (⊤ : Submodule R B)) =
          Module.length R (R ⧸ (q ^ n).map (iterateFrobenius R p e)) *
            ((kdeg : ℕ∞) ^ e) := by
      intro n
      rw [← length_tensor_eq_length_quot_smul (R := R) (B := B) (J := q ^ n)]
      exact length_frobMod_tensor (R := R) p e hF (q ^ n)
    have hsand := fun n => frob_ideal_sandwich (R := R) p e d x n
    have hLe_lower : ∀ n : ℕ, (L (P * n) : ℕ∞) ≤
        Module.length R (R ⧸ (q ^ n).map (iterateFrobenius R p e)) := by
      intro n
      have hle := (frob_ideal_sandwich (R := R) p e d x n).2
      have hsurj := Module.length_le_of_surjective
        (Submodule.factor (p := ((q ^ n).map (iterateFrobenius R p e) : Submodule R R))
          (p' := (q ^ (P * n) : Submodule R R)) hle)
        (Submodule.factor_surjective hle)
      have hcast : Module.length R (R ⧸ q ^ (P * n)) = (L (P * n) : ℕ∞) := by
        dsimp [L]; exact (ENat.natCast_toNat (hfinL (P * n))).symm
      rwa [hcast] at hsurj
    have hLe_upper : ∀ n : ℕ,
        Module.length R (R ⧸ (q ^ n).map (iterateFrobenius R p e)) ≤
          (L (P * n + d * (P - 1)) : ℕ∞) := by
      intro n
      have hle := (frob_ideal_sandwich (R := R) p e d x n).1
      have hsurj := Module.length_le_of_surjective
        (Submodule.factor (p := (q ^ (P * n + d * (P - 1)) : Submodule R R))
          (p' := ((q ^ n).map (iterateFrobenius R p e) : Submodule R R)) hle)
        (Submodule.factor_surjective hle)
      have hcast : Module.length R (R ⧸ q ^ (P * n + d * (P - 1))) =
          (L (P * n + d * (P - 1)) : ℕ∞) := by
        dsimp [L]; exact (ENat.natCast_toNat (hfinL _)).symm
      rwa [hcast] at hsurj
    refine ⟨c1, k0, mT, max (max c1 k0) 1 + 1, fun n hn => ?_⟩
    have hn_gt1 : 1 < (max (max c1 k0) 1 + 1) := by omega
    have hn1 : 1 ≤ n := by omega
    have hnc1 : c1 ≤ n := by omega
    have hnk0 : k0 ≤ n := by omega
    have hn_sub_c1 : 1 ≤ n - c1 := by omega
    have hn_sub_k0_le : n - k0 ≤ n := Nat.sub_le n k0
    -- inequality 1
    have hEN1 : (ρe : ℕ∞) * (L (n - c1) : ℕ∞) ≤
        (L (P * n + d * (P - 1)) : ℕ∞) * ((kdeg : ℕ∞) ^ e) := by
      have h1 := hlower n hnc1
      have hLcast : Module.length R (R ⧸ q ^ (n - c1)) = (L (n - c1) : ℕ∞) := by
        dsimp [L]; exact (ENat.natCast_toNat (hfinL (n - c1))).symm
      rw [hLcast] at h1
      refine le_trans h1 ?_
      rw [hB_eq n]
      apply mul_le_mul_left ?_ ((kdeg : ℕ∞) ^ e)
      exact hLe_upper n
    have hchain1 : (ρe : ℕ∞) * (L (n - c1) : ℕ∞) ≤
        ((L (P * n + d * (P - 1)) * kdeg ^ e : ℕ) : ℕ∞) := by
      refine le_trans hEN1 ?_
      rw [Nat.cast_mul, Nat.cast_pow]
    have hNat1 := ENat.toNat_le_of_le_natCast (n := L (P * n + d * (P - 1)) * kdeg ^ e) hchain1
    have hNat1' : ρe * L (n - c1) ≤ L (P * n + d * (P - 1)) * kdeg ^ e := by
      simpa [ENat.toNat_mul, ENat.toNat_natCast] using hNat1
    have hReal1 : (ρe : ℝ) * (L (n - c1) : ℝ) ≤
        (kdeg : ℝ) ^ e * (L (P * n + d * (P - 1)) : ℝ) := by
      have := (Nat.cast_le (α := ℝ)).mpr hNat1'
      push_cast at this
      nlinarith [this]
    have hReal1' : (r : ℝ) ^ e * (L (n - c1) : ℝ) ≤
        (kdeg : ℝ) ^ e * (L (P * n + d * (P - 1)) : ℝ) := by
      have hρreal : (ρe : ℝ) = (r : ℝ) ^ e := by
        rw [hρe]; push_cast; ring
      rwa [hρreal] at hReal1
    -- inequality 2
    let lenA : ℕ∞ := Module.length R (R ⧸ (Ideal.span {a} + q ^ n))
    have hlenA_le_Ln : lenA ≤ (L n : ℕ∞) := by
      have h := hadd n hnk0
      dsimp [lenA]
      rw [hLcast_all n, hLcast_all (n - k0)] at h
      exact le_trans (le_add_of_nonneg_right zero_le) h
    have hlenA_fin : lenA ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt hlenA_le_Ln (ENat.natCast_lt_top (L n)))
    have hdiff_nat : lenA.toNat + L (n - k0) ≤ L n := by
      have h := hadd n hnk0
      rw [hLcast_all n, hLcast_all (n - k0)] at h
      have hto := ENat.toNat_le_toNat h (ENat.natCast_ne_top (L n))
      rw [ENat.toNat_add hlenA_fin (ENat.natCast_ne_top (L (n - k0))),
        ENat.toNat_natCast, ENat.toNat_natCast] at hto
      exact hto
    have hdiff_le_nat : lenA.toNat ≤ L n - L (n - k0) := by omega
    have hLnk_le : L (n - k0) ≤ L n := by omega
    have hupper_cast : Module.length R (B ⧸ q ^ n • (⊤ : Submodule R B)) ≤
        ((ρe * L n + mT * lenA.toNat : ℕ) : ℕ∞) := by
      have hQ := length_quot_eq_add_submodule
        (Q := q ^ n • (⊤ : Submodule R B)) (N := N)
      have hN := hupperN n
      have hT := hupperT (q ^ n)
      have hN' : Module.length R
          (N ⧸ Submodule.comap N.subtype (q ^ n • (⊤ : Submodule R B))) ≤
          (ρe : ℕ∞) * (L n : ℕ∞) := by
        rw [hLcast_all n] at hN
        exact hN
      have hT' : Module.length R (B ⧸ N ⊔ q ^ n • (⊤ : Submodule R B)) ≤
          ((mT * lenA.toNat : ℕ) : ℕ∞) := by
        have hTlen : Module.length R (R ⧸ (Ideal.span {a} + q ^ n)) = lenA := rfl
        rw [hTlen] at hT
        have hlenA_cast : lenA = (lenA.toNat : ℕ∞) :=
          (ENat.coe_toNat hlenA_fin).symm
        rw [hlenA_cast] at hT
        rw [← Nat.cast_mul] at hT
        exact hT
      have hsum := add_le_add hN' hT'
      rw [hQ]
      refine le_trans hsum ?_
      simpa only [Nat.cast_add, Nat.cast_mul] using le_rfl
    have hEN2a : (kdeg : ℕ∞) ^ e * (L (P * n) : ℕ∞) ≤
        Module.length R (B ⧸ q ^ n • (⊤ : Submodule R B)) := by
      rw [hB_eq n]
      rw [mul_comm ((kdeg : ℕ∞) ^ e) (L (P * n) : ℕ∞)]
      exact mul_le_mul_left (hLe_lower n) ((kdeg : ℕ∞) ^ e)
    have hEN2 : (kdeg : ℕ∞) ^ e * (L (P * n) : ℕ∞) ≤
        ((ρe * L n + mT * lenA.toNat : ℕ) : ℕ∞) :=
      le_trans hEN2a hupper_cast
    have hEN2_nat : kdeg ^ e * L (P * n) ≤ ρe * L n + mT * lenA.toNat := by
      have h := hEN2
      rw [← Nat.cast_pow, ← Nat.cast_mul] at h
      exact ENat.coe_le_coe.mp h
    have hReal2 : (kdeg : ℝ) ^ e * (L (P * n) : ℝ) ≤
        (r : ℝ) ^ e * (L n : ℝ) +
          (mT : ℝ) * ((L n : ℝ) - (L (n - k0) : ℝ)) := by
      have hncast := (Nat.cast_le (α := ℝ)).mpr hEN2_nat
      push_cast at hncast
      have hρreal : (ρe : ℝ) = (r : ℝ) ^ e := by
        rw [hρe]; push_cast; ring
      have hdiffR : (lenA.toNat : ℝ) ≤ (L n : ℝ) - (L (n - k0) : ℝ) := by
        have hsubR : ((L n - L (n - k0) : ℕ) : ℝ) =
            (L n : ℝ) - (L (n - k0) : ℝ) := by
          exact Nat.cast_sub hLnk_le
        rw [← hsubR]
        exact_mod_cast hdiff_le_nat
      have hmulT : (mT : ℝ) * (lenA.toNat : ℝ) ≤
          (mT : ℝ) * ((L n : ℝ) - (L (n - k0) : ℝ)) :=
        mul_le_mul_of_nonneg_left hdiffR (Nat.cast_nonneg mT)
      rw [hρreal] at hncast
      nlinarith [hncast, hmulT]
    exact ⟨by simpa [P] using hReal1', by simpa [P] using hReal2⟩
  -- ===== final squeeze =====
  have hpow_simp : ∀ e : ℕ,
      ((kdeg : ℝ) ^ e) * (((p ^ e : ℕ) : ℝ) ^ d) =
        ((kdeg : ℝ) * (p : ℝ) ^ d) ^ e := by
    intro e
    have hpcast : ((p ^ e : ℕ) : ℝ) = (p : ℝ) ^ e := by
      rw [Nat.cast_pow]
    rw [hpcast, ← pow_mul, Nat.mul_comm e d, pow_mul, ← mul_pow]
  have hpow_simp2 : ∀ e : ℕ,
      ((p ^ e : ℕ) : ℝ) ^ d = ((p : ℝ) ^ d) ^ e := by
    intro e
    have hpcast : ((p ^ e : ℕ) : ℝ) = (p : ℝ) ^ e := by
      rw [Nat.cast_pow]
    rw [hpcast, ← pow_mul, Nat.mul_comm e d, pow_mul]
  let T : ℝ := (kdeg : ℝ) * (p : ℝ) ^ d
  have hTpos : 0 < T := by
    dsimp [T]
    have hp_pos_real : (0 : ℝ) < (p : ℝ) := by
      exact_mod_cast (Fact.out : p.Prime).pos
    exact mul_pos (Nat.cast_pos.mpr hkdeg_pos) (pow_pos hp_pos_real d)
  let M : ℝ := C2 / C1
  have hMpos : 0 < M := by
    dsimp [M]
    positivity
  have hratio1 : ∀ e : ℕ, (r : ℝ) ^ e ≤ M * T ^ e := by
    intro e
    obtain ⟨c, k0, mT, N, hN⟩ := hbounds e
    let P : ℕ := p ^ e
    have hPpos : 0 < P := pow_pos (Fact.out : p.Prime).pos e
    have hPge1 : 1 ≤ P := hPpos
    have hev : ∀ᶠ n : ℕ in Filter.atTop,
        (r : ℝ) ^ e * C1 * (((n - c : ℕ) : ℝ) ^ d) ≤
          (kdeg : ℝ) ^ e * C2 *
            ((((p ^ e) * n + d * (p ^ e - 1) : ℕ) : ℝ) ^ d) := by
      refine Filter.eventually_atTop.mpr ⟨max N (c + 1), fun n hn => ?_⟩
      have hnN : N ≤ n := le_trans (le_max_left _ _) hn
      have hnc1 : c + 1 ≤ n := le_trans (le_max_right _ _) hn
      have hn1 : 1 ≤ n := by omega
      have hnc : 1 ≤ n - c := by omega
      have hbound := (hN n hnN).1
      have hC1n := hC1b (n - c) hnc
      have hLHS1 : (r : ℝ) ^ e * C1 * (((n - c : ℕ) : ℝ) ^ d) ≤
          (r : ℝ) ^ e * (L (n - c) : ℝ) := by
        have htmp := mul_le_mul_of_nonneg_left hC1n (pow_nonneg (Nat.cast_nonneg r) e)
        calc (r : ℝ) ^ e * C1 * (((n - c : ℕ) : ℝ) ^ d)
            = (r : ℝ) ^ e * (C1 * (((n - c : ℕ) : ℝ) ^ d)) := by ring
          _ ≤ (r : ℝ) ^ e * (L (n - c) : ℝ) := htmp
      have hm1 : 1 ≤ P * n + d * (P - 1) := by
        have : 1 ≤ P * n := Nat.one_le_iff_ne_zero.mpr (by positivity)
        omega
      have hC2m := hC2b (P * n + d * (P - 1)) hm1
      have hRHS1 : (kdeg : ℝ) ^ e * (L (P * n + d * (P - 1)) : ℝ) ≤
          (kdeg : ℝ) ^ e * C2 *
            (((P * n + d * (P - 1) : ℕ) : ℝ) ^ d) := by
        have hk : 0 ≤ (kdeg : ℝ) ^ e := pow_nonneg (Nat.cast_nonneg kdeg) e
        have := mul_le_mul_of_nonneg_left hC2m hk
        simpa [mul_assoc] using this
      have h1' : (r : ℝ) ^ e * (L (n - c) : ℝ) ≤
          (kdeg : ℝ) ^ e * (L (P * n + d * (P - 1)) : ℝ) := by
        simpa [P] using hbound
      calc (r : ℝ) ^ e * C1 * (((n - c : ℕ) : ℝ) ^ d)
          ≤ (r : ℝ) ^ e * (L (n - c) : ℝ) := hLHS1
        _ ≤ (kdeg : ℝ) ^ e * (L (P * n + d * (P - 1)) : ℝ) := h1'
        _ ≤ (kdeg : ℝ) ^ e * C2 *
              (((P * n + d * (P - 1) : ℕ) : ℝ) ^ d) := hRHS1
        _ = (kdeg : ℝ) ^ e * C2 *
              ((((p ^ e) * n + d * (p ^ e - 1) : ℕ) : ℝ) ^ d) := by
              simp [P]
    have hlim := analytic_lim1 (A := (r : ℝ) ^ e) (B := (kdeg : ℝ) ^ e)
      (C1 := C1) (C2 := C2) (P := p ^ e) (d := d) (c := c)
      (D := d * (p ^ e - 1)) hev
    have hlim' : (r : ℝ) ^ e * C1 ≤ C2 * T ^ e := by
      have hTsimp := hpow_simp e
      -- hlim RHS kdeg^e * C2 * (p^e)^d = C2 * T^e
      calc (r : ℝ) ^ e * C1
          ≤ (kdeg : ℝ) ^ e * C2 * (((p ^ e : ℕ) : ℝ) ^ d) := hlim
        _ = C2 * ((kdeg : ℝ) ^ e * (((p ^ e : ℕ) : ℝ) ^ d)) := by ring
        _ = C2 * T ^ e := by rw [hpow_simp e]
    have hC1pos := hC1
    calc (r : ℝ) ^ e
        = C1 * (r : ℝ) ^ e / C1 := by field_simp [hC1pos.ne']
      _ ≤ C2 * T ^ e / C1 := by
          have hcomm : C1 * (r : ℝ) ^ e = (r : ℝ) ^ e * C1 := by ring
          rw [hcomm]
          exact div_le_div_of_nonneg_right hlim' hC1pos.le
      _ = M * T ^ e := by dsimp [M]; ring
  have hratio2 : ∀ e : ℕ, T ^ e ≤ M * (r : ℝ) ^ e := by
    intro e
    obtain ⟨c, k0, mT, N, hN⟩ := hbounds e
    let P : ℕ := p ^ e
    have hPpos : 0 < P := pow_pos (Fact.out : p.Prime).pos e
    have hev : ∀ᶠ n : ℕ in Filter.atTop,
        (kdeg : ℝ) ^ e * C1 * (((P * n : ℕ) : ℝ) ^ d) ≤
          (r : ℝ) ^ e * C2 * (n : ℝ) ^ d +
            ((mT : ℝ) * (k0 : ℝ) * C3) * (n : ℝ) ^ (d - 1) := by
      refine Filter.eventually_atTop.mpr ⟨max N (k0 + 1), fun n hn => ?_⟩
      have hnN : N ≤ n := le_trans (le_max_left _ _) hn
      have hnk1 : k0 + 1 ≤ n := le_trans (le_max_right _ _) hn
      have hn1 : 1 ≤ n := by omega
      have hPnc : 1 ≤ P * n := by
        have : 0 < P * n := Nat.mul_pos hPpos (by omega)
        omega
      have hbound := (hN n hnN).2
      have hC1Pn := hC1b (P * n) hPnc
      have hLHS1 : (kdeg : ℝ) ^ e * C1 * (((P * n : ℕ) : ℝ) ^ d) ≤
          (kdeg : ℝ) ^ e * (L (P * n) : ℝ) := by
        have hk : 0 ≤ (kdeg : ℝ) ^ e := pow_nonneg (Nat.cast_nonneg kdeg) e
        have htmp := mul_le_mul_of_nonneg_left hC1Pn hk
        calc (kdeg : ℝ) ^ e * C1 * (((P * n : ℕ) : ℝ) ^ d)
            = (kdeg : ℝ) ^ e * (C1 * (((P * n : ℕ) : ℝ) ^ d)) := by ring
          _ ≤ (kdeg : ℝ) ^ e * (L (P * n) : ℝ) := htmp
      have hCn := hC2b n hn1
      have hmid1 : (r : ℝ) ^ e * (L n : ℝ) ≤
          (r : ℝ) ^ e * C2 * (n : ℝ) ^ d := by
        have hrk : 0 ≤ (r : ℝ) ^ e := pow_nonneg (Nat.cast_nonneg r) e
        have htmp := mul_le_mul_of_nonneg_left hCn hrk
        calc (r : ℝ) ^ e * (L n : ℝ)
            ≤ (r : ℝ) ^ e * (C2 * (n : ℝ) ^ d) := htmp
          _ = (r : ℝ) ^ e * C2 * (n : ℝ) ^ d := by ring
      have hdiff := real_diff_L_le (L := L) (C3 := C3) (d := d) hC3 hstep k0 n hnk1
      have hmulT : (mT : ℝ) * ((L n : ℝ) - (L (n - k0) : ℝ)) ≤
          (mT : ℝ) * ((k0 : ℝ) * C3 * (n : ℝ) ^ (d - 1)) := by
        apply mul_le_mul_of_nonneg_left hdiff
        exact Nat.cast_nonneg mT
      have hEeq : (mT : ℝ) * ((k0 : ℝ) * C3 * (n : ℝ) ^ (d - 1)) =
          ((mT : ℝ) * (k0 : ℝ) * C3) * (n : ℝ) ^ (d - 1) := by ring
      calc (kdeg : ℝ) ^ e * C1 * (((P * n : ℕ) : ℝ) ^ d)
          ≤ (kdeg : ℝ) ^ e * (L (P * n) : ℝ) := hLHS1
        _ ≤ (r : ℝ) ^ e * (L n : ℝ) +
              (mT : ℝ) * ((L n : ℝ) - (L (n - k0) : ℝ)) := by
              simpa [P] using hbound
        _ ≤ (r : ℝ) ^ e * C2 * (n : ℝ) ^ d +
              (mT : ℝ) * ((k0 : ℝ) * C3 * (n : ℝ) ^ (d - 1)) :=
              add_le_add hmid1 hmulT
        _ = (r : ℝ) ^ e * C2 * (n : ℝ) ^ d +
              ((mT : ℝ) * (k0 : ℝ) * C3) * (n : ℝ) ^ (d - 1) := by
              rw [hEeq]
    have hlim := analytic_lim2 (B := (kdeg : ℝ) ^ e) (C1 := C1)
      (A := (r : ℝ) ^ e) (C2 := C2)
      (E := (mT : ℝ) * (k0 : ℝ) * C3) (P := P) (d := d) hd hev
    have hlim' : C1 * T ^ e ≤ (r : ℝ) ^ e * C2 := by
      have hTsimp := hpow_simp2 e
      calc C1 * T ^ e
          = C1 * ((kdeg : ℝ) ^ e * (((p ^ e : ℕ) : ℝ) ^ d)) := by
              dsimp [T]; rw [hpow_simp e]
        _ = (kdeg : ℝ) ^ e * C1 * (((p ^ e : ℕ) : ℝ) ^ d) := by ring
        _ = (kdeg : ℝ) ^ e * C1 * (((P : ℕ) : ℝ) ^ d) := by simp [P]
        _ ≤ (r : ℝ) ^ e * C2 := hlim
    have hC1pos := hC1
    calc T ^ e
        = C1 * T ^ e / C1 := by field_simp [hC1pos.ne']
      _ ≤ (r : ℝ) ^ e * C2 / C1 := by
          exact div_le_div_of_nonneg_right hlim' hC1pos.le
      _ = M * (r : ℝ) ^ e := by dsimp [M]; ring
  let a : ℝ := (r : ℝ) / T
  have ha_pos : 0 < a := by
    dsimp [a]
    exact div_pos (by exact_mod_cast hr_pos) hTpos
  have ha_bounds1 : ∀ e : ℕ, a ^ e ≤ M := by
    intro e
    have hTe : 0 < T ^ e := pow_pos hTpos e
    have h := hratio1 e
    dsimp [a]
    rw [div_pow]
    exact (div_le_iff₀ hTe).mpr h
  have ha_bounds2 : ∀ e : ℕ, (a⁻¹) ^ e ≤ M := by
    intro e
    have hre : 0 < (r : ℝ) ^ e := pow_pos (by exact_mod_cast hr_pos) e
    have h := hratio2 e
    dsimp [a]
    rw [inv_div, div_pow]
    exact (div_le_iff₀ hre).mpr h
  have ha_eq : a = 1 := eq_of_pow_bounds ha_pos hMpos ha_bounds1 ha_bounds2
  have hrT : (r : ℝ) = T := by
    have := ha_eq
    dsimp [a] at this
    exact (div_eq_one_iff_eq hTpos.ne').mp this
  have hrT_real : (r : ℝ) = ((kdeg * p ^ d : ℕ) : ℝ) := by
    dsimp [T] at hrT
    rw [Nat.cast_mul, Nat.cast_pow]
    exact hrT
  have hrT_nat : r = kdeg * p ^ d := by
    exact_mod_cast hrT_real
  simpa [r, kdeg] using hrT_nat




set_option maxHeartbeats 2000000 in
lemma s2_d_zero {R S K : Type u} [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]
    [CommRing S] [IsDomain S] [Algebra R S] [Module.Finite R S]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (p : ℕ) [Fact p.Prime] [CharP R p] [CharP (IsLocalRing.ResidueField R) p]
    (hrdim : ringKrullDim R = ((0 : ℕ) : WithBot ℕ∞))
    (hroot : IsFirstRootExtension R S p) :
    Module.finrank K (TensorProduct R K S) =
      Module.finrank (frobeniusPowerSubfield (IsLocalRing.ResidueField R) p)
        (IsLocalRing.ResidueField R) * p ^ 0 := by
  classical
  let k := IsLocalRing.ResidueField R
  haveI : ExpChar R p := inferInstance
  haveI : ExpChar K p := expChar_of_injective_ringHom (IsFractionRing.injective R K) p
  haveI : ExpChar k p := inferInstance
  have hF : (frobenius R p).Finite :=
    frobenius_finite_of_firstRoot (R := R) (S := S) p hroot
  have hr_subfield : Module.finrank K (TensorProduct R K S) =
      Module.finrank (frobeniusPowerSubfield K p) K := by
    letI : Algebra R (FrobMod R) := (frobModAlgebraMap R p 1).toAlgebra
    have h1 : Module.finrank K (TensorProduct R K S) =
        Module.finrank K (TensorProduct R K (FrobMod R)) :=
      finrank_tensor_firstRoot_eq_frob (R := R) (S := S) (K := K) p hroot
    rw [h1]
    letI : Algebra K (FrobMod K) := (frobModAlgebraMap K p 1).toAlgebra
    have h2 : Module.finrank K (TensorProduct R K (FrobMod R)) =
        Module.finrank K (FrobMod K) :=
      tensor_frobMod_finrank (R := R) (K := K) p 1
    rw [h2]
    have h3 : Module.finrank K (FrobMod K) =
        (Module.finrank (frobeniusPowerSubfield K p) K) ^ 1 :=
      finrank_frobMod_field (K := K) p 1
    simpa using h3
  have hle0 : Ring.KrullDimLE 0 R :=
    Ring.krullDimLE_iff.mpr (by rw [hrdim])
  have hfield : IsField R :=
    @Ring.KrullDimLE.isField_of_isDomain R _ hle0 _
  have hsurjRK : Function.Surjective (algebraMap R K) :=
    (IsFractionRing.surjective_iff_isField (R := R) (K := K)).mpr hfield
  let eRK : R ≃+* K := RingEquiv.ofBijective (algebraMap R K)
    ⟨IsFractionRing.injective R K, hsurjRK⟩
  have heRK : ∀ x : R, eRK (frobenius R p x) = frobenius K p (eRK x) := by
    intro x
    change algebraMap R K (frobenius R p x) = frobenius K p (algebraMap R K x)
    rw [RingHom.map_frobenius]
  have hmax : IsLocalRing.maximalIdeal R = ⊥ :=
    IsLocalRing.isField_iff_maximalIdeal_eq.mp hfield
  have hres_inj : Function.Injective (IsLocalRing.residue R) := by
    apply (injective_iff_map_eq_zero (IsLocalRing.residue R)).mpr
    intro r hr
    rw [IsLocalRing.residue_eq_zero_iff] at hr
    rw [hmax] at hr
    exact hr
  let resEquiv : R ≃+* k := RingEquiv.ofBijective (IsLocalRing.residue R)
    ⟨hres_inj, IsLocalRing.residue_surjective⟩
  have hres_frob : ∀ r : R,
      resEquiv (frobenius R p r) = frobenius k p (resEquiv r) := by
    intro r
    exact RingHom.map_frobenius (IsLocalRing.residue R) p r
  let eKR : k ≃+* R := resEquiv.symm
  have heKR : ∀ y : k, eKR (frobenius k p y) = frobenius R p (eKR y) := by
    intro y
    have h := hres_frob (eKR y)
    change resEquiv (frobenius R p (resEquiv.symm y)) =
      frobenius k p (resEquiv (resEquiv.symm y)) at h
    rw [RingEquiv.apply_symm_apply] at h
    have h2 := congrArg resEquiv.symm h
    rw [RingEquiv.symm_apply_apply] at h2
    exact h2.symm
  have hRK_symm : ∀ x : K,
      eRK.symm (frobenius K p x) = frobenius R p (eRK.symm x) := by
    intro x
    have h := heRK (eRK.symm x)
    rw [RingEquiv.apply_symm_apply] at h
    have h2 := congrArg eRK.symm h
    simpa using h2.symm
  have hKR_symm : ∀ x : R,
      eKR.symm (frobenius R p x) = frobenius k p (eKR.symm x) := by
    intro x
    have h := hres_frob x
    change eKR.symm (frobenius R p x) = frobenius k p (eKR.symm x) at h
    exact h
  let eKk : K ≃+* k := eRK.symm.trans eKR.symm
  have heKk : ∀ x : K, eKk (frobenius K p x) = frobenius k p (eKk x) := by
    intro x
    change eKR.symm (eRK.symm (frobenius K p x)) =
      frobenius k p (eKR.symm (eRK.symm x))
    rw [hRK_symm x, hKR_symm (eRK.symm x)]
  have hKk : Module.finrank (frobeniusPowerSubfield K p) K =
      Module.finrank (frobeniusPowerSubfield k p) k :=
    finrank_frobPower_eq_of_ringEquiv (p := p) eKk heKk
  calc Module.finrank K (TensorProduct R K S)
      = Module.finrank (frobeniusPowerSubfield K p) K := hr_subfield
    _ = Module.finrank (frobeniusPowerSubfield k p) k := hKk
    _ = Module.finrank (frobeniusPowerSubfield k p) k * p ^ 0 := by
          rw [pow_zero, mul_one]

end OMA.S_mo_38179_Proof

open OMA.S_mo_38179_Proof in
theorem OMA.solution : type_of% @OMA.S_mo_38179.main := by
  intro R S K _ _ _ _ _ _ _ _ _ _ _ p d _ _ _ hrdim hroot
  by_cases hd0 : d = 0
  · subst d
    simpa using s2_d_zero (R := R) (S := S) (K := K) (p := p) hrdim hroot
  · have hd1 : 1 ≤ d := by omega
    exact s2_main (R := R) (S := S) (K := K) (p := p) (d := d) hd1 hrdim hroot
