import OMAStatements.S_mo_327967
import Mathlib

namespace OMA.S_mo_327967_Proof

private lemma mem_integralClosure_of_mul_pow_add_sum_eq_zero
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (R : ValuationSubring K) (x u : L) (hu : u ∈ integralClosure R L)
    (d : ℕ) (hd : 0 < d) (c : Fin d → L) (hc : ∀ i, c i ∈ integralClosure R L)
    (heq : u * x ^ d + ∑ i : Fin d, c i * x ^ (i : ℕ) = 0) :
    u * x ∈ integralClosure R L := by
  let B := integralClosure R L
  let uB : B := ⟨u, hu⟩
  let cB : Fin d → B := fun i => ⟨c i, hc i⟩
  let q : Polynomial B :=
    ∑ i : Fin d, Polynomial.C (cB i * uB ^ (d - 1 - (i : ℕ))) * Polynomial.X ^ (i : ℕ)
  let p : Polynomial B := Polynomial.X ^ d + q
  have hq_deg : q.degree < (d : WithBot ℕ) := by
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr fun i _ => ?_
    calc
      (Polynomial.C (cB i * uB ^ (d - 1 - (i : ℕ))) * Polynomial.X ^ (i : ℕ)).degree
        ≤ (Polynomial.C (cB i * uB ^ (d - 1 - (i : ℕ)))).degree +
            (Polynomial.X ^ (i : ℕ) : Polynomial B).degree := Polynomial.degree_mul_le _ _
      _ ≤ 0 + ((i : ℕ) : WithBot ℕ) := by
          gcongr
          · exact Polynomial.degree_C_le
          · exact Polynomial.degree_X_pow_le (i : ℕ)
      _ = ((i : ℕ) : WithBot ℕ) := zero_add _
      _ < (d : WithBot ℕ) := WithBot.coe_lt_coe.mpr i.isLt
  have hp_monic : p.Monic := Polynomial.monic_X_pow_add hq_deg
  have hp_root : Polynomial.aeval (u * x) p = 0 := by
    simp only [p, q, map_add, map_pow, Polynomial.aeval_X, map_sum, map_mul, Polynomial.aeval_C]
    have hpow : (u * x) ^ d = u ^ (d - 1) * (u * x ^ d) := by
      rw [mul_pow, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hd]
    have hsum :
        ∑ i : Fin d,
          algebraMap B L (cB i) * (algebraMap B L uB) ^ (d - 1 - (i : ℕ)) * (u * x) ^ (i : ℕ) =
        ∑ i : Fin d, u ^ (d - 1) * (c i * x ^ (i : ℕ)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsub : d - 1 - (i : ℕ) + (i : ℕ) = d - 1 :=
        Nat.sub_add_cancel (Nat.le_sub_one_of_lt i.isLt)
      change c i * u ^ (d - 1 - (i : ℕ)) * (u * x) ^ (i : ℕ) =
        u ^ (d - 1) * (c i * x ^ (i : ℕ))
      rw [mul_pow]
      calc
        c i * u ^ (d - 1 - (i : ℕ)) * (u ^ (i : ℕ) * x ^ (i : ℕ))
          = (u ^ (d - 1 - (i : ℕ)) * u ^ (i : ℕ)) * (c i * x ^ (i : ℕ)) := by ring
        _ = u ^ (d - 1) * (c i * x ^ (i : ℕ)) := by rw [← pow_add, hsub]
    rw [hpow, hsum, ← Finset.mul_sum, ← mul_add, heq, mul_zero]
  have hintB : IsIntegral B (u * x) := ⟨p, hp_monic, hp_root⟩
  have : Algebra.IsIntegral R B := ⟨fun b => integralClosure.isIntegral b⟩
  exact isIntegral_trans (R := R) (A := B) (B := L) (u * x) hintB

private lemma exists_normalized_poly
    {K L : Type*} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    (R : ValuationSubring K) (x : L) :
    ∃ (f : Polynomial R) (k : ℕ),
      f.eval₂ (algebraMap R L) x = 0 ∧
      f.coeff k = 1 ∧
      ∀ i, k < i → f.coeff i ∈ IsLocalRing.maximalIdeal R := by
  classical
  obtain ⟨P, hP0, hPx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K) x
  have hne : P.support.Nonempty := Polynomial.support_nonempty.mpr hP0
  obtain ⟨i₀, hi₀_mem, hi₀_max⟩ :=
    Finset.exists_max_image P.support (fun i => R.valuation (P.coeff i)) hne
  set c : K := P.coeff i₀
  have hc0 : c ≠ 0 := Polynomial.mem_support_iff.mp hi₀_mem
  have hvc0 : R.valuation c ≠ 0 := by
    intro h
    exact hc0 ((Valuation.zero_iff R.valuation).mp h)
  have hmem : ∀ i : ℕ, c⁻¹ * P.coeff i ∈ R := by
    intro i
    rw [← ValuationSubring.valuation_le_one_iff]
    by_cases hi : i ∈ P.support
    · rw [map_mul, map_inv₀]
      calc
        (R.valuation c)⁻¹ * R.valuation (P.coeff i)
          ≤ (R.valuation c)⁻¹ * R.valuation c :=
            mul_le_mul_of_nonneg_left (hi₀_max i hi) zero_le
        _ = 1 := inv_mul_cancel₀ hvc0
    · have h0 : P.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
      simp [h0]
  let q : Polynomial R :=
    ∑ i ∈ P.support, Polynomial.monomial i ⟨c⁻¹ * P.coeff i, hmem i⟩
  have hq_coeff : ∀ i : ℕ, (q.coeff i : K) = c⁻¹ * P.coeff i := by
    intro i
    simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hi : i ∈ P.support
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro h; exact (h hi).elim
    · rw [Finset.sum_eq_zero]
      · have h0 : P.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
        simp [h0]
      · intro j hj
        have hji : j ≠ i := fun h => hi (h ▸ hj)
        simp [hji]
  have hq_eval : q.eval₂ (algebraMap R L) x = 0 := by
    have hmap : q.map (algebraMap R K) = Polynomial.C c⁻¹ * P := by
      ext i
      rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
      exact hq_coeff i
    have hcomp : algebraMap R L = (algebraMap K L).comp (algebraMap R K) := rfl
    rw [hcomp, ← Polynomial.eval₂_map, hmap]
    change Polynomial.aeval x (Polynomial.C c⁻¹ * P) = 0
    rw [map_mul, hPx, mul_zero]
  have hq_i₀ : q.coeff i₀ = 1 := by
    ext
    rw [hq_coeff i₀]
    exact inv_mul_cancel₀ hc0
  have hi₀_le : i₀ ≤ q.natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by rw [hq_i₀]; exact one_ne_zero)
  let S : Finset ℕ :=
    (Finset.range (q.natDegree + 1)).filter (fun i => q.coeff i ∉ IsLocalRing.maximalIdeal R)
  have hi₀_S : i₀ ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.lt_succ_of_le hi₀_le, ?_⟩
    rw [hq_i₀]
    intro h1
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  have hS_ne : S.Nonempty := ⟨i₀, hi₀_S⟩
  let k : ℕ := S.max' hS_ne
  have hk_S : k ∈ S := Finset.max'_mem S hS_ne
  have hqk_notm : q.coeff k ∉ IsLocalRing.maximalIdeal R := (Finset.mem_filter.mp hk_S).2
  have hqk_unit : IsUnit (q.coeff k) := by
    rwa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at hqk_notm
  let u : R := ↑(hqk_unit.unit⁻¹)
  let f : Polynomial R := Polynomial.C u * q
  refine ⟨f, k, ?_, ?_, ?_⟩
  · simp only [f, Polynomial.eval₂_mul, Polynomial.eval₂_C, hq_eval, mul_zero]
  · simp only [f, Polynomial.coeff_C_mul, u]
    exact Units.inv_mul hqk_unit.unit
  · intro i hi
    have hqi : q.coeff i ∈ IsLocalRing.maximalIdeal R := by
      by_cases hile : i ≤ q.natDegree
      · by_contra hnotm
        have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hile), hnotm⟩
        exact absurd (Finset.le_max' S i hiS) (not_le_of_gt hi)
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hile)]
        exact Ideal.zero_mem _
    simp only [f, Polynomial.coeff_C_mul]
    exact Ideal.mul_mem_left _ u hqi

end OMA.S_mo_327967_Proof

theorem OMA.solution : type_of% @OMA.S_mo_327967.main := by
  intro K L _ _ _ _ R m hm
  let B : Subring L := (integralClosure R L).toSubring
  let mB : Ideal B := m
  have hmB : mB.IsMaximal := hm
  let A : LocalSubring L := LocalSubring.ofPrime B mB
  obtain ⟨V, hAV⟩ := A.exists_le_valuationSubring
  have hBA : B ≤ A.toSubring := LocalSubring.le_ofPrime B mB
  have hBV : B ≤ V.toSubring := hBA.trans hAV.1
  have h_mem_m_iff :
      ∀ b : B,
        b ∈ mB ↔ (⟨b.1, hBV b.2⟩ : V) ∈ IsLocalRing.maximalIdeal V := by
    intro b
    have h1 : b ∈ mB ↔
        (algebraMap B A.toSubring b) ∈ IsLocalRing.maximalIdeal A.toSubring := by
      have hunder : (IsLocalRing.maximalIdeal A.toSubring).under B = mB :=
        IsLocalization.AtPrime.under_maximalIdeal A.toSubring mB
      exact (SetLike.ext_iff.mp hunder b).symm
    have h2 :
        (algebraMap B A.toSubring b) ∈ IsLocalRing.maximalIdeal A.toSubring ↔
        (⟨b.1, hBV b.2⟩ : V) ∈ IsLocalRing.maximalIdeal V := by
      rw [IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal,
        mem_nonunits_iff, mem_nonunits_iff]
      have : IsLocalHom (Subring.inclusion hAV.1) := hAV.2
      have hiff := isUnit_map_iff (Subring.inclusion hAV.1) (algebraMap B A.toSubring b)
      exact not_congr hiff.symm
    exact h1.trans h2
  have h_comap_R :
      ∀ r : R, r ∈ IsLocalRing.maximalIdeal R → algebraMap R (integralClosure R L) r ∈ m := by
    have : Algebra.IsIntegral R (integralClosure R L) :=
      ⟨fun b => integralClosure.isIntegral b⟩
    have hmax : (m.comap (algebraMap R (integralClosure R L))).IsMaximal :=
      Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := R) (S := integralClosure R L) m
    have heq : m.comap (algebraMap R (integralClosure R L)) = IsLocalRing.maximalIdeal R :=
      IsLocalRing.eq_maximalIdeal hmax
    intro r hr
    rw [← heq, Ideal.mem_comap] at hr
    exact hr
  have hVA : V.toSubring ≤ A.toSubring := by
    intro x hxV
    obtain ⟨f, k, hfx, hfk, hfhi⟩ := OMA.S_mo_327967_Proof.exists_normalized_poly R x
    set n : ℕ := f.natDegree
    have hkn : k ≤ n :=
      Polynomial.le_natDegree_of_ne_zero (by rw [hfk]; exact one_ne_zero)
    let c : ℕ → L := fun i => algebraMap R L (f.coeff i)
    have hcB : ∀ i, c i ∈ integralClosure R L := fun i =>
      (integralClosure R L).algebraMap_mem (f.coeff i)
    let u : ℕ → L := fun d => ∑ r ∈ Finset.range (n - d + 1), c (d + r) * x ^ r
    have hu_eq : ∀ d, d ≤ n →
        u d * x ^ d + ∑ i ∈ Finset.range d, c i * x ^ i = 0 := by
      intro d hd
      have h1 : u d * x ^ d = ∑ r ∈ Finset.range (n - d + 1), c (d + r) * x ^ (d + r) := by
        simp only [u, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [pow_add]; ring
      rw [h1, add_comm]
      have h2 :
          ∑ i ∈ Finset.range d, c i * x ^ i +
            ∑ r ∈ Finset.range (n - d + 1), c (d + r) * x ^ (d + r) =
          ∑ i ∈ Finset.range (n + 1), c i * x ^ i := by
        rw [← Finset.sum_range_add (fun i => c i * x ^ i) d (n - d + 1)]
        rw [show d + (n - d + 1) = n + 1 by omega]
      rw [h2]
      have h3 : f.eval₂ (algebraMap R L) x = ∑ i ∈ Finset.range (n + 1), c i * x ^ i := by
        rw [Polynomial.eval₂_eq_sum_range]
      rw [← h3, hfx]
    have hu_step : ∀ d, d < n → u d = c d + u (d + 1) * x := by
      intro d hd
      simp only [u]
      have hsub : n - d + 1 = (n - (d + 1) + 1) + 1 := by omega
      rw [hsub, Finset.sum_range_succ']
      simp only [add_zero, pow_zero, mul_one, add_comm (∑ r ∈ Finset.range _, _)]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hidx : d + (r + 1) = d + 1 + r := by omega
      rw [hidx, pow_succ]
      ring
    have hstep_mul :
        ∀ d, 0 < d → d ≤ n →
          ∀ (huB : u d ∈ integralClosure R L),
            (⟨u d, huB⟩ : B) ∈ mB →
            ∃ huxB : u d * x ∈ integralClosure R L,
              (⟨u d * x, huxB⟩ : B) ∈ mB := by
      intro d hd hdn huB hum
      have hsum_fin :
          u d * x ^ d + ∑ i : Fin d, c (i : ℕ) * x ^ (i : ℕ) = 0 := by
        rw [Fin.sum_univ_eq_sum_range (fun i => c i * x ^ i) d]
        exact hu_eq d hdn
      have huxB : u d * x ∈ integralClosure R L :=
        OMA.S_mo_327967_Proof.mem_integralClosure_of_mul_pow_add_sum_eq_zero
          R x (u d) huB d hd (fun i => c (i : ℕ)) (fun i => hcB (i : ℕ)) hsum_fin
      refine ⟨huxB, ?_⟩
      rw [h_mem_m_iff]
      have huV : (⟨u d, hBV huB⟩ : V) ∈ IsLocalRing.maximalIdeal V := (h_mem_m_iff _).mp hum
      have hmul :
          (⟨u d * x, hBV huxB⟩ : V) = (⟨u d, hBV huB⟩ : V) * (⟨x, hxV⟩ : V) := rfl
      rw [hmul]
      exact Ideal.mul_mem_right _ _ huV
    have hind : ∀ t : ℕ, k < n - t →
        ∃ hB : u (n - t) ∈ integralClosure R L,
          (⟨u (n - t), hB⟩ : B) ∈ mB := by
      intro t
      induction t with
      | zero =>
        intro hklt
        simp only [Nat.sub_zero] at hklt ⊢
        have hun : u n = c n := by
          simp [u]
        have hB : u n ∈ integralClosure R L := by rw [hun]; exact hcB n
        refine ⟨hB, ?_⟩
        have hcn : (⟨u n, hB⟩ : integralClosure R L) = algebraMap R (integralClosure R L) (f.coeff n) := by
          ext; exact hun
        change (⟨u n, hB⟩ : integralClosure R L) ∈ m
        rw [hcn]
        exact h_comap_R (f.coeff n) (hfhi n hklt)
      | succ t ih =>
        intro hklt
        have hprev_lt : k < n - t := by omega
        obtain ⟨hB_prev, hm_prev⟩ := ih hprev_lt
        have hd_lt : n - (t + 1) < n := by omega
        have hd_eq : n - (t + 1) + 1 = n - t := by omega
        have hd1_pos : 0 < n - t := by omega
        have hd1_le : n - t ≤ n := Nat.sub_le n t
        obtain ⟨huxB, huxm⟩ := hstep_mul (n - t) hd1_pos hd1_le hB_prev hm_prev
        have hstep := hu_step (n - (t + 1)) hd_lt
        rw [hd_eq] at hstep
        have hB : u (n - (t + 1)) ∈ integralClosure R L := by
          rw [hstep]
          exact add_mem (hcB _) huxB
        refine ⟨hB, ?_⟩
        have hcm : (⟨c (n - (t + 1)), hcB _⟩ : B) ∈ mB :=
          h_comap_R (f.coeff (n - (t + 1))) (hfhi _ hklt)
        have hadd :
            (⟨u (n - (t + 1)), hB⟩ : B) =
              ⟨c (n - (t + 1)), hcB _⟩ + ⟨u (n - t) * x, huxB⟩ := by
          ext; exact hstep
        rw [hadd]
        exact Ideal.add_mem mB hcm huxm
    have huk : ∃ hB : u k ∈ integralClosure R L,
        (⟨u k, hB⟩ : B) ∉ mB := by
      by_cases hkeq : k = n
      · have huk1 : u k = 1 := by
          simp only [u, c, hkeq, Nat.sub_self, zero_add, Finset.range_one, Finset.sum_singleton,
            add_zero, pow_zero, mul_one]
          rw [← hkeq, hfk, map_one]
        have hB : u k ∈ integralClosure R L := by rw [huk1]; exact one_mem _
        refine ⟨hB, ?_⟩
        have h1 : (⟨u k, hB⟩ : B) = 1 := by ext; exact huk1
        rw [h1]
        intro h1m
        exact hmB.ne_top ((Ideal.eq_top_iff_one _).mpr h1m)
      · have hklt : k < n := lt_of_le_of_ne hkn hkeq
        have hklt' : k < n - (n - (k + 1)) := by omega
        obtain ⟨hB1, hm1⟩ := hind (n - (k + 1)) hklt'
        have hd_eq : n - (n - (k + 1)) = k + 1 := by omega
        have hB1' : u (k + 1) ∈ integralClosure R L := by rwa [hd_eq] at hB1
        have hm1' : (⟨u (k + 1), hB1'⟩ : B) ∈ mB := by
          have heq_sub : (⟨u (k + 1), hB1'⟩ : B) = ⟨u (n - (n - (k + 1))), hB1⟩ := by
            ext; exact congrArg u hd_eq.symm
          rw [heq_sub]
          exact hm1
        obtain ⟨huxB, huxm⟩ := hstep_mul (k + 1) (Nat.succ_pos k) (Nat.succ_le_of_lt hklt) hB1' hm1'
        have hstep := hu_step k hklt
        have hck : c k = 1 := by simp [c, hfk]
        rw [hck] at hstep
        have hB : u k ∈ integralClosure R L := by
          rw [hstep]
          exact add_mem (one_mem _) huxB
        refine ⟨hB, ?_⟩
        intro hkm
        have h1eq : (1 : B) = ⟨u k, hB⟩ - ⟨u (k + 1) * x, huxB⟩ := by
          ext
          change (1 : L) = u k - u (k + 1) * x
          rw [hstep]; ring
        have h1m : (1 : B) ∈ mB := by
          rw [h1eq]
          exact Ideal.sub_mem mB hkm huxm
        exact hmB.ne_top ((Ideal.eq_top_iff_one _).mpr h1m)
    obtain ⟨hukB, huk_notm⟩ := huk
    have hk_pos : 0 < k := by
      by_contra hk0
      have hkeq0 : k = 0 := Nat.eq_zero_of_not_pos hk0
      subst hkeq0
      have h0 := hu_eq 0 hkn
      simp only [pow_zero, mul_one, Finset.range_zero, Finset.sum_empty, add_zero] at h0
      have hu0 : (⟨u 0, hukB⟩ : B) = 0 := by ext; exact h0
      exact huk_notm (hu0 ▸ Ideal.zero_mem mB)
    have hsum_k : u k * x ^ k + ∑ i : Fin k, c (i : ℕ) * x ^ (i : ℕ) = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun i => c i * x ^ i) k]
      exact hu_eq k hkn
    have hukxB : u k * x ∈ integralClosure R L :=
      OMA.S_mo_327967_Proof.mem_integralClosure_of_mul_pow_add_sum_eq_zero
        R x (u k) hukB k hk_pos (fun i => c (i : ℕ)) (fun i => hcB (i : ℕ)) hsum_k
    let sB : B := ⟨u k, hukB⟩
    let bB : B := ⟨u k * x, hukxB⟩
    have hs_mem : sB ∈ mB.primeCompl := huk_notm
    have hs_ne : u k ≠ 0 := by
      intro h0
      have h0B : (⟨u k, hukB⟩ : B) = 0 := by ext; exact h0
      exact huk_notm (h0B ▸ Ideal.zero_mem mB)
    let y : A.toSubring := IsLocalization.mk' A.toSubring bB ⟨sB, hs_mem⟩
    have hy_eq : (y : L) = x := by
      have hspec := IsLocalization.mk'_spec' A.toSubring bB ⟨sB, hs_mem⟩
      have hval := congrArg Subtype.val hspec
      change u k * (y : L) = u k * x at hval
      exact mul_left_cancel₀ hs_ne hval
    rw [← hy_eq]
    exact y.2
  have hVA_eq : V.toSubring = A.toSubring := le_antisymm hVA hAV.1
  refine ⟨?_, ⟨V, hVA_eq⟩⟩
  let e1 : V.toSubring ≃+* A.toSubring := RingEquiv.subringCongr hVA_eq
  let e2 : A.toSubring ≃+* Localization.AtPrime m := (LocalSubring.ofPrimeEquiv B mB).symm.toRingEquiv
  let e : V.toSubring ≃+* Localization.AtPrime m := e1.trans e2
  have : ValuationRing V.toSubring := inferInstanceAs (ValuationRing V)
  exact Function.Surjective.valuationRing e.toRingHom e.surjective
