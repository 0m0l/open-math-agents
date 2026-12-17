import OMAStatements.S_mo_72924

namespace SimpleSheafCounterexample

open OMA.S_mo_72924 Polynomial

private lemma chart₀_C_eq_chart₁_C (K : Type) [Field K] (a : K) :
    chart₀ K (C a) = chart₁ K (C a) := by
  simp [chart₀, chart₁]

private lemma chart₀_mul_chart₁_X (K : Type) [Field K] :
    chart₀ K X * chart₁ K X = 1 := by
  have h0 : chart₀ K X = LaurentPolynomial.T 1 := by simp [chart₀]
  have h1 : chart₁ K X = LaurentPolynomial.T (-1) := by simp [chart₁]
  rw [h0, h1, ← LaurentPolynomial.T_add, show (1 : ℤ) + -1 = 0 by omega,
    LaurentPolynomial.T_zero]

private lemma chart₀_injective (K : Type) [Field K] :
    Function.Injective (chart₀ K) := by
  unfold chart₀
  exact Polynomial.toLaurent_injective

private lemma coeff_C_of_ne_zero (K : Type) [Field K] (a : K) {n : ℕ} (hn : n ≠ 0) :
    (C a).coeff n = 0 := by
  rw [Polynomial.coeff_C]
  split_ifs
  · omega
  · rfl

private noncomputable def revPoly (K : Type) [Field K] (q : K[X]) (d : ℕ) : K[X] :=
  ∑ i ∈ Finset.range (d + 1), C (q.coeff i) * X ^ (d - i)

private lemma coeff_revPoly (K : Type) [Field K] (q : K[X]) (d k : ℕ) (hk : k ≤ d) :
    (revPoly K q d).coeff k = q.coeff (d - k) := by
  unfold revPoly
  rw [Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single (d - k)]
  · have hsub : d - (d - k) = k := by omega
    rw [hsub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
  · intro i hi hne
    rw [Finset.mem_range] at hi
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs
    · omega
    · exact mul_zero _
  · intro hmem
    exfalso
    apply hmem
    rw [Finset.mem_range]
    omega

private lemma coeff_revPoly_of_gt (K : Type) [Field K] (q : K[X]) (d k : ℕ) (hk : d < k) :
    (revPoly K q d).coeff k = 0 := by
  unfold revPoly
  rw [Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i _
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs
  · omega
  · exact mul_zero _

private lemma eq_sum_range_C_mul_X_pow (K : Type) [Field K] (q : K[X]) :
    q = ∑ i ∈ Finset.range (q.natDegree + 1), C (q.coeff i) * X ^ i := by
  apply Polynomial.ext
  intro n
  rw [Polynomial.finsetSum_coeff]
  by_cases hn : n ≤ q.natDegree
  · rw [Finset.sum_eq_single n]
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
    · intro i _ hne
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      split_ifs
      · omega
      · exact mul_zero _
    · intro hmem
      exfalso
      apply hmem
      rw [Finset.mem_range]
      omega
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs
    · omega
    · exact mul_zero _

private lemma chart₀_X_pow_mul_chart₁ (K : Type) [Field K] (q : K[X]) :
    chart₀ K (X ^ q.natDegree) * chart₁ K q = chart₀ K (revPoly K q q.natDegree) := by
  let d := q.natDegree
  have hq : q = ∑ i ∈ Finset.range (d + 1), C (q.coeff i) * X ^ i :=
    eq_sum_range_C_mul_X_pow K q
  calc
    chart₀ K (X ^ d) * chart₁ K q
        = chart₀ K (X ^ d) * chart₁ K (∑ i ∈ Finset.range (d + 1), C (q.coeff i) * X ^ i) := by
            congr 1
            exact congrArg (chart₁ K) hq
    _ = ∑ i ∈ Finset.range (d + 1), chart₀ K (X ^ d) * chart₁ K (C (q.coeff i) * X ^ i) := by
            rw [map_sum, Finset.mul_sum]
    _ = ∑ i ∈ Finset.range (d + 1), chart₀ K (C (q.coeff i) * X ^ (d - i)) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [Finset.mem_range] at hi
            simp only [map_mul, map_pow]
            rw [← chart₀_C_eq_chart₁_C K (q.coeff i)]
            have hpow : chart₀ K X ^ d * chart₁ K X ^ i = chart₀ K X ^ (d - i) := by
              have hd : d - i + i = d := by omega
              calc
                chart₀ K X ^ d * chart₁ K X ^ i
                    = chart₀ K X ^ (d - i + i) * chart₁ K X ^ i := by rw [hd]
                _ = chart₀ K X ^ (d - i) * (chart₀ K X ^ i * chart₁ K X ^ i) := by
                      rw [pow_add, mul_assoc]
                _ = chart₀ K X ^ (d - i) * (chart₀ K X * chart₁ K X) ^ i := by
                      rw [← mul_pow]
                _ = chart₀ K X ^ (d - i) := by
                      rw [chart₀_mul_chart₁_X K, one_pow, mul_one]
            calc
              chart₀ K X ^ d * (chart₀ K (C (q.coeff i)) * chart₁ K X ^ i)
                  = chart₀ K (C (q.coeff i)) * (chart₀ K X ^ d * chart₁ K X ^ i) := by ring
              _ = chart₀ K (C (q.coeff i)) * chart₀ K X ^ (d - i) := by rw [hpow]
    _ = chart₀ K (revPoly K q d) := by
            unfold revPoly
            rw [map_sum]

private lemma endRing_eq_C (K : Type) [Field K] (p q : K[X])
    (h : chart₀ K p = chart₁ K q) :
    p = C (p.coeff 0) ∧ q = C (p.coeff 0) := by
  let d := q.natDegree
  have hrev_eq : X ^ d * p = revPoly K q d := by
    apply chart₀_injective K
    rw [map_mul, h]
    exact chart₀_X_pow_mul_chart₁ K q
  have hp : p = C (p.coeff 0) := by
    apply Polynomial.ext
    intro n
    by_cases hn0 : n = 0
    · rw [hn0, Polynomial.coeff_C_zero]
    · rw [coeff_C_of_ne_zero K (p.coeff 0) hn0]
      have h1 : p.coeff n = (X ^ d * p).coeff (d + n) := by
        rw [mul_comm (X ^ d) p, add_comm d n, Polynomial.coeff_mul_X_pow]
      rw [h1, hrev_eq]
      exact coeff_revPoly_of_gt K q d (d + n) (by omega)
  have hrev_C : revPoly K q d = C (p.coeff 0) * X ^ d := by
    rw [← hrev_eq, mul_comm (X ^ d) p]
    exact congrArg (· * X ^ d) hp
  have hq : q = C (p.coeff 0) := by
    apply Polynomial.ext
    intro n
    by_cases hn : n ≤ d
    · have hsub : d - (d - n) = n := by omega
      have h1 : q.coeff n = (revPoly K q d).coeff (d - n) := by
        rw [coeff_revPoly K q d (d - n) (by omega), hsub]
      rw [h1, hrev_C, Polynomial.coeff_C_mul]
      by_cases hn0 : n = 0
      · rw [hn0, Nat.sub_zero, Polynomial.coeff_X_pow_self, mul_one, Polynomial.coeff_C_zero]
      · rw [coeff_C_of_ne_zero K (p.coeff 0) hn0, Polynomial.coeff_X_pow]
        split_ifs
        · omega
        · exact mul_zero _
    · have hlt : q.natDegree < n := by change d < n; omega
      have hn0 : n ≠ 0 := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, coeff_C_of_ne_zero K (p.coeff 0) hn0]
  exact ⟨hp, hq⟩

private lemma endRing_isUnit (K : Type) [Field K] (e : endRing K) (he : e ≠ 0) :
    IsUnit e := by
  obtain ⟨hp, hq⟩ := endRing_eq_C K e.1.1 e.1.2 e.2
  let c : K := e.1.1.coeff 0
  have hp' : e.1.1 = C c := hp
  have hq' : e.1.2 = C c := hq
  have hc : c ≠ 0 := by
    intro h0
    apply he
    apply Subtype.ext
    apply Prod.ext
    · change e.1.1 = 0
      rw [hp', h0, map_zero]
    · change e.1.2 = 0
      rw [hq', h0, map_zero]
  let e' : endRing K := ⟨(C c⁻¹, C c⁻¹), chart₀_C_eq_chart₁_C K c⁻¹⟩
  refine ⟨⟨e, e', ?_, ?_⟩, rfl⟩
  · apply Subtype.ext
    apply Prod.ext
    · change e.1.1 * C c⁻¹ = 1
      rw [hp', ← map_mul, mul_inv_cancel₀ hc, map_one]
    · change e.1.2 * C c⁻¹ = 1
      rw [hq', ← map_mul, mul_inv_cancel₀ hc, map_one]
  · apply Subtype.ext
    apply Prod.ext
    · change C c⁻¹ * e.1.1 = 1
      rw [hp', ← map_mul, inv_mul_cancel₀ hc, map_one]
    · change C c⁻¹ * e.1.2 = 1
      rw [hq', ← map_mul, inv_mul_cancel₀ hc, map_one]

private lemma exists_proper_nonzero_ideal (K : Type) [Field K] :
    ∃ I J : Ideal K[X], I.FG ∧ J.FG ∧ I.map (chart₀ K) = J.map (chart₁ K) ∧
      (I ≠ ⊥ ∨ J ≠ ⊥) ∧ (I ≠ ⊤ ∨ J ≠ ⊤) := by
  refine ⟨Ideal.span {(X : K[X])}, ⊤, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨{X}, ?_⟩
    rw [Finset.coe_singleton]
  · refine ⟨{1}, ?_⟩
    rw [Finset.coe_singleton]
    exact (Ideal.eq_top_iff_one _).mpr (Ideal.subset_span (Set.mem_singleton (1 : K[X])))
  · have hI_map : (Ideal.span {(X : K[X])}).map (chart₀ K) = ⊤ := by
      rw [Ideal.eq_top_iff_one]
      have hX : chart₀ K X ∈ (Ideal.span {(X : K[X])}).map (chart₀ K) :=
        Ideal.mem_map_of_mem (chart₀ K) (Ideal.subset_span (Set.mem_singleton X))
      have h1 : chart₁ K X * chart₀ K X ∈ (Ideal.span {(X : K[X])}).map (chart₀ K) :=
        Ideal.mul_mem_left _ (chart₁ K X) hX
      rw [mul_comm, chart₀_mul_chart₁_X K] at h1
      exact h1
    have hJ_map : (⊤ : Ideal K[X]).map (chart₁ K) = ⊤ := by
      rw [Ideal.eq_top_iff_one]
      have h1 : chart₁ K 1 ∈ (⊤ : Ideal K[X]).map (chart₁ K) :=
        Ideal.mem_map_of_mem (chart₁ K) Submodule.mem_top
      rwa [map_one] at h1
    rw [hI_map, hJ_map]
  · refine Or.inr fun h => ?_
    have h1 : (1 : K[X]) ∈ (⊤ : Ideal K[X]) := Submodule.mem_top
    rw [h, Ideal.mem_bot] at h1
    exact one_ne_zero h1
  · refine Or.inl fun h => ?_
    have h1 : (1 : K[X]) ∈ Ideal.span {(X : K[X])} := (Ideal.eq_top_iff_one _).mp h
    rw [Ideal.mem_span_singleton] at h1
    rcases h1 with ⟨r, hr⟩
    have hev := congrArg (Polynomial.eval 0) hr
    simp only [Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_X, zero_mul] at hev
    exact one_ne_zero hev

theorem main_proof : ∀ (K : Type) [Field K], (∀ e : endRing K, e ≠ 0 → IsUnit e) ∧
    ∃ I J : Ideal K[X], I.FG ∧ J.FG ∧ I.map (chart₀ K) = J.map (chart₁ K) ∧
      (I ≠ ⊥ ∨ J ≠ ⊥) ∧ (I ≠ ⊤ ∨ J ≠ ⊤) := by
  intro K _
  exact ⟨endRing_isUnit K, exists_proper_nonzero_ideal K⟩

end SimpleSheafCounterexample

theorem OMA.solution : type_of% @OMA.S_mo_72924.main := SimpleSheafCounterexample.main_proof
