import OMAStatements.S_mo_221170

namespace OMA.P_mo_221170

open OMA.S_mo_221170

/-! ### 1. Sparse reciprocal integer polynomials and their basic properties -/

noncomputable def polyP (n : ℕ) : Polynomial ℤ :=
  Polynomial.C 2 * Polynomial.X ^ (2 * n) + Polynomial.X ^ (n + 1) +
    Polynomial.X ^ (n - 1) + Polynomial.C 2

private lemma polyP_eval_zero {n : ℕ} (hn : 2 ≤ n) : (polyP n).eval 0 = 2 := by
  have h1 : 2 * n ≠ 0 := by omega
  have h2 : n + 1 ≠ 0 := by omega
  have h3 : n - 1 ≠ 0 := by omega
  simp [polyP, zero_pow h1, zero_pow h2, zero_pow h3]

private lemma polyP_ne_zero {n : ℕ} (hn : 2 ≤ n) : polyP n ≠ 0 := by
  intro h
  have := polyP_eval_zero hn
  simp [h] at this

private lemma polyP_coeff_top {n : ℕ} (hn : 2 ≤ n) : (polyP n).coeff (2 * n) = 2 := by
  have h1 : 2 * n ≠ n + 1 := by omega
  have h2 : 2 * n ≠ n - 1 := by omega
  have h3 : 2 * n ≠ 0 := by omega
  rw [polyP, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow,
    Polynomial.coeff_C]
  simp [h1, h2, h3]

private lemma polyP_natDegree_le {n : ℕ} (hn : 2 ≤ n) : (polyP n).natDegree ≤ 2 * n := by
  unfold polyP
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le _)
    · exact (Polynomial.natDegree_X_pow_le _).trans (by omega)
  · exact (Polynomial.natDegree_X_pow_le _).trans (by omega)

private lemma polyP_natDegree {n : ℕ} (hn : 2 ≤ n) : (polyP n).natDegree = 2 * n := by
  refine le_antisymm (polyP_natDegree_le hn) ?_
  apply Polynomial.le_natDegree_of_ne_zero
  rw [polyP_coeff_top hn]
  norm_num

private lemma polyP_leadingCoeff {n : ℕ} (hn : 2 ≤ n) : (polyP n).leadingCoeff = 2 := by
  rw [Polynomial.leadingCoeff, polyP_natDegree hn, polyP_coeff_top hn]

private lemma polyLength_add_le (f g : Polynomial ℤ) :
    polyLength (f + g) ≤ polyLength f + polyLength g := by
  classical
  unfold polyLength
  let S : Finset ℕ := (f + g).support ∪ f.support ∪ g.support
  have hfg : (f + g).support ⊆ S := Finset.subset_union_left.trans Finset.subset_union_left
  have hf : f.support ⊆ S := Finset.subset_union_right.trans Finset.subset_union_left
  have hg : g.support ⊆ S := Finset.subset_union_right
  have sum_eq (p : Polynomial ℤ) (hp : p.support ⊆ S) :
      p.support.sum (fun i => (p.coeff i).natAbs) = S.sum (fun i => (p.coeff i).natAbs) := by
    refine Finset.sum_subset hp fun i _ hi => ?_
    simp [Polynomial.notMem_support_iff.mp hi]
  rw [sum_eq (f + g) hfg, sum_eq f hf, sum_eq g hg, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Polynomial.coeff_add]
  exact Int.natAbs_add_le _ _

private lemma polyLength_C_mul_X_pow_le (c : ℤ) (k : ℕ) :
    polyLength (Polynomial.C c * Polynomial.X ^ k) ≤ c.natAbs := by
  classical
  unfold polyLength
  have hsub : (Polynomial.C c * Polynomial.X ^ k).support ⊆ {k} := by
    intro i hi
    rw [Finset.mem_singleton]
    by_contra hne
    rw [Polynomial.mem_support_iff] at hi
    apply hi
    rw [Polynomial.coeff_C_mul_X_pow]
    exact if_neg hne
  refine (Finset.sum_le_sum_of_subset hsub).trans ?_
  simp

private lemma polyLength_C_le (c : ℤ) : polyLength (Polynomial.C c) ≤ c.natAbs := by
  simpa using polyLength_C_mul_X_pow_le c 0

private lemma polyLength_X_pow_le (k : ℕ) : polyLength (Polynomial.X ^ k : Polynomial ℤ) ≤ 1 := by
  simpa using polyLength_C_mul_X_pow_le 1 k

private lemma polyP_length_le (n : ℕ) : polyLength (polyP n) ≤ 6 := by
  unfold polyP
  calc polyLength (Polynomial.C 2 * Polynomial.X ^ (2 * n) + Polynomial.X ^ (n + 1) +
        Polynomial.X ^ (n - 1) + Polynomial.C 2)
      ≤ polyLength (Polynomial.C 2 * Polynomial.X ^ (2 * n) + Polynomial.X ^ (n + 1) +
          Polynomial.X ^ (n - 1)) + polyLength (Polynomial.C 2) := polyLength_add_le _ _
    _ ≤ polyLength (Polynomial.C 2 * Polynomial.X ^ (2 * n) + Polynomial.X ^ (n + 1)) +
          polyLength (Polynomial.X ^ (n - 1)) + polyLength (Polynomial.C 2) := by
          gcongr; exact polyLength_add_le _ _
    _ ≤ polyLength (Polynomial.C 2 * Polynomial.X ^ (2 * n)) + polyLength (Polynomial.X ^ (n + 1)) +
          polyLength (Polynomial.X ^ (n - 1)) + polyLength (Polynomial.C 2) := by
          gcongr; exact polyLength_add_le _ _
    _ ≤ 2 + 1 + 1 + 2 := by
          have h1 := polyLength_C_mul_X_pow_le 2 (2 * n)
          have h2 := polyLength_X_pow_le (n + 1)
          have h3 := polyLength_X_pow_le (n - 1)
          have h4 := polyLength_C_le 2
          omega

private lemma exp_pow_add_inv_pow (θ : ℝ) (k : ℕ) :
    let z := Complex.exp (↑θ * Complex.I)
    z ^ k + z⁻¹ ^ k = 2 * ↑(Real.cos ((k : ℝ) * θ)) := by
  intro z
  have hz : z ^ k = Complex.exp (↑((k : ℝ) * θ) * Complex.I) := by
    dsimp [z]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hzinv : z⁻¹ ^ k = Complex.exp (↑(-((k : ℝ) * θ)) * Complex.I) := by
    dsimp [z]
    rw [← Complex.exp_neg, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hz, hzinv, Complex.exp_mul_I, Complex.exp_mul_I]
  push_cast
  rw [Complex.cos_neg, Complex.sin_neg]
  ring

private lemma polyP_aeval_exp {n : ℕ} (hn : 2 ≤ n) {θ : ℝ}
    (hθ : 4 * Real.cos ((n : ℝ) * θ) + 2 * Real.cos θ = 0) :
    Polynomial.aeval (Complex.exp (↑θ * Complex.I)) (polyP n) = 0 := by
  set z := Complex.exp (↑θ * Complex.I)
  have hz0 : z ≠ 0 := Complex.exp_ne_zero _
  have hsum1 := exp_pow_add_inv_pow θ n
  have hsum2 : z + z⁻¹ = 2 * ↑(Real.cos θ) := by
    simpa using exp_pow_add_inv_pow θ 1
  have hsum_eq : 2 * (z ^ n + z⁻¹ ^ n) + (z + z⁻¹) = 0 := by
    rw [hsum1, hsum2]
    have hc : (4 * Real.cos ((n : ℝ) * θ) + 2 * Real.cos θ : ℂ) = 0 := by
      exact_mod_cast hθ
    linear_combination hc
  have hinvn : z ^ n * z⁻¹ ^ n = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hz0, one_pow]
  have hnm1 : z ^ n * z⁻¹ = z ^ (n - 1) := by
    have hn1 : n = (n - 1) + 1 := by omega
    conv_lhs => rw [hn1, pow_succ]
    rw [mul_assoc, mul_inv_cancel₀ hz0, mul_one]
  have h2n : z ^ n * z ^ n = z ^ (2 * n) := by
    rw [← pow_add, two_mul]
  have hnplus : z ^ n * z = z ^ (n + 1) := by
    rw [pow_succ]
  have hmul : z ^ n * (2 * (z ^ n + z⁻¹ ^ n) + (z + z⁻¹)) =
      Polynomial.aeval z (polyP n) := by
    calc z ^ n * (2 * (z ^ n + z⁻¹ ^ n) + (z + z⁻¹))
        = 2 * (z ^ n * z ^ n) + (z ^ n * z) + (z ^ n * z⁻¹) + 2 * (z ^ n * z⁻¹ ^ n) := by ring
      _ = 2 * z ^ (2 * n) + z ^ (n + 1) + z ^ (n - 1) + 2 := by
          rw [h2n, hnplus, hnm1, hinvn, mul_one]
      _ = Polynomial.aeval z (polyP n) := by
          rw [polyP, map_add, map_add, map_add, map_mul, map_pow, map_pow, map_pow,
            Polynomial.aeval_C, Polynomial.aeval_X]
          norm_num
  rw [← hmul, hsum_eq, mul_zero]

/-! ### 2. Recursive IVT construction of `(n_k, θ_k)` -/

noncomputable def trigF (n : ℕ) (θ : ℝ) : ℝ :=
  4 * Real.cos ((n : ℝ) * θ) + 2 * Real.cos θ

private lemma continuous_trigF (n : ℕ) : Continuous (trigF n) := by
  unfold trigF
  exact (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).add
    (continuous_const.mul Real.continuous_cos)

private lemma trigF_base_pos : 0 < trigF 2 (Real.pi / 6) := by
  unfold trigF
  have h1 : Real.cos (((2 : ℕ) : ℝ) * (Real.pi / 6)) = 1 / 2 := by
    have : ((2 : ℕ) : ℝ) * (Real.pi / 6) = Real.pi / 3 := by norm_num; ring
    rw [this, Real.cos_pi_div_three]
  have h2 : Real.cos (Real.pi / 6) = √3 / 2 := Real.cos_pi_div_six
  rw [h1, h2]
  have hsqrt : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
  linarith

private lemma trigF_base_neg : trigF 2 (Real.pi / 3) < 0 := by
  unfold trigF
  have h1 : Real.cos (((2 : ℕ) : ℝ) * (Real.pi / 3)) = -(1 / 2) := by
    have : ((2 : ℕ) : ℝ) * (Real.pi / 3) = Real.pi - Real.pi / 3 := by norm_num; ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]
  have h2 : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
  rw [h1, h2]
  norm_num

private lemma exists_base_theta :
    ∃ θ : ℝ, Real.pi / 6 < θ ∧ θ < Real.pi / 3 ∧ trigF 2 θ = 0 := by
  have hab : Real.pi / 6 ≤ Real.pi / 3 := by linarith [Real.pi_pos]
  have hmem : (0 : ℝ) ∈ Set.Icc (-trigF 2 (Real.pi / 6)) (-trigF 2 (Real.pi / 3)) :=
    ⟨by linarith [trigF_base_pos], by linarith [trigF_base_neg]⟩
  obtain ⟨θ, hθ_mem, hθ_eq⟩ := intermediate_value_Icc hab
    (continuous_trigF 2).neg.continuousOn hmem
  have hzero : trigF 2 θ = 0 := by
    change -trigF 2 θ = 0 at hθ_eq
    linarith
  refine ⟨θ, ?_, ?_, hzero⟩
  · refine lt_of_le_of_ne hθ_mem.1 ?_
    intro heq
    have := trigF_base_pos
    linarith [heq ▸ hzero]
  · refine lt_of_le_of_ne hθ_mem.2 ?_
    intro heq
    have := trigF_base_neg
    linarith [heq ▸ hzero]

private lemma exists_next_step {n : ℕ} (hn : 2 ≤ n) {θ : ℝ}
    (hθ1 : Real.pi / 6 < θ) (hθ2 : θ < Real.pi / 3) :
    ∃ n' : ℕ, ∃ θ' : ℝ, n + 1 ≤ n' ∧ 2 ≤ n' ∧
      Real.pi / 6 < θ' ∧ θ' < Real.pi / 3 ∧ θ < θ' ∧
      θ' - θ ≤ Real.exp (-(2 * (n : ℝ) + 3)) ∧ trigF n' θ' = 0 := by
  set δ : ℝ := min ((Real.pi / 3 - θ) / 2) (Real.exp (-(2 * (n : ℝ) + 3)))
  have hδ_pos : 0 < δ := lt_min (by linarith) (Real.exp_pos _)
  have hδ1 : δ < Real.pi / 3 - θ := (min_le_left _ _).trans_lt (by linarith)
  have hδ2 : δ ≤ Real.exp (-(2 * (n : ℝ) + 3)) := min_le_right _ _
  obtain ⟨m, hm⟩ := exists_nat_gt (3 * Real.pi / δ)
  let n' : ℕ := max (n + 1) m
  have hn'1 : n + 1 ≤ n' := le_max_left _ _
  have hn'2 : 2 ≤ n' := by omega
  have hn'_pos : (0 : ℝ) < (n' : ℝ) := by exact_mod_cast (by omega : 0 < n')
  have hm_le : (m : ℝ) ≤ (n' : ℝ) := by exact_mod_cast le_max_right (n + 1) m
  have h3pi : 3 * Real.pi < (n' : ℝ) * δ := by
    have : 3 * Real.pi / δ < (n' : ℝ) := hm.trans_le hm_le
    exact (div_lt_iff₀ hδ_pos).mp this
  let M : ℤ := ⌊(n' : ℝ) * θ / (2 * Real.pi)⌋ + 1
  have h2pi_pos : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
  have hM_lt : (n' : ℝ) * θ < 2 * (M : ℝ) * Real.pi := by
    have hfl : (n' : ℝ) * θ / (2 * Real.pi) < (M : ℝ) := by
      dsimp [M]
      push_cast
      exact Int.lt_floor_add_one _
    have := (div_lt_iff₀ h2pi_pos).mp hfl
    linarith
  have hM_le : 2 * (M : ℝ) * Real.pi ≤ (n' : ℝ) * θ + 2 * Real.pi := by
    have hfl : (M : ℝ) - 1 ≤ (n' : ℝ) * θ / (2 * Real.pi) := by
      dsimp [M]
      push_cast
      linarith [Int.floor_le ((n' : ℝ) * θ / (2 * Real.pi))]
    have := (le_div_iff₀ h2pi_pos).mp hfl
    linarith
  let a : ℝ := 2 * (M : ℝ) * Real.pi / (n' : ℝ)
  let b : ℝ := (2 * (M : ℝ) + 1) * Real.pi / (n' : ℝ)
  have ha_gt : θ < a := by
    dsimp [a]
    rw [lt_div_iff₀ hn'_pos]
    linarith
  have hab : a ≤ b := by
    dsimp [a, b]
    apply div_le_div_of_nonneg_right _ hn'_pos.le
    nlinarith [Real.pi_pos]
  have hb_lt : b < θ + δ := by
    dsimp [b]
    rw [div_lt_iff₀ hn'_pos]
    nlinarith [Real.pi_pos]
  have ha_pos : 0 < trigF n' a := by
    unfold trigF
    have hna : (n' : ℝ) * a = 0 + (M : ℝ) * (2 * Real.pi) := by
      dsimp [a]
      field_simp [hn'_pos.ne']
      ring
    rw [hna, Real.cos_add_int_mul_two_pi, Real.cos_zero]
    linarith [Real.neg_one_le_cos a]
  have hb_neg : trigF n' b < 0 := by
    unfold trigF
    have hnb : (n' : ℝ) * b = Real.pi + (M : ℝ) * (2 * Real.pi) := by
      dsimp [b]
      field_simp [hn'_pos.ne']
      ring
    rw [hnb, Real.cos_add_int_mul_two_pi, Real.cos_pi]
    linarith [Real.cos_le_one b]
  have hmem : (0 : ℝ) ∈ Set.Icc (-trigF n' a) (-trigF n' b) :=
    ⟨by linarith, by linarith⟩
  obtain ⟨θ', hθ'_mem, hθ'_eq⟩ := intermediate_value_Icc hab
    (continuous_trigF n').neg.continuousOn hmem
  have hzero : trigF n' θ' = 0 := by
    change -trigF n' θ' = 0 at hθ'_eq
    linarith
  refine ⟨n', θ', hn'1, hn'2, ?_, ?_, ?_, ?_, hzero⟩
  · exact hθ1.trans (ha_gt.trans_le hθ'_mem.1)
  · exact (hθ'_mem.2.trans_lt hb_lt).trans (by linarith)
  · exact ha_gt.trans_le hθ'_mem.1
  · exact (sub_le_sub_right (hθ'_mem.2.trans_lt hb_lt).le θ).trans (by linarith)

private noncomputable def seqPair :
    ℕ → { p : ℕ × ℝ // 2 ≤ p.1 ∧ Real.pi / 6 < p.2 ∧ p.2 < Real.pi / 3 ∧ trigF p.1 p.2 = 0 }
  | 0 =>
    let θ₀ := Classical.choose exists_base_theta
    let h := Classical.choose_spec exists_base_theta
    ⟨(2, θ₀), le_rfl, h.1, h.2.1, h.2.2⟩
  | k + 1 =>
    let prev := seqPair k
    let h := exists_next_step prev.2.1 prev.2.2.1 prev.2.2.2.1
    ⟨(Classical.choose h, Classical.choose (Classical.choose_spec h)),
      (Classical.choose_spec (Classical.choose_spec h)).2.1,
      (Classical.choose_spec (Classical.choose_spec h)).2.2.1,
      (Classical.choose_spec (Classical.choose_spec h)).2.2.2.1,
      (Classical.choose_spec (Classical.choose_spec h)).2.2.2.2.2.2⟩

private noncomputable def seqN (k : ℕ) : ℕ := (seqPair k).1.1

private noncomputable def seqTheta (k : ℕ) : ℝ := (seqPair k).1.2

private lemma seqN_ge_two (k : ℕ) : 2 ≤ seqN k := (seqPair k).2.1

private lemma seqTheta_gt (k : ℕ) : Real.pi / 6 < seqTheta k := (seqPair k).2.2.1

private lemma seqTheta_lt (k : ℕ) : seqTheta k < Real.pi / 3 := (seqPair k).2.2.2.1

private lemma seqTrigF_eq (k : ℕ) : trigF (seqN k) (seqTheta k) = 0 := (seqPair k).2.2.2.2

private lemma seqStep_prop (k : ℕ) :
    seqN k + 1 ≤ seqN (k + 1) ∧
    seqTheta k < seqTheta (k + 1) ∧
    seqTheta (k + 1) - seqTheta k ≤ Real.exp (-(2 * (seqN k : ℝ) + 3)) := by
  let prev := seqPair k
  let h := exists_next_step prev.2.1 prev.2.2.1 prev.2.2.2.1
  have hs := Classical.choose_spec (Classical.choose_spec h)
  exact ⟨hs.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1⟩

private lemma seqN_strictMono : StrictMono seqN :=
  strictMono_nat_of_lt_succ fun k => by have := (seqStep_prop k).1; omega

private lemma seqTheta_strictMono : StrictMono seqTheta :=
  strictMono_nat_of_lt_succ fun k => (seqStep_prop k).2.1

private lemma seqN_add_le (k m : ℕ) : seqN k + m ≤ seqN (k + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep := (seqStep_prop (k + m)).1
    have heq : k + (m + 1) = k + m + 1 := by omega
    rw [heq]
    omega

/-! ### 3. Algebraic / non-root-of-unity properties -/

private lemma norm_multiset_prod_complex (s : Multiset ℂ) :
    ‖s.prod‖ = (s.map fun x => ‖x‖).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih => simp [ih]

private lemma multiset_prod_le_one (s : Multiset ℝ) (hs : ∀ x ∈ s, 0 ≤ x ∧ x ≤ 1) :
    s.prod ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.prod_cons]
    have ha := hs a (Multiset.mem_cons_self a s)
    have ih' := ih fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    nlinarith

private lemma cos_bounds {θ : ℝ} (h1 : Real.pi / 6 < θ) (h2 : θ < Real.pi / 3) :
    0 < Real.cos θ ∧ Real.cos θ < 1 := by
  have hpos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hlt : Real.cos θ < 1 := by
    have h1' := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0)
      (by linarith [Real.pi_pos] : θ ≤ Real.pi) (by linarith [Real.pi_pos] : 0 < θ)
    simpa using h1'
  exact ⟨hpos, hlt⟩

private lemma not_root_of_unity_of_trigF {n : ℕ} (_hn : 2 ≤ n) {θ : ℝ}
    (h1 : Real.pi / 6 < θ) (h2 : θ < Real.pi / 3) (h0 : trigF n θ = 0) :
    ¬ IsRootOfUnity (Complex.exp (↑θ * Complex.I)) := by
  rintro ⟨m, hm_pos, hm_eq⟩
  set z : ℂ := Complex.exp (↑θ * Complex.I)
  have hz_inv : z⁻¹ = z ^ (m - 1) := by
    apply inv_eq_of_mul_eq_one_right
    have hm1 : 1 + (m - 1) = m := by omega
    conv_lhs => arg 1; rw [← pow_one z]
    rw [← pow_add, hm1, hm_eq]
  have hz_int : IsIntegral ℤ z := by
    refine ⟨Polynomial.X ^ m - 1, ?_, ?_⟩
    · exact Polynomial.monic_X_pow_sub_C 1 hm_pos.ne'
    · simp [hm_eq]
  have hzinv_int : IsIntegral ℤ z⁻¹ := by
    rw [hz_inv]
    exact hz_int.pow (m - 1)
  set xℂ : ℂ := ((Real.cos θ : ℝ) : ℂ)
  have hx_eq : xℂ = -(z ^ n + z⁻¹ ^ n) := by
    have hsum1 := exp_pow_add_inv_pow θ n
    have hcos_eq : Real.cos θ = -(2 * Real.cos ((n : ℝ) * θ)) := by
      unfold trigF at h0
      linarith
    have hx_c : xℂ = -(2 * (Real.cos ((n : ℝ) * θ) : ℂ)) := by
      dsimp [xℂ]
      exact_mod_cast hcos_eq
    rw [hx_c, ← hsum1]
  have hx_int_C : IsIntegral ℤ xℂ := by
    rw [hx_eq]
    exact (hz_int.pow n |>.add (hzinv_int.pow n)).neg
  have eval₂_ofReal (p : Polynomial ℤ) :
      ((Polynomial.eval₂ (Int.castRingHom ℝ) (Real.cos θ) p : ℝ) : ℂ) =
        Polynomial.eval₂ (Int.castRingHom ℂ) xℂ p := by
    rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [xℂ]
  have hx_int_R : IsIntegral ℤ (Real.cos θ) := by
    obtain ⟨p, hp_monic, hp_eval⟩ := hx_int_C
    refine ⟨p, hp_monic, ?_⟩
    apply Complex.ofReal_injective
    change ((Polynomial.eval₂ (Int.castRingHom ℝ) (Real.cos θ) p : ℝ) : ℂ) = 0
    rw [eval₂_ofReal p]
    exact hp_eval
  set P : Polynomial ℤ := minpoly ℤ (Real.cos θ)
  have hP_monic : P.Monic := minpoly.monic hx_int_R
  have hP_aeval_R : Polynomial.aeval (Real.cos θ) P = 0 := minpoly.aeval ℤ (Real.cos θ)
  have hPQ : minpoly ℚ (Real.cos θ) = P.map (Int.castRingHom ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions ℚ ℝ hx_int_R
  have hcos_bds := cos_bounds h1 h2
  have hcos_ne : Real.cos θ ≠ 0 := hcos_bds.1.ne'
  have hx_q_R : IsIntegral ℚ (Real.cos θ) := hx_int_R.tower_top
  have hPQ_c0 : (P.map (Int.castRingHom ℚ)).coeff 0 ≠ 0 := by
    rw [← hPQ]
    exact minpoly.coeff_zero_ne_zero hx_q_R hcos_ne
  have hP_c0 : P.coeff 0 ≠ 0 := by
    intro h0c
    apply hPQ_c0
    simp [h0c]
  set Pℂ : Polynomial ℂ := P.map (Int.castRingHom ℂ)
  have hPℂ_monic : Pℂ.Monic := hP_monic.map (Int.castRingHom ℂ)
  have hPℂ_splits : Pℂ.Splits := IsAlgClosed.splits Pℂ
  have hPℂ_prod : Pℂ = (Pℂ.roots.map fun y => Polynomial.X - Polynomial.C y).prod := by
    have := hPℂ_splits.eq_prod_roots
    rw [hPℂ_monic.leadingCoeff, map_one, one_mul] at this
    exact this
  have hPℂ_eval0 : (P.coeff 0 : ℂ) = (Pℂ.roots.map fun y => -y).prod := by
    have h1 := congrArg (Polynomial.eval 0) hPℂ_prod
    have h0' : Pℂ.eval 0 = (P.coeff 0 : ℂ) := by
      simp [Pℂ, Polynomial.coeff_zero_eq_eval_zero]
    rw [h0', Polynomial.eval_multiset_prod, Multiset.map_map] at h1
    simpa [Function.comp_def] using h1
  have hprod_ge_one : 1 ≤ (Pℂ.roots.map fun y => ‖y‖).prod := by
    have hnorm := congrArg norm hPℂ_eval0
    rw [norm_multiset_prod_complex, Multiset.map_map] at hnorm
    have hneg : (Pℂ.roots.map (fun x => ‖-x‖)) = Pℂ.roots.map (fun x => ‖x‖) := by
      congr 1; funext x; exact norm_neg x
    simp only [Function.comp_def] at hnorm
    rw [hneg] at hnorm
    have h1int : (1 : ℝ) ≤ ‖(P.coeff 0 : ℂ)‖ := by
      rw [Complex.norm_intCast]
      exact_mod_cast Int.one_le_abs hP_c0
    linarith
  have hx_q_C : IsIntegral ℚ xℂ := hx_int_C.tower_top
  have hPℂ_aeval_x : Polynomial.aeval xℂ P = 0 := by
    change Polynomial.eval₂ (Int.castRingHom ℂ) xℂ P = 0
    rw [← eval₂_ofReal P]
    have hR : Polynomial.eval₂ (Int.castRingHom ℝ) (Real.cos θ) P = 0 := hP_aeval_R
    rw [hR, Complex.ofReal_zero]
  have hPQ_eq_x : minpoly ℚ xℂ = P.map (Int.castRingHom ℚ) := by
    rw [← hPQ]
    refine (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hx_q_R) ?_
      (minpoly.monic hx_q_R)).symm
    rw [hPQ]
    change Polynomial.aeval xℂ (P.map (algebraMap ℤ ℚ)) = 0
    rw [Polynomial.aeval_map_algebraMap]
    exact hPℂ_aeval_x
  have hPℂ_ne : Pℂ ≠ 0 := hPℂ_monic.ne_zero
  have hx_root : xℂ ∈ Pℂ.roots := by
    rw [Polynomial.mem_roots hPℂ_ne, Polynomial.IsRoot, Polynomial.eval_map]
    simpa [Polynomial.aeval_def] using hPℂ_aeval_x
  have hz_q_C : IsIntegral ℚ z := hz_int.tower_top
  have hroot_le_one : ∀ y ∈ Pℂ.roots, ‖y‖ ≤ 1 := by
    intro y hy
    have hy_eval : (minpoly ℚ xℂ).aeval y = 0 := by
      rw [hPQ_eq_x]
      have hy0 : Pℂ.eval y = 0 := (Polynomial.mem_roots hPℂ_ne).mp hy
      have : Pℂ = (P.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) := by
        ext k; simp [Pℂ]
      rw [this, Polynomial.eval_map] at hy0
      exact hy0
    let Kx := IntermediateField.adjoin ℚ ({xℂ} : Set ℂ)
    let Kz := IntermediateField.adjoin ℚ ({z} : Set ℂ)
    let pb := IntermediateField.adjoin.powerBasis hx_q_C
    have hpb_gen : pb.gen = ⟨xℂ, IntermediateField.mem_adjoin_simple_self ℚ xℂ⟩ :=
      IntermediateField.adjoin.powerBasis_gen hx_q_C
    have hpb_min : minpoly ℚ pb.gen = minpoly ℚ xℂ := by
      have haeval_pb : (minpoly ℚ xℂ).aeval pb.gen = 0 := by
        apply Subtype.ext
        have h1 : (Kx.val ((minpoly ℚ xℂ).aeval pb.gen) : ℂ) =
            (minpoly ℚ xℂ).aeval (Kx.val pb.gen) :=
          (Polynomial.aeval_algHom_apply Kx.val pb.gen _).symm
        have hval : Kx.val pb.gen = xℂ := congrArg Subtype.val hpb_gen
        change (Kx.val ((minpoly ℚ xℂ).aeval pb.gen) : ℂ) = 0
        rw [h1, hval, minpoly.aeval]
      exact (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hx_q_C) haeval_pb
        (minpoly.monic hx_q_C)).symm
    have hy_pb : Polynomial.aeval y (minpoly ℚ pb.gen) = 0 := by
      rw [hpb_min]
      exact hy_eval
    let φ : ↥Kx →ₐ[ℚ] ℂ := pb.lift y hy_pb
    have hφ_gen : φ ⟨xℂ, IntermediateField.mem_adjoin_simple_self ℚ xℂ⟩ = y := by
      have hg := pb.lift_gen y hy_pb
      rwa [hpb_gen] at hg
    have hx_in_z : xℂ ∈ Kz := by
      have hzmem : z ∈ Kz := IntermediateField.mem_adjoin_simple_self ℚ z
      have h2z : 2 * xℂ = z + z⁻¹ := by
        have := exp_pow_add_inv_pow θ 1
        simpa [xℂ, z] using this.symm
      have hdiv : xℂ = (z + z⁻¹) / 2 := by linear_combination h2z / 2
      rw [hdiv]
      exact div_mem (add_mem hzmem (inv_mem hzmem)) (ofNat_mem Kz 2)
    have hle : Kx ≤ Kz :=
      IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hx_in_z)
    let ι : ↥Kx →ₐ[ℚ] ↥Kz := IntermediateField.inclusion hle
    let _alg1 : Algebra ↥Kx ↥Kz := RingHom.toAlgebra ι.toRingHom
    let _alg2 : Algebra ↥Kx ℂ := RingHom.toAlgebra φ.toRingHom
    have _tower : IsScalarTower ℚ ↥Kx ↥Kz :=
      IsScalarTower.of_algebraMap_eq' (by ext a; simp [ι, RingHom.algebraMap_toAlgebra])
    have _finQ : Module.Finite ℚ ↥Kz :=
      IntermediateField.finiteDimensional_adjoin fun w hw => hw ▸ hz_q_C
    have _finKx : Module.Finite ↥Kx ↥Kz := Module.Finite.of_restrictScalars_finite ℚ ↥Kx ↥Kz
    have _algKx : Algebra.IsAlgebraic ↥Kx ↥Kz := Algebra.IsAlgebraic.of_finite ↥Kx ↥Kz
    let ψ : ↥Kz →ₐ[↥Kx] ℂ := IsAlgClosed.lift
    have hψ_x : ψ ⟨xℂ, hx_in_z⟩ = y := by
      have h1 : ψ (algebraMap ↥Kx ↥Kz ⟨xℂ, IntermediateField.mem_adjoin_simple_self ℚ xℂ⟩) =
          algebraMap ↥Kx ℂ ⟨xℂ, IntermediateField.mem_adjoin_simple_self ℚ xℂ⟩ :=
        ψ.commutes _
      change ψ (ι ⟨xℂ, IntermediateField.mem_adjoin_simple_self ℚ xℂ⟩) =
        φ ⟨xℂ, IntermediateField.mem_adjoin_simple_self ℚ xℂ⟩ at h1
      rwa [hφ_gen] at h1
    let z' : ↥Kz := ⟨z, IntermediateField.mem_adjoin_simple_self ℚ z⟩
    have hz'_pow : z' ^ m = 1 := by
      ext; simp [z', hm_eq]
    have hψz'_pow : (ψ z') ^ m = 1 := by
      rw [← map_pow, hz'_pow, map_one]
    have hψz'_norm : ‖ψ z'‖ = 1 := by
      have hpow : ‖ψ z'‖ ^ m = 1 := by
        rw [← norm_pow, hψz'_pow, norm_one]
      rcases lt_trichotomy ‖ψ z'‖ 1 with hlt | heq | hgt
      · exfalso
        have hlt1 : ‖ψ z'‖ ^ m < 1 := pow_lt_one₀ (norm_nonneg _) hlt hm_pos.ne'
        linarith
      · exact heq
      · exfalso
        have hgt1 : 1 < ‖ψ z'‖ ^ m := one_lt_pow₀ hgt hm_pos.ne'
        linarith
    have hrel : (2 : ↥Kz) * ⟨xℂ, hx_in_z⟩ = z' + z'⁻¹ := by
      ext
      change ((2 : ↥Kz) : ℂ) * xℂ = z + z⁻¹
      rw [show ((2 : ↥Kz) : ℂ) = 2 from rfl]
      have hsum := exp_pow_add_inv_pow θ 1
      dsimp at hsum
      simpa [xℂ, z] using hsum.symm
    have hψ_rel : (2 : ℂ) * y = ψ z' + (ψ z')⁻¹ := by
      have h := congrArg ψ hrel
      simpa [map_mul, map_add, map_inv₀, map_ofNat, hψ_x] using h
    have hnorm_rel : 2 * ‖y‖ ≤ ‖ψ z'‖ + ‖(ψ z')⁻¹‖ := by
      calc 2 * ‖y‖ = ‖(2 : ℂ) * y‖ := by rw [norm_mul, Complex.norm_ofNat]
        _ = ‖ψ z' + (ψ z')⁻¹‖ := by rw [hψ_rel]
        _ ≤ ‖ψ z'‖ + ‖(ψ z')⁻¹‖ := norm_add_le _ _
    rw [norm_inv, hψz'_norm, inv_one] at hnorm_rel
    linarith
  have hx_norm_lt : ‖xℂ‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcos_bds.1]
    exact hcos_bds.2
  have hprod_lt_one : (Pℂ.roots.map fun y => ‖y‖).prod < 1 := by
    have hcons := Multiset.cons_erase hx_root
    conv_lhs => rw [← hcons, Multiset.map_cons, Multiset.prod_cons]
    have herase_le : ((Pℂ.roots.erase xℂ).map fun y => ‖y‖).prod ≤ 1 := by
      apply multiset_prod_le_one
      intro r hr
      rw [Multiset.mem_map] at hr
      obtain ⟨y, hy, rfl⟩ := hr
      exact ⟨norm_nonneg y, hroot_le_one y (Multiset.mem_of_mem_erase hy)⟩
    calc ‖xℂ‖ * ((Pℂ.roots.erase xℂ).map fun y => ‖y‖).prod
        ≤ ‖xℂ‖ * 1 := mul_le_mul_of_nonneg_left herase_le (norm_nonneg xℂ)
      _ = ‖xℂ‖ := mul_one _
      _ < 1 := hx_norm_lt
  linarith

/-! ### 4. Distance bound and exponential approximation -/

private lemma norm_exp_sub_exp_le (x y : ℝ) :
    ‖Complex.exp (↑x * Complex.I) - Complex.exp (↑y * Complex.I)‖ ≤ |x - y| := by
  have hdecomp : Complex.exp (↑x * Complex.I) - Complex.exp (↑y * Complex.I) =
      Complex.exp (↑((x + y) / 2) * Complex.I) *
        (Complex.exp (↑((x - y) / 2) * Complex.I) - Complex.exp (↑(-((x - y) / 2)) * Complex.I)) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    congr 1 <;> congr 1 <;> push_cast <;> ring
  have hdiff : Complex.exp (↑((x - y) / 2) * Complex.I) -
      Complex.exp (↑(-((x - y) / 2)) * Complex.I) =
      2 * Complex.I * ↑(Real.sin ((x - y) / 2)) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg]
    ring
  rw [hdecomp, hdiff, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  calc 2 * |Real.sin ((x - y) / 2)|
      ≤ 2 * |(x - y) / 2| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num)
    _ = |x - y| := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring

private lemma seqTheta_bddAbove : BddAbove (Set.range seqTheta) :=
  ⟨Real.pi / 3, fun _ ⟨k, hk⟩ => hk ▸ (seqTheta_lt k).le⟩

private noncomputable def thetaInf : ℝ := iSup seqTheta

private lemma seqTheta_lt_thetaInf (k : ℕ) : seqTheta k < thetaInf :=
  (seqStep_prop k).2.1.trans_le (le_ciSup seqTheta_bddAbove (k + 1))

private lemma thetaInf_le : thetaInf ≤ Real.pi / 3 :=
  ciSup_le fun k => (seqTheta_lt k).le

private lemma tendsto_seqTheta : Filter.Tendsto seqTheta Filter.atTop (nhds thetaInf) :=
  tendsto_atTop_ciSup seqTheta_strictMono.monotone seqTheta_bddAbove

private lemma exp_two_gt_seven : (7 : ℝ) < Real.exp 2 := by
  have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h2 : (2.7 : ℝ) ^ 2 < (Real.exp 1) ^ 2 := by nlinarith
  have he : (Real.exp 1) ^ 2 = Real.exp 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
  linarith

private lemma thetaInf_sub_seqTheta_lt (k : ℕ) :
    thetaInf - seqTheta k < Real.exp (-(2 * (seqN k : ℝ) + 1)) := by
  let r : ℝ := Real.exp (-2 : ℝ)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_inv : r = (Real.exp 2)⁻¹ := Real.exp_neg 2
  have hr_lt : r < 1 / 4 := by
    rw [hr_inv]
    exact (inv_lt_iff_one_lt_mul₀ (by linarith [exp_two_gt_seven])).mpr (by linarith [exp_two_gt_seven])
  have hgeom (m : ℕ) :
      seqTheta (k + m) - seqTheta k ≤
        Real.exp (-(2 * (seqN k : ℝ) + 3)) * ((Finset.range m).sum fun j => r ^ j) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hstep := (seqStep_prop (k + m)).2.2
      have hnk : (seqN k : ℝ) + (m : ℝ) ≤ (seqN (k + m) : ℝ) := by
        exact_mod_cast seqN_add_le k m
      have hexp_le : Real.exp (-(2 * (seqN (k + m) : ℝ) + 3)) ≤
          Real.exp (-(2 * (seqN k : ℝ) + 3)) * r ^ m := by
        have harg : -(2 * (seqN (k + m) : ℝ) + 3) ≤ -(2 * (seqN k : ℝ) + 3) + (m : ℝ) * (-2) := by
          linarith
        have hrm : Real.exp (-(2 * (seqN k : ℝ) + 3) + (m : ℝ) * (-2)) =
            Real.exp (-(2 * (seqN k : ℝ) + 3)) * r ^ m := by
          rw [Real.exp_add, Real.exp_nat_mul]
        exact (Real.exp_le_exp.mpr harg).trans_eq hrm
      rw [Finset.sum_range_succ, mul_add]
      have hsplit : seqTheta (k + (m + 1)) - seqTheta k =
          (seqTheta (k + m) - seqTheta k) + (seqTheta (k + m + 1) - seqTheta (k + m)) := by
        rw [← add_assoc]
        ring
      rw [hsplit]
      linarith
  have hsum_le (m : ℕ) : ((Finset.range m).sum fun j => r ^ j) ≤ 2 := by
    have hgs : ((Finset.range m).sum fun j => r ^ j) * (1 - r) = 1 - r ^ m := by
      linarith [geom_sum_mul r m]
    have hlt1 : 1 - r ^ m ≤ 1 := by
      have : 0 ≤ r ^ m := pow_nonneg hr_pos.le m
      linarith
    have hmul : ((Finset.range m).sum fun j => r ^ j) * (1 - r) ≤ 1 := by linarith
    have h1r : (3 / 4 : ℝ) < 1 - r := by linarith
    have hsum_nn : 0 ≤ (Finset.range m).sum fun j => r ^ j :=
      Finset.sum_nonneg fun _ _ => pow_nonneg hr_pos.le _
    have h34 : ((Finset.range m).sum fun j => r ^ j) * (3 / 4) ≤ 1 :=
      (mul_le_mul_of_nonneg_left h1r.le hsum_nn).trans hmul
    linarith
  have hbound (m : ℕ) :
      seqTheta (k + m) - seqTheta k ≤ 2 * Real.exp (-(2 * (seqN k : ℝ) + 3)) := by
    refine (hgeom m).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hsum_le m) (Real.exp_pos _).le
  have htend : Filter.Tendsto (fun m => seqTheta (m + k) - seqTheta k) Filter.atTop
      (nhds (thetaInf - seqTheta k)) := by
    have hshift : Filter.Tendsto (fun m => seqTheta (m + k)) Filter.atTop (nhds thetaInf) :=
      tendsto_seqTheta.comp (Filter.tendsto_add_atTop_nat k)
    exact hshift.sub tendsto_const_nhds
  have hbound' (m : ℕ) :
      seqTheta (m + k) - seqTheta k ≤ 2 * Real.exp (-(2 * (seqN k : ℝ) + 3)) := by
    simpa [add_comm m k] using hbound m
  have hlim : thetaInf - seqTheta k ≤ 2 * Real.exp (-(2 * (seqN k : ℝ) + 3)) :=
    le_of_tendsto htend (Filter.Eventually.of_forall hbound')
  have h2lt : 2 * Real.exp (-(2 * (seqN k : ℝ) + 3)) < Real.exp (-(2 * (seqN k : ℝ) + 1)) := by
    have hsplit : Real.exp (-(2 * (seqN k : ℝ) + 1)) =
        Real.exp 2 * Real.exp (-(2 * (seqN k : ℝ) + 3)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hsplit]
    exact mul_lt_mul_of_pos_right (by linarith [exp_two_gt_seven]) (Real.exp_pos _)
  exact hlim.trans_lt h2lt

/-! ### 5. Primitive minimal polynomials and height / degree growth bounds -/

private lemma root_bound_of_polyP {n : ℕ} (hn : 2 ≤ n) {z : ℂ}
    (hz : (polyP n).map (Int.castRingHom ℂ) |>.IsRoot z) :
    ‖z‖ ≤ 2 ∧ max (Real.log ‖z‖) 0 ≤ Real.log 2 / ((n : ℝ) - 1) := by
  have heval : 2 * z ^ (2 * n) + z ^ (n + 1) + z ^ (n - 1) + 2 = 0 := by
    have h := hz
    rw [Polynomial.IsRoot, Polynomial.eval_map] at h
    simpa [polyP, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
      Polynomial.eval₂_C, Polynomial.eval₂_X] using h
  have hnr_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  by_cases hle1 : ‖z‖ ≤ 1
  · refine ⟨hle1.trans (by norm_num), ?_⟩
    have hlog : Real.log ‖z‖ ≤ 0 := by
      by_cases hz0 : ‖z‖ = 0
      · simp [hz0]
      · have hp : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz0)
        exact Real.log_nonpos hp.le hle1
    rw [max_eq_right hlog]
    exact div_nonneg (Real.log_nonneg (by norm_num)) hnr_pos.le
  · have hlt1 : 1 < ‖z‖ := lt_of_not_ge hle1
    have h2n : 2 * ‖z‖ ^ (2 * n) ≤ 4 * ‖z‖ ^ (n + 1) := by
      have hsub : 2 * z ^ (2 * n) = -(z ^ (n + 1) + z ^ (n - 1) + 2) := by
        linear_combination heval
      have hnorm : 2 * ‖z‖ ^ (2 * n) = ‖-(z ^ (n + 1) + z ^ (n - 1) + 2)‖ := by
        rw [← hsub, norm_mul, norm_pow, Complex.norm_ofNat]
      have htri : ‖-(z ^ (n + 1) + z ^ (n - 1) + 2)‖ ≤ ‖z‖ ^ (n + 1) + ‖z‖ ^ (n - 1) + 2 := by
        rw [norm_neg]
        calc ‖z ^ (n + 1) + z ^ (n - 1) + 2‖
            ≤ ‖z ^ (n + 1) + z ^ (n - 1)‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
          _ ≤ ‖z ^ (n + 1)‖ + ‖z ^ (n - 1)‖ + 2 := by
              rw [Complex.norm_ofNat]
              gcongr
              exact norm_add_le _ _
          _ = ‖z‖ ^ (n + 1) + ‖z‖ ^ (n - 1) + 2 := by simp [norm_pow]
      have hp1 : 1 ≤ ‖z‖ ^ (n + 1) := one_le_pow₀ hlt1.le
      have hp2 : ‖z‖ ^ (n - 1) ≤ ‖z‖ ^ (n + 1) :=
        pow_le_pow_right₀ hlt1.le (by omega)
      linarith
    have hpow_le : ‖z‖ ^ (n - 1) ≤ 2 := by
      have hsplit : (2 * n : ℕ) = (n - 1) + (n + 1) := by omega
      have hzn1_pos : 0 < ‖z‖ ^ (n + 1) := pow_pos (lt_trans zero_lt_one hlt1) _
      rw [hsplit, pow_add] at h2n
      nlinarith
    have hz_le2 : ‖z‖ ≤ 2 := by
      have h1 : ‖z‖ ≤ ‖z‖ ^ (n - 1) := by
        simpa using pow_le_pow_right₀ hlt1.le (by omega : 1 ≤ n - 1)
      exact h1.trans hpow_le
    have hlog_le : Real.log ‖z‖ ≤ Real.log 2 / ((n : ℝ) - 1) := by
      have hpos : 0 < ‖z‖ := lt_trans zero_lt_one hlt1
      have hlog1 : Real.log (‖z‖ ^ (n - 1)) ≤ Real.log 2 :=
        Real.log_le_log (pow_pos hpos _) hpow_le
      rw [Real.log_pow] at hlog1
      have hnat : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      rw [hnat] at hlog1
      exact (le_div_iff₀' hnr_pos).mpr hlog1
    refine ⟨hz_le2, max_le hlog_le ?_⟩
    exact div_nonneg (Real.log_nonneg (by norm_num)) hnr_pos.le

private lemma exists_primitive_minpoly {z : ℂ} (hz : IsIntegral ℚ z) :
    ∃ g : Polynomial ℤ, g ≠ 0 ∧ g.IsPrimitive ∧ g.natDegree = (minpoly ℚ z).natDegree ∧
      Polynomial.aeval z g = 0 ∧
      g.map (Int.castRingHom ℚ) ∣ minpoly ℚ z ∧
      minpoly ℚ z ∣ g.map (Int.castRingHom ℚ) := by
  classical
  set p := minpoly ℚ z
  set d : ℕ := p.support.prod fun i => (p.coeff i).den
  have hd_pos : 0 < d := Finset.prod_pos fun i _ => (p.coeff i).pos
  have hd_ne : (d : ℚ) ≠ 0 := by exact_mod_cast hd_pos.ne'
  let q : Polynomial ℤ :=
    p.support.sum fun i =>
      Polynomial.C (((d / (p.coeff i).den : ℕ) : ℤ) * (p.coeff i).num) * Polynomial.X ^ i
  have hq_map : q.map (Int.castRingHom ℚ) = Polynomial.C (d : ℚ) * p := by
    ext i
    rw [Polynomial.coeff_C_mul]
    simp only [q, Polynomial.coeff_map, Int.coe_castRingHom, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul_X_pow]
    by_cases hi : i ∈ p.support
    · rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, Int.cast_mul, Int.cast_natCast]
        have hdvd : (p.coeff i).den ∣ d := Finset.dvd_prod_of_mem _ hi
        have hmul_den : ((d / (p.coeff i).den : ℕ) : ℚ) * ((p.coeff i).den : ℚ) = (d : ℚ) := by
          exact_mod_cast Nat.div_mul_cancel hdvd
        calc (((d / (p.coeff i).den : ℕ) : ℚ) * ((p.coeff i).num : ℚ))
            = ((d / (p.coeff i).den : ℕ) : ℚ) * (p.coeff i * ((p.coeff i).den : ℚ)) := by
                rw [Rat.mul_den_eq_num]
          _ = (((d / (p.coeff i).den : ℕ) : ℚ) * ((p.coeff i).den : ℚ)) * p.coeff i := by ring
          _ = (d : ℚ) * p.coeff i := by rw [hmul_den]
      · intro j _ hj; simp [Ne.symm hj]
      · intro hni; exact absurd hi hni
    · have h0 : p.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
      rw [h0, mul_zero, Int.cast_eq_zero]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hne : j ≠ i := fun h => hi (h ▸ hj)
      simp [Ne.symm hne]
  have hp_ne : p ≠ 0 := minpoly.ne_zero hz
  have hq_ne : q ≠ 0 := by
    intro h0
    have h := hq_map
    rw [h0, Polynomial.map_zero] at h
    have hC0 : Polynomial.C (d : ℚ) ≠ 0 := Polynomial.C_ne_zero.mpr hd_ne
    exact mul_ne_zero hC0 hp_ne h.symm
  let g := q.primPart
  have hg_ne : g ≠ 0 := Polynomial.primPart_ne_zero q
  have hg_prim : g.IsPrimitive := Polynomial.isPrimitive_primPart q
  have hq_fac : q = Polynomial.C q.content * g := Polynomial.eq_C_content_mul_primPart q
  have hc_ne : q.content ≠ 0 := fun h => hq_ne ((Polynomial.content_eq_zero_iff).mp h)
  have hg_map_eq : g.map (Int.castRingHom ℚ) =
      Polynomial.C ((d : ℚ) / (q.content : ℚ)) * p := by
    have h1 := congrArg (Polynomial.map (Int.castRingHom ℚ)) hq_fac
    rw [hq_map, Polynomial.map_mul, Polynomial.map_C, Int.coe_castRingHom] at h1
    have hcq_ne : (q.content : ℚ) ≠ 0 := by exact_mod_cast hc_ne
    have hmul : Polynomial.C ((q.content : ℚ)⁻¹) * (Polynomial.C (q.content : ℚ) *
        g.map (Int.castRingHom ℚ)) = Polynomial.C ((q.content : ℚ)⁻¹) * (Polynomial.C (d : ℚ) * p) :=
      congrArg (Polynomial.C ((q.content : ℚ)⁻¹) * ·) h1.symm
    rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hcq_ne, Polynomial.C_1, one_mul,
      ← mul_assoc, ← Polynomial.C_mul, mul_comm ((q.content : ℚ)⁻¹) (d : ℚ), ← div_eq_mul_inv] at hmul
    exact hmul
  have hdu_ne : (d : ℚ) / (q.content : ℚ) ≠ 0 := div_ne_zero hd_ne (by exact_mod_cast hc_ne)
  have hg_deg : g.natDegree = p.natDegree := by
    have h1 : (g.map (Int.castRingHom ℚ)).natDegree = g.natDegree := by
      apply Polynomial.natDegree_map_eq_of_injective Int.cast_injective
    rw [← h1, hg_map_eq, Polynomial.natDegree_C_mul hdu_ne]
  have hg_aeval : Polynomial.aeval z g = 0 := by
    have h1 : Polynomial.aeval z (g.map (Int.castRingHom ℚ)) = 0 := by
      rw [hg_map_eq, map_mul, minpoly.aeval, mul_zero]
    change Polynomial.aeval z (g.map (algebraMap ℤ ℚ)) = 0 at h1
    rwa [Polynomial.aeval_map_algebraMap] at h1
  have hg_dvd_p : g.map (Int.castRingHom ℚ) ∣ p := by
    refine ⟨Polynomial.C ((q.content : ℚ) / (d : ℚ)), ?_⟩
    rw [hg_map_eq, mul_assoc, mul_comm p, ← mul_assoc, ← Polynomial.C_mul]
    have hinv : ((d : ℚ) / (q.content : ℚ)) * ((q.content : ℚ) / (d : ℚ)) = 1 := by
      field_simp [hd_ne, hc_ne]
    rw [hinv, Polynomial.C_1, one_mul]
  have hp_dvd_g : p ∣ g.map (Int.castRingHom ℚ) :=
    ⟨Polynomial.C ((d : ℚ) / (q.content : ℚ)), by rw [hg_map_eq, mul_comm]⟩
  exact ⟨g, hg_ne, hg_prim, hg_deg, hg_aeval, hg_dvd_p, hp_dvd_g⟩

private noncomputable def coeffL1 (p : Polynomial ℂ) : ℝ :=
  p.support.sum fun i => ‖p.coeff i‖

private lemma coeffL1_add_le (p q : Polynomial ℂ) : coeffL1 (p + q) ≤ coeffL1 p + coeffL1 q := by
  classical
  unfold coeffL1
  let S : Finset ℕ := (p + q).support ∪ p.support ∪ q.support
  have hsum (r : Polynomial ℂ) (hr : r.support ⊆ S) :
      r.support.sum (fun i => ‖r.coeff i‖) = S.sum (fun i => ‖r.coeff i‖) := by
    refine Finset.sum_subset hr fun i _ hi => ?_
    simp [Polynomial.notMem_support_iff.mp hi]
  rw [hsum (p + q) (Finset.subset_union_left.trans Finset.subset_union_left),
    hsum p (Finset.subset_union_right.trans Finset.subset_union_left),
    hsum q Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Polynomial.coeff_add]
  exact norm_add_le _ _

private lemma coeffL1_C_mul_X_pow (c : ℂ) (k : ℕ) :
    coeffL1 (Polynomial.C c * Polynomial.X ^ k) ≤ ‖c‖ := by
  classical
  unfold coeffL1
  have hsub : (Polynomial.C c * Polynomial.X ^ k).support ⊆ {k} := by
    intro i hi
    rw [Finset.mem_singleton]
    by_contra hne
    rw [Polynomial.mem_support_iff] at hi
    apply hi
    rw [Polynomial.coeff_C_mul_X_pow]
    exact if_neg hne
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => norm_nonneg _).trans ?_
  simp

private lemma coeffL1_sum_le {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) :
    coeffL1 (s.sum f) ≤ s.sum fun k => coeffL1 (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeffL1]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (coeffL1_add_le _ _).trans (add_le_add_right ih _)

private lemma coeffL1_C_mul_X_pow_mul (c : ℂ) (k : ℕ) (q : Polynomial ℂ) :
    coeffL1 (Polynomial.C c * Polynomial.X ^ k * q) ≤ ‖c‖ * coeffL1 q := by
  classical
  unfold coeffL1
  have hsub : (Polynomial.C c * Polynomial.X ^ k * q).support ⊆ q.support.image (· + k) := by
    intro i hi
    rw [Polynomial.mem_support_iff] at hi
    rw [Finset.mem_image]
    by_cases hki : k ≤ i
    · refine ⟨i - k, ?_, Nat.sub_add_cancel hki⟩
      rw [Polynomial.mem_support_iff]
      intro hq0
      apply hi
      rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
      simp [hki, hq0]
    · exfalso
      apply hi
      rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
      simp [hki]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => norm_nonneg _).trans ?_
  rw [Finset.sum_image (fun x _ y _ hxy => by omega)]
  have hterm : (q.support.sum fun j => ‖(Polynomial.C c * Polynomial.X ^ k * q).coeff (j + k)‖) =
      q.support.sum fun j => ‖c‖ * ‖q.coeff j‖ := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    simp
  rw [hterm, ← Finset.mul_sum]

private lemma coeffL1_mul_le (p q : Polynomial ℂ) : coeffL1 (p * q) ≤ coeffL1 p * coeffL1 q := by
  classical
  have hpq : p * q = (p.support.sum fun k => Polynomial.C (p.coeff k) * Polynomial.X ^ k) * q := by
    rw [← Polynomial.as_sum_support_C_mul_X_pow p]
  rw [hpq, Finset.sum_mul]
  refine (coeffL1_sum_le p.support (fun k => Polynomial.C (p.coeff k) * Polynomial.X ^ k * q)).trans ?_
  calc p.support.sum (fun k => coeffL1 (Polynomial.C (p.coeff k) * Polynomial.X ^ k * q))
      ≤ p.support.sum (fun k => ‖p.coeff k‖ * coeffL1 q) :=
          Finset.sum_le_sum fun k _ => coeffL1_C_mul_X_pow_mul _ _ _
    _ = coeffL1 p * coeffL1 q := by rw [← Finset.sum_mul]; rfl

private lemma coeffL1_X_sub_C_le (z : ℂ) : coeffL1 (Polynomial.X - Polynomial.C z) ≤ 1 + ‖z‖ := by
  rw [sub_eq_add_neg, ← map_neg Polynomial.C z]
  refine (coeffL1_add_le _ _).trans ?_
  have h1 : coeffL1 Polynomial.X ≤ 1 := by
    simpa using coeffL1_C_mul_X_pow (1 : ℂ) 1
  have h2 : coeffL1 (Polynomial.C (-z)) ≤ ‖z‖ := by
    simpa [norm_neg] using coeffL1_C_mul_X_pow (-z) 0
  linarith

private lemma coeffL1_multiset_prod_le {s : Multiset ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hs : ∀ z ∈ s, ‖z‖ ≤ B) :
    coeffL1 (s.map fun z => Polynomial.X - Polynomial.C z).prod ≤ (1 + B) ^ s.card := by
  classical
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero, pow_zero]
    simpa using coeffL1_C_mul_X_pow (1 : ℂ) 0
  | @cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
    have ha : ‖a‖ ≤ B := hs a (Multiset.mem_cons_self a s)
    have ih' : coeffL1 (s.map fun z => Polynomial.X - Polynomial.C z).prod ≤ (1 + B) ^ s.card :=
      ih fun z hz => hs z (Multiset.mem_cons_of_mem hz)
    have hX : coeffL1 (Polynomial.X - Polynomial.C a) ≤ 1 + B :=
      (coeffL1_X_sub_C_le a).trans (by linarith)
    calc coeffL1 ((Polynomial.X - Polynomial.C a) *
            (s.map fun z => Polynomial.X - Polynomial.C z).prod)
        ≤ coeffL1 (Polynomial.X - Polynomial.C a) *
            coeffL1 (s.map fun z => Polynomial.X - Polynomial.C z).prod := coeffL1_mul_le _ _
      _ ≤ (1 + B) * (1 + B) ^ s.card := mul_le_mul hX ih'
            (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by linarith)

private lemma coeff_natAbs_le_coeffL1 (g : Polynomial ℤ) (i : ℕ) :
    ((g.coeff i).natAbs : ℝ) ≤ coeffL1 (g.map (Int.castRingHom ℂ)) := by
  classical
  by_cases hi : i ∈ (g.map (Int.castRingHom ℂ)).support
  · unfold coeffL1
    have hle := Finset.single_le_sum (f := fun j => ‖(g.map (Int.castRingHom ℂ)).coeff j‖)
      (fun j _ => norm_nonneg _) hi
    simpa [Polynomial.coeff_map, Complex.norm_intCast] using hle
  · rw [Polynomial.notMem_support_iff, Polynomial.coeff_map, Int.coe_castRingHom,
      Int.cast_eq_zero] at hi
    simp only [hi, Int.natAbs_zero, Nat.cast_zero]
    exact Finset.sum_nonneg fun _ _ => norm_nonneg _

private lemma finite_bounded_int_roots (D : ℕ) :
    ({ z : ℂ | ∃ g : Polynomial ℤ, g ≠ 0 ∧ g.natDegree ≤ D ∧
      (∀ i, (g.coeff i).natAbs ≤ 2 * 3 ^ D) ∧ Polynomial.aeval z g = 0 } : Set ℂ).Finite := by
  classical
  let M : ℕ := 2 * 3 ^ D
  let CType := Fin (D + 1) → Set.Icc (-(M : ℤ)) (M : ℤ)
  have : Finite CType := inferInstance
  let toPoly : CType → Polynomial ℤ := fun c =>
    (Finset.univ : Finset (Fin (D + 1))).sum fun j =>
      Polynomial.C ((c j).1) * Polynomial.X ^ (j : ℕ)
  let rootSetOf : CType → Set ℂ := fun c =>
    if toPoly c = 0 then ∅
    else ↑(((toPoly c).map (Int.castRingHom ℂ)).roots.toFinset)
  have hfin_union : (⋃ c : CType, rootSetOf c).Finite := by
    refine Set.finite_iUnion fun c => ?_
    dsimp [rootSetOf]
    split_ifs
    · exact Set.finite_empty
    · exact Finset.finite_toSet _
  refine hfin_union.subset ?_
  intro z hz
  rcases hz with ⟨g, hg0, hgdeg, hgcoeff, hgeval⟩
  have hmem (j : Fin (D + 1)) : g.coeff (j : ℕ) ∈ Set.Icc (-(M : ℤ)) (M : ℤ) := by
    have hnat : (g.coeff (j : ℕ)).natAbs ≤ M := hgcoeff (j : ℕ)
    have h1 : g.coeff (j : ℕ) ≤ (M : ℤ) :=
      (le_abs_self _).trans (by rw [Int.abs_eq_natAbs]; exact_mod_cast hnat)
    have h2 : -(M : ℤ) ≤ g.coeff (j : ℕ) := by
      have : -g.coeff (j : ℕ) ≤ (M : ℤ) :=
        (neg_le_abs _).trans (by rw [Int.abs_eq_natAbs]; exact_mod_cast hnat)
      linarith
    exact ⟨h2, h1⟩
  let c : CType := fun j => ⟨g.coeff (j : ℕ), hmem j⟩
  have htc : toPoly c = g := by
    ext i
    simp only [toPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    by_cases hi : i ≤ D
    · let j : Fin (D + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
      rw [Finset.sum_eq_single j]
      · simp [c, j]
      · intro k _ hk
        have hne : i ≠ (k : ℕ) := fun h => hk (Fin.ext h.symm)
        exact if_neg hne
      · intro hni; exact absurd (Finset.mem_univ j) hni
    · have hi' : D < i := lt_of_not_ge hi
      have hg0i : g.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (hgdeg.trans_lt hi')
      rw [hg0i]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hne : i ≠ (k : ℕ) := by omega
      exact if_neg hne
  refine Set.mem_iUnion.mpr ⟨c, ?_⟩
  dsimp [rootSetOf]
  rw [if_neg (by rw [htc]; exact hg0), htc]
  simp only [Finset.mem_coe, Multiset.mem_toFinset]
  have hmap0 : g.map (Int.castRingHom ℂ) ≠ 0 := fun h =>
    hg0 (Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective (by simpa using h))
  rw [Polynomial.mem_roots hmap0, Polynomial.IsRoot, Polynomial.eval_map]
  simpa [Polynomial.aeval_def] using hgeval

/-! ### 6. Final Theorem Assembly -/

theorem main_proof : type_of% @OMA.S_mo_221170.main := by
  let α : ℂ := Complex.exp (↑thetaInf * Complex.I)
  let β : ℕ → ℂ := fun k => Complex.exp (↑(seqTheta k) * Complex.I)
  have hα_norm : ‖α‖ = 1 := Complex.norm_exp_ofReal_mul_I thetaInf
  have hβ_inj : Function.Injective β := by
    intro j k hjk
    dsimp [β] at hjk
    rw [Complex.exp_eq_exp_iff_exists_int] at hjk
    obtain ⟨m, hm⟩ := hjk
    have hm' : ↑(seqTheta j) * Complex.I = ↑(seqTheta k + (m : ℝ) * (2 * Real.pi)) * Complex.I := by
      rw [hm]
      push_cast
      ring
    have him := congrArg Complex.im hm'
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero] at him
    have hdiff : seqTheta j - seqTheta k = (m : ℝ) * (2 * Real.pi) := by linarith
    have hj1 := seqTheta_gt j
    have hj2 := seqTheta_lt j
    have hk1 := seqTheta_gt k
    have hk2 := seqTheta_lt k
    have hpi := Real.pi_pos
    have hm0 : m = 0 := by
      by_contra hne
      have habs : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      have h1 : 2 * Real.pi ≤ |(m : ℝ) * (2 * Real.pi)| := by
        rw [abs_mul, abs_of_pos (by linarith : 0 < 2 * Real.pi)]
        nlinarith
      have h2 : |seqTheta j - seqTheta k| < Real.pi / 6 := by
        rw [abs_lt]
        constructor <;> linarith
      rw [← hdiff] at h1
      linarith
    rw [hm0, Int.cast_zero, zero_mul] at hdiff
    exact seqTheta_strictMono.injective (by linarith)
  have hβ_alg : ∀ k, β k ≠ 0 ∧ IsAlgebraic ℚ (β k) ∧ ¬ IsRootOfUnity (β k) := by
    intro k
    refine ⟨Complex.exp_ne_zero _, ?_, ?_⟩
    · refine ⟨(polyP (seqN k)).map (Int.castRingHom ℚ), ?_, ?_⟩
      · exact fun h => polyP_ne_zero (seqN_ge_two k)
          (Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simpa using h))
      · have h := polyP_aeval_exp (seqN_ge_two k) (seqTrigF_eq k)
        change Polynomial.aeval (β k) ((polyP (seqN k)).map (algebraMap ℤ ℚ)) = 0
        rw [Polynomial.aeval_map_algebraMap]
        exact h
    · exact not_root_of_unity_of_trigF (seqN_ge_two k) (seqTheta_gt k) (seqTheta_lt k) (seqTrigF_eq k)
  have hβ_int (k : ℕ) : IsIntegral ℚ (β k) := (hβ_alg k).2.1.isIntegral
  have h_min_dvd (k : ℕ) : minpoly ℚ (β k) ∣ (polyP (seqN k)).map (Int.castRingHom ℚ) := by
    apply minpoly.dvd
    have h := polyP_aeval_exp (seqN_ge_two k) (seqTrigF_eq k)
    change Polynomial.aeval (β k) ((polyP (seqN k)).map (algebraMap ℤ ℚ)) = 0
    rw [Polynomial.aeval_map_algebraMap]
    exact h
  choose g hg_ne hg_prim hg_deg hg_aeval hg_dvd_p hp_dvd_g using
    fun k => exists_primitive_minpoly (hβ_int k)
  have hg_dvd_P (k : ℕ) : g k ∣ polyP (seqN k) := by
    rw [Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast (g k) (polyP (seqN k)) (hg_prim k)]
    exact (hg_dvd_p k).trans (h_min_dvd k)
  have hg_eval0 (k : ℕ) : (g k).eval 0 ≠ 0 := by
    intro h0
    have hd : (g k).eval 0 ∣ (polyP (seqN k)).eval 0 := by
      obtain ⟨q, hq⟩ := hg_dvd_P k
      exact ⟨q.eval 0, by rw [hq, Polynomial.eval_mul]⟩
    rw [h0, polyP_eval_zero (seqN_ge_two k), zero_dvd_iff] at hd
    norm_num at hd
  have hg_lead (k : ℕ) : |(g k).leadingCoeff| ≤ 2 := by
    have hd : (g k).leadingCoeff ∣ (polyP (seqN k)).leadingCoeff := by
      obtain ⟨q, hq⟩ := hg_dvd_P k
      exact ⟨q.leadingCoeff, by rw [hq, Polynomial.leadingCoeff_mul]⟩
    rw [polyP_leadingCoeff (seqN_ge_two k)] at hd
    have hnat : ((g k).leadingCoeff).natAbs ≤ 2 :=
      Nat.le_of_dvd (by norm_num) (by simpa using Int.natAbs_dvd_natAbs.mpr hd)
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hnat
  have hg_roots_le (k : ℕ) :
      ((g k).map (Int.castRingHom ℂ)).roots ≤ ((polyP (seqN k)).map (Int.castRingHom ℂ)).roots := by
    apply Polynomial.roots.le_of_dvd
    · exact fun h => polyP_ne_zero (seqN_ge_two k)
        (Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective (by simpa using h))
    · obtain ⟨q, hq⟩ := hg_dvd_P k
      exact ⟨q.map (Int.castRingHom ℂ), by rw [hq, Polynomial.map_mul]⟩
  have hg_root_bound (k : ℕ) {z : ℂ} (hz : z ∈ ((g k).map (Int.castRingHom ℂ)).roots) :
      ‖z‖ ≤ 2 ∧ max (Real.log ‖z‖) 0 ≤ Real.log 2 / ((seqN k : ℝ) - 1) := by
    have hzP := Multiset.mem_of_le (hg_roots_le k) hz
    have hP0 : (polyP (seqN k)).map (Int.castRingHom ℂ) ≠ 0 := fun h =>
      polyP_ne_zero (seqN_ge_two k)
        (Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective (by simpa using h))
    exact root_bound_of_polyP (seqN_ge_two k) ((Polynomial.mem_roots hP0).mp hzP)
  have hg_coeff_bound (k : ℕ) (i : ℕ) : ((g k).coeff i).natAbs ≤ 2 * 3 ^ algDeg (β k) := by
    have hsplit : ((g k).map (Int.castRingHom ℂ)).Splits := IsAlgClosed.splits _
    have hprod := hsplit.eq_prod_roots
    have hL1 : coeffL1 ((g k).map (Int.castRingHom ℂ)) ≤ 2 * (3 : ℝ) ^ (algDeg (β k)) := by
      rw [hprod]
      have hC : coeffL1 (Polynomial.C (((g k).map (Int.castRingHom ℂ)).leadingCoeff)) ≤ 2 := by
        have hlc : ((g k).map (Int.castRingHom ℂ)).leadingCoeff = ((g k).leadingCoeff : ℂ) := by
          rw [Polynomial.leadingCoeff_map_of_injective Int.cast_injective]
          rfl
        rw [hlc]
        have h1 : coeffL1 (Polynomial.C ((g k).leadingCoeff : ℂ)) ≤ ‖((g k).leadingCoeff : ℂ)‖ := by
          simpa using coeffL1_C_mul_X_pow ((g k).leadingCoeff : ℂ) 0
        refine h1.trans ?_
        rw [Complex.norm_intCast]
        exact_mod_cast hg_lead k
      have hmult := coeffL1_multiset_prod_le (B := 2) (by norm_num) fun z hz =>
        (hg_root_bound k hz).1
      have hcard : ((g k).map (Int.castRingHom ℂ)).roots.card = algDeg (β k) := by
        rw [← hsplit.natDegree_eq_card_roots, Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
          hg_deg k]
        rfl
      rw [hcard, show (1 + 2 : ℝ) = 3 by norm_num] at hmult
      have hnn : 0 ≤ coeffL1 (((g k).map (Int.castRingHom ℂ)).roots.map
          fun x => Polynomial.X - Polynomial.C x).prod :=
        Finset.sum_nonneg fun _ _ => norm_nonneg _
      exact (coeffL1_mul_le _ _).trans (mul_le_mul hC hmult hnn (by norm_num))
    have hci := (coeff_natAbs_le_coeffL1 (g k) i).trans hL1
    exact_mod_cast hci
  have h_tendsto_algDeg : Filter.Tendsto (fun k => algDeg (β k)) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro D
    let S := { z : ℂ | ∃ p : Polynomial ℤ, p ≠ 0 ∧ p.natDegree ≤ D ∧
      (∀ i, (p.coeff i).natAbs ≤ 2 * 3 ^ D) ∧ Polynomial.aeval z p = 0 }
    have hS_fin : S.Finite := finite_bounded_int_roots D
    have hpre_fin : (β ⁻¹' S).Finite := hS_fin.preimage hβ_inj.injOn
    have hsub : { k : ℕ | algDeg (β k) ≤ D } ⊆ β ⁻¹' S := by
      intro k hk
      change algDeg (β k) ≤ D at hk
      refine ⟨g k, hg_ne k, (hg_deg k).le.trans hk, fun i => ?_, hg_aeval k⟩
      exact (hg_coeff_bound k i).trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) hk))
    have hfin_k : ({ k : ℕ | algDeg (β k) ≤ D }).Finite := hpre_fin.subset hsub
    refine ⟨hfin_k.toFinset.sup id + 1, fun k hk => ?_⟩
    by_contra hlt
    have hleD : algDeg (β k) ≤ D := Nat.le_of_lt (lt_of_not_ge hlt)
    have hmem : k ∈ hfin_k.toFinset := hfin_k.mem_toFinset.mpr hleD
    have hle := Finset.le_sup (f := id) hmem
    dsimp at hle
    omega
  have h_approx : ∃ c : ℝ, 0 < c ∧ ∀ k, α ≠ β k ∧ -Real.log ‖α - β k‖ > c * (algDeg (β k) : ℝ) := by
    refine ⟨1, one_pos, fun k => ?_⟩
    have hne : α ≠ β k := by
      intro heq
      dsimp [α, β] at heq
      rw [Complex.exp_eq_exp_iff_exists_int] at heq
      obtain ⟨m, hm⟩ := heq
      have hm' : ↑thetaInf * Complex.I = ↑(seqTheta k + (m : ℝ) * (2 * Real.pi)) * Complex.I := by
        rw [hm]
        push_cast
        ring
      have him := congrArg Complex.im hm'
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_one, mul_zero] at him
      have hdiff : thetaInf - seqTheta k = (m : ℝ) * (2 * Real.pi) := by linarith
      have hgt0 : 0 < thetaInf - seqTheta k := sub_pos.mpr (seqTheta_lt_thetaInf k)
      have hlt2pi : thetaInf - seqTheta k < 2 * Real.pi := by
        linarith [thetaInf_le, seqTheta_gt k, Real.pi_pos]
      have hm_pos : (0 : ℝ) < (m : ℝ) := by nlinarith [Real.pi_pos]
      have hm1 : 1 ≤ m := Int.cast_pos.mp hm_pos
      have hm1r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      nlinarith [Real.pi_pos]
    have hnorm_pos : 0 < ‖α - β k‖ := norm_sub_pos_iff.mpr hne
    have hnorm_le : ‖α - β k‖ ≤ thetaInf - seqTheta k := by
      have h1 := norm_exp_sub_exp_le thetaInf (seqTheta k)
      have hpos : 0 ≤ thetaInf - seqTheta k := sub_nonneg.mpr (seqTheta_lt_thetaInf k).le
      rwa [abs_of_nonneg hpos] at h1
    have hnorm_lt : ‖α - β k‖ < Real.exp (-(2 * (seqN k : ℝ) + 1)) :=
      hnorm_le.trans_lt (thetaInf_sub_seqTheta_lt k)
    have hlog_lt : Real.log ‖α - β k‖ < -(2 * (seqN k : ℝ) + 1) := by
      have := Real.log_lt_log hnorm_pos hnorm_lt
      rwa [Real.log_exp] at this
    have hdeg_le : algDeg (β k) ≤ 2 * seqN k := by
      unfold algDeg
      have hmap_ne : (polyP (seqN k)).map (Int.castRingHom ℚ) ≠ 0 := fun h =>
        polyP_ne_zero (seqN_ge_two k)
          (Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simpa using h))
      have h1 := Polynomial.natDegree_le_of_dvd (h_min_dvd k) hmap_ne
      rwa [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, polyP_natDegree (seqN_ge_two k)] at h1
    have hdeg_r : (algDeg (β k) : ℝ) ≤ 2 * (seqN k : ℝ) := by exact_mod_cast hdeg_le
    refine ⟨hne, ?_⟩
    linarith
  have h_cond_a : ∃ L : ℕ, ∀ k, ∃ f : Polynomial ℤ, f ≠ 0 ∧ f.eval 0 ≠ 0 ∧ 0 < f.natDegree ∧
      Polynomial.aeval (β k) f = 0 ∧ polyLength f ≤ L := by
    refine ⟨6, fun k => ⟨polyP (seqN k), polyP_ne_zero (seqN_ge_two k), ?_, ?_, ?_, polyP_length_le _⟩⟩
    · rw [polyP_eval_zero (seqN_ge_two k)]; norm_num
    · rw [polyP_natDegree (seqN_ge_two k)]; have := seqN_ge_two k; omega
    · exact polyP_aeval_exp (seqN_ge_two k) (seqTrigF_eq k)
  have h_cond_b : ∃ f : ℕ → Polynomial ℤ,
      (∀ k, f k ≠ 0 ∧ (f k).eval 0 ≠ 0 ∧ 0 < (f k).natDegree ∧
        Polynomial.aeval (β k) (f k) = 0) ∧
      Filter.Tendsto (fun k => (f k).natDegree) Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun k => Real.log (polyLength (f k) : ℝ) / ((f k).natDegree : ℝ))
        Filter.atTop (nhds 0) := by
    refine ⟨fun k => polyP (seqN k), fun k => ?_, ?_, ?_⟩
    · refine ⟨polyP_ne_zero (seqN_ge_two k), ?_, ?_, polyP_aeval_exp (seqN_ge_two k) (seqTrigF_eq k)⟩
      · rw [polyP_eval_zero (seqN_ge_two k)]; norm_num
      · rw [polyP_natDegree (seqN_ge_two k)]; have := seqN_ge_two k; omega
    · have hnat : ∀ k, (polyP (seqN k)).natDegree = 2 * seqN k := fun k => polyP_natDegree (seqN_ge_two k)
      simp_rw [hnat]
      refine Filter.tendsto_atTop_mono (fun k => ?_) Filter.tendsto_id
      have h0 : seqN 0 + k ≤ seqN k := by simpa using seqN_add_le 0 k
      dsimp only [id_eq]
      omega
    · have htend_deg : Filter.Tendsto (fun k => ((polyP (seqN k)).natDegree : ℝ))
          Filter.atTop Filter.atTop := by
        have hnat : ∀ k, (polyP (seqN k)).natDegree = 2 * seqN k := fun k => polyP_natDegree (seqN_ge_two k)
        simp_rw [hnat]
        refine tendsto_natCast_atTop_atTop.comp (Filter.tendsto_atTop_mono (fun k => ?_) Filter.tendsto_id)
        have h0 : seqN 0 + k ≤ seqN k := by simpa using seqN_add_le 0 k
        dsimp only [id_eq]
        omega
      have h_upper : Filter.Tendsto (fun k => Real.log 6 / ((polyP (seqN k)).natDegree : ℝ))
          Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop htend_deg
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_upper ?_ ?_
      · intro k
        have hlen_ge : 1 ≤ polyLength (polyP (seqN k)) := by
          unfold polyLength
          have hmem : 2 * seqN k ∈ (polyP (seqN k)).support := by
            rw [Polynomial.mem_support_iff, polyP_coeff_top (seqN_ge_two k)]
            norm_num
          have h1 := Finset.single_le_sum (f := fun i => ((polyP (seqN k)).coeff i).natAbs)
            (fun _ _ => Nat.zero_le _) hmem
          rw [polyP_coeff_top (seqN_ge_two k)] at h1
          omega
        have hlen_r : (1 : ℝ) ≤ (polyLength (polyP (seqN k)) : ℝ) := by exact_mod_cast hlen_ge
        exact div_nonneg (Real.log_nonneg hlen_r) (Nat.cast_nonneg _)
      · intro k
        have hlen_ge : 1 ≤ polyLength (polyP (seqN k)) := by
          unfold polyLength
          have hmem : 2 * seqN k ∈ (polyP (seqN k)).support := by
            rw [Polynomial.mem_support_iff, polyP_coeff_top (seqN_ge_two k)]
            norm_num
          have h1 := Finset.single_le_sum (f := fun i => ((polyP (seqN k)).coeff i).natAbs)
            (fun _ _ => Nat.zero_le _) hmem
          rw [polyP_coeff_top (seqN_ge_two k)] at h1
          omega
        have hlen_pos : (0 : ℝ) < (polyLength (polyP (seqN k)) : ℝ) := by exact_mod_cast hlen_ge
        have hlen_le6 : (polyLength (polyP (seqN k)) : ℝ) ≤ 6 := by
          exact_mod_cast polyP_length_le (seqN k)
        exact div_le_div_of_nonneg_right (Real.log_le_log hlen_pos hlen_le6) (Nat.cast_nonneg _)
  have h_cond_c : ∃ g' : ℕ → Polynomial ℤ,
      (∀ k, g' k ≠ 0 ∧ (g' k).eval 0 ≠ 0 ∧ (g' k).natDegree = algDeg (β k) ∧
        Polynomial.aeval (β k) (g' k) = 0) ∧
      Filter.Tendsto (fun k => polyLogHeight (g' k)) Filter.atTop (nhds 0) := by
    refine ⟨g, fun k => ⟨hg_ne k, hg_eval0 k, hg_deg k, hg_aeval k⟩, ?_⟩
    have htend_deg : Filter.Tendsto (fun k => (algDeg (β k) : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.comp h_tendsto_algDeg
    have h_upper : Filter.Tendsto (fun k => (5 * Real.log 2) / (algDeg (β k) : ℝ))
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop htend_deg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_upper ?_ ?_
    · intro k
      dsimp only [polyLogHeight]
      have hlc_ne : (g k).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (hg_ne k)
      have hlc_ge1 : (1 : ℝ) ≤ |((g k).leadingCoeff : ℝ)| := by
        exact_mod_cast Int.one_le_abs hlc_ne
      have hsum_nn : 0 ≤ (((g k).map (Int.castRingHom ℂ)).roots.map
          fun z : ℂ => max (Real.log ‖z‖) 0).sum :=
        Multiset.sum_nonneg fun x hx => by
          rw [Multiset.mem_map] at hx
          obtain ⟨z, _, rfl⟩ := hx
          exact le_max_right _ _
      exact div_nonneg (add_nonneg (Real.log_nonneg hlc_ge1) hsum_nn) (Nat.cast_nonneg _)
    · intro k
      dsimp only [polyLogHeight]
      rw [hg_deg k]
      have hlc_ne : (g k).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (hg_ne k)
      have hlc_pos : (0 : ℝ) < |((g k).leadingCoeff : ℝ)| := by
        exact_mod_cast abs_pos.mpr hlc_ne
      have hlog_lc : Real.log |((g k).leadingCoeff : ℝ)| ≤ Real.log 2 :=
        Real.log_le_log hlc_pos (by exact_mod_cast hg_lead k)
      have hroots_sum : (((g k).map (Int.castRingHom ℂ)).roots.map
          fun z : ℂ => max (Real.log ‖z‖) 0).sum ≤ 4 * Real.log 2 := by
        have hP_ne : (polyP (seqN k)).map (Int.castRingHom ℂ) ≠ 0 := fun h =>
          polyP_ne_zero (seqN_ge_two k)
            (Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective (by simpa using h))
        have hmap_le : (((g k).map (Int.castRingHom ℂ)).roots.map
              fun z : ℂ => max (Real.log ‖z‖) 0) ≤
            (((polyP (seqN k)).map (Int.castRingHom ℂ)).roots.map
              fun z : ℂ => max (Real.log ‖z‖) 0) :=
          Multiset.map_le_map (hg_roots_le k)
        have hsum1 : (((g k).map (Int.castRingHom ℂ)).roots.map
              fun z : ℂ => max (Real.log ‖z‖) 0).sum ≤
            (((polyP (seqN k)).map (Int.castRingHom ℂ)).roots.map
              fun z : ℂ => max (Real.log ‖z‖) 0).sum := by
          obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp hmap_le
          rw [ht, Multiset.sum_add]
          have ht_nn : 0 ≤ t.sum := Multiset.sum_nonneg fun x hx => by
            have hx2 : x ∈ (((polyP (seqN k)).map (Int.castRingHom ℂ)).roots.map
                fun z : ℂ => max (Real.log ‖z‖) 0) := by
              rw [ht]; exact Multiset.mem_add.mpr (Or.inr hx)
            rw [Multiset.mem_map] at hx2
            obtain ⟨z, _, rfl⟩ := hx2
            exact le_max_right _ _
          linarith
        have hsum2 : (((polyP (seqN k)).map (Int.castRingHom ℂ)).roots.map
              fun z : ℂ => max (Real.log ‖z‖) 0).sum ≤
            ((((polyP (seqN k)).map (Int.castRingHom ℂ)).roots.card : ℕ) : ℝ) *
              (Real.log 2 / ((seqN k : ℝ) - 1)) := by
          simpa [nsmul_eq_mul] using Multiset.sum_le_card_nsmul
            (((polyP (seqN k)).map (Int.castRingHom ℂ)).roots.map
              fun z : ℂ => max (Real.log ‖z‖) 0)
            (Real.log 2 / ((seqN k : ℝ) - 1)) fun x hx => by
              rw [Multiset.mem_map] at hx
              obtain ⟨z, hz, rfl⟩ := hx
              exact (root_bound_of_polyP (seqN_ge_two k) ((Polynomial.mem_roots hP_ne).mp hz)).2
        have hcard_le : ((polyP (seqN k)).map (Int.castRingHom ℂ)).roots.card ≤ 2 * seqN k := by
          calc ((polyP (seqN k)).map (Int.castRingHom ℂ)).roots.card
              ≤ ((polyP (seqN k)).map (Int.castRingHom ℂ)).natDegree := Polynomial.card_roots' _
            _ = (polyP (seqN k)).natDegree :=
                Polynomial.natDegree_map_eq_of_injective (show Function.Injective (Int.castRingHom ℂ) from Int.cast_injective) _
            _ = 2 * seqN k := polyP_natDegree (seqN_ge_two k)
        have hn2 : (2 : ℝ) ≤ (seqN k : ℝ) := by exact_mod_cast seqN_ge_two k
        have hnr_pos : (0 : ℝ) < (seqN k : ℝ) - 1 := by linarith
        have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        have hcard_r : (((polyP (seqN k)).map (Int.castRingHom ℂ)).roots.card : ℝ) ≤ 2 * (seqN k : ℝ) := by
          exact_mod_cast hcard_le
        have hfrac : (2 * (seqN k : ℝ)) / ((seqN k : ℝ) - 1) ≤ 4 := by
          rw [div_le_iff₀ hnr_pos]
          linarith
        calc (((g k).map (Int.castRingHom ℂ)).roots.map fun z : ℂ => max (Real.log ‖z‖) 0).sum
            ≤ (((polyP (seqN k)).map (Int.castRingHom ℂ)).roots.map
                fun z : ℂ => max (Real.log ‖z‖) 0).sum := hsum1
          _ ≤ (((polyP (seqN k)).map (Int.castRingHom ℂ)).roots.card : ℝ) *
                (Real.log 2 / ((seqN k : ℝ) - 1)) := hsum2
          _ ≤ (2 * (seqN k : ℝ)) * (Real.log 2 / ((seqN k : ℝ) - 1)) :=
              mul_le_mul_of_nonneg_right hcard_r (div_nonneg hlog2_nn hnr_pos.le)
          _ = ((2 * (seqN k : ℝ)) / ((seqN k : ℝ) - 1)) * Real.log 2 := by ring
          _ ≤ 4 * Real.log 2 := mul_le_mul_of_nonneg_right hfrac hlog2_nn
      exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  exact ⟨α, hα_norm, β, hβ_inj, hβ_alg, h_tendsto_algDeg, h_approx, h_cond_a, h_cond_b, h_cond_c⟩

end OMA.P_mo_221170

theorem OMA.solution : type_of% @OMA.S_mo_221170.main :=
  OMA.P_mo_221170.main_proof
