import OMAReductions.R_mo_23163_R1

/-!
Proof of `OMA.R_mo_23163_R1.H1`: multiplicity bound `3 * e.degree ≤ d` for a nonzero homogeneous
polynomial `f : MvPolynomial (Fin (n + 1)) ℤ` of degree `d` translated by `(b n, ..., b 1, 1)`.
Debases `X_n ↦ 1`, reduces modulo the triangular cubic relations `P i` (`X_i^3 - X_{i+1}` and
`minpoly ℚ (b 1)`), shows `ℚ`-linear independence of `< 3`-exponent monomials at `b` via base-3
encoding into `b n` of degree `3^n`, and extracts the minimal `P`-order term after inverting the
triangular Jacobian `LP`.
-/

namespace OMA.Proof_mo_23163_R1_H1

open MvPolynomial

private def base3 : ∀ {n : ℕ}, (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, e => e 0 + 3 * base3 (fun i : Fin n => e i.succ)

private lemma base3_lt {n : ℕ} (e : Fin n → ℕ) (he : ∀ i, e i < 3) : base3 e < 3 ^ n := by
  induction n with
  | zero => simp [base3]
  | succ n ih =>
    simp only [base3, pow_succ']
    have h0 : e 0 < 3 := he 0
    have hrest : base3 (fun i : Fin n => e i.succ) < 3 ^ n := ih _ (fun i => he i.succ)
    omega

private lemma base3_inj {n : ℕ} {e₁ e₂ : Fin n → ℕ} (h1 : ∀ i, e₁ i < 3) (h2 : ∀ i, e₂ i < 3)
    (heq : base3 e₁ = base3 e₂) : e₁ = e₂ := by
  induction n with
  | zero => exact funext fun i => i.elim0
  | succ n ih =>
    simp only [base3] at heq
    have h01 : e₁ 0 < 3 := h1 0
    have h02 : e₂ 0 < 3 := h2 0
    have hhead : e₁ 0 = e₂ 0 := by omega
    have htail_eq : base3 (fun i : Fin n => e₁ i.succ) = base3 (fun i : Fin n => e₂ i.succ) := by
      omega
    have htail := ih (fun i => h1 i.succ) (fun i => h2 i.succ) htail_eq
    funext i
    refine Fin.cases hhead (fun j => congrFun htail j) i

private lemma base3_eq_sum : ∀ {n : ℕ} (e : Fin n → ℕ), base3 e = ∑ i : Fin n, e i * 3 ^ i.val
  | 0, _ => by simp [base3]
  | n + 1, e => by
    simp only [base3, Fin.sum_univ_succ, pow_zero, mul_one, Fin.val_zero, Fin.val_succ]
    rw [base3_eq_sum (fun i : Fin n => e i.succ), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_succ']
    ring

private lemma b_pow_three_pow {n : ℕ} (b : ℕ → ℝ)
    (hcube : ∀ j < n, 0 < j → b (j + 1) ^ 3 = b j) :
    ∀ (k : ℕ), k < n → b n ^ (3 ^ k) = b (n - k)
  | 0, _ => by simp
  | k + 1, hk => by
    have ih := b_pow_three_pow b hcube k (by omega)
    rw [pow_succ, pow_mul, ih]
    have hpos : 0 < n - (k + 1) := by omega
    have hlt : n - (k + 1) < n := by omega
    have hsucc : n - (k + 1) + 1 = n - k := by omega
    rw [← hsucc]
    exact hcube (n - (k + 1)) hlt hpos

private lemma base3_b_pow {n : ℕ} (b : ℕ → ℝ)
    (hcube : ∀ j < n, 0 < j → b (j + 1) ^ 3 = b j) (e : Fin n → ℕ) :
    b n ^ base3 e = ∏ i : Fin n, b (n - i.val) ^ e i := by
  rw [base3_eq_sum]
  calc
    b n ^ ∑ i : Fin n, e i * 3 ^ i.val
        = ∏ i : Fin n, b n ^ (e i * 3 ^ i.val) := by
            rw [Finset.prod_pow_eq_pow_sum]
    _ = ∏ i : Fin n, b (n - i.val) ^ e i := by
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [mul_comm, pow_mul, b_pow_three_pow b hcube i.val i.isLt]

private lemma eval_lt_three_eq_zero {n : ℕ} (hn : 1 ≤ n) (b : ℕ → ℝ)
    (hdeg : (minpoly ℚ (b n)).natDegree = 3 ^ n)
    (hcube : ∀ j < n, 0 < j → b (j + 1) ^ 3 = b j)
    (r : MvPolynomial (Fin n) ℚ) (hr : ∀ e ∈ r.support, ∀ i, e i < 3)
    (heval : eval₂ (algebraMap ℚ ℝ) (fun i => b (n - i.val)) r = 0) : r = 0 := by
  let R : Polynomial ℚ := ∑ e ∈ r.support, Polynomial.C (r.coeff e) * Polynomial.X ^ base3 e
  have hR_eval : Polynomial.aeval (b n) R = 0 := by
    simp only [R, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
    have hsum : ∑ e ∈ r.support, algebraMap ℚ ℝ (r.coeff e) * b n ^ base3 e =
        eval₂ (algebraMap ℚ ℝ) (fun i => b (n - i.val)) r := by
      rw [eval₂_eq']
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [base3_b_pow b hcube e]
    rw [hsum]
    exact heval
  have hR_deg : R.natDegree < 3 ^ n := by
    have hle : R.natDegree ≤ 3 ^ n - 1 := by
      apply Polynomial.natDegree_sum_le_of_forall_le r.support _
      intro e he
      calc
        (Polynomial.C (r.coeff e) * Polynomial.X ^ base3 e).natDegree
            ≤ (Polynomial.X ^ base3 e : Polynomial ℚ).natDegree :=
              Polynomial.natDegree_C_mul_le _ _
        _ = base3 e := Polynomial.natDegree_X_pow _
        _ ≤ 3 ^ n - 1 := Nat.le_pred_of_lt (base3_lt e (hr e he))
    have hpow : 1 ≤ 3 ^ n := Nat.one_le_pow _ _ (by norm_num)
    omega
  have hmin_ne : minpoly ℚ (b n) ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg
    have : 1 ≤ 3 ^ n := Nat.one_le_pow _ _ (by norm_num)
    omega
  have hdvd : minpoly ℚ (b n) ∣ R := minpoly.dvd ℚ (b n) hR_eval
  have hR0 : R = 0 := by
    by_contra hne
    have hle := Polynomial.natDegree_le_of_dvd hdvd hne
    omega
  ext e₀
  simp only [coeff_zero]
  by_cases he₀ : e₀ ∈ r.support
  · have hcoeff : R.coeff (base3 e₀) = r.coeff e₀ := by
      simp only [R, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single e₀]
      · simp
      · intro e he hne
        have hinj : base3 e₀ ≠ base3 e := fun h =>
          hne (Finsupp.ext (congrFun (base3_inj (hr e₀ he₀) (hr e he) h))).symm
        simp [hinj]
      · intro hnot; exact absurd he₀ hnot
    rw [← hcoeff, hR0, Polynomial.coeff_zero]
  · exact notMem_support_iff.mp he₀

private lemma isIntegral_of_minpoly_deg {x : ℝ} {d : ℕ} (hd : 0 < d)
    (h : (minpoly ℚ x).natDegree = d) : IsIntegral ℚ x := by
  by_contra hni
  rw [minpoly.eq_zero hni, Polynomial.natDegree_zero] at h
  omega

private lemma b_ne_zero_of_deg {x : ℝ} {d : ℕ} (hd : 1 < d)
    (h : (minpoly ℚ x).natDegree = d) : x ≠ 0 := by
  intro hx
  subst hx
  have h0 : minpoly ℚ (0 : ℝ) = Polynomial.X := minpoly.zero ℚ ℝ
  rw [h0, Polynomial.natDegree_X] at h
  omega

private lemma coeff_monomial_ne' {σ R : Type*} [DecidableEq σ] [CommSemiring R]
    {s t : σ →₀ ℕ} {a : R} (h : s ≠ t) : MvPolynomial.coeff t (monomial s a) = 0 := by
  rw [coeff_monomial, if_neg h]

private lemma degree_eq_sum {n : ℕ} (e : Fin n →₀ ℕ) : e.degree = ∑ i : Fin n, e i := by
  rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply,
    Finsupp.sum_fintype e (fun _ c => c • 1) (fun _ => zero_smul _ _)]
  simp only [smul_eq_mul, mul_one]

private lemma degree_add_eq {n : ℕ} (a b : Fin n →₀ ℕ) : (a + b).degree = a.degree + b.degree := by
  simp only [degree_eq_sum, Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib]

private lemma degree_single_eq {n : ℕ} (i : Fin n) (k : ℕ) :
    (Finsupp.single i k).degree = k := by
  simp [degree_eq_sum]

private lemma degree_zero_eq {n : ℕ} : (0 : Fin n →₀ ℕ).degree = 0 := by
  simp [degree_eq_sum]

private lemma degree_eq_zero_iff' {n : ℕ} (e : Fin n →₀ ℕ) : e.degree = 0 ↔ e = 0 := by
  rw [degree_eq_sum, Finset.sum_eq_zero_iff]
  constructor
  · intro h; ext i; exact h i (Finset.mem_univ i)
  · intro h i _; simp [h]

private lemma isHomogeneous_degree {n : ℕ} {R : Type*} [CommSemiring R]
    {p : MvPolynomial (Fin n) R} {d : ℕ} (hp : p.IsHomogeneous d) {e : Fin n →₀ ℕ}
    (he : e ∈ p.support) : e.degree = d := by
  rw [Finsupp.degree_eq_weight_one]
  exact hp (mem_support_iff.mp he)

private lemma totalDegree_le_of_support {n : ℕ} {R : Type*} [CommSemiring R]
    {p : MvPolynomial (Fin n) R} {d : ℕ} (h : ∀ e ∈ p.support, e.degree ≤ d) :
    p.totalDegree ≤ d := by
  rw [totalDegree]
  exact Finset.sup_le h

private lemma support_degree_le {n : ℕ} {R : Type*} [CommSemiring R]
    {p : MvPolynomial (Fin n) R} {e : Fin n →₀ ℕ} (he : e ∈ p.support) :
    e.degree ≤ p.totalDegree :=
  Finset.le_sup he

private lemma support_sum_subset {ι : Type*} {n : ℕ} {R : Type*} [CommSemiring R] [DecidableEq ι]
    (s : Finset ι) (f : ι → MvPolynomial (Fin n) R) {e : Fin n →₀ ℕ}
    (he : e ∈ (∑ i ∈ s, f i).support) : ∃ i ∈ s, e ∈ (f i).support := by
  induction s using Finset.induction_on with
  | empty => simp at he
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at he
    rcases Finset.mem_union.mp (Finsupp.support_add he) with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hei⟩ := ih h2
      exact ⟨i, Finset.mem_insert_of_mem hi, hei⟩

private lemma prod_X_pow_eq_monomial {n : ℕ} {R : Type*} [CommSemiring R] (e : Fin n →₀ ℕ) :
    (∏ i : Fin n, (X i : MvPolynomial (Fin n) R) ^ e i) = monomial e 1 := by
  have hsupp : ∀ (s : Finset (Fin n)),
      (∏ i ∈ s, (X i : MvPolynomial (Fin n) R) ^ e i) =
        monomial (∑ i ∈ s, Finsupp.single i (e i)) 1 := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s his ih =>
      rw [Finset.prod_insert his, ih, Finset.sum_insert his, X_pow_eq_monomial, monomial_mul,
        one_mul]
  have hexp : (∑ i : Fin n, Finsupp.single i (e i)) = e := by
    ext j
    rw [Finsupp.finsetSum_apply]
    simp [Finsupp.single_apply]
  rw [hsupp Finset.univ, hexp]

private lemma dehomog_ne_zero {n : ℕ} {d : ℕ} {f : MvPolynomial (Fin (n + 1)) ℤ}
    (hf0 : f ≠ 0) (hfh : f.IsHomogeneous d) :
    let σ : Fin (n + 1) → MvPolynomial (Fin n) ℚ := Fin.snoc (fun i : Fin n => X i) 1
    let h := eval₂ (Int.castRingHom (MvPolynomial (Fin n) ℚ)) σ f
    h ≠ 0 ∧ h.totalDegree ≤ d := by
  intro σ h
  let proj : (Fin (n + 1) →₀ ℕ) → (Fin n →₀ ℕ) :=
    fun e => ∑ i : Fin n, Finsupp.single i (e i.castSucc)
  have hproj_val : ∀ e i, proj e i = e i.castSucc := by
    intro e i
    rw [Finsupp.finsetSum_apply]
    simp [Finsupp.single_apply]
  have hprod : ∀ e : Fin (n + 1) →₀ ℕ,
      e.prod (fun i k => σ i ^ k) = monomial (proj e) (1 : ℚ) := by
    intro e
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_castSucc]
    have hlast : σ (Fin.last n) ^ e (Fin.last n) = 1 := by simp [σ]
    rw [hlast, mul_one, ← prod_X_pow_eq_monomial]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [σ, hproj_val]
  have heval_eq : h = ∑ e ∈ f.support, monomial (proj e) ((f.coeff e : ℤ) : ℚ) := by
    dsimp only [h]
    rw [eval₂_eq']
    refine Finset.sum_congr rfl fun e _ => ?_
    have hc : (Int.castRingHom (MvPolynomial (Fin n) ℚ)) (f.coeff e) =
        C ((f.coeff e : ℤ) : ℚ) := by simp
    rw [← Finsupp.prod_fintype _ _ (fun _ => pow_zero _), hprod e, hc, C_mul_monomial, mul_one]
  have hdeg_le : h.totalDegree ≤ d := by
    apply totalDegree_le_of_support
    intro e' he'
    rw [heval_eq] at he'
    obtain ⟨e, he, he'm⟩ := support_sum_subset f.support _ he'
    have he'_eq : e' = proj e := by
      by_contra hne
      exact notMem_support_iff.mpr (coeff_monomial_ne' (Ne.symm hne)) he'm
    rw [he'_eq]
    have hsum : (proj e).degree ≤ e.degree := by
      simp only [degree_eq_sum, hproj_val]
      rw [Fin.sum_univ_castSucc (f := fun i : Fin (n + 1) => e i)]
      exact Nat.le_add_right _ _
    have hed : e.degree = d := isHomogeneous_degree hfh he
    omega
  have hne0 : h ≠ 0 := by
    have hf_supp : f.support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0
      apply hf0
      ext e
      rw [coeff_zero, ← notMem_support_iff, h0]
      exact Finset.notMem_empty e
    obtain ⟨e₀, he₀⟩ := hf_supp
    intro h0
    have hc : h.coeff (proj e₀) = 0 := by rw [h0, coeff_zero]
    rw [heval_eq, coeff_sum, Finset.sum_eq_single e₀] at hc
    · simp only [coeff_monomial, ↓reduceIte, Int.cast_eq_zero] at hc
      exact (mem_support_iff.mp he₀) hc
    · intro e he hne
      have hne_proj : proj e ≠ proj e₀ := by
        intro hpe
        apply hne
        ext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · have hd1 : e.degree = d := isHomogeneous_degree hfh he
          have hd0 : e₀.degree = d := isHomogeneous_degree hfh he₀
          simp only [degree_eq_sum, Fin.sum_univ_castSucc] at hd1 hd0
          have hs : ∑ j : Fin n, e j.castSucc = ∑ j : Fin n, e₀ j.castSucc := by
            refine Finset.sum_congr rfl fun j _ => ?_
            have := congrFun (congrArg DFunLike.coe hpe) j
            simpa [hproj_val] using this
          omega
        · have := congrFun (congrArg DFunLike.coe hpe) j
          simpa [hproj_val] using this
      exact coeff_monomial_ne' hne_proj
    · intro hnot; exact absurd he₀ hnot
  exact ⟨hne0, hdeg_le⟩

private lemma poly_eval₂_tail_deg {n : ℕ} (i : Fin n) (p : Polynomial ℚ) (hp_deg : p.natDegree ≤ 2) :
    (p.eval₂ C (X i) : MvPolynomial (Fin n) ℚ).totalDegree ≤ 2 := by
  rw [Polynomial.eval₂_eq_sum_range]
  apply totalDegree_le_of_support
  intro e he
  obtain ⟨k, hk, hek⟩ := support_sum_subset (Finset.range (p.natDegree + 1)) _ he
  rw [Finset.mem_range] at hk
  have hk0 : p.coeff k ≠ 0 := by
    intro h0
    simp [h0] at hek
  have hk_le : k ≤ p.natDegree := Polynomial.le_natDegree_of_ne_zero hk0
  have he_eq : e = Finsupp.single i k := by
    by_contra hne
    have hzero : (C (p.coeff k) * X i ^ k : MvPolynomial (Fin n) ℚ).coeff e = 0 := by
      rw [X_pow_eq_monomial, C_mul_monomial]
      exact coeff_monomial_ne' (Ne.symm hne)
    exact notMem_support_iff.mpr hzero hek
  rw [he_eq, degree_single_eq]
  omega

private lemma eval_decomp_P {n : ℕ} (hn : 1 ≤ n) (p₁ : Polynomial ℚ) (hp₁_mon : p₁.Monic)
    (hp₁_deg : p₁.natDegree = 3) :
    let P : Fin n → MvPolynomial (Fin n) ℚ := fun i =>
      if h : i.val + 1 < n then X i ^ 3 - X ⟨i.val + 1, h⟩ else p₁.eval₂ C (X i)
    ∀ (d : ℕ) (h : MvPolynomial (Fin n) ℚ), h.totalDegree ≤ d →
      ∃ (A : Finset (Fin n →₀ ℕ)) (coeff : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℚ),
        (∀ α ∈ A, 3 * α.degree ≤ d) ∧
        (∀ α ∈ A, ∀ e ∈ (coeff α).support, ∀ i, e i < 3) ∧
        h = ∑ α ∈ A, coeff α * ∏ i : Fin n, P i ^ α i := by
  intro P d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro h hd
    classical
    by_cases hall : ∀ e ∈ h.support, ∀ i, e i < 3
    · refine ⟨{0}, fun _ => h, ?_, ?_, ?_⟩
      · intro α hα; simp only [Finset.mem_singleton] at hα; subst hα; simp [degree_zero_eq]
      · intro α hα; simp only [Finset.mem_singleton] at hα; subst hα; exact hall
      · simp
    · push Not at hall
      obtain ⟨e₀, he₀, i₀, hi₀⟩ := hall
      have he₀_deg : 3 ≤ e₀.degree := by
        rw [degree_eq_sum]
        have hle : e₀ i₀ ≤ ∑ i : Fin n, e₀ i :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀)
        omega
      have hd3 : 3 ≤ d := le_trans he₀_deg (le_trans (support_degree_le he₀) hd)
      let tail : Fin n → MvPolynomial (Fin n) ℚ := fun i => X i ^ 3 - P i
      have htail_deg : ∀ i, (tail i).totalDegree ≤ 2 := by
        intro i
        dsimp only [tail, P]
        split_ifs with hlt
        · have heq : (X i ^ 3 - (X i ^ 3 - X ⟨i.val + 1, hlt⟩) : MvPolynomial (Fin n) ℚ) =
              X ⟨i.val + 1, hlt⟩ := by ring
          rw [heq]
          apply totalDegree_le_of_support
          intro e he
          have : e = Finsupp.single ⟨i.val + 1, hlt⟩ 1 := by
            by_contra hne
            have h1 : (X ⟨i.val + 1, hlt⟩ : MvPolynomial (Fin n) ℚ) =
                monomial (Finsupp.single ⟨i.val + 1, hlt⟩ 1) 1 := by
              rw [← pow_one (X ⟨i.val + 1, hlt⟩ : MvPolynomial (Fin n) ℚ), X_pow_eq_monomial]
            rw [h1] at he
            exact notMem_support_iff.mpr (coeff_monomial_ne' (Ne.symm hne)) he
          rw [this, degree_single_eq]
          norm_num
        · have hsub : X i ^ 3 - p₁.eval₂ C (X i) =
              ((Polynomial.X ^ 3 - p₁).eval₂ C (X i) : MvPolynomial (Fin n) ℚ) := by
            simp [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow]
          rw [hsub]
          apply poly_eval₂_tail_deg
          rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
          intro k hk
          rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow]
          by_cases hk3 : k = 3
          · subst hk3
            have hlc : p₁.coeff 3 = 1 := by rw [← hp₁_deg]; exact hp₁_mon.leadingCoeff
            simp [hlc]
          · have h0 : p₁.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            simp [hk3, h0]
      let goodS := h.support.filter (fun e => ∀ i, e i < 3)
      let badS := h.support.filter (fun e => ¬ ∀ i, e i < 3)
      let r : MvPolynomial (Fin n) ℚ := ∑ e ∈ goodS, monomial e (h.coeff e)
      have hr_supp : ∀ e ∈ r.support, ∀ i, e i < 3 := by
        intro e he
        obtain ⟨e', he', heq⟩ := support_sum_subset goodS _ he
        rw [Finset.mem_filter] at he'
        have hee' : e = e' := by
          by_contra hne
          exact notMem_support_iff.mpr (coeff_monomial_ne' (Ne.symm hne)) heq
        rw [hee']
        exact he'.2
      let pick : (Fin n →₀ ℕ) → Fin n := fun e =>
        if hne : (Finset.univ.filter (fun i : Fin n => 3 ≤ e i)).Nonempty then
          (Finset.univ.filter (fun i : Fin n => 3 ≤ e i)).min' hne
        else ⟨0, hn⟩
      have hpick_spec : ∀ e ∈ badS, 3 ≤ e (pick e) := by
        intro e he
        rw [Finset.mem_filter] at he
        have hex : ∃ i, 3 ≤ e i := by
          by_contra hno; push Not at hno; exact he.2 hno
        obtain ⟨j, hj⟩ := hex
        have hne : (Finset.univ.filter (fun i : Fin n => 3 ≤ e i)).Nonempty :=
          ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
        have hmem := Finset.min'_mem _ hne
        rw [Finset.mem_filter] at hmem
        simpa only [pick, dif_pos hne] using hmem.2
      let q : Fin n → MvPolynomial (Fin n) ℚ := fun i =>
        ∑ e ∈ badS.filter (fun e => pick e = i), monomial (e - Finsupp.single i 3) (h.coeff e)
      have hq_deg : ∀ i, (q i).totalDegree ≤ d - 3 := by
        intro i
        apply totalDegree_le_of_support
        intro e' he'
        obtain ⟨e, he, heq⟩ := support_sum_subset _ _ he'
        rw [Finset.mem_filter] at he
        have hee' : e' = e - Finsupp.single i 3 := by
          by_contra hne
          exact notMem_support_iff.mpr (coeff_monomial_ne' (Ne.symm hne)) heq
        rw [hee']
        have hi3 : 3 ≤ e i := he.2 ▸ hpick_spec e he.1
        have he_mem : e ∈ h.support := (Finset.mem_filter.mp he.1).1
        have hsum_e : e.degree = (e - Finsupp.single i 3).degree + 3 := by
          simp only [degree_eq_sum]
          have hsub : ∀ j : Fin n, (e - Finsupp.single i (3 : ℕ)) j =
              if j = i then e i - 3 else e j := by
            intro j
            by_cases hji : j = i
            · subst hji; simp
            · rw [Finsupp.tsub_apply, Finsupp.single_apply, if_neg (Ne.symm hji), if_neg hji, Nat.sub_zero]
          simp_rw [hsub]
          have heq' : ∑ j ∈ Finset.univ.erase i, (if j = i then e i - 3 else e j) =
              ∑ j ∈ Finset.univ.erase i, e j :=
            Finset.sum_congr rfl fun j hj => if_neg (Finset.mem_erase.mp hj).1
          rw [← Finset.add_sum_erase Finset.univ (fun j => e j) (Finset.mem_univ i),
            ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), if_pos rfl, heq']
          omega
        have := le_trans (support_degree_le he_mem) hd
        omega
      have hbad_eq : ∑ e ∈ badS, monomial e (h.coeff e) = ∑ i : Fin n, q i * X i ^ 3 := by
        have hpart : badS = Finset.univ.biUnion (fun i => badS.filter (fun e => pick e = i)) := by
          ext e
          simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
          constructor
          · intro he; exact ⟨pick e, he, rfl⟩
          · rintro ⟨_, he, _⟩; exact he
        conv_lhs => rw [hpart, Finset.sum_biUnion (fun i _ j _ hij => Finset.disjoint_left.mpr fun e he1 he2 => by
          rw [Finset.mem_filter] at he1 he2; exact hij (he1.2.symm.trans he2.2))]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [q]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun e he => ?_
        rw [Finset.mem_filter] at he
        have hi3 : 3 ≤ e i := he.2 ▸ hpick_spec e he.1
        rw [X_pow_eq_monomial, monomial_mul, mul_one]
        have heq_e : (e - Finsupp.single i 3) + Finsupp.single i 3 = e := by
          ext j
          rw [Finsupp.coe_add, Pi.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          split_ifs with hji
          · subst hji; omega
          · simp
        rw [heq_e]
      have hh_decomp : h = r + (∑ i : Fin n, q i * tail i) + ∑ i : Fin n, q i * P i := by
        have hsplit_h : h = r + ∑ e ∈ badS, monomial e (h.coeff e) := by
          conv_lhs => rw [h.as_sum]
          have hdisj : Disjoint goodS badS := Finset.disjoint_left.mpr fun e h1 h2 =>
            (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
          have hunion : goodS ∪ badS = h.support := by
            ext e; simp only [goodS, badS, Finset.mem_union, Finset.mem_filter]; tauto
          rw [← hunion, Finset.sum_union hdisj]
        rw [hsplit_h, hbad_eq]
        have hterm : ∀ i : Fin n, q i * X i ^ 3 = q i * tail i + q i * P i := fun i => by
          dsimp only [tail]; ring
        simp_rw [hterm, Finset.sum_add_distrib]
        ring
      let bad' : MvPolynomial (Fin n) ℚ := ∑ i : Fin n, q i * tail i
      have hbad'_deg : bad'.totalDegree ≤ d - 1 := by
        apply totalDegree_le_of_support
        intro e he
        obtain ⟨i, _, hei⟩ := support_sum_subset Finset.univ _ he
        have hle := le_trans (support_degree_le hei) (totalDegree_mul (q i) (tail i))
        have h1 := hq_deg i
        have h2 := htail_deg i
        omega
      obtain ⟨Ab, cb, hAb_deg, hAb_supp, hbad'_eq⟩ := ih (d - 1) (by omega) bad' hbad'_deg
      have hq_rec : ∀ i : Fin n, ∃ (Ai : Finset (Fin n →₀ ℕ)) (ci : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℚ),
          (∀ α ∈ Ai, 3 * α.degree ≤ d - 3) ∧
          (∀ α ∈ Ai, ∀ e ∈ (ci α).support, ∀ j, e j < 3) ∧
          q i = ∑ α ∈ Ai, ci α * ∏ j : Fin n, P j ^ α j :=
        fun i => ih (d - 3) (by omega) (q i) (hq_deg i)
      choose Ai ci hAi_deg hAi_supp hq_eq using hq_rec
      let A : Finset (Fin n →₀ ℕ) :=
        {0} ∪ Ab ∪ Finset.univ.biUnion (fun i => (Ai i).image (fun β => β + Finsupp.single i 1))
      let coeff : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℚ := fun α =>
        (if α = 0 then r else 0) +
        (if α ∈ Ab then cb α else 0) +
        ∑ i : Fin n,
          ∑ β ∈ (Ai i).filter (fun β => β + Finsupp.single i 1 = α), ci i β
      refine ⟨A, coeff, ?_, ?_, ?_⟩
      · intro α hα
        simp only [A, Finset.mem_union, Finset.mem_singleton, Finset.mem_biUnion, Finset.mem_univ,
          Finset.mem_image, true_and] at hα
        rcases hα with (rfl | hAb) | ⟨i, β, hβ, rfl⟩
        · simp [degree_zero_eq]
        · exact le_trans (hAb_deg α hAb) (by omega)
        · have hdegβ : (β + Finsupp.single i 1).degree = β.degree + 1 := by
            rw [degree_add_eq, degree_single_eq]
          have := hAi_deg i β hβ
          omega
      · intro α _ e he j
        dsimp only [coeff] at he
        rcases Finset.mem_union.mp (Finsupp.support_add he) with h12 | h3
        · rcases Finset.mem_union.mp (Finsupp.support_add h12) with h1 | h2
          · split_ifs at h1 with h0
            · exact hr_supp e h1 j
            · simp at h1
          · split_ifs at h2 with hAb
            · exact hAb_supp α hAb e h2 j
            · simp at h2
        · obtain ⟨i, _, hi⟩ := support_sum_subset Finset.univ _ h3
          obtain ⟨β, hβ, hβe⟩ := support_sum_subset _ _ hi
          rw [Finset.mem_filter] at hβ
          exact hAi_supp i β hβ.1 e hβe j
      · have hprod_step : ∀ (i : Fin n) (β : Fin n →₀ ℕ),
            (∏ j : Fin n, P j ^ β j) * P i =
              ∏ j : Fin n, P j ^ ((β + Finsupp.single i (1 : ℕ)) j) := by
          intro i β
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
          conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
          have hi_val : (β + Finsupp.single i (1 : ℕ)) i = β i + 1 := by simp
          have h1 : P i ^ ((β + Finsupp.single i (1 : ℕ)) i) = P i ^ β i * P i := by
            rw [hi_val, pow_succ]
          have h2 : ∏ j ∈ Finset.univ.erase i, P j ^ ((β + Finsupp.single i (1 : ℕ)) j) =
              ∏ j ∈ Finset.univ.erase i, P j ^ β j := by
            refine Finset.prod_congr rfl fun j hj => ?_
            have hji : j ≠ i := (Finset.mem_erase.mp hj).1
            have hj_val : (β + Finsupp.single i (1 : ℕ)) j = β j := by simp [hji]
            rw [hj_val]
          rw [h1, h2]
          ring
        have hsum_coeff : ∑ α ∈ A, coeff α * ∏ j : Fin n, P j ^ α j =
            (∑ α ∈ A, (if α = 0 then r else 0) * ∏ j : Fin n, P j ^ α j) +
            (∑ α ∈ A, (if α ∈ Ab then cb α else 0) * ∏ j : Fin n, P j ^ α j) +
            ∑ i : Fin n, ∑ α ∈ A,
              (∑ β ∈ (Ai i).filter (fun β => β + Finsupp.single i 1 = α), ci i β) *
                ∏ j : Fin n, P j ^ α j := by
          simp_rw [coeff, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
          congr 1
          exact Finset.sum_comm
        have hpart1 : ∑ α ∈ A, (if α = 0 then r else 0) * ∏ j : Fin n, P j ^ α j = r := by
          have h0A : (0 : Fin n →₀ ℕ) ∈ A :=
            Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self 0))
          rw [Finset.sum_eq_single 0]
          · simp
          · intro α _ hne; simp [hne]
          · intro h0; exact absurd h0A h0
        have hpart2 : ∑ α ∈ A, (if α ∈ Ab then cb α else 0) * ∏ j : Fin n, P j ^ α j = bad' := by
          have hsubA : Ab ⊆ A := fun α hα =>
            Finset.mem_union_left _ (Finset.mem_union_right _ hα)
          have hite : ∀ α, (if α ∈ Ab then cb α else 0) * ∏ j : Fin n, P j ^ α j =
              if α ∈ Ab then cb α * ∏ j : Fin n, P j ^ α j else 0 := fun α => by
            split_ifs <;> simp
          simp_rw [hite, ← Finset.sum_filter]
          rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsubA, hbad'_eq]
        have hpart3 : (∑ i : Fin n, ∑ α ∈ A,
              (∑ β ∈ (Ai i).filter (fun β => β + Finsupp.single i 1 = α), ci i β) *
                ∏ j : Fin n, P j ^ α j) = ∑ i : Fin n, q i * P i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hq_eq i, Finset.sum_mul]
          have hinner : ∀ α ∈ A,
              (∑ β ∈ (Ai i).filter (fun β => β + Finsupp.single i 1 = α), ci i β) *
                ∏ j : Fin n, P j ^ α j =
              ∑ β ∈ (Ai i).filter (fun β => β + Finsupp.single i 1 = α),
                (ci i β * ∏ j : Fin n, P j ^ β j) * P i := by
            intro α _
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun β hβ => ?_
            rw [Finset.mem_filter] at hβ
            rw [← hβ.2, ← hprod_step i β]
            ring
          simp_rw [Finset.sum_congr rfl hinner]
          rw [← Finset.sum_biUnion (fun α₁ _ α₂ _ hne => Finset.disjoint_left.mpr fun β h1 h2 => by
            rw [Finset.mem_filter] at h1 h2
            exact hne (h1.2.symm.trans h2.2))]
          congr 1
          ext β
          simp only [Finset.mem_biUnion, Finset.mem_filter]
          constructor
          · rintro ⟨α, _, hβ, _⟩; exact hβ
          · intro hβ
            refine ⟨β + Finsupp.single i 1, ?_, hβ, rfl⟩
            exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
              Finset.mem_image.mpr ⟨β, hβ, rfl⟩⟩)
        rw [hh_decomp, hsum_coeff, hpart1, hpart2, hpart3]

private lemma coeff_of_isHomogeneous {n : ℕ} {R : Type*} [CommSemiring R]
    {p : MvPolynomial (Fin n) R} {d : ℕ} (hp : p.IsHomogeneous d)
    {e : Fin n →₀ ℕ} (he : e.degree ≠ d) : p.coeff e = 0 := by
  by_contra h0
  exact he (isHomogeneous_degree hp (mem_support_iff.mpr h0))

private lemma support_degree_ge_mul {n : ℕ} {R : Type*} [CommRing R]
    {p q : MvPolynomial (Fin n) R} {a b : ℕ}
    (hp : ∀ e ∈ p.support, a ≤ e.degree) (hq : ∀ e ∈ q.support, b ≤ e.degree) :
    ∀ e ∈ (p * q).support, a + b ≤ e.degree := by
  intro e he
  rw [p.as_sum, q.as_sum, Finset.sum_mul] at he
  obtain ⟨e₁, he₁, hee₁⟩ := support_sum_subset p.support _ he
  rw [Finset.mul_sum] at hee₁
  obtain ⟨e₂, he₂, hee₂⟩ := support_sum_subset q.support _ hee₁
  rw [monomial_mul] at hee₂
  have heq : e = e₁ + e₂ := by
    by_contra hne
    exact notMem_support_iff.mpr (coeff_monomial_ne' (Ne.symm hne)) hee₂
  rw [heq, degree_add_eq]
  have := hp e₁ he₁
  have := hq e₂ he₂
  omega

private lemma support_degree_ge_pow {n : ℕ} {R : Type*} [CommRing R]
    {p : MvPolynomial (Fin n) R} {a : ℕ} (hp : ∀ e ∈ p.support, a ≤ e.degree) :
    ∀ (k : ℕ), ∀ e ∈ (p ^ k).support, k * a ≤ e.degree
  | 0, e, he => by
    have : e = 0 := by
      by_contra hne
      simp only [pow_zero, ← C_1, ← monomial_zero'] at he
      exact notMem_support_iff.mpr (coeff_monomial_ne' (Ne.symm hne)) he
    rw [this, degree_zero_eq]
    simp
  | k + 1, e, he => by
    rw [pow_succ] at he
    have := support_degree_ge_mul (support_degree_ge_pow hp k) hp e he
    nlinarith

private lemma homogeneous_aeval {n : ℕ} (u : Fin n → MvPolynomial (Fin n) ℝ)
    (hu : ∀ i, (u i).IsHomogeneous 1) :
    ∀ {p : MvPolynomial (Fin n) ℝ} {d : ℕ}, p.IsHomogeneous d → (aeval u p).IsHomogeneous d := by
  intro p d hp
  rw [p.as_sum, map_sum]
  apply IsHomogeneous.sum
  intro e he
  have hed : e.degree = d := isHomogeneous_degree hp he
  rw [monomial_eq, map_mul, aeval_C]
  rw [Finsupp.prod_fintype e (fun i k => (X i : MvPolynomial (Fin n) ℝ) ^ k) (fun _ => pow_zero _),
    map_prod]
  apply IsHomogeneous.C_mul
  have hprod : (∏ i : Fin n, (aeval u) ((X i : MvPolynomial (Fin n) ℝ) ^ e i)).IsHomogeneous
      (∑ i : Fin n, e i) := by
    refine IsHomogeneous.prod Finset.univ (fun i => (aeval u) ((X i : MvPolynomial (Fin n) ℝ) ^ e i))
      (fun i => e i) ?_
    intro i _
    rw [map_pow, aeval_X]
    simpa only [one_mul] using (hu i).pow (e i)
  rwa [← degree_eq_sum, hed] at hprod

private lemma isHomogeneous_monomial_deg {n : ℕ} {R : Type*} [CommSemiring R]
    (e : Fin n →₀ ℕ) (r : R) : (monomial e r).IsHomogeneous e.degree := by
  apply isHomogeneous_monomial
  rw [Finsupp.degree_eq_weight_one]

private lemma aeval_support_degree_ge {n : ℕ} (u : Fin n → MvPolynomial (Fin n) ℝ)
    (hu : ∀ i, (u i).IsHomogeneous 1) (p : MvPolynomial (Fin n) ℝ) (k : ℕ)
    (hp : ∀ e ∈ p.support, k ≤ e.degree) :
    ∀ e₀ ∈ (aeval u p).support, k ≤ e₀.degree := by
  intro e₀ he₀
  rw [p.as_sum, map_sum] at he₀
  obtain ⟨e, he, hee⟩ := support_sum_subset p.support _ he₀
  have hhom : (aeval u (monomial e (p.coeff e))).IsHomogeneous e.degree :=
    homogeneous_aeval u hu (isHomogeneous_monomial_deg e (p.coeff e))
  have hed : e₀.degree = e.degree := isHomogeneous_degree hhom hee
  rw [hed]
  exact hp e he

private lemma aeval_support_exists_deg {n : ℕ} (u : Fin n → MvPolynomial (Fin n) ℝ)
    (hu : ∀ i, (u i).IsHomogeneous 1) (p : MvPolynomial (Fin n) ℝ)
    {e₀ : Fin n →₀ ℕ} (he₀ : e₀ ∈ (aeval u p).support) :
    ∃ e ∈ p.support, e.degree = e₀.degree := by
  by_contra hno
  push Not at hno
  have hzero : (aeval u p).coeff e₀ = 0 := by
    rw [p.as_sum, map_sum, coeff_sum]
    refine Finset.sum_eq_zero fun e he => ?_
    have hhom : (aeval u (monomial e (p.coeff e))).IsHomogeneous e.degree :=
      homogeneous_aeval u hu (isHomogeneous_monomial_deg e (p.coeff e))
    exact coeff_of_isHomogeneous hhom (Ne.symm (hno e he))
  exact (mem_support_iff.mp he₀) hzero

private lemma pow_add_higher {n : ℕ} (X_i H_i : MvPolynomial (Fin n) ℝ)
    (hX : ∀ e ∈ X_i.support, 1 ≤ e.degree)
    (hH : ∀ e ∈ H_i.support, 2 ≤ e.degree) (k : ℕ) :
    ∃ R : MvPolynomial (Fin n) ℝ,
      (X_i + H_i) ^ k = X_i ^ k + R ∧
      (∀ e ∈ R.support, k + 1 ≤ e.degree) := by
  induction k with
  | zero => exact ⟨0, by simp, fun e he => by simp at he⟩
  | succ k ih =>
    obtain ⟨R, hR, hRdeg⟩ := ih
    refine ⟨X_i ^ k * H_i + R * (X_i + H_i), by rw [pow_succ, hR]; ring, ?_⟩
    intro e he
    rcases Finset.mem_union.mp (Finsupp.support_add he) with h1 | h2
    · have hXk : ∀ e' ∈ (X_i ^ k).support, k ≤ e'.degree := by
        simpa using support_degree_ge_pow hX k
      exact le_trans (by omega) (support_degree_ge_mul hXk hH e h1)
    · have hXH : ∀ e' ∈ (X_i + H_i).support, 1 ≤ e'.degree := by
        intro e' he'
        rcases Finset.mem_union.mp (Finsupp.support_add he') with ha | hb
        · exact hX e' ha
        · exact le_trans (by norm_num) (hH e' hb)
      exact le_trans (by omega) (support_degree_ge_mul hRdeg hXH e h2)

private lemma prod_pow_add_higher {n : ℕ} (H' : Fin n → MvPolynomial (Fin n) ℝ)
    (hH : ∀ i, ∀ e ∈ (H' i).support, 2 ≤ e.degree) (α : Fin n →₀ ℕ) :
    ∃ R : MvPolynomial (Fin n) ℝ,
      (∏ i : Fin n, (X i + H' i) ^ α i) = monomial α 1 + R ∧
      (∀ e ∈ R.support, α.degree + 1 ≤ e.degree) := by
  have hterm : ∀ i : Fin n, ∃ R_i : MvPolynomial (Fin n) ℝ,
      (X i + H' i) ^ α i = X i ^ α i + R_i ∧
      (∀ e ∈ R_i.support, α i + 1 ≤ e.degree) := by
    intro i
    apply pow_add_higher (X i) (H' i)
    · intro e he
      rw [isHomogeneous_degree (isHomogeneous_X ℝ i) he]
    · exact hH i
  choose Ri hRi_eq hRi_deg using hterm
  have hprod : ∀ (s : Finset (Fin n)),
      ∃ Rs : MvPolynomial (Fin n) ℝ,
        (∏ i ∈ s, (X i + H' i) ^ α i) = (∏ i ∈ s, X i ^ α i) + Rs ∧
        (∀ e ∈ Rs.support, (∑ i ∈ s, α i) + 1 ≤ e.degree) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp, fun e he => by simp at he⟩
    | @insert i s his ih =>
      obtain ⟨Rs, hRs_eq, hRs_deg⟩ := ih
      rw [Finset.prod_insert his, Finset.prod_insert his, hRi_eq i, hRs_eq, Finset.sum_insert his]
      refine ⟨X i ^ α i * Rs + Ri i * (∏ j ∈ s, X j ^ α j) + Ri i * Rs, by ring, ?_⟩
      have hXi_deg : ∀ e ∈ (X i ^ α i : MvPolynomial (Fin n) ℝ).support, α i ≤ e.degree := by
        intro e he
        have hhom : (X i ^ α i : MvPolynomial (Fin n) ℝ).IsHomogeneous (α i) := by
          simpa using (isHomogeneous_X ℝ i).pow (α i)
        rw [isHomogeneous_degree hhom he]
      have hXs_deg : ∀ e ∈ (∏ j ∈ s, (X j : MvPolynomial (Fin n) ℝ) ^ α j).support,
          (∑ j ∈ s, α j) ≤ e.degree := by
        intro e he
        have hhom : (∏ j ∈ s, (X j : MvPolynomial (Fin n) ℝ) ^ α j).IsHomogeneous
            (∑ j ∈ s, α j) :=
          IsHomogeneous.prod s _ _ fun j _ => by simpa using (isHomogeneous_X ℝ j).pow (α j)
        rw [isHomogeneous_degree hhom he]
      intro e he
      rcases Finset.mem_union.mp (Finsupp.support_add he) with h12 | h3
      · rcases Finset.mem_union.mp (Finsupp.support_add h12) with h1 | h2
        · exact le_trans (by omega) (support_degree_ge_mul hXi_deg hRs_deg e h1)
        · exact le_trans (by omega) (support_degree_ge_mul (hRi_deg i) hXs_deg e h2)
      · exact le_trans (by omega) (support_degree_ge_mul (hRi_deg i) hRs_deg e h3)
  obtain ⟨Rs, hRs_eq, hRs_deg⟩ := hprod Finset.univ
  refine ⟨Rs, ?_, ?_⟩
  · rw [hRs_eq, prod_X_pow_eq_monomial]
  · rwa [degree_eq_sum]

private noncomputable def uAux (n : ℕ) (hn : 1 ≤ n) (c : Fin n → ℝ) :
    ∀ (k : ℕ), k < n → MvPolynomial (Fin n) ℝ
  | 0, _ => C ((c ⟨n - 1, by omega⟩)⁻¹) * X ⟨n - 1, by omega⟩
  | k + 1, hk =>
    C ((c ⟨n - 1 - (k + 1), by omega⟩)⁻¹) *
      (X ⟨n - 1 - (k + 1), by omega⟩ + uAux n hn c k (by omega))

private lemma uAux_hom (n : ℕ) (hn : 1 ≤ n) (c : Fin n → ℝ) :
    ∀ (k : ℕ) (hk : k < n), (uAux n hn c k hk).IsHomogeneous 1
  | 0, _ => by
    simp only [uAux]
    exact (isHomogeneous_X ℝ _).C_mul _
  | k + 1, hk => by
    simp only [uAux]
    exact ((isHomogeneous_X ℝ _).add (uAux_hom n hn c k (by omega))).C_mul _

private lemma uAux_eq_zero (n : ℕ) (hn : 1 ≤ n) (c : Fin n → ℝ) {k : ℕ} (hk : k < n)
    (hk0 : k = 0) :
    uAux n hn c k hk = C ((c ⟨n - 1, by omega⟩)⁻¹) * X ⟨n - 1, by omega⟩ := by
  subst hk0; rfl

private lemma uAux_eq_succ (n : ℕ) (hn : 1 ≤ n) (c : Fin n → ℝ) {k m : ℕ} (hk : k < n)
    (hm : m < n) (hkm : k = m + 1) :
    uAux n hn c k hk = C ((c ⟨n - 1 - (m + 1), by omega⟩)⁻¹) *
      (X ⟨n - 1 - (m + 1), by omega⟩ + uAux n hn c m hm) := by
  subst hkm; rfl

private lemma coeff_zero_eq_eval_zero {n : ℕ} {R : Type*} [CommSemiring R]
    (p : MvPolynomial (Fin n) R) : eval 0 p = p.coeff 0 := by
  rw [p.as_sum, map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases he : e = 0
  · subst he; simp
  · have hex : ∃ i, e i ≠ 0 := by
      by_contra hno; push Not at hno; exact he (Finsupp.ext hno)
    obtain ⟨i, hi⟩ := hex
    rw [eval_monomial, coeff_monomial_ne' he,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Pi.zero_apply, zero_pow hi,
      zero_mul, mul_zero]

private lemma eval_zero_eval₂ {n : ℕ} (b' : Fin n → ℝ) (r : MvPolynomial (Fin n) ℚ) :
    eval 0 (eval₂ (C.comp (algebraMap ℚ ℝ)) (fun i => X i + C (b' i)) r) =
      eval₂ (algebraMap ℚ ℝ) b' r := by
  induction r using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
  | mul_X p i hp =>
    simp only [eval₂_mul, eval₂_X, map_mul, map_add, eval_X, eval_C, Pi.zero_apply, zero_add, hp]

theorem main_proof : OMA.R_mo_23163_R1.H1 := by
  intro n b hb0 hdeg hcube d f hf0 hfh
  by_cases hn0 : n = 0
  · subst hn0
    let g := eval₂ (Int.castRingHom (MvPolynomial (Fin 1) ℝ))
      (fun i : Fin 1 => X i + C (b (0 - i.val))) f
    have hcoeff0 : g.coeff 0 ≠ 0 := by
      have h0 : g.coeff 0 = eval 0 g := (coeff_zero_eq_eval_zero g).symm
      have hf_sup : f.support.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h0'; apply hf0; ext e; rw [coeff_zero, ← notMem_support_iff, h0']; exact Finset.notMem_empty e
      obtain ⟨e₀, he₀⟩ := hf_sup
      have hunique : ∀ e ∈ f.support, e = e₀ := by
        intro e he
        ext i
        have h1 : e.degree = d := isHomogeneous_degree hfh he
        have h2 : e₀.degree = d := isHomogeneous_degree hfh he₀
        have hi : i = 0 := Fin.eq_zero i
        subst hi
        simp only [degree_eq_sum] at h1 h2
        rw [Finset.sum_eq_single 0 (fun j _ hj => absurd (Fin.eq_zero j) hj)
          (fun h => absurd (Finset.mem_univ 0) h)] at h1 h2
        omega
      have hf_eq : f = monomial e₀ (f.coeff e₀) := by
        conv_lhs => rw [f.as_sum]
        rw [Finset.sum_eq_single e₀]
        · intro e he hne; exact absurd (hunique e he) hne
        · intro hnot; exact absurd he₀ hnot
      have hg0 : g.coeff 0 = ((f.coeff e₀ : ℤ) : ℝ) := by
        rw [h0]
        dsimp only [g]
        rw [hf_eq, eval₂_monomial, eval_mul]
        have hprod1 : eval 0 (e₀.prod fun i k => (X i + C (b (0 - i.val))) ^ k) = 1 := by
          rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
          refine Finset.prod_eq_one fun i _ => ?_
          have hi : i = 0 := Fin.eq_zero i
          subst hi
          simp [hb0]
        rw [hprod1, mul_one]
        simp
      rw [hg0, Int.cast_ne_zero]
      exact mem_support_iff.mp he₀
    refine ⟨0, mem_support_iff.mpr hcoeff0, ?_⟩
    simp [degree_zero_eq]
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
  obtain ⟨hh0, hhdeg⟩ := dehomog_ne_zero hf0 hfh
  let σ : Fin (n + 1) → MvPolynomial (Fin n) ℚ := Fin.snoc (fun i : Fin n => X i) 1
  let h : MvPolynomial (Fin n) ℚ := eval₂ (Int.castRingHom (MvPolynomial (Fin n) ℚ)) σ f
  have hh0' : h ≠ 0 := hh0
  have hhdeg' : h.totalDegree ≤ d := hhdeg
  let p₁ : Polynomial ℚ := minpoly ℚ (b 1)
  have hp₁_deg : p₁.natDegree = 3 := by simpa using hdeg 0 hn
  have hp₁_int : IsIntegral ℚ (b 1) := isIntegral_of_minpoly_deg (by norm_num) hp₁_deg
  have hp₁_mon : p₁.Monic := minpoly.monic hp₁_int
  let P : Fin n → MvPolynomial (Fin n) ℚ := fun i =>
    if hlt : i.val + 1 < n then X i ^ 3 - X ⟨i.val + 1, hlt⟩ else p₁.eval₂ C (X i)
  obtain ⟨A, coeff, hA_deg, hA_supp, hh_eq⟩ := eval_decomp_P hn p₁ hp₁_mon hp₁_deg d h hhdeg'
  let A_nz := A.filter (fun α => coeff α ≠ 0)
  have hA_nz_ne : A_nz.Nonempty := by
    by_contra hno
    rw [Finset.not_nonempty_iff_eq_empty] at hno
    apply hh0'
    change h = 0
    rw [hh_eq]
    refine Finset.sum_eq_zero fun α hα => ?_
    have hc0 : coeff α = 0 := by
      by_contra hne
      have : α ∈ A_nz := Finset.mem_filter.mpr ⟨hα, hne⟩
      rw [hno] at this
      exact Finset.notMem_empty α this
    simp [hc0]
  let m := A_nz.inf' hA_nz_ne Finsupp.degree
  have hm_mem : ∃ α₀ ∈ A_nz, α₀.degree = m := by
    have hmem := Finset.exists_mem_eq_inf' hA_nz_ne Finsupp.degree
    obtain ⟨α₀, hα₀, heq⟩ := hmem
    exact ⟨α₀, hα₀, heq.symm⟩
  obtain ⟨α₀, hα₀_mem, hα₀_deg⟩ := hm_mem
  have hα₀_A : α₀ ∈ A := (Finset.mem_filter.mp hα₀_mem).1
  have hα₀_nz : coeff α₀ ≠ 0 := (Finset.mem_filter.mp hα₀_mem).2
  have h3m : 3 * m ≤ d := by rw [← hα₀_deg]; exact hA_deg α₀ hα₀_A
  let b' : Fin n → ℝ := fun i => b (n - i.val)
  have hb'_ne : ∀ i : Fin n, b' i ≠ 0 := by
    intro i
    have hlt : n - i.val - 1 < n := by omega
    have hdeg_i := hdeg (n - i.val - 1) hlt
    have hsucc : n - i.val - 1 + 1 = n - i.val := by omega
    rw [hsucc] at hdeg_i
    have h1 : 1 < 3 ^ (n - i.val) := by
      have : 1 ≤ n - i.val := by omega
      calc 1 < 3 ^ 1 := by norm_num
      _ ≤ 3 ^ (n - i.val) := Nat.pow_le_pow_right (by norm_num) this
    exact b_ne_zero_of_deg h1 hdeg_i
  have hp₁_deriv_ne : Polynomial.aeval (b 1) p₁.derivative ≠ 0 := by
    have hd_ne : p₁.derivative ≠ 0 := by
      intro hd0
      have hlc : p₁.coeff 3 = 1 := by
        rw [← hp₁_deg]; exact hp₁_mon.leadingCoeff
      have hdc : p₁.derivative.coeff 2 = 3 * p₁.coeff 3 := by
        rw [Polynomial.coeff_derivative]
        norm_num
        ring
      rw [hd0, Polynomial.coeff_zero, hlc, mul_one] at hdc
      norm_num at hdc
    have hd_deg : p₁.derivative.natDegree ≤ 2 := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [Polynomial.coeff_derivative, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      ring
    intro hzero
    have hdvd : p₁ ∣ p₁.derivative := minpoly.dvd ℚ (b 1) hzero
    have hle := Polynomial.natDegree_le_of_dvd hdvd hd_ne
    omega
  let c : Fin n → ℝ := fun i =>
    if i.val + 1 < n then 3 * b' i ^ 2 else Polynomial.aeval (b 1) p₁.derivative
  have hc_ne : ∀ i : Fin n, c i ≠ 0 := by
    intro i
    dsimp only [c]
    split_ifs with hlt
    · exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (hb'_ne i))
    · exact hp₁_deriv_ne
  let tr : MvPolynomial (Fin n) ℚ →+* MvPolynomial (Fin n) ℝ :=
    eval₂Hom (C.comp (algebraMap ℚ ℝ)) (fun i => X i + C (b' i))
  let LP : Fin n → MvPolynomial (Fin n) ℝ := fun i =>
    if hlt : i.val + 1 < n then C (c i) * X i - X ⟨i.val + 1, hlt⟩ else C (c i) * X i
  let H : Fin n → MvPolynomial (Fin n) ℝ := fun i =>
    if i.val + 1 < n then X i ^ 3 + C (3 * b' i) * X i ^ 2
    else X i ^ 3 + C (3 * b 1 + (p₁.coeff 2 : ℝ)) * X i ^ 2
  have htr_P : ∀ i : Fin n, tr (P i) = LP i + H i := by
    intro i
    dsimp only [P, LP, H, c]
    split_ifs with hlt
    · have hb3 : b' i ^ 3 = b' ⟨i.val + 1, hlt⟩ := by
        dsimp only [b']
        have hlt' : n - i.val - 1 < n := by omega
        have hpos : 0 < n - i.val - 1 := by omega
        have heq1 : n - i.val - 1 + 1 = n - i.val := by omega
        have heq2 : n - (i.val + 1) = n - i.val - 1 := by omega
        rw [heq2, ← hcube (n - i.val - 1) hlt' hpos, heq1]
      simp only [tr, map_sub, map_pow, eval₂Hom_X']
      have hpoly : (X i + C (b' i)) ^ 3 - (X ⟨i.val + 1, hlt⟩ + C (b' ⟨i.val + 1, hlt⟩)) =
          C (3 * b' i ^ 2) * X i - X ⟨i.val + 1, hlt⟩ + (X i ^ 3 + C (3 * b' i) * X i ^ 2) +
            C (b' i ^ 3 - b' ⟨i.val + 1, hlt⟩) := by
        simp only [map_sub, map_mul, map_pow, map_ofNat]
        ring
      rw [hpoly, hb3, sub_self, map_zero, add_zero]
    · have hb1 : b' i = b 1 := by dsimp only [b']; rw [show n - i.val = 1 by omega]
      have hp₁_expand : p₁ = Polynomial.X ^ 3 + Polynomial.C (p₁.coeff 2) * Polynomial.X ^ 2 +
          Polynomial.C (p₁.coeff 1) * Polynomial.X + Polynomial.C (p₁.coeff 0) := by
        conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow p₁, hp₁_deg]
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_zero, zero_add]
        have hc3 : p₁.coeff 3 = 1 := by rw [← hp₁_deg]; exact hp₁_mon.leadingCoeff
        rw [hc3, map_one, one_mul]
        simp only [pow_zero, mul_one, pow_one]
        ring
      have haeval_b1 : b 1 ^ 3 + (p₁.coeff 2 : ℝ) * b 1 ^ 2 + (p₁.coeff 1 : ℝ) * b 1 +
          (p₁.coeff 0 : ℝ) = 0 := by
        have h0 := minpoly.aeval ℚ (b 1)
        change Polynomial.aeval (b 1) p₁ = 0 at h0
        conv_lhs at h0 => rw [hp₁_expand]
        simpa [map_add, map_mul, map_pow] using h0
      have hderiv_val : Polynomial.aeval (b 1) p₁.derivative =
          3 * b 1 ^ 2 + 2 * (p₁.coeff 2 : ℝ) * b 1 + (p₁.coeff 1 : ℝ) := by
        conv_lhs => rw [hp₁_expand]
        simp only [Polynomial.derivative_X_pow, Polynomial.derivative_C_mul_X_pow,
          Polynomial.derivative_C_mul_X, Polynomial.derivative_C, add_zero, map_add, map_mul,
          map_pow, Polynomial.aeval_X, Polynomial.aeval_C, eq_ratCast]
        push_cast
        ring
      have htrC : ∀ q : ℚ, tr (C q) = C (q : ℝ) := fun _ => by simp [tr]
      have htrX : tr (X i) = X i + C (b' i) := by simp [tr]
      conv_lhs => rw [hp₁_expand]
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_mul,
        Polynomial.eval₂_C, Polynomial.eval₂_X, map_add, map_mul, map_pow, htrC, htrX]
      rw [hb1, hderiv_val]
      have hpoly_eq : (X i + C (b 1)) ^ 3 + C (p₁.coeff 2 : ℝ) * (X i + C (b 1)) ^ 2 +
          C (p₁.coeff 1 : ℝ) * (X i + C (b 1)) + C (p₁.coeff 0 : ℝ) =
          C (3 * b 1 ^ 2 + 2 * (p₁.coeff 2 : ℝ) * b 1 + (p₁.coeff 1 : ℝ)) * X i +
          (X i ^ 3 + C (3 * b 1 + (p₁.coeff 2 : ℝ)) * X i ^ 2) +
          C (b 1 ^ 3 + (p₁.coeff 2 : ℝ) * b 1 ^ 2 + (p₁.coeff 1 : ℝ) * b 1 + (p₁.coeff 0 : ℝ)) := by
        simp only [map_add, map_mul, map_pow, map_ofNat]
        ring
      rw [hpoly_eq, haeval_b1, map_zero, add_zero]
      simp only [map_add, map_mul, map_ofNat]
  let u : Fin n → MvPolynomial (Fin n) ℝ := fun i => uAux n hn c (n - 1 - i.val) (by omega)
  have hu_hom : ∀ i : Fin n, (u i).IsHomogeneous 1 :=
    fun i => uAux_hom n hn c (n - 1 - i.val) (by omega)
  let ψ : MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ := aeval u
  have hψ_LP : ∀ i : Fin n, ψ (LP i) = X i := by
    intro i
    dsimp only [LP]
    split_ifs with hlt
    · have hk : n - 1 - i.val = (n - 1 - (i.val + 1)) + 1 := by omega
      have hu_i : u i = C (c i)⁻¹ * (X i + u ⟨i.val + 1, hlt⟩) := by
        dsimp only [u]
        rw [uAux_eq_succ n hn c _ (by omega) hk]
        have hidx1 : (⟨n - 1 - (n - 1 - (i.val + 1) + 1), by omega⟩ : Fin n) = i := by
          ext; simp; omega
        rw [hidx1]
      simp only [ψ, map_sub, map_mul, aeval_C, aeval_X, hu_i]
      change C (c i) * (C (c i)⁻¹ * (X i + u ⟨i.val + 1, hlt⟩)) - u ⟨i.val + 1, hlt⟩ = X i
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (hc_ne i), map_one, one_mul]
      ring
    · have h0 : n - 1 - i.val = 0 := by omega
      have hu_i : u i = C (c i)⁻¹ * X i := by
        dsimp only [u]
        rw [uAux_eq_zero n hn c _ h0]
        have hidx : (⟨n - 1, by omega⟩ : Fin n) = i := by ext; simp; omega
        rw [hidx]
      simp only [ψ, map_mul, aeval_C, aeval_X, hu_i]
      change C (c i) * (C (c i)⁻¹ * X i) = X i
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (hc_ne i), map_one, one_mul]
  have hH_deg : ∀ i : Fin n, ∀ e ∈ (ψ (H i)).support, 2 ≤ e.degree := by
    intro i e he
    apply aeval_support_degree_ge u hu_hom (H i) 2 _ e he
    intro e' he'
    dsimp only [H] at he'
    split_ifs at he' with hlt
    · have hadd : (X i ^ 3 + C (3 * b' i) * X i ^ 2 : MvPolynomial (Fin n) ℝ) =
          X i ^ 2 * (X i + C (3 * b' i)) := by ring
      rw [hadd] at he'
      have hX2 : ∀ e'' ∈ (X i ^ 2 : MvPolynomial (Fin n) ℝ).support, 2 ≤ e''.degree := by
        intro e'' he''
        have hhom : (X i ^ 2 : MvPolynomial (Fin n) ℝ).IsHomogeneous 2 := by
          simpa using (isHomogeneous_X ℝ i).pow 2
        rw [isHomogeneous_degree hhom he'']
      exact le_trans (by omega) (support_degree_ge_mul hX2 (fun _ _ => Nat.zero_le _) e' he')
    · have hadd : (X i ^ 3 + C (3 * b 1 + (p₁.coeff 2 : ℝ)) * X i ^ 2 : MvPolynomial (Fin n) ℝ) =
          X i ^ 2 * (X i + C (3 * b 1 + (p₁.coeff 2 : ℝ))) := by ring
      rw [hadd] at he'
      have hX2 : ∀ e'' ∈ (X i ^ 2 : MvPolynomial (Fin n) ℝ).support, 2 ≤ e''.degree := by
        intro e'' he''
        have hhom : (X i ^ 2 : MvPolynomial (Fin n) ℝ).IsHomogeneous 2 := by
          simpa using (isHomogeneous_X ℝ i).pow 2
        rw [isHomogeneous_degree hhom he'']
      exact le_trans (by omega) (support_degree_ge_mul hX2 (fun _ _ => Nat.zero_le _) e' he')
  have hψ_P_eq : ∀ i : Fin n, ψ (tr (P i)) = X i + ψ (H i) := by
    intro i
    rw [htr_P i, map_add, hψ_LP i]
  have hcoeff_ev : ∀ r : MvPolynomial (Fin n) ℚ,
      ∃ S : MvPolynomial (Fin n) ℝ,
        ψ (tr r) = C (eval₂ (algebraMap ℚ ℝ) b' r) + S ∧
        (∀ e ∈ S.support, 1 ≤ e.degree) := by
    intro r
    let ev := eval₂ (algebraMap ℚ ℝ) b' r
    refine ⟨ψ (tr r - C ev), ?_, ?_⟩
    · simp only [ψ, map_sub, aeval_C]
      change ψ (tr r) = C ev + (ψ (tr r) - C ev)
      ring
    · intro e he
      apply aeval_support_degree_ge u hu_hom (tr r - C ev) 1 _ e he
      intro e' he'
      by_contra hlt
      have he'0 : e' = 0 := (degree_eq_zero_iff' e').mp (by omega)
      subst he'0
      have h0 : (tr r - C ev).coeff 0 = 0 := by
        rw [coeff_sub, coeff_C, if_pos rfl]
        have htr0 : (tr r).coeff 0 = eval 0 (tr r) := (coeff_zero_eq_eval_zero (tr r)).symm
        rw [htr0]
        have heval_tr : eval 0 (tr r) = ev := eval_zero_eval₂ b' r
        rw [heval_tr, sub_self]
      exact (mem_support_iff.mp he') h0
  have hcoeff_α₀ : (ψ (tr h)).coeff α₀ ≠ 0 := by
    have hsum_ψ : ψ (tr h) = ∑ α ∈ A, ψ (tr (coeff α)) * ∏ i : Fin n, (X i + ψ (H i)) ^ α i := by
      conv_lhs => rw [hh_eq, map_sum, map_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      simp only [map_mul, map_prod, map_pow]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      change ψ (tr (P i)) ^ α i = (X i + ψ (H i)) ^ α i
      rw [hψ_P_eq i]
    rw [hsum_ψ, coeff_sum, Finset.sum_eq_single α₀]
    · obtain ⟨S, hS_eq, hS_deg⟩ := hcoeff_ev (coeff α₀)
      obtain ⟨R, hR_eq, hR_deg⟩ := prod_pow_add_higher (fun i => ψ (H i)) hH_deg α₀
      rw [hS_eq, hR_eq]
      have hexp : (C (eval₂ (algebraMap ℚ ℝ) b' (coeff α₀)) + S) * (monomial α₀ 1 + R) =
          C (eval₂ (algebraMap ℚ ℝ) b' (coeff α₀)) * monomial α₀ 1 +
            (C (eval₂ (algebraMap ℚ ℝ) b' (coeff α₀)) * R + S * monomial α₀ 1 + S * R) := by ring
      rw [hexp, coeff_add, C_mul_monomial, mul_one, coeff_monomial, if_pos rfl]
      have herr0 : (C (eval₂ (algebraMap ℚ ℝ) b' (coeff α₀)) * R + S * monomial α₀ 1 + S * R).coeff α₀ = 0 := by
        by_contra hne
        have hmem := mem_support_iff.mpr hne
        rcases Finset.mem_union.mp (Finsupp.support_add hmem) with h12 | h3
        · rcases Finset.mem_union.mp (Finsupp.support_add h12) with h1 | h2
          · have hC : ∀ e ∈ (C (eval₂ (algebraMap ℚ ℝ) b' (coeff α₀)) :
                MvPolynomial (Fin n) ℝ).support, 0 ≤ e.degree :=
              fun _ _ => Nat.zero_le _
            have := support_degree_ge_mul hC hR_deg α₀ h1
            omega
          · have hm_deg : ∀ e ∈ (monomial α₀ (1 : ℝ)).support, α₀.degree ≤ e.degree := by
              intro e he
              have : e = α₀ := by
                by_contra hne'
                exact notMem_support_iff.mpr (coeff_monomial_ne' (Ne.symm hne')) he
              rw [this]
            have := support_degree_ge_mul hS_deg hm_deg α₀ h2
            omega
        · have := support_degree_ge_mul hS_deg hR_deg α₀ h3
          omega
      rw [herr0, add_zero]
      intro hev0
      have hdegn : (minpoly ℚ (b n)).natDegree = 3 ^ n := by
        have hd' := hdeg (n - 1) (by omega)
        rwa [show n - 1 + 1 = n by omega] at hd'
      exact hα₀_nz (eval_lt_three_eq_zero hn b hdegn hcube (coeff α₀) (hA_supp α₀ hα₀_A) hev0)
    · intro α hα hne
      by_cases hcz : coeff α = 0
      · simp [hcz]
      · have hα_nz : α ∈ A_nz := Finset.mem_filter.mpr ⟨hα, hcz⟩
        have hm_le : m ≤ α.degree := Finset.inf'_le Finsupp.degree hα_nz
        obtain ⟨S, hS_eq, hS_deg⟩ := hcoeff_ev (coeff α)
        obtain ⟨R, hR_eq, hR_deg⟩ := prod_pow_add_higher (fun i => ψ (H i)) hH_deg α
        rw [hS_eq, hR_eq]
        have hexp : (C (eval₂ (algebraMap ℚ ℝ) b' (coeff α)) + S) * (monomial α 1 + R) =
            C (eval₂ (algebraMap ℚ ℝ) b' (coeff α)) * monomial α 1 +
              (C (eval₂ (algebraMap ℚ ℝ) b' (coeff α)) * R + S * monomial α 1 + S * R) := by ring
        rw [hexp, coeff_add, C_mul_monomial, mul_one, coeff_monomial_ne' hne, zero_add]
        by_contra hne'
        have hmem := mem_support_iff.mpr hne'
        rcases Finset.mem_union.mp (Finsupp.support_add hmem) with h12 | h3
        · rcases Finset.mem_union.mp (Finsupp.support_add h12) with h1 | h2
          · have hC : ∀ e ∈ (C (eval₂ (algebraMap ℚ ℝ) b' (coeff α)) :
                MvPolynomial (Fin n) ℝ).support, 0 ≤ e.degree :=
              fun _ _ => Nat.zero_le _
            have := support_degree_ge_mul hC hR_deg α₀ h1
            omega
          · have hm_deg : ∀ e ∈ (monomial α (1 : ℝ)).support, α.degree ≤ e.degree := by
              intro e he
              have : e = α := by
                by_contra hne''
                exact notMem_support_iff.mpr (coeff_monomial_ne' (Ne.symm hne'')) he
              rw [this]
            have := support_degree_ge_mul hS_deg hm_deg α₀ h2
            omega
        · have := support_degree_ge_mul hS_deg hR_deg α₀ h3
          omega
    · intro hnot; exact absurd hα₀_A hnot
  obtain ⟨e', he'_mem, he'_deg⟩ := aeval_support_exists_deg u hu_hom (tr h)
    (mem_support_iff.mpr hcoeff_α₀)
  let g := eval₂ (Int.castRingHom (MvPolynomial (Fin (n + 1)) ℝ))
    (fun i : Fin (n + 1) => X i + C (b (n - i.val))) f
  let φ : MvPolynomial (Fin (n + 1)) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ :=
    aeval (Fin.snoc (fun i : Fin n => X i) (0 : MvPolynomial (Fin n) ℝ))
  have hφ_eval : ∀ f₀ : MvPolynomial (Fin (n + 1)) ℤ,
      φ (eval₂ (Int.castRingHom (MvPolynomial (Fin (n + 1)) ℝ))
          (fun i => X i + C (b (n - i.val))) f₀) =
        tr (eval₂ (Int.castRingHom (MvPolynomial (Fin n) ℚ)) σ f₀) := by
    intro f₀
    induction f₀ using MvPolynomial.induction_on with
    | C a =>
      simp only [eval₂_C, Int.coe_castRingHom, map_intCast]
    | add p q hp hq =>
      simp only [eval₂_add, map_add, hp, hq]
    | mul_X p i hp =>
      simp only [eval₂_mul, eval₂_X, map_mul, hp]
      congr 1
      refine Fin.lastCases ?_ (fun j => ?_) i
      · dsimp only [φ, σ, tr]
        simp [hb0]
      · dsimp only [φ, σ, tr, b']
        simp
  have hφ_g : φ g = tr h := hφ_eval f
  have he'_φ : e' ∈ (φ g).support := by rwa [hφ_g]
  rw [g.as_sum, map_sum] at he'_φ
  obtain ⟨e, he_mem, he_sub⟩ := support_sum_subset g.support _ he'_φ
  have he_last : e (Fin.last n) = 0 := by
    by_contra hnz
    have hzero : φ (monomial e (g.coeff e)) = 0 := by
      rw [monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        map_prod, Fin.prod_univ_castSucc, map_pow]
      have hlast0 : φ (X (Fin.last n)) = 0 := by simp [φ]
      rw [hlast0, zero_pow hnz, mul_zero, mul_zero]
    rw [hzero, support_zero] at he_sub
    exact Finset.notMem_empty e' he_sub
  let proj_e : Fin n →₀ ℕ := ∑ i : Fin n, Finsupp.single i (e i.castSucc)
  have hmon_φ : φ (monomial e (g.coeff e)) = monomial proj_e (g.coeff e) := by
    rw [monomial_eq, map_mul, aeval_C, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      map_prod, Fin.prod_univ_castSucc, map_pow]
    have hlast1 : φ (X (Fin.last n)) ^ e (Fin.last n) = 1 := by rw [he_last, pow_zero]
    rw [hlast1, mul_one]
    have hprod_x : (∏ i : Fin n, φ (X i.castSucc ^ e i.castSucc)) =
        ∏ i : Fin n, X i ^ e i.castSucc := by
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [φ]
    rw [hprod_x, monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    change C (g.coeff e) * ∏ i : Fin n, X i ^ e i.castSucc =
      C (g.coeff e) * ∏ i : Fin n, X i ^ proj_e i
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    dsimp only [proj_e]
    rw [Finsupp.finsetSum_apply]
    simp [Finsupp.single_apply]
  rw [hmon_φ] at he_sub
  have he'_eq : e' = proj_e := by
    by_contra hne
    exact notMem_support_iff.mpr (coeff_monomial_ne' (Ne.symm hne)) he_sub
  have he_deg : e.degree = e'.degree := by
    rw [he'_eq]
    simp only [degree_eq_sum, Fin.sum_univ_castSucc, he_last, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [proj_e]
    rw [Finsupp.finsetSum_apply]
    simp [Finsupp.single_apply]
  exact ⟨e, he_mem, by omega⟩

end OMA.Proof_mo_23163_R1_H1

theorem OMA.solution : OMA.R_mo_23163_R1.H1 :=
  OMA.Proof_mo_23163_R1_H1.main_proof
