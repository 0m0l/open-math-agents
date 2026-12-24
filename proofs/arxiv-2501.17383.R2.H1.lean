import OMAReductions.R_arxiv_2501_17383_R2
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

-- Credit: @bigdegenenergy

namespace OMA.P_arxiv_2501_17383_R2_H1

open OMA.S_arxiv_2501_17383

/-- Standard degree-`D` exponent in two variables with `j` as the exponent of `x₁`. -/
noncomputable def exp2 (D j : ℕ) : Exponent 2 :=
  Finsupp.single 0 (D - j) + Finsupp.single 1 j

lemma exp2_apply_zero (D j : ℕ) : exp2 D j 0 = D - j := by
  simp [exp2]

lemma exp2_apply_one (D j : ℕ) : exp2 D j 1 = j := by
  simp [exp2]

lemma exp2_degree (D j : ℕ) (hj : j ≤ D) : (exp2 D j).degree = D := by
  rw [exp2, map_add, Finsupp.degree_single, Finsupp.degree_single]
  omega

lemma exponent2_degree_eq (a : Exponent 2) : a.degree = a 0 + a 1 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]

lemma exponent2_eq_exp2 (a : Exponent 2) : a = exp2 a.degree (a 1) := by
  have hdeg : a.degree = a 0 + a 1 := exponent2_degree_eq a
  ext k
  fin_cases k
  · simp [exp2_apply_zero, hdeg]
  · simp [exp2_apply_one]

lemma exp2_inj {D j₁ j₂ : ℕ} (h : exp2 D j₁ = exp2 D j₂) : j₁ = j₂ := by
  have h1 := congrArg (fun e : Exponent 2 => e 1) h
  simpa [exp2_apply_one] using h1

lemma exp2_le_iff {D₁ t D₂ k : ℕ} (ht : t ≤ D₁) (hk : k ≤ D₂) (hD : D₁ ≤ D₂) :
    exp2 D₁ t ≤ exp2 D₂ k ↔ t ≤ k ∧ k ≤ t + (D₂ - D₁) := by
  constructor
  · intro hle
    have h0 := hle 0
    have h1 := hle 1
    rw [exp2_apply_zero, exp2_apply_zero] at h0
    rw [exp2_apply_one, exp2_apply_one] at h1
    omega
  · rintro ⟨h1, h2⟩ i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, exp2_apply_zero]
      omega
    · simp only [Fin.mk_one, Fin.isValue, exp2_apply_one]
      exact h1

lemma exp2_sub_exp2 {D d t k : ℕ} (hd : d ≤ D) (ht : t ≤ D - d) (hk : k ≤ D)
    (h1 : t ≤ k) (h2 : k ≤ t + d) :
    exp2 D k - exp2 (D - d) t = exp2 d (k - t) := by
  ext i
  fin_cases i
  · simp [exp2_apply_zero]
    omega
  · simp [exp2_apply_one]

lemma degRevLexLT_exp2_iff {D j₁ j₂ : ℕ} (h₁ : j₁ ≤ D) (h₂ : j₂ ≤ D) :
    degRevLexLT (exp2 D j₁) (exp2 D j₂) ↔ j₂ < j₁ := by
  have hd₁ : (exp2 D j₁).degree = D := exp2_degree D j₁ h₁
  have hd₂ : (exp2 D j₂).degree = D := exp2_degree D j₂ h₂
  constructor
  · rintro (hlt | ⟨_, i, hi, hj⟩)
    · rw [hd₁, hd₂] at hlt
      exact absurd hlt (Nat.lt_irrefl D)
    · fin_cases i
      · have h1 : exp2 D j₁ 1 = exp2 D j₂ 1 := hj 1 (by decide)
        rw [exp2_apply_one, exp2_apply_one] at h1
        simp only [Fin.zero_eta, Fin.isValue, exp2_apply_zero, h1] at hi
        exact absurd hi (Nat.lt_irrefl _)
      · simpa [exp2_apply_one] using hi
  · intro hlt
    refine Or.inr ⟨by rw [hd₁, hd₂], 1, ?_, ?_⟩
    · simpa [exp2_apply_one] using hlt
    · intro j hj
      fin_cases j <;> simp at hj

lemma deg_le_add_exp {D₀ : ℕ} (a : Exponent 2) (ha : D₀ ≤ a.degree) :
    ∃ b : Exponent 2, b.degree = D₀ ∧ b ≤ a := by
  have hdeg : a.degree = a 0 + a 1 := exponent2_degree_eq a
  let j := min (a 1) D₀
  refine ⟨exp2 D₀ j, exp2_degree D₀ j (min_le_right _ _), ?_⟩
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, exp2_apply_zero]
    omega
  · simp only [Fin.mk_one, Fin.isValue, exp2_apply_one]
    exact min_le_left _ _

/-- Homogeneous component of a product with a homogeneous factor. -/
lemma homogeneousComponent_mul_of_isHomogeneous {K : Type} [Field K] {n k d : ℕ}
    (q f : MvPolynomial (Fin n) K) (hf : f.IsHomogeneous d) :
    MvPolynomial.homogeneousComponent k (q * f) =
      if d ≤ k then MvPolynomial.homogeneousComponent (k - d) q * f else 0 := by
  ext e
  rw [MvPolynomial.coeff_homogeneousComponent]
  split_ifs with hdeg hdk hdk
  · rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    refine Finset.sum_congr rfl ?_
    intro p hp
    rw [Finset.mem_antidiagonal] at hp
    by_cases hfp : f.coeff p.2 = 0
    · simp [hfp]
    · have hp2 : p.2.degree = d := by
        rw [Finsupp.degree_apply]
        exact (hf.degree_eq_sum_deg_support (MvPolynomial.mem_support_iff.mpr hfp)).symm
      have hp1 : p.1.degree = k - d := by
        have hsum : p.1.degree + p.2.degree = k := by
          rw [← map_add, hp, hdeg]
        omega
      rw [MvPolynomial.coeff_homogeneousComponent, if_pos hp1]
  · rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero ?_
    intro p hp
    rw [Finset.mem_antidiagonal] at hp
    by_cases hfp : f.coeff p.2 = 0
    · simp [hfp]
    · exfalso
      have hp2 : p.2.degree = d := by
        rw [Finsupp.degree_apply]
        exact (hf.degree_eq_sum_deg_support (MvPolynomial.mem_support_iff.mpr hfp)).symm
      have hsum : p.1.degree + p.2.degree = k := by
        rw [← map_add, hp, hdeg]
      omega
  · rw [MvPolynomial.coeff_mul]
    symm
    refine Finset.sum_eq_zero ?_
    intro p hp
    rw [Finset.mem_antidiagonal] at hp
    by_cases hfp : f.coeff p.2 = 0
    · simp [hfp]
    · have hp2 : p.2.degree = d := by
        rw [Finsupp.degree_apply]
        exact (hf.degree_eq_sum_deg_support (MvPolynomial.mem_support_iff.mpr hfp)).symm
      have hp1 : p.1.degree ≠ k - d := by
        intro h1
        apply hdeg
        rw [← hp, map_add, h1, hp2]
        omega
      rw [MvPolynomial.coeff_homogeneousComponent, if_neg hp1, zero_mul]
  · rw [MvPolynomial.coeff_zero]

/-- Any homogeneous polynomial in 2 variables of degree `E` expands in the `exp2 E t` basis. -/
lemma homogeneous2_eq_sum {K : Type} [Field K] {E : ℕ}
    (p : MvPolynomial (Fin 2) K) (hp : p.IsHomogeneous E) :
    p = ∑ t : Fin (E + 1), p.coeff (exp2 E t.val) • MvPolynomial.monomial (exp2 E t.val) 1 := by
  ext e
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_monomial, mul_ite,
    mul_one, mul_zero]
  by_cases hdeg : e.degree = E
  · have he1 : e 1 < E + 1 := by
      have := exponent2_degree_eq e
      omega
    have he_eq : e = exp2 E (e 1) := by
      simpa [hdeg] using exponent2_eq_exp2 e
    rw [Finset.sum_eq_single (⟨e 1, he1⟩ : Fin (E + 1))]
    · rw [if_pos he_eq.symm, ← he_eq]
    · intro t _ ht
      rw [if_neg]
      intro heq
      apply ht
      ext
      exact exp2_inj (heq.trans he_eq)
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  · have hp0 : p.coeff e = 0 := by
      by_contra hne
      apply hdeg
      rw [Finsupp.degree_apply]
      exact (hp.degree_eq_sum_deg_support (MvPolynomial.mem_support_iff.mpr hne)).symm
    rw [hp0]
    symm
    refine Finset.sum_eq_zero ?_
    intro t _
    rw [if_neg]
    intro heq
    apply hdeg
    rw [← heq]
    exact exp2_degree E t.val (Nat.lt_succ_iff.mp t.isLt)

/-- Total number of degree-`D` Macaulay rows for degree tuple `d`. -/
def rowCount {s : ℕ} (d : Fin s → ℕ) (D : ℕ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin s => d i ≤ D), (D - d i + 1)

/-- Target rank in degree `D`: `min (D + 1) (rowCount d D)`. -/
def targetRank {s : ℕ} (d : Fin s → ℕ) (D : ℕ) : ℕ :=
  min (D + 1) (rowCount d D)

/-- Prefix sum of Macaulay row counts before index `m`. -/
def prefixRowCount {s : ℕ} (d : Fin s → ℕ) (D m : ℕ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin s => i.val < m ∧ d i ≤ D), (D - d i + 1)

lemma prefixRowCount_zero {s : ℕ} (d : Fin s → ℕ) (D : ℕ) :
    prefixRowCount d D 0 = 0 := by
  simp [prefixRowCount]

lemma prefixRowCount_self {s : ℕ} (d : Fin s → ℕ) (D : ℕ) :
    prefixRowCount d D s = rowCount d D := by
  unfold prefixRowCount rowCount
  congr 1
  ext i
  simp

lemma prefixRowCount_succ {s : ℕ} (d : Fin s → ℕ) (D : ℕ) {m : ℕ} (hm : m < s) :
    prefixRowCount d D (m + 1) =
      prefixRowCount d D m + if d ⟨m, hm⟩ ≤ D then D - d ⟨m, hm⟩ + 1 else 0 := by
  unfold prefixRowCount
  let i₀ : Fin s := ⟨m, hm⟩
  by_cases hdm : d i₀ ≤ D
  · rw [if_pos hdm]
    have hset :
        Finset.univ.filter (fun i : Fin s => i.val < m + 1 ∧ d i ≤ D) =
          insert i₀ (Finset.univ.filter (fun i : Fin s => i.val < m ∧ d i ≤ D)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, i₀]
      constructor
      · rintro ⟨hlt, hdi⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
        · exact Or.inr ⟨hlt', hdi⟩
        · exact Or.inl heq
      · rintro (heq | ⟨hlt, hdi⟩)
        · have hi0 : i = i₀ := Fin.ext heq
          subst hi0
          exact ⟨Nat.lt_succ_self m, hdm⟩
        · exact ⟨Nat.lt_succ_of_lt hlt, hdi⟩
    have hnotmem :
        i₀ ∉ Finset.univ.filter (fun i : Fin s => i.val < m ∧ d i ≤ D) := by
      simp [i₀]
    rw [hset, Finset.sum_insert hnotmem, add_comm]
  · rw [if_neg hdm, add_zero]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hlt, hdi⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
      · exact ⟨hlt', hdi⟩
      · exfalso
        have hi0 : i = i₀ := Fin.ext heq
        subst hi0
        exact hdm hdi
    · rintro ⟨hlt, hdi⟩
      exact ⟨Nat.lt_succ_of_lt hlt, hdi⟩

/-- Greedy exponent shift `c(i) ≤ d(i)` for degree `D`. -/
def greedyShift {s : ℕ} (d : Fin s → ℕ) (D : ℕ) (i : Fin s) : ℕ :=
  min (d i) (prefixRowCount d D i.val)

lemma greedyShift_le {s : ℕ} (d : Fin s → ℕ) (D : ℕ) (i : Fin s) :
    greedyShift d D i ≤ d i :=
  min_le_left _ _

/-- The intervals `[c(i), c(i) + D - d(i)]` for `i < m, d(i) ≤ D` cover `0, ..., min(D+1, S(m))-1`. -/
lemma greedy_cover_prefix {s : ℕ} (d : Fin s → ℕ) (D : ℕ) :
    ∀ m ≤ s, ∀ j < min (D + 1) (prefixRowCount d D m),
      ∃ i : Fin s, i.val < m ∧ d i ≤ D ∧
        ∃ t : ℕ, t ≤ D - d i ∧ greedyShift d D i + t = j := by
  intro m
  induction m with
  | zero =>
    intro _ j hj
    rw [prefixRowCount_zero, Nat.min_zero] at hj
    exact absurd hj (Nat.not_lt_zero j)
  | succ m ih =>
    intro hms j hj
    have hm : m < s := Nat.lt_of_succ_le hms
    let i₀ : Fin s := ⟨m, hm⟩
    have hjD : j < D + 1 := lt_of_lt_of_le hj (min_le_left _ _)
    have hjS : j < prefixRowCount d D (m + 1) := lt_of_lt_of_le hj (min_le_right _ _)
    rw [prefixRowCount_succ d D hm] at hjS
    change j < prefixRowCount d D m + if d i₀ ≤ D then D - d i₀ + 1 else 0 at hjS
    by_cases hdm : d i₀ ≤ D
    · rw [if_pos hdm] at hjS
      by_cases hjprev : j < prefixRowCount d D m
      · obtain ⟨i, him, hdi, t, ht, hsum⟩ := ih (Nat.le_of_lt hm) j (lt_min hjD hjprev)
        exact ⟨i, Nat.lt_succ_of_lt him, hdi, t, ht, hsum⟩
      · have hc_le_S : greedyShift d D i₀ ≤ prefixRowCount d D m := min_le_right _ _
        have hc_le_j : greedyShift d D i₀ ≤ j := le_trans hc_le_S (Nat.le_of_not_lt hjprev)
        refine ⟨i₀, Nat.lt_succ_self m, hdm, j - greedyShift d D i₀, ?_, Nat.add_sub_of_le hc_le_j⟩
        unfold greedyShift
        change j - min (d i₀) (prefixRowCount d D m) ≤ D - d i₀
        rcases le_total (d i₀) (prefixRowCount d D m) with hle | hle
        · rw [min_eq_left hle]
          omega
        · rw [min_eq_right hle]
          omega
    · rw [if_neg hdm, add_zero] at hjS
      obtain ⟨i, him, hdi, t, ht, hsum⟩ := ih (Nat.le_of_lt hm) j (lt_min hjD hjS)
      exact ⟨i, Nat.lt_succ_of_lt him, hdi, t, ht, hsum⟩

lemma greedy_cover {s : ℕ} (d : Fin s → ℕ) (D : ℕ) (j : Fin (targetRank d D)) :
    ∃ i : Fin s, d i ≤ D ∧ ∃ t : ℕ, t ≤ D - d i ∧ greedyShift d D i + t = j.val := by
  have hj : j.val < min (D + 1) (prefixRowCount d D s) := by
    rw [prefixRowCount_self]
    exact j.isLt
  obtain ⟨i, _, hdi, t, ht, hsum⟩ := greedy_cover_prefix d D s le_rfl j.val hj
  exact ⟨i, hdi, t, ht, hsum⟩

/-- Index type for all degree-`D` Macaulay generators `(i, t)` with `d i ≤ D` and `t ≤ D - d i`. -/
abbrev MacIdx {s : ℕ} (d : Fin s → ℕ) (D : ℕ) :=
  Σ i : {i : Fin s // d i ≤ D}, Fin (D - d i.val + 1)

lemma card_MacIdx {s : ℕ} (d : Fin s → ℕ) (D : ℕ) :
    Fintype.card (MacIdx d D) = rowCount d D := by
  rw [Fintype.card_sigma]
  unfold rowCount
  simp only [Fintype.card_fin]
  symm
  exact Finset.sum_subtype (Finset.univ.filter (fun i : Fin s => d i ≤ D))
    (p := fun i : Fin s => d i ≤ D) (fun i => by simp) (fun i => D - d i + 1)

/-- Symbolic `r_D × r_D` submatrix of the degree-`D` Macaulay matrix. -/
noncomputable def macMatrix (K : Type) [Field K] {s : ℕ} (d : Fin s → ℕ) (D : ℕ)
    (iOf : Fin (targetRank d D) → Fin s) (tOf : Fin (targetRank d D) → ℕ) :
    Matrix (Fin (targetRank d D)) (Fin (targetRank d D))
      (MvPolynomial (Parameter 2 s d) K) :=
  Matrix.of fun j k =>
    if h : tOf j ≤ k.val ∧ k.val ≤ tOf j + d (iOf j) then
      MvPolynomial.X ⟨iOf j, ⟨exp2 (d (iOf j)) (k.val - tOf j),
        exp2_degree _ _ (by omega)⟩⟩
    else 0

/-- Monomial specialization for degree `D`: sets `f_i = x₀^(d i - c i) * x₁^(c i)`. -/
noncomputable def monomialSpec (K : Type) [Field K] {s : ℕ} (d : Fin s → ℕ) (D : ℕ) :
    Parameter 2 s d → K :=
  fun z => if z.2.val = exp2 (d z.1) (greedyShift d D z.1) then 1 else 0

lemma eval_macMatrix_monomialSpec (K : Type) [Field K] {s : ℕ} (d : Fin s → ℕ) (D : ℕ)
    (iOf : Fin (targetRank d D) → Fin s) (tOf : Fin (targetRank d D) → ℕ)
    (hcover : ∀ j, greedyShift d D (iOf j) + tOf j = j.val) :
    (MvPolynomial.eval (monomialSpec K d D)).mapMatrix (macMatrix K d D iOf tOf) = 1 := by
  ext j k
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, macMatrix, Matrix.of_apply,
    Matrix.one_apply]
  split_ifs with h hjk hjk
  · rw [MvPolynomial.eval_X]
    unfold monomialSpec
    have hsub : k.val - tOf j = greedyShift d D (iOf j) := by
      have hj := hcover j
      subst hjk
      omega
    simp [hsub]
  · rw [MvPolynomial.eval_X]
    unfold monomialSpec
    dsimp only
    rw [if_neg]
    intro heq
    have h1 := exp2_inj heq
    have hj := hcover j
    apply hjk
    ext
    omega
  · exfalso
    have hj := hcover j
    have hc := greedyShift_le d D (iOf j)
    subst hjk
    exact h ⟨by omega, by omega⟩
  · rw [map_zero]

lemma eval_macMatrix_eq_coeff (K : Type) [Field K] {s : ℕ} (d : Fin s → ℕ) (D : ℕ)
    (iOf : Fin (targetRank d D) → Fin s) (tOf : Fin (targetRank d D) → ℕ)
    (hi : ∀ j, d (iOf j) ≤ D) (ht : ∀ j, tOf j ≤ D - d (iOf j))
    (a : Parameter 2 s d → K) (f : Fin s → MvPolynomial (Fin 2) K)
    (hf_coeff : ∀ z : Parameter 2 s d, (f z.1).coeff z.2.val = a z)
    (j k : Fin (targetRank d D)) :
    ((MvPolynomial.eval a).mapMatrix (macMatrix K d D iOf tOf)) j k =
      (MvPolynomial.monomial (exp2 (D - d (iOf j)) (tOf j)) (1 : K) * f (iOf j)).coeff
        (exp2 D k.val) := by
  have hk_le : k.val ≤ D := by
    have hlt : k.val < D + 1 := lt_of_lt_of_le k.isLt (min_le_left _ _)
    omega
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, macMatrix, Matrix.of_apply,
    MvPolynomial.coeff_monomial_mul']
  have hle_iff :
      exp2 (D - d (iOf j)) (tOf j) ≤ exp2 D k.val ↔
        tOf j ≤ k.val ∧ k.val ≤ tOf j + d (iOf j) := by
    have h := exp2_le_iff (ht j) hk_le (Nat.sub_le D (d (iOf j)))
    have hsub : D - (D - d (iOf j)) = d (iOf j) := Nat.sub_sub_self (hi j)
    rwa [hsub] at h
  split_ifs with h1 h2 h2
  · rw [MvPolynomial.eval_X, one_mul,
      exp2_sub_exp2 (hi j) (ht j) hk_le h1.1 h1.2]
    exact (hf_coeff ⟨iOf j, ⟨exp2 (d (iOf j)) (k.val - tOf j),
      exp2_degree _ _ (by omega)⟩⟩).symm
  · exact absurd (hle_iff.mpr h1) h2
  · exact absurd (hle_iff.mp h2) h1
  · rw [map_zero]

/-- For a fixed degree `D`, construct a nonzero polynomial `P_D` whose nonvanishing forces
`initialExponents` in degree `D` to equal `{exp2 D j | j < targetRank d D}`. -/
lemma degree_witness (K : Type) [Field K] {s : ℕ} (d : Fin s → ℕ) (D : ℕ) :
    ∃ P : MvPolynomial (Parameter 2 s d) K, P ≠ 0 ∧
      ∀ (a : Parameter 2 s d → K) (f : Fin s → MvPolynomial (Fin 2) K),
        MvPolynomial.eval a P ≠ 0 →
        (∀ i, (f i).IsHomogeneous (d i)) →
        (∀ z : Parameter 2 s d, (f z.1).coeff z.2.val = a z) →
        (∀ j : ℕ, j < targetRank d D →
          exp2 D j ∈ initialExponents (Ideal.span (Set.range f))) ∧
        (∀ e : Exponent 2, e.degree = D →
          e ∈ initialExponents (Ideal.span (Set.range f)) → e 1 < targetRank d D) := by
  classical
  let iOf : Fin (targetRank d D) → Fin s := fun j => (greedy_cover d D j).choose
  have hiOf : ∀ j, d (iOf j) ≤ D := fun j => (greedy_cover d D j).choose_spec.1
  let tOf : Fin (targetRank d D) → ℕ := fun j => (greedy_cover d D j).choose_spec.2.choose
  have htOf : ∀ j, tOf j ≤ D - d (iOf j) :=
    fun j => (greedy_cover d D j).choose_spec.2.choose_spec.1
  have hcover : ∀ j, greedyShift d D (iOf j) + tOf j = j.val :=
    fun j => (greedy_cover d D j).choose_spec.2.choose_spec.2
  let M := macMatrix K d D iOf tOf
  refine ⟨M.det, ?_, ?_⟩
  · intro hzero
    have heval : MvPolynomial.eval (monomialSpec K d D) M.det = 1 := by
      rw [RingHom.map_det, eval_macMatrix_monomialSpec K d D iOf tOf hcover, Matrix.det_one]
    rw [hzero, map_zero] at heval
    exact zero_ne_one heval
  · intro a f hP hf_hom hf_coeff
    let A : Matrix (Fin (targetRank d D)) (Fin (targetRank d D)) K :=
      (MvPolynomial.eval a).mapMatrix M
    have hAdet : A.det ≠ 0 := by
      rwa [← RingHom.map_det]
    have hAunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hAdet
    let g : Fin (targetRank d D) → MvPolynomial (Fin 2) K :=
      fun l => MvPolynomial.monomial (exp2 (D - d (iOf l)) (tOf l)) (1 : K) * f (iOf l)
    have hA_entry : ∀ l k : Fin (targetRank d D),
        A l k = (g l).coeff (exp2 D k.val) :=
      fun l k => eval_macMatrix_eq_coeff K d D iOf tOf hiOf htOf a f hf_coeff l k
    have hg_mem : ∀ l, g l ∈ Ideal.span (Set.range f) := by
      intro l
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨iOf l, rfl⟩)
    have hg_hom : ∀ l, (g l).IsHomogeneous D := by
      intro l
      have hmon : (MvPolynomial.monomial (exp2 (D - d (iOf l)) (tOf l)) (1 : K)).IsHomogeneous
          (D - d (iOf l)) :=
        MvPolynomial.isHomogeneous_monomial (1 : K) (exp2_degree _ _ (htOf l))
      have hmul := hmon.mul (hf_hom (iOf l))
      rwa [Nat.sub_add_cancel (hiOf l)] at hmul
    constructor
    · -- Part 1: every `exp2 D j` with `j < targetRank d D` is in `initialExponents`
      intro j hj
      let j₀ : Fin (targetRank d D) := ⟨j, hj⟩
      let h : MvPolynomial (Fin 2) K := ∑ l : Fin (targetRank d D), A⁻¹ j₀ l • g l
      have hh_mem : h ∈ Ideal.span (Set.range f) :=
        Ideal.sum_mem _ (fun l _ => by
          rw [← MvPolynomial.C_mul']
          exact Ideal.mul_mem_left _ _ (hg_mem l))
      have hh_hom : h.IsHomogeneous D := by
        refine MvPolynomial.IsHomogeneous.sum _ _ _ ?_
        intro l _ u hu
        apply hg_hom l
        rw [MvPolynomial.coeff_smul, smul_eq_mul] at hu
        exact right_ne_zero_of_mul hu
      have hh_coeff : ∀ k : Fin (targetRank d D),
          h.coeff (exp2 D k.val) = if j₀ = k then 1 else 0 := by
        intro k
        rw [MvPolynomial.coeff_sum]
        have hsum :
            ∑ l : Fin (targetRank d D), (A⁻¹ j₀ l • g l).coeff (exp2 D k.val) =
              (A⁻¹ * A) j₀ k := by
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl ?_
          intro l _
          rw [MvPolynomial.coeff_smul, smul_eq_mul, hA_entry l k]
        rw [hsum, Matrix.nonsing_inv_mul A hAunit, Matrix.one_apply]
      have hj_supp : exp2 D j ∈ h.support := by
        rw [MvPolynomial.mem_support_iff]
        have := hh_coeff j₀
        simp only [j₀, ↓reduceIte] at this
        rw [this]
        exact one_ne_zero
      refine ⟨h, hh_mem, exp2 D j, hj_supp, ?_, le_rfl⟩
      intro c hc
      have hc_deg : c.degree = D := by
        rw [Finsupp.degree_apply]
        exact (hh_hom.degree_eq_sum_deg_support hc).symm
      have hc_le : c 1 ≤ D := by
        have := exponent2_degree_eq c
        omega
      have hj_le : j ≤ D := by
        have : j < D + 1 := lt_of_lt_of_le hj (min_le_left _ _)
        omega
      have hc_eq : c = exp2 D (c 1) := by
        simpa [hc_deg] using exponent2_eq_exp2 c
      rcases lt_trichotomy (c 1) j with hlt | heq | hgt
      · exfalso
        have hk : c 1 < targetRank d D := lt_trans hlt hj
        have hzero := hh_coeff ⟨c 1, hk⟩
        have hne : j₀ ≠ ⟨c 1, hk⟩ := fun h' => ne_of_gt hlt (congrArg Fin.val h')
        rw [if_neg hne] at hzero
        rw [← hc_eq] at hzero
        exact MvPolynomial.mem_support_iff.mp hc hzero
      · exact Or.inl (by rw [hc_eq, heq])
      · rw [hc_eq]
        exact Or.inr ((degRevLexLT_exp2_iff hc_le hj_le).mpr hgt)
    · -- Part 2: every degree-`D` initial exponent has `e 1 < targetRank d D`
      intro e he_deg he_mem
      by_contra hnotlt
      have hge : targetRank d D ≤ e 1 := Nat.le_of_not_lt hnotlt
      have he1_le : e 1 ≤ D := by
        have := exponent2_degree_eq e
        omega
      rcases le_total (D + 1) (rowCount d D) with hfull | hsmall
      · have hr : targetRank d D = D + 1 := min_eq_left hfull
        omega
      · have hr : targetRank d D = rowCount d D := min_eq_right hsmall
        obtain ⟨poly, hpolyI, b, hb_supp, hb_max, hbe⟩ := he_mem
        let k := b.degree
        have hkb : k ≤ D := by
          have hb0 := hbe 0
          have hb1 := hbe 1
          have hbd := exponent2_degree_eq b
          have hed := exponent2_degree_eq e
          omega
        rw [Ideal.mem_span_range_iff_exists_fun] at hpolyI
        obtain ⟨q, hq_sum⟩ := hpolyI
        let poly_k := MvPolynomial.homogeneousComponent k poly
        let m_exp := e - b
        have hm_add : m_exp + b = e := tsub_add_cancel_of_le hbe
        have hm_deg : m_exp.degree = D - k := by
          have hadd : m_exp.degree + b.degree = D := by
            rw [← map_add, hm_add, he_deg]
          omega
        let h : MvPolynomial (Fin 2) K := MvPolynomial.monomial m_exp 1 * poly_k
        have he_coeff_ne : h.coeff e ≠ 0 := by
          rw [← hm_add, MvPolynomial.coeff_monomial_mul, one_mul]
          rw [MvPolynomial.coeff_homogeneousComponent, if_pos rfl]
          exact MvPolynomial.mem_support_iff.mp hb_supp
        have hh_zero_prefix : ∀ j : Fin (targetRank d D), h.coeff (exp2 D j.val) = 0 := by
          intro j
          by_contra hne
          rw [MvPolynomial.coeff_monomial_mul'] at hne
          split_ifs at hne with hle
          · rw [one_mul, MvPolynomial.coeff_homogeneousComponent] at hne
            split_ifs at hne with hdeg_sub
            · have hsub_supp : exp2 D j.val - m_exp ∈ poly.support :=
                MvPolynomial.mem_support_iff.mpr hne
              have hle_b := hb_max (exp2 D j.val - m_exp) hsub_supp
              have hj_le_D : j.val ≤ D := by
                have : j.val < D + 1 := lt_of_lt_of_le j.isLt (min_le_left _ _)
                omega
              have he_eq : e = exp2 D (e 1) := by
                simpa [he_deg] using exponent2_eq_exp2 e
              have hlt_je : degRevLexLT e (exp2 D j.val) := by
                rw [he_eq]
                exact (degRevLexLT_exp2_iff he1_le hj_le_D).mpr (lt_of_lt_of_le j.isLt hge)
              have hadd_sub : (exp2 D j.val - m_exp) + m_exp = exp2 D j.val :=
                tsub_add_cancel_of_le hle
              rcases hle_b with heq | hlt
              · have he_eq_j : exp2 D j.val = e := by
                  rw [← hadd_sub, heq, add_comm, hm_add]
                rw [he_eq_j] at hlt_je
                exact OMA.R_arxiv_2501_17383_R2.degRevLexLT_irrefl e hlt_je
              · have hlt2 := OMA.R_arxiv_2501_17383_R2.degRevLexLT_add_right m_exp hlt
                rw [hadd_sub, add_comm b m_exp, hm_add] at hlt2
                exact OMA.R_arxiv_2501_17383_R2.degRevLexLT_irrefl e
                  (OMA.R_arxiv_2501_17383_R2.degRevLexLT_trans hlt_je hlt2)
            · exact hne rfl
          · exact hne rfl
        -- Express `h` as a `K`-linear combination of all degree-`D` Macaulay generators
        have hpoly_k_eq :
            poly_k = ∑ i : Fin s,
              if d i ≤ k then MvPolynomial.homogeneousComponent (k - d i) (q i) * f i else 0 := by
          show MvPolynomial.homogeneousComponent k poly = _
          rw [← hq_sum, map_sum]
          refine Finset.sum_congr rfl ?_
          intro i _
          exact homogeneousComponent_mul_of_isHomogeneous (q i) (f i) (hf_hom i)
        let pOf : Fin s → MvPolynomial (Fin 2) K := fun i =>
          if d i ≤ k then
            MvPolynomial.monomial m_exp 1 * MvPolynomial.homogeneousComponent (k - d i) (q i)
          else 0
        have hpOf_hom : ∀ i : Fin s, d i ≤ D → (pOf i).IsHomogeneous (D - d i) := by
          intro i _
          dsimp only [pOf]
          split_ifs with hdik
          · have hmon : (MvPolynomial.monomial m_exp (1 : K)).IsHomogeneous (D - k) :=
              MvPolynomial.isHomogeneous_monomial (1 : K) hm_deg
            have hcomp :
                (MvPolynomial.homogeneousComponent (k - d i) (q i)).IsHomogeneous (k - d i) :=
              MvPolynomial.homogeneousComponent_isHomogeneous (k - d i) (q i)
            have hmul := hmon.mul hcomp
            have hdeg_eq : (D - k) + (k - d i) = D - d i := by omega
            rwa [hdeg_eq] at hmul
          · exact MvPolynomial.isHomogeneous_zero _ _ _
        have hh_eq_sigma :
            h = ∑ x : MacIdx d D,
              (pOf x.1.val).coeff (exp2 (D - d x.1.val) x.2.val) •
                (MvPolynomial.monomial (exp2 (D - d x.1.val) x.2.val) (1 : K) * f x.1.val) := by
          calc
            h = MvPolynomial.monomial m_exp 1 *
                  ∑ i : Fin s,
                    (if d i ≤ k then MvPolynomial.homogeneousComponent (k - d i) (q i) * f i else 0) := by
                  show MvPolynomial.monomial m_exp 1 * poly_k = _
                  rw [hpoly_k_eq]
            _ = ∑ i : Fin s, pOf i * f i := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl ?_
                  intro i _
                  dsimp only [pOf]
                  split_ifs
                  · rw [mul_assoc]
                  · simp
            _ = ∑ i ∈ Finset.univ.filter (fun i : Fin s => d i ≤ D), pOf i * f i := by
                  symm
                  refine Finset.sum_subset (Finset.filter_subset _ _) ?_
                  intro i _ hi_not
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi_not
                  have hnotk : ¬ d i ≤ k := fun hk' => hi_not (le_trans hk' hkb)
                  simp [pOf, hnotk]
            _ = ∑ i : {i : Fin s // d i ≤ D}, pOf i.val * f i.val := by
                  exact Finset.sum_subtype (Finset.univ.filter (fun i : Fin s => d i ≤ D))
                    (p := fun i : Fin s => d i ≤ D) (fun i => by simp) (fun i => pOf i * f i)
            _ = ∑ i : {i : Fin s // d i ≤ D},
                  ∑ t : Fin (D - d i.val + 1),
                    (pOf i.val).coeff (exp2 (D - d i.val) t.val) •
                      (MvPolynomial.monomial (exp2 (D - d i.val) t.val) (1 : K) * f i.val) := by
                  refine Finset.sum_congr rfl ?_
                  intro i _
                  conv_lhs => rw [homogeneous2_eq_sum (pOf i.val) (hpOf_hom i.val i.property)]
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl ?_
                  intro t _
                  rw [smul_mul_assoc]
            _ = ∑ x : MacIdx d D,
                  (pOf x.1.val).coeff (exp2 (D - d x.1.val) x.2.val) •
                    (MvPolynomial.monomial (exp2 (D - d x.1.val) x.2.val) (1 : K) * f x.1.val) := by
                  rw [Fintype.sum_sigma]
        -- Bijection `φ : Fin (targetRank d D) ≃ MacIdx d D`
        let φ : Fin (targetRank d D) → MacIdx d D :=
          fun l => ⟨⟨iOf l, hiOf l⟩, ⟨tOf l, Nat.lt_succ_of_le (htOf l)⟩⟩
        have hφ_inj : Function.Injective φ := by
          intro l₁ l₂ hφ
          have hi_eq : iOf l₁ = iOf l₂ := congrArg (fun x : MacIdx d D => x.1.val) hφ
          have ht_eq : tOf l₁ = tOf l₂ := by
            have h2 := congrArg (fun x : MacIdx d D => x.2.val) hφ
            simpa [φ] using h2
          ext
          rw [← hcover l₁, ← hcover l₂, hi_eq, ht_eq]
        have hcard : Fintype.card (Fin (targetRank d D)) = Fintype.card (MacIdx d D) := by
          rw [Fintype.card_fin, card_MacIdx, hr]
        have hφ_bij : Function.Bijective φ :=
          (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, hcard⟩
        let eφ : Fin (targetRank d D) ≃ MacIdx d D := Equiv.ofBijective φ hφ_bij
        let cVec : Fin (targetRank d D) → K :=
          fun l => (pOf (iOf l)).coeff (exp2 (D - d (iOf l)) (tOf l))
        have hh_eq_g : h = ∑ l : Fin (targetRank d D), cVec l • g l := by
          rw [hh_eq_sigma, ← Equiv.sum_comp eφ]
          refine Finset.sum_congr rfl ?_
          intro l _
          rfl
        have hcA_zero : ∀ k : Fin (targetRank d D), ∑ l, cVec l * A l k = 0 := by
          intro k
          have hk0 := hh_zero_prefix k
          rw [hh_eq_g, MvPolynomial.coeff_sum] at hk0
          rw [← hk0]
          refine Finset.sum_congr rfl ?_
          intro l _
          rw [MvPolynomial.coeff_smul, smul_eq_mul, hA_entry l k]
        have hc_zero : ∀ j : Fin (targetRank d D), cVec j = 0 := by
          intro j
          calc
            cVec j = ∑ l, cVec l * (1 : Matrix (Fin (targetRank d D)) (Fin (targetRank d D)) K) l j := by
              rw [Finset.sum_eq_single j]
              · simp
              · intro l _ hlj
                simp [hlj]
              · intro hnot
                exact absurd (Finset.mem_univ _) hnot
            _ = ∑ l, cVec l * (A * A⁻¹) l j := by
              rw [Matrix.mul_nonsing_inv A hAunit]
            _ = ∑ l, ∑ k, cVec l * (A l k * A⁻¹ k j) := by
              refine Finset.sum_congr rfl ?_
              intro l _
              rw [Matrix.mul_apply, Finset.mul_sum]
            _ = ∑ k, (∑ l, cVec l * A l k) * A⁻¹ k j := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl ?_
              intro k _
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl ?_
              intro l _
              ring
            _ = 0 := by
              refine Finset.sum_eq_zero ?_
              intro k _
              rw [hcA_zero k, zero_mul]
        have hh_zero : h = 0 := by
          rw [hh_eq_g]
          refine Finset.sum_eq_zero ?_
          intro l _
          rw [hc_zero l, zero_smul]
        rw [hh_zero, MvPolynomial.coeff_zero] at he_coeff_ne
        exact he_coeff_ne rfl

end OMA.P_arxiv_2501_17383_R2_H1

theorem OMA.solution : OMA.R_arxiv_2501_17383_R2.H1 := by
  intro K _ _ s hs d hd_pos _
  open OMA.S_arxiv_2501_17383 OMA.P_arxiv_2501_17383_R2_H1 in
  let i0 : Fin s := ⟨0, by omega⟩
  let i1 : Fin s := ⟨1, by omega⟩
  let D0 : ℕ := d i0 + d i1 - 1
  have hP_ex : ∀ D : ℕ, ∃ P : MvPolynomial (Parameter 2 s d) K, P ≠ 0 ∧
      ∀ (a : Parameter 2 s d → K) (f : Fin s → MvPolynomial (Fin 2) K),
        MvPolynomial.eval a P ≠ 0 →
        (∀ i, (f i).IsHomogeneous (d i)) →
        (∀ z : Parameter 2 s d, (f z.1).coeff z.2.val = a z) →
        (∀ j : ℕ, j < targetRank d D →
          exp2 D j ∈ initialExponents (Ideal.span (Set.range f))) ∧
        (∀ e : Exponent 2, e.degree = D →
          e ∈ initialExponents (Ideal.span (Set.range f)) → e 1 < targetRank d D) :=
    fun D => degree_witness K d D
  choose Pdeg hPdeg_ne hPdeg_spec using hP_ex
  let P : MvPolynomial (Parameter 2 s d) K := ∏ D ∈ Finset.range (D0 + 1), Pdeg D
  refine ⟨P, ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr (fun D _ => hPdeg_ne D)
  · intro a f hP_eval hf_hom hf_coeff
    have hPdeg_eval : ∀ D ≤ D0, MvPolynomial.eval a (Pdeg D) ≠ 0 := by
      intro D hD
      have hprod : ∏ D' ∈ Finset.range (D0 + 1), MvPolynomial.eval a (Pdeg D') ≠ 0 := by
        simpa [P, map_prod] using hP_eval
      exact Finset.prod_ne_zero_iff.mp hprod D (Finset.mem_range.mpr (Nat.lt_succ_of_le hD))
    have hD0_full : targetRank d D0 = D0 + 1 := by
      unfold targetRank
      refine min_eq_left ?_
      unfold rowCount
      have hd0_le : d i0 ≤ D0 := by
        have := hd_pos i1
        omega
      have hd1_le : d i1 ≤ D0 := by
        have := hd_pos i0
        omega
      have hne01 : i0 ≠ i1 := by
        intro h
        have := congrArg Fin.val h
        simp [i0, i1] at this
      have hsub : ({i0, i1} : Finset (Fin s)) ⊆ Finset.univ.filter (fun i : Fin s => d i ≤ D0) := by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hi with rfl | rfl <;> assumption
      have hle := Finset.sum_le_sum_of_subset (f := fun i : Fin s => D0 - d i + 1) hsub
      rw [Finset.sum_pair hne01] at hle
      have := hd_pos i0
      have := hd_pos i1
      omega
    intro u hu _ v huv_deg huv_lt
    let D := u.degree
    have hv_deg : v.degree = D := huv_deg.symm
    by_cases hD : D ≤ D0
    · obtain ⟨h_in, h_bound⟩ := hPdeg_spec D a f (hPdeg_eval D hD) hf_hom hf_coeff
      have hu_lt : u 1 < targetRank d D := h_bound u rfl hu
      have hu1_le : u 1 ≤ D := by
        have := exponent2_degree_eq u
        omega
      have hv1_le : v 1 ≤ D := by
        have := exponent2_degree_eq v
        omega
      have hu_eq : u = exp2 D (u 1) := exponent2_eq_exp2 u
      have hv_eq : v = exp2 D (v 1) := by
        simpa [hv_deg] using exponent2_eq_exp2 v
      rw [hu_eq, hv_eq] at huv_lt
      have hv1_lt_u1 : v 1 < u 1 := (degRevLexLT_exp2_iff hu1_le hv1_le).mp huv_lt
      rw [hv_eq]
      exact h_in (v 1) (lt_trans hv1_lt_u1 hu_lt)
    · have hD0_le : D0 ≤ v.degree := by omega
      obtain ⟨b, hb_deg, hbv⟩ := deg_le_add_exp v hD0_le
      have hb1_lt : b 1 < targetRank d D0 := by
        rw [hD0_full]
        have := exponent2_degree_eq b
        omega
      have hb_eq : b = exp2 D0 (b 1) := by
        simpa [hb_deg] using exponent2_eq_exp2 b
      obtain ⟨h_in0, _⟩ := hPdeg_spec D0 a f (hPdeg_eval D0 le_rfl) hf_hom hf_coeff
      have hb_mem : b ∈ initialExponents (Ideal.span (Set.range f)) := by
        rw [hb_eq]
        exact h_in0 (b 1) hb1_lt
      obtain ⟨g, hgI, c, hc_supp, hc_max, hcb⟩ := hb_mem
      exact ⟨g, hgI, c, hc_supp, hc_max, le_trans hcb hbv⟩
