import OMAStatements.S_mo_300700

open OMA.S_mo_300700
open MeasureTheory Metric Filter Set Topology
open scoped ContDiff Matrix Convolution

namespace OMA.P_mo_300700

/-! Section 1: Basic algebraic and analytic properties of `compoundMatrix` -/

lemma minorIdx_ext {d k : ℕ} {I J : MinorIdx d k} (h : Set.range I.1 = Set.range J.1) : I = J := by
  have hcard : (Finset.univ.image I.1).card = k := by
    rw [Finset.card_image_of_injective _ I.2.injective, Finset.card_fin]
  have heq_finset : Finset.univ.image I.1 = Finset.univ.image J.1 := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact Set.ext_iff.mp h x
  have hI : OrderEmbedding.ofStrictMono I.1 I.2 = (Finset.univ.image I.1).orderEmbOfFin hcard :=
    Finset.orderEmbOfFin_unique' hcard (fun i => by simp)
  have hJ : OrderEmbedding.ofStrictMono J.1 J.2 = (Finset.univ.image I.1).orderEmbOfFin hcard :=
    Finset.orderEmbOfFin_unique' hcard (fun i => by rw [heq_finset]; simp)
  apply Subtype.ext
  funext r
  exact congr_arg (fun f => f r) (hI.trans hJ.symm)

lemma exists_not_mem_range_of_ne {d k : ℕ} {I J : MinorIdx d k} (h : I ≠ J) :
    ∃ r : Fin k, I.1 r ∉ Set.range J.1 := by
  by_contra hall
  push Not at hall
  apply h
  apply minorIdx_ext
  have hsub : Finset.univ.image I.1 ⊆ Finset.univ.image J.1 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
    rcases hall r with ⟨s, hs⟩
    exact Finset.mem_image.mpr ⟨s, Finset.mem_univ s, hs⟩
  have hcardI : (Finset.univ.image I.1).card = k := by
    rw [Finset.card_image_of_injective _ I.2.injective, Finset.card_fin]
  have hcardJ : (Finset.univ.image J.1).card = k := by
    rw [Finset.card_image_of_injective _ J.2.injective, Finset.card_fin]
  have heq : Finset.univ.image I.1 = Finset.univ.image J.1 :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcardI, hcardJ])
  ext x
  simpa using Finset.ext_iff.mp heq x

noncomputable def minorIdxOfFinset {d k : ℕ} (s : Finset (Fin d)) (hs : s.card = k) :
    MinorIdx d k :=
  ⟨s.orderEmbOfFin hs, (s.orderEmbOfFin hs).strictMono⟩

lemma range_minorIdxOfFinset {d k : ℕ} (s : Finset (Fin d)) (hs : s.card = k) :
    Set.range (minorIdxOfFinset s hs).1 = (s : Set (Fin d)) := by
  exact Finset.range_orderEmbOfFin s hs

lemma factor_injective {d k : ℕ} (φ : Fin k → Fin d) (hφ : Function.Injective φ) :
    ∃ (K : MinorIdx d k) (τ : Equiv.Perm (Fin k)), φ = K.1 ∘ τ := by
  let s : Finset (Fin d) := Finset.univ.image φ
  have hs : s.card = k := by
    rw [Finset.card_image_of_injective _ hφ, Finset.card_fin]
  let K : MinorIdx d k := minorIdxOfFinset s hs
  have hrange : ∀ r : Fin k, φ r ∈ Set.range K.1 := by
    intro r
    rw [range_minorIdxOfFinset]
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩)
  choose g hg using hrange
  have hg_inj : Function.Injective g := by
    intro a b hab
    apply hφ
    rw [← hg a, ← hg b, hab]
  let τ : Equiv.Perm (Fin k) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
  refine ⟨K, τ, ?_⟩
  funext r
  exact (hg r).symm

lemma factor_injective_unique {d k : ℕ} {K₁ K₂ : MinorIdx d k} {τ₁ τ₂ : Equiv.Perm (Fin k)}
    (h : K₁.1 ∘ τ₁ = K₂.1 ∘ τ₂) : K₁ = K₂ ∧ τ₁ = τ₂ := by
  have hrange : Set.range K₁.1 = Set.range K₂.1 := by
    ext x
    constructor
    · rintro ⟨r, rfl⟩
      refine ⟨τ₂ (τ₁.symm r), ?_⟩
      have := congr_fun h (τ₁.symm r)
      simpa using this.symm
    · rintro ⟨r, rfl⟩
      refine ⟨τ₁ (τ₂.symm r), ?_⟩
      have := congr_fun h (τ₂.symm r)
      simpa using this
  have hK : K₁ = K₂ := minorIdx_ext hrange
  subst hK
  refine ⟨rfl, ?_⟩
  apply Equiv.ext
  intro r
  exact K₁.2.injective (congr_fun h r)

lemma compoundMatrix_mul {d k : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    compoundMatrix (k := k) (A * B) = compoundMatrix (k := k) A * compoundMatrix (k := k) B := by
  ext I J
  simp only [compoundMatrix, Matrix.mul_apply]
  have hsub : (A * B).submatrix I.1 J.1 = A.submatrix I.1 id * B.submatrix id J.1 := by
    ext r s
    simp [Matrix.mul_apply]
  rw [hsub]
  let P : Matrix (Fin k) (Fin d) ℝ := A.submatrix I.1 id
  let Q : Matrix (Fin d) (Fin k) ℝ := B.submatrix id J.1
  change (P * Q).det = ∑ K : MinorIdx d k, (P.submatrix id K.1).det * (Q.submatrix K.1 id).det
  rw [Matrix.det_apply]
  have hstep1 :
      ∑ σ : Equiv.Perm (Fin k),
        (Equiv.Perm.sign σ : ℝ) * ∏ r : Fin k, (P * Q) (σ r) r =
      ∑ φ : Fin k → Fin d,
        (P.submatrix id φ).det * ∏ r : Fin k, Q (φ r) r := by
    have hexpand : ∀ σ : Equiv.Perm (Fin k),
        (Equiv.Perm.sign σ : ℝ) * ∏ r : Fin k, (P * Q) (σ r) r =
        ∑ φ : Fin k → Fin d,
          (Equiv.Perm.sign σ : ℝ) * (∏ r : Fin k, P (σ r) (φ r)) * (∏ r : Fin k, Q (φ r) r) := by
      intro σ
      simp_rw [Matrix.mul_apply, Fintype.prod_sum, Finset.mul_sum, Finset.prod_mul_distrib,
        mul_assoc]
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun φ _ => ?_
    rw [← Finset.sum_mul, Matrix.det_apply]
    simp [Matrix.submatrix_apply, Units.smul_def, zsmul_eq_mul]
  rw [show (∑ σ : Equiv.Perm (Fin k),
        Equiv.Perm.sign σ • ∏ r : Fin k, (P * Q) (σ r) r) =
      ∑ σ : Equiv.Perm (Fin k),
        (Equiv.Perm.sign σ : ℝ) * ∏ r : Fin k, (P * Q) (σ r) r by
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Units.smul_def, zsmul_eq_mul]]
  rw [hstep1]
  have hzero : ∀ φ : Fin k → Fin d, ¬ Function.Injective φ →
      (P.submatrix id φ).det * ∏ r : Fin k, Q (φ r) r = 0 := by
    intro φ hnot
    have hex : ∃ a b, a ≠ b ∧ φ a = φ b := by
      by_contra h
      push Not at h
      exact hnot fun a b hab => by_contra fun hne => h a b hne hab
    rcases hex with ⟨a, b, hne, hab⟩
    have hdet : (P.submatrix id φ).det = 0 :=
      Matrix.det_zero_of_column_eq hne (fun r => by simp [hab])
    rw [hdet, zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter Function.Injective))
    (fun φ _ hφ => hzero φ (by simpa using hφ))]
  let e : MinorIdx d k × Equiv.Perm (Fin k) → (Fin k → Fin d) := fun p => p.1.1 ∘ p.2
  have he_inj : Function.Injective e := by
    rintro ⟨K₁, τ₁⟩ ⟨K₂, τ₂⟩ h
    rcases factor_injective_unique h with ⟨rfl, rfl⟩
    rfl
  have hbij : Finset.univ.filter Function.Injective = Finset.univ.image e := by
    ext φ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hφ
      rcases factor_injective φ hφ with ⟨K, τ, rfl⟩
      exact ⟨(K, τ), rfl⟩
    · rintro ⟨⟨K, τ⟩, rfl⟩
      exact K.2.injective.comp τ.injective
  rw [hbij, Finset.sum_image (fun a _ b _ h => he_inj h), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun K _ => ?_
  have hperm : ∀ τ : Equiv.Perm (Fin k),
      (P.submatrix id (K.1 ∘ τ)).det = (Equiv.Perm.sign τ : ℝ) * (P.submatrix id K.1).det := by
    intro τ
    have : P.submatrix id (K.1 ∘ τ) = (P.submatrix id K.1).submatrix id τ := by
      ext r s; rfl
    rw [this, Matrix.det_permute']
  simp_rw [e, hperm]
  rw [show (Q.submatrix K.1 id).det =
      ∑ τ : Equiv.Perm (Fin k),
        (Equiv.Perm.sign τ : ℝ) * ∏ r : Fin k, Q (K.1 (τ r)) r by
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun τ _ => ?_
      simp [Units.smul_def, zsmul_eq_mul]]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [Function.comp_apply]
  ring

lemma compoundMatrix_one {d k : ℕ} :
    compoundMatrix (k := k) (1 : Matrix (Fin d) (Fin d) ℝ) = 1 := by
  ext I J
  by_cases h : I = J
  · subst h
    simp only [compoundMatrix, Matrix.one_apply_eq]
    have : (1 : Matrix (Fin d) (Fin d) ℝ).submatrix I.1 I.1 = 1 := by
      ext r s
      simp [Matrix.one_apply, I.2.injective.eq_iff]
    rw [this, Matrix.det_one]
  · simp only [compoundMatrix, Matrix.one_apply_ne h]
    rcases exists_not_mem_range_of_ne h with ⟨r, hr⟩
    apply Matrix.det_eq_zero_of_row_eq_zero r
    intro s
    simp only [Matrix.submatrix_apply, Matrix.one_apply]
    rw [if_neg]
    intro heq
    exact hr ⟨s, heq.symm⟩

lemma compoundMatrix_transpose {d k : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    compoundMatrix (k := k) Aᵀ = (compoundMatrix (k := k) A)ᵀ := by
  ext I J
  simp only [compoundMatrix, Matrix.transpose_apply]
  rw [← Matrix.det_transpose]
  rfl

lemma compoundMatrix_neg {d k : ℕ} (hk : Even k) (A : Matrix (Fin d) (Fin d) ℝ) :
    compoundMatrix (k := k) (-A) = compoundMatrix (k := k) A := by
  ext I J
  simp only [compoundMatrix]
  have : (-A).submatrix I.1 J.1 = -(A.submatrix I.1 J.1) := by ext r s; rfl
  rw [this, Matrix.det_neg, Fintype.card_fin, hk.neg_one_pow, one_mul]

lemma compoundMatrix_diagonal {d k : ℕ} (v : Fin d → ℝ) :
    compoundMatrix (Matrix.diagonal v) =
      Matrix.diagonal (fun I : MinorIdx d k => ∏ r : Fin k, v (I.1 r)) := by
  ext I J
  by_cases h : I = J
  · subst h
    simp only [compoundMatrix, Matrix.diagonal_apply_eq]
    have : (Matrix.diagonal v).submatrix I.1 I.1 = Matrix.diagonal (v ∘ I.1) := by
      ext r s
      simp [Matrix.diagonal_apply, I.2.injective.eq_iff]
    rw [this, Matrix.det_diagonal]
    rfl
  · simp only [compoundMatrix, Matrix.diagonal_apply_ne _ h]
    rcases exists_not_mem_range_of_ne h with ⟨r, hr⟩
    apply Matrix.det_eq_zero_of_row_eq_zero r
    intro s
    simp only [Matrix.submatrix_apply, Matrix.diagonal_apply]
    rw [if_neg]
    intro heq
    exact hr ⟨s, heq.symm⟩

lemma compoundMatrix_inv {d k : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : IsUnit A.det) :
    compoundMatrix (k := k) A⁻¹ = (compoundMatrix (k := k) A)⁻¹ := by
  have h1 : compoundMatrix (k := k) A * compoundMatrix (k := k) A⁻¹ = 1 := by
    rw [← compoundMatrix_mul, Matrix.mul_nonsing_inv A hA, compoundMatrix_one]
  exact (Matrix.inv_eq_right_inv h1).symm

lemma isUnit_det_compoundMatrix {d k : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : IsUnit A.det) :
    IsUnit (compoundMatrix (k := k) A).det := by
  have h1 : compoundMatrix (k := k) A * compoundMatrix (k := k) A⁻¹ = 1 := by
    rw [← compoundMatrix_mul, Matrix.mul_nonsing_inv A hA, compoundMatrix_one]
  have hdet : (compoundMatrix (k := k) A).det * (compoundMatrix (k := k) A⁻¹).det = 1 := by
    rw [← Matrix.det_mul, h1, Matrix.det_one]
  exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet)

/-! Section 2: Kernel of `compoundMatrix` and injectivity of `dΦ_I` -/

lemma exists_minorIdx_mem_not_mem {d k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ d - 1)
    {a b : Fin d} (hab : a ≠ b) :
    ∃ I : MinorIdx d k, a ∈ Set.range I.1 ∧ b ∉ Set.range I.1 := by
  have hcard_er : ((Finset.univ.erase b).erase a).card = d - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩),
      Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_fin]
    omega
  have hk_le : k - 1 ≤ ((Finset.univ.erase b).erase a).card := by omega
  rcases Finset.exists_subset_card_eq hk_le with ⟨t, ht_sub, ht_card⟩
  have ha_not : a ∉ t := fun h => (Finset.mem_erase.mp (ht_sub h)).1 rfl
  have hb_not : b ∉ t := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (ht_sub h)).2).1 rfl
  let s : Finset (Fin d) := insert a t
  have hs_card : s.card = k := by
    rw [Finset.card_insert_of_notMem ha_not, ht_card]
    omega
  refine ⟨minorIdxOfFinset s hs_card, ?_, ?_⟩
  · rw [range_minorIdxOfFinset]
    exact Finset.mem_coe.mpr (Finset.mem_insert_self a t)
  · rw [range_minorIdxOfFinset]
    simp [s, hab.symm, hb_not]

lemma compoundMatrix_eq_one_imp {d k : ℕ} (hk1 : 2 ≤ k) (hk2 : k ≤ d - 1)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : compoundMatrix (k := k) B = 1) :
    B = 1 ∨ B = -1 := by
  have hd : 3 ≤ d := by omega
  have hdiag : ∀ r m : Fin d, r ≠ m → B r m = 0 := by
    intro r m hrm
    rcases exists_minorIdx_mem_not_mem (by omega) hk2 hrm.symm with ⟨I, hmI, hrI⟩
    rcases hmI with ⟨j₀, hj₀⟩
    let rowIdx : Fin (k + 1) → Fin d := Fin.cons r I.1
    let colIdx : Fin (k + 1) → Fin d := Fin.cons m I.1
    let C : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := B.submatrix rowIdx colIdx
    have hC_det : C.det = 0 := by
      apply Matrix.det_zero_of_column_eq (Fin.succ_ne_zero j₀).symm
      intro a
      simp [C, colIdx, hj₀]
    rw [Matrix.det_succ_column_zero] at hC_det
    rw [Fin.sum_univ_succ] at hC_det
    have h0 : (-1 : ℝ) ^ (0 : ℕ) * C 0 0 * (C.submatrix (Fin.succAbove 0) Fin.succ).det = B r m := by
      have hsub : C.submatrix (Fin.succAbove 0) Fin.succ = B.submatrix I.1 I.1 := by
        ext a b
        simp [C, rowIdx, colIdx]
      have hII : (B.submatrix I.1 I.1).det = 1 := by
        have := congr_fun (congr_fun hB I) I
        simpa [compoundMatrix] using this
      simp [C, rowIdx, colIdx, hsub, hII]
    have hrest : ∀ j : Fin k,
        (-1 : ℝ) ^ (j.succ : ℕ) * C j.succ 0 *
          (C.submatrix (Fin.succAbove j.succ) Fin.succ).det = 0 := by
      intro j
      have hsub : C.submatrix (Fin.succAbove j.succ) Fin.succ =
          B.submatrix (rowIdx ∘ Fin.succAbove j.succ) I.1 := by
        ext a b
        simp [C, colIdx]
      rw [hsub]
      let ρ : Fin k → Fin d := rowIdx ∘ Fin.succAbove j.succ
      have hρ_inj : Function.Injective ρ := by
        intro a b hab
        have hrow_inj : Function.Injective rowIdx := by
          intro x y
          refine Fin.cases ?_ ?_ x
          · refine Fin.cases (fun _ => rfl) (fun y' hxy' => (hrI ⟨y', hxy'.symm⟩).elim) y
          · intro x'
            refine Fin.cases (fun hxy' => (hrI ⟨x', hxy'⟩).elim)
              (fun y' hxy' => congr_arg Fin.succ (I.2.injective hxy')) y
        exact Fin.succAbove_right_injective (hrow_inj hab)
      rcases factor_injective ρ hρ_inj with ⟨I', τ, hρ_eq⟩
      have hI'_ne : I' ≠ I := by
        intro heq
        subst heq
        have h0mem : r ∈ Set.range ρ := by
          refine ⟨⟨0, by omega⟩, ?_⟩
          have hlt : (⟨0, by omega⟩ : Fin k).castSucc < j.succ := by
            simp [Fin.lt_def]
          have hsa : j.succ.succAbove ⟨0, by omega⟩ = 0 := by
            rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
            rfl
          simp [ρ, hsa, rowIdx]
        rw [hρ_eq] at h0mem
        rcases h0mem with ⟨t, ht⟩
        exact hrI ⟨τ t, ht⟩
      have hdet0 : (B.submatrix ρ I.1).det = 0 := by
        have : B.submatrix ρ I.1 = (B.submatrix I'.1 I.1).submatrix τ id := by
          ext a b
          simp [hρ_eq]
        rw [this, Matrix.det_permute]
        have hI'I : (B.submatrix I'.1 I.1).det = 0 := by
          have := congr_fun (congr_fun hB I') I
          simpa [compoundMatrix, Matrix.one_apply_ne hI'_ne] using this
        simp [hI'I]
      rw [hdet0, mul_zero]
    simp only [Fin.val_zero, h0, hrest, Finset.sum_const_zero, add_zero] at hC_det
    exact hC_det
  have hB_diag : B = Matrix.diagonal (fun i => B i i) := by
    ext r m
    by_cases h : r = m
    · subst h; simp
    · simp [Matrix.diagonal_apply_ne _ h, hdiag r m h]
  have hprod_one : ∀ I : MinorIdx d k, ∏ r : Fin k, B (I.1 r) (I.1 r) = 1 := by
    intro I
    have := congr_fun (congr_fun hB I) I
    rw [hB_diag, compoundMatrix_diagonal] at this
    simpa using this
  have hconst : ∀ a b : Fin d, B a a = B b b := by
    intro a b
    by_cases hab : a = b
    · subst hab; rfl
    · have hcard_er : ((Finset.univ.erase b).erase a).card = d - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩),
          Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_fin]
        omega
      rcases Finset.exists_subset_card_eq (show k - 1 ≤ ((Finset.univ.erase b).erase a).card by omega) with ⟨t, ht_sub, ht_card⟩
      have ha_not : a ∉ t := fun h => (Finset.mem_erase.mp (ht_sub h)).1 rfl
      have hb_not : b ∉ t := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (ht_sub h)).2).1 rfl
      let Ia : MinorIdx d k := minorIdxOfFinset (insert a t) (by rw [Finset.card_insert_of_notMem ha_not, ht_card]; omega)
      let Ib : MinorIdx d k := minorIdxOfFinset (insert b t) (by rw [Finset.card_insert_of_notMem hb_not, ht_card]; omega)
      have hpa : ∏ x ∈ insert a t, B x x = 1 := by
        have h1 := hprod_one Ia
        rw [← Finset.prod_image (f := fun x => B x x) (g := Ia.1) (fun x _ y _ hxy => Ia.2.injective hxy)] at h1
        have himg : Finset.univ.image Ia.1 = insert a t := by
          ext x
          have := Set.ext_iff.mp (range_minorIdxOfFinset (k := k) (insert a t)
            (by rw [Finset.card_insert_of_notMem ha_not, ht_card]; omega)) x
          simpa [Ia] using this
        rwa [himg] at h1
      have hpb : ∏ x ∈ insert b t, B x x = 1 := by
        have h1 := hprod_one Ib
        rw [← Finset.prod_image (f := fun x => B x x) (g := Ib.1) (fun x _ y _ hxy => Ib.2.injective hxy)] at h1
        have himg : Finset.univ.image Ib.1 = insert b t := by
          ext x
          have := Set.ext_iff.mp (range_minorIdxOfFinset (k := k) (insert b t)
            (by rw [Finset.card_insert_of_notMem hb_not, ht_card]; omega)) x
          simpa [Ib] using this
        rwa [himg] at h1
      rw [Finset.prod_insert ha_not] at hpa
      rw [Finset.prod_insert hb_not] at hpb
      have hpt_ne : ∏ x ∈ t, B x x ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hpa
        exact zero_ne_one hpa
      exact mul_right_cancel₀ hpt_ne (hpa.trans hpb.symm)
  let c : ℝ := B ⟨0, by omega⟩ ⟨0, by omega⟩
  have hB_c : B = Matrix.diagonal (fun _ => c) := by
    rw [hB_diag]
    congr 1
    ext i
    exact hconst i ⟨0, by omega⟩
  have hc_pow : c ^ k = 1 := by
    rcases Finset.exists_subset_card_eq (show k ≤ (Finset.univ : Finset (Fin d)).card by simp; omega)
      with ⟨s, _, hs⟩
    have h1 := hprod_one (minorIdxOfFinset s hs)
    simp_rw [hconst _ ⟨0, by omega⟩] at h1
    simpa [c] using h1
  have hc_pm : c = 1 ∨ c = -1 := by
    have hsq : |c| ^ k = 1 := by
      rw [← abs_pow, hc_pow, abs_one]
    have habs : |c| = 1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : |c| ^ k < 1 ^ k := pow_lt_pow_left₀ hlt (abs_nonneg c) (by omega)
        rw [one_pow, hsq] at h1
        exact lt_irrefl 1 h1
      · have h1 : 1 ^ k < |c| ^ k := pow_lt_pow_left₀ hgt zero_le_one (by omega)
        rw [one_pow, hsq] at h1
        exact lt_irrefl 1 h1
    exact eq_or_eq_neg_of_abs_eq habs
  rcases hc_pm with hc | hc
  · left; rw [hB_c, hc]; ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
  · right; rw [hB_c, hc]; ext i j; by_cases h : i = j <;> simp [h, Matrix.diagonal_apply, Matrix.one_apply]

lemma compoundMatrix_eq_imp {d k : ℕ} (hk1 : 2 ≤ k) (hk2 : k ≤ d - 1)
    {A B : Matrix (Fin d) (Fin d) ℝ} (hA : IsUnit A.det)
    (h : compoundMatrix (k := k) A = compoundMatrix (k := k) B) :
    B = A ∨ B = -A := by
  have h1 : compoundMatrix (k := k) (A⁻¹ * B) = 1 := by
    rw [compoundMatrix_mul, compoundMatrix_inv hA, ← h,
      Matrix.nonsing_inv_mul _ (isUnit_det_compoundMatrix hA)]
  rcases compoundMatrix_eq_one_imp hk1 hk2 h1 with hpos | hneg
  · left
    calc B = A * (A⁻¹ * B) := by rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv A hA, Matrix.one_mul]
      _ = A * 1 := by rw [hpos]
      _ = A := Matrix.mul_one A
  · right
    calc B = A * (A⁻¹ * B) := by rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv A hA, Matrix.one_mul]
      _ = A * (-1) := by rw [hneg]
      _ = -A := by simp

section OperatorNorm2

open scoped Matrix.Norms.Operator

noncomputable def matrixEntryCLM {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (i : m) (j : n) : Matrix m n ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => A i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

lemma contDiff_matrixEntry {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (i : m) (j : n) :
    ContDiff ℝ ∞ (fun A : Matrix m n ℝ => A i j) :=
  (matrixEntryCLM i j).contDiff

lemma contDiff_compoundMatrix {d k : ℕ} :
    ContDiff ℝ ∞ (compoundMatrix (d := d) (k := k)) := by
  have h_entry : ∀ I J : MinorIdx d k,
      ContDiff ℝ ∞ (fun A : Matrix (Fin d) (Fin d) ℝ => compoundMatrix A I J) := by
    intro I J
    simp only [compoundMatrix, Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    refine ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun r _ => ?_)
    exact contDiff_matrixEntry (I.1 (σ r)) (J.1 r)
  -- Express compoundMatrix as a finite sum of entry functions times basis matrices
  have hsum : (compoundMatrix (d := d) (k := k)) =
      fun A => ∑ I : MinorIdx d k, ∑ J : MinorIdx d k,
        compoundMatrix A I J • Matrix.single I J (1 : ℝ) := by
    ext A I J
    simp [Matrix.sum_apply, Matrix.single, ite_and, Finset.sum_ite_eq']
  rw [hsum]
  exact ContDiff.sum fun I _ => ContDiff.sum fun J _ =>
    (h_entry I J).smul contDiff_const

lemma hasDerivAt_det_one_add_smul_offdiag {d k : ℕ} {a b : Fin d} (hab : a ≠ b)
    (t : Finset (Fin d)) (ha : a ∉ t) (hb : b ∉ t) (ht : t.card = k - 1) (hk : 1 ≤ k)
    (H : Matrix (Fin d) (Fin d) ℝ) :
    let I : MinorIdx d k := minorIdxOfFinset (k := k) (insert a t) (by rw [Finset.card_insert_of_notMem ha, ht]; omega)
    let J : MinorIdx d k := minorIdxOfFinset (k := k) (insert b t) (by rw [Finset.card_insert_of_notMem hb, ht]; omega)
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      HasDerivAt (fun s : ℝ => compoundMatrix (1 + s • H) I J) (ε * H a b) 0 := by
  intro I J
  have hI_range : Set.range I.1 = (insert a t : Set (Fin d)) := by
    simpa [I] using range_minorIdxOfFinset (k := k) (insert a t) (by rw [Finset.card_insert_of_notMem ha, ht]; omega)
  have hJ_range : Set.range J.1 = (insert b t : Set (Fin d)) := by
    simpa [J] using range_minorIdxOfFinset (k := k) (insert b t) (by rw [Finset.card_insert_of_notMem hb, ht]; omega)
  have haI : ∃ ra : Fin k, I.1 ra = a := by
    have : a ∈ Set.range I.1 := by rw [hI_range]; exact Set.mem_insert a _
    exact this
  have hbJ : ∃ rb : Fin k, J.1 rb = b := by
    have : b ∈ Set.range J.1 := by rw [hJ_range]; exact Set.mem_insert b _
    exact this
  rcases haI with ⟨ra, hra⟩
  rcases hbJ with ⟨rb, hrb⟩
  have hb_not_I : b ∉ Set.range I.1 := by
    rw [hI_range]; simp [hab.symm, hb]
  have ha_not_J : a ∉ Set.range J.1 := by
    rw [hJ_range]; simp [hab, ha]
  -- Construct the unique permutation σ₀ sending rb ↦ ra and matching t to t
  have hmatch : ∀ r : Fin k, ∃ s : Fin k,
      (r = rb ∧ s = ra) ∨ (r ≠ rb ∧ I.1 s = J.1 r) := by
    intro r
    by_cases hr : r = rb
    · exact ⟨ra, Or.inl ⟨hr, rfl⟩⟩
    · have hJr : J.1 r ∈ (t : Set (Fin d)) := by
        have hmem : J.1 r ∈ Set.range J.1 := ⟨r, rfl⟩
        rw [hJ_range] at hmem
        rcases hmem with h1 | h2
        · exfalso; exact hr (J.2.injective (h1.trans hrb.symm))
        · exact h2
      have hmemI : J.1 r ∈ Set.range I.1 := by
        rw [hI_range]; exact Set.mem_insert_of_mem a hJr
      rcases hmemI with ⟨s, hs⟩
      exact ⟨s, Or.inr ⟨hr, hs⟩⟩
  choose g hg using hmatch
  have hg_inj : Function.Injective g := by
    intro r₁ r₂ hEq
    rcases hg r₁ with ⟨rfl, hg1⟩ | ⟨hr1, hg1⟩ <;> rcases hg r₂ with ⟨rfl, hg2⟩ | ⟨hr2, hg2⟩
    · rfl
    · exfalso; rw [← hEq, hg1, hra] at hg2; exact ha_not_J ⟨r₂, hg2.symm⟩
    · exfalso; rw [hEq, hg2, hra] at hg1; exact ha_not_J ⟨r₁, hg1.symm⟩
    · exact J.2.injective (hg1.symm.trans (by rw [hEq, hg2]))
  let σ₀ : Equiv.Perm (Fin k) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
  have hσ₀_rb : σ₀ rb = ra := by
    rcases hg rb with ⟨_, h⟩ | ⟨h, _⟩
    · exact h
    · exact (h rfl).elim
  have hσ₀_ne : ∀ r, r ≠ rb → I.1 (σ₀ r) = J.1 r := by
    intro r hr
    rcases hg r with ⟨h, _⟩ | ⟨_, h⟩
    · exact (hr h).elim
    · exact h
  refine ⟨(Equiv.Perm.sign σ₀ : ℝ), ?_, ?_⟩
  · rcases Int.units_eq_one_or (Equiv.Perm.sign σ₀) with h | h <;> simp [h]
  · have hdet_eq : (fun s : ℝ => compoundMatrix (1 + s • H) I J) =
        fun s => ∑ σ : Equiv.Perm (Fin k),
          (Equiv.Perm.sign σ : ℝ) *
            ∏ r : Fin k, ((1 : Matrix (Fin d) (Fin d) ℝ) (I.1 (σ r)) (J.1 r) + s * H (I.1 (σ r)) (J.1 r)) := by
      ext s
      simp [compoundMatrix, Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    rw [hdet_eq]
    have hterm : ∀ σ : Equiv.Perm (Fin k),
        HasDerivAt
          (fun s : ℝ => (Equiv.Perm.sign σ : ℝ) *
            ∏ r : Fin k, ((1 : Matrix (Fin d) (Fin d) ℝ) (I.1 (σ r)) (J.1 r) + s * H (I.1 (σ r)) (J.1 r)))
          (if σ = σ₀ then (Equiv.Perm.sign σ₀ : ℝ) * H a b else 0) 0 := by
      intro σ
      have hprod := HasDerivAt.finsetProd (x := (0 : ℝ)) (u := Finset.univ)
        (f := fun r (s : ℝ) => (1 : Matrix (Fin d) (Fin d) ℝ) (I.1 (σ r)) (J.1 r) + s * H (I.1 (σ r)) (J.1 r))
        (f' := fun r => H (I.1 (σ r)) (J.1 r))
        (fun r _ => by
          have h := ((hasDerivAt_id (0 : ℝ)).mul_const (H (I.1 (σ r)) (J.1 r))).const_add
            ((1 : Matrix (Fin d) (Fin d) ℝ) (I.1 (σ r)) (J.1 r))
          rwa [one_mul] at h)
      have hprod_eq : (∏ r : Fin k, fun s : ℝ =>
          (1 : Matrix (Fin d) (Fin d) ℝ) (I.1 (σ r)) (J.1 r) + s * H (I.1 (σ r)) (J.1 r)) =
          fun s => ∏ r : Fin k, ((1 : Matrix (Fin d) (Fin d) ℝ) (I.1 (σ r)) (J.1 r) + s * H (I.1 (σ r)) (J.1 r)) := by
        ext s; simp [Finset.prod_apply]
      rw [hprod_eq] at hprod
      have hmul := hprod.const_mul (Equiv.Perm.sign σ : ℝ)
      have hval : (Equiv.Perm.sign σ : ℝ) *
          ∑ r : Fin k, (∏ j ∈ Finset.univ.erase r,
            ((1 : Matrix (Fin d) (Fin d) ℝ) (I.1 (σ j)) (J.1 j) + (0 : ℝ) * H (I.1 (σ j)) (J.1 j))) •
            H (I.1 (σ r)) (J.1 r) =
          if σ = σ₀ then (Equiv.Perm.sign σ₀ : ℝ) * H a b else 0 := by
        simp only [smul_eq_mul]
        by_cases hσ : σ = σ₀
        · subst hσ
          rw [if_pos rfl]
          congr 1
          rw [Finset.sum_eq_single rb]
          · rw [hσ₀_rb, hra, hrb]
            have hrest_one : ∀ r ∈ Finset.univ.erase rb,
                ((1 : Matrix (Fin d) (Fin d) ℝ) (I.1 (σ₀ r)) (J.1 r) + 0 * H (I.1 (σ₀ r)) (J.1 r)) = 1 := by
              intro r hr
              rw [hσ₀_ne r (Finset.ne_of_mem_erase hr)]
              simp
            rw [Finset.prod_eq_one hrest_one, one_mul]
          · intro r _ hrb_ne
            have hrb_in : rb ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨hrb_ne.symm, Finset.mem_univ _⟩
            have hzero : (1 : Matrix (Fin d) (Fin d) ℝ) (I.1 (σ₀ rb)) (J.1 rb) + 0 * H (I.1 (σ₀ rb)) (J.1 rb) = 0 := by
              rw [hσ₀_rb, hra, hrb, Matrix.one_apply_ne hab, zero_mul, add_zero]
            rw [Finset.prod_eq_zero hrb_in hzero, zero_mul]
          · intro h; exact (h (Finset.mem_univ rb)).elim
        · rw [if_neg hσ]
          rw [mul_eq_zero]
          right
          apply Finset.sum_eq_zero
          intro r _
          have hex : ∃ r' : Fin k, r' ≠ r ∧ I.1 (σ r') ≠ J.1 r' := by
            by_cases hr : r = rb
            · by_contra hall
              push Not at hall
              apply hσ
              apply Equiv.ext
              intro x
              by_cases hx : x = rb
              · rw [hx]
                by_contra hne
                have hmem : σ₀ rb ∈ Finset.univ.image σ := by
                  rw [Finset.image_univ_of_surjective σ.surjective]; exact Finset.mem_univ _
                rcases Finset.mem_image.mp hmem with ⟨y, _, hy⟩
                have hy_ne : y ≠ rb := fun h => hne (by rw [h] at hy; exact hy)
                have hagree : I.1 (σ y) = J.1 y := hall y (by rwa [hr])
                rw [hy, hσ₀_rb, hra] at hagree
                exact ha_not_J ⟨y, hagree.symm⟩
              · exact I.2.injective ((hall x (by rwa [hr])).trans (hσ₀_ne x hx).symm)
            · refine ⟨rb, Ne.symm hr, ?_⟩
              rw [hrb]
              intro heq
              exact hb_not_I ⟨σ rb, heq⟩
          rcases hex with ⟨r', hr'ne, hr'⟩
          have hr'_in : r' ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨hr'ne, Finset.mem_univ _⟩
          have hzero : (1 : Matrix (Fin d) (Fin d) ℝ) (I.1 (σ r')) (J.1 r') + 0 * H (I.1 (σ r')) (J.1 r') = 0 := by
            rw [Matrix.one_apply_ne hr', zero_mul, add_zero]
          rw [Finset.prod_eq_zero hr'_in hzero, zero_mul]
      exact hval ▸ hmul
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun σ _ => hterm σ)
    simpa using hsum

set_option maxHeartbeats 1600000 in
lemma fderiv_compoundMatrix_one_injective {d k : ℕ} (hk1 : 2 ≤ k) (hk2 : k ≤ d - 1) :
    Function.Injective (fderiv ℝ (compoundMatrix (d := d) (k := k)) 1) := by
  have hd : 3 ≤ d := by omega
  rw [injective_iff_map_eq_zero]
  intro H hH
  have hderiv_all : ∀ I J : MinorIdx d k,
      HasDerivAt (fun s : ℝ => compoundMatrix (1 + s • H) I J) 0 0 := by
    intro I J
    have h1 : HasDerivAt (fun s : ℝ => (1 : Matrix (Fin d) (Fin d) ℝ) + s • H) H (0 : ℝ) := by
      have h1a : HasDerivAt (fun s : ℝ => s • H) ((1 : ℝ) • H) (0 : ℝ) :=
        (hasDerivAt_id (0 : ℝ)).smul_const H
      rw [one_smul] at h1a
      exact h1a.const_add (1 : Matrix (Fin d) (Fin d) ℝ)
    have h2 : HasFDerivAt (compoundMatrix (d := d) (k := k))
        (fderiv ℝ (compoundMatrix (d := d) (k := k)) 1) 1 :=
      (contDiff_compoundMatrix.differentiable (by simp) 1).hasFDerivAt
    have h3 : HasDerivAt (fun s : ℝ => compoundMatrix (1 + s • H))
        (fderiv ℝ (compoundMatrix (d := d) (k := k)) 1 H) (0 : ℝ) := by
      have h2' : HasFDerivAt (compoundMatrix (d := d) (k := k))
          (fderiv ℝ (compoundMatrix (d := d) (k := k)) 1) ((1 : Matrix (Fin d) (Fin d) ℝ) + (0 : ℝ) • H) := by
        simpa using h2
      exact h2'.comp_hasDerivAt (0 : ℝ) h1
    rw [hH] at h3
    have h4 : HasDerivAt (fun s : ℝ => (matrixEntryCLM I J) (compoundMatrix (1 + s • H)))
        ((matrixEntryCLM I J) 0) (0 : ℝ) :=
      (matrixEntryCLM I J).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h3
    rw [map_zero] at h4
    exact h4
  -- Step 1: off-diagonal entries of H are 0
  have hoff : ∀ a b : Fin d, a ≠ b → H a b = 0 := by
    intro a b hab
    have hcard_er : ((Finset.univ.erase b).erase a).card = d - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩),
        Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_fin]
      omega
    rcases Finset.exists_subset_card_eq (show k - 1 ≤ ((Finset.univ.erase b).erase a).card by omega) with ⟨t, ht_sub, ht_card⟩
    have ha_not : a ∉ t := fun h => (Finset.mem_erase.mp (ht_sub h)).1 rfl
    have hb_not : b ∉ t := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (ht_sub h)).2).1 rfl
    rcases hasDerivAt_det_one_add_smul_offdiag hab t ha_not hb_not ht_card (by omega) H
      with ⟨ε, hε, hderiv⟩
    have h0 : ε * H a b = 0 := by
      have hda := hderiv_all
        (minorIdxOfFinset (k := k) (insert a t) (by rw [Finset.card_insert_of_notMem ha_not, ht_card]; omega))
        (minorIdxOfFinset (k := k) (insert b t) (by rw [Finset.card_insert_of_notMem hb_not, ht_card]; omega))
      rw [← hderiv.deriv, hda.deriv]
    rcases hε with rfl | rfl <;> linarith
  -- Step 2: diagonal entries of H are 0
  have hH_diag : H = Matrix.diagonal (fun i => H i i) := by
    ext a b
    by_cases h : a = b
    · subst h; simp
    · simp [Matrix.diagonal_apply_ne _ h, hoff a b h]
  have hsum_zero : ∀ I : MinorIdx d k, ∑ r : Fin k, H (I.1 r) (I.1 r) = 0 := by
    intro I
    have h1 := hderiv_all I I
    have hfun : (fun s : ℝ => compoundMatrix (1 + s • H) I I) =
        fun s : ℝ => ∏ r : Fin k, (1 + s * H (I.1 r) (I.1 r)) := by
      ext s
      have : (1 : Matrix (Fin d) (Fin d) ℝ) + s • H =
          Matrix.diagonal (fun i => 1 + s * H i i) := by
        rw [hH_diag]
        ext a b
        by_cases h : a = b
        · subst h; simp
        · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
      rw [this, compoundMatrix_diagonal]
      simp
    rw [hfun] at h1
    have h2 := HasDerivAt.finset_prod (u := Finset.univ)
      (f := fun r (s : ℝ) => 1 + s * H (I.1 r) (I.1 r))
      (f' := fun r => H (I.1 r) (I.1 r))
      (fun r _ => by
        have h := ((hasDerivAt_id (0 : ℝ)).mul_const (H (I.1 r) (I.1 r))).const_add (1 : ℝ)
        rwa [one_mul] at h)
    have h2_eq : (∏ r : Fin k, fun s : ℝ => 1 + s * H (I.1 r) (I.1 r)) =
        fun s : ℝ => ∏ r : Fin k, (1 + s * H (I.1 r) (I.1 r)) := by
      ext s; simp [Finset.prod_apply]
    rw [h2_eq] at h2
    have h3 := h2.unique h1
    simpa using h3
  have hconst : ∀ a b : Fin d, H a a = H b b := by
    intro a b
    by_cases hab : a = b
    · subst hab; rfl
    · have hcard_er : ((Finset.univ.erase b).erase a).card = d - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩),
          Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_fin]
        omega
      rcases Finset.exists_subset_card_eq (show k - 1 ≤ ((Finset.univ.erase b).erase a).card by omega) with ⟨t, ht_sub, ht_card⟩
      have ha_not : a ∉ t := fun h => (Finset.mem_erase.mp (ht_sub h)).1 rfl
      have hb_not : b ∉ t := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (ht_sub h)).2).1 rfl
      let Ia : MinorIdx d k := minorIdxOfFinset (insert a t) (by rw [Finset.card_insert_of_notMem ha_not, ht_card]; omega)
      let Ib : MinorIdx d k := minorIdxOfFinset (insert b t) (by rw [Finset.card_insert_of_notMem hb_not, ht_card]; omega)
      have hsa : ∑ x ∈ insert a t, H x x = 0 := by
        have h1 := hsum_zero Ia
        rw [← Finset.sum_image (f := fun x => H x x) (g := Ia.1) (fun x _ y _ hxy => Ia.2.injective hxy)] at h1
        have himg : Finset.univ.image Ia.1 = insert a t := by
          ext x
          have := Set.ext_iff.mp (range_minorIdxOfFinset (k := k) (insert a t)
            (by rw [Finset.card_insert_of_notMem ha_not, ht_card]; omega)) x
          simpa [Ia] using this
        rwa [himg] at h1
      have hsb : ∑ x ∈ insert b t, H x x = 0 := by
        have h1 := hsum_zero Ib
        rw [← Finset.sum_image (f := fun x => H x x) (g := Ib.1) (fun x _ y _ hxy => Ib.2.injective hxy)] at h1
        have himg : Finset.univ.image Ib.1 = insert b t := by
          ext x
          have := Set.ext_iff.mp (range_minorIdxOfFinset (k := k) (insert b t)
            (by rw [Finset.card_insert_of_notMem hb_not, ht_card]; omega)) x
          simpa [Ib] using this
        rwa [himg] at h1
      rw [Finset.sum_insert ha_not] at hsa
      rw [Finset.sum_insert hb_not] at hsb
      linarith
  have hdiag0 : ∀ a : Fin d, H a a = 0 := by
    intro a
    rcases Finset.exists_subset_card_eq (show k ≤ (Finset.univ : Finset (Fin d)).card by simp; omega)
      with ⟨s, _, hs⟩
    have h1 := hsum_zero (minorIdxOfFinset s hs)
    simp_rw [hconst _ a] at h1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact (mul_eq_zero.mp h1).resolve_left hk_ne
  rw [hH_diag]
  ext a b
  by_cases h : a = b
  · subst h; simp [hdiag0]
  · simp [Matrix.diagonal_apply_ne _ h]

/-! Section 3: `compoundMatrix (exp H) = exp (dΦ_I H)` and Properness -/

lemma compoundMatrix_exp {d k : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) :
    compoundMatrix (NormedSpace.exp H) =
      NormedSpace.exp (fderiv ℝ (compoundMatrix (d := d) (k := k)) 1 H) := by
  let X := fderiv ℝ (compoundMatrix (d := d) (k := k)) 1 H
  let γ : ℝ → Matrix (MinorIdx d k) (MinorIdx d k) ℝ :=
    fun t => compoundMatrix (NormedSpace.exp (t • H)) *
      NormedSpace.exp (-(t • X))
  have hγ0 : γ 0 = 1 := by
    simp only [γ, zero_smul, neg_zero, NormedSpace.exp_zero, Matrix.mul_one]
    exact compoundMatrix_one
  have hγ_deriv : ∀ t : ℝ, @HasDerivAt ℝ _ (Matrix (MinorIdx d k) (MinorIdx d k) ℝ)
      Matrix.linftyOpNormedAddCommGroup.toAddCommGroup Matrix.linftyOpNormedSpace.toModule
      Matrix.linftyOpNormedAddCommGroup.toUniformSpace.toTopologicalSpace _ γ 0 t := by
    intro t
    -- Derivative of s ↦ compoundMatrix (exp (s • H)) at t
    have h1 := by
      have heq : (fun s : ℝ => compoundMatrix (k := k) (NormedSpace.exp (s • H))) =
          fun s => compoundMatrix (k := k) (NormedSpace.exp (t • H)) *
            compoundMatrix (k := k) (NormedSpace.exp ((s - t) • H)) := by
        funext s
        rw [← compoundMatrix_mul,
          ← Matrix.exp_add_of_commute (t • H) ((s - t) • H) (Commute.smul_left (Commute.smul_right rfl _) _)]
        congr 2
        rw [← add_smul, add_sub_cancel]
      have hexp0 := by
        have hsub := ((hasDerivAt_id t).sub_const t).smul_const H
        rw [one_smul] at hsub
        have h0 := hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := Matrix (Fin d) (Fin d) ℝ)
        rw [show (0 : Matrix (Fin d) (Fin d) ℝ) = (t - t) • H by simp] at h0
        exact (h0.comp_hasDerivAt t hsub)
      have hΦ1 := (contDiff_compoundMatrix (d := d) (k := k)).differentiable (by simp) 1 |>.hasFDerivAt
      rw [show (1 : Matrix (Fin d) (Fin d) ℝ) = NormedSpace.exp ((t - t) • H) by simp] at hΦ1
      have hcomp := (hΦ1.comp_hasDerivAt t hexp0).const_mul (compoundMatrix (k := k) (NormedSpace.exp (t • H)))
      dsimp only [Function.comp_def, id_eq] at hcomp
      exact hcomp.congr_of_eventuallyEq (Eventually.of_forall fun s => congr_fun heq s)
    -- Derivative of s ↦ exp (-(s • X)) at t
    have h2 := by
      have heq : (fun s : ℝ => NormedSpace.exp (-(s • X))) =
          fun s => NormedSpace.exp (-((s - t) • X)) *
            NormedSpace.exp (-(t • X)) := by
        funext s
        rw [← Matrix.exp_add_of_commute (-((s - t) • X)) (-(t • X))
          (Commute.neg_left (Commute.neg_right (Commute.smul_left (Commute.smul_right rfl _) _)))]
        congr 1
        rw [← neg_add, ← add_smul, sub_add_cancel]
      have hexp0 := by
        have hsub := (((hasDerivAt_id t).sub_const t).smul_const X).neg
        rw [one_smul] at hsub
        have h0 := hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := Matrix (MinorIdx d k) (MinorIdx d k) ℝ)
        rw [show (0 : Matrix (MinorIdx d k) (MinorIdx d k) ℝ) = -((t - t) • X) by simp] at h0
        exact (h0.comp_hasDerivAt t hsub)
      have hmul := hexp0.mul_const (NormedSpace.exp (-(t • X)))
      dsimp only [Function.comp_def, id_eq] at hmul
      exact hmul.congr_of_eventuallyEq (Eventually.of_forall fun s => congr_fun heq s)
    have hprod := h1.mul h2
    have hzero : compoundMatrix (k := k) (NormedSpace.exp (t • H)) *
        (fderiv ℝ (compoundMatrix (d := d) (k := k)) (NormedSpace.exp ((t - t) • H))
          ((1 : Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ) H)) *
        NormedSpace.exp (-(t • X)) +
        compoundMatrix (k := k) (NormedSpace.exp (t • H)) *
        (((1 : Matrix (MinorIdx d k) (MinorIdx d k) ℝ →L[ℝ] Matrix (MinorIdx d k) (MinorIdx d k) ℝ) (-X)) *
        NormedSpace.exp (-(t • X))) = 0 := by
      simp only [sub_self, zero_smul, NormedSpace.exp_zero, ContinuousLinearMap.one_apply, X,
        Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul, add_neg_cancel]
    exact hzero ▸ hprod
  have hconst : γ 1 = γ 0 :=
    is_const_of_deriv_eq_zero (fun t => (hγ_deriv t).differentiableAt)
      (fun t => (hγ_deriv t).deriv) 1 0
  rw [hγ0] at hconst
  simp only [γ, one_smul] at hconst
  calc compoundMatrix (NormedSpace.exp H)
      = compoundMatrix (NormedSpace.exp H) *
          (NormedSpace.exp (-X) * NormedSpace.exp X) := by
        rw [← Matrix.exp_add_of_commute (-X) X (Commute.neg_left (Commute.refl X)), neg_add_cancel,
          NormedSpace.exp_zero, Matrix.mul_one]
    _ = (compoundMatrix (NormedSpace.exp H) * NormedSpace.exp (-X)) *
          NormedSpace.exp X := by rw [Matrix.mul_assoc]
    _ = 1 * NormedSpace.exp X := by rw [hconst]
    _ = NormedSpace.exp X := Matrix.one_mul _

lemma frobenius_bound_of_compoundMatrix {d k : ℕ} (hk1 : 2 ≤ k) (hk2 : k ≤ d - 1)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : IsUnit A.det) {C₁ C₂ : ℝ}
    (hC₁ : ∑ I : MinorIdx d k, ∑ J : MinorIdx d k, (compoundMatrix A I J) ^ 2 ≤ C₁)
    (hC₂ : ∑ I : MinorIdx d k, ∑ J : MinorIdx d k, (compoundMatrix A⁻¹ I J) ^ 2 ≤ C₂) :
    ∑ i : Fin d, ∑ j : Fin d, (A i j) ^ 2 ≤
      (d : ℝ) * max 1 ((C₁ * C₂) ^ k * C₁) := by
  have hd : 3 ≤ d := by omega
  let S : Matrix (Fin d) (Fin d) ℝ := Aᵀ * A
  have hS_herm : S.IsHermitian := by
    simp [Matrix.IsHermitian, S, Matrix.conjTranspose_mul, Matrix.conjTranspose_eq_transpose_of_trivial]
  let lam : Fin d → ℝ := hS_herm.eigenvalues
  let U : Matrix (Fin d) (Fin d) ℝ := (hS_herm.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  have hU_mul : Uᵀ * U = 1 := by
    have := Unitary.coe_star_mul_self hS_herm.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hU_mul' : U * Uᵀ = 1 := by
    have := Unitary.coe_mul_star_self hS_herm.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hS_eq : S = U * Matrix.diagonal lam * Uᵀ := by
    have := hS_herm.spectral_theorem
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using this
  have hlam_pos : ∀ i : Fin d, 0 < lam i := by
    intro i
    have hnonneg : 0 ≤ lam i := by
      have heq := hS_herm.eigenvalues_eq i
      simp only [RCLike.re_to_real, star_trivial, S, ← Matrix.mulVec_mulVec] at heq
      change 0 ≤ hS_herm.eigenvalues i
      rw [heq, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      simp only [dotProduct]
      exact Finset.sum_nonneg fun r _ => mul_self_nonneg _
    have hne : lam i ≠ 0 := by
      have hdet : S.det = ∏ j : Fin d, lam j := by
        simpa [lam] using hS_herm.det_eq_prod_eigenvalues
      have hS_det_ne : S.det ≠ 0 := by
        simp only [S, Matrix.det_mul, Matrix.det_transpose]
        exact mul_ne_zero hA.ne_zero hA.ne_zero
      rw [hdet] at hS_det_ne
      exact fun h0 => hS_det_ne (Finset.prod_eq_zero (Finset.mem_univ i) h0)
    exact lt_of_le_of_ne hnonneg hne.symm
  have hS_inv : S⁻¹ = U * Matrix.diagonal (fun i => (lam i)⁻¹) * Uᵀ := by
    apply Matrix.inv_eq_right_inv
    rw [hS_eq]
    calc (U * Matrix.diagonal lam * Uᵀ) * (U * Matrix.diagonal (fun i => (lam i)⁻¹) * Uᵀ)
        = U * Matrix.diagonal lam * (Uᵀ * U) * Matrix.diagonal (fun i => (lam i)⁻¹) * Uᵀ := by
          simp [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal lam * Matrix.diagonal (fun i => (lam i)⁻¹)) * Uᵀ := by
          rw [hU_mul, Matrix.mul_one]
          simp [Matrix.mul_assoc]
      _ = U * 1 * Uᵀ := by
          congr 2
          rw [Matrix.diagonal_mul_diagonal]
          ext i j
          by_cases h : i = j
          · subst h; simp [(hlam_pos i).ne']
          · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
      _ = 1 := by rw [Matrix.mul_one, hU_mul']
  have hS_inv_eq : S⁻¹ = A⁻¹ * (A⁻¹)ᵀ := by
    apply Matrix.inv_eq_right_inv
    calc S * (A⁻¹ * (A⁻¹)ᵀ)
        = Aᵀ * (A * A⁻¹) * (A⁻¹)ᵀ := by simp [S, Matrix.mul_assoc]
      _ = Aᵀ * (A⁻¹)ᵀ := by rw [Matrix.mul_nonsing_inv A hA, Matrix.mul_one]
      _ = (A⁻¹ * A)ᵀ := by rw [Matrix.transpose_mul]
      _ = 1 := by rw [Matrix.nonsing_inv_mul A hA, Matrix.transpose_one]
  -- Trace of compoundMatrix S = ∑ I, ∏ r, lam (I.1 r)
  have htr_S : Matrix.trace (compoundMatrix (k := k) S) =
      ∑ I : MinorIdx d k, ∏ r : Fin k, lam (I.1 r) := by
    rw [hS_eq, compoundMatrix_mul, compoundMatrix_mul, compoundMatrix_diagonal,
      compoundMatrix_transpose]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    have hUU : (compoundMatrix (k := k) U)ᵀ * compoundMatrix (k := k) U = 1 := by
      rw [← compoundMatrix_transpose, ← compoundMatrix_mul, hU_mul, compoundMatrix_one]
    rw [hUU, Matrix.one_mul, Matrix.trace_diagonal]
  have htr_S_frob : Matrix.trace (compoundMatrix (k := k) S) =
      ∑ I : MinorIdx d k, ∑ J : MinorIdx d k, (compoundMatrix A I J) ^ 2 := by
    simp only [S, compoundMatrix_mul, compoundMatrix_transpose, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Matrix.transpose_apply, sq]
    rw [Finset.sum_comm]
  have htr_Sinv : Matrix.trace (compoundMatrix (k := k) S⁻¹) =
      ∑ I : MinorIdx d k, (∏ r : Fin k, lam (I.1 r))⁻¹ := by
    rw [hS_inv, compoundMatrix_mul, compoundMatrix_mul, compoundMatrix_diagonal,
      compoundMatrix_transpose]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    have hUU : (compoundMatrix (k := k) U)ᵀ * compoundMatrix (k := k) U = 1 := by
      rw [← compoundMatrix_transpose, ← compoundMatrix_mul, hU_mul, compoundMatrix_one]
    rw [hUU, Matrix.one_mul, Matrix.trace_diagonal]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Finset.prod_inv_distrib]
  have htr_Sinv_frob : Matrix.trace (compoundMatrix (k := k) S⁻¹) =
      ∑ I : MinorIdx d k, ∑ J : MinorIdx d k, (compoundMatrix A⁻¹ I J) ^ 2 := by
    simp only [hS_inv_eq, compoundMatrix_mul, compoundMatrix_transpose, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Matrix.transpose_apply, sq]
  -- Bounds on every product of k eigenvalues
  have hprod_le : ∀ I : MinorIdx d k, ∏ r : Fin k, lam (I.1 r) ≤ C₁ := by
    intro I
    calc ∏ r : Fin k, lam (I.1 r)
        ≤ ∑ J : MinorIdx d k, ∏ r : Fin k, lam (J.1 r) :=
          Finset.single_le_sum (fun J _ => Finset.prod_nonneg fun r _ => (hlam_pos _).le)
            (Finset.mem_univ I)
      _ = Matrix.trace (compoundMatrix (k := k) S) := htr_S.symm
      _ = ∑ I', ∑ J', (compoundMatrix A I' J') ^ 2 := htr_S_frob
      _ ≤ C₁ := hC₁
  have hprod_inv_le : ∀ I : MinorIdx d k, (∏ r : Fin k, lam (I.1 r))⁻¹ ≤ C₂ := by
    intro I
    calc (∏ r : Fin k, lam (I.1 r))⁻¹
        ≤ ∑ J : MinorIdx d k, (∏ r : Fin k, lam (J.1 r))⁻¹ :=
          Finset.single_le_sum (fun J _ => inv_nonneg.mpr (Finset.prod_nonneg fun r _ => (hlam_pos _).le))
            (Finset.mem_univ I)
      _ = Matrix.trace (compoundMatrix (k := k) S⁻¹) := htr_Sinv.symm
      _ = ∑ I', ∑ J', (compoundMatrix A⁻¹ I' J') ^ 2 := htr_Sinv_frob
      _ ≤ C₂ := hC₂
  -- Ratio bound lam a ≤ (C₁ * C₂) * lam b
  have hC1_pos : 0 < C₁ := by
    rcases Finset.exists_subset_card_eq (show k ≤ (Finset.univ : Finset (Fin d)).card by simp; omega)
      with ⟨s, _, hs⟩
    exact lt_of_lt_of_le (Finset.prod_pos fun r _ => hlam_pos _) (hprod_le (minorIdxOfFinset s hs))
  have hC2_pos : 0 < C₂ := by
    rcases Finset.exists_subset_card_eq (show k ≤ (Finset.univ : Finset (Fin d)).card by simp; omega)
      with ⟨s, _, hs⟩
    exact lt_of_lt_of_le (inv_pos.mpr (Finset.prod_pos fun r _ => hlam_pos _))
      (hprod_inv_le (minorIdxOfFinset s hs))
  have hC12_ge : 1 ≤ C₁ * C₂ := by
    rcases Finset.exists_subset_card_eq (show k ≤ (Finset.univ : Finset (Fin d)).card by simp; omega)
      with ⟨s, _, hs⟩
    let I := minorIdxOfFinset s hs
    have hp := Finset.prod_pos (s := Finset.univ) (fun r _ => hlam_pos (I.1 r))
    calc (1 : ℝ) = (∏ r, lam (I.1 r)) * (∏ r, lam (I.1 r))⁻¹ := (mul_inv_cancel₀ hp.ne').symm
      _ ≤ C₁ * C₂ := mul_le_mul (hprod_le I) (hprod_inv_le I) (inv_nonneg.mpr hp.le) hC1_pos.le
  have hratio : ∀ a b : Fin d, lam a ≤ (C₁ * C₂) * lam b := by
    intro a b
    by_cases hab : a = b
    · subst hab
      exact le_mul_of_one_le_left (hlam_pos a).le hC12_ge
    · have hcard_er : ((Finset.univ.erase b).erase a).card = d - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩),
          Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_fin]
        omega
      rcases Finset.exists_subset_card_eq (show k - 1 ≤ ((Finset.univ.erase b).erase a).card by omega) with ⟨t, ht_sub, ht_card⟩
      have ha_not : a ∉ t := fun h => (Finset.mem_erase.mp (ht_sub h)).1 rfl
      have hb_not : b ∉ t := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (ht_sub h)).2).1 rfl
      let Ia : MinorIdx d k := minorIdxOfFinset (insert a t) (by rw [Finset.card_insert_of_notMem ha_not, ht_card]; omega)
      let Ib : MinorIdx d k := minorIdxOfFinset (insert b t) (by rw [Finset.card_insert_of_notMem hb_not, ht_card]; omega)
      have hpa : ∏ r, lam (Ia.1 r) = lam a * ∏ x ∈ t, lam x := by
        rw [← Finset.prod_image (f := lam) (g := Ia.1) (fun x _ y _ hxy => Ia.2.injective hxy)]
        have himg : Finset.univ.image Ia.1 = insert a t := by
          ext x
          have := Set.ext_iff.mp (range_minorIdxOfFinset (k := k) (insert a t)
            (by rw [Finset.card_insert_of_notMem ha_not, ht_card]; omega)) x
          simpa [Ia] using this
        rw [himg, Finset.prod_insert ha_not]
      have hpb : ∏ r, lam (Ib.1 r) = lam b * ∏ x ∈ t, lam x := by
        rw [← Finset.prod_image (f := lam) (g := Ib.1) (fun x _ y _ hxy => Ib.2.injective hxy)]
        have himg : Finset.univ.image Ib.1 = insert b t := by
          ext x
          have := Set.ext_iff.mp (range_minorIdxOfFinset (k := k) (insert b t)
            (by rw [Finset.card_insert_of_notMem hb_not, ht_card]; omega)) x
          simpa [Ib] using this
        rw [himg, Finset.prod_insert hb_not]
      have hpt_pos : 0 < ∏ x ∈ t, lam x := Finset.prod_pos fun x _ => hlam_pos x
      have hdiv : lam a / lam b = (∏ r, lam (Ia.1 r)) * (∏ r, lam (Ib.1 r))⁻¹ := by
        rw [hpa, hpb]
        field_simp [hpt_pos.ne', (hlam_pos b).ne']
      have hle : lam a / lam b ≤ C₁ * C₂ := by
        rw [hdiv]
        exact mul_le_mul (hprod_le Ia) (hprod_inv_le Ib)
          (inv_nonneg.mpr (Finset.prod_pos fun r _ => hlam_pos _).le) hC1_pos.le
      exact (div_le_iff₀ (hlam_pos b)).mp hle
  -- Bound each lam a
  have hlam_le : ∀ a : Fin d, lam a ≤ max 1 ((C₁ * C₂) ^ k * C₁) := by
    intro a
    rcases Finset.exists_subset_card_eq (show k ≤ (Finset.univ : Finset (Fin d)).card by simp; omega)
      with ⟨s, _, hs⟩
    let I := minorIdxOfFinset s hs
    have hpow : lam a ^ k ≤ (C₁ * C₂) ^ k * C₁ := by
      calc lam a ^ k
          = ∏ _r : Fin k, lam a := by simp
        _ ≤ ∏ r : Fin k, ((C₁ * C₂) * lam (I.1 r)) :=
            Finset.prod_le_prod (fun _ _ => (hlam_pos a).le) (fun r _ => hratio a (I.1 r))
        _ = (C₁ * C₂) ^ k * ∏ r : Fin k, lam (I.1 r) := by
            rw [Finset.prod_mul_distrib]; simp
        _ ≤ (C₁ * C₂) ^ k * C₁ :=
            mul_le_mul_of_nonneg_left (hprod_le I) (pow_nonneg (mul_nonneg hC1_pos.le hC2_pos.le) k)
    by_cases h1 : lam a ≤ 1
    · exact le_trans h1 (le_max_left _ _)
    · push Not at h1
      have hle : lam a ≤ lam a ^ k := by
        calc lam a = lam a ^ 1 := (pow_one _).symm
          _ ≤ lam a ^ k := pow_le_pow_right₀ h1.le (by omega)
      exact le_trans (le_trans hle hpow) (le_max_right _ _)
  -- Trace of S = ∑ i j, (A i j)^2 = ∑ a, lam a
  have htr_A : ∑ i : Fin d, ∑ j : Fin d, (A i j) ^ 2 = ∑ a : Fin d, lam a := by
    have h1 : Matrix.trace S = ∑ i : Fin d, ∑ j : Fin d, (A i j) ^ 2 := by
      simp only [S, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
      rw [Finset.sum_comm]
    have h2 : Matrix.trace S = ∑ a : Fin d, lam a := by
      rw [hS_eq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU_mul, Matrix.one_mul,
        Matrix.trace_diagonal]
    exact h1.symm.trans h2
  rw [htr_A]
  calc ∑ a : Fin d, lam a
      ≤ ∑ _a : Fin d, max 1 ((C₁ * C₂) ^ k * C₁) := Finset.sum_le_sum fun a _ => hlam_le a
    _ = (d : ℝ) * max 1 ((C₁ * C₂) ^ k * C₁) := by simp

lemma tendsto_pm_one_of_compoundMatrix_tendsto_one {d k : ℕ} (hk1 : 2 ≤ k) (hk2 : k ≤ d - 1) :
    ∀ δ > 0, ∃ ρ > 0, ∀ C : Matrix (Fin d) (Fin d) ℝ, IsUnit C.det →
      (∀ I J : MinorIdx d k, |compoundMatrix (k := k) C I J - (1 : Matrix (MinorIdx d k) (MinorIdx d k) ℝ) I J| < ρ) →
      (∀ i j : Fin d, |C i j - (1 : Matrix (Fin d) (Fin d) ℝ) i j| < δ) ∨
      (∀ i j : Fin d, |C i j - (-1 : Matrix (Fin d) (Fin d) ℝ) i j| < δ) := by
  intro δ hδ
  by_contra hall
  push Not at hall
  have hex : ∀ n : ℕ, ∃ C : Matrix (Fin d) (Fin d) ℝ,
      IsUnit C.det ∧
      (∀ I J : MinorIdx d k, |compoundMatrix (k := k) C I J - (1 : Matrix (MinorIdx d k) (MinorIdx d k) ℝ) I J| < (1 : ℝ) / (n + 1)) ∧
      (∃ i j : Fin d, δ ≤ |C i j - (1 : Matrix (Fin d) (Fin d) ℝ) i j|) ∧
      (∃ i j : Fin d, δ ≤ |C i j - (-1 : Matrix (Fin d) (Fin d) ℝ) i j|) := by
    intro n
    rcases hall ((1 : ℝ) / (n + 1)) (by positivity) with ⟨C, h1, h2, h3, h4⟩
    exact ⟨C, h1, h2, h3, h4⟩
  choose C hC_unit hC_dist hC_ge1 hC_geneg1 using hex
  have htend_comp_entry : ∀ I J : MinorIdx d k,
      Tendsto (fun n => compoundMatrix (k := k) (C n) I J) atTop
        (𝓝 ((1 : Matrix (MinorIdx d k) (MinorIdx d k) ℝ) I J)) := by
    intro I J
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases exists_nat_one_div_lt hε with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq]
    calc |compoundMatrix (k := k) (C n) I J - (1 : Matrix (MinorIdx d k) (MinorIdx d k) ℝ) I J|
        < 1 / ((n : ℝ) + 1) := hC_dist n I J
      _ ≤ 1 / ((N : ℝ) + 1) := by gcongr
      _ < ε := hN
  have htend_det : Tendsto (fun n => (compoundMatrix (k := k) (C n)).det) atTop (𝓝 (1 : ℝ)) := by
    rw [← Matrix.det_one (n := MinorIdx d k) (R := ℝ)]
    simp only [Matrix.det_apply]
    exact tendsto_finsetSum _ fun σ _ =>
      Tendsto.const_smul (tendsto_finsetProd _ fun r _ => htend_comp_entry (σ r) r) _
  have htend_inv_entry : ∀ I J : MinorIdx d k,
      Tendsto (fun n => compoundMatrix (k := k) (C n)⁻¹ I J) atTop
        (𝓝 ((1 : Matrix (MinorIdx d k) (MinorIdx d k) ℝ) I J)) := by
    intro I J
    have heq : ∀ n, compoundMatrix (k := k) (C n)⁻¹ I J =
        ((compoundMatrix (k := k) (C n)).det)⁻¹ * (compoundMatrix (k := k) (C n)).adjugate I J := by
      intro n
      rw [compoundMatrix_inv (hC_unit n), Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv',
        smul_eq_mul]
    simp_rw [heq]
    have hadj : Tendsto (fun n => (compoundMatrix (k := k) (C n)).adjugate I J) atTop
        (𝓝 ((1 : Matrix (MinorIdx d k) (MinorIdx d k) ℝ).adjugate I J)) := by
      simp only [Matrix.adjugate_apply, Matrix.det_apply]
      refine tendsto_finsetSum _ fun σ _ =>
        Tendsto.const_smul (tendsto_finsetProd _ fun r _ => ?_) _
      by_cases h : σ r = J
      · simp [Matrix.updateRow_apply, h]
      · simp [Matrix.updateRow_apply, h]; exact htend_comp_entry (σ r) r
    have hmul := (htend_det.inv₀ one_ne_zero).mul hadj
    simpa [Matrix.adjugate_one] using hmul
  -- Bound Frobenius norm of C n
  have hbdd_frob : ∃ B : ℝ, ∀ n : ℕ, ∑ i : Fin d, ∑ j : Fin d, (C n i j) ^ 2 ≤ B := by
    have hf1 : Tendsto (fun n => ∑ I, ∑ J, (compoundMatrix (k := k) (C n) I J) ^ 2) atTop
        (𝓝 (∑ I : MinorIdx d k, ∑ J : MinorIdx d k, ((1 : Matrix (MinorIdx d k) (MinorIdx d k) ℝ) I J) ^ 2)) :=
      tendsto_finsetSum _ fun I _ => tendsto_finsetSum _ fun J _ => (htend_comp_entry I J).pow 2
    have hf2 : Tendsto (fun n => ∑ I, ∑ J, (compoundMatrix (k := k) (C n)⁻¹ I J) ^ 2) atTop
        (𝓝 (∑ I : MinorIdx d k, ∑ J : MinorIdx d k, ((1 : Matrix (MinorIdx d k) (MinorIdx d k) ℝ) I J) ^ 2)) :=
      tendsto_finsetSum _ fun I _ => tendsto_finsetSum _ fun J _ => (htend_inv_entry I J).pow 2
    rcases hf1.bddAbove_range with ⟨C₁, hC₁⟩
    rcases hf2.bddAbove_range with ⟨C₂, hC₂⟩
    refine ⟨(d : ℝ) * max 1 ((C₁ * C₂) ^ k * C₁), fun n => ?_⟩
    exact frobenius_bound_of_compoundMatrix hk1 hk2 (hC_unit n)
      (hC₁ ⟨n, rfl⟩) (hC₂ ⟨n, rfl⟩)
  rcases hbdd_frob with ⟨B, hB⟩
  -- Use compactness in the metric space (Fin d × Fin d → ℝ)
  let v : ℕ → (Fin d × Fin d → ℝ) := fun n p => C n p.1 p.2
  let R : ℝ := Real.sqrt (max 0 B)
  have hv_mem : ∀ n : ℕ, v n ∈ closedBall (0 : Fin d × Fin d → ℝ) R := by
    intro n
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro ⟨i, j⟩
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    have h1 : (C n i j) ^ 2 ≤ ∑ i' : Fin d, ∑ j' : Fin d, (C n i' j') ^ 2 :=
      le_trans (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
        (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    exact le_trans (le_trans h1 (hB n)) (le_max_right 0 B)
  rcases (isCompact_closedBall (0 : Fin d × Fin d → ℝ) R).tendsto_subseq hv_mem
    with ⟨v₀, _, φ, hφ_mono, hφ_tend⟩
  let C₀ : Matrix (Fin d) (Fin d) ℝ := fun i j => v₀ (i, j)
  have hC₀_entry : ∀ i j : Fin d, Tendsto (fun n => C (φ n) i j) atTop (𝓝 (C₀ i j)) :=
    fun i j => (continuous_apply (i, j) |>.tendsto v₀).comp hφ_tend
  have hcomp_eq : compoundMatrix (k := k) C₀ = 1 := by
    ext I J
    have h1 : Tendsto (fun n => compoundMatrix (k := k) (C (φ n)) I J) atTop
        (𝓝 (compoundMatrix (k := k) C₀ I J)) := by
      simp only [compoundMatrix, Matrix.det_apply]
      exact tendsto_finsetSum _ fun σ _ =>
        Tendsto.const_smul (tendsto_finsetProd _ fun r _ => hC₀_entry (I.1 (σ r)) (J.1 r)) _
    have h2 := (htend_comp_entry I J).comp hφ_mono.tendsto_atTop
    exact tendsto_nhds_unique h1 h2
  rcases compoundMatrix_eq_one_imp hk1 hk2 hcomp_eq with hpos | hneg
  · have htend_max : Tendsto (fun n => ‖v (φ n) - fun p => (1 : Matrix (Fin d) (Fin d) ℝ) p.1 p.2‖)
        atTop (𝓝 0) := by
      have hv1 : v₀ = fun p => (1 : Matrix (Fin d) (Fin d) ℝ) p.1 p.2 := by
        ext ⟨i, j⟩; exact congr_fun (congr_fun hpos i) j
      rw [← hv1]
      simpa [sub_self, norm_zero] using (hφ_tend.sub (tendsto_const_nhds (x := v₀))).norm
    have hge : ∀ n, δ ≤ ‖v (φ n) - fun p => (1 : Matrix (Fin d) (Fin d) ℝ) p.1 p.2‖ := by
      intro n
      rcases hC_ge1 (φ n) with ⟨i, j, hij⟩
      have hle := norm_le_pi_norm (v (φ n) - fun p => (1 : Matrix (Fin d) (Fin d) ℝ) p.1 p.2) (i, j)
      exact le_trans hij (by simpa [v, Pi.sub_apply, Real.norm_eq_abs] using hle)
    linarith [ge_of_tendsto htend_max (Eventually.of_forall hge)]
  · have htend_max : Tendsto (fun n => ‖v (φ n) - fun p => (-1 : Matrix (Fin d) (Fin d) ℝ) p.1 p.2‖)
        atTop (𝓝 0) := by
      have hv1 : v₀ = fun p => (-1 : Matrix (Fin d) (Fin d) ℝ) p.1 p.2 := by
        ext ⟨i, j⟩; exact congr_fun (congr_fun hneg i) j
      rw [← hv1]
      simpa [sub_self, norm_zero] using (hφ_tend.sub (tendsto_const_nhds (x := v₀))).norm
    have hge : ∀ n, δ ≤ ‖v (φ n) - fun p => (-1 : Matrix (Fin d) (Fin d) ℝ) p.1 p.2‖ := by
      intro n
      rcases hC_geneg1 (φ n) with ⟨i, j, hij⟩
      have hle := norm_le_pi_norm (v (φ n) - fun p => (-1 : Matrix (Fin d) (Fin d) ℝ) p.1 p.2) (i, j)
      exact le_trans hij (by simpa [v, Pi.sub_apply, Real.norm_eq_abs] using hle)
    linarith [ge_of_tendsto htend_max (Eventually.of_forall hge)]

/-! Section 4: Smooth local lifting `B_mat` of `M` near `x₀ ∈ Ω` -/

set_option maxHeartbeats 1600000 in
lemma exists_local_smooth_lift {d k : ℕ} (hk1 : 2 ≤ k) (hk2 : k ≤ d - 1) (hk_even : Even k)
    {Ω : Set (Fin d → ℝ)} (hΩ : IsOpen Ω)
    {df : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {M : (Fin d → ℝ) → Matrix (MinorIdx d k) (MinorIdx d k) ℝ}
    (hdet : ∀ᵐ x ∂(volume.restrict Ω), 0 < (df x).det)
    (hM_smooth : ∀ I J : MinorIdx d k, ContDiffOn ℝ ∞ (fun x => M x I J) Ω)
    (hM_inv : ∀ x ∈ Ω, (M x).det ≠ 0)
    (hcomp : ∀ᵐ x ∂(volume.restrict Ω), compoundMatrix (df x) = M x)
    {x₀ : Fin d → ℝ} (hx₀ : x₀ ∈ Ω) :
    ∃ (r : ℝ) (B_mat : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ),
      0 < r ∧ ball x₀ r ⊆ Ω ∧
      (∀ a b : Fin d, ContDiffOn ℝ ∞ (fun x => B_mat x a b) (ball x₀ r)) ∧
      (∀ x ∈ ball x₀ r, IsUnit (B_mat x).det) ∧
      (∀ᵐ x ∂(volume.restrict (ball x₀ r)), df x = B_mat x ∨ df x = -B_mat x) := by
  have hM_contDiff : ContDiffOn ℝ ∞ M Ω := by
    have hsum : M = fun x => ∑ I : MinorIdx d k, ∑ J : MinorIdx d k,
        M x I J • Matrix.single I J (1 : ℝ) := by
      ext x I J
      simp [Matrix.sum_apply, Matrix.single, ite_and, Finset.sum_ite_eq']
    rw [hsum]
    exact ContDiffOn.sum fun I _ => ContDiffOn.sum fun J _ =>
      (hM_smooth I J).smul contDiffOn_const
  -- Step 1: Find A₀ with IsUnit A₀.det and compoundMatrix A₀ = M x₀
  have hM_inv_cont : ContinuousOn (fun x => (M x)⁻¹) Ω := by
    have hinv_eq : (fun x => (M x)⁻¹) = fun x => ((M x).det)⁻¹ • (M x).adjugate := by
      ext x; rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [hinv_eq]
    have hdet_cont : ContinuousOn (fun x => (M x).det) Ω := by
      simp only [Matrix.det_apply]
      exact continuousOn_finsetSum _ fun σ _ =>
        ContinuousOn.const_smul (continuousOn_finset_prod _ fun r _ =>
          (hM_smooth (σ r) r).continuousOn) _
    refine (hdet_cont.inv₀ hM_inv).smul ?_
    have hsum : (fun x => (M x).adjugate) = fun x => ∑ I, ∑ J,
        (M x).adjugate I J • Matrix.single I J (1 : ℝ) := by
      ext x I J; simp [Matrix.sum_apply, Matrix.single, ite_and, Finset.sum_ite_eq']
    rw [hsum]
    refine continuousOn_finsetSum _ fun I _ => continuousOn_finsetSum _ fun J _ => ?_
    have hadj_entry : ContinuousOn (fun x => (M x).adjugate I J) Ω := by
      simp only [Matrix.adjugate_apply, Matrix.det_apply]
      refine continuousOn_finsetSum _ fun σ _ => ContinuousOn.const_smul (continuousOn_finset_prod _ fun r _ => ?_) _
      by_cases h : σ r = J
      · simp [Matrix.updateRow_apply, h]; exact continuousOn_const
      · simp [Matrix.updateRow_apply, h]; exact (hM_smooth (σ r) r).continuousOn
    exact hadj_entry.smul continuousOn_const
  rcases Metric.isOpen_iff.mp hΩ x₀ hx₀ with ⟨r₀, hr₀_pos, hr₀_sub⟩
  have hseq : ∀ n : ℕ, ∃ x ∈ ball x₀ (min r₀ (1 / ((n : ℝ) + 1))),
      0 < (df x).det ∧ compoundMatrix (df x) = M x := by
    intro n
    have hr_pos : 0 < min r₀ (1 / ((n : ℝ) + 1)) := lt_min hr₀_pos (by positivity)
    have hsub : ball x₀ (min r₀ (1 / ((n : ℝ) + 1))) ⊆ Ω :=
      (ball_subset_ball (min_le_left _ _)).trans hr₀_sub
    have hpos : volume (ball x₀ (min r₀ (1 / ((n : ℝ) + 1)))) ≠ 0 :=
      Measure.IsOpenPosMeasure.open_pos _ isOpen_ball (nonempty_ball.mpr hr_pos)
    have hae : ∀ᵐ x ∂(volume.restrict (ball x₀ (min r₀ (1 / ((n : ℝ) + 1))))),
        0 < (df x).det ∧ compoundMatrix (df x) = M x :=
      (ae_restrict_of_ae_restrict_of_subset hsub hdet).and
        (ae_restrict_of_ae_restrict_of_subset hsub hcomp)
    have hne : (ball x₀ (min r₀ (1 / ((n : ℝ) + 1))) ∩
        {x | 0 < (df x).det ∧ compoundMatrix (df x) = M x}).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have h0 : volume (ball x₀ (min r₀ (1 / ((n : ℝ) + 1)))) = 0 := by
        rw [ae_restrict_iff' measurableSet_ball] at hae
        have hsub_compl : ball x₀ (min r₀ (1 / ((n : ℝ) + 1))) ⊆
            {x | ¬ (0 < (df x).det ∧ compoundMatrix (df x) = M x)} := by
          intro x hx hgood
          have : x ∈ (∅ : Set (Fin d → ℝ)) := hempty ▸ ⟨hx, hgood⟩
          exact this
        have hnull : volume (ball x₀ (min r₀ (1 / ((n : ℝ) + 1))) ∩
            {x | ¬ (0 < (df x).det ∧ compoundMatrix (df x) = M x)}) = 0 := by
          rw [ae_iff] at hae
          convert hae using 2
          ext x; simp [and_assoc]
        rwa [Set.inter_eq_left.mpr hsub_compl] at hnull
      exact hpos h0
    rcases hne with ⟨x, hx1, hx2, hx3⟩
    exact ⟨x, hx1, hx2, hx3⟩
  choose xn hxn_ball hxn_det hxn_comp using hseq
  have hxn_mem : ∀ n, xn n ∈ Ω := fun n =>
    hr₀_sub (ball_subset_ball (min_le_left _ _) (hxn_ball n))
  have hxn_tend : Tendsto xn atTop (𝓝 x₀) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases exists_nat_one_div_lt hε with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    have h1 := mem_ball.mp (hxn_ball n)
    calc dist (xn n) x₀ < min r₀ (1 / ((n : ℝ) + 1)) := h1
      _ ≤ 1 / ((n : ℝ) + 1) := min_le_right _ _
      _ ≤ 1 / ((N : ℝ) + 1) := by gcongr
      _ < ε := hN
  have hM_tend : Tendsto (fun n => M (xn n)) atTop (𝓝 (M x₀)) :=
    (hM_contDiff.continuousOn.continuousAt (hΩ.mem_nhds hx₀)).tendsto.comp hxn_tend
  have hMinv_tend : Tendsto (fun n => (M (xn n))⁻¹) atTop (𝓝 (M x₀)⁻¹) :=
    (hM_inv_cont.continuousAt (hΩ.mem_nhds hx₀)).tendsto.comp hxn_tend
  have hA0_exists : ∃ A₀ : Matrix (Fin d) (Fin d) ℝ,
      IsUnit A₀.det ∧ compoundMatrix (k := k) A₀ = M x₀ := by
    have hf1 : Tendsto (fun n => ∑ I, ∑ J, (compoundMatrix (k := k) (df (xn n)) I J) ^ 2) atTop
        (𝓝 (∑ I, ∑ J, (M x₀ I J) ^ 2)) := by
      simp_rw [hxn_comp]
      exact tendsto_finsetSum _ fun I _ => tendsto_finsetSum _ fun J _ =>
        (((matrixEntryCLM I J).continuous.tendsto (M x₀)).comp hM_tend).pow 2
    have hf2 : Tendsto (fun n => ∑ I, ∑ J, (compoundMatrix (k := k) (df (xn n))⁻¹ I J) ^ 2) atTop
        (𝓝 (∑ I, ∑ J, ((M x₀)⁻¹ I J) ^ 2)) := by
      have heq : ∀ n, compoundMatrix (k := k) (df (xn n))⁻¹ = (M (xn n))⁻¹ := fun n => by
        rw [compoundMatrix_inv (isUnit_iff_ne_zero.mpr (hxn_det n).ne'), hxn_comp n]
      simp_rw [heq]
      exact tendsto_finsetSum _ fun I _ => tendsto_finsetSum _ fun J _ =>
        (((matrixEntryCLM I J).continuous.tendsto (M x₀)⁻¹).comp hMinv_tend).pow 2
    rcases hf1.bddAbove_range with ⟨C₁, hC₁⟩
    rcases hf2.bddAbove_range with ⟨C₂, hC₂⟩
    have hbdd_df : ∀ n, ∑ i, ∑ j, (df (xn n) i j) ^ 2 ≤ (d : ℝ) * max 1 ((C₁ * C₂) ^ k * C₁) :=
      fun n => frobenius_bound_of_compoundMatrix hk1 hk2 (isUnit_iff_ne_zero.mpr (hxn_det n).ne')
        (hC₁ ⟨n, rfl⟩) (hC₂ ⟨n, rfl⟩)
    have hbdd_dfinv : ∀ n, ∑ i, ∑ j, ((df (xn n))⁻¹ i j) ^ 2 ≤ (d : ℝ) * max 1 ((C₂ * C₁) ^ k * C₂) := by
      intro n
      have hunit_inv : IsUnit (df (xn n))⁻¹.det := by
        rw [Matrix.det_nonsing_inv]
        exact (isUnit_iff_ne_zero.mpr (hxn_det n).ne').ringInverse
      have hinv_inv : ((df (xn n))⁻¹)⁻¹ = df (xn n) :=
        Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hxn_det n).ne')
      exact frobenius_bound_of_compoundMatrix hk1 hk2 hunit_inv
        (hC₂ ⟨n, rfl⟩) (by rw [hinv_inv]; exact hC₁ ⟨n, rfl⟩)
    let R₁ : ℝ := Real.sqrt (max 0 ((d : ℝ) * max 1 ((C₁ * C₂) ^ k * C₁)))
    let R₂ : ℝ := Real.sqrt (max 0 ((d : ℝ) * max 1 ((C₂ * C₁) ^ k * C₂)))
    let vpair : ℕ → (Fin d × Fin d → ℝ) × (Fin d × Fin d → ℝ) :=
      fun n => (fun p => df (xn n) p.1 p.2, fun p => (df (xn n))⁻¹ p.1 p.2)
    have hmem_pair : ∀ n, vpair n ∈
        closedBall (0 : Fin d × Fin d → ℝ) R₁ ×ˢ closedBall (0 : Fin d × Fin d → ℝ) R₂ := by
      intro n
      constructor <;> rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)] <;>
        intro ⟨i, j⟩
      · rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
        apply Real.sqrt_le_sqrt
        have h1 : (df (xn n) i j) ^ 2 ≤ ∑ i', ∑ j', (df (xn n) i' j') ^ 2 :=
          le_trans (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
            (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
        exact le_trans (le_trans h1 (hbdd_df n)) (le_max_right 0 _)
      · rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
        apply Real.sqrt_le_sqrt
        have h1 : ((df (xn n))⁻¹ i j) ^ 2 ≤ ∑ i', ∑ j', ((df (xn n))⁻¹ i' j') ^ 2 :=
          le_trans (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
            (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
        exact le_trans (le_trans h1 (hbdd_dfinv n)) (le_max_right 0 _)
    have hcomp_prod := (isCompact_closedBall (0 : Fin d × Fin d → ℝ) R₁).prod
      (isCompact_closedBall (0 : Fin d × Fin d → ℝ) R₂)
    rcases hcomp_prod.tendsto_subseq hmem_pair with ⟨⟨u₀, w₀⟩, _, φ, hφ_mono, hφ_tend⟩
    let A₀ : Matrix (Fin d) (Fin d) ℝ := fun i j => u₀ (i, j)
    let B₀ : Matrix (Fin d) (Fin d) ℝ := fun i j => w₀ (i, j)
    have hA_entry : ∀ i j, Tendsto (fun n => df (xn (φ n)) i j) atTop (𝓝 (A₀ i j)) :=
      fun i j => ((continuous_apply (i, j)).comp continuous_fst |>.tendsto (u₀, w₀)).comp hφ_tend
    have hB_entry : ∀ i j, Tendsto (fun n => (df (xn (φ n)))⁻¹ i j) atTop (𝓝 (B₀ i j)) :=
      fun i j => ((continuous_apply (i, j)).comp continuous_snd |>.tendsto (u₀, w₀)).comp hφ_tend
    have hmul1 : A₀ * B₀ = 1 := by
      ext i j
      have h1 : Tendsto (fun n => (df (xn (φ n)) * (df (xn (φ n)))⁻¹) i j) atTop
          (𝓝 ((A₀ * B₀) i j)) := by
        simp only [Matrix.mul_apply]
        exact tendsto_finsetSum _ fun m _ => (hA_entry i m).mul (hB_entry m j)
      have h2 : (fun n => (df (xn (φ n)) * (df (xn (φ n)))⁻¹) i j) =
          fun _ => (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
        funext n
        rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hxn_det (φ n)).ne')]
      rw [h2] at h1
      exact tendsto_nhds_unique h1 tendsto_const_nhds
    have hA0_unit : IsUnit A₀.det :=
      isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one (b := B₀.det)
        (by rw [← Matrix.det_mul, hmul1, Matrix.det_one]))
    have hA0_comp : compoundMatrix (k := k) A₀ = M x₀ := by
      ext I J
      have h1 : Tendsto (fun n => compoundMatrix (k := k) (df (xn (φ n))) I J) atTop
          (𝓝 (compoundMatrix (k := k) A₀ I J)) := by
        simp only [compoundMatrix, Matrix.det_apply]
        exact tendsto_finsetSum _ fun σ _ =>
          Tendsto.const_smul (tendsto_finsetProd _ fun r _ => hA_entry (I.1 (σ r)) (J.1 r)) _
      have h2 : Tendsto (fun n => compoundMatrix (k := k) (df (xn (φ n))) I J) atTop (𝓝 (M x₀ I J)) := by
        simp_rw [hxn_comp]
        exact ((hM_smooth I J).continuousOn.continuousAt (hΩ.mem_nhds hx₀)).tendsto.comp
          (hxn_tend.comp hφ_mono.tendsto_atTop)
      exact tendsto_nhds_unique h1 h2
    exact ⟨A₀, hA0_unit, hA0_comp⟩
  rcases hA0_exists with ⟨A₀, hA0_unit, hA0_comp⟩
  -- Step 2: Left inverse L of dΦ_I = fderiv ℝ compoundMatrix 1
  let dΦ := fderiv ℝ (compoundMatrix (d := d) (k := k)) 1
  rcases LinearMap.exists_leftInverse_of_injective dΦ.toLinearMap
    (LinearMap.ker_eq_bot.mpr (fderiv_compoundMatrix_one_injective hk1 hk2)) with ⟨L_lin, hL_lin⟩
  let L : Matrix (MinorIdx d k) (MinorIdx d k) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    L_lin.toContinuousLinearMap
  have hL_left : ∀ H, L (dΦ H) = H := fun H => by
    change (L_lin.comp dΦ.toLinearMap) H = H
    rw [hL_lin]; rfl
  -- Step 3: Local inverses of exp on Matrix (Fin d) (Fin d) ℝ and Matrix (MinorIdx d k) (MinorIdx d k) ℝ
  have hexpD_cd := (NormedSpace.exp_analytic (𝕂 := ℝ) (0 : Matrix (Fin d) (Fin d) ℝ)).contDiffAt (n := ∞)
  have hexpD_fd : HasFDerivAt (NormedSpace.exp : Matrix (Fin d) (Fin d) ℝ → _)
      ((ContinuousLinearEquiv.refl ℝ (Matrix (Fin d) (Fin d) ℝ)) :
        Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ) 0 :=
    hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := Matrix (Fin d) (Fin d) ℝ)
  let logD := hexpD_cd.localInverse hexpD_fd (by simp)
  have hlogD_right := (hexpD_cd.hasStrictFDerivAt' hexpD_fd (by simp)).eventually_right_inverse
  have hlogD_cont := (hexpD_cd.to_localInverse hexpD_fd (by simp)).continuousAt
  have hlogD_one : logD 1 = 0 := by
    simpa [logD, NormedSpace.exp_zero] using hexpD_cd.localInverse_apply_image hexpD_fd (by simp)
  have hexpM_cd := (NormedSpace.exp_analytic (𝕂 := ℝ)
    (0 : Matrix (MinorIdx d k) (MinorIdx d k) ℝ)).contDiffAt (n := ω)
  have hexpM_fd : HasFDerivAt
      (NormedSpace.exp : Matrix (MinorIdx d k) (MinorIdx d k) ℝ → _)
      ((ContinuousLinearEquiv.refl ℝ (Matrix (MinorIdx d k) (MinorIdx d k) ℝ)) :
        Matrix (MinorIdx d k) (MinorIdx d k) ℝ →L[ℝ] Matrix (MinorIdx d k) (MinorIdx d k) ℝ) 0 :=
    hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := Matrix (MinorIdx d k) (MinorIdx d k) ℝ)
  let logM := hexpM_cd.localInverse hexpM_fd (by simp)
  have hlogM_cd := hexpM_cd.to_localInverse hexpM_fd (by simp)
  have hlogM_left := (hexpM_cd.hasStrictFDerivAt' hexpM_fd (by simp)).eventually_left_inverse
  -- Step 4: Define B_mat x = A₀ * exp (L (logM ((M x₀)⁻¹ * M x)))
  let N : (Fin d → ℝ) → Matrix (MinorIdx d k) (MinorIdx d k) ℝ := fun x => (M x₀)⁻¹ * M x
  have hN_x0 : N x₀ = 1 := Matrix.nonsing_inv_mul (M x₀) (isUnit_iff_ne_zero.mpr (hM_inv x₀ hx₀))
  have hN_cdOn : ContDiffOn ℝ ∞ N Ω := contDiffOn_const.mul hM_contDiff
  have hN_cd : ContDiffAt ℝ ∞ N x₀ := hN_cdOn.contDiffAt (hΩ.mem_nhds hx₀)
  let B_mat : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ :=
    fun x => A₀ * NormedSpace.exp (L (logM (N x)))
  -- Step 5: Pick small ball around x₀ where B_mat is ContDiffOn ℝ ∞
  have hlogM_ev_raw := hlogM_cd.eventually (by simp)
  rcases Metric.eventually_nhds_iff.mp hlogM_ev_raw with ⟨ρ_log, hρ_log_pos, hρ_log_prop⟩
  have hB_cd_ev : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ B_mat x := by
    have hN_close_log : ∀ᶠ x in 𝓝 x₀, ∀ I J : MinorIdx d k,
        |N x I J - (1 : Matrix (MinorIdx d k) (MinorIdx d k) ℝ) I J| <
          ρ_log / ((Fintype.card (MinorIdx d k) : ℝ) + 1) := by
      rw [eventually_all]; intro I; rw [eventually_all]; intro J
      have h1 : ContinuousAt (fun x => N x I J) x₀ :=
        (matrixEntryCLM I J).continuous.continuousAt.comp hN_cd.continuousAt
      have h2 := h1.tendsto
      rw [hN_x0] at h2
      have h3 := h2 (Metric.ball_mem_nhds _ (by positivity : 0 < ρ_log / ((Fintype.card (MinorIdx d k) : ℝ) + 1)))
      filter_upwards [h3] with x hx
      simpa [Real.dist_eq] using mem_ball.mp hx
    filter_upwards [hN_close_log, Filter.eventually_of_mem (hΩ.mem_nhds hx₀) fun _ hx => hx] with x hx_close hxΩ
    have hdist_N : dist (N x) (NormedSpace.exp (0 : Matrix (MinorIdx d k) (MinorIdx d k) ℝ)) < ρ_log := by
      rw [NormedSpace.exp_zero]
      have hle : ‖N x - 1‖ ≤ (Fintype.card (MinorIdx d k) : ℝ) * (ρ_log / ((Fintype.card (MinorIdx d k) : ℝ) + 1)) := by
        rw [Matrix.linfty_opNorm_def]
        have hnn : (0 : ℝ) ≤ (Fintype.card (MinorIdx d k) : ℝ) * (ρ_log / ((Fintype.card (MinorIdx d k) : ℝ) + 1)) := by positivity
        change ((Finset.univ.sup fun I => ∑ J : MinorIdx d k, ‖(N x - 1) I J‖₊ : NNReal) : ℝ) ≤ _
        rw [← NNReal.coe_mk _ hnn, NNReal.coe_le_coe]
        refine Finset.sup_le fun I _ => ?_
        rw [← NNReal.coe_le_coe, NNReal.coe_sum, NNReal.coe_mk]
        calc ∑ J : MinorIdx d k, ‖(N x - 1) I J‖
            ≤ ∑ _J : MinorIdx d k, (ρ_log / ((Fintype.card (MinorIdx d k) : ℝ) + 1)) := by
              refine Finset.sum_le_sum fun J _ => ?_
              simpa [Matrix.sub_apply, Real.norm_eq_abs] using (hx_close I J).le
          _ = (Fintype.card (MinorIdx d k) : ℝ) * (ρ_log / ((Fintype.card (MinorIdx d k) : ℝ) + 1)) := by simp
      rw [dist_eq_norm]
      refine lt_of_le_of_lt hle ?_
      rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < (Fintype.card (MinorIdx d k) : ℝ) + 1)]
      nlinarith
    have hx_log : ContDiffAt ℝ ω logM (N x) := hρ_log_prop hdist_N
    have hNx : ContDiffAt ℝ ∞ N x := hN_cdOn.contDiffAt (hΩ.mem_nhds hxΩ)
    have h1 : ContDiffAt ℝ ∞ (fun y => logM (N y)) x := (hx_log.of_le le_top).comp x hNx
    have h2 : ContDiffAt ℝ ∞ (fun y => L (logM (N y))) x := L.contDiff.contDiffAt.comp x h1
    have h3 : ContDiffAt ℝ ∞ (fun y => NormedSpace.exp (L (logM (N y)))) x :=
      (NormedSpace.exp_analytic (𝕂 := ℝ) _).contDiffAt.comp x h2
    exact contDiffAt_const.mul h3
  -- Convert hlogD_right and hlogM_left to entrywise δ > 0
  have hC_ev_entry : ∃ δ > 0, ∀ C : Matrix (Fin d) (Fin d) ℝ,
      (∀ i j : Fin d, |C i j - (1 : Matrix (Fin d) (Fin d) ℝ) i j| < δ) →
      NormedSpace.exp (logD C) = C ∧
      logM (NormedSpace.exp (dΦ (logD C))) = dΦ (logD C) := by
    rcases Metric.eventually_nhds_iff.mp hlogD_right with ⟨δ₁, hδ₁_pos, hδ₁_prop⟩
    rcases Metric.eventually_nhds_iff.mp hlogM_left with ⟨η, hη_pos, hη_prop⟩
    rcases Metric.continuousAt_iff.mp (dΦ.continuous.continuousAt (x := 0)) η hη_pos
      with ⟨η₁, hη₁_pos, hη₁_prop⟩
    rcases Metric.continuousAt_iff.mp hlogD_cont η₁ hη₁_pos with ⟨δ₂, hδ₂_pos, hδ₂_prop⟩
    let δ₀ : ℝ := min δ₁ δ₂
    have hδ₀_pos : 0 < δ₀ := lt_min hδ₁_pos hδ₂_pos
    refine ⟨δ₀ / ((d : ℝ) + 1), by positivity, fun C hC => ?_⟩
    have hdist_C : dist C 1 < δ₀ := by
      have hle : ‖C - 1‖ ≤ (d : ℝ) * (δ₀ / ((d : ℝ) + 1)) := by
        rw [Matrix.linfty_opNorm_def]
        have hnn : (0 : ℝ) ≤ (d : ℝ) * (δ₀ / ((d : ℝ) + 1)) := by positivity
        change ((Finset.univ.sup fun i => ∑ j : Fin d, ‖(C - 1) i j‖₊ : NNReal) : ℝ) ≤ _
        rw [← NNReal.coe_mk ((d : ℝ) * (δ₀ / ((d : ℝ) + 1))) hnn, NNReal.coe_le_coe]
        refine Finset.sup_le fun i _ => ?_
        rw [← NNReal.coe_le_coe, NNReal.coe_sum, NNReal.coe_mk]
        calc ∑ j : Fin d, ‖(C - 1) i j‖
            ≤ ∑ _j : Fin d, (δ₀ / ((d : ℝ) + 1)) := by
              refine Finset.sum_le_sum fun j _ => ?_
              simpa [Matrix.sub_apply, Real.norm_eq_abs] using (hC i j).le
          _ = (d : ℝ) * (δ₀ / ((d : ℝ) + 1)) := by simp
      rw [dist_eq_norm]
      refine lt_of_le_of_lt hle ?_
      rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < (d : ℝ) + 1)]
      nlinarith
    refine ⟨?_, ?_⟩
    · exact hδ₁_prop (by simpa [NormedSpace.exp_zero] using lt_of_lt_of_le hdist_C (min_le_left _ _))
    · have h2 := hδ₂_prop (by simpa [NormedSpace.exp_zero] using lt_of_lt_of_le hdist_C (min_le_right _ _))
      have hlogD_lt : dist (logD C) 0 < η₁ := by
        simpa [logD, NormedSpace.exp_zero, hlogD_one] using h2
      have hdΦ_lt : dist (dΦ (logD C)) 0 < η := by
        simpa [map_zero] using hη₁_prop hlogD_lt
      exact hη_prop hdΦ_lt
  rcases hC_ev_entry with ⟨δ, hδ_pos, hδ_prop⟩
  rcases tendsto_pm_one_of_compoundMatrix_tendsto_one hk1 hk2 δ hδ_pos with ⟨ρ, hρ_pos, hρ_prop⟩
  have hN_ev : ∀ᶠ x in 𝓝 x₀, ∀ I J : MinorIdx d k,
      |N x I J - (1 : Matrix (MinorIdx d k) (MinorIdx d k) ℝ) I J| < ρ := by
    rw [eventually_all]
    intro I
    rw [eventually_all]
    intro J
    have h1 : ContinuousAt (fun x => N x I J) x₀ :=
      (matrixEntryCLM I J).continuous.continuousAt.comp hN_cd.continuousAt
    have h2 := h1.tendsto
    rw [hN_x0] at h2
    have h3 := h2 (Metric.ball_mem_nhds _ hρ_pos)
    filter_upwards [h3] with x hx
    simpa [Real.dist_eq] using mem_ball.mp hx
  have hball_ev : ∀ᶠ x in 𝓝 x₀, x ∈ Ω ∧ ContDiffAt ℝ ∞ B_mat x ∧
      (∀ I J : MinorIdx d k, |N x I J - (1 : Matrix (MinorIdx d k) (MinorIdx d k) ℝ) I J| < ρ) :=
    (Filter.eventually_of_mem (hΩ.mem_nhds hx₀) fun _ hx => hx).and (hB_cd_ev.and hN_ev)
  rcases Metric.eventually_nhds_iff.mp hball_ev with ⟨r, hr_pos, hr_prop⟩
  refine ⟨r, B_mat, hr_pos, fun x hx => (hr_prop hx).1, ?_, ?_, ?_⟩
  · exact fun a b => (contDiff_matrixEntry a b).comp_contDiffOn
      (fun x hx => (hr_prop hx).2.1.contDiffWithinAt)
  · intro x _
    simp only [B_mat, Matrix.det_mul]
    have hexp_unit : IsUnit (NormedSpace.exp (L (logM (N x)))).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp _)
    exact hA0_unit.mul hexp_unit
  · have hsub : ball x₀ r ⊆ Ω := fun x hx => (hr_prop hx).1
    have hae := (ae_restrict_of_ae_restrict_of_subset hsub hdet).and
      (ae_restrict_of_ae_restrict_of_subset hsub hcomp)
    filter_upwards [hae, self_mem_ae_restrict measurableSet_ball] with x ⟨hx_det, hx_comp⟩ hx_ball
    have hx_N : ∀ I J : MinorIdx d k, |N x I J - (1 : Matrix (MinorIdx d k) (MinorIdx d k) ℝ) I J| < ρ :=
      (hr_prop hx_ball).2.2
    let C := A₀⁻¹ * df x
    have hC_unit : IsUnit C.det := by
      simp only [C, Matrix.det_mul, Matrix.det_nonsing_inv]
      exact hA0_unit.ringInverse.mul (isUnit_iff_ne_zero.mpr hx_det.ne')
    have hC_comp : compoundMatrix (k := k) C = N x := by
      simp only [C, N, compoundMatrix_mul, compoundMatrix_inv hA0_unit, hA0_comp, hx_comp]
    have hC_close : (∀ i j : Fin d, |C i j - (1 : Matrix (Fin d) (Fin d) ℝ) i j| < δ) ∨
        (∀ i j : Fin d, |C i j - (-1 : Matrix (Fin d) (Fin d) ℝ) i j| < δ) :=
      hρ_prop C hC_unit (by simpa [hC_comp] using hx_N)
    rcases hC_close with hpos | hneg
    · left
      rcases hδ_prop C hpos with ⟨hexp_C, hlogM_C⟩
      have hB_eq : B_mat x = A₀ * C := by
        simp only [B_mat]
        congr 1
        rw [← hC_comp, ← hexp_C, compoundMatrix_exp, hlogM_C, hL_left, hexp_C]
      rw [hB_eq]
      simp [C, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv A₀ hA0_unit]
    · right
      have hneg_close : ∀ i j : Fin d, |(-C) i j - (1 : Matrix (Fin d) (Fin d) ℝ) i j| < δ := by
        intro i j
        have h1 : (-C) i j - (1 : Matrix (Fin d) (Fin d) ℝ) i j =
            -(C i j - (-1 : Matrix (Fin d) (Fin d) ℝ) i j) := by
          simp [Matrix.neg_apply]
          ring
        rw [h1, abs_neg]
        exact hneg i j
      rcases hδ_prop (-C) hneg_close with ⟨hexp_C, hlogM_C⟩
      have hB_eq : B_mat x = A₀ * (-C) := by
        simp only [B_mat]
        congr 1
        have hcomp_neg : compoundMatrix (k := k) (-C) = N x := by
          rw [compoundMatrix_neg hk_even, hC_comp]
        rw [← hcomp_neg, ← hexp_C, compoundMatrix_exp, hlogM_C, hL_left, hexp_C]
      rw [hB_eq]
      simp [C, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv A₀ hA0_unit]

end OperatorNorm2

/-! Section 5: Curl-free weak derivative of `ε` and mollification -/

section PDE

open scoped Classical

lemma contDiff_mul_indicator_of_tsupport_subset {d : ℕ} {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    {g ψ : (Fin d → ℝ) → ℝ} (hg : ContDiffOn ℝ ∞ g U) (hψ : ContDiff ℝ ∞ ψ)
    (htsupp : tsupport ψ ⊆ U) :
    ContDiff ℝ ∞ (fun x => (if x ∈ U then g x else 0) * ψ x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · have h1 : ContDiffAt ℝ ∞ (fun y => g y * ψ y) x :=
      (hg.contDiffAt (hU.mem_nhds hx)).mul hψ.contDiffAt
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hx] with y hy
    simp [hy]
  · have hx_not : x ∉ tsupport ψ := fun h => hx (htsupp h)
    have hopen : IsOpen (tsupport ψ)ᶜ := (isClosed_tsupport ψ).isOpen_compl
    have h0 : ContDiffAt ℝ ∞ (fun _ : Fin d → ℝ => (0 : ℝ)) x := contDiffAt_const
    refine h0.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hx_not] with y hy
    have hψ0 : ψ y = 0 := image_eq_zero_of_notMem_tsupport hy
    simp [hψ0]

lemma tsupport_fderiv_apply_subset {d : ℕ} (φ : (Fin d → ℝ) → ℝ) (v : Fin d → ℝ) :
    tsupport (fun x => fderiv ℝ φ x v) ⊆ tsupport φ := by
  apply closure_minimal _ (isClosed_tsupport φ)
  intro x hx
  by_contra hx_not
  have hopen : IsOpen (tsupport φ)ᶜ := (isClosed_tsupport φ).isOpen_compl
  have hzero : φ =ᶠ[𝓝 x] 0 := by
    filter_upwards [hopen.mem_nhds hx_not] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  have hfd : fderiv ℝ φ x = 0 := by
    rw [hzero.fderiv_eq]
    exact (hasFDerivAt_const (0 : ℝ) x).fderiv
  exact hx (by simp [hfd])

lemma weak_curl_zero {d : ℕ} {Ω : Set (Fin d → ℝ)}
    {f : (Fin d → ℝ) → (Fin d → ℝ)}
    {df : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    (hweak : ∀ (r i : Fin d) (φ : (Fin d → ℝ) → ℝ),
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ x in Ω, f x r * fderiv ℝ φ x (Pi.single i (1 : ℝ)) =
        -∫ x in Ω, df x r i * φ x)
    (r i j : Fin d) (φ : (Fin d → ℝ) → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hφ_cs : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ Ω) :
    ∫ x in Ω, df x r i * fderiv ℝ φ x (Pi.single j (1 : ℝ)) =
      ∫ x in Ω, df x r j * fderiv ℝ φ x (Pi.single i (1 : ℝ)) := by
  let ψj : (Fin d → ℝ) → ℝ := fun x => fderiv ℝ φ x (Pi.single j (1 : ℝ))
  let ψi : (Fin d → ℝ) → ℝ := fun x => fderiv ℝ φ x (Pi.single i (1 : ℝ))
  have hψj_cd : ContDiff ℝ ∞ ψj :=
    (ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))).contDiff.comp
      (hφ.fderiv_right (by simp))
  have hψi_cd : ContDiff ℝ ∞ ψi :=
    (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).contDiff.comp
      (hφ.fderiv_right (by simp))
  have hψj_sub : tsupport ψj ⊆ Ω := (tsupport_fderiv_apply_subset φ _).trans hφ_sub
  have hψi_sub : tsupport ψi ⊆ Ω := (tsupport_fderiv_apply_subset φ _).trans hφ_sub
  have hψj_cs : HasCompactSupport ψj :=
    HasCompactSupport.of_support_subset_isCompact hφ_cs
      (subset_closure.trans (tsupport_fderiv_apply_subset φ _))
  have hψi_cs : HasCompactSupport ψi :=
    HasCompactSupport.of_support_subset_isCompact hφ_cs
      (subset_closure.trans (tsupport_fderiv_apply_subset φ _))
  have h1 := hweak r i ψj hψj_cd hψj_cs hψj_sub
  have h2 := hweak r j ψi hψi_cd hψi_cs hψi_sub
  have hsymm : ∀ x : Fin d → ℝ,
      fderiv ℝ ψj x (Pi.single i (1 : ℝ)) = fderiv ℝ ψi x (Pi.single j (1 : ℝ)) := by
    intro x
    have hf1 : ∀ y, HasFDerivAt φ (fderiv ℝ φ y) y :=
      fun y => (hφ.differentiable (by simp) y).hasFDerivAt
    have hf2 : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) x) x :=
      ((hφ.fderiv_right (m := (1 : ℕ∞)) (by exact_mod_cast (le_top : (1 : ℕ∞) + 1 ≤ ⊤))).differentiable one_ne_zero x).hasFDerivAt
    have hsym := second_derivative_symmetric hf1 hf2 (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ))
    have hL1 : HasFDerivAt ψj
        ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))).comp (fderiv ℝ (fderiv ℝ φ) x)) x := by
      simpa [Function.comp_def, ψj] using
        ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))).hasFDerivAt (x := fderiv ℝ φ x)).comp x hf2
    have hL2 : HasFDerivAt ψi
        ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).comp (fderiv ℝ (fderiv ℝ φ) x)) x := by
      simpa [Function.comp_def, ψi] using
        ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).hasFDerivAt (x := fderiv ℝ φ x)).comp x hf2
    rw [hL1.fderiv, hL2.fderiv]
    simpa using hsym
  have heq_int : ∫ x in Ω, f x r * fderiv ℝ ψj x (Pi.single i (1 : ℝ)) =
      ∫ x in Ω, f x r * fderiv ℝ ψi x (Pi.single j (1 : ℝ)) := by
    congr 1; ext x; rw [hsymm x]
  linarith

set_option maxHeartbeats 1600000 in
lemma sign_ae_const_on_half_ball {d : ℕ} (hd : 3 ≤ d) {p : ℝ} (hp : 1 ≤ p)
    {Ω : Set (Fin d → ℝ)}
    {f : (Fin d → ℝ) → (Fin d → ℝ)}
    {df : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    (hdf_lp : ∀ r i : Fin d, MemLp (fun x => df x r i) (ENNReal.ofReal p) (volume.restrict Ω))
    (hweak : ∀ (r i : Fin d) (φ : (Fin d → ℝ) → ℝ),
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ x in Ω, f x r * fderiv ℝ φ x (Pi.single i (1 : ℝ)) =
        -∫ x in Ω, df x r i * φ x)
    {x₀ : Fin d → ℝ} {r : ℝ} (hr : 0 < r) (hball_sub : ball x₀ r ⊆ Ω)
    {B_mat : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    (hB_entry_cd : ∀ a b : Fin d, ContDiffOn ℝ ∞ (fun x => B_mat x a b) (ball x₀ r))
    (hB_unit : ∀ x ∈ ball x₀ r, IsUnit (B_mat x).det)
    (hdf_pm : ∀ᵐ x ∂(volume.restrict (ball x₀ r)), df x = B_mat x ∨ df x = -B_mat x) :
    ∃ c : ℝ, (c = 1 ∨ c = -1) ∧
      ∀ᵐ x ∂(volume.restrict (ball x₀ (r / 2))), df x = c • B_mat x := by
  let B := ball x₀ r
  have hB_open : IsOpen B := isOpen_ball
  have hBdet_cd : ContDiffOn ℝ ∞ (fun x => (B_mat x).det) B := by
    simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun s _ =>
      hB_entry_cd (σ s) s)
  let B_inv : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ := fun x => (B_mat x)⁻¹
  have hBinv_entry_cd : ∀ a b : Fin d, ContDiffOn ℝ ∞ (fun x => B_inv x a b) B := by
    intro a b
    have heq : (fun x => B_inv x a b) = fun x => ((B_mat x).det)⁻¹ * (B_mat x).adjugate a b := by
      ext x
      simp [B_inv, Matrix.inv_def, Ring.inverse_eq_inv', smul_eq_mul]
    rw [heq]
    refine (hBdet_cd.inv fun x hx => (hB_unit x hx).ne_zero).mul ?_
    simp only [Matrix.adjugate_apply, Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    refine ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun s _ => ?_)
    by_cases h : σ s = b
    · simp [Matrix.updateRow_apply, h]; exact contDiffOn_const
    · simp [Matrix.updateRow_apply, h]; exact hB_entry_cd (σ s) s
  -- Define ε(x) = if x ∈ B then (B_inv x * df x) 0 0 else 0
  let i0 : Fin d := ⟨0, by omega⟩
  let ε : (Fin d → ℝ) → ℝ := fun x => if x ∈ B then (B_inv x * df x) i0 i0 else 0
  have hε_pm : ∀ᵐ x ∂(volume.restrict B), ε x = 1 ∨ ε x = -1 := by
    filter_upwards [hdf_pm, self_mem_ae_restrict measurableSet_ball] with x hx hxB
    simp only [ε, if_pos hxB, B_inv]
    rcases hx with hpos | hneg
    · left
      rw [hpos, Matrix.nonsing_inv_mul _ (hB_unit x hxB)]
      simp
    · right
      rw [hneg, Matrix.mul_neg, Matrix.nonsing_inv_mul _ (hB_unit x hxB)]
      simp
  have hdf_eq_ε : ∀ᵐ x ∂(volume.restrict B), df x = ε x • B_mat x := by
    filter_upwards [hdf_pm, self_mem_ae_restrict measurableSet_ball] with x hx hxB
    simp only [ε, if_pos hxB, B_inv]
    rcases hx with hpos | hneg
    · rw [hpos, Matrix.nonsing_inv_mul _ (hB_unit x hxB)]
      simp
    · rw [hneg, Matrix.mul_neg, Matrix.nonsing_inv_mul _ (hB_unit x hxB)]
      simp
  have hε_meas : AEStronglyMeasurable ε volume := by
    have hmeas_B : AEStronglyMeasurable (fun x => (B_inv x * df x) i0 i0) (volume.restrict B) := by
      simp only [Matrix.mul_apply]
      refine Finset.aestronglyMeasurable_fun_sum _ fun m _ => ?_
      have h1 : AEStronglyMeasurable (fun x => B_inv x i0 m) (volume.restrict B) :=
        (hBinv_entry_cd i0 m).continuousOn.aestronglyMeasurable measurableSet_ball
      have h2 : AEStronglyMeasurable (fun x => df x m i0) (volume.restrict B) :=
        (hdf_lp m i0).aestronglyMeasurable.mono_measure (Measure.restrict_mono hball_sub le_rfl)
      exact h1.mul h2
    have hind : ε = B.indicator (fun x => (B_inv x * df x) i0 i0) := by
      ext x; simp [ε, Set.indicator]
    rw [hind]
    exact (aestronglyMeasurable_indicator_iff measurableSet_ball).mpr hmeas_B
  have hε_bound : ∀ᵐ x ∂volume, ‖ε x‖ ≤ 1 := by
    have h1 : ∀ᵐ x ∂(volume.restrict B), ‖ε x‖ ≤ 1 := by
      filter_upwards [hε_pm] with x hx
      rcases hx with h | h <;> simp [h]
    rw [ae_restrict_iff' measurableSet_ball] at h1
    filter_upwards [h1] with x hx
    by_cases hxB : x ∈ B
    · exact hx hxB
    · simp [ε, hxB]
  have hε_locint : LocallyIntegrable ε volume := by
    intro x
    refine ⟨closedBall x 1, closedBall_mem_nhds x zero_lt_one, ?_⟩
    have hconst : IntegrableOn (fun _ : Fin d → ℝ => (1 : ℝ)) (closedBall x 1) volume :=
      integrableOn_const (measure_closedBall_lt_top.ne)
    exact hconst.mono' (hε_meas.mono_measure Measure.restrict_le_self) (ae_restrict_of_ae hε_bound)
  -- Weak derivative of ε on B: for each j, pick i ≠ j and compute g_j
  have hex_ne : ∀ j : Fin d, ∃ i : Fin d, i ≠ j := by
    intro j
    by_cases hj : j = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, by rw [hj]; simp [Fin.ext_iff]⟩
    · exact ⟨⟨0, by omega⟩, Ne.symm hj⟩
  choose idx_other hidx_ne using hex_ne
  let g : Fin d → (Fin d → ℝ) → ℝ := fun j x =>
    let i := idx_other j
    ∑ m : Fin d,
      (B_mat x m i * fderiv ℝ (fun y => B_inv y i m) x (Pi.single j (1 : ℝ)) -
       B_mat x m j * fderiv ℝ (fun y => B_inv y i m) x (Pi.single i (1 : ℝ)))
  have hg_cont : ∀ j : Fin d, ContinuousOn (g j) B := by
    intro j
    refine continuousOn_finsetSum _ fun m _ => ContinuousOn.sub ?_ ?_
    · refine (hB_entry_cd m (idx_other j)).continuousOn.mul ?_
      intro x hx
      have hcd := (hBinv_entry_cd (idx_other j) m).contDiffAt (hB_open.mem_nhds hx)
      exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))).contDiff.contDiffAt.comp x
        (hcd.fderiv_right (m := (1 : ℕ∞)) (by exact_mod_cast (le_top : (1 : ℕ∞) + 1 ≤ ⊤)))).continuousAt.continuousWithinAt
    · refine (hB_entry_cd m j).continuousOn.mul ?_
      intro x hx
      have hcd := (hBinv_entry_cd (idx_other j) m).contDiffAt (hB_open.mem_nhds hx)
      exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single (idx_other j) (1 : ℝ))).contDiff.contDiffAt.comp x
        (hcd.fderiv_right (m := (1 : ℕ∞)) (by exact_mod_cast (le_top : (1 : ℕ∞) + 1 ≤ ⊤)))).continuousAt.continuousWithinAt
  -- Weak derivative identity for ε:
  have hε_weak : ∀ (j : Fin d) (ψ : (Fin d → ℝ) → ℝ),
      ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
      ∫ x, ε x * fderiv ℝ ψ x (Pi.single j (1 : ℝ)) =
        -∫ x, (if x ∈ B then ε x * g j x else 0) * ψ x := by
    intro j ψ hψ hψ_cs hψ_sub
    let i := idx_other j
    have hij : i ≠ j := hidx_ne j
    have hcurl_m : ∀ m : Fin d,
        ∫ x in B, ε x * B_mat x m i *
          fderiv ℝ (fun y => (if y ∈ B then B_inv y i m else 0) * ψ y) x (Pi.single j (1 : ℝ)) =
        ∫ x in B, ε x * B_mat x m j *
          fderiv ℝ (fun y => (if y ∈ B then B_inv y i m else 0) * ψ y) x (Pi.single i (1 : ℝ)) := by
      intro m
      let φm : (Fin d → ℝ) → ℝ := fun y => (if y ∈ B then B_inv y i m else 0) * ψ y
      have hφm_cd : ContDiff ℝ ∞ φm :=
        contDiff_mul_indicator_of_tsupport_subset hB_open (hBinv_entry_cd i m) hψ hψ_sub
      have hφm_supp : tsupport φm ⊆ tsupport ψ := by
        apply closure_minimal _ (isClosed_tsupport ψ)
        intro y hy
        exact subset_closure (fun h0 => hy (by simp [φm, h0]))
      have hφm_cs : HasCompactSupport φm :=
        HasCompactSupport.of_support_subset_isCompact hψ_cs (subset_closure.trans hφm_supp)
      have hcurl := weak_curl_zero hweak m i j φm hφm_cd hφm_cs (hφm_supp.trans (hψ_sub.trans hball_sub))
      have hres_j : ∫ x in Ω, df x m i * fderiv ℝ φm x (Pi.single j (1 : ℝ)) =
          ∫ x in B, df x m i * fderiv ℝ φm x (Pi.single j (1 : ℝ)) := by
        have hcompl : ∀ x, x ∉ B → df x m i * fderiv ℝ φm x (Pi.single j (1 : ℝ)) = 0 := by
          intro x hx
          have hx_not : x ∉ tsupport (fun y => fderiv ℝ φm y (Pi.single j (1 : ℝ))) :=
            fun h => hx (hψ_sub (hφm_supp (tsupport_fderiv_apply_subset φm _ h)))
          simp [image_eq_zero_of_notMem_tsupport hx_not]
        exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hcompl x (fun h => hx (hball_sub h))).trans
          (setIntegral_eq_integral_of_forall_compl_eq_zero hcompl).symm
      have hres_i : ∫ x in Ω, df x m j * fderiv ℝ φm x (Pi.single i (1 : ℝ)) =
          ∫ x in B, df x m j * fderiv ℝ φm x (Pi.single i (1 : ℝ)) := by
        have hcompl : ∀ x, x ∉ B → df x m j * fderiv ℝ φm x (Pi.single i (1 : ℝ)) = 0 := by
          intro x hx
          have hx_not : x ∉ tsupport (fun y => fderiv ℝ φm y (Pi.single i (1 : ℝ))) :=
            fun h => hx (hψ_sub (hφm_supp (tsupport_fderiv_apply_subset φm _ h)))
          simp [image_eq_zero_of_notMem_tsupport hx_not]
        exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hcompl x (fun h => hx (hball_sub h))).trans
          (setIntegral_eq_integral_of_forall_compl_eq_zero hcompl).symm
      rw [hres_j, hres_i] at hcurl
      have hae_j : (fun x => df x m i * fderiv ℝ φm x (Pi.single j (1 : ℝ))) =ᵐ[volume.restrict B]
          (fun x => ε x * B_mat x m i * fderiv ℝ φm x (Pi.single j (1 : ℝ))) := by
        filter_upwards [hdf_eq_ε] with x hx
        rw [hx]; simp
      have hae_i : (fun x => df x m j * fderiv ℝ φm x (Pi.single i (1 : ℝ))) =ᵐ[volume.restrict B]
          (fun x => ε x * B_mat x m j * fderiv ℝ φm x (Pi.single i (1 : ℝ))) := by
        filter_upwards [hdf_eq_ε] with x hx
        rw [hx]; simp
      rw [← integral_congr_ae hae_j, ← integral_congr_ae hae_i]
      exact hcurl
    -- Product rule on B for φm
    have hprod_rule : ∀ (m l : Fin d) (x : Fin d → ℝ), x ∈ B →
        fderiv ℝ (fun y => (if y ∈ B then B_inv y i m else 0) * ψ y) x (Pi.single l (1 : ℝ)) =
        fderiv ℝ (fun y => B_inv y i m) x (Pi.single l (1 : ℝ)) * ψ x +
        B_inv x i m * fderiv ℝ ψ x (Pi.single l (1 : ℝ)) := by
      intro m l x hx
      have hev : (fun y => (if y ∈ B then B_inv y i m else 0) * ψ y) =ᶠ[𝓝 x]
          (fun y => B_inv y i m * ψ y) := by
        filter_upwards [hB_open.mem_nhds hx] with y hy; simp [hy]
      rw [hev.fderiv_eq]
      have hd1 : HasFDerivAt (fun y => B_inv y i m) (fderiv ℝ (fun y => B_inv y i m) x) x :=
        ((hBinv_entry_cd i m).contDiffAt (hB_open.mem_nhds hx)).differentiableAt (by simp) |>.hasFDerivAt
      have hd2 : HasFDerivAt ψ (fderiv ℝ ψ x) x := (hψ.differentiable (by simp) x).hasFDerivAt
      have hmul := (hd1.mul hd2).fderiv
      change fderiv ℝ (fun y => B_inv y i m * ψ y) x = _ at hmul
      rw [hmul]
      simp [add_comm, mul_comm]
    -- Integrability of each term on B (since ψ has compact support inside B and |ε| ≤ 1)
    have hint_term : ∀ (h : (Fin d → ℝ) → ℝ), ContinuousOn h B →
        IntegrableOn (fun x => ε x * h x * ψ x) B volume := by
      intro h hh
      have hcs : HasCompactSupport (fun x => (if x ∈ B then h x else 0) * ψ x) :=
        HasCompactSupport.of_support_subset_isCompact hψ_cs (fun x hx => subset_closure fun h0 => hx (by simp [h0]))
      have hcont : Continuous (fun x => (if x ∈ B then h x else 0) * ψ x) := by
        rw [continuous_iff_continuousAt]
        intro x
        by_cases hx : x ∈ B
        · refine ((hh.continuousAt (hB_open.mem_nhds hx)).mul hψ.continuous.continuousAt).congr ?_
          filter_upwards [hB_open.mem_nhds hx] with y hy; simp [hy]
        · have hx_not : x ∉ tsupport ψ := fun h => hx (hψ_sub h)
          refine (continuousAt_const (y := (0 : ℝ))).congr ?_
          filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hx_not] with y hy
          simp [image_eq_zero_of_notMem_tsupport hy]
      have hint_hψ : IntegrableOn (fun x => h x * ψ x) B volume := by
        have h1 : IntegrableOn (fun x => (if x ∈ B then h x else 0) * ψ x) B volume :=
          (hcont.integrable_of_hasCompactSupport hcs).integrableOn
        refine h1.congr_fun (fun x hx => by simp [hx]) measurableSet_ball
      have hmeas : AEStronglyMeasurable (fun x => ε x * h x * ψ x) (volume.restrict B) := by
        have : (fun x => ε x * h x * ψ x) = fun x => ε x * (h x * ψ x) := by ext x; ring
        rw [this]
        exact (hε_meas.mono_measure Measure.restrict_le_self).mul hint_hψ.aestronglyMeasurable
      refine hint_hψ.norm.mono' hmeas ?_
      filter_upwards [ae_restrict_of_ae hε_bound] with x hx
      rw [mul_assoc, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) hx
    have hint_dψ : ∀ (l : Fin d) (h : (Fin d → ℝ) → ℝ), ContinuousOn h B →
        IntegrableOn (fun x => ε x * h x * fderiv ℝ ψ x (Pi.single l (1 : ℝ))) B volume := by
      intro l h hh
      let ψ' := fun x => fderiv ℝ ψ x (Pi.single l (1 : ℝ))
      have hψ'_cd : ContDiff ℝ ∞ ψ' :=
        (ContinuousLinearMap.apply ℝ ℝ (Pi.single l (1 : ℝ))).contDiff.comp (hψ.fderiv_right (by simp))
      have hψ'_sub : tsupport ψ' ⊆ B := (tsupport_fderiv_apply_subset ψ _).trans hψ_sub
      have hψ'_cs : HasCompactSupport ψ' :=
        HasCompactSupport.of_support_subset_isCompact hψ_cs
          (subset_closure.trans (tsupport_fderiv_apply_subset ψ _))
      have hcont : Continuous (fun x => (if x ∈ B then h x else 0) * ψ' x) := by
        rw [continuous_iff_continuousAt]
        intro x
        by_cases hx : x ∈ B
        · refine ((hh.continuousAt (hB_open.mem_nhds hx)).mul hψ'_cd.continuous.continuousAt).congr ?_
          filter_upwards [hB_open.mem_nhds hx] with y hy; simp [hy]
        · have hx_not : x ∉ tsupport ψ' := fun h => hx (hψ'_sub h)
          refine (continuousAt_const (y := (0 : ℝ))).congr ?_
          filter_upwards [(isClosed_tsupport ψ').isOpen_compl.mem_nhds hx_not] with y hy
          simp [image_eq_zero_of_notMem_tsupport hy]
      have hcs : HasCompactSupport (fun x => (if x ∈ B then h x else 0) * ψ' x) :=
        HasCompactSupport.of_support_subset_isCompact hψ'_cs (fun x hx => subset_closure fun h0 => hx (by simp [h0]))
      have hint_hψ' : IntegrableOn (fun x => h x * ψ' x) B volume :=
        (hcont.integrable_of_hasCompactSupport hcs).integrableOn.congr_fun
          (fun x hx => by simp [hx]) measurableSet_ball
      have hmeas : AEStronglyMeasurable (fun x => ε x * h x * ψ' x) (volume.restrict B) := by
        have : (fun x => ε x * h x * ψ' x) = fun x => ε x * (h x * ψ' x) := by ext x; ring
        rw [this]
        exact (hε_meas.mono_measure Measure.restrict_le_self).mul hint_hψ'.aestronglyMeasurable
      refine hint_hψ'.norm.mono' hmeas ?_
      filter_upwards [ae_restrict_of_ae hε_bound] with x hx
      rw [mul_assoc, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) hx
    -- Sum hcurl_m over m : Fin d
    have hsum_eq : ∑ m : Fin d,
        ∫ x in B, ε x * B_mat x m i *
          (fderiv ℝ (fun y => B_inv y i m) x (Pi.single j (1 : ℝ)) * ψ x +
           B_inv x i m * fderiv ℝ ψ x (Pi.single j (1 : ℝ))) =
        ∑ m : Fin d,
        ∫ x in B, ε x * B_mat x m j *
          (fderiv ℝ (fun y => B_inv y i m) x (Pi.single i (1 : ℝ)) * ψ x +
           B_inv x i m * fderiv ℝ ψ x (Pi.single i (1 : ℝ))) := by
      have h1 : ∀ m, ∫ x in B, ε x * B_mat x m i *
          fderiv ℝ (fun y => (if y ∈ B then B_inv y i m else 0) * ψ y) x (Pi.single j (1 : ℝ)) =
          ∫ x in B, ε x * B_mat x m i *
          (fderiv ℝ (fun y => B_inv y i m) x (Pi.single j (1 : ℝ)) * ψ x +
           B_inv x i m * fderiv ℝ ψ x (Pi.single j (1 : ℝ))) := fun m =>
        setIntegral_congr_fun measurableSet_ball fun x hx => by rw [hprod_rule m j x hx]
      have h2 : ∀ m, ∫ x in B, ε x * B_mat x m j *
          fderiv ℝ (fun y => (if y ∈ B then B_inv y i m else 0) * ψ y) x (Pi.single i (1 : ℝ)) =
          ∫ x in B, ε x * B_mat x m j *
          (fderiv ℝ (fun y => B_inv y i m) x (Pi.single i (1 : ℝ)) * ψ x +
           B_inv x i m * fderiv ℝ ψ x (Pi.single i (1 : ℝ))) := fun m =>
        setIntegral_congr_fun measurableSet_ball fun x hx => by rw [hprod_rule m i x hx]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← h1 m, ← h2 m]
      exact hcurl_m m
    -- Pull sum inside integral on both sides
    have hint_lhs : ∀ m : Fin d, IntegrableOn (fun x => ε x * B_mat x m i *
        (fderiv ℝ (fun y => B_inv y i m) x (Pi.single j (1 : ℝ)) * ψ x +
         B_inv x i m * fderiv ℝ ψ x (Pi.single j (1 : ℝ)))) B volume := by
      intro m
      have hrewrite : (fun x => ε x * B_mat x m i *
          (fderiv ℝ (fun y => B_inv y i m) x (Pi.single j (1 : ℝ)) * ψ x +
           B_inv x i m * fderiv ℝ ψ x (Pi.single j (1 : ℝ)))) =
          fun x => ε x * (B_mat x m i * fderiv ℝ (fun y => B_inv y i m) x (Pi.single j (1 : ℝ))) * ψ x +
            ε x * (B_mat x m i * B_inv x i m) * fderiv ℝ ψ x (Pi.single j (1 : ℝ)) := by
        ext x; ring
      rw [hrewrite]
      refine (hint_term _ ((hB_entry_cd m i).continuousOn.mul ?_)).add
        (hint_dψ j _ ((hB_entry_cd m i).continuousOn.mul (hBinv_entry_cd i m).continuousOn))
      intro x hx
      have hcd := (hBinv_entry_cd i m).contDiffAt (hB_open.mem_nhds hx)
      exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))).contDiff.contDiffAt.comp x
        (hcd.fderiv_right (m := (1 : ℕ∞)) (by exact_mod_cast (le_top : (1 : ℕ∞) + 1 ≤ ⊤)))).continuousAt.continuousWithinAt
    have hint_rhs : ∀ m : Fin d, IntegrableOn (fun x => ε x * B_mat x m j *
        (fderiv ℝ (fun y => B_inv y i m) x (Pi.single i (1 : ℝ)) * ψ x +
         B_inv x i m * fderiv ℝ ψ x (Pi.single i (1 : ℝ)))) B volume := by
      intro m
      have hrewrite : (fun x => ε x * B_mat x m j *
          (fderiv ℝ (fun y => B_inv y i m) x (Pi.single i (1 : ℝ)) * ψ x +
           B_inv x i m * fderiv ℝ ψ x (Pi.single i (1 : ℝ)))) =
          fun x => ε x * (B_mat x m j * fderiv ℝ (fun y => B_inv y i m) x (Pi.single i (1 : ℝ))) * ψ x +
            ε x * (B_mat x m j * B_inv x i m) * fderiv ℝ ψ x (Pi.single i (1 : ℝ)) := by
        ext x; ring
      rw [hrewrite]
      refine (hint_term _ ((hB_entry_cd m j).continuousOn.mul ?_)).add
        (hint_dψ i _ ((hB_entry_cd m j).continuousOn.mul (hBinv_entry_cd i m).continuousOn))
      intro x hx
      have hcd := (hBinv_entry_cd i m).contDiffAt (hB_open.mem_nhds hx)
      exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).contDiff.contDiffAt.comp x
        (hcd.fderiv_right (m := (1 : ℕ∞)) (by exact_mod_cast (le_top : (1 : ℕ∞) + 1 ≤ ⊤)))).continuousAt.continuousWithinAt
    rw [← integral_finsetSum _ (fun m _ => hint_lhs m),
      ← integral_finsetSum _ (fun m _ => hint_rhs m)] at hsum_eq
    -- Simplify the integrands on B using B_inv * B_mat = 1
    have hsimp_lhs : ∀ x ∈ B,
        ∑ m : Fin d, ε x * B_mat x m i *
          (fderiv ℝ (fun y => B_inv y i m) x (Pi.single j (1 : ℝ)) * ψ x +
           B_inv x i m * fderiv ℝ ψ x (Pi.single j (1 : ℝ))) =
        ε x * fderiv ℝ ψ x (Pi.single j (1 : ℝ)) +
        ε x * (∑ m : Fin d, B_mat x m i * fderiv ℝ (fun y => B_inv y i m) x (Pi.single j (1 : ℝ))) * ψ x := by
      intro x hx
      have hmul1 : ∑ m : Fin d, B_inv x i m * B_mat x m i = 1 := by
        have := congr_fun (congr_fun (Matrix.nonsing_inv_mul (B_mat x) (hB_unit x hx)) i) i
        simpa [Matrix.mul_apply, B_inv] using this
      calc ∑ m : Fin d, ε x * B_mat x m i *
            (fderiv ℝ (fun y => B_inv y i m) x (Pi.single j (1 : ℝ)) * ψ x +
             B_inv x i m * fderiv ℝ ψ x (Pi.single j (1 : ℝ)))
          = ∑ m : Fin d, (ε x * B_mat x m i * fderiv ℝ (fun y => B_inv y i m) x (Pi.single j (1 : ℝ)) * ψ x +
             (B_inv x i m * B_mat x m i) * (ε x * fderiv ℝ ψ x (Pi.single j (1 : ℝ)))) := by
            refine Finset.sum_congr rfl fun m _ => by ring
        _ = (∑ m : Fin d, ε x * B_mat x m i * fderiv ℝ (fun y => B_inv y i m) x (Pi.single j (1 : ℝ)) * ψ x) +
            (∑ m : Fin d, B_inv x i m * B_mat x m i) * (ε x * fderiv ℝ ψ x (Pi.single j (1 : ℝ))) := by
            rw [Finset.sum_add_distrib]
            congr 1
            exact (Finset.sum_mul _ _ _).symm
        _ = ε x * fderiv ℝ ψ x (Pi.single j (1 : ℝ)) +
            ε x * (∑ m : Fin d, B_mat x m i * fderiv ℝ (fun y => B_inv y i m) x (Pi.single j (1 : ℝ))) * ψ x := by
            rw [hmul1, one_mul, add_comm, Finset.mul_sum, Finset.sum_mul]
            congr 1; refine Finset.sum_congr rfl fun m _ => by ring
    have hsimp_rhs : ∀ x ∈ B,
        ∑ m : Fin d, ε x * B_mat x m j *
          (fderiv ℝ (fun y => B_inv y i m) x (Pi.single i (1 : ℝ)) * ψ x +
           B_inv x i m * fderiv ℝ ψ x (Pi.single i (1 : ℝ))) =
        ε x * (∑ m : Fin d, B_mat x m j * fderiv ℝ (fun y => B_inv y i m) x (Pi.single i (1 : ℝ))) * ψ x := by
      intro x hx
      have hmul0 : ∑ m : Fin d, B_inv x i m * B_mat x m j = 0 := by
        have := congr_fun (congr_fun (Matrix.nonsing_inv_mul (B_mat x) (hB_unit x hx)) i) j
        simpa [Matrix.mul_apply, Matrix.one_apply_ne hij, B_inv] using this
      calc ∑ m : Fin d, ε x * B_mat x m j *
            (fderiv ℝ (fun y => B_inv y i m) x (Pi.single i (1 : ℝ)) * ψ x +
             B_inv x i m * fderiv ℝ ψ x (Pi.single i (1 : ℝ)))
          = ∑ m : Fin d, (ε x * B_mat x m j * fderiv ℝ (fun y => B_inv y i m) x (Pi.single i (1 : ℝ)) * ψ x +
             (B_inv x i m * B_mat x m j) * (ε x * fderiv ℝ ψ x (Pi.single i (1 : ℝ)))) := by
            refine Finset.sum_congr rfl fun m _ => by ring
        _ = (∑ m : Fin d, ε x * B_mat x m j * fderiv ℝ (fun y => B_inv y i m) x (Pi.single i (1 : ℝ)) * ψ x) +
            (∑ m : Fin d, B_inv x i m * B_mat x m j) * (ε x * fderiv ℝ ψ x (Pi.single i (1 : ℝ))) := by
            rw [Finset.sum_add_distrib]
            congr 1
            exact (Finset.sum_mul _ _ _).symm
        _ = ε x * (∑ m : Fin d, B_mat x m j * fderiv ℝ (fun y => B_inv y i m) x (Pi.single i (1 : ℝ))) * ψ x := by
            rw [hmul0, zero_mul, add_zero, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun m _ => by ring
    rw [setIntegral_congr_fun measurableSet_ball hsimp_lhs,
      setIntegral_congr_fun measurableSet_ball hsimp_rhs] at hsum_eq
    have hint1 : IntegrableOn (fun x => ε x * fderiv ℝ ψ x (Pi.single j (1 : ℝ))) B volume := by
      simpa using hint_dψ j (fun _ => 1) continuousOn_const
    have hint2 : IntegrableOn (fun x => ε x *
        (∑ m : Fin d, B_mat x m i * fderiv ℝ (fun y => B_inv y i m) x (Pi.single j (1 : ℝ))) * ψ x) B volume := by
      refine hint_term _ (continuousOn_finsetSum _ fun m _ => (hB_entry_cd m i).continuousOn.mul ?_)
      intro x hx
      have hcd := (hBinv_entry_cd i m).contDiffAt (hB_open.mem_nhds hx)
      exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))).contDiff.contDiffAt.comp x
        (hcd.fderiv_right (m := (1 : ℕ∞)) (by exact_mod_cast (le_top : (1 : ℕ∞) + 1 ≤ ⊤)))).continuousAt.continuousWithinAt
    have hint3 : IntegrableOn (fun x => ε x *
        (∑ m : Fin d, B_mat x m j * fderiv ℝ (fun y => B_inv y i m) x (Pi.single i (1 : ℝ))) * ψ x) B volume := by
      refine hint_term _ (continuousOn_finsetSum _ fun m _ => (hB_entry_cd m j).continuousOn.mul ?_)
      intro x hx
      have hcd := (hBinv_entry_cd i m).contDiffAt (hB_open.mem_nhds hx)
      exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).contDiff.contDiffAt.comp x
        (hcd.fderiv_right (m := (1 : ℕ∞)) (by exact_mod_cast (le_top : (1 : ℕ∞) + 1 ≤ ⊤)))).continuousAt.continuousWithinAt
    rw [integral_add hint1 hint2] at hsum_eq
    have hdiff : ∫ x in B, ε x * fderiv ℝ ψ x (Pi.single j (1 : ℝ)) =
        -∫ x in B, ε x * g j x * ψ x := by
      have hg_sub : (fun x => ε x * g j x * ψ x) = fun x =>
          ε x * (∑ m : Fin d, B_mat x m i * fderiv ℝ (fun y => B_inv y i m) x (Pi.single j (1 : ℝ))) * ψ x -
          ε x * (∑ m : Fin d, B_mat x m j * fderiv ℝ (fun y => B_inv y i m) x (Pi.single i (1 : ℝ))) * ψ x := by
        ext x; simp only [g, i, Finset.sum_sub_distrib]; ring
      rw [hg_sub, integral_sub hint2 hint3]
      linarith
    -- Extend both integrals from B to univ (integrands vanish outside B)
    have hExt1 : ∫ x, ε x * fderiv ℝ ψ x (Pi.single j (1 : ℝ)) =
        ∫ x in B, ε x * fderiv ℝ ψ x (Pi.single j (1 : ℝ)) := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      simp [ε, hx]
    have hExt2 : ∫ x, (if x ∈ B then ε x * g j x else 0) * ψ x =
        ∫ x in B, ε x * g j x * ψ x := by
      calc ∫ x, (if x ∈ B then ε x * g j x else 0) * ψ x
          = ∫ x in B, (if x ∈ B then ε x * g j x else 0) * ψ x :=
            (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [hx]).symm
        _ = ∫ x in B, ε x * g j x * ψ x :=
            setIntegral_congr_fun measurableSet_ball fun x hx => by simp [hx]
    rw [hExt1, hExt2]
    exact hdiff
  -- Now bound g j uniformly on closedBall x₀ (3 * r / 4) ⊆ B
  let K := closedBall x₀ (3 * r / 4)
  have hK_sub : K ⊆ B := closedBall_subset_ball (by linarith)
  have hK_comp : IsCompact K := isCompact_closedBall x₀ (3 * r / 4)
  have hC_ex : ∃ C : ℝ, 0 ≤ C ∧ ∀ j : Fin d, ∀ x ∈ K, ‖g j x‖ ≤ C := by
    have hbound_j : ∀ j : Fin d, ∃ Cj : ℝ, 0 ≤ Cj ∧ ∀ x ∈ K, ‖g j x‖ ≤ Cj := by
      intro j
      have hbdd := (hK_comp.image_of_continuousOn ((hg_cont j).mono hK_sub)).isBounded
      rcases hbdd.subset_closedBall 0 with ⟨Cj, hCj⟩
      refine ⟨max 0 Cj, le_max_left _ _, fun x hx => ?_⟩
      exact le_trans (mem_closedBall_zero_iff.mp (hCj ⟨x, hx, rfl⟩)) (le_max_right _ _)
    choose Cj hCj_nn hCj_le using hbound_j
    refine ⟨∑ j : Fin d, Cj j, Finset.sum_nonneg fun j _ => hCj_nn j, fun j x hx => ?_⟩
    exact le_trans (hCj_le j x hx) (Finset.single_le_sum (fun m _ => hCj_nn m) (Finset.mem_univ j))
  rcases hC_ex with ⟨C, hC_nn, hC_le⟩
  -- Mollifiers φ_n with rIn = δ_n / 2, rOut = δ_n where δ_n = (r / 4) / (n + 1)
  let δ : ℕ → ℝ := fun n => (r / 4) / ((n : ℝ) + 1)
  have hδ_pos : ∀ n, 0 < δ n := fun n => by positivity
  have hδ_le : ∀ n, δ n ≤ r / 4 := fun n =>
    div_le_self (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  let φ : ℕ → ContDiffBump (0 : Fin d → ℝ) := fun n =>
    { rIn := δ n / 2
      rOut := δ n
      rIn_pos := half_pos (hδ_pos n)
      rIn_lt_rOut := half_lt_self (hδ_pos n) }
  let ρ : ℕ → (Fin d → ℝ) → ℝ := fun n => (φ n).normed volume
  let εn : ℕ → (Fin d → ℝ) → ℝ := fun n => (ρ n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ε)
  -- Uniform Lipschitz bound on ball x₀ (r / 2)
  have hLip : ∀ (n : ℕ) (x y : Fin d → ℝ), x ∈ ball x₀ (r / 2) → y ∈ ball x₀ (r / 2) →
      ‖εn n x - εn n y‖ ≤ ((d : ℝ) * C) * ‖x - y‖ := by
    intro n x y hx hy
    have hfd_at : ∀ z ∈ ball x₀ (r / 2),
        HasFDerivAt (εn n)
          ((fderiv ℝ (ρ n) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).precompL (Fin d → ℝ), volume] ε) z) z :=
      fun z _ => ((φ n).hasCompactSupport_normed).hasFDerivAt_convolution_left
        (ContinuousLinearMap.lsmul ℝ ℝ) ((φ n).contDiff_normed.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))) hε_locint z
    have hnorm_fd : ∀ z ∈ ball x₀ (r / 2), ‖fderiv ℝ (εn n) z‖ ≤ (d : ℝ) * C := by
      intro z hz
      rw [(hfd_at z hz).fderiv]
      apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Nat.cast_nonneg d) hC_nn)
      intro v
      have hv_sum : v = ∑ j : Fin d, v j • Pi.single j (1 : ℝ) := by
        ext m; simp [Finset.sum_apply, Pi.single_apply]
      have hcoord : ∀ j : Fin d,
          ‖((fderiv ℝ (ρ n) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).precompL (Fin d → ℝ), volume] ε) z)
            (Pi.single j (1 : ℝ))‖ ≤ C := by
        intro j
        -- Rewrite as ∫ y, fderiv ℝ (ρ n) (z - y) (Pi.single j 1) * ε y
        have hconv_val :
            ((fderiv ℝ (ρ n) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).precompL (Fin d → ℝ), volume] ε) z)
              (Pi.single j (1 : ℝ)) =
            ∫ u, fderiv ℝ (ρ n) (z - u) (Pi.single j (1 : ℝ)) * ε u := by
          simp only [convolution_def]
          rw [ContinuousLinearMap.integral_apply]
          · simp only [ContinuousLinearMap.precompL_apply, ContinuousLinearMap.lsmul_apply,
              smul_eq_mul, mul_comm]
            rw [← integral_sub_left_eq_self _ volume z]
            congr 1; ext u; simp
          · exact (((φ n).hasCompactSupport_normed (μ := volume)).fderiv ℝ).convolutionExists_left
              ((ContinuousLinearMap.lsmul ℝ ℝ).precompL (Fin d → ℝ))
              ((((φ n).contDiff_normed (μ := volume)).fderiv_right (m := (1 : ℕ∞))
                (by exact_mod_cast (le_top : (1 : ℕ∞) + 1 ≤ ⊤))).continuous) hε_locint z
        rw [hconv_val]
        -- Let ψ(u) = ρ n (z - u); tsupport ψ ⊆ closedBall z (δ n) ⊆ K ⊆ B
        let ψ : (Fin d → ℝ) → ℝ := fun u => ρ n (z - u)
        have hψ_cd : ContDiff ℝ ∞ ψ :=
          (φ n).contDiff_normed.comp (contDiff_const.sub contDiff_id)
        have hψ_supp : tsupport ψ ⊆ closedBall z (δ n) := by
          apply closure_minimal _ isClosed_closedBall
          intro u hu
          have hmem : z - u ∈ Function.support (ρ n) := hu
          rw [ContDiffBump.support_normed_eq] at hmem
          rw [mem_closedBall, dist_comm]
          simpa [φ, dist_eq_norm] using (mem_ball_zero_iff.mp hmem).le
        have hcb_K : closedBall z (δ n) ⊆ K := by
          intro u hu
          rw [mem_closedBall] at hu ⊢
          have hz_d : dist z x₀ < r / 2 := mem_ball.mp hz
          calc dist u x₀ ≤ dist u z + dist z x₀ := dist_triangle u z x₀
            _ ≤ δ n + r / 2 := add_le_add hu hz_d.le
            _ ≤ r / 4 + r / 2 := add_le_add (hδ_le n) le_rfl
            _ = 3 * r / 4 := by ring
        have hψ_cs : HasCompactSupport ψ :=
          HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z (δ n))
            (subset_closure.trans hψ_supp)
        have hψ_fd : ∀ u, fderiv ℝ ψ u (Pi.single j (1 : ℝ)) =
            -fderiv ℝ (ρ n) (z - u) (Pi.single j (1 : ℝ)) := by
          intro u
          have h1 : HasFDerivAt (fun w => z - w) (-ContinuousLinearMap.id ℝ (Fin d → ℝ)) u := by
            simpa using (hasFDerivAt_const (𝕜 := ℝ) z u).sub (hasFDerivAt_id (𝕜 := ℝ) u)
          have h2 : HasFDerivAt (ρ n) (fderiv ℝ (ρ n) (z - u)) (z - u) :=
            (((φ n).contDiff_normed (n := 1) (μ := volume)).differentiable (by simp) (z - u)).hasFDerivAt
          have hcomp : HasFDerivAt ψ ((fderiv ℝ (ρ n) (z - u)).comp (-ContinuousLinearMap.id ℝ (Fin d → ℝ))) u :=
            h2.comp u h1
          rw [hcomp.fderiv]
          simp
        have hweak_z := hε_weak j ψ hψ_cd hψ_cs (hψ_supp.trans (hcb_K.trans hK_sub))
        have heq_int : ∫ u, fderiv ℝ (ρ n) (z - u) (Pi.single j (1 : ℝ)) * ε u =
            ∫ u, (if u ∈ B then ε u * g j u else 0) * ψ u := by
          have h1 : ∫ u, ε u * fderiv ℝ ψ u (Pi.single j (1 : ℝ)) =
              -(∫ u, fderiv ℝ (ρ n) (z - u) (Pi.single j (1 : ℝ)) * ε u) := by
            rw [← integral_neg]
            congr 1; ext u; rw [hψ_fd u]; ring
          linarith
        rw [heq_int]
        have hψ_nonneg : ∀ u, 0 ≤ ψ u := fun u => (φ n).nonneg_normed (z - u)
        have hψ_int : ∫ u, ψ u = 1 := by
          simp only [ψ]
          rw [integral_sub_left_eq_self]
          exact (φ n).integral_normed
        have hψ_integrable : Integrable ψ volume :=
          hψ_cd.continuous.integrable_of_hasCompactSupport hψ_cs
        calc ‖∫ u, (if u ∈ B then ε u * g j u else 0) * ψ u‖
            ≤ ∫ u, ‖(if u ∈ B then ε u * g j u else 0) * ψ u‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ u, C * ψ u := by
              apply integral_mono_ae
              · have hdom : Integrable (fun u => C * ψ u) volume := hψ_integrable.const_mul C
                refine hdom.mono' ?_ ?_
                · have hmeas : AEStronglyMeasurable (fun u => (if u ∈ B then ε u * g j u else 0) * ψ u) volume := by
                    have h1 : AEStronglyMeasurable (fun u => if u ∈ B then ε u * g j u else 0) volume := by
                      have : (fun u => if u ∈ B then ε u * g j u else 0) =
                          B.indicator (fun u => ε u * g j u) := by ext u; simp [Set.indicator]
                      rw [this]
                      exact (aestronglyMeasurable_indicator_iff measurableSet_ball).mpr
                        ((hε_meas.mono_measure Measure.restrict_le_self).mul
                          ((hg_cont j).aestronglyMeasurable measurableSet_ball))
                    exact h1.mul hψ_cd.continuous.aestronglyMeasurable
                  exact hmeas.norm
                · filter_upwards [hε_bound] with u hu
                  rw [norm_norm, norm_mul, Real.norm_of_nonneg (hψ_nonneg u)]
                  by_cases huψ : ψ u = 0
                  · simp [huψ]
                  · have huK : u ∈ K := hcb_K (hψ_supp (subset_closure huψ))
                    have huB : u ∈ B := hK_sub huK
                    rw [if_pos huB, norm_mul]
                    exact mul_le_mul_of_nonneg_right
                      (le_trans (mul_le_of_le_one_left (norm_nonneg _) hu) (hC_le j u huK))
                      (hψ_nonneg u)
              · exact hψ_integrable.const_mul C
              · filter_upwards [hε_bound] with u hu
                rw [norm_mul, Real.norm_of_nonneg (hψ_nonneg u)]
                by_cases huψ : ψ u = 0
                · simp [huψ]
                · have huK : u ∈ K := hcb_K (hψ_supp (subset_closure huψ))
                  have huB : u ∈ B := hK_sub huK
                  rw [if_pos huB, norm_mul]
                  exact mul_le_mul_of_nonneg_right
                    (le_trans (mul_le_of_le_one_left (norm_nonneg _) hu) (hC_le j u huK))
                    (hψ_nonneg u)
          _ = C := by rw [integral_const_mul, hψ_int, mul_one]
      calc ‖((fderiv ℝ (ρ n) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).precompL (Fin d → ℝ), volume] ε) z) v‖
          = ‖∑ j : Fin d, v j • ((fderiv ℝ (ρ n) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).precompL (Fin d → ℝ), volume] ε) z)
              (Pi.single j (1 : ℝ))‖ := by
            conv_lhs => rw [hv_sum]
            rw [map_sum]
            simp_rw [map_smul]
        _ ≤ ∑ j : Fin d, ‖v j‖ * C := by
            refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j _ => ?_)
            rw [norm_smul]
            exact mul_le_mul_of_nonneg_left (hcoord j) (norm_nonneg _)
        _ ≤ ∑ _j : Fin d, ‖v‖ * C := by
            refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (norm_le_pi_norm v j) hC_nn
        _ = (d : ℝ) * C * ‖v‖ := by simp [mul_comm, mul_left_comm, mul_assoc]
    exact (convex_ball x₀ (r / 2)).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hfd_at z hz).differentiableAt) hnorm_fd hy hx
  -- Now εn → ε a.e. on ball x₀ (r / 2)
  have hφ_tend : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) := by
    simp only [φ, δ]
    exact tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
  have hφ_ratio : ∀ᶠ n in atTop, (φ n).rOut ≤ 2 * (φ n).rIn :=
    Eventually.of_forall fun n => by simp only [φ]; linarith
  have hae_conv := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (μ := volume) hφ_tend hφ_ratio hε_locint
  let B' := ball x₀ (r / 2)
  have hB'_sub : B' ⊆ B := ball_subset_ball (by linarith)
  have hae_B' : ∀ᵐ x ∂(volume.restrict B'),
      (ε x = 1 ∨ ε x = -1) ∧ Tendsto (fun n => εn n x) atTop (𝓝 (ε x)) :=
    (ae_restrict_of_ae_restrict_of_subset hB'_sub hε_pm).and (ae_restrict_of_ae hae_conv)
  -- Let S ⊆ B' be the full-measure set where both hold
  let S : Set (Fin d → ℝ) := B' ∩ {x | (ε x = 1 ∨ ε x = -1) ∧ Tendsto (fun n => εn n x) atTop (𝓝 (ε x))}
  have hS_full : volume (B' \ S) = 0 := by
    rw [ae_restrict_iff' measurableSet_ball] at hae_B'
    rw [ae_iff] at hae_B'
    convert hae_B' using 2
    ext x; simp [S, B']
  have hS_Lip : ∀ x ∈ S, ∀ y ∈ S, |ε x - ε y| ≤ ((d : ℝ) * C) * ‖x - y‖ := by
    intro x hx y hy
    have htend : Tendsto (fun n => ‖εn n x - εn n y‖) atTop (𝓝 ‖ε x - ε y‖) :=
      (hx.2.2.sub hy.2.2).norm
    have hle := le_of_tendsto htend (Eventually.of_forall fun n => hLip n x y hx.1 hy.1)
    simpa [Real.norm_eq_abs] using hle
  -- Any nonempty open subset of B' meets S
  have hS_dense : ∀ U : Set (Fin d → ℝ), IsOpen U → U.Nonempty → U ⊆ B' → (U ∩ S).Nonempty := by
    intro U hU_open hU_ne hU_sub
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hsub : U ⊆ B' \ S := fun x hx => ⟨hU_sub hx, fun hxS => by
      have : x ∈ (∅ : Set (Fin d → ℝ)) := hempty ▸ ⟨hx, hxS⟩; exact this⟩
    have hpos : volume U ≠ 0 := Measure.IsOpenPosMeasure.open_pos U hU_open hU_ne
    have h0 : volume U = 0 := measure_mono_null hsub hS_full
    exact hpos h0
  -- ε is constant on S
  have hS_const : ∀ x ∈ S, ∀ y ∈ S, ε x = ε y := by
    intro x hx y hy
    let L : ℝ := (d : ℝ) * C + 1
    have hL_pos : 0 < L := by positivity
    let δ₀ : ℝ := 1 / L
    have hδ₀_pos : 0 < δ₀ := by positivity
    have hstep : ∀ a ∈ S, ∀ b ∈ S, ‖a - b‖ < δ₀ → ε a = ε b := by
      intro a ha b hb hdist
      have h1 : |ε a - ε b| < 1 := by
        calc |ε a - ε b| ≤ ((d : ℝ) * C) * ‖a - b‖ := hS_Lip a ha b hb
          _ ≤ L * ‖a - b‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
          _ < L * δ₀ := mul_lt_mul_of_pos_left hdist hL_pos
          _ = 1 := by simp [δ₀, mul_inv_cancel₀ hL_pos.ne']
      rcases ha.2.1 with ha1 | ha1 <;> rcases hb.2.1 with hb1 | hb1 <;> rw [ha1, hb1] at h1 ⊢ <;>
        first | rfl | norm_num at h1
    rcases exists_nat_gt (2 * ‖y - x‖ / δ₀) with ⟨N, hN⟩
    let M : ℕ := N + 1
    have hM_pos : (0 : ℝ) < M := by positivity
    have hseg_step : ‖y - x‖ / M < δ₀ / 2 := by
      rw [div_lt_iff₀ hM_pos]
      have h1 : 2 * ‖y - x‖ / δ₀ < M := lt_of_lt_of_le hN (by simp [M])
      have h2 : 2 * ‖y - x‖ < M * δ₀ := (div_lt_iff₀ hδ₀_pos).mp h1
      linarith
    let p_pt : ℕ → (Fin d → ℝ) := fun m => x + ((m : ℝ) / (M : ℝ)) • (y - x)
    have hp_mem : ∀ m ≤ M, p_pt m ∈ B' := by
      intro m hm
      have ht0 : 0 ≤ (m : ℝ) / (M : ℝ) := by positivity
      have ht1 : (m : ℝ) / (M : ℝ) ≤ 1 := (div_le_one hM_pos).mpr (Nat.cast_le.mpr hm)
      have heq : p_pt m = (1 - (m : ℝ) / (M : ℝ)) • x + ((m : ℝ) / (M : ℝ)) • y := by
        simp [p_pt, sub_smul, smul_sub]; abel
      rw [heq]
      exact (convex_ball x₀ (r / 2)) hx.1 hy.1 (sub_nonneg.mpr ht1) ht0 (by ring)
    have hq_ex : ∀ m : ℕ, ∃ q : Fin d → ℝ,
        m ≤ M → q ∈ S ∧ ‖q - p_pt m‖ < δ₀ / 4 := by
      intro m
      by_cases hm : m ≤ M
      · rcases Metric.isOpen_iff.mp isOpen_ball (p_pt m) (hp_mem m hm) with ⟨rm, hrm_pos, hrm_sub⟩
        let rad := min rm (δ₀ / 4)
        have hrad_pos : 0 < rad := lt_min hrm_pos (by linarith)
        have hsub : ball (p_pt m) rad ⊆ B' := (ball_subset_ball (min_le_left _ _)).trans hrm_sub
        rcases hS_dense (ball (p_pt m) rad) isOpen_ball (nonempty_ball.mpr hrad_pos) hsub with ⟨q, hq_ball, hq_S⟩
        refine ⟨q, fun _ => ⟨hq_S, ?_⟩⟩
        exact lt_of_lt_of_le (by rw [← dist_eq_norm]; exact mem_ball.mp hq_ball) (min_le_right _ _)
      · exact ⟨x, fun h => (hm h).elim⟩
    choose q hq using hq_ex
    have hind : ∀ m ≤ M, ε (q m) = ε x := by
      intro m
      induction m with
      | zero =>
        intro hm
        rcases hq 0 hm with ⟨hq0_S, hq0_d⟩
        have hp0 : p_pt 0 = x := by simp [p_pt]
        rw [hp0] at hq0_d
        exact hstep (q 0) hq0_S x hx (by linarith)
      | succ m ih =>
        intro hm
        have hm' : m ≤ M := Nat.le_of_succ_le hm
        rcases hq m hm' with ⟨hqm_S, hqm_d⟩
        rcases hq (m + 1) hm with ⟨hqm1_S, hqm1_d⟩
        have hpp : ‖p_pt (m + 1) - p_pt m‖ = ‖y - x‖ / M := by
          have : p_pt (m + 1) - p_pt m = ((1 : ℝ) / (M : ℝ)) • (y - x) := by
            simp only [p_pt, Nat.cast_add, Nat.cast_one]
            rw [add_sub_add_left_eq_sub, ← sub_smul]
            congr 1; ring
          rw [this, norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_eq_div]
        have hdist : ‖q (m + 1) - q m‖ < δ₀ := by
          calc ‖q (m + 1) - q m‖
              = ‖(q (m + 1) - p_pt (m + 1)) + (p_pt (m + 1) - p_pt m) + (p_pt m - q m)‖ := by
                congr 1; abel
            _ ≤ ‖q (m + 1) - p_pt (m + 1)‖ + ‖p_pt (m + 1) - p_pt m‖ + ‖p_pt m - q m‖ :=
                le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) le_rfl)
            _ = ‖q (m + 1) - p_pt (m + 1)‖ + ‖y - x‖ / M + ‖q m - p_pt m‖ := by
                rw [hpp, norm_sub_rev (p_pt m) (q m)]
            _ < δ₀ / 4 + δ₀ / 2 + δ₀ / 4 := by linarith
            _ = δ₀ := by ring
        rw [hstep (q (m + 1)) hqm1_S (q m) hqm_S hdist, ih hm']
    rcases hq M le_rfl with ⟨hqM_S, hqM_d⟩
    have hpM : p_pt M = y := by simp [p_pt]
    rw [hpM] at hqM_d
    rw [← hind M le_rfl]
    exact hstep (q M) hqM_S y hy (by linarith)
  rcases hS_dense B' isOpen_ball (nonempty_ball.mpr (half_pos hr)) Subset.rfl with ⟨x₁, _, hx₁S⟩
  refine ⟨ε x₁, hx₁S.2.1, ?_⟩
  have hae_S : ∀ᵐ x ∂(volume.restrict B'), x ∈ S := by
    rw [ae_restrict_iff' measurableSet_ball, ae_iff]
    convert hS_full using 2
    ext x; simp [B']
  filter_upwards [hae_S, ae_restrict_of_ae_restrict_of_subset hB'_sub hdf_eq_ε] with x hxS hxdf
  rw [hxdf, hS_const x hxS x₁ hx₁S]

/-! Section 6: From `df =ᵐ A` (smooth) on `ball x₀ r` to `∃ F, ContDiffOn ℝ ∞ F (ball x₀ (r / 2)) ∧ f =ᵐ F` -/

set_option maxHeartbeats 1600000 in
lemma exists_smooth_of_ae_smooth_deriv {d : ℕ} (hd : 3 ≤ d) {p : ℝ} (hp : 1 ≤ p)
    {Ω : Set (Fin d → ℝ)}
    {f : (Fin d → ℝ) → (Fin d → ℝ)}
    {df : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    (hf_lp : MemLp f (ENNReal.ofReal p) (volume.restrict Ω))
    (hweak : ∀ (r i : Fin d) (φ : (Fin d → ℝ) → ℝ),
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ x in Ω, f x r * fderiv ℝ φ x (Pi.single i (1 : ℝ)) =
        -∫ x in Ω, df x r i * φ x)
    {x₀ : Fin d → ℝ} {r : ℝ} (hr : 0 < r) (hball_sub : ball x₀ r ⊆ Ω)
    {A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    (hA_entry_cd : ∀ a b : Fin d, ContDiffOn ℝ ∞ (fun x => A x a b) (ball x₀ r))
    (hdf_eq : ∀ᵐ x ∂(volume.restrict (ball x₀ r)), df x = A x) :
    ∃ F : (Fin d → ℝ) → (Fin d → ℝ),
      ContDiffOn ℝ ∞ F (ball x₀ (r / 2)) ∧
      f =ᵐ[volume.restrict (ball x₀ (r / 2))] F := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  let B := ball x₀ r
  let B' := ball x₀ (r / 2)
  have hB'_sub : B' ⊆ B := ball_subset_ball (by linarith)
  have hB_open : IsOpen B := isOpen_ball
  have hB'_open : IsOpen B' := isOpen_ball
  -- Truncated coordinate functions f_c(x) = if x ∈ B then f x c else 0
  let fc : Fin d → (Fin d → ℝ) → ℝ := fun c x => if x ∈ B then f x c else 0
  have hfc_locint : ∀ c : Fin d, LocallyIntegrable (fc c) volume := by
    intro c
    have hfin : IsFiniteMeasure (volume.restrict B) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    have hf_B : MemLp f (ENNReal.ofReal p) (volume.restrict B) :=
      hf_lp.mono_measure (Measure.restrict_mono hball_sub le_rfl)
    have hp_ge : 1 ≤ ENNReal.ofReal p := by
      simpa using ENNReal.ofReal_le_ofReal hp
    have hf_int : Integrable f (volume.restrict B) := hf_B.integrable hp_ge
    have hfc_int : Integrable (fun x => f x c) (volume.restrict B) :=
      (ContinuousLinearMap.proj (R := ℝ) c).integrable_comp hf_int
    have hind : fc c = B.indicator (fun x => f x c) := by ext x; simp [fc, Set.indicator]
    rw [hind]
    exact ((integrable_indicator_iff measurableSet_ball).mpr hfc_int).locallyIntegrable
  -- Truncated A entries A_ext c j x = if x ∈ B then A x c j else 0
  let A_ext : Fin d → Fin d → (Fin d → ℝ) → ℝ := fun c j x => if x ∈ B then A x c j else 0
  -- Mollifiers φ_n with δ_n = (r / 4) / (n + 1)
  let δ : ℕ → ℝ := fun n => (r / 4) / ((n : ℝ) + 1)
  have hδ_pos : ∀ n, 0 < δ n := fun n => by positivity
  have hδ_le : ∀ n, δ n ≤ r / 4 := fun n =>
    div_le_self (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  let φ : ℕ → ContDiffBump (0 : Fin d → ℝ) := fun n =>
    { rIn := δ n / 2
      rOut := δ n
      rIn_pos := half_pos (hδ_pos n)
      rIn_lt_rOut := half_lt_self (hδ_pos n) }
  let ρ : ℕ → (Fin d → ℝ) → ℝ := fun n => (φ n).normed volume
  let fcn : Fin d → ℕ → (Fin d → ℝ) → ℝ :=
    fun c n => (ρ n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fc c)
  -- Derivative of fcn c n at z ∈ B' in direction e_j equals (ρ n ⋆ A_ext c j) z
  have hfcn_deriv : ∀ (c j : Fin d) (n : ℕ) (z : Fin d → ℝ), z ∈ B' →
      fderiv ℝ (fcn c n) z (Pi.single j (1 : ℝ)) =
        ∫ u, A_ext c j u * ρ n (z - u) := by
    intro c j n z hz
    have hfd_at : HasFDerivAt (fcn c n)
        ((fderiv ℝ (ρ n) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).precompL (Fin d → ℝ), volume] fc c) z) z :=
      ((φ n).hasCompactSupport_normed).hasFDerivAt_convolution_left
        (ContinuousLinearMap.lsmul ℝ ℝ) ((φ n).contDiff_normed.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))) (hfc_locint c) z
    rw [hfd_at.fderiv]
    have hconv_val :
        ((fderiv ℝ (ρ n) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).precompL (Fin d → ℝ), volume] fc c) z)
          (Pi.single j (1 : ℝ)) =
        ∫ u, fderiv ℝ (ρ n) (z - u) (Pi.single j (1 : ℝ)) * fc c u := by
      simp only [convolution_def]
      rw [ContinuousLinearMap.integral_apply]
      · simp only [ContinuousLinearMap.precompL_apply, ContinuousLinearMap.lsmul_apply,
          smul_eq_mul, mul_comm]
        rw [← integral_sub_left_eq_self _ volume z]
        congr 1; ext u; simp
      · exact (((φ n).hasCompactSupport_normed (μ := volume)).fderiv ℝ).convolutionExists_left
          ((ContinuousLinearMap.lsmul ℝ ℝ).precompL (Fin d → ℝ))
          ((((φ n).contDiff_normed (μ := volume)).fderiv_right (m := (1 : ℕ∞))
            (by exact_mod_cast (le_top : (1 : ℕ∞) + 1 ≤ ⊤))).continuous) (hfc_locint c) z
    rw [hconv_val]
    let ψ : (Fin d → ℝ) → ℝ := fun u => ρ n (z - u)
    have hψ_cd : ContDiff ℝ ∞ ψ :=
      (φ n).contDiff_normed.comp (contDiff_const.sub contDiff_id)
    have hψ_supp : tsupport ψ ⊆ closedBall z (δ n) := by
      apply closure_minimal _ isClosed_closedBall
      intro u hu
      have hmem : z - u ∈ Function.support (ρ n) := hu
      rw [ContDiffBump.support_normed_eq] at hmem
      rw [mem_closedBall, dist_comm]
      simpa [φ, dist_eq_norm] using (mem_ball_zero_iff.mp hmem).le
    have hcb_B : closedBall z (δ n) ⊆ B := by
      intro u hu
      rw [mem_ball]
      have hz_d : dist z x₀ < r / 2 := mem_ball.mp hz
      calc dist u x₀ ≤ dist u z + dist z x₀ := dist_triangle u z x₀
        _ ≤ δ n + r / 2 := add_le_add (mem_closedBall.mp hu) hz_d.le
        _ ≤ r / 4 + r / 2 := add_le_add (hδ_le n) le_rfl
        _ < r := by linarith
    have hψ_cs : HasCompactSupport ψ :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z (δ n))
        (subset_closure.trans hψ_supp)
    have hψ_fd : ∀ u, fderiv ℝ ψ u (Pi.single j (1 : ℝ)) =
        -fderiv ℝ (ρ n) (z - u) (Pi.single j (1 : ℝ)) := by
      intro u
      have h1 : HasFDerivAt (fun w => z - w) (-ContinuousLinearMap.id ℝ (Fin d → ℝ)) u := by
        simpa using (hasFDerivAt_const (𝕜 := ℝ) z u).sub (hasFDerivAt_id (𝕜 := ℝ) u)
      have h2 : HasFDerivAt (ρ n) (fderiv ℝ (ρ n) (z - u)) (z - u) :=
        (((φ n).contDiff_normed (n := 1) (μ := volume)).differentiable (by simp) (z - u)).hasFDerivAt
      have hcomp : HasFDerivAt ψ ((fderiv ℝ (ρ n) (z - u)).comp (-ContinuousLinearMap.id ℝ (Fin d → ℝ))) u :=
        h2.comp u h1
      rw [hcomp.fderiv]
      simp
    have hw := hweak c j ψ hψ_cd hψ_cs (hψ_supp.trans (hcb_B.trans hball_sub))
    have h1 : ∫ u in Ω, f u c * fderiv ℝ ψ u (Pi.single j (1 : ℝ)) =
        -(∫ u, fderiv ℝ (ρ n) (z - u) (Pi.single j (1 : ℝ)) * fc c u) := by
      have hres : ∫ u in Ω, f u c * fderiv ℝ ψ u (Pi.single j (1 : ℝ)) =
          ∫ u in B, f u c * fderiv ℝ ψ u (Pi.single j (1 : ℝ)) := by
        have hcompl : ∀ u, u ∉ B → f u c * fderiv ℝ ψ u (Pi.single j (1 : ℝ)) = 0 := by
          intro u hu
          have hu_not : u ∉ tsupport (fun w => fderiv ℝ ψ w (Pi.single j (1 : ℝ))) :=
            fun h => hu (hcb_B (hψ_supp (tsupport_fderiv_apply_subset ψ _ h)))
          simp [image_eq_zero_of_notMem_tsupport hu_not]
        exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => hcompl u (fun h => hu (hball_sub h))).trans
          (setIntegral_eq_integral_of_forall_compl_eq_zero hcompl).symm
      rw [hres]
      have hext : ∫ u, fderiv ℝ (ρ n) (z - u) (Pi.single j (1 : ℝ)) * fc c u =
          ∫ u in B, fderiv ℝ (ρ n) (z - u) (Pi.single j (1 : ℝ)) * f u c := by
        calc ∫ u, fderiv ℝ (ρ n) (z - u) (Pi.single j (1 : ℝ)) * fc c u
            = ∫ u in B, fderiv ℝ (ρ n) (z - u) (Pi.single j (1 : ℝ)) * fc c u :=
              (setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => by simp [fc, hu]).symm
          _ = ∫ u in B, fderiv ℝ (ρ n) (z - u) (Pi.single j (1 : ℝ)) * f u c :=
              setIntegral_congr_fun measurableSet_ball fun u hu => by simp [fc, hu]
      rw [hext, ← integral_neg]
      congr 1; ext u; rw [hψ_fd u]; ring
    have h2 : ∫ u in Ω, df u c j * ψ u = ∫ u, A_ext c j u * ψ u := by
      have hres : ∫ u in Ω, df u c j * ψ u = ∫ u in B, df u c j * ψ u := by
        have hcompl : ∀ u, u ∉ B → df u c j * ψ u = 0 := by
          intro u hu
          have hu_not : u ∉ tsupport ψ := fun h => hu (hcb_B (hψ_supp h))
          simp [image_eq_zero_of_notMem_tsupport hu_not]
        exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => hcompl u (fun h => hu (hball_sub h))).trans
          (setIntegral_eq_integral_of_forall_compl_eq_zero hcompl).symm
      rw [hres]
      have hae : (fun u => df u c j * ψ u) =ᵐ[volume.restrict B] (fun u => A u c j * ψ u) := by
        filter_upwards [hdf_eq] with u hu; rw [hu]
      rw [integral_congr_ae hae]
      calc ∫ u in B, A u c j * ψ u
          = ∫ u in B, A_ext c j u * ψ u :=
            setIntegral_congr_fun measurableSet_ball fun u hu => by simp [A_ext, hu]
        _ = ∫ u, A_ext c j u * ψ u :=
            setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => by simp [A_ext, hu]
    linarith
  -- Pointwise convergence of (ρ n ⋆ A_ext c j) z to A z c j for z ∈ B', with uniform bound on closedBall x₀ (3r/4)
  have hA_conv_tend : ∀ (c j : Fin d) (z : Fin d → ℝ), z ∈ B' →
      Tendsto (fun n => ∫ u, A_ext c j u * ρ n (z - u)) atTop (𝓝 (A z c j)) := by
    intro c j z hz
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hcont : ContinuousAt (fun u => A u c j) z :=
      (hA_entry_cd c j).continuousOn.continuousAt (hB_open.mem_nhds (hB'_sub hz))
    rcases Metric.continuousAt_iff.mp hcont (ε / 2) (half_pos hε) with ⟨η, hη_pos, hη_prop⟩
    rcases exists_nat_gt (r / (4 * η)) with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    have hδ_lt : δ n < η := by
      have h1 : r / (4 * η) < (n : ℝ) + 1 := lt_of_lt_of_le hN (by norm_cast; omega)
      have h2 : r / 4 < ((n : ℝ) + 1) * η := by
        have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * η)).mp h1
        linarith
      exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr (by linarith)
    let ψ : (Fin d → ℝ) → ℝ := fun u => ρ n (z - u)
    have hψ_nonneg : ∀ u, 0 ≤ ψ u := fun u => (φ n).nonneg_normed (z - u)
    have hψ_int : ∫ u, ψ u = 1 := by
      simp only [ψ]; rw [integral_sub_left_eq_self]; exact (φ n).integral_normed
    have hψ_integrable : Integrable ψ volume :=
      (((φ n).contDiff_normed (n := 1) (μ := volume)).comp (contDiff_const.sub contDiff_id)).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z (δ n)) (by
          intro u hu
          have hmem : z - u ∈ Function.support (ρ n) := hu
          rw [ContDiffBump.support_normed_eq] at hmem
          rw [mem_closedBall, dist_comm]
          simpa [φ, dist_eq_norm] using (mem_ball_zero_iff.mp hmem).le))
    have hsub : (∫ u, A_ext c j u * ψ u) - A z c j = ∫ u, (A_ext c j u - A z c j) * ψ u := by
      have h1 : Integrable (fun u => A_ext c j u * ψ u) volume := by
        have hcomp_K : IsCompact (closedBall x₀ (3 * r / 4)) := isCompact_closedBall _ _
        rcases (hcomp_K.image_of_continuousOn ((hA_entry_cd c j).continuousOn.mono
          (closedBall_subset_ball (by linarith)))).isBounded.subset_closedBall 0 with ⟨M0, hM0⟩
        refine (hψ_integrable.const_mul (max 0 M0)).mono' ?_ ?_
        · have hmeas : AEStronglyMeasurable (A_ext c j) volume := by
            have : A_ext c j = B.indicator (fun u => A u c j) := by ext u; simp [A_ext, Set.indicator]
            rw [this]
            exact (aestronglyMeasurable_indicator_iff measurableSet_ball).mpr
              ((hA_entry_cd c j).continuousOn.aestronglyMeasurable measurableSet_ball)
          exact hmeas.mul (((φ n).contDiff_normed (n := 1) (μ := volume)).comp (contDiff_const.sub contDiff_id)).continuous.aestronglyMeasurable
        · filter_upwards with u
          rw [norm_mul, Real.norm_of_nonneg (hψ_nonneg u)]
          by_cases huψ : ψ u = 0
          · simp [huψ]
          · have hmem : z - u ∈ Function.support (ρ n) := huψ
            rw [ContDiffBump.support_normed_eq] at hmem
            have huz : dist u z < δ n := by
              rw [dist_comm]; simpa [φ, dist_eq_norm] using mem_ball_zero_iff.mp hmem
            have huK : u ∈ closedBall x₀ (3 * r / 4) := by
              rw [mem_closedBall]
              calc dist u x₀ ≤ dist u z + dist z x₀ := dist_triangle u z x₀
                _ ≤ δ n + r / 2 := add_le_add huz.le (mem_ball.mp hz).le
                _ ≤ r / 4 + r / 2 := add_le_add (hδ_le n) le_rfl
                _ = 3 * r / 4 := by ring
            have huB : u ∈ B := closedBall_subset_ball (by linarith) huK
            simp only [A_ext, if_pos huB]
            exact mul_le_mul_of_nonneg_right
              (le_trans (mem_closedBall_zero_iff.mp (hM0 ⟨u, huK, rfl⟩)) (le_max_right 0 M0))
              (hψ_nonneg u)
      have h2 : Integrable (fun u => A z c j * ψ u) volume := hψ_integrable.const_mul _
      calc (∫ u, A_ext c j u * ψ u) - A z c j
          = (∫ u, A_ext c j u * ψ u) - ∫ u, A z c j * ψ u := by rw [integral_const_mul, hψ_int, mul_one]
        _ = ∫ u, (A_ext c j u * ψ u - A z c j * ψ u) := (integral_sub h1 h2).symm
        _ = ∫ u, (A_ext c j u - A z c j) * ψ u := by congr 1; ext u; ring
    have hle_half : ‖∫ u, (A_ext c j u - A z c j) * ψ u‖ ≤ ε / 2 := by
      have hdom : Integrable (fun u => (ε / 2) * ψ u) volume := hψ_integrable.const_mul (ε / 2)
      have hpt : ∀ u, ‖(A_ext c j u - A z c j) * ψ u‖ ≤ (ε / 2) * ψ u := by
        intro u
        rw [norm_mul, Real.norm_of_nonneg (hψ_nonneg u)]
        by_cases huψ : ψ u = 0
        · simp [huψ]
        · have hmem : z - u ∈ Function.support (ρ n) := huψ
          rw [ContDiffBump.support_normed_eq] at hmem
          have huz : dist u z < δ n := by
            rw [dist_comm]; simpa [φ, dist_eq_norm] using mem_ball_zero_iff.mp hmem
          have huK : u ∈ closedBall x₀ (3 * r / 4) := by
            rw [mem_closedBall]
            calc dist u x₀ ≤ dist u z + dist z x₀ := dist_triangle u z x₀
              _ ≤ δ n + r / 2 := add_le_add huz.le (mem_ball.mp hz).le
              _ ≤ r / 4 + r / 2 := add_le_add (hδ_le n) le_rfl
              _ = 3 * r / 4 := by ring
          have huB : u ∈ B := closedBall_subset_ball (by linarith) huK
          simp only [A_ext, if_pos huB]
          have hdist_A : dist (A u c j) (A z c j) < ε / 2 := hη_prop (lt_trans huz hδ_lt)
          rw [Real.dist_eq] at hdist_A
          exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hdist_A.le) (hψ_nonneg u)
      have hmeas_sub : AEStronglyMeasurable (fun u => (A_ext c j u - A z c j) * ψ u) volume := by
        have h1 : AEStronglyMeasurable (A_ext c j) volume := by
          have : A_ext c j = B.indicator (fun u => A u c j) := by ext u; simp [A_ext, Set.indicator]
          rw [this]
          exact (aestronglyMeasurable_indicator_iff measurableSet_ball).mpr
              ((hA_entry_cd c j).continuousOn.aestronglyMeasurable measurableSet_ball)
        exact (h1.sub aestronglyMeasurable_const).mul
          (((φ n).contDiff_normed (n := 1) (μ := volume)).comp (contDiff_const.sub contDiff_id)).continuous.aestronglyMeasurable
      calc ‖∫ u, (A_ext c j u - A z c j) * ψ u‖
          ≤ ∫ u, ‖(A_ext c j u - A z c j) * ψ u‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ u, (ε / 2) * ψ u :=
            integral_mono (hdom.mono' hmeas_sub.norm (Eventually.of_forall fun u => by
              simpa [norm_norm] using hpt u)) hdom hpt
        _ = ε / 2 := by rw [integral_const_mul, hψ_int, mul_one]
    rw [Real.dist_eq, hsub]
    have : ‖∫ u, (A_ext c j u - A z c j) * ψ u‖ < ε := lt_of_le_of_lt hle_half (half_lt_self hε)
    simpa [Real.norm_eq_abs] using this
  -- Uniform bound on A on closedBall x₀ (3r/4) for dominated convergence
  have hA_bound : ∃ M_A : ℝ, 0 ≤ M_A ∧ ∀ (c j : Fin d) (z : Fin d → ℝ) (n : ℕ),
      z ∈ B' → ‖∫ u, A_ext c j u * ρ n (z - u)‖ ≤ M_A := by
    have hcomp_K : IsCompact (closedBall x₀ (3 * r / 4)) := isCompact_closedBall _ _
    have hK_sub : closedBall x₀ (3 * r / 4) ⊆ B := closedBall_subset_ball (by linarith)
    have hpair : ∀ p : Fin d × Fin d, ∃ M0 : ℝ, 0 ≤ M0 ∧
        ∀ u ∈ closedBall x₀ (3 * r / 4), ‖A u p.1 p.2‖ ≤ M0 := by
      rintro ⟨c, j⟩
      rcases (hcomp_K.image_of_continuousOn ((hA_entry_cd c j).continuousOn.mono hK_sub)).isBounded.subset_closedBall 0
        with ⟨M0, hM0⟩
      exact ⟨max 0 M0, le_max_left _ _, fun u hu =>
        le_trans (mem_closedBall_zero_iff.mp (hM0 ⟨u, hu, rfl⟩)) (le_max_right _ _)⟩
    choose M0 hM0_nn hM0_le using hpair
    refine ⟨∑ p : Fin d × Fin d, M0 p, Finset.sum_nonneg fun p _ => hM0_nn p, fun c j z n hz => ?_⟩
    let M_A := ∑ p : Fin d × Fin d, M0 p
    let ψ : (Fin d → ℝ) → ℝ := fun u => ρ n (z - u)
    have hψ_nonneg : ∀ u, 0 ≤ ψ u := fun u => (φ n).nonneg_normed (z - u)
    have hψ_int : ∫ u, ψ u = 1 := by
      simp only [ψ]; rw [integral_sub_left_eq_self]; exact (φ n).integral_normed
    have hψ_integrable : Integrable ψ volume :=
      (((φ n).contDiff_normed (n := 1) (μ := volume)).comp (contDiff_const.sub contDiff_id)).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z (δ n)) (by
          intro u hu
          have hmem : z - u ∈ Function.support (ρ n) := hu
          rw [ContDiffBump.support_normed_eq] at hmem
          rw [mem_closedBall, dist_comm]
          simpa [φ, dist_eq_norm] using (mem_ball_zero_iff.mp hmem).le))
    have hpt : ∀ u, ‖A_ext c j u * ψ u‖ ≤ M_A * ψ u := by
      intro u
      rw [norm_mul, Real.norm_of_nonneg (hψ_nonneg u)]
      by_cases huψ : ψ u = 0
      · simp [huψ]
      · have hmem : z - u ∈ Function.support (ρ n) := huψ
        rw [ContDiffBump.support_normed_eq] at hmem
        have huz : dist u z < δ n := by
          rw [dist_comm]; simpa [φ, dist_eq_norm] using mem_ball_zero_iff.mp hmem
        have huK : u ∈ closedBall x₀ (3 * r / 4) := by
          rw [mem_closedBall]
          calc dist u x₀ ≤ dist u z + dist z x₀ := dist_triangle u z x₀
            _ ≤ δ n + r / 2 := add_le_add huz.le (mem_ball.mp hz).le
            _ ≤ r / 4 + r / 2 := add_le_add (hδ_le n) le_rfl
            _ = 3 * r / 4 := by ring
        have huB : u ∈ B := hK_sub huK
        simp only [A_ext, if_pos huB]
        exact mul_le_mul_of_nonneg_right
          (le_trans (hM0_le (c, j) u huK)
            (Finset.single_le_sum (fun p _ => hM0_nn p) (Finset.mem_univ (c, j))))
          (hψ_nonneg u)
    have hmeas : AEStronglyMeasurable (fun u => A_ext c j u * ψ u) volume := by
      have h1 : AEStronglyMeasurable (A_ext c j) volume := by
        have : A_ext c j = B.indicator (fun u => A u c j) := by ext u; simp [A_ext, Set.indicator]
        rw [this]
        exact (aestronglyMeasurable_indicator_iff measurableSet_ball).mpr
              ((hA_entry_cd c j).continuousOn.aestronglyMeasurable measurableSet_ball)
      exact h1.mul (((φ n).contDiff_normed (n := 1) (μ := volume)).comp (contDiff_const.sub contDiff_id)).continuous.aestronglyMeasurable
    calc ‖∫ u, A_ext c j u * ψ u‖
        ≤ ∫ u, ‖A_ext c j u * ψ u‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ u, M_A * ψ u :=
          integral_mono ((hψ_integrable.const_mul M_A).mono' hmeas.norm
            (Eventually.of_forall fun u => by simpa [norm_norm] using hpt u))
            (hψ_integrable.const_mul M_A) hpt
      _ = M_A := by rw [integral_const_mul, hψ_int, mul_one]
  rcases hA_bound with ⟨M_A, hMA_nn, hMA_le⟩
  -- 1D FTC along line segment for fcn c n, and limit as n → ∞
  have hdiff_tend : ∀ (c : Fin d) (x y : Fin d → ℝ), x ∈ B' → y ∈ B' →
      Tendsto (fun n => fcn c n x - fcn c n y) atTop
        (𝓝 (∫ t in (0 : ℝ)..1, ∑ j : Fin d, A (y + t • (x - y)) c j * (x j - y j))) := by
    intro c x y hx hy
    have hseg_mem : ∀ t ∈ Set.uIcc (0 : ℝ) 1, y + t • (x - y) ∈ B' := by
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      have heq : y + t • (x - y) = (1 - t) • y + t • x := by
        simp [sub_smul, smul_sub]; abel
      rw [heq]
      exact (convex_ball x₀ (r / 2)) hy hx (sub_nonneg.mpr ht.2) ht.1 (by ring)
    have hftc : ∀ n : ℕ, fcn c n x - fcn c n y =
        ∫ t in (0 : ℝ)..1,
          ∑ j : Fin d, (∫ u, A_ext c j u * ρ n ((y + t • (x - y)) - u)) * (x j - y j) := by
      intro n
      let γ : ℝ → Fin d → ℝ := fun t => y + t • (x - y)
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun s => fcn c n (γ s))
            (∑ j : Fin d, (∫ u, A_ext c j u * ρ n (γ t - u)) * (x j - y j)) t := by
        intro t ht
        have hγ_d : HasDerivAt γ (x - y) t := by
          have h := ((hasDerivAt_id t).smul_const (x - y)).const_add y
          rwa [one_smul] at h
        have hfcn_cd : ContDiff ℝ ∞ (fcn c n) :=
          ((φ n).hasCompactSupport_normed).contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) (φ n).contDiff_normed (hfc_locint c)
        have hfd : HasFDerivAt (fcn c n) (fderiv ℝ (fcn c n) (γ t)) (γ t) :=
          (hfcn_cd.differentiable (by simp) (γ t)).hasFDerivAt
        have hcomp := hfd.comp_hasDerivAt t hγ_d
        have hderiv_eq : fderiv ℝ (fcn c n) (γ t) (x - y) =
            ∑ j : Fin d, (∫ u, A_ext c j u * ρ n (γ t - u)) * (x j - y j) := by
          have hv_sum : x - y = ∑ j : Fin d, (x j - y j) • Pi.single j (1 : ℝ) := by
            ext m; simp [Finset.sum_apply, Pi.single_apply]
          conv_lhs => rw [hv_sum]
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ => by
            rw [map_smul, smul_eq_mul, mul_comm, hfcn_deriv c j n (γ t) (hseg_mem t ht)]
        exact hderiv_eq ▸ hcomp
      have hint : IntervalIntegrable (fun t =>
          ∑ j : Fin d, (∫ u, A_ext c j u * ρ n (γ t - u)) * (x j - y j)) volume 0 1 := by
        have hcont : ContinuousOn (fun t => fderiv ℝ (fcn c n) (γ t) (x - y)) (Set.uIcc 0 1) := by
          have hfcn_cd : ContDiff ℝ ∞ (fcn c n) :=
            ((φ n).hasCompactSupport_normed).contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) (φ n).contDiff_normed (hfc_locint c)
          have h1 : Continuous (fun t => fderiv ℝ (fcn c n) (γ t) (x - y)) :=
            ((ContinuousLinearMap.apply ℝ ℝ (x - y)).continuous.comp
              (hfcn_cd.fderiv_right (m := (1 : ℕ∞))
            (by exact_mod_cast (le_top : (1 : ℕ∞) + 1 ≤ ⊤))).continuous).comp
              (continuous_const.add (continuous_id.smul continuous_const))
          exact h1.continuousOn
        have heq_on : Set.EqOn
            (fun t => ∑ j : Fin d, (∫ u, A_ext c j u * ρ n (γ t - u)) * (x j - y j))
            (fun t => fderiv ℝ (fcn c n) (γ t) (x - y)) (Set.uIcc 0 1) := by
          intro t ht
          dsimp only
          have hv_sum : x - y = ∑ j : Fin d, (x j - y j) • Pi.single j (1 : ℝ) := by
            ext m; simp [Finset.sum_apply, Pi.single_apply]
          have h1 : fderiv ℝ (fcn c n) (γ t) (x - y) =
              ∑ j : Fin d, (x j - y j) * fderiv ℝ (fcn c n) (γ t) (Pi.single j (1 : ℝ)) := by
            conv_lhs => rw [hv_sum]
            rw [map_sum]
            refine Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
          rw [h1]
          refine Finset.sum_congr rfl fun j _ => by
            rw [mul_comm, hfcn_deriv c j n (γ t) (hseg_mem t ht)]
        exact (hcont.congr heq_on).intervalIntegrable
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
      simpa [γ] using this.symm
    simp_rw [hftc]
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (bound := fun _ => ∑ j : Fin d, M_A * ‖x j - y j‖)
    · refine Eventually.of_forall fun n => ?_
      have hfcn_cd : ContDiff ℝ ∞ (fcn c n) :=
        ((φ n).hasCompactSupport_normed).contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) (φ n).contDiff_normed (hfc_locint c)
      have hcont : Continuous (fun t : ℝ => fderiv ℝ (fcn c n) (y + t • (x - y)) (x - y)) :=
        ((ContinuousLinearMap.apply ℝ ℝ (x - y)).continuous.comp
          (hfcn_cd.fderiv_right (m := (1 : ℕ∞))
            (by exact_mod_cast (le_top : (1 : ℕ∞) + 1 ≤ ⊤))).continuous).comp
          (continuous_const.add (continuous_id.smul continuous_const))
      have heq : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
          (∑ j : Fin d, (∫ u, A_ext c j u * ρ n ((y + t • (x - y)) - u)) * (x j - y j)) =
          fderiv ℝ (fcn c n) (y + t • (x - y)) (x - y) := by
        intro t ht
        let z := y + t • (x - y)
        have hv_sum : x - y = ∑ j : Fin d, (x j - y j) • Pi.single j (1 : ℝ) := by
          ext m; simp [Finset.sum_apply, Pi.single_apply]
        have h1 : fderiv ℝ (fcn c n) z (x - y) =
            ∑ j : Fin d, (x j - y j) * fderiv ℝ (fcn c n) z (Pi.single j (1 : ℝ)) := by
          conv_lhs => rw [hv_sum]
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
        change (∑ j : Fin d, (∫ u, A_ext c j u * ρ n (z - u)) * (x j - y j)) =
          fderiv ℝ (fcn c n) z (x - y)
        rw [h1]
        refine Finset.sum_congr rfl fun j _ => by
          rw [mul_comm, hfcn_deriv c j n z (hseg_mem t (Set.uIoc_subset_uIcc ht))]
      exact (hcont.aestronglyMeasurable).congr
        (by filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht using (heq t ht).symm)
    · refine Eventually.of_forall fun n => ?_
      filter_upwards with t ht
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        (hMA_le c j (y + t • (x - y)) n (hseg_mem t (Set.uIoc_subset_uIcc ht))) (norm_nonneg _)
    · exact intervalIntegrable_const
    · filter_upwards with t ht
      exact tendsto_finsetSum _ fun j _ =>
        (hA_conv_tend c j (y + t • (x - y)) (hseg_mem t (Set.uIoc_subset_uIcc ht))).mul_const _
  -- Pick x₁ ∈ B' where fcn c n x₁ → f x₁ c for all c : Fin d
  have hφ_tend : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) := by
    simp only [φ, δ]
    exact tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
  have hφ_ratio : ∀ᶠ n in atTop, (φ n).rOut ≤ 2 * (φ n).rIn :=
    Eventually.of_forall fun n => by simp only [φ]; linarith
  have hae_f : ∀ᵐ x ∂(volume.restrict B'), ∀ c : Fin d,
      Tendsto (fun n => fcn c n x) atTop (𝓝 (f x c)) := by
    rw [ae_all_iff]
    intro c
    have h1 := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      (μ := volume) hφ_tend hφ_ratio (hfc_locint c)
    filter_upwards [ae_restrict_of_ae h1, self_mem_ae_restrict measurableSet_ball] with x hx hxB'
    have hxB : x ∈ B := hB'_sub hxB'
    simpa [fcn, fc, hxB] using hx
  have hx1_ex : ∃ x₁ ∈ B', ∀ c : Fin d, Tendsto (fun n => fcn c n x₁) atTop (𝓝 (f x₁ c)) := by
    by_contra hempty
    push Not at hempty
    have h0 : volume B' = 0 := by
      rw [ae_restrict_iff' measurableSet_ball, ae_iff] at hae_f
      have hsub : B' ⊆ {x | ¬ ∀ c : Fin d, Tendsto (fun n => fcn c n x) atTop (𝓝 (f x c))} :=
        fun x hx h => by rcases hempty x hx with ⟨c, hc⟩; exact hc (h c)
      have hnull : volume (B' ∩ {x | ¬ ∀ c : Fin d, Tendsto (fun n => fcn c n x) atTop (𝓝 (f x c))}) = 0 := by
        convert hae_f using 2; ext x; simp [B']
      rwa [Set.inter_eq_left.mpr hsub] at hnull
    exact (Measure.IsOpenPosMeasure.open_pos B' hB'_open (nonempty_ball.mpr (half_pos hr))) h0
  rcases hx1_ex with ⟨x₁, hx₁_B', hx₁_tend⟩
  -- Define F(x) c = f x₁ c + ∫ t in 0..1, ∑ j, A (x₁ + t • (x - x₁)) c j * (x j - x₁ j)
  let F : (Fin d → ℝ) → (Fin d → ℝ) := fun x c =>
    f x₁ c + ∫ t in (0 : ℝ)..1, ∑ j : Fin d, A (x₁ + t • (x - x₁)) c j * (x j - x₁ j)
  -- For EVERY x ∈ B', fcn c n x → F x c
  have hfcn_tend_F : ∀ (c : Fin d) (x : Fin d → ℝ), x ∈ B' →
      Tendsto (fun n => fcn c n x) atTop (𝓝 (F x c)) := by
    intro c x hx
    have h1 := (hx₁_tend c).add (hdiff_tend c x x₁ hx hx₁_B')
    have heq : (fun n => fcn c n x₁ + (fcn c n x - fcn c n x₁)) = fun n => fcn c n x := by
      ext n; ring
    rwa [heq] at h1
  -- Therefore F x c - F y c = ∫ t in 0..1, ∑ j, A (y + t • (x - y)) c j * (x j - y j) for all x, y ∈ B'
  have hF_diff : ∀ (c : Fin d) (x y : Fin d → ℝ), x ∈ B' → y ∈ B' →
      F x c - F y c = ∫ t in (0 : ℝ)..1, ∑ j : Fin d, A (y + t • (x - y)) c j * (x j - y j) := by
    intro c x y hx hy
    exact tendsto_nhds_unique ((hfcn_tend_F c x hx).sub (hfcn_tend_F c y hy))
      (hdiff_tend c x y hx hy)
  -- Therefore HasFDerivAt (fun x => F x c) (fun v => ∑ j, A y c j * v j) y for every y ∈ B'
  let LA : Fin d → (Fin d → ℝ) → ((Fin d → ℝ) →L[ℝ] ℝ) := fun c y =>
    ∑ j : Fin d, A y c j • ContinuousLinearMap.proj (R := ℝ) j
  have hF_hasFDeriv : ∀ (c : Fin d) (y : Fin d → ℝ), y ∈ B' →
      HasFDerivAt (fun x => F x c) (LA c y) y := by
    intro c y hy
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    have hcont_j : ∀ j : Fin d, ContinuousAt (fun z => A z c j) y := fun j =>
      (hA_entry_cd c j).continuousOn.continuousAt (hB_open.mem_nhds (hB'_sub hy))
    have hε_d : 0 < ε / ((d : ℝ) + 1) := by positivity
    have hex_η : ∀ j : Fin d, ∃ η > 0, ∀ z, dist z y < η → ‖A z c j - A y c j‖ < ε / ((d : ℝ) + 1) := by
      intro j
      rcases Metric.continuousAt_iff.mp (hcont_j j) (ε / ((d : ℝ) + 1)) hε_d with ⟨η, hη_pos, hη⟩
      exact ⟨η, hη_pos, fun z hz => by simpa [Real.dist_eq, Real.norm_eq_abs] using hη hz⟩
    choose η hη_pos hη_le using hex_η
    rcases Metric.isOpen_iff.mp hB'_open y hy with ⟨ry, hry_pos, hry_sub⟩
    let ρ₀ : ℝ := min ry (Finset.univ.inf' Finset.univ_nonempty (fun j => η j))
    have hρ₀_pos : 0 < ρ₀ := by
      apply lt_min hry_pos
      rw [Finset.lt_inf'_iff]
      exact fun j _ => hη_pos j
    rw [Metric.eventually_nhds_iff]
    refine ⟨ρ₀, hρ₀_pos, fun h hh => ?_⟩
    rw [dist_zero_right] at hh
    have hyh_mem : y + h ∈ B' := by
      apply hry_sub
      rw [mem_ball, dist_eq_norm]
      simpa using lt_of_lt_of_le hh (min_le_left _ _)
    have hdiff := hF_diff c (y + h) y hyh_mem hy
    simp only [Pi.add_apply, add_sub_cancel_left] at hdiff
    have hLA_val : LA c y h = ∫ _t in (0 : ℝ)..1, ∑ j : Fin d, A y c j * h j := by
      simp [LA, smul_eq_mul]
    have hcont_seg : ContinuousOn (fun t : ℝ => ∑ j : Fin d, A (y + t • h) c j * h j) (Set.uIcc 0 1) := by
      refine continuousOn_finsetSum _ fun j _ => ContinuousOn.mul ?_ continuousOn_const
      refine (hA_entry_cd c j).continuousOn.comp
        (continuous_const.add (continuous_id.smul continuous_const)).continuousOn ?_
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      have heq : y + t • h = (1 - t) • y + t • (y + h) := by
        simp [sub_smul, smul_add]; abel
      dsimp only
      rw [heq]
      exact hB'_sub ((convex_ball x₀ (r / 2)) hy hyh_mem (sub_nonneg.mpr ht.2) ht.1 (by ring))
    have hsub_int : F (y + h) c - F y c - LA c y h =
        ∫ t in (0 : ℝ)..1, ∑ j : Fin d, (A (y + t • h) c j - A y c j) * h j := by
      rw [hdiff, hLA_val, ← intervalIntegral.integral_sub hcont_seg.intervalIntegrable intervalIntegrable_const]
      congr 1; ext t; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsub_int]
    have hnorm_bound : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
        ‖∑ j : Fin d, (A (y + t • h) c j - A y c j) * h j‖ ≤ ε * ‖h‖ := by
      intro t ht
      rw [Set.uIoc_of_le zero_le_one] at ht
      calc ‖∑ j : Fin d, (A (y + t • h) c j - A y c j) * h j‖
          ≤ ∑ j : Fin d, ‖A (y + t • h) c j - A y c j‖ * ‖h j‖ := by
            refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j _ => by rw [norm_mul])
        _ ≤ ∑ _j : Fin d, (ε / ((d : ℝ) + 1)) * ‖h‖ := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hdist_th : dist (y + t • h) y < η j := by
              rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le]
              calc t * ‖h‖ ≤ 1 * ‖h‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
                _ = ‖h‖ := one_mul _
                _ < ρ₀ := hh
                _ ≤ Finset.univ.inf' Finset.univ_nonempty (fun j => η j) := min_le_right _ _
                _ ≤ η j := Finset.inf'_le _ (Finset.mem_univ j)
            exact mul_le_mul (hη_le j (y + t • h) hdist_th).le (norm_le_pi_norm h j)
              (norm_nonneg _) hε_d.le
        _ = (d : ℝ) * (ε / ((d : ℝ) + 1)) * ‖h‖ := by simp [mul_assoc]
        _ ≤ ε * ‖h‖ := by
            apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
            have hd_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
            rw [mul_div_assoc', div_le_iff₀ hd_pos]
            nlinarith
    have := intervalIntegral.norm_integral_le_of_norm_le_const hnorm_bound
    simpa using this
  -- Conclude ContDiffOn ℝ ∞ F B' using contDiffOn_infty_iff_fderiv_of_isOpen!
  have hF_cd : ContDiffOn ℝ ∞ F B' := by
    rw [contDiffOn_pi]
    intro c
    rw [contDiffOn_infty_iff_fderiv_of_isOpen hB'_open]
    refine ⟨fun y hy => (hF_hasFDeriv c y hy).differentiableAt.differentiableWithinAt, ?_⟩
    have hfd_eq : Set.EqOn (fderiv ℝ (fun x => F x c)) (LA c) B' :=
      fun y hy => (hF_hasFDeriv c y hy).fderiv
    refine ContDiffOn.congr ?_ hfd_eq
    refine ContDiffOn.sum fun j _ => ?_
    exact ((hA_entry_cd c j).mono hB'_sub).smul contDiffOn_const
  -- And f =ᵐ[volume.restrict B'] F
  refine ⟨F, hF_cd, ?_⟩
  filter_upwards [hae_f, self_mem_ae_restrict measurableSet_ball] with x hx hxB'
  ext c
  exact tendsto_nhds_unique (hx c) (hfcn_tend_F c x hxB')

/-! Section 7: Gluing local smooth representatives on `Ω` -/

lemma glue_local_smooth {d : ℕ} {Ω : Set (Fin d → ℝ)} (_hΩ : IsOpen Ω)
    {f : (Fin d → ℝ) → (Fin d → ℝ)}
    (hloc : ∀ x ∈ Ω, ∃ U : Set (Fin d → ℝ), IsOpen U ∧ x ∈ U ∧ U ⊆ Ω ∧
      ∃ F : (Fin d → ℝ) → (Fin d → ℝ), ContDiffOn ℝ ∞ F U ∧ f =ᵐ[volume.restrict U] F) :
    ∃ F : (Fin d → ℝ) → (Fin d → ℝ),
      ContDiffOn ℝ ∞ F Ω ∧ f =ᵐ[volume.restrict Ω] F := by
  classical
  have hchoice : ∀ x : Fin d → ℝ, ∃ (U : Set (Fin d → ℝ)) (F : (Fin d → ℝ) → (Fin d → ℝ)),
      x ∈ Ω → IsOpen U ∧ x ∈ U ∧ U ⊆ Ω ∧ ContDiffOn ℝ ∞ F U ∧ f =ᵐ[volume.restrict U] F := by
    intro x
    by_cases hx : x ∈ Ω
    · rcases hloc x hx with ⟨U, hU_open, hxU, hU_sub, F, hF_cd, hF_ae⟩
      exact ⟨U, F, fun _ => ⟨hU_open, hxU, hU_sub, hF_cd, hF_ae⟩⟩
    · exact ⟨∅, 0, fun h => (hx h).elim⟩
  choose U F_loc hUF using hchoice
  -- Two continuous functions that agree a.e. on an open set agree everywhere on it
  have hagree : ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ z ∈ U x ∩ U y, F_loc x z = F_loc y z := by
    intro x hx y hy z hz
    rcases hUF x hx with ⟨hUx_open, _, _, hFx_cd, hFx_ae⟩
    rcases hUF y hy with ⟨hUy_open, _, _, hFy_cd, hFy_ae⟩
    let V := U x ∩ U y
    have hV_open : IsOpen V := hUx_open.inter hUy_open
    have hae_eq : F_loc x =ᵐ[volume.restrict V] F_loc y :=
      (hFx_ae.filter_mono (ae_mono (Measure.restrict_mono Set.inter_subset_left le_rfl))).symm.trans
        (hFy_ae.filter_mono (ae_mono (Measure.restrict_mono Set.inter_subset_right le_rfl)))
    by_contra hne
    let W := {w ∈ V | F_loc x w ≠ F_loc y w}
    have hW_open : IsOpen W := by
      have hcont_sub : ContinuousOn (fun w => F_loc x w - F_loc y w) V :=
        (hFx_cd.continuousOn.mono Set.inter_subset_left).sub
          (hFy_cd.continuousOn.mono Set.inter_subset_right)
      have hW_eq : W = V ∩ (fun w => F_loc x w - F_loc y w) ⁻¹' {0}ᶜ := by
        ext w; simp [W, sub_eq_zero]
      rw [hW_eq]
      exact hcont_sub.isOpen_inter_preimage hV_open isOpen_compl_singleton
    have hW_pos : volume W ≠ 0 := Measure.IsOpenPosMeasure.open_pos W hW_open ⟨z, hz, hne⟩
    have hW_zero : volume W = 0 := by
      change ∀ᵐ w ∂volume.restrict V, F_loc x w = F_loc y w at hae_eq
      rw [ae_restrict_iff' hV_open.measurableSet, ae_iff] at hae_eq
      convert hae_eq using 2
      ext w; simp [W]
    exact hW_pos hW_zero
  -- Define global F(x) = F_loc x x
  let F : (Fin d → ℝ) → (Fin d → ℝ) := fun x => F_loc x x
  have hF_eq_loc : ∀ x ∈ Ω, Set.EqOn F (F_loc x) (U x) := by
    intro x hx y hy
    have hyΩ : y ∈ Ω := (hUF x hx).2.2.1 hy
    exact hagree y hyΩ x hx y ⟨(hUF y hyΩ).2.1, hy⟩
  have hF_cd : ContDiffOn ℝ ∞ F Ω := by
    intro x hx
    rcases hUF x hx with ⟨hUx_open, hxU, _, hFx_cd, _⟩
    have hcd_at : ContDiffAt ℝ ∞ F x :=
      (hFx_cd.contDiffAt (hUx_open.mem_nhds hxU)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hUx_open.mem_nhds hxU) (fun y hy => hF_eq_loc x hx hy))
    exact hcd_at.contDiffWithinAt
  -- Countable subcover of Ω by U x (SecondCountableTopology)
  have hF_ae : f =ᵐ[volume.restrict Ω] F := by
    have hcov : Ω ⊆ ⋃ x ∈ Ω, U x := fun x hx => Set.mem_biUnion hx (hUF x hx).2.1
    rcases TopologicalSpace.isOpen_iUnion_countable (fun x : Ω => U x.1)
      (fun x => (hUF x.1 x.2).1) with ⟨t, ht_count, ht_eq⟩
    have hΩ_eq : Ω = ⋃ x ∈ t, U x.1 := by
      apply Set.Subset.antisymm
      · intro z hz
        have hz_in : z ∈ ⋃ x : Ω, U x.1 := Set.mem_iUnion.mpr ⟨⟨z, hz⟩, (hUF z hz).2.1⟩
        rwa [← ht_eq] at hz_in
      · exact Set.iUnion₂_subset fun x _ => (hUF x.1 x.2).2.2.1
    change ∀ᵐ z ∂volume.restrict Ω, f z = F z
    rw [hΩ_eq, ae_restrict_iff' (MeasurableSet.biUnion ht_count fun x _ => (hUF x.1 x.2).1.measurableSet)]
    have hnull_each : ∀ x ∈ t, volume (U x.1 ∩ {z | f z ≠ F z}) = 0 := by
      intro x _
      rcases hUF x.1 x.2 with ⟨hUx_open, _, _, _, hFx_ae⟩
      have hF_ae_x : f =ᵐ[volume.restrict (U x.1)] F :=
        hFx_ae.trans (Filter.EventuallyEq.symm
          (ae_restrict_of_forall_mem hUx_open.measurableSet (fun y hy => hF_eq_loc x.1 x.2 hy)))
      change ∀ᵐ z ∂volume.restrict (U x.1), f z = F z at hF_ae_x
      rw [ae_restrict_iff' hUx_open.measurableSet, ae_iff] at hF_ae_x
      convert hF_ae_x using 2
      ext z; simp
    rw [ae_iff]
    have hsub : {z | ¬ (z ∈ ⋃ x ∈ t, U x.1 → f z = F z)} = ⋃ x ∈ t, (U x.1 ∩ {z | f z ≠ F z}) := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Classical.not_imp, exists_prop]; tauto
    rw [hsub]
    exact measure_biUnion_null_iff ht_count |>.mpr hnull_each
  exact ⟨F, hF_cd, hF_ae⟩

end PDE

end OMA.P_mo_300700

theorem OMA.solution : type_of% @OMA.S_mo_300700.main := by
  intro d k p Ω f df M _hd_even hk_even hd3 hk2 hkd hp hΩ hf_lp hdf_lp hweak hdet hM_smooth hM_inv hcomp
  apply OMA.P_mo_300700.glue_local_smooth hΩ
  intro x₀ hx₀
  rcases OMA.P_mo_300700.exists_local_smooth_lift hk2 hkd hk_even hΩ hdet hM_smooth hM_inv hcomp hx₀
    with ⟨r, B_mat, hr_pos, hball_sub, hB_cd, hB_unit, hdf_pm⟩
  rcases OMA.P_mo_300700.sign_ae_const_on_half_ball hd3 hp hdf_lp hweak hr_pos hball_sub
      hB_cd hB_unit hdf_pm with ⟨c, _, hdf_c⟩
  have hA_cd : ∀ a b : Fin d, ContDiffOn ℝ ∞ (fun x => (c • B_mat x) a b) (Metric.ball x₀ (r / 2)) := by
    intro a b
    simpa [Matrix.smul_apply, smul_eq_mul] using
      contDiffOn_const.mul ((hB_cd a b).mono (Metric.ball_subset_ball (by linarith)))
  rcases OMA.P_mo_300700.exists_smooth_of_ae_smooth_deriv hd3 hp hf_lp hweak (half_pos hr_pos)
      ((Metric.ball_subset_ball (by linarith)).trans hball_sub) hA_cd hdf_c
    with ⟨F, hF_cd, hF_ae⟩
  exact ⟨Metric.ball x₀ (r / 2 / 2), Metric.isOpen_ball,
    Metric.mem_ball_self (by positivity),
    (Metric.ball_subset_ball (by linarith : r / 2 / 2 ≤ r)).trans hball_sub,
    F, hF_cd, hF_ae⟩

