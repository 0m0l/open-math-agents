import OMAReductions.R_mo_400861_R1

/-
Proof of mo-400861.R1.H1 (Brandl 2017 / Kaplansky 1945):
For every n >= 2 and every maximin selector opt on n x n real zero-sum games,
the expected support size of opt on a skew-symmetric random matrix with independent
Uniform[-1, 1] strictly upper-triangular entries equals n / 2.

Proof outline:
1. Skew-symmetric game value >= 0: using geometric Hahn-Banach separation on the compact
   convex image of the standard simplex and the closed nonnegative orthant, every maximin
   strategy p = opt M of a skew-symmetric matrix M satisfies M *v p <= 0 (equivalently
   p^T M >= 0) and complementary slackness p_i > 0 -> (M *v p)_i = 0.
2. Generic nondegeneracy: let Good M mean every even-sized principal submatrix M_T has
   det M_T != 0. For each even T, det(skew(A)_T) is a nonzero multivariate polynomial
   (witnessed by block-diagonal 2x2 skew blocks satisfying N * N = -1, hence det^2 = 1).
   By induction on the number of variables and Tonelli (measurePreserving_piFinSuccAbove),
   the zero set of any nonzero MvPolynomial has product-measure 0 under cond volume (Icc (-1) 1).
   Hence U = {A | Good (skew A)} is open with full measure (mu U^c = 0).
3. Sign-flip involution: for fixed k : Fin n, negating row k and column k (S_k M)
   preserves Good M (det(D_T M_T D_T) = det M_T) and is measure-preserving for mu.
   On Good M, comparing p = opt M and q = opt (S_k M) via the bilinear identity
   p_k b_k + q_k a_k = sum_{i != k} (p_i b_i + q_i a_i) and even-submatrix invertibility
   forces (p_k != 0 <-> q_k = 0).
4. Borel measurability on U: for every odd support S, adjugate construction produces an
   everywhere-continuous kernel vector v_S(A) of (skew A)_S that uniquely identifies
   supp(opt (skew A)) = S on U by sign and dual-feasibility inequalities.
   Thus B_k = {A in U | opt (skew A) k != 0} is measurable, swapped with U \ B_k by flip k,
   so mu(B_k) = 1 / 2 and lintegral of support cardinality = sum_k mu(B_k) = n / 2.
-/

namespace OMA.MO400861H1

open MeasureTheory ProbabilityTheory Finset Matrix
open scoped BigOperators Classical

/- Section 1: Basic skew-symmetric matrix definitions and sign flips -/

private def skew {n : ℕ} (A : Fin n → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i < j then A i j else if j < i then -A j i else 0

private lemma skew_anti {n : ℕ} (A : Fin n → Fin n → ℝ) (i j : Fin n) :
    skew A j i = -skew A i j := by
  unfold skew
  rcases lt_trichotomy i j with h | rfl | h
  · have h2 : ¬ j < i := not_lt.mpr h.le
    simp [h, h2]
  · simp
  · have h2 : ¬ i < j := not_lt.mpr h.le
    simp [h, h2]

private lemma skew_diag {n : ℕ} (A : Fin n → Fin n → ℝ) (i : Fin n) :
    skew A i i = 0 := by
  simp [skew]

private lemma continuous_skew_entry {n : ℕ} (i j : Fin n) :
    Continuous (fun A : Fin n → Fin n → ℝ => skew A i j) := by
  unfold skew
  by_cases h1 : i < j
  · simp only [h1, ↓reduceIte]
    exact (continuous_apply j).comp (continuous_apply i)
  · by_cases h2 : j < i
    · simp only [h1, h2, ↓reduceIte]
      exact Continuous.neg
        ((continuous_apply i).comp (continuous_apply j : Continuous fun A : Fin n → Fin n → ℝ => A j))
    · simp only [h1, h2, ↓reduceIte]
      exact continuous_const

private def signVec {n : ℕ} (k : Fin n) (i : Fin n) : ℝ :=
  if i = k then -1 else 1

private lemma signVec_sq {n : ℕ} (k i : Fin n) : signVec k i * signVec k i = 1 := by
  unfold signVec
  split_ifs <;> norm_num

private def flipMat {n : ℕ} (k : Fin n) (A : Fin n → Fin n → ℝ) : Fin n → Fin n → ℝ :=
  fun i j => signVec k i * signVec k j * A i j

private lemma skew_flipMat {n : ℕ} (k : Fin n) (A : Fin n → Fin n → ℝ) (i j : Fin n) :
    skew (flipMat k A) i j = signVec k i * signVec k j * skew A i j := by
  unfold skew flipMat
  by_cases h1 : i < j
  · simp [h1]
  · by_cases h2 : j < i
    · simp only [h1, h2, ↓reduceIte]
      ring
    · simp [h1, h2]

private lemma flipMat_invol {n : ℕ} (k : Fin n) (A : Fin n → Fin n → ℝ) :
    flipMat k (flipMat k A) = A := by
  ext i j
  unfold flipMat
  calc signVec k i * signVec k j * (signVec k i * signVec k j * A i j)
      = (signVec k i * signVec k i) * (signVec k j * signVec k j) * A i j := by ring
    _ = A i j := by rw [signVec_sq, signVec_sq]; ring

private def IsSkew {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j, M j i = -M i j

private lemma isSkew_skew {n : ℕ} (A : Fin n → Fin n → ℝ) : IsSkew (skew A) :=
  skew_anti A

private lemma skew_quad_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsSkew M)
    (x : Fin n → ℝ) : ∑ i, ∑ j, x i * M i j * x j = 0 := by
  have h1 : ∑ i, ∑ j, x i * M i j * x j = -(∑ i, ∑ j, x i * M i j * x j) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hM i j]
    ring
  linarith

private lemma skew_bilinear_anti {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsSkew M)
    (x y : Fin n → ℝ) :
    ∑ i, x i * (M.mulVec y i) = -(∑ i, y i * (M.mulVec x i)) := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hM i j]
  ring

/- Section 2: Hahn-Banach proof that maximin strategies of skew games satisfy M *v p <= 0 -/

private lemma opt_skew_mulVec_nonpos {n : ℕ} (hn : 1 ≤ n)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsSkew M) {p : Fin n → ℝ}
    (_hp0 : ∀ i, 0 ≤ p i) (_hp1 : ∑ i, p i = 1)
    (hopt : ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 →
      ∃ y : Fin n → ℝ, (∀ j, 0 ≤ y j) ∧ ∑ j, y j = 1 ∧
        ∀ y' : Fin n → ℝ, (∀ j, 0 ≤ y' j) → ∑ j, y' j = 1 →
          ∑ i, ∑ j, x i * M i j * y j ≤ ∑ i, ∑ j, p i * M i j * y' j) :
    ∀ i, M.mulVec p i ≤ 0 := by
  by_contra hnot
  push Not at hnot
  obtain ⟨j₀, hj₀⟩ := hnot
  have hrow_neg : ∑ i, p i * M i j₀ < 0 := by
    have heq : ∑ i, p i * M i j₀ = -M.mulVec p j₀ := by
      simp only [Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hM i j₀]
      ring
    linarith
  have hno_pos : ∀ x ∈ stdSimplex ℝ (Fin n), ¬ ∀ j, 0 ≤ ∑ i, x i * M i j := by
    intro x hx hall
    obtain ⟨y, hy0, hy1, hyopt⟩ := hopt x hx.1 hx.2
    let e0 : Fin n → ℝ := fun j => if j = j₀ then 1 else 0
    have he0_0 : ∀ j, 0 ≤ e0 j := fun j => by unfold e0; split_ifs <;> norm_num
    have he0_1 : ∑ j, e0 j = 1 := by simp [e0]
    have hle := hyopt e0 he0_0 he0_1
    have hrhs : ∑ i, ∑ j, p i * M i j * e0 j = ∑ i, p i * M i j₀ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [e0]
    have hlhs : 0 ≤ ∑ i, ∑ j, x i * M i j * y j := by
      rw [Finset.sum_comm]
      refine Finset.sum_nonneg fun j _ => ?_
      have hfac : ∑ i, x i * M i j * y j = y j * ∑ i, x i * M i j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hfac]
      exact mul_nonneg (hy0 j) (hall j)
    linarith
  let L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun x j => ∑ i, x i * M i j
      map_add' := fun x y => by ext j; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring }
  have hL_cont : Continuous L := by
    rw [continuous_pi_iff]
    intro j
    exact continuous_finsetSum Finset.univ fun i _ => (continuous_apply i).mul continuous_const
  let s : Set (Fin n → ℝ) := L '' stdSimplex ℝ (Fin n)
  let t : Set (Fin n → ℝ) := {z : Fin n → ℝ | ∀ j, 0 ≤ z j}
  have hs_conv : Convex ℝ s := (convex_stdSimplex ℝ (Fin n)).linear_image L
  have hs_comp : IsCompact s := (isCompact_stdSimplex ℝ (Fin n)).image hL_cont
  have ht_conv : Convex ℝ t := by
    intro a ha b hb ca cb hca hcb _ j
    exact add_nonneg (mul_nonneg hca (ha j)) (mul_nonneg hcb (hb j))
  have ht_closed : IsClosed t := by
    have : t = ⋂ j : Fin n, {z : Fin n → ℝ | 0 ≤ z j} := by ext z; simp [t]
    rw [this]
    exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)
  have hdisj : Disjoint s t := by
    rw [Set.disjoint_left]
    rintro z ⟨x, hx, rfl⟩ hz
    exact hno_pos x hx hz
  obtain ⟨f, u, v, hfu, huv, hfv⟩ :=
    geometric_hahn_banach_compact_closed hs_conv hs_comp ht_conv ht_closed hdisj
  have h0_mem : (0 : Fin n → ℝ) ∈ t := fun _ => le_rfl
  have hv_neg : v < 0 := by simpa using hfv 0 h0_mem
  have hu_neg : u < 0 := huv.trans hv_neg
  let w : Fin n → ℝ := fun j => f (Pi.single j 1)
  have hf_eq : ∀ z : Fin n → ℝ, f z = ∑ j, z j * w j := by
    intro z
    have hz : z = ∑ j : Fin n, z j • Pi.single j (1 : ℝ) := by
      ext k
      simp [Pi.single_apply]
    conv_lhs => rw [hz]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => by simp [w]
  have hw_nonneg : ∀ j, 0 ≤ w j := by
    intro j
    by_contra hneg
    push Not at hneg
    let c : ℝ := (|v| + 1) / (-w j)
    have hc_pos : 0 ≤ c := div_nonneg (by positivity) (by linarith)
    have hmem : c • Pi.single j (1 : ℝ) ∈ t := by
      intro k
      by_cases hkj : k = j
      · subst hkj; simp [hc_pos]
      · simp [Pi.single_eq_of_ne hkj]
    have hlt := hfv (c • Pi.single j 1) hmem
    have heval : f (c • Pi.single j 1) = c * w j := by simp [w]
    rw [heval] at hlt
    have hval : c * w j = -(|v| + 1) := by
      dsimp [c]
      field_simp [ne_of_lt hneg]
    linarith [neg_abs_le v]
  have hw_sum_pos : 0 < ∑ j, w j := by
    by_contra hle
    push Not at hle
    have hsum0 : ∑ j, w j = 0 := le_antisymm hle (Finset.sum_nonneg fun j _ => hw_nonneg j)
    have hw0 : ∀ j, w j = 0 := fun j =>
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hw_nonneg i).mp hsum0 j (Finset.mem_univ j)
    let x0 : Fin n → ℝ := fun i => if i = ⟨0, hn⟩ then 1 else 0
    have hx0 : x0 ∈ stdSimplex ℝ (Fin n) :=
      ⟨fun i => by unfold x0; split_ifs <;> norm_num, by simp [x0]⟩
    have hlt := hfu (L x0) ⟨x0, hx0, rfl⟩
    rw [hf_eq] at hlt
    simp only [hw0, mul_zero, Finset.sum_const_zero] at hlt
    linarith
  let x : Fin n → ℝ := fun j => w j / ∑ k, w k
  have hx_mem : x ∈ stdSimplex ℝ (Fin n) := by
    refine ⟨fun j => div_nonneg (hw_nonneg j) hw_sum_pos.le, ?_⟩
    rw [← Finset.sum_div, div_self hw_sum_pos.ne']
  have hfx := hfu (L x) ⟨x, hx_mem, rfl⟩
  rw [hf_eq] at hfx
  have hfx0 : ∑ j, L x j * w j = 0 := by
    have hrew : ∑ j, L x j * w j = (∑ k, w k) * ∑ i, ∑ j, x i * M i j * x j := by
      rw [Finset.mul_sum]
      conv_lhs =>
        arg 2; ext j
        rw [show L x j = ∑ i, x i * M i j from rfl, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hwx : w j = (∑ k, w k) * x j := by
        dsimp [x]
        field_simp [hw_sum_pos.ne']
      rw [hwx]
      ring
    rw [hrew, skew_quad_zero hM x, mul_zero]
  linarith

private lemma opt_skew_comp_slack {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsSkew M)
    {p : Fin n → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hmp : ∀ i, M.mulVec p i ≤ 0)
    {i : Fin n} (hpi : 0 < p i) : M.mulVec p i = 0 := by
  have hsum : ∑ k, p k * (-M.mulVec p k) = 0 := by
    have h0 := skew_quad_zero hM p
    have h1 : ∑ k, p k * (-M.mulVec p k) = -(∑ k, ∑ j, p k * M k j * p j) := by
      simp only [Matrix.mulVec, dotProduct, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h1, h0, neg_zero]
  have hterm : p i * (-M.mulVec p i) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (hp0 k) (by linarith [hmp k])).mp
      hsum i (Finset.mem_univ i)
  rcases mul_eq_zero.mp hterm with h | h
  · linarith
  · linarith

/- Section 3: Nondegenerate skew matrices (all even principal minors nonzero) -/

private def subMat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (T : Finset (Fin n)) :
    Matrix T T ℝ :=
  M.submatrix Subtype.val Subtype.val

private def Good {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ T : Finset (Fin n), Even T.card → (subMat M T).det ≠ 0

private lemma good_flip {n : ℕ} (k : Fin n) {A : Fin n → Fin n → ℝ} (hG : Good (skew A)) :
    Good (skew (flipMat k A)) := by
  intro T hT
  let D : Matrix T T ℝ := Matrix.diagonal fun i => signVec k i.val
  have hsub : subMat (skew (flipMat k A)) T = D * subMat (skew A) T * D := by
    ext i j
    simp only [subMat, Matrix.submatrix_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
      D, skew_flipMat]
    ring
  rw [hsub, Matrix.det_mul, Matrix.det_mul]
  have hDsq : D.det * D.det = 1 := by
    simp only [D, Matrix.det_diagonal, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => signVec_sq k i.val
  have heq : D.det * (subMat (skew A) T).det * D.det = (subMat (skew A) T).det := by
    calc D.det * (subMat (skew A) T).det * D.det
        = (D.det * D.det) * (subMat (skew A) T).det := by ring
      _ = (subMat (skew A) T).det := by rw [hDsq, one_mul]
  rw [heq]
  exact hG T hT

private lemma subMat_mulVec_zero_eq_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hG : Good M) {T : Finset (Fin n)} (hT : Even T.card)
    {v : Fin n → ℝ} (hsupp : ∀ i, i ∉ T → v i = 0)
    (hker : ∀ i ∈ T, M.mulVec v i = 0) : ∀ i, v i = 0 := by
  let vT : T → ℝ := fun i => v i.val
  have hmv : (subMat M T).mulVec vT = 0 := by
    ext ⟨i, hi⟩
    have h1 := hker i hi
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, subMat, Matrix.submatrix_apply, vT] at h1 ⊢
    rw [← h1]
    symm
    rw [← Finset.sum_subset (Finset.subset_univ T)]
    · exact (Finset.sum_coe_sort T (fun x => M i x * v x)).symm
    · intro j _ hj
      rw [hsupp j hj, mul_zero]
  have hunit : IsUnit (subMat M T) :=
    (Matrix.isUnit_iff_isUnit_det (subMat M T)).mpr (isUnit_iff_ne_zero.mpr (hG T hT))
  have hv0 : vT = 0 := Matrix.mulVec_injective_of_isUnit hunit (by rw [hmv, Matrix.mulVec_zero])
  intro i
  by_cases hi : i ∈ T
  · exact congrFun hv0 ⟨i, hi⟩
  · exact hsupp i hi

private lemma kernel_sub_unique_of_good {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hG : Good M) {S : Finset (Fin n)}
    {u v : Fin n → ℝ}
    (hu_supp : ∀ i, i ∉ S → u i = 0) (hv_supp : ∀ i, i ∉ S → v i = 0)
    (hu_ker : ∀ i ∈ S, M.mulVec u i = 0) (hv_ker : ∀ i ∈ S, M.mulVec v i = 0)
    (hu_ne : ∃ i, u i ≠ 0) :
    ∃ c : ℝ, ∀ i, v i = c * u i := by
  by_cases hEven : Even S.card
  · exfalso
    obtain ⟨i, hi⟩ := hu_ne
    exact hi (subMat_mulVec_zero_eq_zero hG hEven hu_supp hu_ker i)
  · have hOdd : Odd S.card := Nat.not_even_iff_odd.mp hEven
    obtain ⟨j₀, hj₀ne⟩ := hu_ne
    have hj₀S : j₀ ∈ S := by
      by_contra hnot
      exact hj₀ne (hu_supp j₀ hnot)
    let T : Finset (Fin n) := S.erase j₀
    have hTeven : Even T.card := by
      have hcard : T.card + 1 = S.card := Finset.card_erase_add_one hj₀S
      obtain ⟨m, hm⟩ := hOdd
      exact ⟨m, by omega⟩
    let c : ℝ := v j₀ / u j₀
    refine ⟨c, ?_⟩
    let w : Fin n → ℝ := fun i => v i - c * u i
    have hw_supp : ∀ i, i ∉ T → w i = 0 := by
      intro i hi
      by_cases hiS : i ∈ S
      · have hij : i = j₀ := by
          by_contra hne
          exact hi (Finset.mem_erase.mpr ⟨hne, hiS⟩)
        subst hij
        dsimp [w, c]
        field_simp [hj₀ne]
        ring
      · dsimp [w]
        rw [hv_supp i hiS, hu_supp i hiS]
        ring
    have hw_ker : ∀ i ∈ T, M.mulVec w i = 0 := by
      intro i hiT
      have hiS : i ∈ S := (Finset.mem_erase.mp hiT).2
      have hlin : M.mulVec w i = M.mulVec v i - c * M.mulVec u i := by
        simp only [Matrix.mulVec, dotProduct, w, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hlin, hv_ker i hiS, hu_ker i hiS]
      ring
    have hw0 := subMat_mulVec_zero_eq_zero hG hTeven hw_supp hw_ker
    intro i
    have := hw0 i
    dsimp [w] at this
    linarith

private lemma odd_support_of_opt {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsSkew M) (hG : Good M) {p : Fin n → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (hmp : ∀ i, M.mulVec p i ≤ 0) :
    Odd (Finset.univ.filter fun i => p i ≠ 0).card := by
  let S := Finset.univ.filter fun i => p i ≠ 0
  rw [← Nat.not_even_iff_odd]
  intro hEven
  have hsupp : ∀ i, i ∉ S → p i = 0 := by
    intro i hi
    by_contra hne
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
  have hker : ∀ i ∈ S, M.mulVec p i = 0 := by
    intro i hi
    have hne : p i ≠ 0 := (Finset.mem_filter.mp hi).2
    exact opt_skew_comp_slack hM hp0 hmp (lt_of_le_of_ne (hp0 i) hne.symm)
  have hpzero := subMat_mulVec_zero_eq_zero hG hEven hsupp hker
  simp only [hpzero, Finset.sum_const_zero] at hp1
  norm_num at hp1

private lemma good_flip_swaps_support {n : ℕ} (hn : 2 ≤ n) (k : Fin n)
    {A : Fin n → Fin n → ℝ} (hG : Good (skew A))
    {p q : Fin n → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (hmp : ∀ i, (skew A).mulVec p i ≤ 0)
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1) (hmq : ∀ i, (skew (flipMat k A)).mulVec q i ≤ 0) :
    p k ≠ 0 ↔ q k = 0 := by
  let M := skew A
  let M' := skew (flipMat k A)
  have hM : IsSkew M := isSkew_skew A
  have hM' : IsSkew M' := isSkew_skew (flipMat k A)
  let a : Fin n → ℝ := fun i => -M.mulVec p i
  let b : Fin n → ℝ := fun i => -M'.mulVec q i
  have ha0 : ∀ i, 0 ≤ a i := fun i => by dsimp [a]; linarith [hmp i]
  have hb0 : ∀ i, 0 ≤ b i := fun i => by dsimp [b]; linarith [hmq i]
  let qtilde : Fin n → ℝ := fun i => signVec k i * q i
  have hMqtilde : ∀ i, M.mulVec qtilde i = signVec k i * M'.mulVec q i := by
    intro i
    simp only [Matrix.mulVec, dotProduct, qtilde, M', M, skew_flipMat, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    calc skew A i j * (signVec k j * q j)
        = (signVec k i * signVec k i) * (skew A i j * (signVec k j * q j)) := by
          rw [signVec_sq, one_mul]
      _ = signVec k i * (signVec k i * signVec k j * skew A i j * q j) := by ring
  have hbilin : p k * b k + q k * a k =
      ∑ i ∈ Finset.univ.erase k, (p i * b i + q i * a i) := by
    have h1 := skew_bilinear_anti hM p qtilde
    have hlhs : ∑ i, p i * M.mulVec qtilde i =
        p k * b k - ∑ i ∈ Finset.univ.erase k, p i * b i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      have hk : p k * M.mulVec qtilde k = p k * b k := by
        rw [hMqtilde k]; simp [signVec, b]
      have hrest : ∑ i ∈ Finset.univ.erase k, p i * M.mulVec qtilde i =
          -(∑ i ∈ Finset.univ.erase k, p i * b i) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hik : i ≠ k := (Finset.mem_erase.mp hi).1
        rw [hMqtilde i]; simp [signVec, hik, b]
      rw [hk, hrest]; ring
    have hrhs : -(∑ i, qtilde i * M.mulVec p i) =
        -q k * a k + ∑ i ∈ Finset.univ.erase k, q i * a i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      have hk : qtilde k * M.mulVec p k = q k * a k := by
        simp [qtilde, signVec, a]
      have hrest : ∑ i ∈ Finset.univ.erase k, qtilde i * M.mulVec p i =
          -(∑ i ∈ Finset.univ.erase k, q i * a i) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hik : i ≠ k := (Finset.mem_erase.mp hi).1
        simp [qtilde, signVec, hik, a]
      rw [hk, hrest]; ring
    rw [hlhs, hrhs] at h1
    rw [Finset.sum_add_distrib]
    linarith
  have hnot_both_zero : ¬ (p k = 0 ∧ q k = 0) := by
    rintro ⟨hpk, hqk⟩
    have hsum0 : ∑ i ∈ Finset.univ.erase k, (p i * b i + q i * a i) = 0 := by
      rw [← hbilin, hpk, hqk]; ring
    have hzero_pair : ∀ i ≠ k, p i * b i = 0 ∧ q i * a i = 0 := by
      intro i hik
      have hterm : p i * b i + q i * a i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
          add_nonneg (mul_nonneg (hp0 j) (hb0 j)) (mul_nonneg (hq0 j) (ha0 j))).mp
          hsum0 i (Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩)
      have h1 := mul_nonneg (hp0 i) (hb0 i)
      have h2 := mul_nonneg (hq0 i) (ha0 i)
      exact ⟨by linarith, by linarith⟩
    let S := (Finset.univ.filter fun i => p i ≠ 0) ∪ (Finset.univ.filter fun i => q i ≠ 0)
    have hkNotS : k ∉ S := by
      simp [S, hpk, hqk]
    have hp_supp : ∀ i, i ∉ S → p i = 0 := by
      intro i hi; by_contra hne
      exact hi (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩))
    have hq_supp : ∀ i, i ∉ S → q i = 0 := by
      intro i hi; by_contra hne
      exact hi (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩))
    have hp_ker : ∀ i ∈ S, M.mulVec p i = 0 := by
      intro i hi
      have hik : i ≠ k := fun h => hkNotS (h ▸ hi)
      rcases Finset.mem_union.mp hi with hi1 | hi2
      · have hne : p i ≠ 0 := (Finset.mem_filter.mp hi1).2
        exact opt_skew_comp_slack hM hp0 hmp (lt_of_le_of_ne (hp0 i) hne.symm)
      · have hne : q i ≠ 0 := (Finset.mem_filter.mp hi2).2
        have hqa := (hzero_pair i hik).2
        have hai : a i = 0 := (mul_eq_zero.mp hqa).resolve_left hne
        dsimp [a] at hai; linarith
    have hq_ker : ∀ i ∈ S, M.mulVec q i = 0 := by
      intro i hi
      have hik : i ≠ k := fun h => hkNotS (h ▸ hi)
      have hMq_eq : M.mulVec q i = M'.mulVec q i := by
        simp only [Matrix.mulVec, dotProduct, M', M, skew_flipMat]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hjk : j = k
        · subst hjk; simp [hqk]
        · simp [signVec, hik, hjk]
      rw [hMq_eq]
      rcases Finset.mem_union.mp hi with hi1 | hi2
      · have hne : p i ≠ 0 := (Finset.mem_filter.mp hi1).2
        have hpb := (hzero_pair i hik).1
        have hbi : b i = 0 := (mul_eq_zero.mp hpb).resolve_left hne
        dsimp [b] at hbi; linarith
      · have hne : q i ≠ 0 := (Finset.mem_filter.mp hi2).2
        exact opt_skew_comp_slack hM' hq0 hmq (lt_of_le_of_ne (hq0 i) hne.symm)
    have hp_ne : ∃ i, p i ≠ 0 := by
      by_contra hall; push Not at hall
      simp only [hall, Finset.sum_const_zero] at hp1; norm_num at hp1
    obtain ⟨c, hc⟩ := kernel_sub_unique_of_good hG hp_supp hq_supp hp_ker hq_ker hp_ne
    have hc1 : c = 1 := by
      have : ∑ i, q i = c * ∑ i, p i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => hc i
      rw [hq1, hp1, mul_one] at this
      exact this.symm
    have hpq : ∀ i, q i = p i := fun i => by rw [hc i, hc1, one_mul]
    have hMpk_ge : 0 ≤ M.mulVec p k := by
      have hle := hmq k
      have heq : M'.mulVec q k = -M.mulVec p k := by
        simp only [Matrix.mulVec, dotProduct, M', M, skew_flipMat, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hjk : j = k
        · subst hjk; simp [hpk, hqk]
        · rw [hpq j]; simp [signVec, hjk]
      linarith
    have hMpk0 : M.mulVec p k = 0 := le_antisymm (hmp k) hMpk_ge
    let Sp := Finset.univ.filter fun i => p i ≠ 0
    have hSp_odd : Odd Sp.card := odd_support_of_opt hM hG hp0 hp1 hmp
    have hkNotSp : k ∉ Sp := by simp [Sp, hpk]
    let T := insert k Sp
    have hTeven : Even T.card := by
      rw [Finset.card_insert_of_notMem hkNotSp]
      obtain ⟨m, hm⟩ := hSp_odd
      exact ⟨m + 1, by omega⟩
    have hp_suppT : ∀ i, i ∉ T → p i = 0 := by
      intro i hi; by_contra hne
      exact hi (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩))
    have hp_kerT : ∀ i ∈ T, M.mulVec p i = 0 := by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hiSp
      · exact hMpk0
      · exact hp_ker i (Finset.mem_union_left _ hiSp)
    obtain ⟨i, hi⟩ := hp_ne
    exact hi (subMat_mulVec_zero_eq_zero hG hTeven hp_suppT hp_kerT i)
  have hnot_both_pos : ¬ (p k ≠ 0 ∧ q k ≠ 0) := by
    rintro ⟨hpk, hqk⟩
    have hpk_pos : 0 < p k := lt_of_le_of_ne (hp0 k) hpk.symm
    have hqk_pos : 0 < q k := lt_of_le_of_ne (hq0 k) hqk.symm
    have hak : a k = 0 := by
      dsimp [a]; rw [opt_skew_comp_slack hM hp0 hmp hpk_pos, neg_zero]
    have hbk : b k = 0 := by
      dsimp [b]; rw [opt_skew_comp_slack hM' hq0 hmq hqk_pos, neg_zero]
    have hsum0 : ∑ i ∈ Finset.univ.erase k, (p i * b i + q i * a i) = 0 := by
      rw [← hbilin, hak, hbk]; ring
    have hzero_pair : ∀ i ≠ k, p i * b i = 0 ∧ q i * a i = 0 := by
      intro i hik
      have hterm : p i * b i + q i * a i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
          add_nonneg (mul_nonneg (hp0 j) (hb0 j)) (mul_nonneg (hq0 j) (ha0 j))).mp
          hsum0 i (Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩)
      have h1 := mul_nonneg (hp0 i) (hb0 i)
      have h2 := mul_nonneg (hq0 i) (ha0 i)
      exact ⟨by linarith, by linarith⟩
    let r : Fin n → ℝ := fun i => q k * p i + p k * qtilde i
    have hrk : r k = 0 := by simp [r, qtilde, signVec]; ring
    have hr_other : ∀ i ≠ k, r i = q k * p i + p k * q i := by
      intro i hik; simp [r, qtilde, signVec, hik]
    have hr0 : ∀ i, 0 ≤ r i := by
      intro i
      by_cases hik : i = k
      · subst hik; rw [hrk]
      · rw [hr_other i hik]
        exact add_nonneg (mul_nonneg hqk_pos.le (hp0 i)) (mul_nonneg hpk_pos.le (hq0 i))
    have hMr : ∀ i, M.mulVec r i = q k * M.mulVec p i + p k * M.mulVec qtilde i := by
      intro i
      simp only [Matrix.mulVec, dotProduct, r, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun j _ => by ring
    have hMrk : M.mulVec r k = 0 := by
      rw [hMr k, hMqtilde k]
      have h1 : M.mulVec p k = 0 := by dsimp [a] at hak; linarith
      have h2 : M'.mulVec q k = 0 := by dsimp [b] at hbk; linarith
      rw [h1, h2]; ring
    by_cases hr_all0 : ∀ i, r i = 0
    · have hp_rest : ∀ i ≠ k, p i = 0 := by
        intro i hik
        have hri := hr_all0 i
        rw [hr_other i hik] at hri
        have h1 := mul_nonneg hqk_pos.le (hp0 i)
        have h2 := mul_nonneg hpk_pos.le (hq0 i)
        have hqp0 : q k * p i = 0 := by linarith
        exact (mul_eq_zero.mp hqp0).resolve_left hqk
      have hq_rest : ∀ i ≠ k, q i = 0 := by
        intro i hik
        have hri := hr_all0 i
        rw [hr_other i hik] at hri
        have h1 := mul_nonneg hqk_pos.le (hp0 i)
        have h2 := mul_nonneg hpk_pos.le (hq0 i)
        have hpq0 : p k * q i = 0 := by linarith
        exact (mul_eq_zero.mp hpq0).resolve_left hpk
      have hpk1 : p k = 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hp1
        have hrest0 : ∑ i ∈ Finset.univ.erase k, p i = 0 :=
          Finset.sum_eq_zero fun i hi => hp_rest i (Finset.mem_erase.mp hi).1
        linarith
      have hqk1 : q k = 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hq1
        have hrest0 : ∑ i ∈ Finset.univ.erase k, q i = 0 :=
          Finset.sum_eq_zero fun i hi => hq_rest i (Finset.mem_erase.mp hi).1
        linarith
      have hex_j : ∃ j : Fin n, j ≠ k := by
        have hcard : 1 < (Finset.univ : Finset (Fin n)).card := by simp; omega
        obtain ⟨j, _, hjne⟩ := Finset.exists_mem_ne hcard k
        exact ⟨j, hjne⟩
      obtain ⟨j, hjk⟩ := hex_j
      have hMjk_le : M j k ≤ 0 := by
        have h := hmp j
        rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at h
        have hrest0 : ∑ i ∈ Finset.univ.erase k, M j i * p i = 0 :=
          Finset.sum_eq_zero fun i hi => by rw [hp_rest i (Finset.mem_erase.mp hi).1, mul_zero]
        rw [hrest0, add_zero, hpk1, mul_one] at h
        exact h
      have hMjk_ge : 0 ≤ M j k := by
        have h := hmq j
        rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at h
        have hrest0 : ∑ i ∈ Finset.univ.erase k, M' j i * q i = 0 :=
          Finset.sum_eq_zero fun i hi => by rw [hq_rest i (Finset.mem_erase.mp hi).1, mul_zero]
        rw [hrest0, add_zero, hqk1, mul_one] at h
        have hm'jk : M' j k = -M j k := by simp [M', M, skew_flipMat, signVec, hjk]
        linarith
      have hMjk0 : M j k = 0 := le_antisymm hMjk_le hMjk_ge
      let T : Finset (Fin n) := {k, j}
      have hTeven : Even T.card := by
        have : T.card = 2 := Finset.card_pair hjk.symm
        exact ⟨1, by omega⟩
      have hek_supp : ∀ i, i ∉ T → (Pi.single k (1 : ℝ) : Fin n → ℝ) i = 0 := by
        intro i hi
        have hik : i ≠ k := fun h => hi (h ▸ Finset.mem_insert_self k {j})
        simp [Pi.single_eq_of_ne hik]
      have hek_ker : ∀ i ∈ T, M.mulVec (Pi.single k 1) i = 0 := by
        intro i hi
        have hmv : M.mulVec (Pi.single k 1) i = M i k := by
          simp [Matrix.mulVec, dotProduct, Pi.single_apply]
        rw [hmv]
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · exact skew_diag A i
        · rw [Finset.mem_singleton.mp hi']; exact hMjk0
      have h0 := subMat_mulVec_zero_eq_zero hG hTeven hek_supp hek_ker k
      simp at h0
    · push Not at hr_all0
      obtain ⟨i₀, hi₀⟩ := hr_all0
      let Sr := Finset.univ.filter fun i => r i ≠ 0
      have hkNotSr : k ∉ Sr := by simp [Sr, hrk]
      have hr_supp : ∀ i, i ∉ Sr → r i = 0 := by
        intro i hi; by_contra hne
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
      have hr_ker : ∀ i ∈ Sr, M.mulVec r i = 0 := by
        intro i hi
        have hik : i ≠ k := fun h => hkNotSr (h ▸ hi)
        have hne : r i ≠ 0 := (Finset.mem_filter.mp hi).2
        have hri_pos : 0 < r i := lt_of_le_of_ne (hr0 i) hne.symm
        rw [hr_other i hik] at hri_pos
        have ha_and_b : a i = 0 ∧ b i = 0 := by
          by_cases hpi : p i = 0
          · have hqi_ne : q i ≠ 0 := by
              intro hqi; rw [hpi, hqi] at hri_pos; linarith
            have hbi : b i = 0 := by
              dsimp [b]; rw [opt_skew_comp_slack hM' hq0 hmq (lt_of_le_of_ne (hq0 i) hqi_ne.symm), neg_zero]
            have hai : a i = 0 := (mul_eq_zero.mp (hzero_pair i hik).2).resolve_left hqi_ne
            exact ⟨hai, hbi⟩
          · have hai : a i = 0 := by
              dsimp [a]; rw [opt_skew_comp_slack hM hp0 hmp (lt_of_le_of_ne (hp0 i) (Ne.symm hpi)), neg_zero]
            have hbi : b i = 0 := (mul_eq_zero.mp (hzero_pair i hik).1).resolve_left hpi
            exact ⟨hai, hbi⟩
        rw [hMr i, hMqtilde i]
        have h1 : M.mulVec p i = 0 := by dsimp [a] at ha_and_b; linarith [ha_and_b.1]
        have h2 : M'.mulVec q i = 0 := by dsimp [b] at ha_and_b; linarith [ha_and_b.2]
        rw [h1, h2]; ring
      have hSr_odd : Odd Sr.card := by
        rw [← Nat.not_even_iff_odd]
        intro hEven
        exact hi₀ (subMat_mulVec_zero_eq_zero hG hEven hr_supp hr_ker i₀)
      let T := insert k Sr
      have hTeven : Even T.card := by
        rw [Finset.card_insert_of_notMem hkNotSr]
        obtain ⟨m, hm⟩ := hSr_odd
        exact ⟨m + 1, by omega⟩
      have hr_suppT : ∀ i, i ∉ T → r i = 0 := fun i hi =>
        hr_supp i fun h => hi (Finset.mem_insert_of_mem h)
      have hr_kerT : ∀ i ∈ T, M.mulVec r i = 0 := by
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hiSr
        · exact hMrk
        · exact hr_ker i hiSr
      exact hi₀ (subMat_mulVec_zero_eq_zero hG hTeven hr_suppT hr_kerT i₀)
  constructor
  · intro hpk; by_contra hqk; exact hnot_both_pos ⟨hpk, hqk⟩
  · intro hqk; by_contra hpk; exact hnot_both_zero ⟨hpk, hqk⟩

/- Section 4: Polynomial witness that det(skew(A)_T) != 0 for even T -/

private lemma exists_skew_subMat_det_ne_zero {n : ℕ} (T : Finset (Fin n)) (hT : Even T.card) :
    ∃ A : Fin n → Fin n → ℝ, (subMat (skew A) T).det ≠ 0 := by
  obtain ⟨d, hd⟩ := hT
  have hcard : Fintype.card T = Fintype.card (Fin d × Fin 2) := by
    rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    omega
  let eT : T ≃ Fin d × Fin 2 := Fintype.equivOfCardEq hcard
  let flip2 : Fin 2 → Fin 2 := fun b => if b = 0 then 1 else 0
  have hflip2_invol : Function.Involutive flip2 := fun b => by fin_cases b <;> decide
  have hflip2_ne : ∀ b, flip2 b ≠ b := fun b => by fin_cases b <;> decide
  let τ : T → T := fun x => eT.symm ((eT x).1, flip2 (eT x).2)
  have hτ_invol : Function.Involutive τ := fun x => by
    dsimp [τ]
    rw [Equiv.apply_symm_apply]
    dsimp only
    rw [hflip2_invol (eT x).2, Prod.mk.eta, Equiv.symm_apply_apply]
  have hτ_ne : ∀ x : T, τ x ≠ x := fun x h => by
    have := congrArg (fun z => (eT z).2) h
    dsimp [τ] at this
    simp only [Equiv.apply_symm_apply] at this
    exact hflip2_ne (eT x).2 this
  let A : Fin n → Fin n → ℝ := fun u v =>
    if ∃ x : T, x.val = u ∧ (τ x).val = v then 1 else 0
  refine ⟨A, ?_⟩
  let N : Matrix T T ℝ := subMat (skew A) T
  have hN_off : ∀ x y : T, y ≠ τ x → N x y = 0 := by
    intro x y hne
    have hnot1 : ¬ ∃ z : T, z.val = x.val ∧ (τ z).val = y.val := by
      rintro ⟨z, hz1, hz2⟩
      have hzx : z = x := Subtype.ext hz1
      subst hzx
      exact hne (Subtype.ext hz2.symm)
    have hnot2 : ¬ ∃ z : T, z.val = y.val ∧ (τ z).val = x.val := by
      rintro ⟨z, hz1, hz2⟩
      have hzy : z = y := Subtype.ext hz1
      have hτyx : τ y = x := Subtype.ext (by rw [← hzy]; exact hz2)
      exact hne (by rw [← hτyx, hτ_invol])
    have hA1 : A x.val y.val = 0 := if_neg hnot1
    have hA2 : A y.val x.val = 0 := if_neg hnot2
    dsimp [N, subMat, skew]
    split_ifs <;> simp [hA1, hA2]
  have hN_pair : ∀ x : T, N x (τ x) * N (τ x) x = -1 := by
    intro x
    have hne : x.val ≠ (τ x).val := fun h => hτ_ne x (Subtype.ext h.symm)
    have hA1 : A x.val (τ x).val = 1 := if_pos ⟨x, rfl, rfl⟩
    have hA2 : A (τ x).val x.val = 1 := if_pos ⟨τ x, rfl, by rw [hτ_invol]⟩
    dsimp [N, subMat, skew]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hnot : ¬ (τ x).val < x.val := not_lt.mpr hlt.le
      simp [hlt, hnot, hA1]
    · have hnot : ¬ x.val < (τ x).val := not_lt.mpr hgt.le
      simp [hgt, hnot, hA2]
  have hNN : N * N = -(1 : Matrix T T ℝ) := by
    ext x z
    simp only [Matrix.mul_apply, Matrix.neg_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (τ x)]
    · by_cases hxz : x = z
      · subst hxz; simp [hN_pair x]
      · have hne : z ≠ τ (τ x) := by rw [hτ_invol]; exact Ne.symm hxz
        rw [hN_off (τ x) z hne, mul_zero]
        simp [hxz]
    · intro y _ hy
      rw [hN_off x y hy, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hdet_sq : N.det * N.det = 1 := by
    rw [← Matrix.det_mul, hNN, Matrix.det_neg, Matrix.det_one, mul_one, Fintype.card_coe]
    have : T.card = 2 * d := by omega
    rw [this, pow_mul]
    norm_num
  intro h0
  rw [h0, zero_mul] at hdet_sq
  norm_num at hdet_sq

/- Section 5: Measure theory on Uniform[-1, 1] and polynomial zero sets -/

private noncomputable abbrev ν : Measure ℝ :=
  ProbabilityTheory.cond (volume : Measure ℝ) (Set.Icc (-1) 1)

private noncomputable abbrev μ (n : ℕ) : Measure (Fin n → Fin n → ℝ) :=
  Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n => ν

private lemma vol_Icc_neg_one_one : (volume : Measure ℝ) (Set.Icc (-1 : ℝ) 1) = 2 := by
  rw [Real.volume_Icc]
  norm_num

private lemma instIsProbabilityMeasure_nu : IsProbabilityMeasure ν := by
  constructor
  rw [ProbabilityTheory.cond_apply measurableSet_Icc, Set.inter_univ, vol_Icc_neg_one_one]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma nu_singleton (c : ℝ) : ν {c} = 0 := by
  rw [ProbabilityTheory.cond_apply measurableSet_Icc]
  have h0 : (volume : Measure ℝ) (Set.Icc (-1 : ℝ) 1 ∩ {c}) = 0 :=
    measure_mono_null Set.inter_subset_right Real.volume_singleton
  rw [h0, mul_zero]

private lemma nu_finite {s : Set ℝ} (hs : s.Finite) : ν s = 0 := by
  have h : s = ⋃ c ∈ s, ({c} : Set ℝ) := by ext x; simp
  rw [h]
  exact (measure_biUnion_null_iff hs.countable).mpr fun c _ => nu_singleton c

private lemma measurePreserving_neg_nu : MeasurePreserving Neg.neg ν ν := by
  refine ⟨measurable_neg, ?_⟩
  ext s hs
  rw [Measure.map_apply measurable_neg hs,
    ProbabilityTheory.cond_apply measurableSet_Icc,
    ProbabilityTheory.cond_apply measurableSet_Icc]
  congr 1
  have hpre : Set.Icc (-1 : ℝ) 1 ∩ Neg.neg ⁻¹' s = Neg.neg ⁻¹' (Set.Icc (-1 : ℝ) 1 ∩ s) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc]
    constructor <;> intro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h3⟩
  rw [hpre]
  exact (Measure.measurePreserving_neg (volume : Measure ℝ)).measure_preimage
    (measurableSet_Icc.inter hs).nullMeasurableSet

private lemma measurePreserving_sign_mul_nu (b : Bool) :
    MeasurePreserving (fun x : ℝ => (if b then (-1 : ℝ) else 1) * x) ν ν := by
  cases b with
  | false =>
    have heq : (fun x : ℝ => (if false then (-1 : ℝ) else 1) * x) = id := by ext x; simp
    rw [heq]
    exact MeasurePreserving.id ν
  | true =>
    have heq : (fun x : ℝ => (if true then (-1 : ℝ) else 1) * x) = Neg.neg := by ext x; simp
    rw [heq]
    exact measurePreserving_neg_nu

private lemma measurePreserving_pi_map {ι : Type*} [Fintype ι] {α : ι → Type*}
    [(i : ι) → MeasurableSpace (α i)]
    (m : (i : ι) → Measure (α i)) [∀ i, IsProbabilityMeasure (m i)]
    (f : (i : ι) → α i → α i) (hf : ∀ i, MeasurePreserving (f i) (m i) (m i)) :
    MeasurePreserving (fun x i => f i (x i)) (Measure.pi m) (Measure.pi m) := by
  have hmeas : Measurable (fun (x : (i : ι) → α i) (i : ι) => f i (x i)) :=
    measurable_pi_lambda _ fun i => (hf i).measurable.comp (measurable_pi_apply i)
  refine ⟨hmeas, ?_⟩
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun (x : (i : ι) → α i) (i : ι) => f i (x i)) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i => f i ⁻¹' s i) := by
    ext x; simp
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ => (hf i).measure_preimage (hs i).nullMeasurableSet

private lemma measurePreserving_flipMat {n : ℕ} (k : Fin n) :
    MeasurePreserving (flipMat k) (μ n) (μ n) := by
  have : IsProbabilityMeasure ν := instIsProbabilityMeasure_nu
  have hrow : ∀ i : Fin n,
      MeasurePreserving (fun (row : Fin n → ℝ) (j : Fin n) =>
        signVec k i * signVec k j * row j)
        (Measure.pi fun _ : Fin n => ν) (Measure.pi fun _ : Fin n => ν) := by
    intro i
    apply measurePreserving_pi_map (fun _ => ν) (fun j x => signVec k i * signVec k j * x)
    intro j
    have heq : (fun x : ℝ => signVec k i * signVec k j * x) =
        (fun x : ℝ => (if (decide (i = k) != decide (j = k)) then (-1 : ℝ) else 1) * x) := by
      ext x
      by_cases hi : i = k <;> by_cases hj : j = k <;> simp [signVec, hi, hj]
    rw [heq]
    exact measurePreserving_sign_mul_nu _
  exact measurePreserving_pi_map (fun _ : Fin n => Measure.pi fun _ : Fin n => ν)
    (fun i row j => signVec k i * signVec k j * row j) hrow

private lemma measurePreserving_unflatten (n : ℕ) :
    MeasurePreserving
      (fun (A : Fin n → Fin n → ℝ) (idx : Fin (n * n)) =>
        A (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2)
      (μ n) (Measure.pi fun _ : Fin (n * n) => ν) := by
  have : IsProbabilityMeasure ν := instIsProbabilityMeasure_nu
  let u : (Fin n → Fin n → ℝ) → (Fin (n * n) → ℝ) :=
    fun A idx => A (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
  have hmeas : Measurable u :=
    measurable_pi_lambda _ fun idx =>
      (measurable_pi_apply _).comp (measurable_pi_apply _)
  refine ⟨hmeas, ?_⟩
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : u ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i : Fin n => Set.univ.pi fun j : Fin n => s (finProdFinEquiv (i, j))) := by
    ext A
    simp only [Set.mem_preimage, Set.mem_univ_pi, u]
    constructor
    · intro h i j
      have := h (finProdFinEquiv (i, j))
      simpa only [Equiv.symm_apply_apply] using this
    · intro h idx
      have := h (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
      have hidx : finProdFinEquiv ((finProdFinEquiv.symm idx).1, (finProdFinEquiv.symm idx).2) = idx :=
        finProdFinEquiv.apply_symm_apply idx
      rwa [hidx] at this
  rw [hpre, Measure.pi_pi]
  have hinner : ∀ i : Fin n,
      (Measure.pi fun _ : Fin n => ν)
        (Set.univ.pi fun j : Fin n => s (finProdFinEquiv (i, j))) =
      ∏ j : Fin n, ν (s (finProdFinEquiv (i, j))) := fun i => Measure.pi_pi _ _
  simp only [hinner]
  rw [← Fintype.prod_prod_type']
  exact Fintype.prod_equiv finProdFinEquiv _ _ fun _ => rfl

private lemma mvPolynomial_eval_continuous {m : ℕ} (P : MvPolynomial (Fin m) ℝ) :
    Continuous (fun x : Fin m → ℝ => MvPolynomial.eval x P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using continuous_const
  | add p q ihp ihq =>
    have heq : (fun x : Fin m → ℝ => MvPolynomial.eval x (p + q)) =
        fun x => MvPolynomial.eval x p + MvPolynomial.eval x q := funext fun x => map_add _ _ _
    rw [heq]
    exact ihp.add ihq
  | mul_X p i ihp =>
    have heq : (fun x : Fin m → ℝ => MvPolynomial.eval x (p * MvPolynomial.X i)) =
        fun x => MvPolynomial.eval x p * x i := funext fun x => by simp
    rw [heq]
    exact ihp.mul (continuous_apply i)

private lemma pi_mvPolynomial_zero_set_eq_zero :
    ∀ (m : ℕ) (P : MvPolynomial (Fin m) ℝ), P ≠ 0 →
      (Measure.pi fun _ : Fin m => ν) {x : Fin m → ℝ | MvPolynomial.eval x P = 0} = 0 := by
  have : IsProbabilityMeasure ν := instIsProbabilityMeasure_nu
  intro m
  induction m with
  | zero =>
    intro P hP
    have hPC_all : ∀ Q : MvPolynomial (Fin 0) ℝ, Q = MvPolynomial.C (MvPolynomial.constantCoeff Q) := by
      intro Q
      induction Q using MvPolynomial.induction_on with
      | C c => simp
      | add p q ihp ihq =>
        rw [map_add, map_add]
        conv_lhs => rw [ihp, ihq]
      | mul_X p i _ => exact Fin.elim0 i
    have hPC : P = MvPolynomial.C (MvPolynomial.constantCoeff P) := hPC_all P
    have hc : MvPolynomial.constantCoeff P ≠ 0 := by
      intro h0
      apply hP
      rw [hPC, h0, map_zero]
    have hempty : {x : Fin 0 → ℝ | MvPolynomial.eval x P = 0} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rw [hPC, MvPolynomial.eval_C]
      exact hc
    rw [hempty, measure_empty]
  | succ m ih =>
    intro P hP
    let Q : Polynomial (MvPolynomial (Fin m) ℝ) := MvPolynomial.finSuccEquiv ℝ m P
    have hQ : Q ≠ 0 := by
      intro h0
      exact hP ((MvPolynomial.finSuccEquiv ℝ m).injective (by simpa [Q] using h0))
    have hlc : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
    let Z : Set (Fin (m + 1) → ℝ) := {x | MvPolynomial.eval x P = 0}
    have hZ_meas : MeasurableSet Z :=
      (isClosed_singleton.preimage (mvPolynomial_eval_continuous P)).measurableSet
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    have hmp := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => ν) 0
    have hZ_eq : (Measure.pi fun _ : Fin (m + 1) => ν) Z =
        (ν.prod (Measure.pi fun _ : Fin m => ν)) (e.symm ⁻¹' Z) := by
      have hpre : e ⁻¹' (e.symm ⁻¹' Z) = Z := by ext x; simp
      rw [← hmp.measure_preimage (hZ_meas.preimage e.symm.measurable).nullMeasurableSet, hpre]
    rw [hZ_eq, Measure.prod_apply_symm (hZ_meas.preimage e.symm.measurable)]
    let Bad : Set (Fin m → ℝ) := {s | MvPolynomial.eval s Q.leadingCoeff = 0}
    have hBad0 : (Measure.pi fun _ : Fin m => ν) Bad = 0 := ih Q.leadingCoeff hlc
    have hae : ∀ᵐ s ∂(Measure.pi fun _ : Fin m => ν),
        ν ((fun y : ℝ => (y, s)) ⁻¹' (e.symm ⁻¹' Z)) = 0 := by
      filter_upwards [compl_mem_ae_iff.mpr hBad0] with s hs
      have hne_lc : MvPolynomial.eval s Q.leadingCoeff ≠ 0 := hs
      let qs : Polynomial ℝ := Q.map (MvPolynomial.eval s)
      have hqs_ne : qs ≠ 0 := by
        intro h0
        have hcoeff := congrArg (fun r : Polynomial ℝ => r.coeff Q.natDegree) h0
        simp only [qs, Polynomial.coeff_map, Polynomial.coeff_zero,
          Polynomial.coeff_natDegree] at hcoeff
        exact hne_lc hcoeff
      have hset_eq : (fun y : ℝ => (y, s)) ⁻¹' (e.symm ⁻¹' Z) = {y : ℝ | qs.IsRoot y} := by
        ext y
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Z, Polynomial.IsRoot.def, qs]
        have he_symm : e.symm (y, s) = Fin.cons y s := by
          ext i
          cases i using Fin.cases with
          | zero => simp [e]
          | succ j => simp [e]
        rw [he_symm, MvPolynomial.eval_eq_eval_mv_eval']
      rw [hset_eq]
      exact nu_finite (Polynomial.finite_setOfPred_isRoot hqs_ne)
    rw [lintegral_congr_ae hae, lintegral_zero]

private lemma ae_good_skew {n : ℕ} :
    (μ n) {A : Fin n → Fin n → ℝ | Good (skew A)}ᶜ = 0 := by
  have hcompl : {A : Fin n → Fin n → ℝ | Good (skew A)}ᶜ =
      ⋃ T ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun T => Even T.card),
        {A : Fin n → Fin n → ℝ | (subMat (skew A) T).det = 0} := by
    ext A
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Good, not_forall, not_not,
      Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hcompl]
  refine (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun T hT => ?_
  have hTeven : Even T.card := (Finset.mem_filter.mp hT).2
  let Pmat : Matrix T T (MvPolynomial (Fin (n * n)) ℝ) := fun i j =>
    if i.val < j.val then MvPolynomial.X (finProdFinEquiv (i.val, j.val))
    else if j.val < i.val then -MvPolynomial.X (finProdFinEquiv (j.val, i.val))
    else 0
  let P : MvPolynomial (Fin (n * n)) ℝ := Pmat.det
  let u : (Fin n → Fin n → ℝ) → (Fin (n * n) → ℝ) :=
    fun A idx => A (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
  have heval : ∀ A : Fin n → Fin n → ℝ, MvPolynomial.eval (u A) P = (subMat (skew A) T).det := by
    intro A
    dsimp [P]
    rw [RingHom.map_det]
    congr 1
    ext i j
    change MvPolynomial.eval (u A) (Pmat i j) = skew A i.val j.val
    dsimp only [Pmat, skew]
    by_cases h1 : i.val < j.val
    · rw [if_pos h1, if_pos h1, MvPolynomial.eval_X]
      dsimp only [u]
      rw [Equiv.symm_apply_apply]
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : j.val < i.val
      · rw [if_pos h2, if_pos h2, map_neg, MvPolynomial.eval_X]
        dsimp only [u]
        rw [Equiv.symm_apply_apply]
      · rw [if_neg h2, if_neg h2, map_zero]
  have hP_ne : P ≠ 0 := by
    obtain ⟨A₀, hA₀⟩ := exists_skew_subMat_det_ne_zero T hTeven
    intro h0
    have := heval A₀
    rw [h0, map_zero] at this
    exact hA₀ this.symm
  have hpre : {A : Fin n → Fin n → ℝ | (subMat (skew A) T).det = 0} =
      u ⁻¹' {x : Fin (n * n) → ℝ | MvPolynomial.eval x P = 0} := by
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, heval]
  rw [hpre]
  have hZ_meas : MeasurableSet {x : Fin (n * n) → ℝ | MvPolynomial.eval x P = 0} :=
    (isClosed_singleton.preimage (mvPolynomial_eval_continuous P)).measurableSet
  rw [(measurePreserving_unflatten n).measure_preimage hZ_meas.nullMeasurableSet]
  exact pi_mvPolynomial_zero_set_eq_zero (n * n) P hP_ne

/- Section 6: Continuous adjugate kernel vector and measurability on U -/

private noncomputable def adjKernelVec {n : ℕ} (S : Finset (Fin n)) (hS : S.Nonempty)
    (A : Fin n → Fin n → ℝ) : Fin n → ℝ :=
  let j₀ := S.min' hS
  let S' := S.erase j₀
  let M := skew A
  let M' := subMat M S'
  let c : S' → ℝ := fun i => -M i.val j₀
  let u : S' → ℝ := M'.adjugate.mulVec c
  fun j => if j = j₀ then M'.det else if hj : j ∈ S' then u ⟨j, hj⟩ else 0

private lemma continuous_adjKernelVec {n : ℕ} (S : Finset (Fin n)) (hS : S.Nonempty) :
    Continuous (adjKernelVec S hS) := by
  let j₀ := S.min' hS
  let S' := S.erase j₀
  have hM'_cont : Continuous (fun A : Fin n → Fin n → ℝ => subMat (skew A) S') :=
    continuous_matrix fun i j => continuous_skew_entry i.val j.val
  have hdet_cont : Continuous (fun A : Fin n → Fin n → ℝ => (subMat (skew A) S').det) :=
    hM'_cont.matrix_det
  have hadj_entry : ∀ i j : S', Continuous (fun A : Fin n → Fin n → ℝ =>
      (subMat (skew A) S').adjugate i j) := by
    intro i j
    have h : (fun A : Fin n → Fin n → ℝ => (subMat (skew A) S').adjugate i j) =
        fun A => ((subMat (skew A) S').updateRow j (Pi.single i 1)).det := by
      ext A; exact Matrix.adjugate_apply _ i j
    rw [h]
    refine Continuous.matrix_det (continuous_matrix fun a b => ?_)
    by_cases haj : a = j
    · subst haj; simp only [Matrix.updateRow_self]; exact continuous_const
    · simp only [Matrix.updateRow_ne haj]
      exact continuous_skew_entry a.val b.val
  rw [continuous_pi_iff]
  intro j
  by_cases hj0 : j = j₀
  · have hfun : (fun A => adjKernelVec S hS A j) = fun A => (subMat (skew A) S').det := by
      ext A; dsimp only [adjKernelVec]; rw [if_pos hj0]
    rw [hfun]
    exact hdet_cont
  · by_cases hjS' : j ∈ S'
    · have hfun : (fun A => adjKernelVec S hS A j) =
          fun A => ∑ i : S', (subMat (skew A) S').adjugate ⟨j, hjS'⟩ i * (-skew A i.val j₀) := by
        ext A; dsimp only [adjKernelVec]; rw [if_neg hj0, dif_pos hjS']; rfl
      rw [hfun]
      exact continuous_finsetSum Finset.univ fun i _ =>
        (hadj_entry ⟨j, hjS'⟩ i).mul (continuous_skew_entry i.val j₀).neg
    · have hfun : (fun A => adjKernelVec S hS A j) = fun _ => 0 := by
        ext A; dsimp only [adjKernelVec]; rw [if_neg hj0, dif_neg hjS']
      rw [hfun]
      exact continuous_const

private lemma adjKernelVec_props {n : ℕ} (S : Finset (Fin n)) (hOdd : Odd S.card)
    {A : Fin n → Fin n → ℝ} (hG : Good (skew A)) :
    let hS : S.Nonempty := Finset.card_pos.mp (by obtain ⟨m, hm⟩ := hOdd; omega)
    let v := adjKernelVec S hS A
    (∃ i, v i ≠ 0) ∧ (∀ i, i ∉ S → v i = 0) ∧ (∀ i ∈ S, (skew A).mulVec v i = 0) := by
  have hS : S.Nonempty := Finset.card_pos.mp (by obtain ⟨m, hm⟩ := hOdd; omega)
  dsimp only
  let j₀ := S.min' hS
  have hj₀S : j₀ ∈ S := Finset.min'_mem S hS
  let S' := S.erase j₀
  have hS'_even : Even S'.card := by
    have hcard : S'.card + 1 = S.card := Finset.card_erase_add_one hj₀S
    obtain ⟨m, hm⟩ := hOdd
    exact ⟨m, by omega⟩
  let M := skew A
  let M' := subMat M S'
  have hdet_ne : M'.det ≠ 0 := hG S' hS'_even
  let c : S' → ℝ := fun i => -M i.val j₀
  let u : S' → ℝ := M'.adjugate.mulVec c
  let v := adjKernelVec S hS A
  have hv_j0 : v j₀ = M'.det := by
    dsimp only [v, adjKernelVec]
    rw [if_pos rfl]
  have hv_S' : ∀ (i : Fin n) (hi : i ∈ S'), v i = u ⟨i, hi⟩ := by
    intro i hi
    have hne : i ≠ j₀ := (Finset.mem_erase.mp hi).1
    dsimp only [v, adjKernelVec]
    rw [if_neg hne, dif_pos hi]
  have hv_out : ∀ i, i ∉ S → v i = 0 := by
    intro i hi
    have hne : i ≠ j₀ := fun h => hi (h ▸ hj₀S)
    have hnot : i ∉ S' := fun h => hi (Finset.mem_erase.mp h).2
    dsimp only [v, adjKernelVec]
    rw [if_neg hne, dif_neg hnot]
  have hv_ker_S' : ∀ i ∈ S', M.mulVec v i = 0 := by
    intro i hi
    have hsum : M.mulVec v i = M i j₀ * v j₀ + ∑ j ∈ S', M i j * v j := by
      rw [Matrix.mulVec, dotProduct]
      rw [← Finset.sum_subset (Finset.subset_univ S) (fun j _ hj => by rw [hv_out j hj, mul_zero])]
      rw [← Finset.add_sum_erase _ _ hj₀S]
    rw [hsum, hv_j0]
    have hsum2 : ∑ j ∈ S', M i j * v j = M'.mulVec u ⟨i, hi⟩ := by
      rw [Matrix.mulVec, dotProduct, ← Finset.sum_coe_sort S']
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hv_S' j.val j.property]
      rfl
    rw [hsum2]
    have hmul : M'.mulVec u = M'.det • c := by
      dsimp [u]
      rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [hmul, Pi.smul_apply, smul_eq_mul]
    dsimp [c]
    ring
  have hv_ker_j0 : M.mulVec v j₀ = 0 := by
    have hq := skew_quad_zero (isSkew_skew A) v
    have hq2 : ∑ i, v i * M.mulVec v i = 0 := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      have : ∀ i j, v i * (M i j * v j) = v i * M i j * v j := fun _ _ => by ring
      simp_rw [this]
      exact hq
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by rw [hv_out i hi, zero_mul])] at hq2
    rw [← Finset.add_sum_erase _ _ hj₀S] at hq2
    have hrest : ∑ i ∈ S', v i * M.mulVec v i = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hv_ker_S' i hi, mul_zero]
    rw [hrest, add_zero, hv_j0] at hq2
    exact (mul_eq_zero.mp hq2).resolve_left hdet_ne
  refine ⟨⟨j₀, by change v j₀ ≠ 0; rw [hv_j0]; exact hdet_ne⟩, hv_out, ?_⟩
  intro i hi
  by_cases hij : i = j₀
  · subst hij; exact hv_ker_j0
  · exact hv_ker_S' i (Finset.mem_erase.mpr ⟨hij, hi⟩)

private lemma measurableSet_support_on_good {n : ℕ} (hn : 1 ≤ n)
    (opt : (Fin n → Fin n → ℝ) → Fin n → ℝ)
    (hopt : ∀ M : Fin n → Fin n → ℝ,
      (∀ i, 0 ≤ opt M i) ∧ ∑ i, opt M i = 1 ∧
      ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 →
        ∃ y : Fin n → ℝ, (∀ j, 0 ≤ y j) ∧ ∑ j, y j = 1 ∧
          ∀ y' : Fin n → ℝ, (∀ j, 0 ≤ y' j) → ∑ j, y' j = 1 →
            ∑ i, ∑ j, x i * M i j * y j ≤ ∑ i, ∑ j, opt M i * M i j * y' j)
    (k : Fin n) :
    MeasurableSet {A : Fin n → Fin n → ℝ | Good (skew A) ∧ opt (skew A) k ≠ 0} := by
  let U : Set (Fin n → Fin n → ℝ) := {A | Good (skew A)}
  have hU_meas : MeasurableSet U := by
    have hU_eq : U = ⋂ T ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun T => Even T.card),
        {A : Fin n → Fin n → ℝ | (subMat (skew A) T).det ≠ 0} := by
      ext A; simp [U, Good]
    rw [hU_eq]
    refine MeasurableSet.biInter (Finset.countable_toSet _) fun T _ => ?_
    have hcont : Continuous (fun A : Fin n → Fin n → ℝ => (subMat (skew A) T).det) :=
      Continuous.matrix_det (continuous_matrix fun i j => continuous_skew_entry i.val j.val)
    exact (isOpen_ne_fun hcont continuous_const).measurableSet
  let oddSets := (Finset.univ : Finset (Finset (Fin n))).filter (fun S => Odd S.card ∧ k ∈ S)
  let oddNonempty (S : Finset (Fin n)) (h : S ∈ oddSets) : S.Nonempty :=
    ⟨k, (Finset.mem_filter.mp h).2.2⟩
  let E (S : Finset (Fin n)) (hS : S.Nonempty) : Set (Fin n → Fin n → ℝ) :=
    U ∩ (({A | ∀ i ∈ S, 0 < adjKernelVec S hS A i} ∩
          {A | ∀ i, (skew A).mulVec (adjKernelVec S hS A) i ≤ 0}) ∪
         ({A | ∀ i ∈ S, adjKernelVec S hS A i < 0} ∩
          {A | ∀ i, 0 ≤ (skew A).mulVec (adjKernelVec S hS A) i}))
  have hE_meas : ∀ (S : Finset (Fin n)) (hS : S.Nonempty), MeasurableSet (E S hS) := by
    intro S hS
    have hv := continuous_adjKernelVec S hS
    have hmv : ∀ i, Continuous (fun A : Fin n → Fin n → ℝ =>
        (skew A).mulVec (adjKernelVec S hS A) i) := fun i => by
      simp only [Matrix.mulVec, dotProduct]
      exact continuous_finsetSum Finset.univ fun j _ =>
        (continuous_skew_entry i j).mul ((continuous_apply j).comp hv)
    refine hU_meas.inter (MeasurableSet.union ?_ ?_)
    · refine MeasurableSet.inter ?_ ?_
      · have hset : {A : Fin n → Fin n → ℝ | ∀ i ∈ S, 0 < adjKernelVec S hS A i} =
            ⋂ i ∈ S, {A : Fin n → Fin n → ℝ | 0 < adjKernelVec S hS A i} := by ext A; simp
        rw [hset]
        exact MeasurableSet.biInter (Finset.countable_toSet _) fun i _ =>
          (isOpen_lt continuous_const ((continuous_apply i).comp hv)).measurableSet
      · have hset : {A : Fin n → Fin n → ℝ | ∀ i, (skew A).mulVec (adjKernelVec S hS A) i ≤ 0} =
            ⋂ i : Fin n, {A : Fin n → Fin n → ℝ | (skew A).mulVec (adjKernelVec S hS A) i ≤ 0} := by
          ext A; simp
        rw [hset]
        exact MeasurableSet.iInter fun i =>
          (isClosed_le (hmv i) continuous_const).measurableSet
    · refine MeasurableSet.inter ?_ ?_
      · have hset : {A : Fin n → Fin n → ℝ | ∀ i ∈ S, adjKernelVec S hS A i < 0} =
            ⋂ i ∈ S, {A : Fin n → Fin n → ℝ | adjKernelVec S hS A i < 0} := by ext A; simp
        rw [hset]
        exact MeasurableSet.biInter (Finset.countable_toSet _) fun i _ =>
          (isOpen_lt ((continuous_apply i).comp hv) continuous_const).measurableSet
      · have hset : {A : Fin n → Fin n → ℝ | ∀ i, 0 ≤ (skew A).mulVec (adjKernelVec S hS A) i} =
            ⋂ i : Fin n, {A : Fin n → Fin n → ℝ | 0 ≤ (skew A).mulVec (adjKernelVec S hS A) i} := by
          ext A; simp
        rw [hset]
        exact MeasurableSet.iInter fun i =>
          (isClosed_le continuous_const (hmv i)).measurableSet
  have hEq : {A : Fin n → Fin n → ℝ | Good (skew A) ∧ opt (skew A) k ≠ 0} =
      ⋃ (S : Finset (Fin n)) (h : S ∈ oddSets), E S (oddNonempty S h) := by
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨hG, hpk⟩
      let p := opt (skew A)
      obtain ⟨hp0, hp1, hoptM⟩ := hopt (skew A)
      have hmp := opt_skew_mulVec_nonpos hn (isSkew_skew A) hp0 hp1 hoptM
      let S := Finset.univ.filter fun i => p i ≠ 0
      have hOdd : Odd S.card := odd_support_of_opt (isSkew_skew A) hG hp0 hp1 hmp
      have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hpk⟩
      have hSmem : S ∈ oddSets := Finset.mem_filter.mpr ⟨Finset.mem_univ S, hOdd, hkS⟩
      have hSne : S.Nonempty := ⟨k, hkS⟩
      refine ⟨S, hSmem, hG, ?_⟩
      obtain ⟨hv_ne, hv_supp, hv_ker⟩ := adjKernelVec_props S hOdd hG
      have hp_supp : ∀ i, i ∉ S → p i = 0 := fun i hi => by
        by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
      have hp_ker : ∀ i ∈ S, (skew A).mulVec p i = 0 := fun i hi =>
        opt_skew_comp_slack (isSkew_skew A) hp0 hmp
          (lt_of_le_of_ne (hp0 i) ((Finset.mem_filter.mp hi).2).symm)
      have hp_ne : ∃ i, p i ≠ 0 := ⟨k, hpk⟩
      obtain ⟨c, hc⟩ := kernel_sub_unique_of_good hG hp_supp hv_supp hp_ker hv_ker hp_ne
      have hc_ne : c ≠ 0 := by
        intro hc0
        obtain ⟨i, hi⟩ := hv_ne
        have := hc i
        rw [hc0, zero_mul] at this
        exact hi this
      have hmv_scale : ∀ i, (skew A).mulVec (adjKernelVec S hSne A) i =
          c * (skew A).mulVec p i := by
        intro i
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [hc j]; ring
      rcases lt_or_gt_of_ne hc_ne with hc_neg | hc_pos
      · right
        refine ⟨fun i hi => ?_, fun i => ?_⟩
        · rw [hc i]
          exact mul_neg_of_neg_of_pos hc_neg
            (lt_of_le_of_ne (hp0 i) ((Finset.mem_filter.mp hi).2).symm)
        · rw [hmv_scale i]
          exact mul_nonneg_of_nonpos_of_nonpos hc_neg.le (hmp i)
      · left
        refine ⟨fun i hi => ?_, fun i => ?_⟩
        · rw [hc i]
          exact mul_pos hc_pos (lt_of_le_of_ne (hp0 i) ((Finset.mem_filter.mp hi).2).symm)
        · rw [hmv_scale i]
          exact mul_nonpos_of_nonneg_of_nonpos hc_pos.le (hmp i)
    · rintro ⟨S, hSmem, hG, hcase⟩
      refine ⟨hG, ?_⟩
      have hOdd : Odd S.card := (Finset.mem_filter.mp hSmem).2.1
      have hkS : k ∈ S := (Finset.mem_filter.mp hSmem).2.2
      obtain ⟨_, hv_supp, _⟩ := adjKernelVec_props S hOdd hG
      let v := adjKernelVec S (oddNonempty S hSmem) A
      let w : Fin n → ℝ := fun i => if 0 < v k then v i else -v i
      have hw_pos : ∀ i ∈ S, 0 < w i := by
        rcases hcase with ⟨hpos, _⟩ | ⟨hneg, _⟩
        · intro i hi
          have hvk : 0 < v k := hpos k hkS
          have hvi : 0 < v i := hpos i hi
          dsimp only [w]; rw [if_pos hvk]; exact hvi
        · intro i hi
          have hvk : ¬ 0 < v k := not_lt.mpr (hneg k hkS).le
          have hvi : v i < 0 := hneg i hi
          dsimp only [w]; rw [if_neg hvk]; linarith
      have hw_out : ∀ i, i ∉ S → w i = 0 := by
        intro i hi
        have hvi0 : v i = 0 := hv_supp i hi
        dsimp only [w]
        split_ifs <;> simp [hvi0]
      have hw_nonneg : ∀ i, 0 ≤ w i := fun i => by
        by_cases hi : i ∈ S
        · exact (hw_pos i hi).le
        · rw [hw_out i hi]
      have hw_mul : ∀ i, (skew A).mulVec w i ≤ 0 := by
        rcases hcase with ⟨hpos, hle⟩ | ⟨hneg, hge⟩
        · intro i
          have hvk : 0 < v k := hpos k hkS
          have hw_eq : w = v := funext fun j => by dsimp only [w]; rw [if_pos hvk]
          rw [hw_eq]; exact hle i
        · intro i
          have hvk : ¬ 0 < v k := not_lt.mpr (hneg k hkS).le
          have hw_eq : w = -v := funext fun j => by dsimp only [w]; rw [if_neg hvk]; rfl
          rw [hw_eq, Matrix.mulVec_neg, Pi.neg_apply]
          linarith [hge i]
      have hsum_pos : 0 < ∑ i, w i := by
        have hle : w k ≤ ∑ i, w i :=
          Finset.single_le_sum (fun i _ => hw_nonneg i) (Finset.mem_univ k)
        linarith [hw_pos k hkS]
      let r : Fin n → ℝ := fun i => w i / ∑ j, w j
      have hr0 : ∀ i, 0 ≤ r i := fun i => div_nonneg (hw_nonneg i) hsum_pos.le
      have hr1 : ∑ i, r i = 1 := by rw [← Finset.sum_div, div_self hsum_pos.ne']
      have hmr : ∀ i, (skew A).mulVec r i ≤ 0 := by
        intro i
        have hscale : (skew A).mulVec r i = (skew A).mulVec w i / ∑ j, w j := by
          simp only [Matrix.mulVec, dotProduct, r, Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hscale]
        exact div_nonpos_of_nonpos_of_nonneg (hw_mul i) hsum_pos.le
      let p := opt (skew A)
      obtain ⟨hp0, hp1, hoptM⟩ := hopt (skew A)
      have hmp := opt_skew_mulVec_nonpos hn (isSkew_skew A) hp0 hp1 hoptM
      let Su := (Finset.univ.filter fun i => p i ≠ 0) ∪ (Finset.univ.filter fun i => r i ≠ 0)
      have hsum_pr : ∑ i, (p i * (-(skew A).mulVec r i) + r i * (-(skew A).mulVec p i)) = 0 := by
        have h1 := skew_bilinear_anti (isSkew_skew A) p r
        rw [Finset.sum_add_distrib]
        have heq1 : ∑ i, p i * -(skew A).mulVec r i = -(∑ i, p i * (skew A).mulVec r i) := by
          simp [mul_neg, Finset.sum_neg_distrib]
        have heq2 : ∑ i, r i * -(skew A).mulVec p i = -(∑ i, r i * (skew A).mulVec p i) := by
          simp [mul_neg, Finset.sum_neg_distrib]
        rw [heq1, heq2, h1]; ring
      have hzero_pr : ∀ i, p i * (-(skew A).mulVec r i) = 0 ∧ r i * (-(skew A).mulVec p i) = 0 := by
        intro i
        have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
          add_nonneg (mul_nonneg (hp0 j) (by linarith [hmr j]))
            (mul_nonneg (hr0 j) (by linarith [hmp j]))).mp hsum_pr i (Finset.mem_univ i)
        have h1 : 0 ≤ p i * (-(skew A).mulVec r i) := mul_nonneg (hp0 i) (by linarith [hmr i])
        have h2 : 0 ≤ r i * (-(skew A).mulVec p i) := mul_nonneg (hr0 i) (by linarith [hmp i])
        exact ⟨by linarith, by linarith⟩
      have hp_supp : ∀ i, i ∉ Su → p i = 0 := fun i hi => by
        by_contra hne; exact hi (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩))
      have hr_supp : ∀ i, i ∉ Su → r i = 0 := fun i hi => by
        by_contra hne; exact hi (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩))
      have hp_ker : ∀ i ∈ Su, (skew A).mulVec p i = 0 := fun i hi => by
        rcases Finset.mem_union.mp hi with hi1 | hi2
        · exact opt_skew_comp_slack (isSkew_skew A) hp0 hmp
            (lt_of_le_of_ne (hp0 i) ((Finset.mem_filter.mp hi1).2).symm)
        · have hne : r i ≠ 0 := (Finset.mem_filter.mp hi2).2
          have := (mul_eq_zero.mp (hzero_pr i).2).resolve_left hne
          linarith
      have hr_ker : ∀ i ∈ Su, (skew A).mulVec r i = 0 := fun i hi => by
        rcases Finset.mem_union.mp hi with hi1 | hi2
        · have hne : p i ≠ 0 := (Finset.mem_filter.mp hi1).2
          have := (mul_eq_zero.mp (hzero_pr i).1).resolve_left hne
          linarith
        · exact opt_skew_comp_slack (isSkew_skew A) hr0 hmr
            (lt_of_le_of_ne (hr0 i) ((Finset.mem_filter.mp hi2).2).symm)
      have hr_ne : ∃ i, r i ≠ 0 := ⟨k, div_ne_zero (hw_pos k hkS).ne' hsum_pos.ne'⟩
      obtain ⟨c, hc⟩ := kernel_sub_unique_of_good hG hr_supp hp_supp hr_ker hp_ker hr_ne
      have hc1 : c = 1 := by
        have : ∑ i, p i = c * ∑ i, r i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => hc i
        rw [hp1, hr1, mul_one] at this; exact this.symm
      change p k ≠ 0
      rw [hc k, hc1, one_mul]
      exact div_ne_zero (hw_pos k hkS).ne' hsum_pos.ne'
  rw [hEq]
  exact MeasurableSet.iUnion fun S => MeasurableSet.iUnion fun hS => hE_meas S _

end OMA.MO400861H1

theorem OMA.solution : OMA.R_mo_400861_R1.H1 := by
  classical
  open MeasureTheory OMA.MO400861H1 in
  intro n hn opt hopt
  have : IsProbabilityMeasure ν := instIsProbabilityMeasure_nu
  have hn1 : 1 ≤ n := by omega
  let U : Set (Fin n → Fin n → ℝ) := {A | Good (skew A)}
  have hUc0 : (μ n) Uᶜ = 0 := ae_good_skew
  let B (k : Fin n) : Set (Fin n → Fin n → ℝ) := {A | Good (skew A) ∧ opt (skew A) k ≠ 0}
  have hB_meas : ∀ k : Fin n, MeasurableSet (B k) :=
    fun k => measurableSet_support_on_good hn1 opt hopt k
  have hB_half : ∀ k : Fin n, (μ n) (B k) = (1 : ENNReal) / 2 := by
    intro k
    let D : Set (Fin n → Fin n → ℝ) := {A | Good (skew A) ∧ opt (skew A) k = 0}
    have hpre : flipMat k ⁻¹' B k = D := by
      ext A
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, B, D]
      constructor
      · rintro ⟨hG', hq⟩
        have hG : Good (skew A) := by
          have := good_flip k hG'
          rwa [flipMat_invol] at this
        obtain ⟨hp0, hp1, hoptP⟩ := hopt (skew A)
        obtain ⟨hq0, hq1, hoptQ⟩ := hopt (skew (flipMat k A))
        have hmp := opt_skew_mulVec_nonpos hn1 (isSkew_skew A) hp0 hp1 hoptP
        have hmq := opt_skew_mulVec_nonpos hn1 (isSkew_skew (flipMat k A)) hq0 hq1 hoptQ
        have hswap := good_flip_swaps_support hn k hG hp0 hp1 hmp hq0 hq1 hmq
        refine ⟨hG, ?_⟩
        by_contra hpk
        exact hq (hswap.mp hpk)
      · rintro ⟨hG, hpk⟩
        have hG' : Good (skew (flipMat k A)) := good_flip k hG
        obtain ⟨hp0, hp1, hoptP⟩ := hopt (skew A)
        obtain ⟨hq0, hq1, hoptQ⟩ := hopt (skew (flipMat k A))
        have hmp := opt_skew_mulVec_nonpos hn1 (isSkew_skew A) hp0 hp1 hoptP
        have hmq := opt_skew_mulVec_nonpos hn1 (isSkew_skew (flipMat k A)) hq0 hq1 hoptQ
        have hswap := good_flip_swaps_support hn k hG hp0 hp1 hmp hq0 hq1 hmq
        refine ⟨hG', ?_⟩
        intro hqk
        exact hswap.mpr hqk hpk
    have hD_meas : MeasurableSet D := by
      rw [← hpre]
      exact (hB_meas k).preimage (measurePreserving_flipMat k).measurable
    have hBD_eq : (μ n) (B k) = (μ n) D := by
      rw [← hpre]
      exact ((measurePreserving_flipMat k).measure_preimage (hB_meas k).nullMeasurableSet).symm
    have hdisj : Disjoint (B k) D := by
      rw [Set.disjoint_left]
      rintro A ⟨_, h1⟩ ⟨_, h2⟩
      exact h1 h2
    have hunion : B k ∪ D = U := by
      ext A
      simp only [Set.mem_union, Set.mem_ofPred_eq, B, D, U]
      by_cases h : opt (skew A) k = 0 <;> simp [h]
    have hU1 : (μ n) U = 1 := by
      have : (μ n) Uᶜ + (μ n) U = (μ n) Set.univ := by
        rw [← measure_union disjoint_compl_left (by
          rw [← hunion]; exact (hB_meas k).union hD_meas)]
        simp
      rw [hUc0, zero_add, measure_univ] at this
      exact this
    have hsum : (μ n) (B k) + (μ n) (B k) = 1 := by
      calc (μ n) (B k) + (μ n) (B k)
          = (μ n) (B k) + (μ n) D := by rw [hBD_eq]
        _ = (μ n) (B k ∪ D) := (measure_union hdisj hD_meas).symm
        _ = (μ n) U := by rw [hunion]
        _ = 1 := hU1
    have h2 : (2 : ENNReal) * (μ n) (B k) = 1 := by
      rw [two_mul]; exact hsum
    have h2ne0 : (2 : ENNReal) ≠ 0 := by norm_num
    have h2netop : (2 : ENNReal) ≠ ⊤ := by norm_num
    calc (μ n) (B k) = (2 : ENNReal)⁻¹ * ((2 : ENNReal) * (μ n) (B k)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel h2ne0 h2netop, one_mul]
      _ = (2 : ENNReal)⁻¹ * 1 := by rw [h2]
      _ = (1 : ENNReal) / 2 := by rw [mul_one, div_eq_mul_inv, one_mul]
  have hae : (fun A : Fin n → Fin n → ℝ =>
      ((Finset.univ.filter fun i =>
        opt (fun i j => if i < j then A i j else if j < i then -A j i else 0) i ≠ 0).card : ENNReal))
      =ᵐ[μ n] (fun A => ∑ k : Fin n, (B k).indicator (fun _ => (1 : ENNReal)) A) := by
    filter_upwards [compl_mem_ae_iff.mpr hUc0] with A hA
    have hG : Good (skew A) := by simpa [U] using hA
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : opt (fun i j => if i < j then A i j else if j < i then -A j i else 0) k ≠ 0
    · have hmem : A ∈ B k := ⟨hG, hk⟩
      simp [hmem, hk]
    · have hnot : A ∉ B k := fun h => hk h.2
      simp [hnot, hk]
  change ∫⁻ A, ((Finset.univ.filter fun i =>
      opt (fun i j => if i < j then A i j else if j < i then -A j i else 0) i ≠ 0).card : ENNReal) ∂(μ n) =
    (n : ENNReal) / 2
  rw [lintegral_congr_ae hae]
  rw [lintegral_finsetSum Finset.univ fun k _ => measurable_const.indicator (hB_meas k)]
  have hterm : ∀ k : Fin n, ∫⁻ A, (B k).indicator (fun _ => (1 : ENNReal)) A ∂(μ n) =
      (1 : ENNReal) / 2 := fun k => by
    have h1 : (fun _ : Fin n → Fin n → ℝ => (1 : ENNReal)) = (1 : (Fin n → Fin n → ℝ) → ENNReal) := rfl
    rw [h1, lintegral_indicator_one (hB_meas k), hB_half k]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [div_eq_mul_inv, one_mul, div_eq_mul_inv]
