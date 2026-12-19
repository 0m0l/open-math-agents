import OMAReductions.R_arxiv_2609_06553_R1
import Mathlib

/-!
# Proof of `arxiv-2609.06553.R1.H2` (Symmetric Case of Tran's Regular Morley Conjecture)

We formalize the symmetric case of Quang Hung Tran's regular Morley tetrahedron conjecture
(arXiv:2609.06553, Theorems 10.1, 11.1, 11.2, Corollary 11.4, and Appendices A and B).

Given a symmetric `4 x 4` face matrix `K` with diagonal `1` and off-diagonal entries in `(1, 2)`
whose normal Gram matrix `H = (3K - K^{\circ 3}) / 2` is positive semidefinite of rank `3`,
admits a strictly positive kernel vector `S`, satisfies the regular Morley condition
`H = K (4 diag(d^2) - d d^T) K` for `d > 0`, and is fixed by a nontrivial permutation `tau` of
`Fin 4`, we show that four cross edges of `K` coincide.

Outline:
1. Symmetry inheritance (`S` and `d` are `tau`-invariant) and conjugacy classification in `S_4`
   into four representatives: `4`-cycle (immediate), `3`-cycle (reduces to transposition),
   double transposition `(0 1)(2 3)`, and single transposition `(0 1)`.
2. Strict negative definiteness of `K` on `1^\perp` via the exact positive-coefficient power
   series `2 cos(pi/6 + arcsin(h)/3) = sqrt 3 - sum_{m >= 1} c_m h^m` and the Schur product
   theorem (`Matrix.PosSemidef.hadamard`).
3. Double-transposition case `(0 1)(2 3)`: the isosceles subcase `p = s` via Vieta on the
   Hadamard cubic, and the non-isosceles subcase via an exact common-denominator Bernstein
   positivity certificate (`M = 420`) on `(0, 1)^3`.
4. Single-reflection case `(0 1)`: coordinate elimination over `T in (0, 1 / sqrt 6)`, exact
   integer bivariate polynomial reduction and Sylvester resultant factorization, pseudo-GCD
   elimination of `E`, quadratic root elimination of `2T^2 + 8T - 1`, and 1D/2D Bernstein plus
   rational interval elimination of the two roots of `P` via the face-area positivity invariant.
-/

namespace OMA.Proof_arxiv_2609_06553_R1_H2

open Matrix Filter Topology
open OMA.S_arxiv_2609_06553

-- ### Section 1: Basic Helper Lemmas, Relabeling, and Symmetry Inheritance

private noncomputable def phi (x : ℝ) : ℝ := (3 * x - x ^ 3) / 2

private lemma normalGram_apply (K : FaceMatrix) (i j : Fin 4) :
    normalGram K i j = phi (K i j) := rfl

private lemma phi_one : phi 1 = 1 := by unfold phi; ring

private lemma phi_strictAntiOn : StrictAntiOn phi (Set.Icc 1 2) := by
  intro x hx y hy hxy
  unfold phi
  have h1 : 1 ≤ x := hx.1
  have h2 : x < y := hxy
  have h3 : 3 < x ^ 2 + x * y + y ^ 2 := by nlinarith
  have h4 : (y - x) * (x ^ 2 + x * y + y ^ 2 - 3) > 0 := mul_pos (sub_pos.mpr h2) (sub_pos.mpr h3)
  linarith [show (3 * x - x ^ 3) - (3 * y - y ^ 3) = (y - x) * (x ^ 2 + x * y + y ^ 2 - 3) by ring]

private lemma phi_mem_Ioo {x : ℝ} (h1 : 1 < x) (h2 : x < 2) :
    -1 < phi x ∧ phi x < 1 := by
  unfold phi
  constructor
  · have : (2 - x) * (x + 1) ^ 2 > 0 := by positivity
    linarith [show (3 * x - x ^ 3) + 2 = (2 - x) * (x + 1) ^ 2 by ring]
  · have : (x - 1) ^ 2 * (x + 2) > 0 := by positivity
    linarith [show 2 - (3 * x - x ^ 3) = (x - 1) ^ 2 * (x + 2) by ring]

private lemma one_sub_phi (x : ℝ) : 1 - phi x = (x - 1) ^ 2 * (x + 2) / 2 := by
  unfold phi; ring

private lemma one_add_phi (x : ℝ) : 1 + phi x = (2 - x) * (x + 1) ^ 2 / 2 := by
  unfold phi; ring

private lemma normalGram_transpose (K : FaceMatrix) (hs : Kᵀ = K) :
    (normalGram K)ᵀ = normalGram K := by
  ext i j
  have hji : K j i = K i j := by
    have := congrFun (congrFun hs i) j
    simpa [Matrix.transpose_apply] using this
  simp [Matrix.transpose_apply, normalGram, hji]

private lemma scale_eq_of_kernel_local (K : FaceMatrix) (hs : Kᵀ = K)
    (S d : Fin 4 → ℝ)
    (hzero : (K * ((4 : ℝ) • diagonal (fun i => d i ^ 2) -
      vecMulVec d d) * K).mulVec S = 0) :
    ∀ i, d i * (K.mulVec S) i = d 0 * (K.mulVec S) 0 := by
  let v := K.mulVec S
  let M := (4 : ℝ) • diagonal (fun i => d i ^ 2) - vecMulVec d d
  have hz : K.mulVec (M.mulVec v) = 0 := by
    simpa only [v, M, mulVec_mulVec, Matrix.mul_assoc] using hzero
  have he : v ⬝ᵥ (M.mulVec v) = 0 := by
    calc
      v ⬝ᵥ (M.mulVec v) = (M.mulVec v) ⬝ᵥ (Kᵀ.mulVec S) := by
        rw [hs]
        exact dotProduct_comm _ _
      _ = S ⬝ᵥ (K.mulVec (M.mulVec v)) := dotProduct_transpose_mulVec _ _ _
      _ = 0 := by rw [hz, dotProduct_zero]
  have energy :
      4 * (∑ i, (d i * v i) ^ 2) - (∑ i, d i * v i) ^ 2 = 0 := by
    simp only [M, sub_mulVec, smul_mulVec, vecMulVec_mulVec, dotProduct,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec_diagonal, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, Fin.sum_univ_four] at he ⊢
    nlinarith
  simp only [Fin.sum_univ_four] at energy
  have s01 := sq_nonneg (d 0 * v 0 - d 1 * v 1)
  have s02 := sq_nonneg (d 0 * v 0 - d 2 * v 2)
  have s03 := sq_nonneg (d 0 * v 0 - d 3 * v 3)
  have s12 := sq_nonneg (d 1 * v 1 - d 2 * v 2)
  have s13 := sq_nonneg (d 1 * v 1 - d 3 * v 3)
  have s23 := sq_nonneg (d 2 * v 2 - d 3 * v 3)
  intro i
  change d i * v i = d 0 * v 0
  have hsq : (d i * v i - d 0 * v 0) ^ 2 = 0 := by
    fin_cases i
    · change (d 0 * v 0 - d 0 * v 0) ^ 2 = 0; simp
    · change (d 1 * v 1 - d 0 * v 0) ^ 2 = 0
      nlinarith only [energy, s01, s02, s03, s12, s13, s23]
    · change (d 2 * v 2 - d 0 * v 0) ^ 2 = 0
      nlinarith only [energy, s01, s02, s03, s12, s13, s23]
    · change (d 3 * v 3 - d 0 * v 0) ^ 2 = 0
      nlinarith only [energy, s01, s02, s03, s12, s13, s23]
  by_contra h
  exact (pow_ne_zero 2 (sub_ne_zero.mpr h)) hsq

private lemma mulVec_pos_local (K : FaceMatrix) (hd : ∀ i, K i i = 1)
    (ho : ∀ i j, i ≠ j → 1 < K i j ∧ K i j < 2)
    (S : Fin 4 → ℝ) (hS : ∀ i, 0 < S i) (i : Fin 4) : 0 < (K.mulVec S) i := by
  unfold Matrix.mulVec dotProduct
  apply Finset.sum_pos _ Finset.univ_nonempty
  intro j _
  apply mul_pos _ (hS j)
  by_cases hij : i = j
  · simp [hij, hd]
  · exact zero_lt_one.trans (ho i j hij).1

private lemma ker_eq_span_of_rank_three (H : FaceMatrix) (hr : H.rank = 3)
    (S : Fin 4 → ℝ) (hS_ne : S ≠ 0) (hker : H.mulVec S = 0)
    (v : Fin 4 → ℝ) (hv : H.mulVec v = 0) : ∃ c : ℝ, v = c • S := by
  have hker_dim : Module.finrank ℝ (LinearMap.ker H.mulVecLin) = 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker H.mulVecLin
    have hrank : Module.finrank ℝ (LinearMap.range H.mulVecLin) = 3 := by
      simpa [Matrix.rank] using hr
    have hfin : Module.finrank ℝ (Fin 4 → ℝ) = 4 := by simp
    omega
  have hS_mem : S ∈ LinearMap.ker H.mulVecLin := by
    simpa [LinearMap.mem_ker, Matrix.mulVecLin_apply] using hker
  have hv_mem : v ∈ LinearMap.ker H.mulVecLin := by
    simpa [LinearMap.mem_ker, Matrix.mulVecLin_apply] using hv
  have hspan_le : Submodule.span ℝ ({S} : Set (Fin 4 → ℝ)) ≤ LinearMap.ker H.mulVecLin :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hS_mem)
  have hspan_dim : Module.finrank ℝ (Submodule.span ℝ ({S} : Set (Fin 4 → ℝ))) = 1 :=
    finrank_span_singleton hS_ne
  have heq : Submodule.span ℝ ({S} : Set (Fin 4 → ℝ)) = LinearMap.ker H.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq hspan_le (by omega)
  have hv_span : v ∈ Submodule.span ℝ ({S} : Set (Fin 4 → ℝ)) := heq ▸ hv_mem
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv_span
  exact ⟨c, hc.symm⟩

private lemma symmetry_inherits_S_and_d (K : FaceMatrix) (hs : Kᵀ = K)
    (hd : ∀ i, K i i = 1) (ho : ∀ i j, i ≠ j → 1 < K i j ∧ K i j < 2)
    (hr : (normalGram K).rank = 3)
    (S : Fin 4 → ℝ) (hS : ∀ i, 0 < S i) (hker : (normalGram K).mulVec S = 0)
    (d : Fin 4 → ℝ)
    (hreg : normalGram K = K * ((4 : ℝ) • diagonal (fun i => d i ^ 2) - vecMulVec d d) * K)
    (τ : Equiv.Perm (Fin 4)) (hτ : ∀ i j, K (τ i) (τ j) = K i j) :
    (∀ i, S (τ i) = S i) ∧ (∀ i, d (τ i) = d i) := by
  have hHτ : ∀ i j, normalGram K (τ i) (τ j) = normalGram K i j := by
    intro i j; simp [normalGram, hτ]
  have hkerτ : (normalGram K).mulVec (S ∘ τ) = 0 := by
    ext i
    have h0 := congrFun hker (τ i)
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Function.comp_apply] at h0 ⊢
    rw [← Equiv.sum_comp τ (fun j => normalGram K (τ i) j * S j)] at h0
    simpa [hHτ] using h0
  have hS_ne : S ≠ 0 := by
    intro h
    have := hS 0
    simp [h] at this
  obtain ⟨c, hc⟩ := ker_eq_span_of_rank_three (normalGram K) hr S hS_ne hker (S ∘ τ) hkerτ
  have hc1 : c = 1 := by
    have hsum1 : ∑ i : Fin 4, (S ∘ τ) i = ∑ i : Fin 4, S i := Equiv.sum_comp τ S
    have hsum2 : ∑ i : Fin 4, (S ∘ τ) i = c * ∑ i : Fin 4, S i := by
      simp only [hc, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    have hpos : 0 < ∑ i : Fin 4, S i := Finset.sum_pos (fun i _ => hS i) Finset.univ_nonempty
    nlinarith
  have hSτ : ∀ i, S (τ i) = S i := by
    intro i
    have := congrFun hc i
    simpa [hc1] using this
  have hKSτ : ∀ i, (K.mulVec S) (τ i) = (K.mulVec S) i := by
    intro i
    simp only [Matrix.mulVec, dotProduct]
    rw [← Equiv.sum_comp τ (fun j => K (τ i) j * S j)]
    exact Finset.sum_congr rfl fun j _ => by rw [hτ i j, hSτ j]
  have hscale := scale_eq_of_kernel_local K hs S d (by rw [← hreg]; exact hker)
  have hdτ : ∀ i, d (τ i) = d i := by
    intro i
    have h1 := hscale (τ i)
    have h2 := hscale i
    have hpos := mulVec_pos_local K hd ho S hS i
    rw [hKSτ i] at h1
    nlinarith
  exact ⟨hSτ, hdτ⟩

-- ### Section 2: Strict Negative Definiteness of `K` on `1^⊥`

private noncomputable def cSeq : ℕ → ℝ
  | 0 => 0
  | 1 => 1 / 3
  | 2 => Real.sqrt 3 / 18
  | m + 3 => cSeq (m + 1) * (((m + 1 : ℝ) ^ 2 - 1 / 9) / (((m + 2 : ℝ) * (m + 3 : ℝ))))

private lemma cSeq_pos : ∀ m : ℕ, 1 ≤ m → 0 < cSeq m
  | 0, h => by omega
  | 1, _ => by unfold cSeq; positivity
  | 2, _ => by unfold cSeq; positivity
  | m + 3, _ => by
    unfold cSeq
    have ih := cSeq_pos (m + 1) (by omega)
    have hnum : (0 : ℝ) < (m + 1 : ℝ) ^ 2 - 1 / 9 := by
      have : (1 : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
      nlinarith
    have hden : (0 : ℝ) < (m + 2 : ℝ) * (m + 3 : ℝ) := by positivity
    exact mul_pos ih (div_pos hnum hden)

private lemma cSeq_nonneg (m : ℕ) : 0 ≤ cSeq m := by
  cases m with
  | zero => simp [cSeq]
  | succ k => exact (cSeq_pos (k + 1) (by omega)).le

private lemma cSeq_le_one : ∀ m : ℕ, cSeq m ≤ 1
  | 0 => by simp [cSeq]
  | 1 => by unfold cSeq; norm_num
  | 2 => by
    unfold cSeq
    have h : Real.sqrt 3 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    linarith
  | m + 3 => by
    unfold cSeq
    have ih := cSeq_le_one (m + 1)
    have hnn := cSeq_nonneg (m + 1)
    have hfrac : ((m + 1 : ℝ) ^ 2 - 1 / 9) / ((m + 2 : ℝ) * (m + 3 : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    nlinarith

private lemma cSeq_rec (m : ℕ) (hm : 1 ≤ m) :
    ((m + 1 : ℝ) * (m + 2 : ℝ)) * cSeq (m + 2) = ((m : ℝ) ^ 2 - 1 / 9) * cSeq m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have h1 : k + 1 + 2 = k + 3 := by omega
  have hdef : cSeq (k + 3) =
      cSeq (k + 1) * (((k + 1 : ℝ) ^ 2 - 1 / 9) / (((k + 2 : ℝ) * (k + 3 : ℝ)))) := rfl
  rw [h1, hdef]
  have hden : ((k + 2 : ℝ) * (k + 3 : ℝ)) ≠ 0 := by positivity
  simp only [Nat.cast_add, Nat.cast_one]
  field_simp [hden]
  ring

private lemma summable_cSeq_pow {h : ℝ} (hh : |h| < 1) :
    Summable (fun m : ℕ => cSeq m * h ^ m) := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg h) hh) ?_
  intro m
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cSeq_nonneg m), abs_pow]
  have h1 := cSeq_le_one m
  have h2 : 0 ≤ |h| ^ m := by positivity
  nlinarith

private lemma summable_nat_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun m : ℕ => (m : ℝ) * r ^ m) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one 1 (r := r) (by rwa [Real.norm_eq_abs, abs_of_nonneg hr0])
  simpa using h

private lemma summable_nat_sq_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun m : ℕ => (m : ℝ) ^ 2 * r ^ m) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one 2 (r := r) (by rwa [Real.norm_eq_abs, abs_of_nonneg hr0])
  simpa using h

private noncomputable def gFun (h : ℝ) : ℝ := Real.sqrt 3 - ∑' m : ℕ, cSeq m * h ^ m
private noncomputable def gDeriv (h : ℝ) : ℝ := -(∑' m : ℕ, ((m : ℝ) * cSeq m) * h ^ (m - 1))
private noncomputable def gDeriv2 (h : ℝ) : ℝ :=
  -(∑' m : ℕ, ((m : ℝ) * ((m : ℝ) - 1) * cSeq m) * h ^ (m - 2))

private lemma hasDerivAt_gFun {h : ℝ} (hh : |h| < 1) : HasDerivAt gFun (gDeriv h) h := by
  let r : ℝ := (|h| + 1) / 2
  have hr0 : 0 < r := by dsimp [r]; linarith [abs_nonneg h]
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hhr : |h| < r := by dsimp [r]; linarith
  have hu : Summable (fun m : ℕ => (m : ℝ) * r ^ (m - 1)) := by
    have h1 := summable_nat_mul_pow hr0.le hr1
    refine Summable.of_nonneg_of_le (fun m => by positivity) ?_ (h1.mul_left r⁻¹)
    intro m
    cases m with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel, pow_succ]
      have : r⁻¹ * ((↑(k + 1) : ℝ) * (r ^ k * r)) = (↑(k + 1) : ℝ) * r ^ k := by
        field_simp [hr0.ne']
      linarith
  have hd : HasDerivAt (fun z : ℝ => ∑' m : ℕ, cSeq m * z ^ m)
      (∑' m : ℕ, ((m : ℝ) * cSeq m) * h ^ (m - 1)) h := by
    have hmain := hasDerivAt_tsum_of_isPreconnected (𝕜 := ℝ) (F := ℝ)
      (u := fun m : ℕ => (m : ℝ) * r ^ (m - 1))
      (g := fun m z => cSeq m * z ^ m)
      (g' := fun m z => ((m : ℝ) * cSeq m) * z ^ (m - 1))
      (t := Set.Ioo (-r) r) (y₀ := 0) (y := h)
      hu isOpen_Ioo isPreconnected_Ioo
      (fun m y _ => by
        have h1 := (hasDerivAt_pow m y).const_mul (cSeq m)
        have h2 : cSeq m * ((m : ℝ) * y ^ (m - 1)) = ((m : ℝ) * cSeq m) * y ^ (m - 1) := by ring
        rwa [h2] at h1)
      (fun m y hy => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg m),
          abs_of_nonneg (cSeq_nonneg m), abs_pow]
        have hyr : |y| ≤ r := abs_le.mpr ⟨hy.1.le, hy.2.le⟩
        have hpow : |y| ^ (m - 1) ≤ r ^ (m - 1) := pow_le_pow_left₀ (abs_nonneg y) hyr _
        have hc1 := cSeq_le_one m
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        calc (m : ℝ) * cSeq m * |y| ^ (m - 1)
            ≤ (m : ℝ) * 1 * |y| ^ (m - 1) := by gcongr
          _ = (m : ℝ) * |y| ^ (m - 1) := by ring
          _ ≤ (m : ℝ) * r ^ (m - 1) := by gcongr)
      ⟨by linarith, hr0⟩
      (by simpa using summable_cSeq_pow (h := 0) (by norm_num))
      (abs_lt.mp hhr)
    exact hmain
  unfold gFun gDeriv
  exact hd.const_sub (Real.sqrt 3)

private lemma hasDerivAt_gDeriv {h : ℝ} (hh : |h| < 1) : HasDerivAt gDeriv (gDeriv2 h) h := by
  let r : ℝ := (|h| + 1) / 2
  have hr0 : 0 < r := by dsimp [r]; linarith [abs_nonneg h]
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hhr : |h| < r := by dsimp [r]; linarith
  have hu : Summable (fun m : ℕ => (m : ℝ) ^ 2 * r ^ (m - 2)) := by
    have h1 := summable_nat_sq_mul_pow hr0.le hr1
    refine Summable.of_nonneg_of_le (fun m => by positivity) ?_ (h1.mul_left (r ^ 2)⁻¹)
    intro m
    rcases m with _ | _ | k
    · simp
    · have h1 : (1 : ℝ) ≤ r / r ^ 2 := by
        rw [one_le_div (by positivity)]
        nlinarith
      have hsub : (1 : ℕ) - 2 = 0 := rfl
      rw [hsub, pow_zero, pow_one]
      have h2 : (r ^ 2)⁻¹ * ((1 : ℕ) ^ 2 * r) = r / r ^ 2 := by push_cast; ring
      have h3 : ((1 : ℕ) : ℝ) ^ 2 * 1 = 1 := by norm_num
      linarith
    · simp only [show k + 2 - 2 = k by omega]
      have hr2 : r ^ 2 ≠ 0 := by positivity
      have : (r ^ 2)⁻¹ * ((↑(k + 2) : ℝ) ^ 2 * r ^ (k + 2)) = (↑(k + 2) : ℝ) ^ 2 * r ^ k := by
        rw [pow_add]
        field_simp [hr2]
      linarith
  have hd : HasDerivAt (fun z : ℝ => ∑' m : ℕ, ((m : ℝ) * cSeq m) * z ^ (m - 1))
      (∑' m : ℕ, ((m : ℝ) * ((m : ℝ) - 1) * cSeq m) * h ^ (m - 2)) h := by
    refine hasDerivAt_tsum_of_isPreconnected (𝕜 := ℝ) (F := ℝ)
      (u := fun m : ℕ => (m : ℝ) ^ 2 * r ^ (m - 2))
      (g := fun m z => ((m : ℝ) * cSeq m) * z ^ (m - 1))
      (g' := fun m z => ((m : ℝ) * ((m : ℝ) - 1) * cSeq m) * z ^ (m - 2))
      (t := Set.Ioo (-r) r) (y₀ := 0) (y := h)
      hu isOpen_Ioo isPreconnected_Ioo ?_ ?_ ⟨by linarith, hr0⟩ ?_ (abs_lt.mp hhr)
    · intro m y _
      cases m with
      | zero =>
        simp only [Nat.cast_zero, zero_mul, zero_sub]
        exact hasDerivAt_const y (0 : ℝ)
      | succ k =>
        simp only [Nat.add_sub_cancel]
        have h1 := (hasDerivAt_pow k y).const_mul ((↑(k + 1) : ℝ) * cSeq (k + 1))
        have hsub : k + 1 - 2 = k - 1 := by omega
        have h2 : ((↑(k + 1) : ℝ) * cSeq (k + 1)) * ((k : ℝ) * y ^ (k - 1)) =
            ((↑(k + 1) : ℝ) * ((↑(k + 1) : ℝ) - 1) * cSeq (k + 1)) * y ^ (k + 1 - 2) := by
          rw [hsub]; push_cast; ring
        rwa [h2] at h1
    · intro m y hy
      rw [Real.norm_eq_abs]
      cases m with
      | zero => simp
      | succ k =>
        have hyr : |y| ≤ r := abs_le.mpr ⟨hy.1.le, hy.2.le⟩
        have hpow : |y| ^ (k + 1 - 2) ≤ r ^ (k + 1 - 2) := pow_le_pow_left₀ (abs_nonneg y) hyr _
        have hc1 := cSeq_le_one (k + 1)
        have hc0 := cSeq_nonneg (k + 1)
        have hkm : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith
        have hkm_le : ((k + 1 : ℕ) : ℝ) - 1 ≤ ((k + 1 : ℕ) : ℝ) := by linarith
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg hkm,
          abs_of_nonneg hc0, abs_pow]
        have h1 : ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) * cSeq (k + 1) ≤
            ((k + 1 : ℕ) : ℝ) ^ 2 := by
          have : ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
            nlinarith
          nlinarith
        exact mul_le_mul h1 hpow (by positivity) (by positivity)
    · refine summable_of_ne_finset_zero (s := {1}) ?_
      intro m hm
      simp only [Finset.mem_singleton] at hm
      cases m with
      | zero => simp
      | succ k =>
        have hk : k ≠ 0 := by omega
        simp [zero_pow hk]
  unfold gDeriv gDeriv2
  exact hd.neg

private lemma gFun_ode {h : ℝ} (hh : |h| < 1) :
    (1 - h ^ 2) * gDeriv2 h - h * gDeriv h + (1 / 9) * gFun h = 0 := by
  have hs0 : Summable (fun m : ℕ => cSeq m * h ^ m) := summable_cSeq_pow hh
  have hs1 : Summable (fun m : ℕ => ((m : ℝ) * cSeq m) * h ^ m) := by
    refine Summable.of_norm_bounded (summable_nat_mul_pow (abs_nonneg h) hh) ?_
    intro m
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg m),
      abs_of_nonneg (cSeq_nonneg m), abs_pow]
    have := cSeq_le_one m
    calc (m : ℝ) * cSeq m * |h| ^ m
        ≤ (m : ℝ) * 1 * |h| ^ m := by gcongr
      _ = (m : ℝ) * |h| ^ m := by ring
  have hs2 : Summable (fun m : ℕ => ((m : ℝ) * ((m : ℝ) - 1) * cSeq m) * h ^ m) := by
    refine Summable.of_norm_bounded (summable_nat_sq_mul_pow (abs_nonneg h) hh) ?_
    intro m
    rw [Real.norm_eq_abs]
    cases m with
    | zero => simp
    | succ k =>
      have hkm : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg hkm,
        abs_of_nonneg (cSeq_nonneg _), abs_pow]
      have hc1 := cSeq_le_one (k + 1)
      have hc0 := cSeq_nonneg (k + 1)
      have hle : ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) * cSeq (k + 1) ≤
          ((k + 1 : ℕ) : ℝ) ^ 2 := by
        have hle0 : ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
          nlinarith
        nlinarith
      exact mul_le_mul_of_nonneg_right hle (by positivity)
  have hs2_shift : Summable (fun m : ℕ => (((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) * cSeq (m + 2)) * h ^ m) := by
    have hdom : Summable (fun m : ℕ => ((m : ℝ) ^ 2 + 4 * (m : ℝ) + 4) * |h| ^ m) := by
      have hA := summable_nat_sq_mul_pow (abs_nonneg h) hh
      have hB := (summable_nat_mul_pow (abs_nonneg h) hh).mul_left 4
      have hC := (summable_geometric_of_lt_one (abs_nonneg h) hh).mul_left 4
      convert (hA.add hB).add hC using 1
      ext m; ring
    refine Summable.of_norm_bounded hdom ?_
    intro m
    rw [Real.norm_eq_abs]
    have hkm : (0 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) - 1 := by push_cast; linarith
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg hkm,
      abs_of_nonneg (cSeq_nonneg _), abs_pow]
    have hc1 := cSeq_le_one (m + 2)
    have hc0 := cSeq_nonneg (m + 2)
    have hp0 : 0 ≤ |h| ^ m := by positivity
    have hle : ((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) * cSeq (m + 2) ≤
        (m : ℝ) ^ 2 + 4 * (m : ℝ) + 4 := by
      push_cast
      nlinarith
    exact mul_le_mul_of_nonneg_right hle hp0
  have hsum_g2 : Summable (fun m : ℕ => ((m : ℝ) * ((m : ℝ) - 1) * cSeq m) * h ^ (m - 2)) := by
    rw [← summable_nat_add_iff 2]
    simpa using hs2_shift
  have hg2_eq : gDeriv2 h = -(∑' m : ℕ, (((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) * cSeq (m + 2)) * h ^ m) := by
    unfold gDeriv2
    congr 1
    rw [hsum_g2.tsum_eq_zero_add]
    have hsum1 : Summable (fun m : ℕ => (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) * cSeq (m + 1)) * h ^ (m + 1 - 2)) :=
      (summable_nat_add_iff 1).mpr hsum_g2
    rw [hsum1.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_one, sub_self, mul_zero]
    refine tsum_congr fun m => ?_
    simp [show m + 1 + 1 = m + 2 by omega]
  have hh2_g2 : h ^ 2 * gDeriv2 h = -(∑' m : ℕ, ((m : ℝ) * ((m : ℝ) - 1) * cSeq m) * h ^ m) := by
    unfold gDeriv2
    rw [mul_neg, ← tsum_mul_left]
    congr 1
    have hEq : (fun m : ℕ => h ^ 2 * (((m : ℝ) * ((m : ℝ) - 1) * cSeq m) * h ^ (m - 2))) =
        (fun m : ℕ => ((m : ℝ) * ((m : ℝ) - 1) * cSeq m) * h ^ m) := by
      ext m
      rcases m with _ | _ | k
      · simp
      · simp
      · simp only [show k + 2 - 2 = k by omega]
        rw [pow_add]
        ring
    rw [hEq]
  have hh_g1 : h * gDeriv h = -(∑' m : ℕ, ((m : ℝ) * cSeq m) * h ^ m) := by
    unfold gDeriv
    rw [mul_neg, ← tsum_mul_left]
    congr 1
    have hEq : (fun m : ℕ => h * (((m : ℝ) * cSeq m) * h ^ (m - 1))) =
        (fun m : ℕ => ((m : ℝ) * cSeq m) * h ^ m) := by
      ext m
      cases m with
      | zero => simp
      | succ k =>
        simp only [Nat.add_sub_cancel, pow_succ]
        ring
    rw [hEq]
  have hcombine : (∑' m : ℕ, (((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) * cSeq (m + 2)) * h ^ m) -
      (∑' m : ℕ, ((m : ℝ) * ((m : ℝ) - 1) * cSeq m) * h ^ m) -
      (∑' m : ℕ, ((m : ℝ) * cSeq m) * h ^ m) +
      (1 / 9 : ℝ) * (∑' m : ℕ, cSeq m * h ^ m) = Real.sqrt 3 / 9 := by
    have h1 := ((hs2_shift.sub hs2).sub hs1).add (hs0.mul_left (1 / 9))
    rw [← tsum_mul_left, ← hs2_shift.tsum_sub hs2, ← (hs2_shift.sub hs2).tsum_sub hs1,
      ← ((hs2_shift.sub hs2).sub hs1).tsum_add (hs0.mul_left (1 / 9))]
    rw [h1.tsum_eq_zero_add]
    have hterm0 : (((0 + 2 : ℕ) : ℝ) * (((0 + 2 : ℕ) : ℝ) - 1) * cSeq (0 + 2)) * h ^ 0 -
        ((0 : ℝ) * ((0 : ℝ) - 1) * cSeq 0) * h ^ 0 - ((0 : ℝ) * cSeq 0) * h ^ 0 +
        (1 / 9 : ℝ) * (cSeq 0 * h ^ 0) = Real.sqrt 3 / 9 := by
      simp [cSeq]
      ring
    have hrest : (fun m : ℕ =>
        (((m + 1 + 2 : ℕ) : ℝ) * (((m + 1 + 2 : ℕ) : ℝ) - 1) * cSeq (m + 1 + 2)) * h ^ (m + 1) -
        (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) * cSeq (m + 1)) * h ^ (m + 1) -
        (((m + 1 : ℕ) : ℝ) * cSeq (m + 1)) * h ^ (m + 1) +
        (1 / 9 : ℝ) * (cSeq (m + 1) * h ^ (m + 1))) = fun _ => 0 := by
      ext m
      have hrec := cSeq_rec (m + 1) (by omega)
      have hcast : (((m + 1 + 2 : ℕ) : ℝ) * (((m + 1 + 2 : ℕ) : ℝ) - 1)) =
          (((m + 1 : ℕ) : ℝ) + 1) * (((m + 1 : ℕ) : ℝ) + 2) := by push_cast; ring
      rw [hcast]
      have hrec' : ((((m + 1 : ℕ) : ℝ) + 1) * (((m + 1 : ℕ) : ℝ) + 2)) * cSeq (m + 1 + 2) =
          ((((m + 1 : ℕ) : ℝ)) ^ 2 - 1 / 9) * cSeq (m + 1) := by
        simpa [Nat.cast_add, Nat.cast_one] using hrec
      linear_combination h ^ (m + 1) * hrec'
    rw [hrest, tsum_zero, add_zero]
    simpa using hterm0
  have h1 : (1 - h ^ 2) * gDeriv2 h = gDeriv2 h - h ^ 2 * gDeriv2 h := by ring
  rw [h1, hh2_g2, hg2_eq, hh_g1]
  unfold gFun
  linarith [hcombine]

private lemma gFun_zero : gFun 0 = Real.sqrt 3 := by
  unfold gFun
  have hzero : (fun m : ℕ => cSeq m * (0 : ℝ) ^ m) = fun _ => 0 := by
    ext m
    cases m with
    | zero => simp [cSeq]
    | succ k => simp [zero_pow (Nat.succ_ne_zero k)]
  rw [hzero, tsum_zero, sub_zero]

private lemma gDeriv_zero : gDeriv 0 = -(1 / 3) := by
  unfold gDeriv
  congr 1
  rw [tsum_eq_single 1]
  · simp [cSeq]
  · intro m hm
    cases m with
    | zero => simp
    | succ k => simp [zero_pow (by omega : k ≠ 0)]

private lemma gFun_sin_eq {θ : ℝ} (hθ : |θ| < Real.pi / 2) :
    gFun (Real.sin θ) = 2 * Real.cos (Real.pi / 6 + θ / 3) := by
  let w : ℝ → ℝ := fun t => gFun (Real.sin t) - 2 * Real.cos (Real.pi / 6 + t / 3)
  let w' : ℝ → ℝ := fun t => Real.cos t * gDeriv (Real.sin t) + (2 / 3) * Real.sin (Real.pi / 6 + t / 3)
  let E : ℝ → ℝ := fun t => (w' t) ^ 2 + (w t) ^ 2 / 9
  have hsin_lt : ∀ t ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), |Real.sin t| < 1 := by
    intro t ht
    rw [abs_lt]
    constructor
    · have := Real.strictMonoOn_sin (Set.mem_Icc.mpr ⟨le_rfl, by linarith [Real.pi_pos]⟩)
        (Set.mem_Icc.mpr ⟨ht.1.le, ht.2.le⟩) ht.1
      simpa [Real.sin_neg, Real.sin_pi_div_two] using this
    · have := Real.strictMonoOn_sin (Set.mem_Icc.mpr ⟨ht.1.le, ht.2.le⟩)
        (Set.mem_Icc.mpr ⟨by linarith [Real.pi_pos], le_rfl⟩) ht.2
      simpa [Real.sin_pi_div_two] using this
  have hw_deriv : ∀ t ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), HasDerivAt w (w' t) t := by
    intro t ht
    have hsin := hsin_lt t ht
    have h1 : HasDerivAt (fun x => gFun (Real.sin x)) (gDeriv (Real.sin t) * Real.cos t) t :=
      (hasDerivAt_gFun hsin).comp t (Real.hasDerivAt_sin t)
    have h2 : HasDerivAt (fun x => 2 * Real.cos (Real.pi / 6 + x / 3))
        (2 * (-Real.sin (Real.pi / 6 + t / 3) * (1 / 3))) t := by
      have ha : HasDerivAt (fun x => Real.pi / 6 + x / 3) (1 / 3) t := by
        simpa using ((hasDerivAt_id t).div_const 3).const_add (Real.pi / 6)
      exact ((Real.hasDerivAt_cos _).comp t ha).const_mul 2
    have h3 : gDeriv (Real.sin t) * Real.cos t - 2 * (-Real.sin (Real.pi / 6 + t / 3) * (1 / 3)) = w' t := by
      dsimp only [w']; ring
    rw [← h3]
    exact h1.sub h2
  have hw'_deriv : ∀ t ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2),
      HasDerivAt w' (-(w t) / 9) t := by
    intro t ht
    have hsin := hsin_lt t ht
    have h1 : HasDerivAt (fun x => Real.cos x * gDeriv (Real.sin x))
        ((-Real.sin t) * gDeriv (Real.sin t) + Real.cos t * (gDeriv2 (Real.sin t) * Real.cos t)) t :=
      (Real.hasDerivAt_cos t).mul ((hasDerivAt_gDeriv hsin).comp t (Real.hasDerivAt_sin t))
    have h2 : HasDerivAt (fun x => (2 / 3) * Real.sin (Real.pi / 6 + x / 3))
        ((2 / 3) * (Real.cos (Real.pi / 6 + t / 3) * (1 / 3))) t := by
      have ha : HasDerivAt (fun x => Real.pi / 6 + x / 3) (1 / 3) t := by
        simpa using ((hasDerivAt_id t).div_const 3).const_add (Real.pi / 6)
      exact ((Real.hasDerivAt_sin _).comp t ha).const_mul (2 / 3)
    have hode := gFun_ode hsin
    have hcs : Real.cos t ^ 2 = 1 - Real.sin t ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq t]
    have h3 : (-Real.sin t * gDeriv (Real.sin t) + Real.cos t * (gDeriv2 (Real.sin t) * Real.cos t)) +
        (2 / 3) * (Real.cos (Real.pi / 6 + t / 3) * (1 / 3)) = -(w t) / 9 := by
      dsimp only [w]
      linear_combination hode + gDeriv2 (Real.sin t) * hcs
    rw [← h3]
    exact h1.add h2
  have hE_deriv : ∀ t ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), HasDerivAt E 0 t := by
    intro t ht
    have h1 := ((hw'_deriv t ht).pow 2).add (((hw_deriv t ht).pow 2).div_const 9)
    have h2 : ((2 : ℕ) : ℝ) * w' t ^ (2 - 1) * (-w t / 9) + ((2 : ℕ) : ℝ) * w t ^ (2 - 1) * w' t / 9 = 0 := by
      norm_num; ring
    rw [← h2]
    exact h1
  have hE_const : E θ = E 0 := by
    rcases lt_trichotomy θ 0 with hlt | rfl | hgt
    · have hsub : Set.Icc θ 0 ⊆ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
        intro x hx; exact ⟨by linarith [(abs_lt.mp hθ).1, hx.1], by linarith [hx.2, Real.pi_pos]⟩
      have hcont : ContinuousOn E (Set.Icc θ 0) :=
        fun x hx => (hE_deriv x (hsub hx)).continuousAt.continuousWithinAt
      have hdiff : DifferentiableOn ℝ E (Set.Ioo θ 0) :=
        fun x hx => (hE_deriv x (hsub ⟨hx.1.le, hx.2.le⟩)).differentiableAt.differentiableWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope E hlt hcont hdiff
      have hc0 : deriv E c = 0 := (hE_deriv c (hsub ⟨hc.1.le, hc.2.le⟩)).deriv
      rw [hc0] at hslope
      have hne : (0 : ℝ) - θ ≠ 0 := by linarith
      have hnum : E 0 - E θ = 0 := by
        have := (div_eq_zero_iff.mp hslope.symm).resolve_right hne
        exact this
      linarith
    · rfl
    · have hsub : Set.Icc 0 θ ⊆ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
        intro x hx; exact ⟨by linarith [hx.1, Real.pi_pos], by linarith [(abs_lt.mp hθ).2, hx.2]⟩
      have hcont : ContinuousOn E (Set.Icc 0 θ) :=
        fun x hx => (hE_deriv x (hsub hx)).continuousAt.continuousWithinAt
      have hdiff : DifferentiableOn ℝ E (Set.Ioo 0 θ) :=
        fun x hx => (hE_deriv x (hsub ⟨hx.1.le, hx.2.le⟩)).differentiableAt.differentiableWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope E hgt hcont hdiff
      have hc0 : deriv E c = 0 := (hE_deriv c (hsub ⟨hc.1.le, hc.2.le⟩)).deriv
      rw [hc0] at hslope
      have hne : θ - 0 ≠ 0 := by linarith
      have hnum : E θ - E 0 = 0 := (div_eq_zero_iff.mp hslope.symm).resolve_right hne
      linarith
  have hw0 : w 0 = 0 := by
    dsimp [w]
    rw [Real.sin_zero, gFun_zero, zero_div, add_zero, Real.cos_pi_div_six]
    ring
  have hw'0 : w' 0 = 0 := by
    dsimp [w']
    rw [Real.cos_zero, Real.sin_zero, gDeriv_zero, zero_div, add_zero, Real.sin_pi_div_six]
    ring
  have hE0 : E 0 = 0 := by dsimp [E]; rw [hw0, hw'0]; ring
  have hEθ : E θ = 0 := hE_const.trans hE0
  have hwθ : w θ = 0 := by
    dsimp [E] at hEθ
    nlinarith [sq_nonneg (w' θ), sq_nonneg (w θ)]
  dsimp [w] at hwθ
  linarith

private lemma gFun_phi_eq {q : ℝ} (hq1 : 1 < q) (hq2 : q < 2) :
    gFun (phi q) = q := by
  have hmem := phi_mem_Ioo hq1 hq2
  let θ : ℝ := Real.arcsin (phi q)
  have hθ : |θ| < Real.pi / 2 := by
    rw [abs_lt]
    exact ⟨(Real.neg_pi_div_two_lt_arcsin).mpr hmem.1, (Real.arcsin_lt_pi_div_two).mpr hmem.2⟩
  have hsinθ : Real.sin θ = phi q := Real.sin_arcsin hmem.1.le hmem.2.le
  have hg : gFun (phi q) = 2 * Real.cos (Real.pi / 6 + θ / 3) := by
    rw [← hsinθ]
    exact gFun_sin_eq hθ
  let q' : ℝ := 2 * Real.cos (Real.pi / 6 + θ / 3)
  have hq'_phi : phi q' = phi q := by
    change (3 * q' - q' ^ 3) / 2 = phi q
    dsimp only [q']
    have hcos3 := Real.cos_three_mul (Real.pi / 6 + θ / 3)
    have hangle : 3 * (Real.pi / 6 + θ / 3) = θ + Real.pi / 2 := by ring
    rw [hangle, Real.cos_add_pi_div_two] at hcos3
    rw [hsinθ] at hcos3
    linarith
  have hq'_mem : q' ∈ Set.Icc (1 : ℝ) 2 := by
    dsimp [q']
    have hα_lo : 0 < Real.pi / 6 + θ / 3 := by linarith [(abs_lt.mp hθ).1, Real.pi_pos]
    have hα_hi : Real.pi / 6 + θ / 3 < Real.pi / 3 := by linarith [(abs_lt.mp hθ).2, Real.pi_pos]
    have hc_lo : Real.cos (Real.pi / 3) ≤ Real.cos (Real.pi / 6 + θ / 3) :=
      Real.cos_le_cos_of_nonneg_of_le_pi hα_lo.le (by linarith [Real.pi_pos]) hα_hi.le
    have hc_hi : Real.cos (Real.pi / 6 + θ / 3) ≤ 1 := Real.cos_le_one _
    rw [Real.cos_pi_div_three] at hc_lo
    constructor <;> linarith
  have hq_mem : q ∈ Set.Icc (1 : ℝ) 2 := ⟨hq1.le, hq2.le⟩
  have heq : q' = q := phi_strictAntiOn.injOn hq'_mem hq_mem hq'_phi
  rw [hg]
  exact heq

private lemma summable_cSeq : Summable cSeq := by
  refine summable_of_sum_le (c := Real.sqrt 3 - 1) cSeq_nonneg ?_
  intro u
  have hbound : ∀ t : ℝ, 0 < t → t < 1 → ∑ m ∈ u, cSeq m * t ^ m ≤ Real.sqrt 3 - 1 := by
    intro t ht0 ht1
    have ht_abs : |t| < 1 := by rwa [abs_of_pos ht0]
    have hsum := summable_cSeq_pow ht_abs
    have hle : ∑ m ∈ u, cSeq m * t ^ m ≤ ∑' m : ℕ, cSeq m * t ^ m :=
      hsum.sum_le_tsum u (fun m _ => mul_nonneg (cSeq_nonneg m) (pow_nonneg ht0.le m))
    have hgt1 : 1 ≤ gFun t := by
      let θ : ℝ := Real.arcsin t
      have hθ : |θ| < Real.pi / 2 := by
        rw [abs_lt]
        exact ⟨(Real.neg_pi_div_two_lt_arcsin).mpr (by linarith),
          (Real.arcsin_lt_pi_div_two).mpr ht1⟩
      have hsinθ : Real.sin θ = t := Real.sin_arcsin (by linarith) ht1.le
      rw [← hsinθ, gFun_sin_eq hθ]
      have hα_lo : 0 ≤ Real.pi / 6 + θ / 3 := by linarith [(abs_lt.mp hθ).1, Real.pi_pos]
      have hα_hi : Real.pi / 6 + θ / 3 ≤ Real.pi / 3 := by linarith [(abs_lt.mp hθ).2, Real.pi_pos]
      have hc := Real.cos_le_cos_of_nonneg_of_le_pi hα_lo (by linarith [Real.pi_pos]) hα_hi
      rw [Real.cos_pi_div_three] at hc
      linarith
    unfold gFun at hgt1
    linarith
  have htend : Tendsto (fun t : ℝ => ∑ m ∈ u, cSeq m * t ^ m) (nhdsWithin 1 (Set.Iio 1))
      (nhds (∑ m ∈ u, cSeq m)) := by
    have hcont : Continuous (fun t : ℝ => ∑ m ∈ u, cSeq m * t ^ m) :=
      continuous_finsetSum u (fun m _ => continuous_const.mul (continuous_pow m))
    simpa using (hcont.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with t ht
  exact hbound t ht.1 ht.2

private lemma tsum_cSeq_eq : ∑' m : ℕ, cSeq m = Real.sqrt 3 - 1 := by
  have htend1 : Tendsto (fun t : ℝ => ∑' m : ℕ, cSeq m * t ^ m) (nhdsWithin 1 (Set.Iio 1))
      (nhds (∑' m : ℕ, cSeq m)) := by
    refine tendsto_tsum_of_dominated_convergence summable_cSeq ?_ ?_
    · intro m
      have hcont : Continuous (fun t : ℝ => cSeq m * t ^ m) :=
        continuous_const.mul (continuous_pow m)
      simpa using (hcont.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with t ht m
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cSeq_nonneg m), abs_pow, abs_of_pos ht.1]
      have hpow : t ^ m ≤ 1 := pow_le_one₀ ht.1.le ht.2.le
      have hc0 := cSeq_nonneg m
      nlinarith
  have htend2 : Tendsto (fun t : ℝ => Real.sqrt 3 - 2 * Real.cos (Real.pi / 6 + Real.arcsin t / 3))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (Real.sqrt 3 - 1)) := by
    have hcont : Continuous (fun t : ℝ => Real.sqrt 3 - 2 * Real.cos (Real.pi / 6 + Real.arcsin t / 3)) :=
      continuous_const.sub (continuous_const.mul
        (Real.continuous_cos.comp (continuous_const.add (Real.continuous_arcsin.div_const 3))))
    have hval : Real.sqrt 3 - 2 * Real.cos (Real.pi / 6 + Real.arcsin 1 / 3) = Real.sqrt 3 - 1 := by
      rw [Real.arcsin_one]
      have hangle : Real.pi / 6 + Real.pi / 2 / 3 = Real.pi / 3 := by ring
      rw [hangle, Real.cos_pi_div_three]
      ring
    rw [← hval]
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hev : (fun t : ℝ => ∑' m : ℕ, cSeq m * t ^ m) =ᶠ[nhdsWithin 1 (Set.Iio 1)]
      (fun t : ℝ => Real.sqrt 3 - 2 * Real.cos (Real.pi / 6 + Real.arcsin t / 3)) := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with t ht
    have hθ : |Real.arcsin t| < Real.pi / 2 := by
      rw [abs_lt]
      exact ⟨(Real.neg_pi_div_two_lt_arcsin).mpr (by linarith [ht.1]),
        (Real.arcsin_lt_pi_div_two).mpr ht.2⟩
    have hsin : Real.sin (Real.arcsin t) = t := Real.sin_arcsin (by linarith [ht.1]) ht.2.le
    have hg := gFun_sin_eq hθ
    rw [hsin] at hg
    unfold gFun at hg
    linarith
  exact tendsto_nhds_unique htend1 (htend2.congr' hev.symm)

private lemma hadamard_pow_posSemidef {H : FaceMatrix} (hH : H.PosSemidef) :
    ∀ m : ℕ, (Matrix.of (fun i j => (H i j) ^ m) : FaceMatrix).PosSemidef
  | 0 => by
    have h1 : (Matrix.of (fun _ _ : Fin 4 => (1 : ℝ))).PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
      · ext i j; simp
      · intro x
        have hval : star x ⬝ᵥ (Matrix.of (fun _ _ : Fin 4 => (1 : ℝ))).mulVec x =
            (∑ i : Fin 4, x i) ^ 2 := by
          simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four]
          ring
        rw [hval]
        positivity
    simpa using h1
  | m + 1 => by
    have ih := hadamard_pow_posSemidef hH m
    have heq : (Matrix.of (fun i j => (H i j) ^ (m + 1)) : FaceMatrix) =
        (Matrix.of (fun i j => (H i j) ^ m) : FaceMatrix) ⊙ H := by
      ext i j
      simp [pow_succ]
    rw [heq]
    exact ih.hadamard hH

private lemma K_neg_def_on_perp (K : FaceMatrix) (hd : ∀ i, K i i = 1)
    (ho : ∀ i j, i ≠ j → 1 < K i j ∧ K i j < 2)
    (hp : (normalGram K).PosSemidef) (hr : (normalGram K).rank = 3)
    (S : Fin 4 → ℝ) (hS : ∀ i, 0 < S i) (hker : (normalGram K).mulVec S = 0)
    (z : Fin 4 → ℝ) (hz_ne : z ≠ 0) (hz_sum : ∑ i : Fin 4, z i = 0) :
    z ⬝ᵥ K.mulVec z < 0 := by
  let H := normalGram K
  have hK_entry : ∀ i j : Fin 4, K i j = Real.sqrt 3 - ∑' m : ℕ, cSeq m * (H i j) ^ m := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have hH1 : H i i = 1 := by simp [H, normalGram, hd]; norm_num
      rw [hd i, hH1]
      simp only [one_pow, mul_one, tsum_cSeq_eq]
      ring
    · have h1 := (ho i j hij).1
      have h2 := (ho i j hij).2
      have hg := gFun_phi_eq h1 h2
      simpa [H, normalGram_apply, gFun] using hg.symm
  have hsum_ij : ∀ i j : Fin 4, Summable (fun m : ℕ => cSeq m * (z i * (H i j) ^ m * z j)) := by
    intro i j
    have habs : |H i j| ≤ 1 := by
      by_cases hij : i = j
      · subst hij; simp [H, normalGram, hd]; norm_num
      · have hm := phi_mem_Ioo (ho i j hij).1 (ho i j hij).2
        exact abs_le.mpr ⟨hm.1.le, hm.2.le⟩
    refine Summable.of_norm_bounded (summable_cSeq.mul_left (|z i| * |z j|)) ?_
    intro m
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (cSeq_nonneg m), abs_pow]
    have hpow : |H i j| ^ m ≤ 1 := pow_le_one₀ (abs_nonneg _) habs
    have hc0 := cSeq_nonneg m
    have hz0 : 0 ≤ |z i| * |z j| := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hpow hz0]
  have hsum_quad : Summable (fun m : ℕ => cSeq m * (z ⬝ᵥ (Matrix.of (fun i j => (H i j) ^ m)).mulVec z)) := by
    have hfin : Summable (fun m : ℕ => ∑ i : Fin 4, ∑ j : Fin 4, cSeq m * (z i * (H i j) ^ m * z j)) :=
      summable_sum fun i _ => summable_sum fun j _ => hsum_ij i j
    have hEq : (fun m : ℕ => ∑ i : Fin 4, ∑ j : Fin 4, cSeq m * (z i * (H i j) ^ m * z j)) =
        (fun m : ℕ => cSeq m * (z ⬝ᵥ (Matrix.of (fun i j => (H i j) ^ m)).mulVec z)) := by
      ext m
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rwa [← hEq]
  have hquad_eq : z ⬝ᵥ K.mulVec z =
      -(∑' m : ℕ, cSeq m * (z ⬝ᵥ (Matrix.of (fun i j => (H i j) ^ m)).mulVec z)) := by
    have h1 : z ⬝ᵥ K.mulVec z = ∑ i : Fin 4, ∑ j : Fin 4, z i * K i j * z j := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h1]
    have h2 : ∑ i : Fin 4, ∑ j : Fin 4, z i * K i j * z j =
        Real.sqrt 3 * (∑ i : Fin 4, z i) ^ 2 -
          ∑ i : Fin 4, ∑ j : Fin 4, ∑' m : ℕ, cSeq m * (z i * (H i j) ^ m * z j) := by
      have hterm : ∀ i j : Fin 4, z i * K i j * z j =
          Real.sqrt 3 * (z i * z j) - ∑' m : ℕ, cSeq m * (z i * (H i j) ^ m * z j) := by
        intro i j
        rw [hK_entry i j]
        have hscale : z i * (∑' m : ℕ, cSeq m * (H i j) ^ m) * z j =
            ∑' m : ℕ, cSeq m * (z i * (H i j) ^ m * z j) := by
          rw [mul_comm (z i), mul_assoc, ← tsum_mul_right]
          congr 1; ext m; ring
        linarith [show z i * (Real.sqrt 3 - ∑' m : ℕ, cSeq m * (H i j) ^ m) * z j =
            Real.sqrt 3 * (z i * z j) - z i * (∑' m : ℕ, cSeq m * (H i j) ^ m) * z j by ring]
      simp_rw [hterm, Finset.sum_sub_distrib]
      congr 1
      simp only [Fin.sum_univ_four]
      ring
    rw [h2, hz_sum, sq, mul_zero, mul_zero, zero_sub]
    congr 1
    calc ∑ i : Fin 4, ∑ j : Fin 4, ∑' m : ℕ, cSeq m * (z i * (H i j) ^ m * z j)
        = ∑ i : Fin 4, ∑' m : ℕ, ∑ j : Fin 4, cSeq m * (z i * (H i j) ^ m * z j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          exact (Summable.tsum_finsetSum (fun j _ => hsum_ij i j)).symm
      _ = ∑' m : ℕ, ∑ i : Fin 4, ∑ j : Fin 4, cSeq m * (z i * (H i j) ^ m * z j) :=
          (Summable.tsum_finsetSum (fun i _ => summable_sum fun j _ => hsum_ij i j)).symm
      _ = ∑' m : ℕ, cSeq m * (z ⬝ᵥ (Matrix.of (fun i j => (H i j) ^ m)).mulVec z) := by
          congr 1
          ext m
          simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hterm_nonneg : ∀ m : ℕ, 0 ≤ cSeq m * (z ⬝ᵥ (Matrix.of (fun i j => (H i j) ^ m)).mulVec z) := by
    intro m
    refine mul_nonneg (cSeq_nonneg m) ?_
    have hpsd := (hadamard_pow_posSemidef hp m).dotProduct_mulVec_nonneg z
    simpa using hpsd
  have hle_m1 : cSeq 1 * (z ⬝ᵥ H.mulVec z) ≤
      ∑' m : ℕ, cSeq m * (z ⬝ᵥ (Matrix.of (fun i j => (H i j) ^ m)).mulVec z) := by
    have h1 := hsum_quad.le_tsum 1 (fun m _ => hterm_nonneg m)
    have hEq1 : (Matrix.of (fun i j => (H i j) ^ 1) : FaceMatrix) = H := by
      ext i j; simp
    rwa [hEq1] at h1
  have hHz_pos : 0 < z ⬝ᵥ H.mulVec z := by
    have hnn : 0 ≤ z ⬝ᵥ H.mulVec z := by simpa using hp.dotProduct_mulVec_nonneg z
    refine lt_of_le_of_ne hnn ?_
    intro hzero
    have hHz0 : H.mulVec z = 0 := (hp.dotProduct_mulVec_zero_iff z).mp (by simpa using hzero.symm)
    have hS_ne : S ≠ 0 := fun h => by have := hS 0; simp [h] at this
    obtain ⟨c, hc⟩ := ker_eq_span_of_rank_three H hr S hS_ne hker z hHz0
    have hsum_c : c * ∑ i : Fin 4, S i = 0 := by
      have : ∑ i : Fin 4, z i = c * ∑ i : Fin 4, S i := by
        simp only [hc, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      linarith
    have hS_sum : 0 < ∑ i : Fin 4, S i := Finset.sum_pos (fun i _ => hS i) Finset.univ_nonempty
    have hc0 : c = 0 := by nlinarith
    exact hz_ne (by rw [hc, hc0, zero_smul])
  have hc1_pos : (0 : ℝ) < cSeq 1 := cSeq_pos 1 le_rfl
  linarith [mul_pos hc1_pos hHz_pos]

-- ### Section 3: Computable Integer Polynomial and Bernstein Positivity Toolkit

private abbrev Poly1 := List ℤ

private def p1Eval (p : Poly1) (x : ℝ) : ℝ :=
  p.foldr (fun c acc => (c : ℝ) + x * acc) 0

private def p1Add : Poly1 → Poly1 → Poly1
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: p1Add p q

private def p1Neg (p : Poly1) : Poly1 := p.map (- ·)

private def p1Sub (p q : Poly1) : Poly1 := p1Add p (p1Neg q)

private def p1Scale (c : ℤ) (p : Poly1) : Poly1 :=
  if c = 0 then [] else p.map (c * ·)

private def p1Mul : Poly1 → Poly1 → Poly1
  | [], _ => []
  | a :: p, q => p1Add (p1Scale a q) (0 :: p1Mul p q)

private def p1Pow (p : Poly1) : ℕ → Poly1
  | 0 => [1]
  | n + 1 => p1Mul p (p1Pow p n)

private def p1Trim (p : Poly1) : Poly1 :=
  (p.reverse.dropWhile (· == 0)).reverse

private lemma p1Eval_nil (x : ℝ) : p1Eval [] x = 0 := rfl

private lemma p1Eval_cons (a : ℤ) (p : Poly1) (x : ℝ) :
    p1Eval (a :: p) x = (a : ℝ) + x * p1Eval p x := rfl

private lemma p1Eval_add (p q : Poly1) (x : ℝ) :
    p1Eval (p1Add p q) x = p1Eval p x + p1Eval q x := by
  induction p generalizing q with
  | nil => simp [p1Add, p1Eval_nil]
  | cons a p ih =>
    cases q with
    | nil => simp [p1Add, p1Eval_nil]
    | cons b q =>
      simp only [p1Add, p1Eval_cons, Int.cast_add, ih]
      ring

private lemma p1Eval_neg (p : Poly1) (x : ℝ) : p1Eval (p1Neg p) x = -(p1Eval p x) := by
  induction p with
  | nil => simp [p1Neg, p1Eval_nil]
  | cons a p ih =>
    rw [p1Neg, List.map_cons, p1Eval_cons, Int.cast_neg, p1Eval_cons]
    have : p1Eval (List.map (fun x => -x) p) x = -(p1Eval p x) := ih
    rw [this]
    ring

private lemma p1Eval_sub (p q : Poly1) (x : ℝ) :
    p1Eval (p1Sub p q) x = p1Eval p x - p1Eval q x := by
  rw [p1Sub, p1Eval_add, p1Eval_neg, sub_eq_add_neg]

private lemma p1Eval_scale (c : ℤ) (p : Poly1) (x : ℝ) :
    p1Eval (p1Scale c p) x = (c : ℝ) * p1Eval p x := by
  unfold p1Scale
  split_ifs with hc
  · subst hc; simp [p1Eval_nil]
  · induction p with
    | nil => simp [p1Eval_nil]
    | cons a p ih =>
      simp only [List.map_cons, p1Eval_cons, Int.cast_mul, ih]
      ring

private lemma p1Eval_mul (p q : Poly1) (x : ℝ) :
    p1Eval (p1Mul p q) x = p1Eval p x * p1Eval q x := by
  induction p with
  | nil => simp [p1Mul, p1Eval_nil]
  | cons a p ih =>
    simp only [p1Mul, p1Eval_add, p1Eval_scale, p1Eval_cons, ih, Int.cast_zero, zero_add]
    ring

private lemma p1Eval_pow (p : Poly1) (n : ℕ) (x : ℝ) :
    p1Eval (p1Pow p n) x = (p1Eval p x) ^ n := by
  induction n with
  | zero => simp [p1Pow, p1Eval_cons, p1Eval_nil]
  | succ n ih => simp [p1Pow, p1Eval_mul, ih, pow_succ']

private lemma p1Eval_append (p q : Poly1) (x : ℝ) :
    p1Eval (p ++ q) x = p1Eval p x + x ^ p.length * p1Eval q x := by
  induction p with
  | nil => simp [p1Eval_nil]
  | cons a p ih =>
    simp only [List.cons_append, p1Eval_cons, List.length_cons, ih, pow_succ']
    ring

private lemma p1Eval_trim (p : Poly1) (x : ℝ) : p1Eval (p1Trim p) x = p1Eval p x := by
  unfold p1Trim
  have hdrop : ∀ l : List ℤ, p1Eval (l.dropWhile (· == 0)).reverse x = p1Eval l.reverse x := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      by_cases ha : a = 0
      · subst ha
        simp only [List.dropWhile_cons, beq_self_eq_true, ↓reduceIte, List.reverse_cons,
          p1Eval_append, p1Eval_cons, p1Eval_nil, Int.cast_zero, mul_zero, add_zero]
        exact ih
      · have hne : (a == 0) = false := beq_false_of_ne ha
        simp [hne]
  simpa [List.reverse_reverse] using hdrop p.reverse

private lemma p1Eval_eq_sum (p : Poly1) (x : ℝ) :
    p1Eval p x = ∑ i ∈ Finset.range p.length, ((p.getD i 0 : ℤ) : ℝ) * x ^ i := by
  induction p with
  | nil => simp [p1Eval_nil]
  | cons a p ih =>
    rw [p1Eval_cons, ih, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, pow_zero, mul_one, List.getD_cons_succ, Finset.mul_sum]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by rw [pow_succ']; ring

/-- Exact integer scaled Bernstein expansion on `[0, 1]` of degree `n`:
`p1Eval p x = ∑ i ≤ n, (bern1Coeff n p i : ℝ) * x ^ i * (1 - x) ^ (n - i)`. -/
private def bern1Coeff (n : ℕ) (p : Poly1) (i : ℕ) : ℤ :=
  (List.range (i + 1)).foldl
    (fun acc a => acc + p.getD a 0 * ((Nat.choose (n - a) (i - a) : ℕ) : ℤ)) 0

private lemma foldl_add_eq_sum {α : Type*} (l : List α) (f : α → ℤ) (init : ℤ) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    ring

private lemma list_range_map_sum {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

private lemma bern1Coeff_eq_sum (n : ℕ) (p : Poly1) (i : ℕ) :
    (bern1Coeff n p i : ℝ) =
      ∑ a ∈ Finset.range (i + 1), ((p.getD a 0 : ℤ) : ℝ) * ((Nat.choose (n - a) (i - a) : ℕ) : ℝ) := by
  unfold bern1Coeff
  rw [foldl_add_eq_sum, zero_add, list_range_map_sum]
  push_cast
  rfl

private lemma pow_eq_bern_sum (n a : ℕ) (ha : a ≤ n) (x : ℝ) :
    x ^ a = ∑ i ∈ Finset.Icc a n, ((Nat.choose (n - a) (i - a) : ℕ) : ℝ) * x ^ i * (1 - x) ^ (n - i) := by
  have hpow : (x + (1 - x)) ^ (n - a) = 1 := by ring_nf
  have hbin := add_pow x (1 - x) (n - a)
  rw [hpow] at hbin
  have h1 : x ^ a = ∑ j ∈ Finset.range (n - a + 1),
      ((Nat.choose (n - a) j : ℕ) : ℝ) * x ^ (a + j) * (1 - x) ^ (n - a - j) := by
    calc x ^ a = x ^ a * 1 := (mul_one _).symm
      _ = x ^ a * ∑ j ∈ Finset.range (n - a + 1),
            x ^ j * (1 - x) ^ (n - a - j) * ((Nat.choose (n - a) j : ℕ) : ℝ) := by rw [← hbin]
      _ = ∑ j ∈ Finset.range (n - a + 1),
            ((Nat.choose (n - a) j : ℕ) : ℝ) * x ^ (a + j) * (1 - x) ^ (n - a - j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by rw [pow_add]; ring
  rw [h1]
  refine Finset.sum_bij (fun j _ => a + j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_Icc]
    omega
  · intro j₁ _ j₂ _ h; omega
  · intro i hi
    rw [Finset.mem_Icc] at hi
    exact ⟨i - a, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j _
    simp [show a + j - a = j by omega, show n - (a + j) = n - a - j by omega]

private lemma p1Eval_eq_bern1_sum (n : ℕ) (p : Poly1) (hlen : p.length ≤ n + 1) (x : ℝ) :
    p1Eval p x = ∑ i ∈ Finset.range (n + 1), (bern1Coeff n p i : ℝ) * x ^ i * (1 - x) ^ (n - i) := by
  rw [p1Eval_eq_sum]
  have hpad : ∑ a ∈ Finset.range p.length, ((p.getD a 0 : ℤ) : ℝ) * x ^ a =
      ∑ a ∈ Finset.range (n + 1), ((p.getD a 0 : ℤ) : ℝ) * x ^ a := by
    refine Finset.sum_subset (Finset.range_mono hlen) fun a _ ha => ?_
    rw [Finset.mem_range, not_lt] at ha
    have hnone : p[a]? = none := List.getElem?_eq_none ha
    simp [List.getD_eq_getElem?_getD, hnone]
  rw [hpad]
  have hstep1 : ∑ a ∈ Finset.range (n + 1), ((p.getD a 0 : ℤ) : ℝ) * x ^ a =
      ∑ a ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n + 1),
        if a ≤ i then ((p.getD a 0 : ℤ) : ℝ) * ((Nat.choose (n - a) (i - a) : ℕ) : ℝ) *
          x ^ i * (1 - x) ^ (n - i) else 0 := by
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mem_range] at ha
    rw [pow_eq_bern_sum n a (by omega) x, Finset.mul_sum]
    have hfilter : (Finset.range (n + 1)).filter (fun i => a ≤ i) = Finset.Icc a n := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
    rw [← Finset.sum_filter, hfilter]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hstep1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [bern1Coeff_eq_sum, Finset.sum_mul, Finset.sum_mul]
  have hfilter : (Finset.range (n + 1)).filter (fun a => a ≤ i) = Finset.range (i + 1) := by
    ext a; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [← Finset.sum_filter, hfilter]

/-- Shift `p(x)` to `D^d * p(a/D + (b - a)/D * u)` as an exact integer polynomial in `u`,
so `x = (a + (b - a) * u) / D` with `u ∈ [0, 1]` corresponds to `x ∈ [a/D, b/D]`. -/
private def p1Shift (p : Poly1) (a b D : ℤ) : Poly1 :=
  let d := p.length - 1
  (List.range p.length).foldl
    (fun acc k =>
      let c := p.getD k 0
      if c = 0 then acc
      else p1Add acc (p1Scale (c * D ^ (d - k)) (p1Pow [a, b - a] k)))
    []

private lemma p1Eval_shift (p : Poly1) (a b D : ℤ) (hD : (D : ℝ) ≠ 0) (u : ℝ) :
    p1Eval (p1Shift p a b D) u =
      (D : ℝ) ^ (p.length - 1) * p1Eval p (((a : ℝ) + ((b : ℝ) - (a : ℝ)) * u) / (D : ℝ)) := by
  unfold p1Shift
  set d := p.length - 1
  have hfold : ∀ (l : List ℕ) (init : Poly1),
      p1Eval (l.foldl (fun acc k =>
        let c := p.getD k 0
        if c = 0 then acc
        else p1Add acc (p1Scale (c * D ^ (d - k)) (p1Pow [a, b - a] k))) init) u =
      p1Eval init u + (l.map (fun k =>
        ((p.getD k 0 : ℤ) : ℝ) * (D : ℝ) ^ (d - k) * ((a : ℝ) + ((b : ℝ) - (a : ℝ)) * u) ^ k)).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons k l ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      split_ifs with hc
      · rw [hc]; simp
      · rw [p1Eval_add, p1Eval_scale, p1Eval_pow]
        have hlin : p1Eval [a, b - a] u = (a : ℝ) + ((b : ℝ) - (a : ℝ)) * u := by
          simp [p1Eval_cons, p1Eval_nil]; ring
        rw [hlin]
        push_cast
        ring
  rw [hfold, p1Eval_nil, zero_add, list_range_map_sum, p1Eval_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  have hkd : k ≤ d := by omega
  rw [div_pow]
  have hpowD : (D : ℝ) ^ d = (D : ℝ) ^ (d - k) * (D : ℝ) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hkd]
  rw [hpowD]
  have hDk : (D : ℝ) ^ k ≠ 0 := pow_ne_zero k hD
  field_simp [hDk]

private def p1BernAllPosOn (p : Poly1) (a b D : ℤ) : Bool :=
  let q := p1Shift p a b D
  let n := p.length - 1
  (q.length ≤ n + 1) && (List.range (n + 1)).all (fun i => decide (0 < bern1Coeff n q i))

private def p1BernAllNegOn (p : Poly1) (a b D : ℤ) : Bool :=
  p1BernAllPosOn (p1Neg p) a b D

private lemma p1Eval_pos_of_bern1 {p : Poly1} {a b D : ℤ}
    (hD : 0 < D) (hab : a < b)
    (hcert : p1BernAllPosOn p a b D = true)
    {x : ℝ} (hlo : (a : ℝ) / (D : ℝ) ≤ x) (hhi : x ≤ (b : ℝ) / (D : ℝ)) :
    0 < p1Eval p x := by
  unfold p1BernAllPosOn at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hcert
  rcases hcert with ⟨hlen, hall⟩
  set n := p.length - 1
  set q := p1Shift p a b D
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have habR : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
  let u : ℝ := ((D : ℝ) * x - (a : ℝ)) / ((b : ℝ) - (a : ℝ))
  have hu0 : 0 ≤ u := by
    dsimp [u]
    apply div_nonneg _ (sub_pos.mpr habR).le
    have := (div_le_iff₀ hDR).mp hlo
    linarith
  have hu1 : u ≤ 1 := by
    dsimp [u]
    rw [div_le_one (sub_pos.mpr habR)]
    have := (le_div_iff₀ hDR).mp hhi
    linarith
  have hx : ((a : ℝ) + ((b : ℝ) - (a : ℝ)) * u) / (D : ℝ) = x := by
    dsimp [u]
    have hba : (b : ℝ) - (a : ℝ) ≠ 0 := (sub_pos.mpr habR).ne'
    field_simp [hba, hDR.ne']
    ring
  have hshift := p1Eval_shift p a b D hDR.ne' u
  rw [hx] at hshift
  have hq_pos : 0 < p1Eval q u := by
    rw [p1Eval_eq_bern1_sum n q hlen u]
    have hnn : ∀ i ∈ Finset.range (n + 1), 0 ≤ (bern1Coeff n q i : ℝ) * u ^ i * (1 - u) ^ (n - i) := by
      intro i hi
      have hpos : (0 : ℝ) < (bern1Coeff n q i : ℝ) := by
        exact_mod_cast hall i (Finset.mem_range.mp hi)
      have h1u : 0 ≤ 1 - u := by linarith
      positivity
    have hsum_pos : 0 < ∑ i ∈ Finset.range (n + 1), (bern1Coeff n q i : ℝ) * u ^ i * (1 - u) ^ (n - i) := by
      by_cases hu_eq0 : u = 0
      · rw [hu_eq0]
        refine Finset.sum_pos' (by simpa [hu_eq0] using hnn) ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
        have hpos : (0 : ℝ) < (bern1Coeff n q 0 : ℝ) := by exact_mod_cast hall 0 (by omega)
        simp [hpos]
      · by_cases hu_eq1 : u = 1
        · rw [hu_eq1]
          refine Finset.sum_pos' (by simpa [hu_eq1] using hnn) ⟨n, Finset.mem_range.mpr (by omega), ?_⟩
          have hpos : (0 : ℝ) < (bern1Coeff n q n : ℝ) := by exact_mod_cast hall n (by omega)
          simp [hpos]
        · have hu_gt0 : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu_eq0)
          have hu_lt1 : u < 1 := lt_of_le_of_ne hu1 hu_eq1
          refine Finset.sum_pos' hnn ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
          have hpos : (0 : ℝ) < (bern1Coeff n q 0 : ℝ) := by exact_mod_cast hall 0 (by omega)
          have h1u : 0 < 1 - u := by linarith
          positivity
    exact hsum_pos
  have hDpow : 0 < (D : ℝ) ^ n := pow_pos hDR n
  nlinarith

private lemma p1Eval_neg_of_bern1 {p : Poly1} {a b D : ℤ}
    (hD : 0 < D) (hab : a < b)
    (hcert : p1BernAllNegOn p a b D = true)
    {x : ℝ} (hlo : (a : ℝ) / (D : ℝ) ≤ x) (hhi : x ≤ (b : ℝ) / (D : ℝ)) :
    p1Eval p x < 0 := by
  have hpos := p1Eval_pos_of_bern1 hD hab hcert hlo hhi
  rw [p1Eval_neg] at hpos
  linarith

-- #### Bivariate integer polynomials `Poly2 := List Poly1` (`ℤ[t][x]`)

private abbrev Poly2 := List Poly1

private def p2Eval (p : Poly2) (t x : ℝ) : ℝ :=
  p.foldr (fun c acc => p1Eval c t + x * acc) 0

private def p2Add : Poly2 → Poly2 → Poly2
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => p1Add a b :: p2Add p q

private def p2Neg (p : Poly2) : Poly2 := p.map p1Neg

private def p2Sub (p q : Poly2) : Poly2 := p2Add p (p2Neg q)

private def p2Scale1 (c : Poly1) (p : Poly2) : Poly2 :=
  p.map (p1Mul c)

private def p2ScaleZ (c : ℤ) (p : Poly2) : Poly2 :=
  if c = 0 then [] else p.map (p1Scale c)

private def p2Mul : Poly2 → Poly2 → Poly2
  | [], _ => []
  | a :: p, q => p2Add (p2Scale1 a q) ([] :: p2Mul p q)

private lemma p2Eval_nil (t x : ℝ) : p2Eval [] t x = 0 := rfl

private lemma p2Eval_cons (a : Poly1) (p : Poly2) (t x : ℝ) :
    p2Eval (a :: p) t x = p1Eval a t + x * p2Eval p t x := rfl

private lemma p2Eval_add (p q : Poly2) (t x : ℝ) :
    p2Eval (p2Add p q) t x = p2Eval p t x + p2Eval q t x := by
  induction p generalizing q with
  | nil => simp [p2Add, p2Eval_nil]
  | cons a p ih =>
    cases q with
    | nil => simp [p2Add, p2Eval_nil]
    | cons b q =>
      simp only [p2Add, p2Eval_cons, p1Eval_add, ih]
      ring

private lemma p2Eval_neg (p : Poly2) (t x : ℝ) : p2Eval (p2Neg p) t x = -(p2Eval p t x) := by
  induction p with
  | nil => simp [p2Neg, p2Eval_nil]
  | cons a p ih =>
    rw [p2Neg, List.map_cons, p2Eval_cons, p1Eval_neg, p2Eval_cons]
    have : p2Eval (List.map p1Neg p) t x = -(p2Eval p t x) := ih
    rw [this]
    ring

private lemma p2Eval_sub (p q : Poly2) (t x : ℝ) :
    p2Eval (p2Sub p q) t x = p2Eval p t x - p2Eval q t x := by
  rw [p2Sub, p2Eval_add, p2Eval_neg, sub_eq_add_neg]

private lemma p2Eval_scale1 (c : Poly1) (p : Poly2) (t x : ℝ) :
    p2Eval (p2Scale1 c p) t x = p1Eval c t * p2Eval p t x := by
  induction p with
  | nil => simp [p2Scale1, p2Eval_nil]
  | cons a p ih =>
    simp only [p2Scale1, List.map_cons, p2Eval_cons, p1Eval_mul]
    change p1Eval c t * p1Eval a t + x * p2Eval (p2Scale1 c p) t x = _
    rw [ih]
    ring

private lemma p2Eval_scaleZ (c : ℤ) (p : Poly2) (t x : ℝ) :
    p2Eval (p2ScaleZ c p) t x = (c : ℝ) * p2Eval p t x := by
  unfold p2ScaleZ
  split_ifs with hc
  · subst hc; simp [p2Eval_nil]
  · induction p with
    | nil => simp [p2Eval_nil]
    | cons a p ih =>
      simp only [List.map_cons, p2Eval_cons, p1Eval_scale, ih]
      ring

private lemma p2Eval_mul (p q : Poly2) (t x : ℝ) :
    p2Eval (p2Mul p q) t x = p2Eval p t x * p2Eval q t x := by
  induction p with
  | nil => simp [p2Mul, p2Eval_nil]
  | cons a p ih =>
    simp only [p2Mul, p2Eval_add, p2Eval_scale1, p2Eval_cons, p1Eval_nil, zero_add, ih]
    ring

private lemma p2Eval_eq_sum (p : Poly2) (t x : ℝ) :
    p2Eval p t x = ∑ i ∈ Finset.range p.length, p1Eval (p.getD i []) t * x ^ i := by
  induction p with
  | nil => simp [p2Eval_nil]
  | cons a p ih =>
    rw [p2Eval_cons, ih, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, pow_zero, mul_one, List.getD_cons_succ, Finset.mul_sum]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by rw [pow_succ']; ring

-- #### Trivariate integer polynomials `Poly3 := List Poly2` (`ℤ[z][t][x]`) for Appendix A

private abbrev Poly3 := List Poly2

private def p3Eval (p : Poly3) (z t x : ℝ) : ℝ :=
  p.foldr (fun c acc => p2Eval c z t + x * acc) 0

private def p3Add : Poly3 → Poly3 → Poly3
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => p2Add a b :: p3Add p q

private def p3Neg (p : Poly3) : Poly3 := p.map p2Neg

private def p3Sub (p q : Poly3) : Poly3 := p3Add p (p3Neg q)

private def p3Scale2 (c : Poly2) (p : Poly3) : Poly3 := p.map (p2Mul c)

private def p3ScaleZ (c : ℤ) (p : Poly3) : Poly3 :=
  if c = 0 then [] else p.map (p2ScaleZ c)

private def p3Mul : Poly3 → Poly3 → Poly3
  | [], _ => []
  | a :: p, q => p3Add (p3Scale2 a q) ([] :: p3Mul p q)

private def p3Const (c : ℤ) : Poly3 := [[[c]]]
private def p3Z : Poly3 := [[[0, 1]]]
private def p3T : Poly3 := [[[], [1]]]
private def p3X : Poly3 := [[], [[1]]]

private lemma p3Eval_nil (z t x : ℝ) : p3Eval [] z t x = 0 := rfl

private lemma p3Eval_cons (a : Poly2) (p : Poly3) (z t x : ℝ) :
    p3Eval (a :: p) z t x = p2Eval a z t + x * p3Eval p z t x := rfl

private lemma p3Eval_add (p q : Poly3) (z t x : ℝ) :
    p3Eval (p3Add p q) z t x = p3Eval p z t x + p3Eval q z t x := by
  induction p generalizing q with
  | nil => simp [p3Add, p3Eval_nil]
  | cons a p ih =>
    cases q with
    | nil => simp [p3Add, p3Eval_nil]
    | cons b q =>
      simp only [p3Add, p3Eval_cons, p2Eval_add, ih]
      ring

private lemma p3Eval_neg (p : Poly3) (z t x : ℝ) : p3Eval (p3Neg p) z t x = -(p3Eval p z t x) := by
  induction p with
  | nil => simp [p3Neg, p3Eval_nil]
  | cons a p ih =>
    rw [p3Neg, List.map_cons, p3Eval_cons, p2Eval_neg, p3Eval_cons]
    have : p3Eval (List.map p2Neg p) z t x = -(p3Eval p z t x) := ih
    rw [this]
    ring

private lemma p3Eval_sub (p q : Poly3) (z t x : ℝ) :
    p3Eval (p3Sub p q) z t x = p3Eval p z t x - p3Eval q z t x := by
  rw [p3Sub, p3Eval_add, p3Eval_neg, sub_eq_add_neg]

private lemma p3Eval_scale2 (c : Poly2) (p : Poly3) (z t x : ℝ) :
    p3Eval (p3Scale2 c p) z t x = p2Eval c z t * p3Eval p z t x := by
  induction p with
  | nil => simp [p3Scale2, p3Eval_nil]
  | cons a p ih =>
    simp only [p3Scale2, List.map_cons, p3Eval_cons, p2Eval_mul]
    change p2Eval c z t * p2Eval a z t + x * p3Eval (p3Scale2 c p) z t x = _
    rw [ih]
    ring

private lemma p3Eval_scaleZ (c : ℤ) (p : Poly3) (z t x : ℝ) :
    p3Eval (p3ScaleZ c p) z t x = (c : ℝ) * p3Eval p z t x := by
  unfold p3ScaleZ
  split_ifs with hc
  · subst hc; simp [p3Eval_nil]
  · induction p with
    | nil => simp [p3Eval_nil]
    | cons a p ih =>
      simp only [List.map_cons, p3Eval_cons, p2Eval_scaleZ, ih]
      ring

private lemma p3Eval_mul (p q : Poly3) (z t x : ℝ) :
    p3Eval (p3Mul p q) z t x = p3Eval p z t x * p3Eval q z t x := by
  induction p with
  | nil => simp [p3Mul, p3Eval_nil]
  | cons a p ih =>
    simp only [p3Mul, p3Eval_add, p3Eval_scale2, p3Eval_cons, p2Eval_nil, zero_add, ih]
    ring

private lemma p3Eval_const (c : ℤ) (z t x : ℝ) : p3Eval (p3Const c) z t x = (c : ℝ) := by
  simp [p3Const, p3Eval_cons, p3Eval_nil, p2Eval_cons, p2Eval_nil, p1Eval_cons, p1Eval_nil]

private lemma p3Eval_Z (z t x : ℝ) : p3Eval p3Z z t x = z := by
  simp [p3Z, p3Eval_cons, p3Eval_nil, p2Eval_cons, p2Eval_nil, p1Eval_cons, p1Eval_nil]

private lemma p3Eval_T (z t x : ℝ) : p3Eval p3T z t x = t := by
  simp [p3T, p3Eval_cons, p3Eval_nil, p2Eval_cons, p2Eval_nil, p1Eval_cons, p1Eval_nil]

private lemma p3Eval_X (z t x : ℝ) : p3Eval p3X z t x = x := by
  simp [p3X, p3Eval_cons, p3Eval_nil, p2Eval_cons, p2Eval_nil, p1Eval_cons, p1Eval_nil]

private lemma p3Eval_eq_sum (p : Poly3) (z t x : ℝ) :
    p3Eval p z t x = ∑ i ∈ Finset.range p.length, p2Eval (p.getD i []) z t * x ^ i := by
  induction p with
  | nil => simp [p3Eval_nil]
  | cons a p ih =>
    rw [p3Eval_cons, ih, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, pow_zero, mul_one, List.getD_cons_succ, Finset.mul_sum]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by rw [pow_succ']; ring

/-- Exact integer scaled 3D Bernstein coefficient of `p` at `(i, j, k)` for degrees `(nx, nt, nz)`. -/
private def bern3Coeff (nx nt nz : ℕ) (p : Poly3) (i j k : ℕ) : ℤ :=
  (List.range (i + 1)).foldl (fun accA a =>
    let ca := (Nat.choose (nx - a) (i - a) : ℕ)
    let pa := p.getD a []
    accA + (ca : ℤ) * (List.range (j + 1)).foldl (fun accB b =>
      let cb := (Nat.choose (nt - b) (j - b) : ℕ)
      let pab := pa.getD b []
      accB + (cb : ℤ) * bern1Coeff nz pab k) 0) 0

private lemma bern3Coeff_eq_sum (nx nt nz : ℕ) (p : Poly3) (i j k : ℕ) :
    (bern3Coeff nx nt nz p i j k : ℝ) =
      ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
        ((Nat.choose (nx - a) (i - a) : ℕ) : ℝ) * ((Nat.choose (nt - b) (j - b) : ℕ) : ℝ) *
          (bern1Coeff nz ((p.getD a []).getD b []) k : ℝ) := by
  unfold bern3Coeff
  rw [foldl_add_eq_sum, zero_add]
  have h1 : ∀ a, (List.range (j + 1)).foldl (fun accB b =>
        accB + ((Nat.choose (nt - b) (j - b) : ℕ) : ℤ) * bern1Coeff nz ((p.getD a []).getD b []) k) 0 =
      ∑ b ∈ Finset.range (j + 1),
        ((Nat.choose (nt - b) (j - b) : ℕ) : ℤ) * bern1Coeff nz ((p.getD a []).getD b []) k := by
    intro a
    rw [foldl_add_eq_sum, zero_add, list_range_map_sum]
  rw [list_range_map_sum]
  simp only [h1]
  push_cast
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => by ring

private def p3BoundsOk (nx nt nz : ℕ) (p : Poly3) : Bool :=
  (p.length ≤ nx + 1) &&
    p.all (fun q => (q.length ≤ nt + 1) && q.all (fun r => r.length ≤ nz + 1))

private lemma p3Eval_eq_bern3_sum (nx nt nz : ℕ) (p : Poly3)
    (hb : p3BoundsOk nx nt nz p = true) (z t x : ℝ) :
    p3Eval p z t x =
      ∑ i ∈ Finset.range (nx + 1), ∑ j ∈ Finset.range (nt + 1), ∑ k ∈ Finset.range (nz + 1),
        (bern3Coeff nx nt nz p i j k : ℝ) *
          (x ^ i * (1 - x) ^ (nx - i)) * (t ^ j * (1 - t) ^ (nt - j)) * (z ^ k * (1 - z) ^ (nz - k)) := by
  unfold p3BoundsOk at hb
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hb
  rcases hb with ⟨hpx, hp_all⟩
  have hpt : ∀ a, (p.getD a []).length ≤ nt + 1 := by
    intro a
    by_cases ha : a < p.length
    · rw [List.getD_eq_getElem _ _ ha]
      exact (hp_all _ (List.getElem_mem ha)).1
    · rw [List.getD_eq_default _ _ (not_lt.mp ha)]; simp
  have hpz : ∀ a b, ((p.getD a []).getD b []).length ≤ nz + 1 := by
    intro a b
    by_cases ha : a < p.length
    · rw [List.getD_eq_getElem _ _ ha]
      have hq := hp_all _ (List.getElem_mem ha)
      by_cases hb' : b < p[a].length
      · rw [List.getD_eq_getElem _ _ hb']
        exact hq.2 _ (List.getElem_mem hb')
      · rw [List.getD_eq_default _ _ (not_lt.mp hb')]; simp
    · rw [List.getD_eq_default _ _ (not_lt.mp ha)]; simp
  rw [p3Eval_eq_sum]
  have hpadX : ∑ a ∈ Finset.range p.length, p2Eval (p.getD a []) z t * x ^ a =
      ∑ a ∈ Finset.range (nx + 1), p2Eval (p.getD a []) z t * x ^ a := by
    refine Finset.sum_subset (Finset.range_mono hpx) fun a _ ha => ?_
    rw [Finset.mem_range, not_lt] at ha
    rw [List.getD_eq_default _ _ ha, p2Eval_nil, zero_mul]
  rw [hpadX]
  have hpadT : ∀ a, p2Eval (p.getD a []) z t =
      ∑ b ∈ Finset.range (nt + 1), p1Eval ((p.getD a []).getD b []) z * t ^ b := by
    intro a
    rw [p2Eval_eq_sum]
    refine Finset.sum_subset (Finset.range_mono (hpt a)) fun b _ hb' => ?_
    rw [Finset.mem_range, not_lt] at hb'
    rw [List.getD_eq_default _ _ hb', p1Eval_nil, zero_mul]
  simp_rw [hpadT]
  have hstep : ∑ a ∈ Finset.range (nx + 1),
      (∑ b ∈ Finset.range (nt + 1), p1Eval ((p.getD a []).getD b []) z * t ^ b) * x ^ a =
      ∑ a ∈ Finset.range (nx + 1), ∑ b ∈ Finset.range (nt + 1),
        ∑ i ∈ Finset.range (nx + 1), ∑ j ∈ Finset.range (nt + 1), ∑ k ∈ Finset.range (nz + 1),
          if a ≤ i ∧ b ≤ j then
            ((Nat.choose (nx - a) (i - a) : ℕ) : ℝ) * ((Nat.choose (nt - b) (j - b) : ℕ) : ℝ) *
              (bern1Coeff nz ((p.getD a []).getD b []) k : ℝ) *
              (x ^ i * (1 - x) ^ (nx - i)) * (t ^ j * (1 - t) ^ (nt - j)) *
              (z ^ k * (1 - z) ^ (nz - k))
          else 0 := by
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mem_range] at ha
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b hb' => ?_
    rw [Finset.mem_range] at hb'
    rw [p1Eval_eq_bern1_sum nz ((p.getD a []).getD b []) (hpz a b) z,
      pow_eq_bern_sum nx a (by omega) x, pow_eq_bern_sum nt b (by omega) t]
    have hfi : (Finset.range (nx + 1)).filter (fun i => a ≤ i) = Finset.Icc a nx := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
    have hfj : (Finset.range (nt + 1)).filter (fun j => b ≤ j) = Finset.Icc b nt := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
    calc (∑ k ∈ Finset.range (nz + 1),
            (bern1Coeff nz ((p.getD a []).getD b []) k : ℝ) * z ^ k * (1 - z) ^ (nz - k)) *
          (∑ j ∈ Finset.Icc b nt, ((Nat.choose (nt - b) (j - b) : ℕ) : ℝ) * t ^ j * (1 - t) ^ (nt - j)) *
          (∑ i ∈ Finset.Icc a nx, ((Nat.choose (nx - a) (i - a) : ℕ) : ℝ) * x ^ i * (1 - x) ^ (nx - i))
        = ∑ i ∈ Finset.Icc a nx, ∑ j ∈ Finset.Icc b nt, ∑ k ∈ Finset.range (nz + 1),
            ((Nat.choose (nx - a) (i - a) : ℕ) : ℝ) * ((Nat.choose (nt - b) (j - b) : ℕ) : ℝ) *
              (bern1Coeff nz ((p.getD a []).getD b []) k : ℝ) *
              (x ^ i * (1 - x) ^ (nx - i)) * (t ^ j * (1 - t) ^ (nt - j)) *
              (z ^ k * (1 - z) ^ (nz - k)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ i ∈ Finset.range (nx + 1), ∑ j ∈ Finset.range (nt + 1), ∑ k ∈ Finset.range (nz + 1),
            if a ≤ i ∧ b ≤ j then
              ((Nat.choose (nx - a) (i - a) : ℕ) : ℝ) * ((Nat.choose (nt - b) (j - b) : ℕ) : ℝ) *
                (bern1Coeff nz ((p.getD a []).getD b []) k : ℝ) *
                (x ^ i * (1 - x) ^ (nx - i)) * (t ^ j * (1 - t) ^ (nt - j)) *
                (z ^ k * (1 - z) ^ (nz - k))
            else 0 := by
          rw [← hfi, Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hai : a ≤ i
          · simp only [hai, true_and, ↓reduceIte]
            rw [← hfj, Finset.sum_filter]
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hbj : b ≤ j
            · simp [hbj]
            · simp [hbj]
          · simp [hai]
  rw [hstep]
  let F : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ := fun a b i j k =>
    if a ≤ i ∧ b ≤ j then
      ((Nat.choose (nx - a) (i - a) : ℕ) : ℝ) * ((Nat.choose (nt - b) (j - b) : ℕ) : ℝ) *
        (bern1Coeff nz ((p.getD a []).getD b []) k : ℝ) *
        (x ^ i * (1 - x) ^ (nx - i)) * (t ^ j * (1 - t) ^ (nt - j)) *
        (z ^ k * (1 - z) ^ (nz - k))
    else 0
  change ∑ a ∈ Finset.range (nx + 1), ∑ b ∈ Finset.range (nt + 1),
      ∑ i ∈ Finset.range (nx + 1), ∑ j ∈ Finset.range (nt + 1), ∑ k ∈ Finset.range (nz + 1),
        F a b i j k = _
  have hswap1 :
      ∑ a ∈ Finset.range (nx + 1), ∑ b ∈ Finset.range (nt + 1),
        ∑ i ∈ Finset.range (nx + 1), ∑ j ∈ Finset.range (nt + 1), ∑ k ∈ Finset.range (nz + 1), F a b i j k =
      ∑ i ∈ Finset.range (nx + 1), ∑ j ∈ Finset.range (nt + 1), ∑ k ∈ Finset.range (nz + 1),
        ∑ a ∈ Finset.range (nx + 1), ∑ b ∈ Finset.range (nt + 1), F a b i j k := by
    have hs1 : ∀ a, ∑ b ∈ Finset.range (nt + 1),
        ∑ i ∈ Finset.range (nx + 1), ∑ j ∈ Finset.range (nt + 1), ∑ k ∈ Finset.range (nz + 1), F a b i j k =
      ∑ i ∈ Finset.range (nx + 1), ∑ j ∈ Finset.range (nt + 1), ∑ k ∈ Finset.range (nz + 1),
        ∑ b ∈ Finset.range (nt + 1), F a b i j k := by
      intro a
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
    simp_rw [hs1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
  rw [hswap1]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj =>
    Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mem_range] at hi hj
  rw [bern3Coeff_eq_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  have hfa : (Finset.range (nx + 1)).filter (fun a => a ≤ i) = Finset.range (i + 1) := by
    ext a; simp only [Finset.mem_filter, Finset.mem_range]; omega
  have hfb : (Finset.range (nt + 1)).filter (fun b => b ≤ j) = Finset.range (j + 1) := by
    ext b; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [← hfa, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hai : a ≤ i
  · simp only [hai, true_and, ↓reduceIte, F]
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, ← hfb, Finset.sum_filter]
  · simp [hai, F]

private def p3BernPosCheck (nx nt nz : ℕ) (p : Poly3) (i0 j0 k0 : ℕ) : Bool :=
  p3BoundsOk nx nt nz p &&
    decide (i0 ≤ nx) && decide (j0 ≤ nt) && decide (k0 ≤ nz) &&
    decide (0 < bern3Coeff nx nt nz p i0 j0 k0) &&
    (List.range (nx + 1)).all (fun i =>
      (List.range (nt + 1)).all (fun j =>
        (List.range (nz + 1)).all (fun k =>
          decide (0 ≤ bern3Coeff nx nt nz p i j k))))

private lemma p3Eval_pos_on_cube {nx nt nz i0 j0 k0 : ℕ} {p : Poly3}
    (hcert : p3BernPosCheck nx nt nz p i0 j0 k0 = true)
    {z t x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (ht0 : 0 < t) (ht1 : t < 1)
    (hz0 : 0 < z) (hz1 : z < 1) :
    0 < p3Eval p z t x := by
  unfold p3BernPosCheck at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨hb, hi0⟩, hj0⟩, hk0⟩, hstrict⟩, hall⟩
  rw [p3Eval_eq_bern3_sum nx nt nz p hb z t x]
  have h1x : 0 < 1 - x := by linarith
  have h1t : 0 < 1 - t := by linarith
  have h1z : 0 < 1 - z := by linarith
  refine Finset.sum_pos' (fun i hi => Finset.sum_nonneg fun j hj => Finset.sum_nonneg fun k hk => ?_)
    ⟨i0, Finset.mem_range.mpr (by omega), ?_⟩
  · have hc : (0 : ℝ) ≤ (bern3Coeff nx nt nz p i j k : ℝ) := by
      exact_mod_cast hall i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) k (Finset.mem_range.mp hk)
    positivity
  · refine Finset.sum_pos' (fun j hj => Finset.sum_nonneg fun k hk => ?_)
      ⟨j0, Finset.mem_range.mpr (by omega), ?_⟩
    · have hc : (0 : ℝ) ≤ (bern3Coeff nx nt nz p i0 j k : ℝ) := by
        exact_mod_cast hall i0 (by omega) j (Finset.mem_range.mp hj) k (Finset.mem_range.mp hk)
      positivity
    · refine Finset.sum_pos' (fun k hk => ?_) ⟨k0, Finset.mem_range.mpr (by omega), ?_⟩
      · have hc : (0 : ℝ) ≤ (bern3Coeff nx nt nz p i0 j0 k : ℝ) := by
          exact_mod_cast hall i0 (by omega) j0 (by omega) k (Finset.mem_range.mp hk)
        positivity
      · have hc : (0 : ℝ) < (bern3Coeff nx nt nz p i0 j0 k0 : ℝ) := by exact_mod_cast hstrict
        positivity

-- ### Section 4: Isosceles Case (`Theorem 10.1`) and Double-Transposition Case (`Theorem 11.1`)

private def appA_u : Poly3 := p3Mul p3X (p3Add (p3Const 1) p3T)
private def appA_v : Poly3 := p3Mul p3T (p3Mul p3X p3X)
private def appA_D0 : Poly3 := p3Add p3X (p3Const 3)
private def appA_W : Poly3 := p3Mul p3Z (p3Mul p3T (p3Add (p3Mul p3T p3X) (p3Const 3)))

private def appA_N : Poly3 :=
  p3Sub
    (p3Sub
      (p3ScaleZ 2 (p3Mul appA_u (p3Mul (p3Add (p3ScaleZ 2 appA_u) (p3Const 3)) (p3Mul appA_D0 appA_D0))))
      (p3ScaleZ 6 (p3Mul appA_u (p3Mul appA_W appA_D0))))
    (p3Mul appA_v
      (p3Add (p3Add (p3Mul appA_W appA_W) (p3ScaleZ 4 (p3Mul appA_W appA_D0)))
        (p3ScaleZ 11 (p3Mul appA_D0 appA_D0))))

private def appA_C0 : Poly3 :=
  p3Add
    (p3Add
      (p3Mul appA_v (p3Mul (p3Add appA_u (p3Const 5)) appA_D0))
      (p3Mul appA_v (p3Mul (p3Add appA_u (p3Const 1)) appA_W)))
    (p3ScaleZ 2 (p3Mul appA_W (p3Mul appA_u (p3Add appA_u (p3Const 3)))))

private def appA_numE : Poly3 :=
  p3Sub (p3Mul appA_N appA_C0)
    (p3ScaleZ 6
      (p3Mul (p3Add appA_u (p3Const 1))
        (p3Mul (p3Add (p3Add appA_v (p3ScaleZ 2 appA_u)) (p3Const 4))
          (p3Mul appA_v
            (p3Mul (p3Sub appA_D0 appA_W)
              (p3Mul (p3Add appA_D0 appA_W) (p3Add appA_D0 appA_W)))))))

private def appA_E : Poly3 := appA_numE.drop 2

private def appA_B0 : Poly3 :=
  p3Add
    (p3Sub
      (p3Mul (p3Sub (p3Add (p3Mul appA_u appA_u) (p3ScaleZ 3 appA_u)) (p3Const 6))
        (p3Mul appA_D0 appA_D0))
      (p3ScaleZ 6 (p3Mul appA_W appA_D0)))
    (p3ScaleZ 2 (p3Mul appA_v (p3Sub (p3Add (p3Mul appA_W appA_W) (p3Mul appA_W appA_D0))
      (p3Mul appA_D0 appA_D0))))

private def p3BernTerm (nx ix nt it nz iz : ℕ) : Poly3 :=
  let bx : Poly3 := p3ScaleZ ((Nat.choose nx ix : ℕ) : ℤ)
    (p3Mul (List.replicate ix [] ++ [[[1]]])
      ((List.range (nx - ix)).foldl (fun acc _ => p3Mul acc (p3Sub (p3Const 1) p3X)) (p3Const 1)))
  let bt : Poly3 := p3ScaleZ ((Nat.choose nt it : ℕ) : ℤ)
    (p3Mul ((List.range it).foldl (fun acc _ => p3Mul acc p3T) (p3Const 1))
      ((List.range (nt - it)).foldl (fun acc _ => p3Mul acc (p3Sub (p3Const 1) p3T)) (p3Const 1)))
  let bz : Poly3 := p3ScaleZ ((Nat.choose nz iz : ℕ) : ℤ)
    (p3Mul ((List.range iz).foldl (fun acc _ => p3Mul acc p3Z) (p3Const 1))
      ((List.range (nz - iz)).foldl (fun acc _ => p3Mul acc (p3Sub (p3Const 1) p3Z)) (p3Const 1)))
  p3Mul bx (p3Mul bt bz)

private def appA_Q : Poly3 :=
  let terms : List (ℕ × ℕ × ℕ × ℤ) :=
    [ (0, 1, 1, 1852), (0, 2, 1, 983), (0, 3, 1, 3893), (0, 4, 0, 2880),
      (0, 4, 1, 1440), (1, 1, 1, 149), (1, 3, 1, 2864), (1, 4, 0, 6518),
      (2, 0, 1, 3647), (2, 1, 1, 4838), (2, 2, 1, 24258), (2, 4, 0, 5110) ]
  terms.foldl (fun acc ⟨i, j, k, c⟩ => p3Add acc (p3ScaleZ c (p3BernTerm 2 i 4 j 1 k))) []

private def appA_R0 : Poly3 :=
  p3Sub (p3Neg (p3ScaleZ 420 appA_E)) (p3Mul appA_B0 appA_Q)

private lemma appA_numE_div_x2 :
    (appA_numE.getD 0 []).all (fun r => r.all (· == 0)) = true ∧
    (appA_numE.getD 1 []).all (fun r => r.all (· == 0)) = true := by
  decide

private lemma appA_R0_bern_pos :
    p3BernPosCheck 6 9 3 appA_R0 0 1 1 = true := by
  decide

private lemma p3BernTerm_nonneg (nx ix nt it nz iz : ℕ) {z t x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    0 ≤ p3Eval (p3BernTerm nx ix nt it nz iz) z t x := by
  have hpowX : ∀ n, p3Eval ((List.range n).foldl (fun acc _ => p3Mul acc (p3Sub (p3Const 1) p3X)) (p3Const 1)) z t x =
      (1 - x) ^ n := by
    intro n
    have hgen : ∀ (l : List ℕ) (init : Poly3),
        p3Eval (l.foldl (fun acc _ => p3Mul acc (p3Sub (p3Const 1) p3X)) init) z t x =
          p3Eval init z t x * (1 - x) ^ l.length := by
      intro l
      induction l with
      | nil => intro init; simp
      | cons _ l ih =>
        intro init
        simp only [List.foldl_cons, ih, p3Eval_mul, p3Eval_sub, p3Eval_const, p3Eval_X,
          List.length_cons, pow_succ']
        ring
    rw [hgen, p3Eval_const, List.length_range]; norm_num
  have hpowT : ∀ n, p3Eval ((List.range n).foldl (fun acc _ => p3Mul acc p3T) (p3Const 1)) z t x = t ^ n := by
    intro n
    have hgen : ∀ (l : List ℕ) (init : Poly3),
        p3Eval (l.foldl (fun acc _ => p3Mul acc p3T) init) z t x = p3Eval init z t x * t ^ l.length := by
      intro l
      induction l with
      | nil => intro init; simp
      | cons _ l ih =>
        intro init
        simp only [List.foldl_cons, ih, p3Eval_mul, p3Eval_T, List.length_cons, pow_succ']
        ring
    rw [hgen, p3Eval_const, List.length_range]; norm_num
  have hpow1T : ∀ n, p3Eval ((List.range n).foldl (fun acc _ => p3Mul acc (p3Sub (p3Const 1) p3T)) (p3Const 1)) z t x =
      (1 - t) ^ n := by
    intro n
    have hgen : ∀ (l : List ℕ) (init : Poly3),
        p3Eval (l.foldl (fun acc _ => p3Mul acc (p3Sub (p3Const 1) p3T)) init) z t x =
          p3Eval init z t x * (1 - t) ^ l.length := by
      intro l
      induction l with
      | nil => intro init; simp
      | cons _ l ih =>
        intro init
        simp only [List.foldl_cons, ih, p3Eval_mul, p3Eval_sub, p3Eval_const, p3Eval_T,
          List.length_cons, pow_succ']
        ring
    rw [hgen, p3Eval_const, List.length_range]; norm_num
  have hpowZ : ∀ n, p3Eval ((List.range n).foldl (fun acc _ => p3Mul acc p3Z) (p3Const 1)) z t x = z ^ n := by
    intro n
    have hgen : ∀ (l : List ℕ) (init : Poly3),
        p3Eval (l.foldl (fun acc _ => p3Mul acc p3Z) init) z t x = p3Eval init z t x * z ^ l.length := by
      intro l
      induction l with
      | nil => intro init; simp
      | cons _ l ih =>
        intro init
        simp only [List.foldl_cons, ih, p3Eval_mul, p3Eval_Z, List.length_cons, pow_succ']
        ring
    rw [hgen, p3Eval_const, List.length_range]; norm_num
  have hpow1Z : ∀ n, p3Eval ((List.range n).foldl (fun acc _ => p3Mul acc (p3Sub (p3Const 1) p3Z)) (p3Const 1)) z t x =
      (1 - z) ^ n := by
    intro n
    have hgen : ∀ (l : List ℕ) (init : Poly3),
        p3Eval (l.foldl (fun acc _ => p3Mul acc (p3Sub (p3Const 1) p3Z)) init) z t x =
          p3Eval init z t x * (1 - z) ^ l.length := by
      intro l
      induction l with
      | nil => intro init; simp
      | cons _ l ih =>
        intro init
        simp only [List.foldl_cons, ih, p3Eval_mul, p3Eval_sub, p3Eval_const, p3Eval_Z,
          List.length_cons, pow_succ']
        ring
    rw [hgen, p3Eval_const, List.length_range]; norm_num
  have hrepX : ∀ n, p3Eval (List.replicate n [] ++ [[[1]]]) z t x = x ^ n := by
    intro n
    induction n with
    | zero => simp [p3Eval_cons, p3Eval_nil, p2Eval_cons, p2Eval_nil, p1Eval_cons, p1Eval_nil]
    | succ n ih =>
      simp only [List.replicate_succ, List.cons_append, p3Eval_cons, p2Eval_nil, zero_add, ih, pow_succ']
  unfold p3BernTerm
  simp only [p3Eval_mul, p3Eval_scaleZ, hrepX, hpowX, hpowT, hpow1T, hpowZ, hpow1Z]
  have h1x : 0 ≤ 1 - x := by linarith
  have h1t : 0 ≤ 1 - t := by linarith
  have h1z : 0 ≤ 1 - z := by linarith
  positivity

private lemma appA_Q_nonneg {z t x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    0 ≤ p3Eval appA_Q z t x := by
  unfold appA_Q
  simp only [List.foldl_cons, List.foldl_nil, p3Eval_add, p3Eval_scaleZ, p3Eval_nil, zero_add]
  have hnn : ∀ i j k, 0 ≤ p3Eval (p3BernTerm 2 i 4 j 1 k) z t x :=
    fun i j k => p3BernTerm_nonneg 2 i 4 j 1 k hx0 hx1 ht0 ht1 hz0 hz1
  have h0 := hnn 0 1 1; have h1 := hnn 0 2 1; have h2 := hnn 0 3 1; have h3 := hnn 0 4 0
  have h4 := hnn 0 4 1; have h5 := hnn 1 1 1; have h6 := hnn 1 3 1; have h7 := hnn 1 4 0
  have h8 := hnn 2 0 1; have h9 := hnn 2 1 1; have h10 := hnn 2 2 1; have h11 := hnn 2 4 0
  push_cast
  linarith

private lemma appA_incompatibility {x t z : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) (ht0 : 0 < t) (ht1 : t < 1) (hz0 : 0 < z) (hz1 : z < 1)
    (hB0 : 0 < p3Eval appA_B0 z t x) (hE : p3Eval appA_numE z t x = 0) : False := by
  have hzero1 : ∀ r : Poly1, r.all (· == 0) = true → p1Eval r z = 0 := by
    intro r hr
    induction r with
    | nil => rfl
    | cons c r ihr =>
      simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hr
      rw [p1Eval_cons, hr.1, ihr hr.2]
      simp
  have hzero2 : ∀ q : Poly2, q.all (fun r => r.all (· == 0)) = true → p2Eval q z t = 0 := by
    intro q hq
    induction q with
    | nil => rfl
    | cons r q ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hq
      rw [p2Eval_cons, ih hq.2, hzero1 r hq.1]
      ring
  have hE0 : p3Eval appA_E z t x = 0 := by
    have hdiv := appA_numE_div_x2
    rcases h1 : appA_numE with _ | ⟨c0, _ | ⟨c1, rest⟩⟩
    · simp [appA_E, h1, p3Eval_nil]
    · simp [appA_E, h1, p3Eval_nil]
    · have hc0 : p2Eval c0 z t = 0 := hzero2 c0 (by simpa [h1] using hdiv.1)
      have hc1 : p2Eval c1 z t = 0 := hzero2 c1 (by simpa [h1] using hdiv.2)
      rw [h1, p3Eval_cons, hc0, zero_add, p3Eval_cons, hc1, zero_add] at hE
      have hrest : p3Eval rest z t x = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp hE).resolve_left hx0.ne')).resolve_left hx0.ne'
      simpa [appA_E, h1] using hrest
  have hR0_pos : 0 < p3Eval appA_R0 z t x :=
    p3Eval_pos_on_cube appA_R0_bern_pos hx0 hx1 ht0 ht1 hz0 hz1
  have hQ_nn : 0 ≤ p3Eval appA_Q z t x :=
    appA_Q_nonneg hx0.le hx1.le ht0.le ht1.le hz0.le hz1.le
  have hR0_eq : p3Eval appA_R0 z t x = -(420 * p3Eval appA_E z t x) - p3Eval appA_B0 z t x * p3Eval appA_Q z t x := by
    unfold appA_R0
    rw [p3Eval_sub, p3Eval_neg, p3Eval_scaleZ, p3Eval_mul]
    push_cast
    ring
  rw [hR0_eq, hE0] at hR0_pos
  nlinarith

private lemma appA_eval_helpers (z t x : ℝ) :
    p3Eval appA_u z t x = x * (1 + t) ∧
    p3Eval appA_v z t x = t * x ^ 2 ∧
    p3Eval appA_D0 z t x = x + 3 ∧
    p3Eval appA_W z t x = z * t * (t * x + 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [appA_u, appA_v, appA_D0, appA_W,
      p3Eval_add, p3Eval_mul, p3Eval_const, p3Eval_X, p3Eval_T, p3Eval_Z] <;>
    push_cast <;> ring

private lemma appA_B0_eval_eq (z t x : ℝ) (hx3 : x + 3 ≠ 0) :
    let u := x * (1 + t)
    let v := t * x ^ 2
    let w := z * t * (t * x + 3) / (x + 3)
    p3Eval appA_B0 z t x =
      (x + 3) ^ 2 * (u ^ 2 + 3 * u - 6 - 6 * w + 2 * v * (w ^ 2 + w - 1)) := by
  obtain ⟨hu, hv, hD, hW⟩ := appA_eval_helpers z t x
  dsimp only
  simp only [appA_B0, p3Eval_add, p3Eval_sub, p3Eval_mul, p3Eval_scaleZ, p3Eval_const, hu, hv, hD, hW]
  push_cast
  field_simp [hx3]

private lemma appA_numE_eval_eq (z t x : ℝ) (hx3 : x + 3 ≠ 0) :
    let u := x * (1 + t)
    let v := t * x ^ 2
    let w := z * t * (t * x + 3) / (x + 3)
    p3Eval appA_numE z t x =
      (x + 3) ^ 3 * ((2 * u * (2 * u + 3 - 3 * w) - v * (w ^ 2 + 4 * w + 11)) *
        (v * (u + 5 + w * (u + 1)) + 2 * w * u * (u + 3)) -
        6 * (u + 1) * (v + 2 * u + 4) * v * (1 - w) * (1 + w) ^ 2) := by
  obtain ⟨hu, hv, hD, hW⟩ := appA_eval_helpers z t x
  dsimp only
  have hN : p3Eval appA_N z t x =
      (x + 3) ^ 2 * (2 * (x * (1 + t)) * (2 * (x * (1 + t)) + 3 - 3 * (z * t * (t * x + 3) / (x + 3))) -
        (t * x ^ 2) * ((z * t * (t * x + 3) / (x + 3)) ^ 2 + 4 * (z * t * (t * x + 3) / (x + 3)) + 11)) := by
    simp only [appA_N, p3Eval_add, p3Eval_sub, p3Eval_mul, p3Eval_scaleZ, p3Eval_const, hu, hv, hD, hW]
    push_cast
    field_simp [hx3]
    ring
  have hC : p3Eval appA_C0 z t x =
      (x + 3) * ((t * x ^ 2) * (x * (1 + t) + 5 + (z * t * (t * x + 3) / (x + 3)) * (x * (1 + t) + 1)) +
        2 * (z * t * (t * x + 3) / (x + 3)) * (x * (1 + t)) * (x * (1 + t) + 3)) := by
    simp only [appA_C0, p3Eval_add, p3Eval_mul, p3Eval_scaleZ, p3Eval_const, hu, hv, hD, hW]
    push_cast
    field_simp [hx3]
  simp only [appA_numE, p3Eval_add, p3Eval_sub, p3Eval_mul, p3Eval_scaleZ, p3Eval_const, hN, hC, hu, hv, hD, hW]
  push_cast
  field_simp [hx3]

private lemma forall_fin4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i := fun i => match i with | 0 => h0 | 1 => h1 | 2 => h2 | 3 => h3

/-- Theorem 10.1 (Isosceles / disphenoid case): when opposite entries of `K` coincide,
two of `(p, q, r)` coincide, yielding four equal cross edges. -/
private lemma isosceles_case (K : FaceMatrix) (hs : Kᵀ = K)
    (hd : ∀ i, K i i = 1) (ho : ∀ i j, i ≠ j → 1 < K i j ∧ K i j < 2)
    (hr : (normalGram K).rank = 3)
    (S : Fin 4 → ℝ) (hS : ∀ i, 0 < S i) (hker : (normalGram K).mulVec S = 0)
    (d : Fin 4 → ℝ) (_hd_pos : ∀ i, 0 < d i)
    (hreg : normalGram K = K * ((4 : ℝ) • diagonal (fun i => d i ^ 2) - vecMulVec d d) * K)
    (hp_eq : K 0 1 = K 2 3) (hq_eq : K 0 2 = K 1 3) (hr_eq : K 0 3 = K 1 2) :
    ∃ σ : Equiv.Perm (Fin 4),
      K (σ 0) (σ 2) = K (σ 0) (σ 3) ∧
      K (σ 0) (σ 2) = K (σ 1) (σ 2) ∧
      K (σ 0) (σ 2) = K (σ 1) (σ 3) := by
  have hsym : ∀ i j, K i j = K j i := fun i j => by
    have := congrFun (congrFun hs j) i
    simpa [Matrix.transpose_apply] using this
  let p := K 0 1; let q := K 0 2; let r := K 0 3
  have hp1 : 1 < p := (ho 0 1 (by decide)).1
  have hq1 : 1 < q := (ho 0 2 (by decide)).1
  have hr1 : 1 < r := (ho 0 3 (by decide)).1
  have hrowsum : 1 + phi p + phi q + phi r = 0 := by
    have h0 := congrFun hker 0
    have h1 := congrFun hker 1
    have h2 := congrFun hker 2
    have h3 := congrFun hker 3
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pi.zero_apply, normalGram_apply] at h0 h1 h2 h3
    rw [hd 0, phi_one] at h0
    rw [hd 1, phi_one, hsym 1 0, ← hr_eq, ← hq_eq] at h1
    rw [hd 2, phi_one, hsym 2 0, hsym 2 1, ← hr_eq, ← hp_eq] at h2
    rw [hd 3, phi_one, hsym 3 0, hsym 3 1, hsym 3 2, ← hq_eq, ← hp_eq] at h3
    change 1 * S 0 + phi p * S 1 + phi q * S 2 + phi r * S 3 = 0 at h0
    change phi p * S 0 + 1 * S 1 + phi r * S 2 + phi q * S 3 = 0 at h1
    change phi q * S 0 + phi r * S 1 + 1 * S 2 + phi p * S 3 = 0 at h2
    change phi r * S 0 + phi q * S 1 + phi p * S 2 + 1 * S 3 = 0 at h3
    have hSsum : 0 < S 0 + S 1 + S 2 + S 3 := by linarith [hS 0, hS 1, hS 2, hS 3]
    have htot : (1 + phi p + phi q + phi r) * (S 0 + S 1 + S 2 + S 3) = 0 := by linarith
    nlinarith
  have hH_ones : (normalGram K).mulVec (fun _ => (1 : ℝ)) = 0 := by
    ext i
    revert i
    refine forall_fin4 ?_ ?_ ?_ ?_
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pi.zero_apply, normalGram_apply, mul_one, hd 0, phi_one]
      exact hrowsum
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pi.zero_apply, normalGram_apply, mul_one,
        hd 1, phi_one, hsym 1 0, ← hr_eq, ← hq_eq]
      change phi p + 1 + phi r + phi q = 0; linarith
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pi.zero_apply, normalGram_apply, mul_one,
        hd 2, phi_one, hsym 2 0, hsym 2 1, ← hr_eq, ← hp_eq]
      change phi q + phi r + 1 + phi p = 0; linarith
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pi.zero_apply, normalGram_apply, mul_one,
        hd 3, phi_one, hsym 3 0, hsym 3 1, hsym 3 2, ← hq_eq, ← hp_eq]
      change phi r + phi q + phi p + 1 = 0; linarith
  have hS_ne : S ≠ 0 := fun h => by have := hS 0; simp [h] at this
  obtain ⟨c, hc⟩ := ker_eq_span_of_rank_three (normalGram K) hr S hS_ne hker (fun _ => 1) hH_ones
  have hS_const : ∀ i, S i = S 0 := by
    have hc_ne : c ≠ 0 := by
      intro h; have := congrFun hc 0; simp [h] at this
    intro i
    have hi := congrFun hc i
    have h0 := congrFun hc 0
    simp only [Pi.smul_apply, smul_eq_mul] at hi h0
    exact mul_left_cancel₀ hc_ne (hi.symm.trans h0)
  have hscale := scale_eq_of_kernel_local K hs S d (by rw [← hreg]; exact hker)
  have hKS_const : ∀ i, (K.mulVec S) i = (1 + p + q + r) * S 0 := by
    refine forall_fin4 ?_ ?_ ?_ ?_
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hS_const, hd 0]
      change 1 * S 0 + p * S 0 + q * S 0 + r * S 0 = _; ring
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hS_const, hd 1, hsym 1 0, ← hr_eq, ← hq_eq]
      change p * S 0 + 1 * S 0 + r * S 0 + q * S 0 = _; ring
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hS_const, hd 2, hsym 2 0, hsym 2 1, ← hr_eq, ← hp_eq]
      change q * S 0 + r * S 0 + 1 * S 0 + p * S 0 = _; ring
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hS_const, hd 3, hsym 3 0, hsym 3 1, hsym 3 2, ← hq_eq, ← hp_eq]
      change r * S 0 + q * S 0 + p * S 0 + 1 * S 0 = _; ring
  let τ := d 0
  have hd_const : ∀ i, d i = τ := by
    intro i
    have h1 := hscale i
    rw [hKS_const i, hKS_const 0] at h1
    have hpos : 0 < (1 + p + q + r) * S 0 := mul_pos (by linarith) (hS 0)
    nlinarith
  let σK := 1 + p + q + r
  have heig : ∀ (v : Fin 4 → ℝ) (u : ℝ),
      (v 0 + v 1 + v 2 + v 3 = 0) →
      (∀ i, (K.mulVec v) i = (2 * u + 2 - σK) * v i) →
      (∀ i, ((normalGram K).mulVec v) i = (2 + 3 * u - u ^ 3) * v i) →
      v 0 = 1 →
      u ^ 3 - 3 * u - 2 + 4 * τ ^ 2 * (2 * u + 2 - σK) ^ 2 = 0 := by
    intro v u hv0 hKv hHv hv_one
    have h0 := congrFun (congrArg (fun M : FaceMatrix => M.mulVec v) hreg) 0
    have hRHS : ((K * ((4 : ℝ) • diagonal (fun i => d i ^ 2) - vecMulVec d d) * K).mulVec v) 0 =
        4 * τ ^ 2 * (2 * u + 2 - σK) ^ 2 * v 0 := by
      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
      have hKv_eq : K.mulVec v = (2 * u + 2 - σK) • v := by ext i; exact hKv i
      rw [hKv_eq]
      have hM : (((4 : ℝ) • diagonal (fun i => d i ^ 2) - vecMulVec d d).mulVec ((2 * u + 2 - σK) • v)) =
          (4 * τ ^ 2 * (2 * u + 2 - σK)) • v := by
        ext i
        simp only [sub_mulVec, smul_mulVec, vecMulVec_mulVec, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul, mulVec_diagonal, dotProduct, Fin.sum_univ_four, hd_const,
          MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
        have : τ * ((2 * u + 2 - σK) * v 0) + τ * ((2 * u + 2 - σK) * v 1) +
            τ * ((2 * u + 2 - σK) * v 2) + τ * ((2 * u + 2 - σK) * v 3) =
            τ * (2 * u + 2 - σK) * (v 0 + v 1 + v 2 + v 3) := by ring
        rw [this, hv0]
        ring
      rw [hM, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hKv 0]
      ring
    rw [hHv 0, hRHS, hv_one, mul_one, mul_one] at h0
    linarith
  have hcub_p : p ^ 3 - 3 * p - 2 + 4 * τ ^ 2 * (2 * p + 2 - σK) ^ 2 = 0 := by
    let v : Fin 4 → ℝ := ![1, 1, -1, -1]
    refine heig v p (by simp [v]) ?_ ?_ (by simp [v])
    · refine forall_fin4 ?_ ?_ ?_ ?_
      · simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hd 0, σK]; change 1 + p - q - r = _; ring
      · simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hd 1, hsym 1 0, ← hr_eq, ← hq_eq, σK]
        change p + 1 - r - q = _; ring
      · simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hd 2, hsym 2 0, hsym 2 1, ← hr_eq, ← hp_eq, σK]
        change q + r - 1 - p = _; ring
      · simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hd 3, hsym 3 0, hsym 3 1, hsym 3 2, ← hq_eq, ← hp_eq, σK]
        change r + q - p - 1 = _; ring
    · refine forall_fin4 ?_ ?_ ?_ ?_
      · simp only [v, Matrix.mulVec, dotProduct, Fin.sum_univ_four, normalGram_apply, hd 0, phi_one,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        change 1 * 1 + phi p * 1 + phi q * -1 + phi r * -1 = (2 + 3 * p - p ^ 3) * 1
        unfold phi at hrowsum ⊢; linarith
      · simp only [v, Matrix.mulVec, dotProduct, Fin.sum_univ_four, normalGram_apply, hd 1, phi_one,
          hsym 1 0, ← hr_eq, ← hq_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        change phi p * 1 + 1 * 1 + phi r * -1 + phi q * -1 = (2 + 3 * p - p ^ 3) * 1
        unfold phi at hrowsum ⊢; linarith
      · simp only [v, Matrix.mulVec, dotProduct, Fin.sum_univ_four, normalGram_apply, hd 2, phi_one,
          hsym 2 0, hsym 2 1, ← hr_eq, ← hp_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        change phi q * 1 + phi r * 1 + 1 * -1 + phi p * -1 = (2 + 3 * p - p ^ 3) * -1
        unfold phi at hrowsum ⊢; linarith
      · simp only [v, Matrix.mulVec, dotProduct, Fin.sum_univ_four, normalGram_apply, hd 3, phi_one,
          hsym 3 0, hsym 3 1, hsym 3 2, ← hq_eq, ← hp_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        change phi r * 1 + phi q * 1 + phi p * -1 + 1 * -1 = (2 + 3 * p - p ^ 3) * -1
        unfold phi at hrowsum ⊢; linarith
  have hcub_q : q ^ 3 - 3 * q - 2 + 4 * τ ^ 2 * (2 * q + 2 - σK) ^ 2 = 0 := by
    let v : Fin 4 → ℝ := ![1, -1, 1, -1]
    refine heig v q (by simp [v]) ?_ ?_ (by simp [v])
    · refine forall_fin4 ?_ ?_ ?_ ?_
      · simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hd 0, σK]; change 1 - p + q - r = _; ring
      · simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hd 1, hsym 1 0, ← hr_eq, ← hq_eq, σK]
        change p - 1 + r - q = _; ring
      · simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hd 2, hsym 2 0, hsym 2 1, ← hr_eq, ← hp_eq, σK]
        change q - r + 1 - p = _; ring
      · simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hd 3, hsym 3 0, hsym 3 1, hsym 3 2, ← hq_eq, ← hp_eq, σK]
        change r - q + p - 1 = _; ring
    · refine forall_fin4 ?_ ?_ ?_ ?_
      · simp only [v, Matrix.mulVec, dotProduct, Fin.sum_univ_four, normalGram_apply, hd 0, phi_one,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        change 1 * 1 + phi p * -1 + phi q * 1 + phi r * -1 = (2 + 3 * q - q ^ 3) * 1
        unfold phi at hrowsum ⊢; linarith
      · simp only [v, Matrix.mulVec, dotProduct, Fin.sum_univ_four, normalGram_apply, hd 1, phi_one,
          hsym 1 0, ← hr_eq, ← hq_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        change phi p * 1 + 1 * -1 + phi r * 1 + phi q * -1 = (2 + 3 * q - q ^ 3) * -1
        unfold phi at hrowsum ⊢; linarith
      · simp only [v, Matrix.mulVec, dotProduct, Fin.sum_univ_four, normalGram_apply, hd 2, phi_one,
          hsym 2 0, hsym 2 1, ← hr_eq, ← hp_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        change phi q * 1 + phi r * -1 + 1 * 1 + phi p * -1 = (2 + 3 * q - q ^ 3) * 1
        unfold phi at hrowsum ⊢; linarith
      · simp only [v, Matrix.mulVec, dotProduct, Fin.sum_univ_four, normalGram_apply, hd 3, phi_one,
          hsym 3 0, hsym 3 1, hsym 3 2, ← hq_eq, ← hp_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        change phi r * 1 + phi q * -1 + phi p * 1 + 1 * -1 = (2 + 3 * q - q ^ 3) * -1
        unfold phi at hrowsum ⊢; linarith
  have hcub_r : r ^ 3 - 3 * r - 2 + 4 * τ ^ 2 * (2 * r + 2 - σK) ^ 2 = 0 := by
    let v : Fin 4 → ℝ := ![1, -1, -1, 1]
    refine heig v r (by simp [v]) ?_ ?_ (by simp [v])
    · refine forall_fin4 ?_ ?_ ?_ ?_
      · simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hd 0, σK]; change 1 - p - q + r = _; ring
      · simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hd 1, hsym 1 0, ← hr_eq, ← hq_eq, σK]
        change p - 1 - r + q = _; ring
      · simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hd 2, hsym 2 0, hsym 2 1, ← hr_eq, ← hp_eq, σK]
        change q - r - 1 + p = _; ring
      · simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hd 3, hsym 3 0, hsym 3 1, hsym 3 2, ← hq_eq, ← hp_eq, σK]
        change r - q - p + 1 = _; ring
    · refine forall_fin4 ?_ ?_ ?_ ?_
      · simp only [v, Matrix.mulVec, dotProduct, Fin.sum_univ_four, normalGram_apply, hd 0, phi_one,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        change 1 * 1 + phi p * -1 + phi q * -1 + phi r * 1 = (2 + 3 * r - r ^ 3) * 1
        unfold phi at hrowsum ⊢; linarith
      · simp only [v, Matrix.mulVec, dotProduct, Fin.sum_univ_four, normalGram_apply, hd 1, phi_one,
          hsym 1 0, ← hr_eq, ← hq_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        change phi p * 1 + 1 * -1 + phi r * -1 + phi q * 1 = (2 + 3 * r - r ^ 3) * -1
        unfold phi at hrowsum ⊢; linarith
      · simp only [v, Matrix.mulVec, dotProduct, Fin.sum_univ_four, normalGram_apply, hd 2, phi_one,
          hsym 2 0, hsym 2 1, ← hr_eq, ← hp_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        change phi q * 1 + phi r * -1 + 1 * -1 + phi p * 1 = (2 + 3 * r - r ^ 3) * -1
        unfold phi at hrowsum ⊢; linarith
      · simp only [v, Matrix.mulVec, dotProduct, Fin.sum_univ_four, normalGram_apply, hd 3, phi_one,
          hsym 3 0, hsym 3 1, hsym 3 2, ← hq_eq, ← hp_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        change phi r * 1 + phi q * -1 + phi p * -1 + 1 * 1 = (2 + 3 * r - r ^ 3) * 1
        unfold phi at hrowsum ⊢; linarith
  have hcoinc : q = r ∨ p = q ∨ p = r := by
    by_contra h
    push Not at h
    rcases h with ⟨hqr, hpq, hpr⟩
    have hdiff1 : (p - q) * (p ^ 2 + p * q + q ^ 2 - 3 + 16 * τ ^ 2 * (p + q + 2 - σK)) = 0 := by
      linear_combination hcub_p - hcub_q
    have hdiff2 : (p - r) * (p ^ 2 + p * r + r ^ 2 - 3 + 16 * τ ^ 2 * (p + r + 2 - σK)) = 0 := by
      linear_combination hcub_p - hcub_r
    have hlin1 : p ^ 2 + p * q + q ^ 2 - 3 + 16 * τ ^ 2 * (p + q + 2 - σK) = 0 :=
      (mul_eq_zero.mp hdiff1).resolve_left (sub_ne_zero.mpr hpq)
    have hlin2 : p ^ 2 + p * r + r ^ 2 - 3 + 16 * τ ^ 2 * (p + r + 2 - σK) = 0 :=
      (mul_eq_zero.mp hdiff2).resolve_left (sub_ne_zero.mpr hpr)
    have hvieta : (q - r) * (p + q + r + 16 * τ ^ 2) = 0 := by
      linear_combination hlin1 - hlin2
    have hsum0 : p + q + r + 16 * τ ^ 2 = 0 :=
      (mul_eq_zero.mp hvieta).resolve_left (sub_ne_zero.mpr hqr)
    have hτ2 : 0 ≤ τ ^ 2 := sq_nonneg τ
    linarith
  rcases hcoinc with hqr | hpq | hpr
  · refine ⟨1, ?_, ?_, ?_⟩
    · exact hqr
    · simp only [Equiv.Perm.coe_one, id_eq]; rw [← hr_eq]; exact hqr
    · exact hq_eq
  · refine ⟨Equiv.swap (1 : Fin 4) 3, ?_, ?_, ?_⟩
    · simp only [Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 1) (by decide : (0 : Fin 4) ≠ 3),
        Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 4) ≠ 1) (by decide : (2 : Fin 4) ≠ 3),
        Equiv.swap_apply_right]
      exact hpq.symm
    · simp only [Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 1) (by decide : (0 : Fin 4) ≠ 3),
        Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 4) ≠ 1) (by decide : (2 : Fin 4) ≠ 3),
        Equiv.swap_apply_left, hsym 3 2, ← hp_eq]
      exact hpq.symm
    · simp only [Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 1) (by decide : (0 : Fin 4) ≠ 3),
        Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 4) ≠ 1) (by decide : (2 : Fin 4) ≠ 3),
        Equiv.swap_apply_left, Equiv.swap_apply_right, hsym 3 1]
      exact hq_eq
  · refine ⟨Equiv.swap (1 : Fin 4) 2, ?_, ?_, ?_⟩
    · simp only [Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 1) (by decide : (0 : Fin 4) ≠ 2),
        Equiv.swap_apply_of_ne_of_ne (by decide : (3 : Fin 4) ≠ 1) (by decide : (3 : Fin 4) ≠ 2),
        Equiv.swap_apply_right]
      exact hpr
    · simp only [Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 1) (by decide : (0 : Fin 4) ≠ 2),
        Equiv.swap_apply_left, Equiv.swap_apply_right, hsym 2 1, ← hr_eq]
      exact hpr
    · simp only [Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 1) (by decide : (0 : Fin 4) ≠ 2),
        Equiv.swap_apply_of_ne_of_ne (by decide : (3 : Fin 4) ≠ 1) (by decide : (3 : Fin 4) ≠ 2),
        Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact hp_eq

private lemma two_pairs_delta_identity (P R w a2 b2 k2 : ℝ)
    (hP0 : P ≠ 0) (hR0 : R ≠ 0) (hP2 : P + 2 ≠ 0) (hR2 : R + 2 ≠ 0)
    (h1mw : 1 - w ≠ 0) (h1w : 1 + w ≠ 0)
    (ha2 : a2 = R ^ 2 * (P ^ 2 * (P + 3) - (P * R) * w * (R + 3)) / (8 * ((P * R) ^ 2 * (1 - w) * (1 + w))))
    (hb2 : b2 = P ^ 2 * (R ^ 2 * (R + 3) - (P * R) * w * (P + 3)) / (8 * ((P * R) ^ 2 * (1 - w) * (1 + w))))
    (hk2 : k2 = 4 + 4 * ((P + R) ^ 2 + 3 * (P + R) - 2 * (P * R)) / (3 * (1 + w)) - (P * R) * w / 3) :
    let u := P + R
    let v := P * R
    24 * v * (P + 2) * (R + 2) * (1 - w) * (1 + w) ^ 2 *
      (a2 * (P + 2) - b2 * (R + 2) + k2 * (b2 / (P + 2) - a2 / (R + 2)) -
        ((1 - P) * (P + 2) - (1 - R) * (R + 2)) / 4) =
      -(P - R) * ((2 * u * (2 * u + 3 - 3 * w) - v * (w ^ 2 + 4 * w + 11)) *
        (v * (u + 5 + w * (u + 1)) + 2 * w * u * (u + 3)) -
        6 * (u + 1) * (v + 2 * u + 4) * v * (1 - w) * (1 + w) ^ 2) := by
  dsimp only
  rw [ha2, hb2, hk2]
  field_simp [hP0, hR0, hP2, hR2, h1mw, h1w]
  ring

private lemma two_pairs_algebra_contra (P R h k a b : ℝ)
    (hR0 : 0 < R) (hRP : R < P) (hP1 : P < 1)
    (hh_ne : h ≠ 0) (hh2_lt : h ^ 2 < P * R) (_hk_pos : 0 < k) (hb0 : 0 < b)
    (hm1 : P ^ 2 * (P + 3) = 8 * a ^ 2 * P ^ 2 + 8 * b ^ 2 * h ^ 2)
    (hm2 : R ^ 2 * (R + 3) = 8 * b ^ 2 * R ^ 2 + 8 * a ^ 2 * h ^ 2)
    (hm3 : (3 * k ^ 2 + h ^ 2 - 12) / 8 = 4 * a ^ 2 * P + 4 * b ^ 2 * R)
    (hp_eq1 : (a * (P + 2) - b * k) ^ 2 = (1 - P) * (P + 2) ^ 2 / 4)
    (hp_eq2 : (a * k - b * (R + 2)) ^ 2 = (1 - R) * (R + 2) ^ 2 / 4)
    (h12 : 12 - k ^ 2 - 3 * h ^ 2 < 0) : False := by
  have hP0 : 0 < P := lt_trans hR0 hRP
  have hh2_pos : 0 < h ^ 2 := sq_pos_of_ne_zero hh_ne
  let u := P + R
  let v := P * R
  let w := h ^ 2 / v
  have hv0 : 0 < v := mul_pos hP0 hR0
  have hw0 : 0 < w := div_pos hh2_pos hv0
  have hw1 : w < 1 := (div_lt_one hv0).mpr hh2_lt
  have h1w : 0 < 1 + w := by linarith
  have h1mw : (1 - w : ℝ) ≠ 0 := by linarith
  have hh2_eq : h ^ 2 = v * w := by dsimp [w]; field_simp [hv0.ne']
  have hd1 : P ^ 2 * R ^ 2 - h ^ 4 = v ^ 2 * (1 - w) * (1 + w) := by
    rw [show h ^ 4 = (h ^ 2) ^ 2 by ring, hh2_eq]; dsimp [v]; ring
  have hden_pos : 0 < P ^ 2 * R ^ 2 - h ^ 4 := by
    rw [hd1]
    have h1mw_pos : 0 < 1 - w := by linarith
    positivity
  have ha2_eq : 8 * a ^ 2 = R ^ 2 * (P ^ 2 * (P + 3) - h ^ 2 * (R + 3)) / (P ^ 2 * R ^ 2 - h ^ 4) := by
    rw [eq_div_iff hden_pos.ne']; linear_combination h ^ 2 * hm2 - R ^ 2 * hm1
  have hb2_eq : 8 * b ^ 2 = P ^ 2 * (R ^ 2 * (R + 3) - h ^ 2 * (P + 3)) / (P ^ 2 * R ^ 2 - h ^ 4) := by
    rw [eq_div_iff hden_pos.ne']; linear_combination h ^ 2 * hm1 - P ^ 2 * hm2
  have hw_ub : w < R * (R + 3) / (P * (P + 3)) := by
    have hb2_pos : 0 < 8 * b ^ 2 := by positivity
    rw [hb2_eq, div_pos_iff_of_pos_right hden_pos] at hb2_pos
    have hP2_pos : 0 < P ^ 2 := sq_pos_of_pos hP0
    have hnum_pos : 0 < R ^ 2 * (R + 3) - h ^ 2 * (P + 3) := by nlinarith only [hb2_pos, hP2_pos]
    rw [hh2_eq] at hnum_pos
    rw [lt_div_iff₀ (by positivity)]
    dsimp [v] at hnum_pos
    nlinarith only [hnum_pos, hR0]
  have hk2_eq : k ^ 2 = 4 + 4 * (u ^ 2 + 3 * u - 2 * v) / (3 * (1 + w)) - v * w / 3 := by
    have h1 : 8 * a ^ 2 * P + 8 * b ^ 2 * R = (u ^ 2 + 3 * u - 2 * v) / (1 + w) := by
      rw [ha2_eq, hb2_eq, hh2_eq, hd1]
      dsimp [u, v]
      field_simp [hP0.ne', hR0.ne', h1mw, h1w.ne']
      ring
    have h2 : (3 * k ^ 2 + v * w - 12) = 4 * (8 * a ^ 2 * P + 8 * b ^ 2 * R) := by
      rw [← hh2_eq]; linarith only [hm3]
    rw [h1] at h2
    field_simp [h1w.ne'] at h2 ⊢
    linarith only [h2]
  have hDelta : a ^ 2 * (P + 2) - b ^ 2 * (R + 2) + k ^ 2 * (b ^ 2 / (P + 2) - a ^ 2 / (R + 2)) -
      ((1 - P) * (P + 2) - (1 - R) * (R + 2)) / 4 = 0 := by
    have hP2 : (P + 2 : ℝ) ≠ 0 := by linarith
    have hR2 : (R + 2 : ℝ) ≠ 0 := by linarith
    have h1 : (a * (P + 2) - b * k) ^ 2 / (P + 2) = (1 - P) * (P + 2) / 4 := by
      rw [hp_eq1]; field_simp [hP2]
    have h2 : (a * k - b * (R + 2)) ^ 2 / (R + 2) = (1 - R) * (R + 2) / 4 := by
      rw [hp_eq2]; field_simp [hR2]
    have hsub : (a * (P + 2) - b * k) ^ 2 / (P + 2) - (a * k - b * (R + 2)) ^ 2 / (R + 2) =
        a ^ 2 * (P + 2) - b ^ 2 * (R + 2) + k ^ 2 * (b ^ 2 / (P + 2) - a ^ 2 / (R + 2)) := by
      field_simp [hP2, hR2]; ring
    linarith only [h1, h2, hsub]
  let x : ℝ := P
  let t : ℝ := R / P
  let z : ℝ := w * P * (P + 3) / (R * (R + 3))
  have hx0 : 0 < x := hP0
  have hx1 : x < 1 := hP1
  have ht0 : 0 < t := div_pos hR0 hP0
  have ht1 : t < 1 := (div_lt_one hP0).mpr hRP
  have hz0 : 0 < z := div_pos (by positivity) (by positivity)
  have hz1 : z < 1 := by
    dsimp [z]
    rw [div_lt_one (by positivity)]
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < P * (P + 3))).mp hw_ub
    linarith
  have hR_xt : R = t * x := by dsimp [t, x]; field_simp [hP0.ne']
  have hu_xt : u = x * (1 + t) := by dsimp [u]; rw [hR_xt]; dsimp [x]; ring
  have hv_xt : v = t * x ^ 2 := by dsimp [v]; rw [hR_xt]; dsimp [x]; ring
  have hw_xtz : w = z * t * (t * x + 3) / (x + 3) := by
    dsimp [z]; rw [hR_xt]
    have hx3 : x + 3 ≠ 0 := by linarith
    have hR3 : t * x * (t * x + 3) ≠ 0 := by positivity
    dsimp [x] at hx3 ⊢
    field_simp [hx3, hR3, hP0.ne']
  have hB0_pos : 0 < p3Eval appA_B0 z t x := by
    have hB_uvw : 0 < u ^ 2 + 3 * u - 6 - 6 * w + 2 * v * (w ^ 2 + w - 1) := by
      rw [hk2_eq, hh2_eq] at h12
      have h12' : (12 - (4 + 4 * (u ^ 2 + 3 * u - 2 * v) / (3 * (1 + w)) - v * w / 3) - 3 * (v * w)) * (3 * (1 + w)) < 0 :=
        mul_neg_of_neg_of_pos h12 (by positivity)
      have hsimp : (12 - (4 + 4 * (u ^ 2 + 3 * u - 2 * v) / (3 * (1 + w)) - v * w / 3) - 3 * (v * w)) * (3 * (1 + w)) =
          -4 * (u ^ 2 + 3 * u - 6 - 6 * w + 2 * v * (w ^ 2 + w - 1)) := by
        field_simp [h1w.ne']; ring
      linarith only [h12', hsimp]
    have hB_eval : p3Eval appA_B0 z t x =
        (x + 3) ^ 2 * (u ^ 2 + 3 * u - 6 - 6 * w + 2 * v * (w ^ 2 + w - 1)) := by
      rw [hu_xt, hv_xt, hw_xtz]
      exact appA_B0_eval_eq z t x (by linarith)
    rw [hB_eval]
    exact mul_pos (by positivity) hB_uvw
  have hE_zero : p3Eval appA_numE z t x = 0 := by
    have hP2 : (P + 2 : ℝ) ≠ 0 := by linarith
    have hR2 : (R + 2 : ℝ) ≠ 0 := by linarith
    have hPR_ne : P - R ≠ 0 := by linarith
    have ha2' : a ^ 2 = R ^ 2 * (P ^ 2 * (P + 3) - (P * R) * w * (R + 3)) / (8 * ((P * R) ^ 2 * (1 - w) * (1 + w))) := by
      have h1 : 8 * a ^ 2 = R ^ 2 * (P ^ 2 * (P + 3) - (P * R) * w * (R + 3)) / ((P * R) ^ 2 * (1 - w) * (1 + w)) := by
        simpa only [hh2_eq, hd1, v] using ha2_eq
      rw [div_mul_eq_div_div_swap, ← h1]; ring
    have hb2' : b ^ 2 = P ^ 2 * (R ^ 2 * (R + 3) - (P * R) * w * (P + 3)) / (8 * ((P * R) ^ 2 * (1 - w) * (1 + w))) := by
      have h1 : 8 * b ^ 2 = P ^ 2 * (R ^ 2 * (R + 3) - (P * R) * w * (P + 3)) / ((P * R) ^ 2 * (1 - w) * (1 + w)) := by
        simpa only [hh2_eq, hd1, v] using hb2_eq
      rw [div_mul_eq_div_div_swap, ← h1]; ring
    have hid := two_pairs_delta_identity P R w (a ^ 2) (b ^ 2) (k ^ 2)
      hP0.ne' hR0.ne' hP2 hR2 h1mw h1w.ne' ha2' hb2' hk2_eq
    have hcomb : 24 * v * (P + 2) * (R + 2) * (1 - w) * (1 + w) ^ 2 *
        (a ^ 2 * (P + 2) - b ^ 2 * (R + 2) + k ^ 2 * (b ^ 2 / (P + 2) - a ^ 2 / (R + 2)) -
          ((1 - P) * (P + 2) - (1 - R) * (R + 2)) / 4) = 0 := by
      rw [hDelta, mul_zero]
    rw [show v = P * R from rfl] at hcomb
    dsimp only at hid
    rw [hid] at hcomb
    have hE_uvw :
        (2 * u * (2 * u + 3 - 3 * w) - v * (w ^ 2 + 4 * w + 11)) *
          (v * (u + 5 + w * (u + 1)) + 2 * w * u * (u + 3)) -
        6 * (u + 1) * (v + 2 * u + 4) * v * (1 - w) * (1 + w) ^ 2 = 0 :=
      (mul_eq_zero.mp hcomb).resolve_left (neg_ne_zero.mpr hPR_ne)
    have hE_eval : p3Eval appA_numE z t x =
        (x + 3) ^ 3 * ((2 * u * (2 * u + 3 - 3 * w) - v * (w ^ 2 + 4 * w + 11)) *
          (v * (u + 5 + w * (u + 1)) + 2 * w * u * (u + 3)) -
          6 * (u + 1) * (v + 2 * u + 4) * v * (1 - w) * (1 + w) ^ 2) := by
      rw [hu_xt, hv_xt, hw_xtz]
      exact appA_numE_eval_eq z t x (by linarith)
    rw [hE_eval, hE_uvw, mul_zero]
  exact appA_incompatibility hx0 hx1 ht0 ht1 hz0 hz1 hB0_pos hE_zero

/-- Theorem 11.1 (Double-transposition case `τ = (0 1)(2 3)`): either `q = r` or `p = s`
(which reduces to `isosceles_case`), since `p ≠ s` and `q ≠ r` violate Appendix A. -/
private lemma two_pairs_ordered_impossible (K : FaceMatrix) (hs : Kᵀ = K)
    (hd : ∀ i, K i i = 1) (ho : ∀ i j, i ≠ j → 1 < K i j ∧ K i j < 2)
    (hp : (normalGram K).PosSemidef) (hr : (normalGram K).rank = 3)
    (S : Fin 4 → ℝ) (hS : ∀ i, 0 < S i) (hker : (normalGram K).mulVec S = 0)
    (d : Fin 4 → ℝ) (hd_pos : ∀ i, 0 < d i)
    (hreg : normalGram K = K * ((4 : ℝ) • diagonal (fun i => d i ^ 2) - vecMulVec d d) * K)
    (hq_eq : K 0 2 = K 1 3) (hr_eq : K 0 3 = K 1 2)
    (hS01 : S 1 = S 0) (hS23 : S 3 = S 2) (hd01 : d 1 = d 0) (hd23 : d 3 = d 2)
    (hps : K 2 3 < K 0 1) (hqr : K 0 2 ≠ K 0 3) : False := by
  have hsym : ∀ i j, K i j = K j i := fun i j => by
    have := congrFun (congrFun hs j) i
    simpa [Matrix.transpose_apply] using this
  let p := K 0 1; let q := K 0 2; let r := K 0 3; let s := K 2 3
  let a := d 0; let b := d 2
  have hb0 : 0 < b := hd_pos 2
  have hp1 : 1 < p := (ho 0 1 (by decide)).1
  have hp2 : p < 2 := (ho 0 1 (by decide)).2
  have hs1 : 1 < s := (ho 2 3 (by decide)).1
  have hq1 : 1 < q := (ho 0 2 (by decide)).1
  have hr1 : 1 < r := (ho 0 3 (by decide)).1
  let P := p - 1; let R := s - 1; let h := q - r; let k := q + r
  have hR0 : 0 < R := by dsimp [R]; linarith
  have hRP : R < P := by dsimp [P, R]; linarith
  have hP1 : P < 1 := by dsimp [P]; linarith
  have hP0 : 0 < P := lt_trans hR0 hRP
  have hh_ne : h ≠ 0 := sub_ne_zero.mpr hqr
  have hk_pos : 0 < k := by dsimp [k]; linarith
  have hh2_lt : h ^ 2 < P * R := by
    let z : Fin 4 → ℝ := ![h, -h, P, -P]
    have hz_ne : z ≠ 0 := by
      intro hz; have := congrFun hz 2; simp [z] at this; linarith
    have hz_sum : ∑ i : Fin 4, z i = 0 := by simp [z, Fin.sum_univ_four]
    have hneg := K_neg_def_on_perp K hd ho hp hr S hS hker z hz_ne hz_sum
    have hval : z ⬝ᵥ K.mulVec z = 2 * P * (h ^ 2 - P * R) := by
      simp only [z, dotProduct, Matrix.mulVec, Fin.sum_univ_four, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, hd 0, hd 1, hd 2, hd 3,
        hsym 1 0, hsym 2 0, hsym 3 0, hsym 2 1, hsym 3 1, hsym 3 2, ← hq_eq, ← hr_eq]
      dsimp [P, R, h, p, q, r, s]
      ring
    rw [hval] at hneg
    nlinarith only [hneg, hP0]
  have hM_entry : ∀ i j : Fin 4,
      normalGram K i j =
        4 * (K i 0 * a ^ 2 * K 0 j + K i 1 * a ^ 2 * K 1 j + K i 2 * b ^ 2 * K 2 j + K i 3 * b ^ 2 * K 3 j) -
        (K i 0 * a + K i 1 * a + K i 2 * b + K i 3 * b) *
        (a * K 0 j + a * K 1 j + b * K 2 j + b * K 3 j) := by
    intro i j
    have hij := congrFun (congrFun hreg i) j
    rw [hij]
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.diagonal_apply, Matrix.vecMulVec_apply, Fin.sum_univ_four, hd01, hd23,
      Fin.isValue, Fin.reduceEq, ↓reduceIte]
    dsimp only [a, b]
    ring
  have heq00 := hM_entry 0 0
  have heq01 := hM_entry 0 1
  have heq22 := hM_entry 2 2
  have heq23 := hM_entry 2 3
  have heq02 := hM_entry 0 2
  have heq03 := hM_entry 0 3
  simp only [normalGram_apply, hd 0, hd 1, hd 2, hd 3, phi_one,
    hsym 1 0, hsym 2 0, hsym 3 0, hsym 2 1, hsym 3 1, hsym 3 2, ← hq_eq, ← hr_eq] at heq00 heq01 heq22 heq23 heq02 heq03
  have hm1 : P ^ 2 * (P + 3) = 8 * a ^ 2 * P ^ 2 + 8 * b ^ 2 * h ^ 2 := by
    have h1 := one_sub_phi p
    have h2 : 1 - phi p = 4 * a ^ 2 * (1 - p) ^ 2 + 4 * b ^ 2 * (q - r) ^ 2 := by
      change 1 = _ at heq00; change phi p = _ at heq01; linear_combination heq00 - heq01
    dsimp [P, h, p, q, r] at h1 h2 ⊢; linarith only [h1, h2]
  have hm2 : R ^ 2 * (R + 3) = 8 * b ^ 2 * R ^ 2 + 8 * a ^ 2 * h ^ 2 := by
    have h1 := one_sub_phi s
    have h2 : 1 - phi s = 4 * b ^ 2 * (1 - s) ^ 2 + 4 * a ^ 2 * (q - r) ^ 2 := by
      change 1 = _ at heq22; change phi s = _ at heq23; linear_combination heq22 - heq23
    dsimp [R, h, s, q, r] at h1 h2 ⊢; linarith only [h1, h2]
  have hm3 : (3 * k ^ 2 + h ^ 2 - 12) / 8 = 4 * a ^ 2 * P + 4 * b ^ 2 * R := by
    have h2 : phi q - phi r = 4 * a ^ 2 * (1 - p) * (q - r) + 4 * b ^ 2 * (q - r) * (1 - s) := by
      change phi q = _ at heq02; change phi r = _ at heq03; linear_combination heq02 - heq03
    have hphi : phi q - phi r = -h * (3 * k ^ 2 + h ^ 2 - 12) / 8 := by
      unfold phi; dsimp [k, h]; ring
    rw [hphi] at h2
    have h3 : h * ((3 * k ^ 2 + h ^ 2 - 12) / 8 - (4 * a ^ 2 * P + 4 * b ^ 2 * R)) = 0 := by
      dsimp [P, R, h]; linarith only [h2]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left hh_ne)
  have hp_eq1 : (a * (P + 2) - b * k) ^ 2 = (1 - P) * (P + 2) ^ 2 / 4 := by
    have h1 := one_add_phi p
    have h2 : 1 + phi p = 2 * (a * (1 + p) - b * (q + r)) ^ 2 := by
      change 1 = _ at heq00; change phi p = _ at heq01; linear_combination heq00 + heq01
    dsimp [P, k, p, q, r] at h1 h2 ⊢; linarith only [h1, h2]
  have hp_eq2 : (a * k - b * (R + 2)) ^ 2 = (1 - R) * (R + 2) ^ 2 / 4 := by
    have h1 := one_add_phi s
    have h2 : 1 + phi s = 2 * (a * (q + r) - b * (1 + s)) ^ 2 := by
      change 1 = _ at heq22; change phi s = _ at heq23; linear_combination heq22 + heq23
    dsimp [R, k, s, q, r] at h1 h2 ⊢; linarith only [h1, h2]
  have h12 : 12 - k ^ 2 - 3 * h ^ 2 < 0 := by
    have h0 := congrFun hker 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pi.zero_apply, normalGram_apply,
      hd 0, phi_one, hS01, hS23] at h0
    change 1 * S 0 + phi p * S 0 + phi q * S 2 + phi r * S 2 = 0 at h0
    have h1p : 0 < 1 + phi p := by rw [one_add_phi]; positivity
    have hS0 : 0 < S 0 := hS 0
    have hS2 : 0 < S 2 := hS 2
    have hphi_neg : phi q + phi r < 0 := by nlinarith only [h0, h1p, hS0, hS2]
    have hphi_id : phi q + phi r = k * (12 - k ^ 2 - 3 * h ^ 2) / 8 := by
      unfold phi; dsimp [k, h]; ring
    rw [hphi_id] at hphi_neg
    nlinarith only [hphi_neg, hk_pos]
  exact two_pairs_algebra_contra P R h k a b hR0 hRP hP1 hh_ne hh2_lt hk_pos hb0
    hm1 hm2 hm3 hp_eq1 hp_eq2 h12

-- ### Section 5: Appendix B — Computable Elimination, 2D Bernstein, and Interval Verification

-- #### 5.1: Exact Division, Pseudo-Remainder, and Pseudo-GCD on `Poly1`

private def p1Content (p : Poly1) : ℕ :=
  p.foldl (fun g c => Nat.gcd g c.natAbs) 0

private def p1Prim (p : Poly1) : Poly1 :=
  let p' := p1Trim p
  let g := p1Content p'
  if g ≤ 1 then p' else p'.map (fun c => c / (g : ℤ))

private lemma p1Content_dvd (p : Poly1) : ∀ c ∈ p, ((p1Content p : ℕ) : ℤ) ∣ c := by
  unfold p1Content
  have hgen : ∀ (l : List ℤ) (init : ℕ),
      ((l.foldl (fun g c => Nat.gcd g c.natAbs) init : ℕ) : ℤ) ∣ (init : ℤ) ∧
      ∀ c ∈ l, ((l.foldl (fun g c => Nat.gcd g c.natAbs) init : ℕ) : ℤ) ∣ c := by
    intro l
    induction l with
    | nil =>
      intro init
      exact ⟨dvd_refl _, fun _ h => by simp at h⟩
    | cons a l ih =>
      intro init
      have ⟨h1, h2⟩ := ih (Nat.gcd init a.natAbs)
      refine ⟨dvd_trans h1 (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _)), ?_⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hmem
      · exact dvd_trans h1 (Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right _ _))
      · exact h2 c hmem
  exact (hgen p 0).2

private lemma p1Eval_prim_zero {p : Poly1} {x : ℝ} (h : p1Eval p x = 0) :
    p1Eval (p1Prim p) x = 0 := by
  unfold p1Prim
  set p' := p1Trim p
  have hp' : p1Eval p' x = 0 := by rwa [p1Eval_trim]
  set g := p1Content p'
  dsimp only
  split_ifs with hg
  · exact hp'
  · have hg0 : (g : ℝ) ≠ 0 := by
      have : 0 < g := by omega
      exact_mod_cast this.ne'
    have hscale : p1Scale (g : ℤ) (p'.map (fun c => c / (g : ℤ))) = p' := by
      have hne : (g : ℤ) ≠ 0 := by omega
      simp only [p1Scale, if_neg hne, List.map_map]
      have hmap : ∀ (l : List ℤ), (∀ c ∈ l, (g : ℤ) ∣ c) →
          l.map ((fun y => (g : ℤ) * y) ∘ fun c => c / (g : ℤ)) = l := by
        intro l hl
        induction l with
        | nil => rfl
        | cons a l ih =>
          simp only [List.map_cons, Function.comp_apply]
          have ha : (g : ℤ) * (a / (g : ℤ)) = a := Int.mul_ediv_cancel' (hl a (List.mem_cons_self ..))
          rw [ha, ih (fun c hc => hl c (List.mem_cons_of_mem a hc))]
      exact hmap p' (p1Content_dvd p')
    have hmul : (((g : ℤ) : ℝ)) * p1Eval (p'.map (fun c => c / (g : ℤ))) x = 0 := by
      rw [← p1Eval_scale, hscale, hp']
    push_cast at hmul
    exact (mul_eq_zero.mp hmul).resolve_left hg0

private def p1PseudoRemStep (a b : Poly1) : Poly1 :=
  let a' := p1Trim a
  let b' := p1Trim b
  if a'.length < b'.length ∨ b'.length = 0 then a'
  else
    let la := a'.getLastD 0
    let lb := b'.getLastD 0
    let k := a'.length - b'.length
    let g := Nat.gcd la.natAbs lb.natAbs
    let m1 := if g = 0 then lb else lb / (g : ℤ)
    let m2 := if g = 0 then la else la / (g : ℤ)
    p1Trim (p1Sub (p1Scale m1 a') (p1Scale m2 (List.replicate k 0 ++ b')))

private def p1PseudoRemFuel : ℕ → Poly1 → Poly1 → Poly1
  | 0, a, _ => p1Trim a
  | n + 1, a, b =>
    let a' := p1Trim a
    let b' := p1Trim b
    if a'.length < b'.length ∨ b'.length = 0 then a'
    else p1PseudoRemFuel n (p1PseudoRemStep a' b') b'

private def p1PseudoGcdFuel : ℕ → Poly1 → Poly1 → Poly1
  | 0, a, _ => p1Prim a
  | n + 1, a, b =>
    let a' := p1Prim a
    let b' := p1Prim b
    if b'.isEmpty then a'
    else
      let r := p1PseudoRemFuel (a'.length + 1) a' b'
      p1PseudoGcdFuel n b' (p1Prim r)

private lemma p1Eval_replicate_zero (k : ℕ) (x : ℝ) :
    p1Eval (List.replicate k 0) x = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, p1Eval_cons, ih]

private lemma p1Eval_pseudoRemStep_zero {a b : Poly1} {x : ℝ}
    (ha : p1Eval a x = 0) (hb : p1Eval b x = 0) :
    p1Eval (p1PseudoRemStep a b) x = 0 := by
  unfold p1PseudoRemStep
  have ha' : p1Eval (p1Trim a) x = 0 := by rwa [p1Eval_trim]
  have hb' : p1Eval (p1Trim b) x = 0 := by rwa [p1Eval_trim]
  dsimp only
  split_ifs with hcond
  · exact ha'
  · rw [p1Eval_trim, p1Eval_sub, p1Eval_scale, p1Eval_scale, p1Eval_append,
      p1Eval_replicate_zero, ha', hb']
    ring
  · rw [p1Eval_trim, p1Eval_sub, p1Eval_scale, p1Eval_scale, p1Eval_append,
      p1Eval_replicate_zero, ha', hb']
    ring

private lemma p1Eval_pseudoRemFuel_zero : ∀ (n : ℕ) {a b : Poly1} {x : ℝ},
    p1Eval a x = 0 → p1Eval b x = 0 → p1Eval (p1PseudoRemFuel n a b) x = 0
  | 0, a, _, x, ha, _ => by simp [p1PseudoRemFuel, p1Eval_trim, ha]
  | n + 1, a, b, x, ha, hb => by
    unfold p1PseudoRemFuel
    have ha' : p1Eval (p1Trim a) x = 0 := by rwa [p1Eval_trim]
    have hb' : p1Eval (p1Trim b) x = 0 := by rwa [p1Eval_trim]
    dsimp only
    split_ifs
    · exact ha'
    · exact p1Eval_pseudoRemFuel_zero n (p1Eval_pseudoRemStep_zero ha' hb') hb'

private lemma p1Eval_pseudoGcdFuel_zero : ∀ (n : ℕ) {a b : Poly1} {x : ℝ},
    p1Eval a x = 0 → p1Eval b x = 0 → p1Eval (p1PseudoGcdFuel n a b) x = 0
  | 0, a, _, x, ha, _ => p1Eval_prim_zero ha
  | n + 1, a, b, x, ha, hb => by
    unfold p1PseudoGcdFuel
    have ha' : p1Eval (p1Prim a) x = 0 := p1Eval_prim_zero ha
    have hb' : p1Eval (p1Prim b) x = 0 := p1Eval_prim_zero hb
    dsimp only
    split_ifs
    · exact ha'
    · exact p1Eval_pseudoGcdFuel_zero n hb'
        (p1Eval_prim_zero (p1Eval_pseudoRemFuel_zero _ ha' hb'))

private def p1DivExactFuel : ℕ → Poly1 → Poly1 → Poly1 → Option Poly1
  | 0, a, _, acc => if (p1Trim a).isEmpty then some acc else none
  | n + 1, a, b, acc =>
    let a' := p1Trim a
    let b' := p1Trim b
    if a'.isEmpty then some acc
    else if a'.length < b'.length ∨ b'.isEmpty then none
    else
      let la := a'.getLastD 0
      let lb := b'.getLastD 0
      if lb = 0 ∨ la % lb ≠ 0 then none
      else
        let c := la / lb
        let k := a'.length - b'.length
        let term := List.replicate k 0 ++ [c]
        let aNext := p1Trim (p1Sub a' (p1Scale c (List.replicate k 0 ++ b')))
        p1DivExactFuel n aNext b' (p1Add acc term)

private def p1DivExact (a b : Poly1) : Poly1 :=
  (p1DivExactFuel (a.length + 1) a b []).getD []

private def p2Trim (p : Poly2) : Poly2 :=
  ((p.map p1Trim).reverse.dropWhile (fun r => r.isEmpty)).reverse

private def p2DivExact1 (p : Poly2) (f : Poly1) : Poly2 :=
  p2Trim (p.map (fun c => p1DivExact c f))

private lemma p2Eval_trim (p : Poly2) (t x : ℝ) : p2Eval (p2Trim p) t x = p2Eval p t x := by
  unfold p2Trim
  have hmap : ∀ l : Poly2, p2Eval (l.map p1Trim) t x = p2Eval l t x := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.map_cons, p2Eval_cons, p1Eval_trim, ih]
  have happend : ∀ l₁ l₂ : Poly2, p2Eval (l₁ ++ l₂) t x = p2Eval l₁ t x + x ^ l₁.length * p2Eval l₂ t x := by
    intro l₁ l₂
    induction l₁ with
    | nil => simp [p2Eval_nil]
    | cons a l₁ ih =>
      simp only [List.cons_append, p2Eval_cons, List.length_cons, ih, pow_succ']
      ring
  have hdrop : ∀ l : Poly2, p2Eval (l.dropWhile (fun r => r.isEmpty)).reverse t x = p2Eval l.reverse t x := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      by_cases ha : a.isEmpty = true
      · have ha' : a = [] := List.isEmpty_iff.mp ha
        subst ha'
        simp only [List.dropWhile_cons, List.isEmpty_nil, ↓reduceIte, List.reverse_cons,
          happend, p2Eval_cons, p2Eval_nil, p1Eval_nil, mul_zero, add_zero]
        exact ih
      · have hf : a.isEmpty = false := Bool.eq_false_iff.mpr ha
        simp only [List.dropWhile_cons, hf, Bool.false_eq_true, ↓reduceIte]
  rw [hdrop, List.reverse_reverse, hmap]

-- #### 5.2: Universal Cubic-Quadratic Sylvester Resultant Identity

private def res32 (f g : Poly2) : Poly1 :=
  let a0 := f.getD 0 []; let a1 := f.getD 1 []; let a2 := f.getD 2 []; let a3 := f.getD 3 []
  let b0 := g.getD 0 []; let b1 := g.getD 1 []; let b2 := g.getD 2 []
  let a00 := p1Mul a0 a0; let a01 := p1Mul a0 a1; let a02 := p1Mul a0 a2; let a03 := p1Mul a0 a3
  let a11 := p1Mul a1 a1; let a12 := p1Mul a1 a2; let a13 := p1Mul a1 a3
  let a22 := p1Mul a2 a2; let a23 := p1Mul a2 a3; let a33 := p1Mul a3 a3
  let b00 := p1Mul b0 b0; let b01 := p1Mul b0 b1; let b02 := p1Mul b0 b2
  let b11 := p1Mul b1 b1; let b12 := p1Mul b1 b2; let b22 := p1Mul b2 b2
  let b000 := p1Mul b0 b00; let b001 := p1Mul b0 b01; let b002 := p1Mul b0 b02
  let b011 := p1Mul b0 b11; let b012 := p1Mul b0 b12; let b022 := p1Mul b0 b22
  let b111 := p1Mul b1 b11; let b112 := p1Mul b1 b12; let b122 := p1Mul b1 b22
  let b222 := p1Mul b2 b22
  p1Trim <|
    p1Add (p1Mul a33 b000) <|
    p1Add (p1Scale (-1) (p1Mul a23 b001)) <|
    p1Add (p1Mul (p1Sub a22 (p1Scale 2 a13)) b002) <|
    p1Add (p1Mul a13 b011) <|
    p1Add (p1Mul (p1Sub (p1Scale 3 a03) a12) b012) <|
    p1Add (p1Mul (p1Sub a11 (p1Scale 2 a02)) b022) <|
    p1Add (p1Scale (-1) (p1Mul a03 b111)) <|
    p1Add (p1Mul a02 b112) <|
    p1Add (p1Scale (-1) (p1Mul a01 b122))
      (p1Mul a00 b222)

private lemma res32_eval_zero_of_common_root (f g : Poly2)
    (hf_len : f.length = 4) (hg_len : g.length = 3)
    {t x : ℝ} (hf : p2Eval f t x = 0) (hg : p2Eval g t x = 0) :
    p1Eval (res32 f g) t = 0 := by
  rcases f with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩⟩ <;> simp at hf_len
  rcases g with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | _⟩⟩⟩ <;> simp at hg_len
  let A0 := p1Eval a0 t; let A1 := p1Eval a1 t; let A2 := p1Eval a2 t; let A3 := p1Eval a3 t
  let B0 := p1Eval b0 t; let B1 := p1Eval b1 t; let B2 := p1Eval b2 t
  have hf' : A0 + x * (A1 + x * (A2 + x * A3)) = 0 := by
    simpa [A0, A1, A2, A3, p2Eval_cons, p2Eval_nil] using hf
  have hg' : B0 + x * (B1 + x * B2) = 0 := by
    simpa [B0, B1, B2, p2Eval_cons, p2Eval_nil] using hg
  have hres : p1Eval (res32 [a0, a1, a2, a3] [b0, b1, b2]) t =
      A3 ^ 2 * B0 ^ 3 - A2 * A3 * B0 ^ 2 * B1 + A2 ^ 2 * B0 ^ 2 * B2 +
      A1 * A3 * B0 * B1 ^ 2 - 2 * A1 * A3 * B0 ^ 2 * B2 - A1 * A2 * B0 * B1 * B2 +
      A1 ^ 2 * B0 * B2 ^ 2 - A0 * A3 * B1 ^ 3 + 3 * A0 * A3 * B0 * B1 * B2 +
      A0 * A2 * B1 ^ 2 * B2 - 2 * A0 * A2 * B0 * B2 ^ 2 - A0 * A1 * B1 * B2 ^ 2 +
      A0 ^ 2 * B2 ^ 3 := by
    unfold res32
    simp only [List.getD_cons_zero, List.getD_cons_succ, p1Eval_trim, p1Eval_add, p1Eval_sub,
      p1Eval_scale, p1Eval_mul]
    push_cast
    dsimp only [A0, A1, A2, A3, B0, B1, B2]
    ring
  rw [hres]
  let U1 := -(A3 * B1 ^ 2 * B2) + A3 * B0 * B2 ^ 2 + A2 * B1 * B2 ^ 2 - A1 * B2 ^ 3
  let U0 := -(A3 * B1 ^ 3) + 2 * A3 * B0 * B1 * B2 + A2 * B1 ^ 2 * B2 - A2 * B0 * B2 ^ 2 -
    A1 * B1 * B2 ^ 2 + A0 * B2 ^ 3
  let V2 := A3 ^ 2 * B1 ^ 2 - A3 ^ 2 * B0 * B2 - A2 * A3 * B1 * B2 + A1 * A3 * B2 ^ 2
  let V1 := -(A3 ^ 2 * B0 * B1) + A2 * A3 * B1 ^ 2 - A2 ^ 2 * B1 * B2 + A1 * A2 * B2 ^ 2 -
    A0 * A3 * B2 ^ 2
  let V0 := A3 ^ 2 * B0 ^ 2 - A2 * A3 * B0 * B1 + A2 ^ 2 * B0 * B2 + A1 * A3 * B1 ^ 2 -
    2 * A1 * A3 * B0 * B2 - A1 * A2 * B1 * B2 + A1 ^ 2 * B2 ^ 2 + A0 * A3 * B1 * B2 -
    A0 * A2 * B2 ^ 2
  linear_combination (U1 * x + U0) * hf' + (V2 * x ^ 2 + V1 * x + V0) * hg'

-- #### 5.2b: Base-32 Block Polynomials (`BPoly := Poly2` at `x = t^32`) for Fast Resultant Verification

private lemma p1Eval_take_add_drop : ∀ (n : ℕ) (p : Poly1) (t : ℝ),
    p1Eval (p.take n) t + t ^ n * p1Eval (p.drop n) t = p1Eval p t
  | 0, p, t => by simp [p1Eval_nil]
  | n + 1, [], t => by simp [p1Eval_nil]
  | n + 1, a :: p, t => by
    simp only [List.take_succ_cons, List.drop_succ_cons, p1Eval_cons, pow_succ']
    have ih := p1Eval_take_add_drop n p t
    linear_combination t * ih

private def bNormAux : Poly1 → Poly2 → Poly2
  | carry, [] => [carry.take 32, carry.drop 32]
  | carry, x :: xs =>
    let s := p1Add carry x
    s.take 32 :: bNormAux (s.drop 32) xs

private lemma p2Eval_bNormAux : ∀ (b : Poly2) (carry : Poly1) (t : ℝ),
    p2Eval (bNormAux carry b) t (t ^ 32) = p1Eval carry t + p2Eval b t (t ^ 32)
  | [], carry, t => by
    simp only [bNormAux, p2Eval_cons, p2Eval_nil, mul_zero, add_zero]
    exact p1Eval_take_add_drop 32 carry t
  | x :: xs, carry, t => by
    simp only [bNormAux, p2Eval_cons]
    rw [p2Eval_bNormAux xs ((p1Add carry x).drop 32) t]
    have htd := p1Eval_take_add_drop 32 (p1Add carry x) t
    rw [p1Eval_add] at htd
    linear_combination htd

private def bNorm (b : Poly2) : Poly2 := p2Trim (bNormAux [] b)

private lemma p2Eval_bNorm (b : Poly2) (t : ℝ) :
    p2Eval (bNorm b) t (t ^ 32) = p2Eval b t (t ^ 32) := by
  rw [bNorm, p2Eval_trim, p2Eval_bNormAux, p1Eval_nil, zero_add]

private def bOfP1 (p : Poly1) : Poly2 :=
  p2Trim [p.take 32, (p.drop 32).take 32, (p.drop 64).take 32, p.drop 96]

private lemma p2Eval_bOfP1 (p : Poly1) (t : ℝ) :
    p2Eval (bOfP1 p) t (t ^ 32) = p1Eval p t := by
  rw [bOfP1, p2Eval_trim]
  simp only [p2Eval_cons, p2Eval_nil, mul_zero, add_zero]
  have h1 := p1Eval_take_add_drop 32 p t
  have h2 := p1Eval_take_add_drop 32 (p.drop 32) t
  have h3 := p1Eval_take_add_drop 32 (p.drop 64) t
  rw [List.drop_drop] at h2 h3
  norm_num at h2 h3
  linear_combination h1 + t ^ 32 * h2 + t ^ 64 * h3

private def bAdd (p q : Poly2) : Poly2 := bNorm (p2Add p q)
private def bSub (p q : Poly2) : Poly2 := bNorm (p2Sub p q)
private def bScaleZ (c : ℤ) (p : Poly2) : Poly2 := bNorm (p2Scale1 [c] p)
private def bScaleP1 (c : Poly1) (q : Poly2) : Poly2 := bNorm (q.map (fun b => p1Mul c b))

private lemma p2Eval_bScaleP1 (c : Poly1) (q : Poly2) (t : ℝ) :
    p2Eval (bScaleP1 c q) t (t ^ 32) = p1Eval c t * p2Eval q t (t ^ 32) := by
  rw [bScaleP1, p2Eval_bNorm]
  induction q with
  | nil => simp [p2Eval_nil]
  | cons b q ih =>
    simp only [List.map_cons, p2Eval_cons, p1Eval_mul, ih]
    ring

private def bMul : Poly2 → Poly2 → Poly2
  | [], _ => []
  | a :: p, q => bAdd (bScaleP1 a q) ([] :: bMul p q)

private lemma p2Eval_bAdd (p q : Poly2) (t : ℝ) :
    p2Eval (bAdd p q) t (t ^ 32) = p2Eval p t (t ^ 32) + p2Eval q t (t ^ 32) := by
  rw [bAdd, p2Eval_bNorm, p2Eval_add]

private lemma p2Eval_bSub (p q : Poly2) (t : ℝ) :
    p2Eval (bSub p q) t (t ^ 32) = p2Eval p t (t ^ 32) - p2Eval q t (t ^ 32) := by
  rw [bSub, p2Eval_bNorm, p2Eval_sub]

private lemma p2Eval_bScaleZ (c : ℤ) (p : Poly2) (t : ℝ) :
    p2Eval (bScaleZ c p) t (t ^ 32) = (c : ℝ) * p2Eval p t (t ^ 32) := by
  rw [bScaleZ, p2Eval_bNorm, p2Eval_scale1]
  simp [p1Eval_cons, p1Eval_nil]

private lemma p2Eval_bMul (p q : Poly2) (t : ℝ) :
    p2Eval (bMul p q) t (t ^ 32) = p2Eval p t (t ^ 32) * p2Eval q t (t ^ 32) := by
  induction p with
  | nil => simp [bMul, p2Eval_nil]
  | cons a p ih =>
    simp only [bMul, p2Eval_bAdd, p2Eval_bScaleP1, p2Eval_cons, p1Eval_nil, zero_add, ih]
    ring

private def res32B (f g : Poly2) : Poly2 :=
  let a0 := bOfP1 (f.getD 0 []); let a1 := bOfP1 (f.getD 1 [])
  let a2 := bOfP1 (f.getD 2 []); let a3 := bOfP1 (f.getD 3 [])
  let b0 := bOfP1 (g.getD 0 []); let b1 := bOfP1 (g.getD 1 []); let b2 := bOfP1 (g.getD 2 [])
  let a00 := bMul a0 a0; let a01 := bMul a0 a1; let a02 := bMul a0 a2; let a03 := bMul a0 a3
  let a11 := bMul a1 a1; let a12 := bMul a1 a2; let a13 := bMul a1 a3
  let a22 := bMul a2 a2; let a23 := bMul a2 a3; let a33 := bMul a3 a3
  let b00 := bMul b0 b0; let b01 := bMul b0 b1; let b02 := bMul b0 b2
  let b11 := bMul b1 b1; let b12 := bMul b1 b2; let b22 := bMul b2 b2
  let b000 := bMul b0 b00; let b001 := bMul b0 b01; let b002 := bMul b0 b02
  let b011 := bMul b0 b11; let b012 := bMul b0 b12; let b022 := bMul b0 b22
  let b111 := bMul b1 b11; let b112 := bMul b1 b12; let b122 := bMul b1 b22
  let b222 := bMul b2 b22
  bNorm <|
  p2Add (bMul a33 b000) <|
  p2Add (p2Scale1 [-1] (bMul a23 b001)) <|
  p2Add (bMul (p2Sub a22 (p2Scale1 [2] a13)) b002) <|
  p2Add (bMul a13 b011) <|
  p2Add (bMul (p2Sub (p2Scale1 [3] a03) a12) b012) <|
  p2Add (bMul (p2Sub a11 (p2Scale1 [2] a02)) b022) <|
  p2Add (p2Scale1 [-1] (bMul a03 b111)) <|
  p2Add (bMul a02 b112) <|
  p2Add (p2Scale1 [-1] (bMul a01 b122))
    (bMul a00 b222)

private lemma res32B_eval_zero_of_common_root (f g : Poly2)
    (hf_len : f.length = 4) (hg_len : g.length = 3)
    {t x : ℝ} (hf : p2Eval f t x = 0) (hg : p2Eval g t x = 0) :
    p2Eval (res32B f g) t (t ^ 32) = 0 := by
  have h1 := res32_eval_zero_of_common_root f g hf_len hg_len hf hg
  have heq : p2Eval (res32B f g) t (t ^ 32) = p1Eval (res32 f g) t := by
    unfold res32B res32
    simp only [p2Eval_bNorm, p2Eval_add, p2Eval_sub, p2Eval_scale1, p2Eval_bMul, p2Eval_bOfP1,
      p1Eval_trim, p1Eval_add, p1Eval_sub, p1Eval_scale, p1Eval_mul, p1Eval_cons, p1Eval_nil,
      mul_zero, add_zero]
  rw [heq, h1]

-- #### 5.3: 2D Integer Bernstein Positivity Checker for `Poly2`

private def p2Shift (p : Poly2) (ta tb Dt pa pb Dp : ℤ) : Poly2 :=
  let dp := p.length - 1
  let dt := p.foldl (fun m c => max m (c.length - 1)) 0
  -- Shift each T-poly to degree dt on [ta/Dt, tb/Dt] (multiplying by Dt^(dt - (c.length - 1)) so all have common factor Dt^dt)
  let pT : Poly2 := p.map (fun c =>
    if c.isEmpty then []
    else p1Scale (Dt ^ (dt - (c.length - 1))) (p1Shift c ta tb Dt))
  -- Now shift outer variable x on [pa/Dp, pb/Dp]
  let linP : Poly2 := [[pa], [pb - pa]]
  let rec p2Pow (q : Poly2) : ℕ → Poly2
    | 0 => [[1]]
    | n + 1 => p2Mul q (p2Pow q n)
  (List.range pT.length).foldl
    (fun acc k =>
      let c := pT.getD k []
      if c.isEmpty then acc
      else p2Add acc (p2Scale1 (p1Scale (Dp ^ (dp - k)) c) (p2Pow linP k)))
    []

private lemma p2Eval_shift (p : Poly2) (ta tb Dt pa pb Dp : ℤ)
    (hDt : (Dt : ℝ) ≠ 0) (hDp : (Dp : ℝ) ≠ 0) (u v : ℝ) :
    let dt := p.foldl (fun m c => max m (c.length - 1)) 0
    let dp := p.length - 1
    p2Eval (p2Shift p ta tb Dt pa pb Dp) u v =
      (Dt : ℝ) ^ dt * (Dp : ℝ) ^ dp *
        p2Eval p (((ta : ℝ) + ((tb : ℝ) - (ta : ℝ)) * u) / (Dt : ℝ))
          (((pa : ℝ) + ((pb : ℝ) - (pa : ℝ)) * v) / (Dp : ℝ)) := by
  dsimp only
  unfold p2Shift
  set dt := p.foldl (fun m c => max m (c.length - 1)) 0
  set dp := p.length - 1
  have hdt_ge : ∀ c ∈ p, c.length - 1 ≤ dt := by
    have hgen : ∀ (l : Poly2) (init : ℕ),
        init ≤ l.foldl (fun m c => max m (c.length - 1)) init ∧
        ∀ c ∈ l, c.length - 1 ≤ l.foldl (fun m c => max m (c.length - 1)) init := by
      intro l
      induction l with
      | nil => intro init; exact ⟨le_rfl, fun _ h => by simp at h⟩
      | cons a l ih =>
        intro init
        have ⟨h1, h2⟩ := ih (max init (a.length - 1))
        refine ⟨le_trans (le_max_left _ _) h1, ?_⟩
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hm
        · exact le_trans (le_max_right _ _) h1
        · exact h2 c hm
    exact (hgen p 0).2
  set pT : Poly2 := p.map (fun c =>
    if c.isEmpty then []
    else p1Scale (Dt ^ (dt - (c.length - 1))) (p1Shift c ta tb Dt))
  set linP : Poly2 := [[pa], [pb - pa]]
  have hpow : ∀ k, p2Eval (p2Shift.p2Pow linP k) u v = ((pa : ℝ) + ((pb : ℝ) - (pa : ℝ)) * v) ^ k := by
    intro k
    induction k with
    | zero => simp [p2Shift.p2Pow, p2Eval_cons, p2Eval_nil, p1Eval_cons, p1Eval_nil]
    | succ k ih =>
      simp only [p2Shift.p2Pow, p2Eval_mul, ih, linP, p2Eval_cons, p2Eval_nil, p1Eval_cons, p1Eval_nil]
      push_cast
      ring
  have hfold : ∀ (l : List ℕ) (init : Poly2),
      p2Eval (l.foldl (fun acc k =>
        let c := pT.getD k []
        if c.isEmpty then acc
        else p2Add acc (p2Scale1 (p1Scale (Dp ^ (dp - k)) c) (p2Shift.p2Pow linP k))) init) u v =
      p2Eval init u v + (l.map (fun k =>
        (Dp : ℝ) ^ (dp - k) * p1Eval (pT.getD k []) u * ((pa : ℝ) + ((pb : ℝ) - (pa : ℝ)) * v) ^ k)).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons k l ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      split_ifs with hc
      · have hnil : pT.getD k [] = [] := List.isEmpty_iff.mp hc
        rw [hnil, p1Eval_nil]; ring
      · rw [p2Eval_add, p2Eval_scale1, p1Eval_scale, hpow]
        push_cast
        ring
  rw [hfold, p2Eval_nil, zero_add, list_range_map_sum]
  have hlenT : pT.length = p.length := List.length_map ..
  rw [hlenT, p2Eval_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  have hk' : k < pT.length := by omega
  have hc_mem : p[k] ∈ p := List.getElem_mem hk
  have hc_le : p[k].length - 1 ≤ dt := hdt_ge p[k] hc_mem
  have hgetP : p.getD k [] = p[k] := List.getD_eq_getElem p [] hk
  have hgetT : pT.getD k [] =
      if p[k].isEmpty then []
      else p1Scale (Dt ^ (dt - (p[k].length - 1))) (p1Shift p[k] ta tb Dt) := by
    rw [List.getD_eq_getElem pT [] hk']
    simp [pT]
  rw [hgetP, hgetT]
  split_ifs with hemp
  · have hnil : p[k] = [] := List.isEmpty_iff.mp hemp
    rw [hnil, p1Eval_nil, p1Eval_nil]; ring
  · rw [p1Eval_scale, p1Eval_shift p[k] ta tb Dt hDt u]
    have hpowDt : (Dt : ℝ) ^ dt = (Dt : ℝ) ^ (dt - (p[k].length - 1)) * (Dt : ℝ) ^ (p[k].length - 1) := by
      rw [← pow_add, Nat.sub_add_cancel hc_le]
    have hkd : k ≤ dp := by omega
    have hpowDp : (Dp : ℝ) ^ dp = (Dp : ℝ) ^ (dp - k) * (Dp : ℝ) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hkd]
    rw [div_pow, hpowDt, hpowDp]
    have hDpk : (Dp : ℝ) ^ k ≠ 0 := pow_ne_zero k hDp
    push_cast
    field_simp [hDpk]

private def bern2Coeff (np nt : ℕ) (p : Poly2) (i j : ℕ) : ℤ :=
  (List.range (i + 1)).foldl (fun accA a =>
    accA + ((Nat.choose (np - a) (i - a) : ℕ) : ℤ) * bern1Coeff nt (p.getD a []) j) 0

private lemma bern2Coeff_eq_sum (np nt : ℕ) (p : Poly2) (i j : ℕ) :
    (bern2Coeff np nt p i j : ℝ) =
      ∑ a ∈ Finset.range (i + 1),
        ((Nat.choose (np - a) (i - a) : ℕ) : ℝ) * (bern1Coeff nt (p.getD a []) j : ℝ) := by
  unfold bern2Coeff
  rw [foldl_add_eq_sum, zero_add, list_range_map_sum]
  push_cast
  rfl

private def p2BoundsOk (np nt : ℕ) (p : Poly2) : Bool :=
  (p.length ≤ np + 1) && p.all (fun c => c.length ≤ nt + 1)

private lemma p2Eval_eq_bern2_sum (np nt : ℕ) (p : Poly2)
    (hb : p2BoundsOk np nt p = true) (u v : ℝ) :
    p2Eval p u v =
      ∑ i ∈ Finset.range (np + 1), ∑ j ∈ Finset.range (nt + 1),
        (bern2Coeff np nt p i j : ℝ) * (v ^ i * (1 - v) ^ (np - i)) * (u ^ j * (1 - u) ^ (nt - j)) := by
  unfold p2BoundsOk at hb
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hb
  rcases hb with ⟨hp_len, hc_all⟩
  have hcl : ∀ a, (p.getD a []).length ≤ nt + 1 := by
    intro a
    by_cases ha : a < p.length
    · rw [List.getD_eq_getElem _ _ ha]; exact hc_all _ (List.getElem_mem ha)
    · rw [List.getD_eq_default _ _ (not_lt.mp ha)]; simp
  rw [p2Eval_eq_sum]
  have hpad : ∑ a ∈ Finset.range p.length, p1Eval (p.getD a []) u * v ^ a =
      ∑ a ∈ Finset.range (np + 1), p1Eval (p.getD a []) u * v ^ a := by
    refine Finset.sum_subset (Finset.range_mono hp_len) fun a _ ha => ?_
    rw [Finset.mem_range, not_lt] at ha
    rw [List.getD_eq_default _ _ ha, p1Eval_nil, zero_mul]
  rw [hpad]
  have hstep : ∑ a ∈ Finset.range (np + 1), p1Eval (p.getD a []) u * v ^ a =
      ∑ a ∈ Finset.range (np + 1), ∑ i ∈ Finset.range (np + 1), ∑ j ∈ Finset.range (nt + 1),
        if a ≤ i then
          ((Nat.choose (np - a) (i - a) : ℕ) : ℝ) * (bern1Coeff nt (p.getD a []) j : ℝ) *
            (v ^ i * (1 - v) ^ (np - i)) * (u ^ j * (1 - u) ^ (nt - j))
        else 0 := by
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mem_range] at ha
    rw [p1Eval_eq_bern1_sum nt (p.getD a []) (hcl a) u, pow_eq_bern_sum np a (by omega) v]
    have hfi : (Finset.range (np + 1)).filter (fun i => a ≤ i) = Finset.Icc a np := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
    calc (∑ j ∈ Finset.range (nt + 1), (bern1Coeff nt (p.getD a []) j : ℝ) * u ^ j * (1 - u) ^ (nt - j)) *
          (∑ i ∈ Finset.Icc a np, ((Nat.choose (np - a) (i - a) : ℕ) : ℝ) * v ^ i * (1 - v) ^ (np - i))
        = ∑ i ∈ Finset.Icc a np, ∑ j ∈ Finset.range (nt + 1),
            ((Nat.choose (np - a) (i - a) : ℕ) : ℝ) * (bern1Coeff nt (p.getD a []) j : ℝ) *
              (v ^ i * (1 - v) ^ (np - i)) * (u ^ j * (1 - u) ^ (nt - j)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i ∈ Finset.range (np + 1), ∑ j ∈ Finset.range (nt + 1),
            if a ≤ i then
              ((Nat.choose (np - a) (i - a) : ℕ) : ℝ) * (bern1Coeff nt (p.getD a []) j : ℝ) *
                (v ^ i * (1 - v) ^ (np - i)) * (u ^ j * (1 - u) ^ (nt - j))
            else 0 := by
          rw [← hfi, Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hai : a ≤ i
          · simp [hai]
          · simp [hai]
  rw [hstep, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mem_range] at hi
  rw [bern2Coeff_eq_sum, Finset.sum_mul, Finset.sum_mul]
  have hfa : (Finset.range (np + 1)).filter (fun a => a ≤ i) = Finset.range (i + 1) := by
    ext a; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [← hfa, Finset.sum_filter]

private def p2BernAllPosOn (p : Poly2) (ta tb Dt pa pb Dp : ℤ) : Bool :=
  let np := p.length - 1
  let nt := p.foldl (fun m c => max m (c.length - 1)) 0
  let q := p2Shift p ta tb Dt pa pb Dp
  p2BoundsOk np nt q &&
    (List.range (np + 1)).all (fun i =>
      (List.range (nt + 1)).all (fun j =>
        decide (0 < bern2Coeff np nt q i j)))

private def p2BernAllNegOn (p : Poly2) (ta tb Dt pa pb Dp : ℤ) : Bool :=
  p2BernAllPosOn (p2Neg p) ta tb Dt pa pb Dp

private lemma p2Eval_pos_of_bern2 {p : Poly2} {ta tb Dt pa pb Dp : ℤ}
    (hDt : 0 < Dt) (hDp : 0 < Dp) (htab : ta < tb) (hpab : pa < pb)
    (hcert : p2BernAllPosOn p ta tb Dt pa pb Dp = true)
    {t x : ℝ} (htlo : (ta : ℝ) / (Dt : ℝ) ≤ t) (hthi : t ≤ (tb : ℝ) / (Dt : ℝ))
    (hplo : (pa : ℝ) / (Dp : ℝ) ≤ x) (hphi : x ≤ (pb : ℝ) / (Dp : ℝ)) :
    0 < p2Eval p t x := by
  unfold p2BernAllPosOn at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hcert
  rcases hcert with ⟨hb, hall⟩
  set np := p.length - 1
  set nt := p.foldl (fun m c => max m (c.length - 1)) 0
  set q := p2Shift p ta tb Dt pa pb Dp
  have hDtR : (0 : ℝ) < (Dt : ℝ) := by exact_mod_cast hDt
  have hDpR : (0 : ℝ) < (Dp : ℝ) := by exact_mod_cast hDp
  have htabR : (ta : ℝ) < (tb : ℝ) := by exact_mod_cast htab
  have hpabR : (pa : ℝ) < (pb : ℝ) := by exact_mod_cast hpab
  let u : ℝ := ((Dt : ℝ) * t - (ta : ℝ)) / ((tb : ℝ) - (ta : ℝ))
  let v : ℝ := ((Dp : ℝ) * x - (pa : ℝ)) / ((pb : ℝ) - (pa : ℝ))
  have hu0 : 0 ≤ u := div_nonneg (by linarith [(div_le_iff₀ hDtR).mp htlo]) (sub_pos.mpr htabR).le
  have hu1 : u ≤ 1 := (div_le_one (sub_pos.mpr htabR)).mpr (by linarith [(le_div_iff₀ hDtR).mp hthi])
  have hv0 : 0 ≤ v := div_nonneg (by linarith [(div_le_iff₀ hDpR).mp hplo]) (sub_pos.mpr hpabR).le
  have hv1 : v ≤ 1 := (div_le_one (sub_pos.mpr hpabR)).mpr (by linarith [(le_div_iff₀ hDpR).mp hphi])
  have ht_eq : ((ta : ℝ) + ((tb : ℝ) - (ta : ℝ)) * u) / (Dt : ℝ) = t := by
    dsimp [u]; have hne : (tb : ℝ) - (ta : ℝ) ≠ 0 := (sub_pos.mpr htabR).ne'
    field_simp [hne, hDtR.ne']; ring
  have hx_eq : ((pa : ℝ) + ((pb : ℝ) - (pa : ℝ)) * v) / (Dp : ℝ) = x := by
    dsimp [v]; have hne : (pb : ℝ) - (pa : ℝ) ≠ 0 := (sub_pos.mpr hpabR).ne'
    field_simp [hne, hDpR.ne']; ring
  have hshift := p2Eval_shift p ta tb Dt pa pb Dp hDtR.ne' hDpR.ne' u v
  dsimp only at hshift
  rw [ht_eq, hx_eq] at hshift
  have hq_pos : 0 < p2Eval q u v := by
    rw [p2Eval_eq_bern2_sum np nt q hb u v]
    have h1u : 0 ≤ 1 - u := by linarith
    have h1v : 0 ≤ 1 - v := by linarith
    have hterm_nn : ∀ i ∈ Finset.range (np + 1), ∀ j ∈ Finset.range (nt + 1),
        0 ≤ (bern2Coeff np nt q i j : ℝ) * (v ^ i * (1 - v) ^ (np - i)) * (u ^ j * (1 - u) ^ (nt - j)) := by
      intro i hi j hj
      have hc : (0 : ℝ) < (bern2Coeff np nt q i j : ℝ) := by
        exact_mod_cast hall i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)
      positivity
    have hex_v : ∃ i ∈ Finset.range (np + 1), 0 < v ^ i * (1 - v) ^ (np - i) := by
      by_cases hv : v = 1
      · refine ⟨np, Finset.mem_range.mpr (by omega), ?_⟩; rw [hv]; simp
      · refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
        have : 0 < 1 - v := by linarith [lt_of_le_of_ne hv1 hv]
        positivity
    have hex_u : ∃ j ∈ Finset.range (nt + 1), 0 < u ^ j * (1 - u) ^ (nt - j) := by
      by_cases hu : u = 1
      · refine ⟨nt, Finset.mem_range.mpr (by omega), ?_⟩; rw [hu]; simp
      · refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
        have : 0 < 1 - u := by linarith [lt_of_le_of_ne hu1 hu]
        positivity
    obtain ⟨i0, hi0, hv_pos⟩ := hex_v
    obtain ⟨j0, hj0, hu_pos⟩ := hex_u
    refine Finset.sum_pos' (fun i hi => Finset.sum_nonneg fun j hj => hterm_nn i hi j hj)
      ⟨i0, hi0, Finset.sum_pos' (fun j hj => hterm_nn i0 hi0 j hj) ⟨j0, hj0, ?_⟩⟩
    have hc : (0 : ℝ) < (bern2Coeff np nt q i0 j0 : ℝ) := by
      exact_mod_cast hall i0 (Finset.mem_range.mp hi0) j0 (Finset.mem_range.mp hj0)
    positivity
  have hpow_pos : 0 < (Dt : ℝ) ^ nt * (Dp : ℝ) ^ np := by positivity
  nlinarith only [hshift, hq_pos, hpow_pos]

private lemma p2Eval_neg_of_bern2 {p : Poly2} {ta tb Dt pa pb Dp : ℤ}
    (hDt : 0 < Dt) (hDp : 0 < Dp) (htab : ta < tb) (hpab : pa < pb)
    (hcert : p2BernAllNegOn p ta tb Dt pa pb Dp = true)
    {t x : ℝ} (htlo : (ta : ℝ) / (Dt : ℝ) ≤ t) (hthi : t ≤ (tb : ℝ) / (Dt : ℝ))
    (hplo : (pa : ℝ) / (Dp : ℝ) ≤ x) (hphi : x ≤ (pb : ℝ) / (Dp : ℝ)) :
    p2Eval p t x < 0 := by
  have hpos := p2Eval_pos_of_bern2 hDt hDp htab hpab hcert htlo hthi hplo hphi
  rw [p2Eval_neg] at hpos
  linarith

private lemma p2Eval_gt_of_bern2 {p : Poly2} {k c ta tb Dt pa pb Dp : ℤ}
    (hk : 0 < k) (hDt : 0 < Dt) (hDp : 0 < Dp) (htab : ta < tb) (hpab : pa < pb)
    (hcert : p2BernAllPosOn (p2Add (p2Scale1 [k] p) [[c]]) ta tb Dt pa pb Dp = true)
    {t x : ℝ} (htlo : (ta : ℝ) / (Dt : ℝ) ≤ t) (hthi : t ≤ (tb : ℝ) / (Dt : ℝ))
    (hplo : (pa : ℝ) / (Dp : ℝ) ≤ x) (hphi : x ≤ (pb : ℝ) / (Dp : ℝ)) :
    -(c : ℝ) / (k : ℝ) < p2Eval p t x := by
  have hpos := p2Eval_pos_of_bern2 hDt hDp htab hpab hcert htlo hthi hplo hphi
  rw [p2Eval_add, p2Eval_scale1] at hpos
  simp only [p1Eval_cons, p1Eval_nil, mul_zero, add_zero, p2Eval_cons, p2Eval_nil] at hpos
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [div_lt_iff₀ hkR]; linarith

private lemma p2Eval_lt_of_bern2 {p : Poly2} {k c ta tb Dt pa pb Dp : ℤ}
    (hk : 0 < k) (hDt : 0 < Dt) (hDp : 0 < Dp) (htab : ta < tb) (hpab : pa < pb)
    (hcert : p2BernAllNegOn (p2Add (p2Scale1 [k] p) [[c]]) ta tb Dt pa pb Dp = true)
    {t x : ℝ} (htlo : (ta : ℝ) / (Dt : ℝ) ≤ t) (hthi : t ≤ (tb : ℝ) / (Dt : ℝ))
    (hplo : (pa : ℝ) / (Dp : ℝ) ≤ x) (hphi : x ≤ (pb : ℝ) / (Dp : ℝ)) :
    p2Eval p t x < -(c : ℝ) / (k : ℝ) := by
  have hneg := p2Eval_neg_of_bern2 hDt hDp htab hpab hcert htlo hthi hplo hphi
  rw [p2Eval_add, p2Eval_scale1] at hneg
  simp only [p1Eval_cons, p1Eval_nil, mul_zero, add_zero, p2Eval_cons, p2Eval_nil] at hneg
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [lt_div_iff₀ hkR]; linarith

-- #### 5.5: Appendix B Integer Polynomial Definitions and Certified Checks

private def appB_T : Poly1 := [0, 1]
private def appB_T2 : Poly1 := [0, 0, 1]
private def appB_Q : Poly1 := [1, 0, 2]
private def appB_sp1 : Poly1 := [3, 0, -2]
private def appB_sm1 : Poly1 := [1, 0, -6]
private def appB_al : Poly1 := p1Mul appB_sp1 [1, 2]
private def appB_be : Poly1 := p1Mul appB_sm1 [1, -1]
private def appB_ga : Poly1 := p1Mul appB_sp1 appB_T
private def appB_de : Poly1 := appB_sm1
private def appB_albe : Poly1 := p1Add (p1Mul appB_T appB_al) appB_be

private def appB_p1 : Poly2 := [[1], [1]]
private def appB_p2 : Poly2 := [[2], [1]]
private def appB_pm1 : Poly2 := [[-1], [1]]

private def appB_A0 : Poly2 := p2Scale1 (p1Mul [0, 0, 2] appB_Q) appB_p2
private def appB_B0 : Poly2 := p2Scale1 appB_Q appB_p2
private def appB_C0 : Poly2 := [[0, 0, -32]]

private def appB_A1 : Poly2 :=
  p2Add (p2Scale1 (p1Scale (-4) (p1Mul appB_T2 (p1Mul appB_Q (p1Mul appB_ga appB_al)))) appB_p2)
    [p1Mul appB_T2 (p1Mul appB_al (p1Mul appB_al appB_al))]

private def appB_B1 : Poly2 :=
  p2Add (p2Scale1 (p1Mul (p1Scale 4 (p1Mul appB_T appB_Q))
      (p1Sub (p1Mul appB_albe appB_sp1) (p1Mul appB_ga appB_be))) appB_p2)
    [p1Scale 3 (p1Mul appB_al (p1Mul appB_be appB_be))]

private def appB_C1 : Poly2 :=
  p2Sub (p2Scale1 (p1Scale 16 (p1Mul appB_T2 (p1Mul appB_Q (p1Mul appB_Q appB_ga)))) (p2Mul appB_p2 appB_p1))
    [p1Scale 48 (p1Mul appB_T2 (p1Mul appB_Q (p1Mul appB_Q appB_al)))]

private def appB_A2 : Poly2 :=
  p2Add (p2Scale1 (p1Mul appB_T2 (p1Mul appB_Q
      (p1Sub (p1Scale (-4) (p1Mul appB_albe appB_sm1)) (p1Scale 2 (p1Mul appB_de appB_al))))) appB_p2)
    [p1Scale 3 (p1Mul appB_T2 (p1Mul appB_be (p1Mul appB_al appB_al)))]

private def appB_B2 : Poly2 :=
  p2Add (p2Scale1 (p1Scale (-2) (p1Mul appB_T (p1Mul appB_Q (p1Mul appB_de appB_be)))) appB_p2)
    [p1Mul appB_be (p1Mul appB_be appB_be)]

private def appB_C2 : Poly2 :=
  p2Sub (p2Scale1 (p1Scale 8 (p1Mul appB_T2 (p1Mul appB_Q (p1Mul appB_Q appB_de)))) (p2Mul appB_p2 appB_p1))
    [p1Scale 48 (p1Mul appB_T2 (p1Mul appB_Q (p1Mul appB_Q appB_be)))]

private def appB_D1 : Poly2 := p2Trim (p2Sub (p2Mul appB_A0 appB_B1) (p2Mul appB_A1 appB_B0))
private def appB_X1 : Poly2 := p2Trim (p2Sub (p2Mul appB_B0 appB_C1) (p2Mul appB_B1 appB_C0))
private def appB_Y1 : Poly2 := p2Trim (p2Sub (p2Mul appB_A1 appB_C0) (p2Mul appB_A0 appB_C1))
private def appB_D2 : Poly2 := p2Trim (p2Sub (p2Mul appB_A0 appB_B2) (p2Mul appB_A2 appB_B0))
private def appB_X2 : Poly2 := p2Trim (p2Sub (p2Mul appB_B0 appB_C2) (p2Mul appB_B2 appB_C0))
private def appB_Y2 : Poly2 := p2Trim (p2Sub (p2Mul appB_A2 appB_C0) (p2Mul appB_A0 appB_C2))

private def appB_Fi : Poly2 :=
  p2Trim (p2Add (p2Add (p2Mul appB_D1 appB_C2) (p2Mul appB_A2 appB_X1)) (p2Mul appB_B2 appB_Y1))

private def appB_makeG (Dj Xj Yj : Poly2) : Poly2 :=
  let w := p2Sub (p2Sub (p2Scale1 (p1Scale 4 (p1Mul appB_T appB_Q)) (p2Mul appB_p1 Dj))
      (p2Scale1 (p1Mul appB_T appB_al) Xj)) (p2Scale1 appB_be Yj)
  let inner := p2Add (p2Add
      (p2Scale1 (p1Scale 32 (p1Mul appB_T2 (p1Mul appB_Q appB_Q))) (p2Mul (p2Mul appB_pm1 appB_pm1) (p2Mul Dj Dj)))
      (p2Scale1 (p1Scale 2 (p1Mul appB_albe appB_albe)) (p2Mul Xj Yj)))
      (p2Mul w w)
  p2Trim (p2Sub (p2Mul appB_p2 inner)
    (p2Scale1 (p1Scale 128 (p1Mul appB_T2 (p1Mul appB_Q appB_Q))) (p2Mul Dj Dj)))

private def appB_G1i : Poly2 := appB_makeG appB_D1 appB_X1 appB_Y1
private def appB_G2i : Poly2 := appB_makeG appB_D2 appB_X2 appB_Y2

private def appB_facF : Poly1 := p1Scale 8 (p1Mul (p1Pow appB_T 4) (p1Mul [-3, 0, 2] [-1, 0, 6]))
private def appB_facG1 : Poly1 := p1Scale 16 (p1Mul (p1Pow appB_T 6) (p1Pow [-3, 0, 2] 2))
private def appB_facG2 : Poly1 := p1Scale 16 (p1Mul (p1Pow appB_T 6) (p1Pow [-1, 0, 6] 2))

private def appB_Ft : Poly2 := [
  [12, 184, 696, -11200, 13104, 98336, -140320, -267776, 280640, 393344, -104832, -179200, -22272, 11776, -1536],
  [-36, -492, 2568, 1456, -10864, 6832, -32288, 7808, 64576, 27328, 86912, 23296, -82176, -31488, 4608],
  [45, -84, -126, -240, -1836, 1104, -2808, 4992, 5616, 4416, 14688, -3840, 4032, -5376, -5760],
  [-3, -4, -30, -48, -108, -240, -120, -640, 240, -960, 864, -768, 960, -256, 384]
]
private def appB_G1t : Poly2 := p2DivExact1 appB_G1i appB_facG1
private def appB_G2t : Poly2 := p2DivExact1 appB_G2i appB_facG2

private def appB_D1_lit : Poly2 := [
  [0, 0, -18, -84, -756, 440, 4016, -544, 4960, -2112, -10144, 2496, 3520, -640],
  [0, 0, -9, 78, -186, 620, 3032, -592, 4016, -2976, -5072, 608, 736, 960],
  [0, 0, 0, 60, 96, 200, 512, -160, 768, -960, 0, -320, -512, 640]
]
private def appB_X1_lit : Poly2 := [
  [0, 0, 0, 384, -5280, 320, 30016, -18048, -35712, 14080, 12032, -1536],
  [0, 0, -144, 480, -384, 1408, 3200, -3072, 4608, -5632, -4352, 4608],
  [0, 0, 0, 240, 0, 1280, 0, 1920, 0, 0, 0, -1280],
  [0, 0, 0, 48, 0, 256, 0, 384, 0, 0, 0, -256]
]
private def appB_Y1_lit : Poly2 := [
  [0, 0, 0, 0, -288, -2112, -960, 9088, 27264, 7936, -23808, -5632, 4096, -2048],
  [0, 0, 0, 0, 288, 960, 3840, -256, 3840, -4096, -5120, 1024, 512, 1024],
  [0, 0, 0, 0, 0, -480, 0, -2560, 0, -3840, 0, 0, 0, 2560],
  [0, 0, 0, 0, 0, -96, 0, -512, 0, -768, 0, 0, 0, 512]
]

private lemma appB_D1_eq : appB_D1 = appB_D1_lit := by decide
private lemma appB_X1_eq : appB_X1 = appB_X1_lit := by decide
private lemma appB_Y1_eq : appB_Y1 = appB_Y1_lit := by decide

private def bpPseudoRemStep (V F : Poly2) : Poly2 :=
  let V' := p2Trim V
  let F' := p2Trim F
  if V'.length < F'.length ∨ F'.length = 0 then V'
  else
    let lv := V'.getLastD []
    let lf := F'.getLastD []
    let k := V'.length - F'.length
    p2Trim (p2Sub (p2Scale1 lf V') (p2Scale1 lv (List.replicate k [] ++ F')))

private def bpPseudoRem5 (G F : Poly2) : Poly2 :=
  let v1 := bpPseudoRemStep G F
  let v2 := bpPseudoRemStep v1 F
  let v3 := bpPseudoRemStep v2 F
  let v4 := bpPseudoRemStep v3 F
  bpPseudoRemStep v4 F

private lemma p2Eval_bpPseudoRemStep_zero {V F : Poly2} {t x : ℝ}
    (hV : p2Eval V t x = 0) (hF : p2Eval F t x = 0) :
    p2Eval (bpPseudoRemStep V F) t x = 0 := by
  unfold bpPseudoRemStep
  have hV' : p2Eval (p2Trim V) t x = 0 := by rwa [p2Eval_trim]
  have hF' : p2Eval (p2Trim F) t x = 0 := by rwa [p2Eval_trim]
  dsimp only
  split_ifs
  · exact hV'
  · have hrep : ∀ k : ℕ, p2Eval (List.replicate k [] ++ p2Trim F) t x = x ^ k * p2Eval (p2Trim F) t x := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        simp only [List.replicate_succ, List.cons_append, p2Eval_cons, p1Eval_nil, zero_add, ih, pow_succ']
        ring
    rw [p2Eval_trim, p2Eval_sub, p2Eval_scale1, p2Eval_scale1, hrep, hV', hF']
    ring

private def appB_facH : Poly1 :=
  p1Scale 16 (p1Mul (p1Pow appB_Q 24) (p1Mul (p1Pow [-3, 0, 2] 2) (p1Pow [-1, 0, 6] 2)))

private def appB_H1raw : Poly2 := bpPseudoRem5 appB_G1t appB_Ft

private def appB_H1 : Poly2 := [
  [-30618, 5129244, -192719898, -1920317868, 14127958548, 396922293360, -2770539943320, -8389470618960, 92310869110192, 28676140776192, -1426080840730912, 907294758830912, 12851256087167552, -13600303950410496, -74499857075583360, 91587687187157760, 293429934946662144, -362270179715403776, -814458083716081152, 903154714347502592, 1628402223754578944, -1445670399516209152, -2345503464757757952, 1461118411036987392, 2382295888440692736, -872129564249554944, -1646538316058943488, 239939606608723968, 734601856976076800, 22735465583673344, -192864784806608896, -31884615883358208, 24256092555902976, 6141912660836352, -735727050031104, -119366316195840, 33627753676800],
  [89667, -15182154, 582073695, 6446380950, -154901235978, 380949918696, 4170101928876, -16158233014008, -46125691543880, 231009365827520, 245724214342384, -1636486856830624, -538489163040160, 5810420053948800, -284313132449344, -5958798282991488, 2855941883289472, -27068633717756928, -3085884033548032, 102032800715735552, 6404036684306944, -107290950741354496, -23254906364460032, -95857007192287232, 8688416749824000, 370161326631010304, 69696195020607488, -417216824580235264, -125671689827770368, 237243565228326912, 93829724988194816, -67886091533713408, -33914293560311808, 7121497126993920, 5105120434716672, 260445752524800, -98510399078400],
  [-109350, 20172888, -1040147406, 9872908074, 639241308, -288312543936, 457765717608, 3165189801816, -5974102650704, -14536252241504, 24043379528480, 3426987894944, 28362245386688, 202958684189952, -416973547480960, -519432245020288, 480950697052928, -573410489584128, 2266676787211776, 3598571594673664, -4473617625635840, -2243871536930816, -3927710397220864, -8295788233078784, 13191244577837056, 12895649692672000, -3496704157523968, 854732736290816, -12129267810091008, -14794195017596928, 12085107644792832, 12956139122360320, -3825604877156352, -4760390607962112, 63120874143744, 670361211371520, 119152705536000]
]

private def appB_R1B : Poly2 := res32B appB_Ft appB_H1

private def appB_PP : Poly1 :=
  [-243, 2349, -6561, 5229, 140586, -485388, -1094108, 3265740, 5130696, -10136384, -10261392,
   13062960, 8752864, -7766208, -4498752, 334656, 839808, 601344, 124416]

private def appB_EE : Poly1 :=
  [27, -2430, 8190, 60228, 26352, -164448, -3342112, -8861120, 22756256, 54892992, -100341696,
   -121096320, 264964864, 20152832, -294750720, 214062080, -35962112, -18583040, 4288000, 1664000]

private def appB_R1_pre : Poly1 :=
  p1Trim <| p1Scale 128 <|
    p1Mul (p1Pow [-1, 1] 8) <|
    p1Mul (p1Pow [1, 2] 12) <|
    p1Mul (p1Pow [1, 0, 2] 12) <|
    p1Mul (p1Pow [-3, 0, 2] 2) <|
    p1Mul (p1Pow [-1, 0, 6] 2) <|
    p1Mul (p1Pow [-3, -4, 6] 10)
      (p1Pow [-1, 8, 2] 4)

private def appB_R1_pre_lit : Poly1 :=
  [68024448, -181398528, -12153701376, -13604889600, 883466258688, 4136430633984, -21725757937152,
   -233578858927104, -430696519574400, 3142167412709376, 21709286224418304, 55522927461832704,
   14116862145879552, -398871668418367488, -1587333180850831360, -3081556950918643712,
   -1113891002575828992, 12872560008942649344, 45540899603694723072, 80388142602456563712,
   46749147906411028480, -179297837933426311168, -645722596827065942016, -1058556131456525008896,
   -617830602548607418368, 1692433410026478501888, 5813906009011397197824, 8540144060012151963648,
   3796923137356588253184, -12824481561896285110272, -36921006981600245710848, -46092191111361287159808,
   -8334573998633685352448, 78876709847191884136448, 170099930849461980364800, 167802561049282499051520,
   -42036858991961192792064, -376804437735477432287232, -557481901054561072709632, -368883838697568091504640,
   413902719759261961814016, 1340049506786580310786048, 1207092453777033981329408, 164049968029488453255168,
   -1601149302468725081899008, -3389913798729786439237632, -1361181840359259692335104, 2033777021760289617477632,
   3288401622044182111584256, 5563752987834543318761472, -258556190745769166241792, -8203872859062461112778752,
   -2464074069717879349051392, -4089709933613832279687168, 1961752509169098565877760, 17089073309136641335492608,
   -4294716159506813879844864, -4619209968062764368789504, 3280062387884522672750592, -21745498513284915666092032,
   11800068332316376837390336, 16138325244689683140575232, -16867750947712573844226048, 16332027686940052461453312,
   -7884698141695907922444288, -18809050732459356638412800, 22495293113665571243687936, -5735684351439918505918464,
   -3944909927979055614787584, 10171915858602499982229504, -9945170248394989916651520, -316273819485995041554432,
   5630255645144453046337536, -1971728441817491589562368, -909145394624235256676352, 497992885989433858326528,
   73232007388459664670720, -51009283996447917735936, -5135832113034345578496, 2193947698771953451008,
   299174686196175470592]

private lemma appB_Fi_factor : p2Trim appB_Fi = p2Trim (p2Scale1 appB_facF appB_Ft) := by decide
private lemma appB_G1i_factor : p2Trim appB_G1i = p2Trim (p2Scale1 appB_facG1 appB_G1t) := by decide
private lemma appB_G2i_factor : p2Trim appB_G2i = p2Trim (p2Scale1 appB_facG2 appB_G2t) := by decide
private lemma appB_H1_factor : p2Trim appB_H1raw = p2Trim (p2Scale1 appB_facH appB_H1) := by decide
private lemma appB_Ft_len : appB_Ft.length = 4 := by decide
private lemma appB_H1_len : appB_H1.length = 3 := by decide
private lemma appB_R1_pre_eq : appB_R1_pre = appB_R1_pre_lit := by decide
private def appB_b00 : Poly2 := [[937461924, -314094385584, 38110539685464, -1859422176029376, 16576261610421492, 860792486970037392, 2483622620857672416, -235157803395952291488, -348674413048158331728, 26034887903864398314624, 76285279455842024689536, -2816700663454963575316992, 4072338216034394908597056, 125837498118374427747734784, -467222436443092310693282304, -2859110304808933305674863104, 17107414803397600592670946048, 34266441465124939131547576320, -362266595118034653702115334144, -112101903207441743497453346816, 5182083545528248725047621755904, -3393582002598675328420653346816, -53842351602241920557678899077120, 71203531260260672563374157389824, 423748694145763413906659574575104, -786103992509172288387196385984512, -2597122001291838470383806726045696, 6045072218563587164329187599843328, 12657389953476864660198095069659136, -35133493831599515074863816629485568, -49972333031319638163465456450142208, 160271349995167691274135443419299840], [162997890377293791696960574241308672, -586232154355658721707874605843611648, -449396514531566036454273084088123392, 1741921811036297160789193935997108224, 1074033338593753433848959526839779328, -4237595285898512355331313333475213312, -2273489498871764179194976929042137088, 8471687517992812260287081593448693760, 4298958416414978282660187930520190976, -13919907530352755352300429903585607680, -7195812520561537309914412990070784000, 18733437012794758281490789753646219264, 10433871865170244661888171531355291648, -20497486873867799533693116973167149056, -12783826975594643447055206186915725312, 18009393976874271283738683603719028736, 12943197896962515322118939489666596864, -12452938043433884033628097859549134848, -10625207191739910103595959091927711744, 6543306516689680259555016498068062208, 6947403494656587286653118864345268224, -2428464415123418031302980463530868736, -3547492473361202108911744582110150656, 506009032527715917837044426368614400, 1378708164801746767845579954952601600, 31117258712592702928629820483960832, -392743783647065663495665761178877952, -63387696762211887964580375997448192, 77122753390180191878429037253623808, 22406873961332424033263727170027520, -9309338022305958601934804449492992, -4108600084367622665568196390551552], [524462975528410587830346257006592, 392446555758800684163145345794048, -3327956379709648583357066379264, -16972679412428495929664335773696, 706375125969355444548645421056, 588719507501738925404108881920, -35233378581444095491493068800, -8028042156681459897729024000, 1130825817347535918858240000]]
private def appB_b01 : Poly2 := [[-2745424206, 924771112920, -112975519799052, 5541936743739816, -43947983016155718, -3345204567100441392, 21248706425366719080, 609349919016926239344, -2723410676103942056328, -85381432968221353268640, 679465033200992568981888, 2349887339152125064575936, -37270888577143836369255648, 16440604110970055270418816, 992093144202416607530014080, -2158461898937521941605362176, -15732738445187704968020946560, 55741901423589614541192240128, 158677111038560167284037813248, -832327280160531973814639779840, -984769419161648518228232396288, 8442210501052021031164693823488, 2645729187747608885680367167488, -61781686783848217925850924298240, 13237790904409046297610950350848, 334236841098388314109591517732864, -185895580527033686691505575231488, -1336613934641831808355457675018240, 1037367574628145496718388345348096, 3816314142573076989881281054932992, -3418068353138727551043489401044992, -6756666873688856635382066602049536], [5999203156064914645309000618835968, 1475646221849821051297141476032512, 1610809962789338847949764108222464, 34567400397233006479773282140160000, -41304436966729096926762434836955136, -126774086128081299342414187626233856, 118878426999446814980889099936202752, 253308617510968020557866688855408640, -163855129292238808347907492601659392, -275518795750840643218335794253004800, 23330486367373957695318924736856064, -48654226808940633666656877760479232, 384213578588046090714577464054513664, 864719518500936686254169370937786368, -869772591123650002844212610428043264, -1950035613530277765796422664339849216, 1054006263532485247287115364421337088, 2730907871203750176366496881674551296, -758114540512752846931376074913742848, -2734581393254382359407438887716388864, 223064100043246214847970326039494656, 2028564875512918821137185235837911040, 161884613935126328730597766033571840, -1116600278778118952723895977955557376, -248660720341108234171197227138023424, 446592691405389517493541184311656448, 161945357929168889609241869330415616, -123292505363670436352977860957306880, -64982648570923584893938551664672768, 20737343317698339918672117310160896, 16719905958332818781929138116624384, -1252320060742775991904642051080192], [-2619265423589138361807152181411840, -204080740040398808482230388654080, 214475119985471202252619738251264, 37339455798699255367547102429184, -6536345878176465906001288101888, -1166558721353512718904569364480, 213062047732649628575937331200, 20517029057043465813098496000, -3312683434811700931461120000]]
private def appB_b02 : Poly2 := [[3348078300, -1178536316184, 156392818859880, -9315188699610420, 210794834657245716, 348412462903368180, -26960289484470259752, -271758963335381066520, 7112093493275359112304, -22106745831427297891488, -292854523606049188033344, 1886912362034166125004480, 4188118808729057481301824, -56591612749667731351727808, 12957827962576343099084928, 956446943726251276083701376, -1365070520048679517918265600, -10346542109974216874814692864, 23510362127635177718646126592, 74587517016167458247265678336, -228361738652328923226601266176, -351627650331863758375750089728, 1419904875804844893165085005824, 943598248933618365952687753216, -5540123190811413609185736052736, -298838794594649303657719799808, 10316940263473933310362315079680, -7900825245084748770135889952768, 17427975832803476431143313620992, 28958315752788104927066354630656, -172956955364298248473850264649728, -36933060584399716690299848982528], [474623165360440704315058926321664, -32802407955342155170168967659520, -324409542438939471488059122384896, 168571567967491272670882966536192, -1769425398934838172091532083200000, -255609592376819151871343524577280, 6044980446233057712319296170360832, 529177339177705236182429628628992, -6998960729009318807633538698969088, -1400217775987084221738747860877312, -5302841439531313065402037061025792, 1045644610767768378342424451219456, 30298903358859380153548070337904640, 4861400572768907822787067237105664, -43907767761677883174473213851729920, -14936797673653823853177854620598272, 17562451788950223572704795805351936, 16042726827918826582941195732779008, 41953492775077571742374740317175808, 2722323902996232517892422800244736, -90026865594362049704632239582609408, -30983071731515076342708778358013952, 92604475582425290156898911592120320, 45875957898596151257023976021426176, -60095606761987125309822681468633088, -38886332488460839901956560237101056, 25248735929975002866743775816843264, 21656592273604406618048256335151104, -6209221113070553621123340634685440, -8093751583789384316393282150072320, 438495720598452991257857576927232, 1963414822288968262468523230494720], [221628162043203458804833144799232, -279029901926163900511711760744448, -70386938805403691376893893804032, 17243570592910913510686888820736, 7400623122746574093851918598144, 71006885215316243723436687360, -165559803661655146560592281600, 8319922165882742422634496000, 4006837831688891714764800000]]
private def appB_b11 : Poly2 := [[8040170889, -2722676405436, 334883404098846, -16518209672390760, 115290831506941773, 12276323669424322188, -149591481823587148704, -1683142879828526103240, 34242864440824666183068, -81623657487635583797376, -1415776772545473582493344, 7849547179983658052137152, 22682650426888475602246032, -240193042041011162943773376, -45631343705900630725184256, 4111318597500631495211713152, -4293687831540695837198835008, -45121557100960263305374799360, 83533650730180474402582024704, 331994373694579049831383660544, -841954758324942934211712024320, -1618929204259165004858641486848, 5322245823106101075765786476544, 4684277403069997605854950488064, -20960274747745709794254604669952, -3450565710379583359503894921216, 39432473762000668349279854616576, -31464388942935335210185127149568, 64589916820802598537907947261952, 138673914393718966850979589210112, -652156949232856144888241360797696, -236993729300780431227305624698880], [1794299852634898952944144503128064, 7085330338979712004682385588224, -1231123604054218464433242878640128, 797842959857129350479017003712512, -6674468039530075791354225109303296, -2072022384893060154940275017121792, 22817395169989818213055932835823616, 4204370764169786601834573973684224, -26393724743259667580841676210176000, -6550399381767867901629209543442432, -20134738005586176079812834499756032, -262328061239162543322803602456576, 114543687392200039492735544270520320, 30793127158014373439227548942729216, -165519855280892588928074165465907200, -71298539481255437012620680808628224, 65017352204324462719452007555399680, 63861641122524548959369784048222208, 160352057283095067308053738758864896, 29164575674494297926225232048160768, -340508369883542114602252644705632256, -153488899704739154570074551102734336, 347002511630582108864975451868626944, 211277652606837709499608594751946752, -221598302733664368799632977662312448, -173340552446196469555053863905525760, 89935640776862297478480683539103744, 94678474730303087321510652665659392, -19922626120892960625683834272219136, -34917813185109725154329238892969984, 109047960931120582410563271786496, 8380086929564295757325814932176896], [1289640283287489424429637538152448, -1174041244462550398263179788419072, -349405080536611106907348535345152, 68421505539978486950479873966080, 36453603195824662243253088681984, 1256130818667335291172500275200, -937982912726259139933215129600, -51313230038984504786288640000, 9704298726585631569346560000]]
private def appB_b12 : Poly2 := [[-9805086450, 3469010888196, -463184548242804, 27714147848962542, -608296564848154230, -4160445679115301078, 236783842186499354556, -2010044242487468313540, -2637080012244575825352, 106808418451629597989376, -267843890105900295546528, -2266407527869639230684480, 10581670562417597948112288, 23497891715329120047484512, -188323056115638078077339328, -78656092156643544828861888, 1981377869727603292571295616, -916363003465805477460955392, -12897302106301551398110778368, 13003057843847988165024585216, 46822545079908874406442447360, -67943193639512639009807721984, -27133482326786733389065446400, 96571139062680183231985171456, -606192523429250657206360827904, 735634279366115645966414733312, 2865875707530139918150572220416, -4105544878331923964965456773120, -3746597472320439674840052785152, 4696232316899480230159231836160, -13704959906839407999287093542912, 25212841509352111339202585051136], [65403202995167309246097200873472, -94412354471640093048890659897344, -76165878925097331412503895212032, 33640715132056110112206020804608, -177543188761009912717711111225344, 433923438916983335892687622373376, 723844582635528413790652769501184, -856758917097557008477020626878464, -702127256982250252909371144536064, -298728022357854086674355790544896, -1229184302739706778318720269811712, 3010451931253538836455521584676864, 4172782102252610326636851716161536, -3143186169776417249674864099328000, -3465469024967863459071286824665088, -2442948580065533468434687642828800, -3848712159232660177430058941546496, 8285081507853453095564767148376064, 11665798657571938987319700695810048, -5879614764191948540090645278097408, -9847561902196835599479781969625088, -3118067491622728802459926237544448, -1752154026992743575928731529641984, 8720441701474072785597300597587968, 12157894638274944012059255930617856, -6718352326710375406145187677732864, -13449443118315120304662737621876736, 1972457974883338642217169321984000, 8334135224540917631006598412369920, 567937280490148207295918942191616, -3223752137688691098640403818086400, -738047307045760496976451174662144], [754199186872357508300565915893760, 291831789331101902471164292235264, -87716255864218705788196614045696, -56949167611031659242631980908544, 192273620187819614136138989568, 4756207911088151024931113533440, 776663579540626290589984358400, -35004734400198668470714368000, -11737780573622440978022400000]]
private def appB_b22 : Poly2 := [[11957422500, -4411810605600, 634425647952744, -44124759245240856, 1480096961756664660, -20449714805713793880, 84412196782933011444, 630174116819992366224, -6515836928732692483344, 1847976470653716237312, 158044784489890698483936, -346667100146209985462784, -1960131602046503423856960, 6792790798455947518711680, 12978601035141923639736768, -64865255672580427209393408, -31403498322648321652331264, 305795076452425060000080896, -157156869822454637715404800, -124035164833294243686578176, 1326869074437989882443453440, -6440888221215712616979781632, -1976902520862050966381112320, 29416147115528916618578169856, -12172629220122247178733555712, -3293734295217123076529422336, 46477269055621372158033174528, -359779124045564678848477986816, 31463134540971645026339307520, 901207556424362620086386655232, -361589369509756442128933863424, 1274628708400317221497797804032], [100605121666468607011759915008, -8828140934027444633042287853568, 1615278908811566236102492422144, 6020473782069503804164704567296, -354672875487187323213811286016, 37007406646275017032685751631872, -6092322003579414977151972409344, -73003267663273528042756204658688, -2442978849153673848055611260928, -50491222790977944154872974671872, 26073574344950342208045780566016, 280397506333329248342231585128448, 9226197465902559933608665022464, -156177583359893806337053385818112, -93820594235879214944624631087104, -459871140222914682666415319678976, 27148980345761905112778515939328, 723266081733727118128068851400704, 194038024857747374855830611427328, 31001941741036892488830363369472, -193747728156474786183255280320512, -948284380337753833075480096407552, -135918338282672995628232109719552, 831677207763507612948490990125056, 344951611120732275399624004468736, 57830764741599904427931867283456, -158566436133353561510162305384448, -627787389673035744531349141192704, -132644020501087375856092663775232, 540319162650652647947961548931072, 215029597342002924879546186465280, -232115742820094936062573865336832], [-129917047331637174613960430714880, 50735590783330291379182699020288, 42428900471093065455195094253568, -2642516212779031721298924404736, -7290040527207298078146186706944, -1049799269386040130209568522240, 464426199571540605296600678400, 159750704042613954513469440000, 14197367236548725047296000000]]
private def appB_R1_g1 : Poly2 := [[11089689893105292, -5600452435228270872, 1155579642967249115316, -122408769398462024036616, 6641434920009354504299100, -131350976388098207560856808, -2708967514779168496209351828, 114127682509702956334335351912, 889499271449931535812037520808, -33089539537079357873036884095744, -247911669117857148608178556722576, 6983270100523960090778177085793824, 22560567558395402286057806366679648, -837145390615346310332942411808096384, -1611800892141148901133907343367730560, 89948723396500361519621384004994593024, -238217791193949052296294775436302712064, -4329399990919922458265871993479239784448, 25435783897456831544421384300712554914304, 91756880600447598906187839056299586657280, -1065498542443478220089058025528558184755200, -62162203962447514175670908685629113337856, 25764362401831092324577318122431902746657792, -47249051642655999364936422343869155475867648, -395366286908901752829815694761543583487150080, 1384120903724162753932900451291083529695199232, 3755992751602426036106940278017779774560849920, -22657080333362350076126909610260152284185665536, -15611899225124546509797001373626449283857997824, 246762227024048446534362490662209284912956407808, -118666401948866285969399777997020040352236699648, -1829771802119091040311146220328654058242619867136], [2574475386306625467370981232163378849206875193344, 8481754501340417198429402483557538501129418571776, -21390414324820958208662523974008317694595045523456, -13104948150532243953677931803205654181046294413312, 92661012033937248075261051723220654602207267913728, -124904096194040216595439449947825077696253825384448, -60052272382526449581261637875557200730668399853568, 1020937196601765221361693393814769387869789160472576, -1842042277084029838986875882413123681581786654572544, -2897865754812175238392139950639734884121580012568576, 11239067907135032637850513958729283899571235275669504, -3745908869943951543470347885453304696502715794063360, -21071085983146350223586343471272419785126046876041216, 57209189423968435949720973557515921402005875148718080, -86427062102039088519046379430547117544271555550248960, -156546488883834485983374616185112753621583588870848512, 629379617661312135231168231119455027155354100590182400, -148360526579756835441504183229967383076230582618816512, -1147366964660110675349924393225077051955945872618946560, 1991995868011569984272205844499395571555322169418317824, -3264944199266095244183528915712734279491655806652252160, -3781096453578018353893621077094521825217765649070161920, 21018989198775855369530838494529581855905294444992135168, -6945524639709317911477330110518856956693238612347584512, -28426501482486515403562452005929201753280180627485753344, 40370459192248273275947199450498525605014938248854634496, -96306412712267594608381116313505709253629623049771810816, -31119515285716645705238298779738458813019606367382536192, 435114947765942634002194799800988570515587652355107061760, -165895179932560945774916988431879407131903547970320072704, -339319736273668232086564080727743643489697222128572563456, 372247015470732400211764074862148801988419021062293946368], [-1884459561436011947797664339244982293460829025298940952576, 256052987999030125743415653159043413989541705983371247616, 5621573564046878366730787048551930284147420772807833812992, -1542855439638583702847463703903253671523163215785095069696, -1333323660469078152167657962804933369752189912009899245568, -73793117288411916810369176409948881891694403304747433984, -23177021854966428917950150594100325761805283143757596721152, 5227571329466623940683766217034538586215574805434976960512, 45855449199686508633759642755917567075867539028937652830208, 556750290797376565297470211992256461199793130394406092800, 12293382377743574934789585576276119335628552061288248770560, -25409401835050816085964167826353486773130861858476057952256, -180210944442240378269445176896741263549402922305472400719872, 14137899876812185943574816783357738529311110768835210248192, 236278580306784682951543212677376474210911802530490268778496, 99284876715943009777624322009100764237236407715315027279872, 180511546090024792934606722641273897649624727857197624590336, -166716900977867962397080754794525239146248361927192925437952, -885175008764911344431609002354727547332423935037072115499008, -139960363125146026259416621943503305808604772989857211351040, 765461860984198944121037375645699532397497183031940377214976, 663485074779893282116123689399272029728636379607100567846912, 942349167590000366145559837455855280477325397428854465757184, -430516193702014917375973385368257255634736861864864438550528, -2717269371544602790834479734076807938726821465225207750852608, -1013243972200023278643806122950614329042034829221189988122624, 1654602124148150867436146485408015783037055442380827614248960, 2062348606833141300723066692678104817746681767247264371179520, 2396835523888966186766883760290654391188456792510287132491776, -568362057519208978674227552040439850645280483354290593726464, -5184105968587711683339228228562632656408688774354847313952768, -2628847981180316122841880550108489868743427774635845978423296], [2825446407522971664610286298191806244469353381143763100893184, 3772244992425975740151802783838415338374017303857187218522112, 2779020929843763182097722914175153192634461617069414963740672, -952552563043573085489889237072604579754501392645795092627456, -5909185850130583362687108035281149521742123804240380172435456, -3082509674914988844456174460122064302356821482521391481749504, 3892764196355326679739028912592181978171777224546766330789888, 4313780324484804257816678772766819365420394474979964519186432, 464857997267383809896957638570127406766692783252417271562240, -2114764698246107697054484361660340924128324159746758483640320, -3092009978780199306153758109327489577214449717539323454160896, -872987909632324318014254260191780310528915296522497536557056, 2893247141953424330050501086307895003721804095157438076944384, 2289640662750562787191639899650142132897667618053033528655872, -1426727605009371060742280644431121774929680624401066896654336, -1993891375173522519515503837175751989465459198598197551300608, 293264130125282107559161432795622741029909219804438767599616, 1091108157278089429939892435070775334495468248665835886870528, 114146291770012975945454020860769177051028045566055874035712, -410879532492171307790331100257343494592804203164776563474432, -122995643367364309206309508547069831044568866004956528771072, 105531116047828044596191732347502214951318429584311623614464, 53816570647727682642897137829821277591977468194190505541632, -16533918945457862748768601189568851714975847547999979831296, -14589901486227576249475602540679920519178455706433960804352, 768707585602002575013199206295992183865843007593251864576, 2567704029975894756890492626682124090832399823707507261440, 275531749654514405745056995948224618090132343803579727872, -279725952304302855625129242992594709030261186254491090944, -65735941756470298354240982082279077643422411134460755968, 16431027143860703509342906610185033561415129685269938176, 6264436749562399049019426810237316308222543125677080576], [-420452713788569779432849275402023106516734539368235008, -286675882083309629229430790173858857188949583969910784, 15078864735668051238599849795924205845963607675764736, 10079974190575286842653358477255499021489943116513280, -473556753291702032269559157827825100803585920204800, -209448903728895261893258847093798799964242968576000, 16125297259361851677110166839686092225993768960000, 2267758776808150978209319781876736663434035200000, -240787450373725048575872979250895596290048000000]]
private def appB_R1_g2 : Poly2 := [[-212030020499600016, 110508317311853747880, -23920589669386672255104, 2743377442801411172878224, -174015855293230728900018432, 5548255282343264425470470664, -47415731367867752633122774368, -1246141133752872213532163153952, 3349307161274362685006851677456, 550226044857809672683162868556000, -4163283306518692548727811253988512, -58905970457276242401861748204244736, 437181846732347420415638652007850496, 8614595837647692305498576085829144704, -95275990650560289203521277557941498624, -211069174264191167670368371553003241984, 6670247140294853197944890585160008773632, -14583095601643169770705489714928269353984, -219477103995762352891825852720600542836736, 1114241998793995490086658823542763772428288, 3555173609094118195693880916969505234102272, -35870991328913321914759660830268488615917568, -6387373571029780872786679424263169285517312, 704930579805245350734109579369611132991217664, -1039772890641739420614006682982011246860251136, -9176027644252333802974524943221495613743685632, 26552589670766735493015625673939033812944052224, 77569871654355515175091982872969723036490661888, -375649808258441895770548245671980484848675094528, -336917128585899564281167933118480750696881422336, 3534798292968238578937215228091003273488132603904, -906158132009593345266002419461198546316552962048], [-22338496945897747006865959949982861447706719551488, 26203116701843044108864291034226657031808855572480, 82081998873290024132258573400937741524866181365760, -196386979449827393665060257526699998681510498533376, -8382949449128050997451256946334906127791661514752, 663631412716521861884334017454921769036286498701312, -1851766906562362656638321640409849793328493646315520, 763440323230776057808778331508774114408244604567552, 10666980627184325112935630557743705623197389171982336, -18930856139846487143090514051698479973976905802055680, -20886798383469512156634036609347057384873128385052672, 80258332505926482302051320752356559203842882629795840, -71503119400248859681164911885547490408240411639283712, -41435787309849206377232209589877337134416912942366720, 569823743331855417412826214325346689511939208841789440, -1025346211771328493690938064767105081111367476238614528, -1191856590976644983020334658532906678577871010702295040, 4298759040682252333869497944092618642095834465359101952, -2172565330280395493002549409106980547670454722134802432, -2256197356256580148930562208028408032502947165568499712, 17664691192593838843678628957203107418901666385520230400, -38478599750105098878015010257643259322647065662863704064, -29908871048127113882230453628119697646743158076622241792, 129829470466637092601605958595553761193710184233233809408, -55104028419338001946534270354245285714662439339664867328, -9971755917147768743157457955153454051537128415796658176, 321791739316920702797528915662242835582625003719511506944, -978302312859153809502904147898948380431809613232173219840, -385444968388064996351195921925003987994474979852636127232, 2292798034142390420956980263518348243700407989467940388864, -805465950238358013605637091249479078393921344261989597184, 1312644998182942032835882729541995109117128833983980765184], [3260858224540274472040635739871376715871184652198085656576, -15869335812803604361689337024337988066903397837917470588928, -3418960964912003298539769776571974440617606092637496934400, 23359381719720862116467785827954968284773175083605193392128, -3716019828923399067444753403098369971648199456744718467072, 33717910101799891622237510464428781948889915596194321530880, 19318840710259467946429430009756365466930018079573471657984, -160287672872037001609810485366802867810823454685638583910400, -39516841823648710403303298297217117069556634693327462072320, 129330456541761562379975735671534335649493622685182701076480, 31900045600324802432370835148061296570304891273776686170112, 380619718340308648499685472348380675733943305005097103130624, 111481804828694113889989485371475693130471902766081930952704, -1005178149004173848336358626238039159510809659593832919990272, -426070951733745754492855512453497470701090028016163153248256, 302930156684784887141221188355494399415310493219248253435904, 410946748656115103524517465070782668193956087802917367578624, 2354846052548369188761089501688865079982949362061147061092352, 816138436266834965907761199157387532730653843052862659100672, -3929610357400604762227823307028919731985822153910816025346048, -2650321335820392644557704820650421609695370192473241226838016, -259477399044471992329619181914959078708610633513881502220288, 1749319529146082483199246704952136352090445745694898282037248, 8439876412757230744760383153817278946426018108787160650874880, 3993701346126061357549379685206381776628264715954617583665152, -9835300541670311463102089832892591386799816720153286637780992, -9202356111998022935227361407269336242951472636477626336149504, -2485473753810922310013688262492050352406325809523732691025920, 4375417959423324381107916408568744566650054881543210980605952, 17746568932372275181175474514439857860479419077995662107738112, 10043331990638720691023224726053664064388313048859778482176000, -16772965245912308641207822004103204266294937635393994611490816], [-18888027470570902027859804304487916541028346184037563208040448, -2808981127223979825265007629016797721656505090018707450626048, 9347659071487295073073299703048000860290424656588150547677184, 21081026582579566596680486552079575596135350139448616231632896, 11142667504124689225435384615006544575751426287815199870156800, -19887170827573715912031172499809156935304233541549598670061568, -22583211196994744794850686263190254678890696980789526960013312, 3309118687338776250753701779462267997374788521535155835240448, 15700661318755448130079674029890695724750300733352522958241792, 11024412114293492371785070696876157771548120549792715435409408, 191963671772959818885585610598628234985983681684147678478336, -13188676429874591010857090591419190072867469334844271031746560, -11046908083938521800633604255168875252575984789896841826140160, 7166058444588343980210809598996560284009691790316825793789952, 12140019114399403216921838329377503236015240624354982788857856, -1125398903651669946800613093342899332354250668058856975761408, -7782094616214987644993002917934424892497406329920535301980160, -1355563188791816996033162168012560091694973592046211652648960, 3380239500355660589594704084422886196457520842647783751024640, 1305448507267222568067112487138080701875038985559884915802112, -997797793867911024569094090659871191666433928254932834582528, -633140316396383465725866645682098364227108109944216707137536, 176864059921038170871505363226832211255506170220850509250560, 200441515671395885665382583936780025149788179134008839372800, -5983530483615570278036161637953676836819717735285191081984, -42831731422111397189457009094844540794032428352535737139200, -6068800518233116066053454207850729218728723421737900834816, 5893291057375991005958817618014546497720434288012312969216, 1761655412509045135501913379955076872481496399178144677888, -439452481881651550500176962466483570200661666830215020544, -238263436803105320835189759246646784818060729018151337984, 5505193045271189848251371080024637518282978043457699840], [16387728856186930882816925523155909082834469012075708416, 1242142730048874758001450119682148508234350517676933120, -538385455845475604261831644198834232119164757258272768, -37776075410268791611632772365646993089849606663045120, 18788834233131482331465188592862476115324915050086400, 1291230552274050622239558602820205314216963342336000, -322164670596801238328622778886551212856505794560000, -3396086138856145825073528039423766888972288000000, 4570979296623556963352509560331723358601216000000]]
private def appB_R1_g3 : Poly2 := [[374840480817583200, -196659034736304818736, 42951457817509399859232, -4991046332409825484206672, 323546221951331277456594864, -10796516477570086248718548432, 114023833811739509370470877600, 2016935398867419428476750637904, -15418020038141441599646535680112, -921921995688507839572821349240896, 10434234950968251767489993378901024, 78084687000324481562230760332302912, -1131686834640205327696355263092461952, -11529411675571434600078522088458129408, 206084626375988016745295273275597138944, -194285987193909109209540026822716612608, -11862177528042112699167043419733637915136, 58333870515031275412131789789241042046976, 273339356553692470676997844718911163440128, -2841152231216372369289155878616366157582336, -193302101678619981796832328509972485177344, 72363082080209171414786806072334524672757760, -153283561696849026827703643429514109608927232, -1109353224320623923462955515020077354128519168, 4607757780830536521556457201462497447828451328, 9565267081024499133408573217443901173277507584, -76907016794159766872763434705751639033054437376, -12227010663766733940945929774081371123098107904, 848491255934516854731136791810186540847759982592, -869812624246085458869805723562356476661657632768, -6308191214700553197962933898960519577009144463360, 13132330373124294034060539466028949209210550484992], [28504659989112000647442283796630934626594924003328, -103874549340318190524218023758815935499516305735680, -31394321877195130298402246793125185608619097849856, 464640809821409792163982015124943655194708136689664, -548626396237203859675347238160289623483196252356608, -517945532962921584155816546378775011856866297774080, 4006275787036388731999426038120020573440926887706624, -7828682062518786616039496812223785241769989356126208, -9765907279157493348759247213042527870173537260011520, 54870268001936981815178103189887025424849459736477696, -26941301919556971611425868797664844992044595299745792, -133117870806886363643641784330978716634317311449235456, 266003714044415171561906691614156745849518791896072192, -273705814255666030528060566523637664823233464210817024, -590097451382253694844930280557664953026743885795164160, 2966337229726014209023987903267944566431946991395143680, -1446177486462270632032952554892105825400270583660281856, -7459935882575142913738248428149841529406703661251297280, 11026447158042540937940090889864311952789891223765647360, -7894900468902184023090180594372600401119134207411486720, -14694870279149685088259455598758988366621108616535474176, 98326092484512565408285912716906948141362902656276758528, -66781487371062526587621201042473969988939834813889642496, -210513953989607141977199939219296584807488445780768849920, 273378362287873801492337438387270358161284765371831681024, -228539390031794185605005865131866768668803559840974635008, -49505841434827868437941638606343275313135075299453566976, 2100744483638057823776680835660634728855121385488853762048, -1817424323278685151858402012512062755280183361207032348672, -3461569973809097633458629223667863208333173549588574896128, 3523898932271551253181332818528529606776060146322197446656, -4842283188757160373008524479946605994259320022079209734144], [4810591988728924671908506174826108700050871733039073853440, 29448696426128090879429025930167319229741347463330441199616, -26330725808838991154042554332762414858613055458473609789440, -36235750975756378172836453879876485765754640684476625059840, 14841970445333494480678553154553887982358741916642638299136, -65478783099402118310104921548779494357494486521276172075008, 98498433972662318499386818311956330073342865583408897064960, 281468181807853060421713226152680621900648425654330849230848, -192395021279883265723247344389255056376193592231899101659136, -256170328954316343896384284661975957232288687029944659738624, -132455158576472510088403355384845373860145523717673203007488, -588889128004111953013719380703598175278685507606467695345664, 840618074675592441668315870883178023010977263065621365522432, 1877753663643766737915318519340322263433855563710605775863808, -570200487879787472128977509155930487034750977866390856269824, -1198764884750741950822108156672468643352764887970894114193408, -1841880437873525290437743654378588630417543269393073623269376, -3577523471645767364046332116663718626049719595060860326772736, 3636591210957417606239562343130934525005956095139338583539712, 8528306951279787542704265659757997170772274652379856049799168, 572220458516447548934161705585588304156290408291472769024000, -3568317119892343619614000036822450255613827576272183841783808, -8916987395726150792322313065460251157791123974811424856735744, -13811871791822726719397761968995127882994319720708523723587584, 8389137768526991792978262817292097927088224007922806356443136, 25416449497760277531644783345500990424355982046327292527902720, 7934814825203742596282314962032286440547016227606633358819328, -7881573280523631337503014230882785969556049131531514278838272, -22725277121797605967067174623607455192303389792014729717219328, -31063499226178949813263167460675916372840767760558238325538816, 11472153048942317571097812052918621443339324933467077376737280, 48938441976374602656916465164079332317159167856851514103431168], [19805820760735128490396353488773401076417421418917055340478464, -17898356085293466518154728637279792994921168430293281058848768, -34929854837272017114498382636446887207351252770234122293477376, -35152176946376957192383018124294783150814201176669271789404160, 13847877871826786848779263322375524658079013110544582748143616, 57872096278836827427881503188827056088276572921017164063834112, 20728596195272367574752173123436270711160901207402247939424256, -33240056807899575371280537983413599001894676954871194462453760, -33707098642142075409887996090790724803617641681546020667785216, -8352059192016711523882100005900315313362729043102115123167232, 18480380693685520218720025994182787779312366786605718425305088, 31153884365262683519741225436554226676774150187745683676594176, 4141839802420121558256742762216298700651925453025431231922176, -28218487324669068548125515394143463738041040501341146002227200, -15326180029318692419477088832383317922128058061789417640558592, 14579960825925669831442697578038868592127213124850008526422016, 13692184405317067088713294896955139434374870098564312102600704, -4110494540519564136056999936042138982288746325307096278499328, -7471256239278717327473039667545120248109025083716557189677056, -21099890428775927092385175156058708666337356657488644014080, 2775546407235310964463871553232930293354537429485150116249600, 596985407796343622287951258989967717007276310135177190834176, -698004356493719724166632404840825481565016567301150590631936, -295797491074182832507848088256058959213812514820327179550720, 106020414128527018694915910440127622985011927472159852593152, 81002084066454527371502356961312677216049829250438520635392, -4532179939902499844007294167509573600571490637072834756608, -13660350161853659568463497254707462700865567191971884171264, -1700034340157267336513714253809374971766765422640732569600, 1325892630147758927289899921543745511278482716154545569792, 371277174874722211678927664453812563953583546967554785280, -54377354852150209620295800690022459158354400039812464640], [-30641203054090448523044008132915520035099681774997864448, -474807033565334836993561360988033954002504552846196736, 1040146336160621179065340293131204048749844928279871488, 10402882471272082838744740390768303668647144812707840, -36347289148428389979796445702975611786038873371443200, -1237906914123460825679189342318497333243520483328000, 586566920984536724827164223944739800077461094400000, -7109537691958436374661469528673347901272883200000, -8088542418348913035799966526968629150351360000000]]
private def appB_R1_g4 : Poly2 := [[-448810282712818332, 229211616581500590432, -48097555920190667419668, 5229024323509569944469384, -296496092710377539948592972, 6531058791743841131569873776, 115627399562162541530660049108, -7006480539482370844037831797656, 18804096001903320158073488171640, 1998929603300603007148598251144224, -13546038765378809079031684865302512, -303448759578349488535883326134220512, 3016817376319258869638143600546929696, 30302992770161488827880621274141515776, -526095945603883606586360131152195032448, 675821343164937909649136150777607598848, 28034526035928806895891861827857003832064, -148931223864994583839898530511587046949888, -579898036268944944013245620092658402115072, 6824663636514343295072544491151051313486848, -2054997001304752346507714093390409595471872, -166067675834801384360351090122092168167411712, 407259517066051192570877803054911723383811072, 2413232462641091470001428013475161641122871296, -11242522335971627018175656737324408928869251072, -18616707126407807617365998461799033237505712128, 179518875085082163657545413701166097462658297856, -17658274895511967338078813366649700806372663296, -1907085261793315044230639605885613746975851913216, 2385434041390564755125057639703064049813076574208, 13554500551549744726722170720574421661484799754240, -31967174637967309097256620508490752781380664688640], [-56312463349548822639901886025164521503361245904896, 238188432851213235394360202784880973702643127418880, 20413159050514644583757995162261013254886984777728, -996836806172916930114810182601509716833273312706560, 1386280359942314157949154908245760495379768803065856, 707384632068184791967761279485715451539627493556224, -8716425307994126204998312140813125135197317148442624, 19076577300826295373736182714877062751098333217423360, 16821700565011218603292310044676909148746762677649408, -120953425023797669375347695654553671205564178719834112, 81319544076179455720226671459996387116242571757617152, 259768946397660334685244408550186572886950926956363776, -606050082803762045634668235265183942016332719424798720, 736754920400120788813480500129704395982518607205629952, 1053969448476436731779926147371418457228086577161306112, -6521490418569775029366658622147621858317640548116070400, 4349287348828052983979401827677231664938307474409127936, 14646568115645608417173120548091227246965574620030173184, -25301591254238871132285150564658580147389018461203070976, 22437573088684499926843586923635023910415838560645021696, 23493071234229327663832687947264717122237784644495867904, -211202084040341044026764053320756007735746314277841010688, 181084042042673773036463152316950685914155300837170085888, 402790186702520247991123578159271611192368816769380384768, -617969869944455459325068912270105678998387386713408274432, 593834936453375085102581271204053659420454317007191408640, -99149176612450887006219370493183037975647881479967473664, -4343408291644472029046720866855692208675714943283328188416, 4582576611309739880524181234990628592604343100206756134912, 6442194778581331624926330748273818043428153463583390302208, -7813078843985087103162851961722517413506618109201691443200, 10992956064564381146908035896590233018629525196082100830208], [-13562781145972084938253413425821312512662653092157466869760, -58574413264336435038061141120062668956590121476280402575360, 64416980679043928515037294246265420163086502460695829807104, 68027563307356593906992309971666063911362460013095582433280, -32485432355366469870780649508764889283991776623788002639872, 131889091577098869486731947918422317732131806571229314285568, -244820149502524991699629415630031500648908367658910255939584, -550620666106032351856762143032454596620870196520702686789632, 479474515572304403846558627344171671488019558627731262406656, 518219950923435740466728017276582903830581754094260165017600, 290600887185439036861582789441638612462454036776344866521088, 1105156508490857093128302703721317764798495022772566668345344, -2058483372301842054150997631325393759319391232846090739908608, -3741170004169948735244904065807963683828603930079384112726016, 1635081096511635941807869091200267707528668771525601727086592, 2741630707957408055763515387386942854731303707079997382459392, 4091312852739784206804579154739670384834691167487714916302848, 6674768163873761978464352039278724964463682972430677418442752, -9203774093758224779479860926692562192630537638327681489567744, -17670859748945495328224659577583038111173474327487750011355136, 425545613395193766952251239989166859184666586031509649489920, 9370205746450609485961231237215730939040481593875156114079744, 20198044446624526964856198901528674902646813308721766214926336, 26507263982976989167410679220748018930462034242174058017849344, -22921121008130023113217497621542890170436073781372839406862336, -54688952725198627332834125313181189866227973794157720449843200, -12919402509263645438808385089219054759284809768647074152185856, 22618546545644727857005439526075631833055825652809814335553536, 52242725839714119408709530202756290728424749818439746084405248, 61135580250966336345732682118906098254794203273150010352467968, -34925600557404068040886251056342302855317977156680448166854656, -107697017252139388506414219824573553482221074054788754119327744], [-35556742543302866889837441970762541333514902377690696693841920, 48248355977516828579344569426464425802978726111307132290727936, 79652405041042046833862492659269309901666801121673731203137536, 68692735980064565550940851056190079873057881241029773239517184, -42103072169852894853009157819072832769616055823887516292874240, -127602281149233614564831657743067091700557504561744311490707456, -35764641213348264279979038333032485766333353580920707865378816, 80901388622244501221991520593205266156334853072082214385090560, 73286829605870923245482565177365245142120398422196663101685760, 11114226256960691987995475804166960179343299661226515204407296, -46652723027217531123185689053794474236915666892399239495680000, -66792158188467189476362976389394932050981580913376249543393280, -2539789687891025823636294636606915345929112130152142838169600, 64639309001283645901295041212254082310876306930999536597860352, 30198540089734434806541736707350464875308641452807607608672256, -35386146647574565382988204754505203361960949581810225897275392, -29352647533661932572928604460248808097889746386996670391910400, 11107419535331004598966140541294560914608099350816818741641216, 16744891860148748595718026990398349527692896046441885677387776, -755788067556544412027845237961697448417170742350434797617152, -6450966012164736226726702542293718473283845545419593280913408, -1126071776934997468673681876402484051558046754783733412265984, 1688701055555477427503615064641899858665132365705349087363072, 635856100846706388774904879101650659643244352343081800957952, -273844985238836172547332285988688471216009606558128879435776, -184104394411739192298682681152386230666190458828676734648320, 16307920742019895801076987312224043532606650473304083660800, 32404398890643415742542633497604733596994151080921262981120, 3348503623320330806867572423363742357268711600935934099456, -3293713840525789927799754180705895677074474598361982828544, -859851607437628545354270553163822978519190158200484659200, 144287995608412448336625729388157574739505550176569786368], [76728843225386251760089894820240687008925248925101719552, 1597189799996360116687446929823688033224701595548123136, -2723100974519242865902635664139994544655842850277163008, -150282752604740174382383995638456916923157134390067200, 71853575370271344740932022955846781825655820307660800, 4498762356687932909643061310218614399059739279360000, -1216957972147282353314935464067805304881267343360000, -56250173859149777511167456140774888200732672000000, 9666287796113534584162067214417080409391104000000]]
private def appB_R1_g5 : Poly2 := [[274898082174840000, -137458129042282766400, 27910977976197803785536, -2858945056660157209061184, 140324303588974990154252352, -1151446884825856372828258752, -179526535131136694172075895680, 6121558611009281616063960524544, -7624882356803452009973995195968, -1594144113704606932858882828885824, 7522998787575989776550330477774208, 277286772948984779748134762441355264, -2344872955885187275884069974616049152, -26551031541491258272535865793281146880, 416899110770167961636167157944055746560, -360414905112504484500493709241749701632, -22604377857048620433461963612667390455808, 109509848942447150489996248558906529925120, 500599999814956333106391438768670325465088, -5189510284682164603820109835416940923482112, -241375963649316124434237944185059871653888, 129637747287308293102771168367766476783960064, -273352944201097597106948574874979812387061760, -1961560766484511275079953215401105602512732160, 8069903732704445193167443596237704153603555328, 16843346785979884956344810236569674157774815232, -132920440713224641430879460818361424975108014080, -25027505762348745797451360747434894550656679936, 1449855713339574017296490381555235496434759499776, -1425466515584237534722458123147735682935974002688, -10662441227846507649273162485036592722653119250432, 21570774199041502261572513789268579164388553392128], [47571824920028749114025000337124104702588927082496, -168998754714537816273058650648804655904856529174528, -49710421722794167520327179072345700348842179821568, 741687923952104892055023215496162699666509245972480, -921932026284506506895169109173690006111780482318336, -728166415616494858279591298122361814057858734489600, 6621968699903700867540344015043444803407689730228224, -13032272758189840664268350904032951722930121392259072, -15880731636067922460268784263170205768562571047075840, 87911878916491219162316761983951938478978697927852032, -44730511679916414268038611064642165868046569034481664, -203163499225928443796267721005044782373427754529980416, 432620574143188463527861270084897327166052909533102080, -478822508260501473977771659627313212135342215744454656, -947268678329657837072875207412136841805771233508196352, 4737045889494624923366722603170418966261335578395017216, -2340632889040379679443192695874833886660352753776197632, -11337030747143922340891285009367980049353864511764824064, 17595076391162936474376234641454751691397237988430708736, -14278471131564863092395924327827641530593402881648361472, -23197947948545274954891061061233828121794241766721847296, 155135687759343606728344059055042138184390603871956762624, -105412672822143799970889416588571483508890835869230956544, -315160178539302436605187203008319642906618905319591378944, 428122037559008881738247864912573297276482958911139217408, -395694249696666044905605901733417032376147231377037721600, -76830308559172962319257477000570130310250909528510955520, 3252085636148070985023756473844465007938096201194417422336, -2814822267408445843877686813885456291709203690495965921280, -5107527658976065158509047948134853886826119861093368070144, 5433965598232151775791290926223685464386123945114144342016, -7835564889455711989274661524557787898818198648235264835584], [7375790494125897182507612442885810283960185039797849423872, 44738999662974650282264119853052141961604023846527293194240, -40288867469337808027034207111440224181784914740646875496448, -53608338611635792691981946165648215251528743459495058866176, 22692805399451783728117628589624411036505983269898094116864, -100054425462128146870232836711590462948154128703857161666560, 150179896674521104460388758921394432845233573091315292307456, 424212585840411943147572760159250743428937650564578425176064, -293418101668366134750429115182077921105046521837281383284736, -391936828801396757763895003446544778649607570147231651594240, -202339156587224681622127373567410464025232205587545029869568, -871477696991197229167736805550468571486258943518101758541824, 1286594437239694662230743445174692990285736496034314268442624, 2854456589651147263873982584343332478099039775238028512985088, -875088237203228405581127863273705623474360890369142071230464, -1945080856606344422992589403562412644051866243384850971099136, -2840890709615591503187667642956289913843833961156300647694336, -5285373843792129546261729180236430861890410211392993617772544, 5636219455297529566318470994462529255519068101227220576501760, 13212123518178857288091325214500596270348701222125499741896704, 887093402939238934579333860992311582945081887392622069153792, -6205896302294884772115576624853926348476544062489184526401536, -13972725747652787254695100048887925740693638353550599975337984, -20704752410173945183001266739631410471330771063087491968925696, 13255551265004278996601681334939455230308987505608455121534976, 40121047741268388343565364973756754140337814945929547200069632, 12532341671980494175904637012572683417246582217438510249410560, -14313848118177102316093266572817784222835283023701461117698048, -36289702201275671097976709312532337227818518506678089789997056, -47250287899522668676904763377059049814144278851095623848951808, 18594221486321440513412816534100280211085027868608155713798144, 78160388502799882538268920603038406586344347209425332564131840], [31813502845792649086014414251238835934743166055902610162974720, -31313263757559102633461952841762128514496932388026335717490688, -56849230205139929707323199552259949669856894861288932468850688, -53669033053023698488186901894880423709841690724779941271961600, 23021712643837523798416159701608763676222380597423001026166784, 92699865372877699609878242396248631710900359632424499270385664, 33726492018925451926308392993504224003424837694813666117943296, -55284230826366922764535039379004794742890559954206485966225408, -55745250279744106976262625582245543787061807879223184604528640, -11671814480832743721844065764304570168215143344718702178205696, 31072388640378461084665566675995076617601719361937660945891328, 49699938162732641665029831617639427089668886694906149503762432, 6551610827565404213763918578429964295316643728996362734272512, -45876520784055144378829130571195535369290818224378034876579840, -25585651569807700197729517929562011746096369616606570131488768, 23925476100534799577021546665814859005514804764880800875282432, 23149293614402342109509960621528507391372361879621032120156160, -6732469963308783475598270188589389195961946599283982203879424, -12768021412978691862907157061044000225674116559683117618561024, -117681016792712788015599029576503295210695202280803026337792, 4796213042161099003089780226551127822689084422499450897825792, 1056695569488904355035450983054079151708704094341752336416768, -1221377329630266365029171105837150154172709429599739198832640, -523966206498739659219997122370169939001611062887093326839808, 188398003080149636138980072135168775454656753490679295901696, 145165334181809990680080688056977025722654665747935648546816, -8274644313851829386974298626418104361938862528822941581312, -24912871535819874885099031404185925383072418043372347850752, -3130398743371052733458354618474547394838627832591342895104, 2473009634016143037883705026802692274368563035494489784320, 710406842222749691934227756597608794211211874027266113536, -101680270551110636558692771807334422892278309936353509376], [-62054916313765751708976725060042318902339245154284601344, -2077849614395909330327244326725490977602828066160115712, 2206261229474387733997095405669308925440237050401914880, 167575971353406503511452610280964824174256765974609920, -53821563702001959657546165378160035364455038582784000, -4342637091147145625689546476275900956437311913984000, 936430424507609557588158129946783286262937681920000, 64488038914941333061973848762972954020544512000000, -5907937223911389290167681933809619776307200000000]]
private def appB_R1_lit : Poly2 := [[-12050326889856, 2317679538482304, -130152902886914688, 1607842536400043136, 12456707353266534912, -264696935272067319552, -639881564400277095168, 19151160943305051562752, 39682720769271846493824, -771781450472979942522240, -2471117232327350819338368, 14207490463398625520986752, 84609088759414821212948736, 131141950431867066423287808, -429066309552884833851376128, -9166490211644572834867364352, -61022091088549394820318477312, -79250166741853871846984116224, 1398338422739194975035098867712, 10249410956125439716807591507968, 17951522866038525355505097043968, -159689271728447420945284439949312, -1094119911983776551413465151037440, -1454377172307559920279338003030016, 12713523104421682632237842215354368, 68405423345760500284130009498124288, 66916883025084129009847042000748544, -634281977511030625456395727822454784, -2790614483357679565798643825865523200, -1609356214011649463299575568480075776, 22056172453889786671292594958431944704, 69802812799284107016922987659266359296], [805582070419390771035227322760822784, -459310095622778104955422168791433347072, -1005587311375381276280448872303157051392, 238116485456858689690985165387277008896, 5412988456448355688666614259207674789888, 11249994821248002491675316964935134609408, 1074288321874634064933247592137423323136, -49790627401193276056130711323743765921792, -113901931786966756205242548373743112028160, -28130779335484483052922159834506870128640, 371590321978668947071602770849514314006528, 828058003915876081066328386546027812880384, 446379550348471077050220805872523489050624, -1927486119862962053607896708468110543290368, -5658471244099505703583765636760888850513920, -4298876650260796661476160357309043435372544, 10069824714090149496840301455167226860535808, 29038660971580871436056927224610329754337280, 26100111678701164328425897171710156239536128, -27557353300874362094230482244323524565008384, -137888779822728671237726226767555159893475328, -167989122042712883544702557857639061541355520, 116187965252919552315116625486766522419380224, 538444098865064416690287715278411289906380800, 602706555419668669563488971437717602412003328, 15359124759245834114929928981335622237028352, -1798609574270686751359317270038485638192300032, -3213675454426004029279311127326576199612760064, 486522439091286469094128136068721006228799488, 5998308140716851557569784837364494399067652096, 6589680117570611052474935771947415844088184832, 5183217672496696489983036657554380813900972032], [-13000559594323407482999106241240692421398888448, -38268112313916708022152418158606298356767522816, 2004402151550074042736966218346941745681399808, 46701455794232050193077507329087736943996829696, 26331118403120869510106393472559193998112063488, 80084011821330946071193493481412538985554640896, -48529711374558981024698025207194048370191630336, -337725956602875870291560515892000181997019332608, 92801603338512231539144013090348894160968220672, 281577751721935051588760059378912732660960854016, -189777481787518786279809516990249193808431415296, 805743360567821989278206994363014794618259636224, -101214631394006792788316441608493285545575710720, -2396395848386771578990363277207139955747533619200, 1658992556451418994510600529378677804395915116544, 1049578867663337516656730979219476658815577882624, -3192690361707954883151593583105247401544362491904, 6366294520299489272915317360254166110777609551872, -1353985445675392296438426707283533945331785924608, -12601285916308632296867707846925379883067456356352, 14686550029079361562344668988165872274303638044672, -1197615981840916976332714029864298792993188478976, -18328232816407670411510363270177876516505869352960, 35533092396060280570502266928224705300338537660416, -17293756922653518181763175137419017112168096071680, -40296199369872949766651017376028351275357347774464, 70719265587351963524594638594371482301270734143488, -33786805881462847438883893995150544699629380829184, -46867088459553564524102733858646806199575309713408, 117784058065998243570550077643295256137519691988992, -89300948691625971832369792914000080100283908096000, -57528075278536611667508713755924398541748041678848], [176980323323807762953585381086692294235168702464000, -133744657385316897755878089721862493174004717715456, -38841732788066912214372922616460236191758047772672, 199903381561528352021844028782838086383381317156864, -194478343065458215363149381305359632345112820842496, -7792283559259117922625139041627032373638308298752, 210137105969870433309936247533465565052445562765312, -198416405253676216984040225655200840480345689161728, 7572799308575172789799682957942378032398059175936, 158621416999896369177891545185223663451654854803456, -160789307068268882345471182230046779711035900166144, 21220379536735813187751332065071337908815068659712, 109402477801263535178367401185276357130247378829312, -101660258257155254438214379548192386349784958500864, -1925654485312369648483331830226225634464271171584, 60711559159922558829872913861358441263528977367040, -32228912139190426903963423610011518927422703534080, -11070578782399316278752020842098917154635506515968, 17012970877988367092884427418303291256050494210048, -2981866859048055813522245011968518893618115641344, -3601592948454361716601379951226487694881630191616, 1695087520045452306966667882143969333291031461888, 257191822214055020577711774890007219500312690688, -278080036326348777367065137366893778329845891072, -2664240948067592025670132339099037008882827264, 15931138456553977354923662347450824754949259264, 8345260932432937127760442199973709377913749504, 386700683979452674116628866732477392923656192, -3246983227712311957697845885446441372487778304, -9811480567176908220539271512924677623250944, 598740933038015251136628388959663461454839808, -14808945092045218937353484621638630461407232], [-71587368546762124963265952195943531473272832, 681078138660571618452752664769910248833024, 5958494136568240257608403261037978822115328, 244907198833941144884716851387112850718720, -319224597214958690254214310316762516684800, -37518181379374752649377376368372744192000, 7424542448874277776852660828619407360000, 1785124329280714835977687693000704000000, 103064172971055334719659245043712000000]]

private lemma appB_b00_eq : bMul (bOfP1 (appB_H1.getD 0 [])) (bOfP1 (appB_H1.getD 0 [])) = appB_b00 := by decide
private lemma appB_b01_eq : bMul (bOfP1 (appB_H1.getD 0 [])) (bOfP1 (appB_H1.getD 1 [])) = appB_b01 := by decide
private lemma appB_b02_eq : bMul (bOfP1 (appB_H1.getD 0 [])) (bOfP1 (appB_H1.getD 2 [])) = appB_b02 := by decide
private lemma appB_b11_eq : bMul (bOfP1 (appB_H1.getD 1 [])) (bOfP1 (appB_H1.getD 1 [])) = appB_b11 := by decide
private lemma appB_b12_eq : bMul (bOfP1 (appB_H1.getD 1 [])) (bOfP1 (appB_H1.getD 2 [])) = appB_b12 := by decide
private lemma appB_b22_eq : bMul (bOfP1 (appB_H1.getD 2 [])) (bOfP1 (appB_H1.getD 2 [])) = appB_b22 := by decide

private lemma appB_R1_g1_eq :
    let a2 := bOfP1 (appB_Ft.getD 2 []); let a3 := bOfP1 (appB_Ft.getD 3 [])
    let b0 := bOfP1 (appB_H1.getD 0 [])
    bNorm (p2Add (bMul (bMul a3 a3) (bMul b0 appB_b00))
                 (p2Scale1 [-1] (bMul (bMul a2 a3) (bMul b0 appB_b01)))) = appB_R1_g1 := by decide

private lemma appB_R1_g2_eq :
    let a1 := bOfP1 (appB_Ft.getD 1 []); let a2 := bOfP1 (appB_Ft.getD 2 []); let a3 := bOfP1 (appB_Ft.getD 3 [])
    let b0 := bOfP1 (appB_H1.getD 0 [])
    bNorm (p2Add (bMul (p2Sub (bMul a2 a2) (p2Scale1 [2] (bMul a1 a3))) (bMul b0 appB_b02))
                 (bMul (bMul a1 a3) (bMul b0 appB_b11))) = appB_R1_g2 := by decide

private lemma appB_R1_g3_eq :
    let a0 := bOfP1 (appB_Ft.getD 0 []); let a1 := bOfP1 (appB_Ft.getD 1 [])
    let a2 := bOfP1 (appB_Ft.getD 2 []); let a3 := bOfP1 (appB_Ft.getD 3 [])
    let b0 := bOfP1 (appB_H1.getD 0 [])
    bNorm (p2Add (bMul (p2Sub (p2Scale1 [3] (bMul a0 a3)) (bMul a1 a2)) (bMul b0 appB_b12))
                 (bMul (p2Sub (bMul a1 a1) (p2Scale1 [2] (bMul a0 a2))) (bMul b0 appB_b22))) = appB_R1_g3 := by decide

private lemma appB_R1_g4_eq :
    let a0 := bOfP1 (appB_Ft.getD 0 []); let a2 := bOfP1 (appB_Ft.getD 2 []); let a3 := bOfP1 (appB_Ft.getD 3 [])
    let b1 := bOfP1 (appB_H1.getD 1 [])
    bNorm (p2Add (p2Scale1 [-1] (bMul (bMul a0 a3) (bMul b1 appB_b11)))
                 (bMul (bMul a0 a2) (bMul b1 appB_b12))) = appB_R1_g4 := by decide

private lemma appB_R1_g5_eq :
    let a0 := bOfP1 (appB_Ft.getD 0 []); let a1 := bOfP1 (appB_Ft.getD 1 [])
    let b1 := bOfP1 (appB_H1.getD 1 []); let b2 := bOfP1 (appB_H1.getD 2 [])
    bNorm (p2Add (p2Scale1 [-1] (bMul (bMul a0 a1) (bMul b1 appB_b22)))
                 (bMul (bMul a0 a0) (bMul b2 appB_b22))) = appB_R1_g5 := by decide

private lemma appB_R1_sum_eq :
    bNorm (p2Add appB_R1_g1 (p2Add appB_R1_g2 (p2Add appB_R1_g3 (p2Add appB_R1_g4 appB_R1_g5)))) = appB_R1_lit := by
  decide

private lemma appB_R1_rhs_eq :
    bMul (bOfP1 appB_R1_pre_lit) (bMul (bOfP1 appB_PP) (bMul (bOfP1 appB_EE) (bOfP1 appB_EE))) = appB_R1_lit := by
  decide

private lemma appB_R1_eval_factored (T : ℝ) :
    p2Eval appB_R1B T (T ^ 32) =
      p1Eval appB_R1_pre_lit T * (p1Eval appB_PP T * (p1Eval appB_EE T * p1Eval appB_EE T)) := by
  have hsum := congrArg (fun q => p2Eval q T (T ^ 32)) appB_R1_sum_eq
  have hrhs := congrArg (fun q => p2Eval q T (T ^ 32)) appB_R1_rhs_eq
  have hg1 := congrArg (fun q => p2Eval q T (T ^ 32)) appB_R1_g1_eq
  have hg2 := congrArg (fun q => p2Eval q T (T ^ 32)) appB_R1_g2_eq
  have hg3 := congrArg (fun q => p2Eval q T (T ^ 32)) appB_R1_g3_eq
  have hg4 := congrArg (fun q => p2Eval q T (T ^ 32)) appB_R1_g4_eq
  have hg5 := congrArg (fun q => p2Eval q T (T ^ 32)) appB_R1_g5_eq
  have hb00 := congrArg (fun q => p2Eval q T (T ^ 32)) appB_b00_eq
  have hb01 := congrArg (fun q => p2Eval q T (T ^ 32)) appB_b01_eq
  have hb02 := congrArg (fun q => p2Eval q T (T ^ 32)) appB_b02_eq
  have hb11 := congrArg (fun q => p2Eval q T (T ^ 32)) appB_b11_eq
  have hb12 := congrArg (fun q => p2Eval q T (T ^ 32)) appB_b12_eq
  have hb22 := congrArg (fun q => p2Eval q T (T ^ 32)) appB_b22_eq
  simp only [p2Eval_bNorm, p2Eval_add, p2Eval_sub, p2Eval_scale1, p2Eval_bMul, p2Eval_bOfP1,
    p1Eval_cons, p1Eval_nil, mul_zero, add_zero] at hsum hrhs hg1 hg2 hg3 hg4 hg5 hb00 hb01 hb02 hb11 hb12 hb22
  push_cast at hsum hrhs hg1 hg2 hg3 hg4 hg5 hb00 hb01 hb02 hb11 hb12 hb22
  have hR1_eq : p2Eval appB_R1B T (T ^ 32) = p2Eval appB_R1_lit T (T ^ 32) := by
    rw [← hsum, ← hg1, ← hg2, ← hg3, ← hg4, ← hg5, ← hb00, ← hb01, ← hb02, ← hb11, ← hb12, ← hb22]
    unfold appB_R1B res32B
    simp only [p2Eval_bNorm, p2Eval_add, p2Eval_sub, p2Eval_scale1, p2Eval_bMul, p2Eval_bOfP1,
      p1Eval_cons, p1Eval_nil, mul_zero, add_zero]
    push_cast
    ring
  rw [hR1_eq, ← hrhs]

-- 1D + 2D Bernstein certificates eliminating EE(T) = 0 on (0, 0.409]
private lemma appB_EE_pos_1 : p1BernAllPosOn appB_EE 0 1160 100000 = true := by decide
private lemma appB_EE_neg_2 : p1BernAllNegOn appB_EE 1161 14772 100000 = true := by decide
private lemma appB_EE_pos_3 : p1BernAllPosOn appB_EE 14773 23709 100000 = true := by decide
private lemma appB_EE_neg_4 : p1BernAllNegOn appB_EE 23710 40900 100000 = true := by decide
private lemma appB_E1_p1 : p2BernAllPosOn appB_Ft 1160 1161 100000 1 2 1 = true := by decide
private lemma appB_E2_p1 : p2BernAllPosOn appB_Ft 14772 14773 100000 1000 1045 1000 = true := by decide
private lemma appB_E2_p2 : p2BernAllNegOn appB_G2t 14772 14773 100000 1045 1055 1000 = true := by decide
private lemma appB_E2_p3 : p2BernAllNegOn appB_Ft 14772 14773 100000 1055 1835 1000 = true := by decide
private lemma appB_E2_p4 : p2BernAllPosOn appB_G2t 14772 14773 100000 1835 1845 1000 = true := by decide
private lemma appB_E2_p5 : p2BernAllPosOn appB_Ft 14772 14773 100000 1845 2000 1000 = true := by decide
private lemma appB_E3_p1 : p2BernAllPosOn appB_Ft 23709 23710 100000 1000 1280 1000 = true := by decide
private lemma appB_E3_p2 : p2BernAllNegOn appB_G2t 23709 23710 100000 1280 1300 1000 = true := by decide
private lemma appB_E3_p3 : p2BernAllNegOn appB_Ft 23709 23710 100000 1300 2000 1000 = true := by decide

-- Quadratic root 2T^2 + 8T - 1 = 0 elimination certificates
private def appB_Q2 : Poly1 := [-1, 8, 2]

private lemma appB_Q2_Ft_factor :
    let p0 := p1Sub (p1Scale 21 (appB_Ft.getD 0 [])) (p1Scale (-153) (appB_Ft.getD 3 []))
    let p1 := p1Sub (p1Scale 21 (appB_Ft.getD 1 [])) (p1Scale 299 (appB_Ft.getD 3 []))
    let p2 := p1Sub (p1Scale 21 (appB_Ft.getD 2 [])) (p1Scale (-167) (appB_Ft.getD 3 []))
    p1Trim p0 = p1Trim (p1Mul appB_Q2 (p1DivExact p0 appB_Q2)) ∧
    p1Trim p1 = p1Trim (p1Mul appB_Q2 (p1DivExact p1 appB_Q2)) ∧
    p1Trim p2 = p1Trim (p1Mul appB_Q2 (p1DivExact p2 appB_Q2)) := by
  decide

private lemma appB_Q2_Ft3_gcd :
    let g := p1PseudoGcdFuel 5 (appB_Ft.getD 3 []) appB_Q2
    g.length = 1 ∧ g.getD 0 0 ≠ 0 := by decide

private def appB_G1_at_97 : Poly1 :=
  (List.range 8).foldl
    (fun acc k => p1Add acc (p1Scale ((9 : ℤ) ^ k * (7 : ℤ) ^ (7 - k)) (appB_G1t.getD k []))) []

private lemma appB_Q2_G1_97_gcd :
    let g := p1PseudoGcdFuel 5 appB_G1_at_97 appB_Q2
    g.length = 1 ∧ g.getD 0 0 ≠ 0 := by decide

-- 1D Bernstein certificates for PP(T) outside the two root boxes
private lemma appB_PP_neg_left : p1BernAllNegOn appB_PP 0 143759 1000000 = true := by decide
private lemma appB_PP_pos_mid : p1BernAllPosOn appB_PP 143760 295410 1000000 = true := by decide
private lemma appB_PP_neg_right : p1BernAllNegOn appB_PP 29543 40900 100000 = true := by decide

-- 2D Bernstein certificates for root 1 (T ∈ [143759/1000000, 143760/1000000])
private lemma appB_r1_p1 : p2BernAllPosOn appB_Ft 143759 143760 1000000 1000 1036 1000 = true := by decide
private lemma appB_r1_p2 : p2BernAllNegOn appB_G1t 143759 143760 1000000 1036 1042 1000 = true := by decide
private lemma appB_r1_p3 : p2BernAllNegOn appB_Ft 143759 143760 1000000 1042 1400 1000 = true := by decide
private lemma appB_r1_p4 : p2BernAllNegOn appB_Ft 143759 143760 1000000 14000 16967 10000 = true := by decide
private lemma appB_r1_p6 : p2BernAllPosOn appB_Ft 143759 143760 1000000 16974 20000 10000 = true := by decide

-- 2D Bernstein certificates for root 2 (T ∈ [29541/100000, 29543/100000])
private lemma appB_r2_p1 : p2BernAllPosOn appB_Ft 29541 29543 100000 10000 12520 10000 = true := by decide
private lemma appB_r2_p3 : p2BernAllNegOn appB_Ft 29541 29543 100000 12523 20000 10000 = true := by decide

-- 2D Bernstein enclosures of D1, X1, Y1 on the two root boxes (for 4C < 0)
private lemma appB_r1_D1_lo :
    p2BernAllPosOn (p2Add (p2Scale1 [1000] appB_D1_lit) [[150]]) 143759 143760 1000000 16967 16974 10000 = true := by decide
private lemma appB_r1_D1_hi :
    p2BernAllNegOn (p2Add (p2Scale1 [1000] appB_D1_lit) [[149]]) 143759 143760 1000000 16967 16974 10000 = true := by decide
private lemma appB_r1_X1_lo :
    p2BernAllPosOn (p2Add (p2Scale1 [1000] appB_X1_lit) [[516]]) 143759 143760 1000000 16967 16974 10000 = true := by decide
private lemma appB_r1_X1_hi :
    p2BernAllNegOn (p2Add (p2Scale1 [1000] appB_X1_lit) [[514]]) 143759 143760 1000000 16967 16974 10000 = true := by decide
private lemma appB_r1_Y1_lo :
    p2BernAllPosOn (p2Add (p2Scale1 [100000] appB_Y1_lit) [[444]]) 143759 143760 1000000 16967 16974 10000 = true := by decide
private lemma appB_r1_Y1_hi :
    p2BernAllNegOn (p2Add (p2Scale1 [100000] appB_Y1_lit) [[440]]) 143759 143760 1000000 16967 16974 10000 = true := by decide

private lemma appB_r2_D1_lo :
    p2BernAllPosOn (p2Add (p2Scale1 [1000] appB_D1_lit) [[-3148]]) 29541 29543 100000 12520 12523 10000 = true := by decide
private lemma appB_r2_D1_hi :
    p2BernAllNegOn (p2Add (p2Scale1 [1000] appB_D1_lit) [[-3154]]) 29541 29543 100000 12520 12523 10000 = true := by decide
private lemma appB_r2_X1_lo :
    p2BernAllPosOn (p2Add (p2Scale1 [1000] appB_X1_lit) [[-5714]]) 29541 29543 100000 12520 12523 10000 = true := by decide
private lemma appB_r2_X1_hi :
    p2BernAllNegOn (p2Add (p2Scale1 [1000] appB_X1_lit) [[-5729]]) 29541 29543 100000 12520 12523 10000 = true := by decide
private lemma appB_r2_Y1_lo :
    p2BernAllPosOn (p2Add (p2Scale1 [1000] appB_Y1_lit) [[-1304]]) 29541 29543 100000 12520 12523 10000 = true := by decide
private lemma appB_r2_Y1_hi :
    p2BernAllNegOn (p2Add (p2Scale1 [1000] appB_Y1_lit) [[-1306]]) 29541 29543 100000 12520 12523 10000 = true := by decide

private lemma appB_G1t_len : appB_G1t.length = 8 := by decide

-- #### 5.6: Appendix B Main Impossibility Theorem (`appB_no_solution`)

private lemma appB_Ft_eq_list :
    appB_Ft = [appB_Ft.getD 0 [], appB_Ft.getD 1 [], appB_Ft.getD 2 [], appB_Ft.getD 3 []] := by decide

private lemma appB_G1t_eq_list :
    appB_G1t = [appB_G1t.getD 0 [], appB_G1t.getD 1 [], appB_G1t.getD 2 [], appB_G1t.getD 3 [],
                appB_G1t.getD 4 [], appB_G1t.getD 5 [], appB_G1t.getD 6 [], appB_G1t.getD 7 []] := by decide

private lemma appB_Q2_contra {T p : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (hQ2 : p1Eval appB_Q2 T = 0) (hFt : p2Eval appB_Ft T p = 0) (hG1t : p2Eval appB_G1t T p = 0) :
    False := by
  obtain ⟨hr0, hr1, hr2⟩ := appB_Q2_Ft_factor
  have hdiv : ∀ (u : Poly1), p1Trim u = p1Trim (p1Mul appB_Q2 (p1DivExact u appB_Q2)) → p1Eval u T = 0 := by
    intro u hu
    have h1 := congrArg (fun q => p1Eval q T) hu
    rw [p1Eval_trim, p1Eval_trim, p1Eval_mul, hQ2, zero_mul] at h1
    exact h1
  have h0 := hdiv _ hr0
  have h1 := hdiv _ hr1
  have h2 := hdiv _ hr2
  simp only [p1Eval_sub, p1Eval_scale] at h0 h1 h2
  push_cast at h0 h1 h2
  have ha3_ne : p1Eval (appB_Ft.getD 3 []) T ≠ 0 := by
    intro ha3
    have hg0 := p1Eval_pseudoGcdFuel_zero 5 ha3 hQ2
    obtain ⟨hlen, hnz⟩ := appB_Q2_Ft3_gcd
    revert hg0 hlen hnz
    generalize p1PseudoGcdFuel 5 (appB_Ft.getD 3 []) appB_Q2 = g
    intro hg0 hlen hnz
    rcases g with _ | ⟨c, _ | _⟩
    · simp at hlen
    · simp only [List.getD_cons_zero] at hnz
      simp only [p1Eval_cons, p1Eval_nil, mul_zero, add_zero] at hg0
      exact hnz (Int.cast_eq_zero.mp hg0)
    · simp at hlen
  have hFt_exp : p2Eval appB_Ft T p =
      p1Eval (appB_Ft.getD 0 []) T + p * (p1Eval (appB_Ft.getD 1 []) T +
        p * (p1Eval (appB_Ft.getD 2 []) T + p * p1Eval (appB_Ft.getD 3 []) T)) := by
    conv_lhs => rw [appB_Ft_eq_list]
    simp [p2Eval_cons, p2Eval_nil]
  rw [hFt_exp] at hFt
  have hfac : p1Eval (appB_Ft.getD 3 []) T * ((p - 1) * (7 * p - 9) * (3 * p - 17)) = 0 := by
    linear_combination 21 * hFt - h0 - p * h1 - p ^ 2 * h2
  have hp_roots := (mul_eq_zero.mp hfac).resolve_left ha3_ne
  have hp_eq : p = 9 / 7 := by
    rcases mul_eq_zero.mp hp_roots with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1' | h2'
      · linarith
      · linarith
    · linarith
  have hG97 : p1Eval appB_G1_at_97 T = 0 := by
    have hG_exp : p1Eval appB_G1_at_97 T = (7 : ℝ) ^ 7 * p2Eval appB_G1t T (9 / 7) := by
      unfold appB_G1_at_97
      conv_rhs => rw [appB_G1t_eq_list]
      simp only [List.range_succ, List.range_zero, List.foldl_append, List.foldl_nil, List.foldl_cons,
        p1Eval_add, p1Eval_scale, p1Eval_nil, p2Eval_cons, p2Eval_nil]
      norm_num
      ring
    rw [hG_exp, ← hp_eq, hG1t, mul_zero]
  have hg0 := p1Eval_pseudoGcdFuel_zero 5 hG97 hQ2
  obtain ⟨hlen, hnz⟩ := appB_Q2_G1_97_gcd
  revert hg0 hlen hnz
  generalize p1PseudoGcdFuel 5 appB_G1_at_97 appB_Q2 = g
  intro hg0 hlen hnz
  rcases g with _ | ⟨c, _ | _⟩
  · simp at hlen
  · simp only [List.getD_cons_zero] at hnz
    simp only [p1Eval_cons, p1Eval_nil, mul_zero, add_zero] at hg0
    exact hnz (Int.cast_eq_zero.mp hg0)
  · simp at hlen

private lemma appB_EE_contra {T p : ℝ} (hT0 : 0 < T) (hT_ub : T ≤ 409 / 1000)
    (hp1 : 1 < p) (hp2 : p < 2)
    (hEE : p1Eval appB_EE T = 0) (hFt : p2Eval appB_Ft T p = 0) (hG2t : p2Eval appB_G2t T p = 0) :
    False := by
  have hnot1 : ¬ T ≤ 1160 / 100000 := fun h => by
    have := p1Eval_pos_of_bern1 (by norm_num) (by norm_num) appB_EE_pos_1 (x := T) (by linarith) (by simpa using h)
    linarith
  have hnot2 : ¬ (1161 / 100000 ≤ T ∧ T ≤ 14772 / 100000) := fun ⟨h1, h2⟩ => by
    have := p1Eval_neg_of_bern1 (by norm_num) (by norm_num) appB_EE_neg_2 (x := T) (by simpa using h1) (by simpa using h2)
    linarith
  have hnot3 : ¬ (14773 / 100000 ≤ T ∧ T ≤ 23709 / 100000) := fun ⟨h1, h2⟩ => by
    have := p1Eval_pos_of_bern1 (by norm_num) (by norm_num) appB_EE_pos_3 (x := T) (by simpa using h1) (by simpa using h2)
    linarith
  have hnot4 : ¬ (23710 / 100000 ≤ T) := fun h => by
    have := p1Eval_neg_of_bern1 (by norm_num) (by norm_num) appB_EE_neg_4 (x := T) (by simpa using h) (by norm_num at hT_ub ⊢; linarith)
    linarith
  by_cases hT1 : T ≤ 1161 / 100000
  · have hpos := p2Eval_pos_of_bern2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) appB_E1_p1
      (t := T) (x := p) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
    linarith
  · by_cases hT2 : T ≤ 14773 / 100000
    · have hT2_lo : 14772 / 100000 ≤ T := by
        by_contra hlt; exact hnot2 ⟨by linarith, by linarith⟩
      by_cases hp_a : p ≤ 1045 / 1000
      · have := p2Eval_pos_of_bern2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) appB_E2_p1
          (t := T) (x := p) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
        linarith
      · by_cases hp_b : p ≤ 1055 / 1000
        · have := p2Eval_neg_of_bern2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) appB_E2_p2
            (t := T) (x := p) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
          linarith
        · by_cases hp_c : p ≤ 1835 / 1000
          · have := p2Eval_neg_of_bern2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) appB_E2_p3
              (t := T) (x := p) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
            linarith
          · by_cases hp_d : p ≤ 1845 / 1000
            · have := p2Eval_pos_of_bern2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) appB_E2_p4
                (t := T) (x := p) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
              linarith
            · have := p2Eval_pos_of_bern2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) appB_E2_p5
                (t := T) (x := p) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
              linarith
    · have hT3_lo : 23709 / 100000 ≤ T := by
        by_contra hlt; exact hnot3 ⟨by linarith, by linarith⟩
      have hT3_hi : T ≤ 23710 / 100000 := by
        by_contra hgt; exact hnot4 (by linarith)
      by_cases hp_a : p ≤ 1280 / 1000
      · have := p2Eval_pos_of_bern2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) appB_E3_p1
          (t := T) (x := p) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
        linarith
      · by_cases hp_b : p ≤ 1300 / 1000
        · have := p2Eval_neg_of_bern2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) appB_E3_p2
            (t := T) (x := p) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
          linarith
        · have := p2Eval_neg_of_bern2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) appB_E3_p3
            (t := T) (x := p) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
          linarith

private lemma appB_r1_C4_contra {T p X Y : ℝ}
    (hTlo : 143759 / 1000000 ≤ T) (hThi : T ≤ 143760 / 1000000)
    (hplo : 16967 / 10000 ≤ p) (hphi : p ≤ 16974 / 10000)
    (hDX : p2Eval appB_D1 T p * X = p2Eval appB_X1 T p)
    (hDY : p2Eval appB_D1 T p * Y = p2Eval appB_Y1 T p)
    (hC4 : let Q := 1 + 2 * T ^ 2
           let s := (2 - 4 * T ^ 2) / Q
           let al := p1Eval appB_al T / (2 * Q)
           let be := p1Eval appB_be T / (2 * T * Q)
           let Z := (al ^ 2 * X - be ^ 2 * Y) / 4
           let W := (al ^ 2 * X + be ^ 2 * Y) / 2
           0 < Z * (9 - 3 * W + Z ^ 2) - phi s * (2 + 3 * p - p ^ 3)) :
    False := by
  have hD1_lo := p2Eval_gt_of_bern2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    appB_r1_D1_lo (t := T) (x := p) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
  have hD1_hi := p2Eval_lt_of_bern2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    appB_r1_D1_hi (t := T) (x := p) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
  have hX1_lo := p2Eval_gt_of_bern2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    appB_r1_X1_lo (t := T) (x := p) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
  have hX1_hi := p2Eval_lt_of_bern2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    appB_r1_X1_hi (t := T) (x := p) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
  have hY1_lo := p2Eval_gt_of_bern2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    appB_r1_Y1_lo (t := T) (x := p) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
  have hY1_hi := p2Eval_lt_of_bern2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    appB_r1_Y1_hi (t := T) (x := p) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
  rw [← appB_D1_eq] at hD1_lo hD1_hi
  rw [← appB_X1_eq] at hX1_lo hX1_hi
  rw [← appB_Y1_eq] at hY1_lo hY1_hi
  norm_num at hD1_lo hD1_hi hX1_lo hX1_hi hY1_lo hY1_hi
  have hX_lo : (514 : ℝ) / 150 < X := by nlinarith only [hDX, hD1_lo, hD1_hi, hX1_hi]
  have hX_hi : X < (516 : ℝ) / 149 := by nlinarith only [hDX, hD1_lo, hD1_hi, hX1_lo]
  have hY_lo : (440 : ℝ) / 15000 < Y := by nlinarith only [hDY, hD1_lo, hD1_hi, hY1_hi]
  have hY_hi : Y < (444 : ℝ) / 14900 := by nlinarith only [hDY, hD1_lo, hD1_hi, hY1_lo]
  dsimp only at hC4
  set Q := 1 + 2 * T ^ 2
  set s := (2 - 4 * T ^ 2) / Q
  set al := p1Eval appB_al T / (2 * Q)
  set be := p1Eval appB_be T / (2 * T * Q)
  set Z := (al ^ 2 * X - be ^ 2 * Y) / 4
  set W := (al ^ 2 * X + be ^ 2 * Y) / 2
  have hQ_lo : (104133 / 100000 : ℝ) < Q := by dsimp [Q]; nlinarith only [hTlo, hThi]
  have hQ_hi : Q < (104134 / 100000 : ℝ) := by dsimp [Q]; nlinarith only [hTlo, hThi]
  have hs_lo : (18412 / 10000 : ℝ) < s := by
    have : s * Q = 2 - 4 * T ^ 2 := div_mul_cancel₀ _ (by linarith only [hQ_lo])
    nlinarith only [this, hTlo, hThi, hQ_lo, hQ_hi]
  have hs_hi : s < (18413 / 10000 : ℝ) := by
    have : s * Q = 2 - 4 * T ^ 2 := div_mul_cancel₀ _ (by linarith only [hQ_lo])
    nlinarith only [this, hTlo, hThi, hQ_lo, hQ_hi]
  have hal_val : p1Eval appB_al T = (3 - 2 * T ^ 2) * (1 + 2 * T) := by
    simp [appB_al, appB_sp1, p1Eval_mul, p1Eval_cons, p1Eval_nil]; ring
  have hbe_val : p1Eval appB_be T = (1 - 6 * T ^ 2) * (1 - T) := by
    simp [appB_be, appB_sm1, p1Eval_mul, p1Eval_cons, p1Eval_nil]; ring
  have hT2_lo : (143759 / 1000000 : ℝ) ^ 2 ≤ T ^ 2 := by nlinarith only [hTlo, hThi]
  have hT2_hi : T ^ 2 ≤ (143760 / 1000000 : ℝ) ^ 2 := by nlinarith only [hTlo, hThi]
  have hTQ_lo : (14970 / 100000 : ℝ) < T * Q := by nlinarith only [hTlo, hThi, hQ_lo, hQ_hi]
  have hTQ_hi : T * Q < (14971 / 100000 : ℝ) := by nlinarith only [hTlo, hThi, hQ_lo, hQ_hi]
  have hal_lo : (1829 / 1000 : ℝ) < al := by
    have : al * (2 * Q) = (3 - 2 * T ^ 2) * (1 + 2 * T) := by rw [← hal_val]; exact div_mul_cancel₀ _ (by linarith only [hQ_lo])
    nlinarith only [this, hTlo, hThi, hT2_lo, hT2_hi, hQ_lo, hQ_hi]
  have hal_hi : al < (1830 / 1000 : ℝ) := by
    have : al * (2 * Q) = (3 - 2 * T ^ 2) * (1 + 2 * T) := by rw [← hal_val]; exact div_mul_cancel₀ _ (by linarith only [hQ_lo])
    nlinarith only [this, hTlo, hThi, hT2_lo, hT2_hi, hQ_lo, hQ_hi]
  have hbe_lo : (2504 / 1000 : ℝ) < be := by
    have : be * (2 * (T * Q)) = (1 - 6 * T ^ 2) * (1 - T) := by
      have hne : 2 * T * Q ≠ 0 := by nlinarith only [hTlo, hQ_lo]
      have h1 : be * (2 * T * Q) = (1 - 6 * T ^ 2) * (1 - T) := by rw [← hbe_val]; exact div_mul_cancel₀ _ hne
      linarith only [h1]
    nlinarith only [this, hTlo, hThi, hT2_lo, hT2_hi, hTQ_lo, hTQ_hi]
  have hbe_hi : be < (2506 / 1000 : ℝ) := by
    have : be * (2 * (T * Q)) = (1 - 6 * T ^ 2) * (1 - T) := by
      have hne : 2 * T * Q ≠ 0 := by nlinarith only [hTlo, hQ_lo]
      have h1 : be * (2 * T * Q) = (1 - 6 * T ^ 2) * (1 - T) := by rw [← hbe_val]; exact div_mul_cancel₀ _ hne
      linarith only [h1]
    nlinarith only [this, hTlo, hThi, hT2_lo, hT2_hi, hTQ_lo, hTQ_hi]
  have hal2_lo : (1829 / 1000 : ℝ) ^ 2 < al ^ 2 := by nlinarith only [hal_lo]
  have hal2_hi : al ^ 2 < (1830 / 1000 : ℝ) ^ 2 := by nlinarith only [hal_lo, hal_hi]
  have hbe2_lo : (2504 / 1000 : ℝ) ^ 2 < be ^ 2 := by nlinarith only [hbe_lo]
  have hbe2_hi : be ^ 2 < (2506 / 1000 : ℝ) ^ 2 := by nlinarith only [hbe_lo, hbe_hi]
  have ha2X_lo : (1146 / 100 : ℝ) < al ^ 2 * X := by nlinarith only [hal2_lo, hX_lo]
  have ha2X_hi : al ^ 2 * X < (1160 / 100 : ℝ) := by nlinarith only [hal2_lo, hal2_hi, hX_lo, hX_hi]
  have hb2Y_lo : (183 / 1000 : ℝ) < be ^ 2 * Y := by nlinarith only [hbe2_lo, hY_lo]
  have hb2Y_hi : be ^ 2 * Y < (188 / 1000 : ℝ) := by nlinarith only [hbe2_lo, hbe2_hi, hY_lo, hY_hi]
  have hZ_lo : (2818 / 1000 : ℝ) < Z := by dsimp [Z]; linarith only [ha2X_lo, hb2Y_hi]
  have hZ_hi : Z < (2855 / 1000 : ℝ) := by dsimp [Z]; linarith only [ha2X_hi, hb2Y_lo]
  have hW_lo : (5821 / 1000 : ℝ) < W := by dsimp [W]; linarith only [ha2X_lo, hb2Y_lo]
  have hterm1 : Z * (9 - 3 * W + Z ^ 2) < -(8 / 10 : ℝ) := by
    have hq : 9 - 3 * W + Z ^ 2 < -(3 / 10 : ℝ) := by nlinarith only [hW_lo, hZ_lo, hZ_hi]
    nlinarith only [hZ_lo, hq]
  have hphiS : -(36 / 100 : ℝ) < phi s := by
    unfold phi
    have hs2 : s ^ 2 < (18413 / 10000 : ℝ) ^ 2 := by nlinarith only [hs_lo, hs_hi]
    nlinarith only [hs_lo, hs_hi, hs2]
  have hpFac_pos : 0 < 2 + 3 * p - p ^ 3 := by
    have : 2 + 3 * p - p ^ 3 = (2 - p) * (p + 1) ^ 2 := by ring
    rw [this]; nlinarith only [hplo, hphi]
  have hpFac_hi : 2 + 3 * p - p ^ 3 < (221 / 100 : ℝ) := by
    have : 2 + 3 * p - p ^ 3 = (2 - p) * (p + 1) ^ 2 := by ring
    rw [this]
    have hp1_sq : (p + 1) ^ 2 ≤ (26974 / 10000 : ℝ) ^ 2 := by nlinarith only [hplo, hphi]
    nlinarith only [hplo, hphi, hp1_sq]
  have hterm2 : -phi s * (2 + 3 * p - p ^ 3) < (8 / 10 : ℝ) := by
    nlinarith only [hphiS, hpFac_pos, hpFac_hi]
  linarith only [hC4, hterm1, hterm2]

private lemma appB_r2_C4_contra {T p X Y : ℝ}
    (hTlo : 29541 / 100000 ≤ T) (hThi : T ≤ 29543 / 100000)
    (hplo : 12520 / 10000 ≤ p) (hphi : p ≤ 12523 / 10000)
    (hDX : p2Eval appB_D1 T p * X = p2Eval appB_X1 T p)
    (hDY : p2Eval appB_D1 T p * Y = p2Eval appB_Y1 T p)
    (hC4 : let Q := 1 + 2 * T ^ 2
           let s := (2 - 4 * T ^ 2) / Q
           let al := p1Eval appB_al T / (2 * Q)
           let be := p1Eval appB_be T / (2 * T * Q)
           let Z := (al ^ 2 * X - be ^ 2 * Y) / 4
           let W := (al ^ 2 * X + be ^ 2 * Y) / 2
           0 < Z * (9 - 3 * W + Z ^ 2) - phi s * (2 + 3 * p - p ^ 3)) :
    False := by
  have hD1_lo := p2Eval_gt_of_bern2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    appB_r2_D1_lo (t := T) (x := p) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
  have hD1_hi := p2Eval_lt_of_bern2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    appB_r2_D1_hi (t := T) (x := p) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
  have hX1_lo := p2Eval_gt_of_bern2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    appB_r2_X1_lo (t := T) (x := p) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
  have hX1_hi := p2Eval_lt_of_bern2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    appB_r2_X1_hi (t := T) (x := p) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
  have hY1_lo := p2Eval_gt_of_bern2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    appB_r2_Y1_lo (t := T) (x := p) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
  have hY1_hi := p2Eval_lt_of_bern2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    appB_r2_Y1_hi (t := T) (x := p) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
  rw [← appB_D1_eq] at hD1_lo hD1_hi
  rw [← appB_X1_eq] at hX1_lo hX1_hi
  rw [← appB_Y1_eq] at hY1_lo hY1_hi
  norm_num at hD1_lo hD1_hi hX1_lo hX1_hi hY1_lo hY1_hi
  have hX_lo : (5714 : ℝ) / 3154 < X := by nlinarith only [hDX, hD1_lo, hD1_hi, hX1_lo]
  have hX_hi : X < (5729 : ℝ) / 3148 := by nlinarith only [hDX, hD1_lo, hD1_hi, hX1_hi]
  have hY_lo : (1304 : ℝ) / 3154 < Y := by nlinarith only [hDY, hD1_lo, hD1_hi, hY1_lo]
  have hY_hi : Y < (1306 : ℝ) / 3148 := by nlinarith only [hDY, hD1_lo, hD1_hi, hY1_hi]
  dsimp only at hC4
  set Q := 1 + 2 * T ^ 2
  set s := (2 - 4 * T ^ 2) / Q
  set al := p1Eval appB_al T / (2 * Q)
  set be := p1Eval appB_be T / (2 * T * Q)
  set Z := (al ^ 2 * X - be ^ 2 * Y) / 4
  set W := (al ^ 2 * X + be ^ 2 * Y) / 2
  have hQ_lo : (11745 / 10000 : ℝ) < Q := by dsimp [Q]; nlinarith only [hTlo, hThi]
  have hQ_hi : Q < (11746 / 10000 : ℝ) := by dsimp [Q]; nlinarith only [hTlo, hThi]
  have hs_lo : (14055 / 10000 : ℝ) < s := by
    have : s * Q = 2 - 4 * T ^ 2 := div_mul_cancel₀ _ (by linarith only [hQ_lo])
    nlinarith only [this, hTlo, hThi, hQ_lo, hQ_hi]
  have hs_hi : s < (14058 / 10000 : ℝ) := by
    have : s * Q = 2 - 4 * T ^ 2 := div_mul_cancel₀ _ (by linarith only [hQ_lo])
    nlinarith only [this, hTlo, hThi, hQ_lo, hQ_hi]
  have hal_val : p1Eval appB_al T = (3 - 2 * T ^ 2) * (1 + 2 * T) := by
    simp [appB_al, appB_sp1, p1Eval_mul, p1Eval_cons, p1Eval_nil]; ring
  have hbe_val : p1Eval appB_be T = (1 - 6 * T ^ 2) * (1 - T) := by
    simp [appB_be, appB_sm1, p1Eval_mul, p1Eval_cons, p1Eval_nil]; ring
  have hT2_lo : (29541 / 100000 : ℝ) ^ 2 ≤ T ^ 2 := by nlinarith only [hTlo, hThi]
  have hT2_hi : T ^ 2 ≤ (29543 / 100000 : ℝ) ^ 2 := by nlinarith only [hTlo, hThi]
  have hTQ_lo : (34695 / 100000 : ℝ) < T * Q := by nlinarith only [hTlo, hThi, hQ_lo, hQ_hi]
  have hTQ_hi : T * Q < (34702 / 100000 : ℝ) := by nlinarith only [hTlo, hThi, hQ_lo, hQ_hi]
  have hal_lo : (1913 / 1000 : ℝ) < al := by
    have : al * (2 * Q) = (3 - 2 * T ^ 2) * (1 + 2 * T) := by rw [← hal_val]; exact div_mul_cancel₀ _ (by linarith only [hQ_lo])
    nlinarith only [this, hTlo, hThi, hT2_lo, hT2_hi, hQ_lo, hQ_hi]
  have hal_hi : al < (1914 / 1000 : ℝ) := by
    have : al * (2 * Q) = (3 - 2 * T ^ 2) * (1 + 2 * T) := by rw [← hal_val]; exact div_mul_cancel₀ _ (by linarith only [hQ_lo])
    nlinarith only [this, hTlo, hThi, hT2_lo, hT2_hi, hQ_lo, hQ_hi]
  have hbe_lo : (483 / 1000 : ℝ) < be := by
    have : be * (2 * (T * Q)) = (1 - 6 * T ^ 2) * (1 - T) := by
      have hne : 2 * T * Q ≠ 0 := by nlinarith only [hTlo, hQ_lo]
      have h1 : be * (2 * T * Q) = (1 - 6 * T ^ 2) * (1 - T) := by rw [← hbe_val]; exact div_mul_cancel₀ _ hne
      linarith only [h1]
    nlinarith only [this, hTlo, hThi, hT2_lo, hT2_hi, hTQ_lo, hTQ_hi]
  have hbe_hi : be < (484 / 1000 : ℝ) := by
    have : be * (2 * (T * Q)) = (1 - 6 * T ^ 2) * (1 - T) := by
      have hne : 2 * T * Q ≠ 0 := by nlinarith only [hTlo, hQ_lo]
      have h1 : be * (2 * T * Q) = (1 - 6 * T ^ 2) * (1 - T) := by rw [← hbe_val]; exact div_mul_cancel₀ _ hne
      linarith only [h1]
    nlinarith only [this, hTlo, hThi, hT2_lo, hT2_hi, hTQ_lo, hTQ_hi]
  have hal2_lo : (1913 / 1000 : ℝ) ^ 2 < al ^ 2 := by nlinarith only [hal_lo]
  have hal2_hi : al ^ 2 < (1914 / 1000 : ℝ) ^ 2 := by nlinarith only [hal_lo, hal_hi]
  have hbe2_lo : (483 / 1000 : ℝ) ^ 2 < be ^ 2 := by nlinarith only [hbe_lo]
  have hbe2_hi : be ^ 2 < (484 / 1000 : ℝ) ^ 2 := by nlinarith only [hbe_lo, hbe_hi]
  have ha2X_lo : (6629 / 1000 : ℝ) < al ^ 2 * X := by nlinarith only [hal2_lo, hX_lo]
  have ha2X_hi : al ^ 2 * X < (667 / 100 : ℝ) := by nlinarith only [hal2_lo, hal2_hi, hX_lo, hX_hi]
  have hb2Y_lo : (96 / 1000 : ℝ) < be ^ 2 * Y := by nlinarith only [hbe2_lo, hY_lo]
  have hb2Y_hi : be ^ 2 * Y < (98 / 1000 : ℝ) := by nlinarith only [hbe2_lo, hbe2_hi, hY_lo, hY_hi]
  have hZ_lo : (163 / 100 : ℝ) < Z := by dsimp [Z]; linarith only [ha2X_lo, hb2Y_hi]
  have hZ_hi : Z < (1644 / 1000 : ℝ) := by dsimp [Z]; linarith only [ha2X_hi, hb2Y_lo]
  have hW_lo : (3362 / 1000 : ℝ) < W := by dsimp [W]; linarith only [ha2X_lo, hb2Y_lo]
  have hterm1 : Z * (9 - 3 * W + Z ^ 2) < (266 / 100 : ℝ) := by
    have hq : 9 - 3 * W + Z ^ 2 < (1617 / 1000 : ℝ) := by nlinarith only [hW_lo, hZ_lo, hZ_hi]
    nlinarith only [hZ_lo, hZ_hi, hq]
  have hphiS : (71 / 100 : ℝ) < phi s := by
    unfold phi
    have hs2 : s ^ 2 < (14058 / 10000 : ℝ) ^ 2 := by nlinarith only [hs_lo, hs_hi]
    nlinarith only [hs_lo, hs_hi, hs2]
  have hpFac_lo : (379 / 100 : ℝ) < 2 + 3 * p - p ^ 3 := by
    have : 2 + 3 * p - p ^ 3 = (2 - p) * (p + 1) ^ 2 := by ring
    rw [this]
    have hp1_sq : (2252 / 1000 : ℝ) ^ 2 ≤ (p + 1) ^ 2 := by nlinarith only [hplo, hphi]
    nlinarith only [hplo, hphi, hp1_sq]
  have hterm2 : (268 / 100 : ℝ) < phi s * (2 + 3 * p - p ^ 3) := by
    nlinarith only [hphiS, hpFac_lo]
  linarith only [hC4, hterm1, hterm2]

private lemma appB_no_solution (T p X Y : ℝ)
    (hT0 : 0 < T) (hT_hi : T ^ 2 < 1 / 6)
    (hp1 : 1 < p) (hp2 : p < 2)
    (hL0 : p2Eval appB_A0 T p * X + p2Eval appB_B0 T p * Y + p2Eval appB_C0 T p = 0)
    (hL1 : p2Eval appB_A1 T p * X + p2Eval appB_B1 T p * Y + p2Eval appB_C1 T p = 0)
    (hL2 : p2Eval appB_A2 T p * X + p2Eval appB_B2 T p * Y + p2Eval appB_C2 T p = 0)
    (hU : (p + 2) * (32 * T ^ 2 * (1 + 2 * T ^ 2) ^ 2 * (p - 1) ^ 2 +
            2 * (p1Eval appB_albe T) ^ 2 * X * Y +
            (4 * T * (1 + 2 * T ^ 2) * (p + 1) - T * p1Eval appB_al T * X - p1Eval appB_be T * Y) ^ 2) -
          128 * T ^ 2 * (1 + 2 * T ^ 2) ^ 2 = 0)
    (hC4 : let Q := 1 + 2 * T ^ 2
           let s := (2 - 4 * T ^ 2) / Q
           let al := p1Eval appB_al T / (2 * Q)
           let be := p1Eval appB_be T / (2 * T * Q)
           let Z := (al ^ 2 * X - be ^ 2 * Y) / 4
           let W := (al ^ 2 * X + be ^ 2 * Y) / 2
           0 < Z * (9 - 3 * W + Z ^ 2) - phi s * (2 + 3 * p - p ^ 3)) :
    False := by
  have hT_ub : T ≤ 409 / 1000 := by nlinarith
  have hDX1 : p2Eval appB_D1 T p * X = p2Eval appB_X1 T p := by
    simp only [appB_D1, appB_X1, p2Eval_trim, p2Eval_sub, p2Eval_mul]
    linear_combination p2Eval appB_B1 T p * hL0 - p2Eval appB_B0 T p * hL1
  have hDY1 : p2Eval appB_D1 T p * Y = p2Eval appB_Y1 T p := by
    simp only [appB_D1, appB_Y1, p2Eval_trim, p2Eval_sub, p2Eval_mul]
    linear_combination -(p2Eval appB_A1 T p) * hL0 + p2Eval appB_A0 T p * hL1
  have hDX2 : p2Eval appB_D2 T p * X = p2Eval appB_X2 T p := by
    simp only [appB_D2, appB_X2, p2Eval_trim, p2Eval_sub, p2Eval_mul]
    linear_combination p2Eval appB_B2 T p * hL0 - p2Eval appB_B0 T p * hL2
  have hDY2 : p2Eval appB_D2 T p * Y = p2Eval appB_Y2 T p := by
    simp only [appB_D2, appB_Y2, p2Eval_trim, p2Eval_sub, p2Eval_mul]
    linear_combination -(p2Eval appB_A2 T p) * hL0 + p2Eval appB_A0 T p * hL2
  have hFi : p2Eval appB_Fi T p = 0 := by
    simp only [appB_Fi, p2Eval_trim, p2Eval_add, p2Eval_mul]
    linear_combination p2Eval appB_D1 T p * hL2 - p2Eval appB_A2 T p * hDX1 - p2Eval appB_B2 T p * hDY1
  have hmakeG : ∀ (Dj Xj Yj : Poly2),
      p2Eval Dj T p * X = p2Eval Xj T p → p2Eval Dj T p * Y = p2Eval Yj T p →
      p2Eval (appB_makeG Dj Xj Yj) T p = 0 := by
    intro Dj Xj Yj hX hY
    unfold appB_makeG
    simp only [p2Eval_trim, p2Eval_sub, p2Eval_add, p2Eval_mul, p2Eval_scale1,
      appB_T, appB_T2, appB_Q, appB_p1, appB_p2, appB_pm1,
      p1Eval_scale, p1Eval_mul, p1Eval_cons, p1Eval_nil, p2Eval_cons, p2Eval_nil]
    push_cast
    set D := p2Eval Dj T p; set Xv := p2Eval Xj T p; set Yv := p2Eval Yj T p
    rw [← hX, ← hY]
    linear_combination D ^ 2 * hU
  have hG1i : p2Eval appB_G1i T p = 0 := hmakeG appB_D1 appB_X1 appB_Y1 hDX1 hDY1
  have hG2i : p2Eval appB_G2i T p = 0 := hmakeG appB_D2 appB_X2 appB_Y2 hDX2 hDY2
  have hQ_pos : 0 < 1 + 2 * T ^ 2 := by positivity
  have h2T2_3 : 2 * T ^ 2 - 3 ≠ 0 := by linarith
  have h6T2_1 : 6 * T ^ 2 - 1 ≠ 0 := by linarith
  have hfacF_ne : p1Eval appB_facF T ≠ 0 := by
    simp only [appB_facF, appB_T, p1Eval_scale, p1Eval_mul, p1Eval_pow, p1Eval_cons, p1Eval_nil]
    push_cast
    simp only [mul_zero, add_zero, zero_add, mul_one]
    have h1 : (8 : ℝ) ≠ 0 := by norm_num
    have h2 : T ^ 4 ≠ 0 := pow_ne_zero 4 hT0.ne'
    have h3 : -3 + T * (T * 2) ≠ 0 := by nlinarith only [hT_hi]
    have h4 : -1 + T * (T * 6) ≠ 0 := by nlinarith only [hT_hi]
    exact mul_ne_zero h1 (mul_ne_zero h2 (mul_ne_zero h3 h4))
  have hfacG1_ne : p1Eval appB_facG1 T ≠ 0 := by
    simp only [appB_facG1, appB_T, p1Eval_scale, p1Eval_mul, p1Eval_pow, p1Eval_cons, p1Eval_nil]
    push_cast
    simp only [mul_zero, add_zero, zero_add, mul_one]
    have h1 : (16 : ℝ) ≠ 0 := by norm_num
    have h2 : T ^ 6 ≠ 0 := pow_ne_zero 6 hT0.ne'
    have h3 : (-3 + T * (T * 2)) ^ 2 ≠ 0 := pow_ne_zero 2 (by nlinarith only [hT_hi])
    exact mul_ne_zero h1 (mul_ne_zero h2 h3)
  have hfacG2_ne : p1Eval appB_facG2 T ≠ 0 := by
    simp only [appB_facG2, appB_T, p1Eval_scale, p1Eval_mul, p1Eval_pow, p1Eval_cons, p1Eval_nil]
    push_cast
    simp only [mul_zero, add_zero, zero_add, mul_one]
    have h1 : (16 : ℝ) ≠ 0 := by norm_num
    have h2 : T ^ 6 ≠ 0 := pow_ne_zero 6 hT0.ne'
    have h3 : (-1 + T * (T * 6)) ^ 2 ≠ 0 := pow_ne_zero 2 (by nlinarith only [hT_hi])
    exact mul_ne_zero h1 (mul_ne_zero h2 h3)
  have hfacH_ne : p1Eval appB_facH T ≠ 0 := by
    simp only [appB_facH, appB_Q, p1Eval_scale, p1Eval_mul, p1Eval_pow, p1Eval_cons, p1Eval_nil]
    push_cast
    simp only [mul_zero, add_zero, zero_add]
    have h1 : (16 : ℝ) ≠ 0 := by norm_num
    have h2 : (1 + T * (T * 2)) ^ 24 ≠ 0 := pow_ne_zero 24 (by nlinarith only [hT0])
    have h3 : (-3 + T * (T * 2)) ^ 2 ≠ 0 := pow_ne_zero 2 (by nlinarith only [hT_hi])
    have h4 : (-1 + T * (T * 6)) ^ 2 ≠ 0 := pow_ne_zero 2 (by nlinarith only [hT_hi])
    exact mul_ne_zero h1 (mul_ne_zero h2 (mul_ne_zero h3 h4))
  have hFt : p2Eval appB_Ft T p = 0 := by
    have h := congrArg (fun q => p2Eval q T p) appB_Fi_factor
    rw [p2Eval_trim, p2Eval_trim, p2Eval_scale1, hFi] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hfacF_ne
  have hG1t : p2Eval appB_G1t T p = 0 := by
    have h := congrArg (fun q => p2Eval q T p) appB_G1i_factor
    rw [p2Eval_trim, p2Eval_trim, p2Eval_scale1, hG1i] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hfacG1_ne
  have hG2t : p2Eval appB_G2t T p = 0 := by
    have h := congrArg (fun q => p2Eval q T p) appB_G2i_factor
    rw [p2Eval_trim, p2Eval_trim, p2Eval_scale1, hG2i] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hfacG2_ne
  have hH1raw : p2Eval appB_H1raw T p = 0 := by
    unfold appB_H1raw bpPseudoRem5
    exact p2Eval_bpPseudoRemStep_zero (p2Eval_bpPseudoRemStep_zero (p2Eval_bpPseudoRemStep_zero
      (p2Eval_bpPseudoRemStep_zero (p2Eval_bpPseudoRemStep_zero hG1t hFt) hFt) hFt) hFt) hFt
  have hH1 : p2Eval appB_H1 T p = 0 := by
    have h := congrArg (fun q => p2Eval q T p) appB_H1_factor
    rw [p2Eval_trim, p2Eval_trim, p2Eval_scale1, hH1raw] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hfacH_ne
  have hR1 : p2Eval appB_R1B T (T ^ 32) = 0 :=
    res32B_eval_zero_of_common_root appB_Ft appB_H1 appB_Ft_len appB_H1_len hFt hH1
  rw [appB_R1_eval_factored, ← appB_R1_pre_eq] at hR1
  have hcases : p1Eval appB_Q2 T = 0 ∨ p1Eval appB_PP T = 0 ∨ p1Eval appB_EE T = 0 := by
    rcases mul_eq_zero.mp hR1 with hpre | hrest
    · left
      unfold appB_R1_pre at hpre
      simp only [p1Eval_trim, p1Eval_scale, p1Eval_mul, p1Eval_pow] at hpre
      push_cast at hpre
      have h1 : (128 : ℝ) ≠ 0 := by norm_num
      have h2 : p1Eval [-1, 1] T ^ 8 ≠ 0 := pow_ne_zero 8 (by simp [p1Eval_cons, p1Eval_nil]; linarith only [hT_ub])
      have h3 : p1Eval [1, 2] T ^ 12 ≠ 0 := pow_ne_zero 12 (by simp [p1Eval_cons, p1Eval_nil]; linarith only [hT0])
      have h4 : p1Eval [1, 0, 2] T ^ 12 ≠ 0 := pow_ne_zero 12 (by simp [p1Eval_cons, p1Eval_nil]; nlinarith only [hT0])
      have h5 : p1Eval [-3, 0, 2] T ^ 2 ≠ 0 := pow_ne_zero 2 (by simp [p1Eval_cons, p1Eval_nil]; nlinarith only [hT_hi])
      have h6 : p1Eval [-1, 0, 6] T ^ 2 ≠ 0 := pow_ne_zero 2 (by simp [p1Eval_cons, p1Eval_nil]; nlinarith only [hT_hi])
      have h7 : p1Eval [-3, -4, 6] T ^ 10 ≠ 0 := pow_ne_zero 10 (by simp [p1Eval_cons, p1Eval_nil]; nlinarith only [hT0, hT_hi])
      have hq4 : p1Eval [-1, 8, 2] T ^ 4 = 0 := by
        have := (mul_eq_zero.mp hpre).resolve_left h1
        have := (mul_eq_zero.mp this).resolve_left h2
        have := (mul_eq_zero.mp this).resolve_left h3
        have := (mul_eq_zero.mp this).resolve_left h4
        have := (mul_eq_zero.mp this).resolve_left h5
        have := (mul_eq_zero.mp this).resolve_left h6
        exact (mul_eq_zero.mp this).resolve_left h7
      exact eq_zero_of_pow_eq_zero hq4
    · rcases mul_eq_zero.mp hrest with hPP | hEE2
      · exact Or.inr (Or.inl hPP)
      · exact Or.inr (Or.inr (mul_self_eq_zero.mp hEE2))
  rcases hcases with hQ2 | hPP | hEE
  · exact appB_Q2_contra hp1 hp2 hQ2 hFt hG1t
  · have hnotL : ¬ T ≤ 143759 / 1000000 := fun h => by
      have hneg := p1Eval_neg_of_bern1 (by norm_num) (by norm_num) appB_PP_neg_left (x := T) (by norm_num; linarith only [hT0]) (by simpa using h)
      linarith only [hPP, hneg]
    have hnotM : ¬ (143760 / 1000000 ≤ T ∧ T ≤ 295410 / 1000000) := fun ⟨h1, h2⟩ => by
      have hpos := p1Eval_pos_of_bern1 (by norm_num) (by norm_num) appB_PP_pos_mid (x := T) (by simpa using h1) (by simpa using h2)
      linarith only [hPP, hpos]
    have hnotR : ¬ (29543 / 100000 ≤ T) := fun h => by
      have hneg := p1Eval_neg_of_bern1 (by norm_num) (by norm_num) appB_PP_neg_right (x := T) (by simpa using h) (by norm_num; linarith only [hT_ub])
      linarith only [hPP, hneg]
    by_cases hT1 : T ≤ 143760 / 1000000
    · have hTlo : 143759 / 1000000 ≤ T := by linarith only [hnotL]
      by_cases hp_a : p ≤ 1036 / 1000
      · have hv := p2Eval_pos_of_bern2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) appB_r1_p1
          (t := T) (x := p) (by norm_num; linarith only [hTlo]) (by norm_num; linarith only [hT1]) (by norm_num; linarith only [hp1]) (by norm_num; linarith only [hp_a])
        linarith only [hFt, hv]
      · by_cases hp_b : p ≤ 1042 / 1000
        · have hv := p2Eval_neg_of_bern2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) appB_r1_p2
            (t := T) (x := p) (by norm_num; linarith only [hTlo]) (by norm_num; linarith only [hT1]) (by norm_num; linarith only [hp_a]) (by norm_num; linarith only [hp_b])
          linarith only [hG1t, hv]
        · by_cases hp_c : p ≤ 1400 / 1000
          · have hv := p2Eval_neg_of_bern2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) appB_r1_p3
              (t := T) (x := p) (by norm_num; linarith only [hTlo]) (by norm_num; linarith only [hT1]) (by norm_num; linarith only [hp_b]) (by norm_num; linarith only [hp_c])
            linarith only [hFt, hv]
          · by_cases hp_d : p ≤ 16967 / 10000
            · have hv := p2Eval_neg_of_bern2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) appB_r1_p4
                (t := T) (x := p) (by norm_num; linarith only [hTlo]) (by norm_num; linarith only [hT1]) (by norm_num; linarith only [hp_c]) (by norm_num; linarith only [hp_d])
              linarith only [hFt, hv]
            · by_cases hp_e : p ≤ 16974 / 10000
              · exact appB_r1_C4_contra hTlo hT1 (by linarith only [hp_d]) hp_e hDX1 hDY1 hC4
              · have hv := p2Eval_pos_of_bern2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) appB_r1_p6
                  (t := T) (x := p) (by norm_num; linarith only [hTlo]) (by norm_num; linarith only [hT1]) (by norm_num; linarith only [hp_e]) (by norm_num; linarith only [hp2])
                linarith only [hFt, hv]
    · have hTlo : 29541 / 100000 ≤ T := by
        by_contra hlt; exact hnotM ⟨by linarith only [hT1], by linarith only [hlt]⟩
      have hThi : T ≤ 29543 / 100000 := by
        by_contra hgt; exact hnotR (by linarith only [hgt])
      by_cases hp_a : p ≤ 12520 / 10000
      · have hv := p2Eval_pos_of_bern2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) appB_r2_p1
          (t := T) (x := p) (by norm_num; linarith only [hTlo]) (by norm_num; linarith only [hThi]) (by norm_num; linarith only [hp1]) (by norm_num; linarith only [hp_a])
        linarith only [hFt, hv]
      · by_cases hp_b : p ≤ 12523 / 10000
        · exact appB_r2_C4_contra hTlo hThi (by linarith only [hp_a]) hp_b hDX1 hDY1 hC4
        · have hv := p2Eval_neg_of_bern2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) appB_r2_p3
            (t := T) (x := p) (by norm_num; linarith only [hTlo]) (by norm_num; linarith only [hThi]) (by norm_num; linarith only [hp_b]) (by norm_num; linarith only [hp2])
          linarith only [hFt, hv]
  · exact appB_EE_contra hT0 hT_ub hp1 hp2 hEE hFt hG2t

-- ### Section 6: Single Reflection (`Theorem 11.2`), Relabeling, Conjugacy Classification, and Main Theorem

private lemma single_reflection_eq_scales (K : FaceMatrix) (hs : Kᵀ = K)
    (hd : ∀ i, K i i = 1) (ho : ∀ i j, i ≠ j → 1 < K i j ∧ K i j < 2)
    (d : Fin 4 → ℝ) (hd_pos : ∀ i, 0 < d i)
    (hreg : normalGram K = K * ((4 : ℝ) • diagonal (fun i => d i ^ 2) - vecMulVec d d) * K)
    (hq_eq : K 1 2 = K 0 2) (hr_eq : K 1 3 = K 0 3)
    (hd01 : d 1 = d 0) (hd23 : d 2 = d 3) :
    K 0 2 = K 0 3 := by
  have hsym : ∀ i j, K i j = K j i := fun i j => by
    have := congrFun (congrFun hs j) i
    simpa [Matrix.transpose_apply] using this
  let q := K 0 2; let r := K 0 3; let s := K 2 3
  let a := d 0; let b := d 2
  have ha0 : 0 < a := hd_pos 0
  have hs1 : 1 < s := (ho 2 3 (by decide)).1
  have hs2 : s < 2 := (ho 2 3 (by decide)).2
  have hM : ∀ i j : Fin 4,
      normalGram K i j =
        4 * (K i 0 * a ^ 2 * K 0 j + K i 1 * a ^ 2 * K 1 j + K i 2 * b ^ 2 * K 2 j + K i 3 * b ^ 2 * K 3 j) -
        (K i 0 * a + K i 1 * a + K i 2 * b + K i 3 * b) *
        (a * K 0 j + a * K 1 j + b * K 2 j + b * K 3 j) := by
    intro i j
    have hij := congrFun (congrFun hreg i) j
    rw [hij]
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.diagonal_apply, Matrix.vecMulVec_apply, Fin.sum_univ_four, hd01, ← hd23,
      Fin.isValue, Fin.reduceEq, ↓reduceIte]
    dsimp only [a, b]
    ring
  have h22 := hM 2 2
  have h33 := hM 3 3
  have h23 := hM 2 3
  simp only [normalGram_apply, hd 2, hd 3, phi_one,
    hsym 2 0, hsym 2 1, hsym 3 0, hsym 3 1, hsym 3 2, hq_eq, hr_eq] at h22 h33 h23
  change 1 = _ at h22
  change 1 = _ at h33
  change phi s = _ at h23
  let y2 := 2 * b ^ 2 * (1 - s) ^ 2
  let z2 := 2 * a * q - b * (1 + s)
  let z3 := 2 * a * r - b * (1 + s)
  have hz2 : y2 + z2 ^ 2 = 1 := by dsimp [y2, z2, q, s]; linarith only [h22]
  have hz3 : y2 + z3 ^ 2 = 1 := by dsimp [y2, z3, r, s]; linarith only [h33]
  have hz23 : -y2 + z2 * z3 = phi s := by dsimp [y2, z2, z3, q, r, s]; linarith only [h23]
  have hsq : z2 ^ 2 = z3 ^ 2 := by linarith only [hz2, hz3]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with heq | hneg
  · have : 2 * a * (q - r) = 0 := by dsimp [z2, z3] at heq; linarith only [heq]
    have hqr := (mul_eq_zero.mp this).resolve_left (by linarith only [ha0])
    exact sub_eq_zero.mp hqr
  · have h1s : 1 + phi s = 0 := by
      have : z2 * z3 = -(z2 ^ 2) := by rw [hneg]; ring
      linarith only [hz2, hz23, this]
    have hpos : 0 < 1 + phi s := by
      rw [one_add_phi]
      have h2s : 0 < 2 - s := by linarith only [hs2]
      have hs1' : 0 < s + 1 := by linarith only [hs1]
      positivity
    linarith only [h1s, hpos]

private lemma appB_L1_id (T p R U a r2 : ℝ) (hr2 : r2 ^ 2 = 2) (ha2 : a ^ 2 = (p + 2) / 8)
    (hT0 : T ≠ 0) (hR0 : R ≠ 0) (_hQ : 1 + 2 * T ^ 2 ≠ 0) :
    let Q := 1 + 2 * T ^ 2
    let s := (2 - 4 * T ^ 2) / Q
    let al := p1Eval appB_al T / (2 * Q)
    let be := p1Eval appB_be T / (2 * T * Q)
    let b := a * (R + U) / 2
    let c := a * (R - U) / 2
    let q := (al * R + be * U) / 2
    let r := (al * R - be * U) / 2
    let n0y := r2 * (b * q - c * r)
    let n0z := a * (1 + p) - b * q - c * r
    let n2y := r2 * (b - c * s)
    let n2z := 2 * a * q - b - c * s
    let n3y := r2 * (b * s - c)
    let n3z := 2 * a * r - b * s - c
    p2Eval appB_A1 T p * R ^ 2 + p2Eval appB_B1 T p * U ^ 2 + p2Eval appB_C1 T p =
      (64 * T ^ 2 * Q ^ 3 / R) * (n0y * (n2y + n3y) + n0z * (n2z + n3z) - (phi q + phi r)) := by
  dsimp only
  simp only [appB_A1, appB_B1, appB_C1, appB_T, appB_T2, appB_Q, appB_sp1, appB_sm1,
    appB_al, appB_be, appB_ga, appB_albe, appB_p1, appB_p2, phi,
    p2Eval_add, p2Eval_sub, p2Eval_mul, p2Eval_scale1, p2Eval_cons, p2Eval_nil,
    p1Eval_add, p1Eval_sub, p1Eval_scale, p1Eval_mul, p1Eval_cons, p1Eval_nil]
  push_cast
  field_simp [hT0, hR0]
  ring_nf
  rw [hr2, ha2]
  ring

private lemma appB_L2_id (T p R U a r2 : ℝ) (hr2 : r2 ^ 2 = 2) (ha2 : a ^ 2 = (p + 2) / 8)
    (hT0 : T ≠ 0) (hU0 : U ≠ 0) (_hQ : 1 + 2 * T ^ 2 ≠ 0) :
    let Q := 1 + 2 * T ^ 2
    let s := (2 - 4 * T ^ 2) / Q
    let al := p1Eval appB_al T / (2 * Q)
    let be := p1Eval appB_be T / (2 * T * Q)
    let b := a * (R + U) / 2
    let c := a * (R - U) / 2
    let q := (al * R + be * U) / 2
    let r := (al * R - be * U) / 2
    let n0y := r2 * (b * q - c * r)
    let n0z := a * (1 + p) - b * q - c * r
    let n2y := r2 * (b - c * s)
    let n2z := 2 * a * q - b - c * s
    let n3y := r2 * (b * s - c)
    let n3z := 2 * a * r - b * s - c
    p2Eval appB_A2 T p * R ^ 2 + p2Eval appB_B2 T p * U ^ 2 + p2Eval appB_C2 T p =
      (64 * T ^ 3 * Q ^ 3 / U) * (n0y * (n2y - n3y) + n0z * (n2z - n3z) - (phi q - phi r)) := by
  dsimp only
  simp only [appB_A2, appB_B2, appB_C2, appB_T, appB_T2, appB_Q, appB_sp1, appB_sm1,
    appB_al, appB_be, appB_de, appB_albe, appB_p1, appB_p2, phi,
    p2Eval_add, p2Eval_sub, p2Eval_mul, p2Eval_scale1, p2Eval_cons, p2Eval_nil,
    p1Eval_add, p1Eval_sub, p1Eval_scale, p1Eval_mul, p1Eval_cons, p1Eval_nil]
  push_cast
  field_simp [hT0, hU0]
  ring_nf
  rw [hr2, ha2]
  ring

private lemma appB_U_id (T p R U a r2 : ℝ) (hr2 : r2 ^ 2 = 2) (ha2 : a ^ 2 = (p + 2) / 8)
    (hT0 : T ≠ 0) (hQ : 1 + 2 * T ^ 2 ≠ 0) :
    let Q := 1 + 2 * T ^ 2
    let al := p1Eval appB_al T / (2 * Q)
    let be := p1Eval appB_be T / (2 * T * Q)
    let b := a * (R + U) / 2
    let c := a * (R - U) / 2
    let q := (al * R + be * U) / 2
    let r := (al * R - be * U) / 2
    let n0x := r2 * a * (1 - p)
    let n0y := r2 * (b * q - c * r)
    let n0z := a * (1 + p) - b * q - c * r
    (p + 2) * (32 * T ^ 2 * Q ^ 2 * (p - 1) ^ 2 +
        2 * (p1Eval appB_albe T) ^ 2 * R ^ 2 * U ^ 2 +
        (4 * T * Q * (p + 1) - T * p1Eval appB_al T * R ^ 2 - p1Eval appB_be T * U ^ 2) ^ 2) -
      128 * T ^ 2 * Q ^ 2 =
      128 * T ^ 2 * Q ^ 2 * (n0x ^ 2 + n0y ^ 2 + n0z ^ 2 - 1) := by
  dsimp only
  simp only [appB_albe, appB_T, appB_al, appB_be, appB_sp1, appB_sm1,
    p1Eval_add, p1Eval_mul, p1Eval_cons, p1Eval_nil]
  push_cast
  field_simp [hQ, hT0]
  ring_nf
  rw [hr2, ha2]
  ring

private lemma appB_L0_id (T p X Y s : ℝ) (hs_eq : s = (2 - 4 * T ^ 2) / (1 + 2 * T ^ 2))
    (hT0 : T ≠ 0) (hQ : 1 + 2 * T ^ 2 ≠ 0)
    (hL0 : (p + 2) * (X / (s + 2) + Y / (2 - s)) = 4) :
    p2Eval appB_A0 T p * X + p2Eval appB_B0 T p * Y + p2Eval appB_C0 T p = 0 := by
  have hs2_eq : s + 2 = 4 / (1 + 2 * T ^ 2) := by rw [hs_eq]; field_simp [hQ]; ring
  have h2ms_eq : 2 - s = 8 * T ^ 2 / (1 + 2 * T ^ 2) := by rw [hs_eq]; field_simp [hQ]; ring
  rw [hs2_eq, h2ms_eq] at hL0
  field_simp [hQ, hT0] at hL0
  simp only [appB_A0, appB_B0, appB_C0, appB_Q, appB_p2,
    p2Eval_scale1, p2Eval_cons, p2Eval_nil, p1Eval_mul, p1Eval_cons, p1Eval_nil]
  push_cast
  linear_combination hL0 / 4

private lemma appB_T_pos_id (p q r s R U T al be S0 S2 S3 : ℝ)
    (hs1 : s + 1 ≠ 0) (hsm1 : s - 1 ≠ 0) (hs2 : s + 2 ≠ 0) (h2ms : 2 - s ≠ 0)
    (hp2 : p + 2 ≠ 0) (hT : T ≠ 0) (hXY : R ^ 2 - U ^ 2 ≠ 0)
    (hk0 : (1 + p) * S0 + q * S2 + r * S3 = 1)
    (hS_sum : (s + 1) * (S2 + S3) = 4 * R / (R ^ 2 - U ^ 2) - 2 * (q + r) * S0)
    (hS_dif : (s - 1) * (S2 - S3) = 4 * U / (R ^ 2 - U ^ 2) + 2 * (q - r) * S0)
    (hqr_sum : q + r = al * R) (hqr_dif : q - r = be * U)
    (hal : al = (s + 1) * (1 + 2 * T) / 2) (hbe : be = (s - 1) * (T⁻¹ - 1) / 2)
    (hT2 : 2 * T ^ 2 * (s + 2) = 2 - s)
    (hL0 : (p + 2) * (R ^ 2 / (s + 2) + U ^ 2 / (2 - s)) = 4) :
    (p + 1 - (q + r) ^ 2 / (s + 1) + (q - r) ^ 2 / (s - 1)) * S0 * (R ^ 2 - U ^ 2) =
      -8 * T * (s + 2) / (p + 2) := by
  have hD_S0 : (p + 1 - (q + r) ^ 2 / (s + 1) + (q - r) ^ 2 / (s - 1)) * S0 * (R ^ 2 - U ^ 2) =
      (R ^ 2 - U ^ 2) - 2 * (q + r) * R / (s + 1) - 2 * (q - r) * U / (s - 1) := by
    have h1 : (s + 1) * (S2 + S3) * (R ^ 2 - U ^ 2) = 4 * R - 2 * (q + r) * S0 * (R ^ 2 - U ^ 2) := by
      field_simp [hXY] at hS_sum; linarith only [hS_sum]
    have h2 : (s - 1) * (S2 - S3) * (R ^ 2 - U ^ 2) = 4 * U + 2 * (q - r) * S0 * (R ^ 2 - U ^ 2) := by
      field_simp [hXY] at hS_dif; linarith only [hS_dif]
    field_simp [hs1, hsm1]
    linear_combination (s + 1) * (s - 1) * (R ^ 2 - U ^ 2) * hk0 -
      (q + r) * (s - 1) / 2 * h1 - (q - r) * (s + 1) / 2 * h2
  rw [hD_S0, hqr_sum, hqr_dif, hal, hbe]
  have hXY_L0 : 2 * T * R ^ 2 + T⁻¹ * U ^ 2 = 8 * T * (s + 2) / (p + 2) := by
    rw [← hT2] at hL0
    have h2T2s : 2 * T ^ 2 * (s + 2) ≠ 0 := by rw [hT2]; exact h2ms
    field_simp [hT, hs2, hp2, h2T2s] at hL0 ⊢
    linear_combination hL0
  have hsimp : R ^ 2 - U ^ 2 - 2 * ((s + 1) * (1 + 2 * T) / 2 * R) * R / (s + 1) -
      2 * ((s - 1) * (T⁻¹ - 1) / 2 * U) * U / (s - 1) = -(2 * T * R ^ 2 + T⁻¹ * U ^ 2) := by
    field_simp [hs1, hsm1, hT]
    ring
  rw [hsimp, hXY_L0]
  ring

private lemma appB_Dstar_neg (K : FaceMatrix) (hs : Kᵀ = K)
    (hd : ∀ i, K i i = 1) (ho : ∀ i j, i ≠ j → 1 < K i j ∧ K i j < 2)
    (hp : (normalGram K).PosSemidef) (hr : (normalGram K).rank = 3)
    (S : Fin 4 → ℝ) (hS : ∀ i, 0 < S i) (hker : (normalGram K).mulVec S = 0)
    (hq_eq : K 1 2 = K 0 2) (hr_eq : K 1 3 = K 0 3) :
    K 0 1 + 1 - (K 0 2 + K 0 3) ^ 2 / (K 2 3 + 1) + (K 0 2 - K 0 3) ^ 2 / (K 2 3 - 1) < 0 := by
  have hsym : ∀ i j, K i j = K j i := fun i j => by
    have := congrFun (congrFun hs j) i
    simpa [Matrix.transpose_apply] using this
  have hs1 : 1 < K 2 3 := (ho 2 3 (by decide)).1
  let z : Fin 4 → ℝ := ![1, 1, -1 + (K 0 2 - K 0 3) / (K 2 3 - 1), -1 - (K 0 2 - K 0 3) / (K 2 3 - 1)]
  have hz_ne : z ≠ 0 := by
    intro hz; have := congrFun hz 0; simp [z] at this
  have hz_sum : ∑ i : Fin 4, z i = 0 := by simp [z, Fin.sum_univ_four]
  have hneg := K_neg_def_on_perp K hd ho hp hr S hS hker z hz_ne hz_sum
  have hval : z ⬝ᵥ K.mulVec z =
      2 * (K 0 1 + 1 - (K 0 2 + K 0 3) ^ 2 / (K 2 3 + 1) + (K 0 2 - K 0 3) ^ 2 / (K 2 3 - 1)) +
      2 * (1 + K 2 3) * ((K 0 2 + K 0 3) / (1 + K 2 3) - 1) ^ 2 := by
    simp only [z, dotProduct, Matrix.mulVec, Fin.sum_univ_four, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, hd 0, hd 1, hd 2, hd 3,
      hsym 1 0, hsym 2 0, hsym 3 0, hsym 2 1, hsym 3 1, hsym 3 2, hq_eq, hr_eq]
    have h1 : K 2 3 + 1 ≠ 0 := by linarith only [hs1]
    have h2 : K 2 3 - 1 ≠ 0 := by linarith only [hs1]
    have h3 : 1 + K 2 3 ≠ 0 := by linarith only [hs1]
    field_simp [h1, h2, h3]
    ring
  rw [hval] at hneg
  have hsq : 0 ≤ 2 * (1 + K 2 3) * ((K 0 2 + K 0 3) / (1 + K 2 3) - 1) ^ 2 := by
    have : 0 < 1 + K 2 3 := by linarith only [hs1]
    positivity
  linarith only [hneg, hsq]

private lemma appB_C4_pos (K : FaceMatrix) (hs : Kᵀ = K)
    (hd : ∀ i, K i i = 1) (ho : ∀ i j, i ≠ j → 1 < K i j ∧ K i j < 2)
    (S : Fin 4 → ℝ) (hS : ∀ i, 0 < S i) (hker : (normalGram K).mulVec S = 0)
    (hq_eq : K 1 2 = K 0 2) (hr_eq : K 1 3 = K 0 3) (hS01 : S 1 = S 0)
    (al be R U : ℝ)
    (hq' : K 0 2 = (al * R + be * U) / 2) (hr' : K 0 3 = (al * R - be * U) / 2) :
    let Z := (al ^ 2 * R ^ 2 - be ^ 2 * U ^ 2) / 4
    let W := (al ^ 2 * R ^ 2 + be ^ 2 * U ^ 2) / 2
    0 < Z * (9 - 3 * W + Z ^ 2) - phi (K 2 3) * (2 + 3 * K 0 1 - K 0 1 ^ 3) := by
  have hsym : ∀ i j, K i j = K j i := fun i j => by
    have := congrFun (congrFun hs j) i
    simpa [Matrix.transpose_apply] using this
  let p := K 0 1; let q := K 0 2; let r := K 0 3; let s := K 2 3
  have hs1 : 1 < s := (ho 2 3 (by decide)).1
  have hs2 : s < 2 := (ho 2 3 (by decide)).2
  have hr0 := congrFun hker 0
  have hr2' := congrFun hker 2
  have hr3 := congrFun hker 3
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pi.zero_apply, normalGram_apply,
    hd 0, hd 2, hd 3, phi_one, hsym 2 0, hsym 2 1, hsym 3 0, hsym 3 1, hsym 3 2,
    hq_eq, hr_eq, hS01] at hr0 hr2' hr3
  have hr0' : (1 + phi p) * S 0 + phi q * S 2 + phi r * S 3 = 0 := by
    dsimp only [p, q, r]; linarith only [hr0]
  have hr2'' : 2 * phi q * S 0 + S 2 + phi s * S 3 = 0 := by
    dsimp only [q, s]; linarith only [hr2']
  have hr3' : 2 * phi r * S 0 + phi s * S 2 + S 3 = 0 := by
    dsimp only [r, s]; linarith only [hr3]
  have hpos_id : 4 * (phi q * phi r - phi s * (1 + phi p) / 2) * (S 0) ^ 2 =
      (1 - phi s ^ 2) * S 2 * S 3 := by
    linear_combination -(2 * phi s * S 0) * hr0' + (2 * phi r * S 0 + phi s * S 2) * hr2'' - S 2 * hr3'
  have h1ms2 : 0 < 1 - phi s ^ 2 := by
    have hpa : 0 < 1 + phi s := by
      rw [one_add_phi]
      have h1 : 0 < 2 - s := by linarith only [hs2]
      have h2 : 0 < s + 1 := by linarith only [hs1]
      positivity
    have hpb : 0 < 1 - phi s := by
      rw [one_sub_phi]
      have h1 : 0 < s - 1 := by linarith only [hs1]
      have h2 : 0 < s + 2 := by linarith only [hs1]
      positivity
    nlinarith only [hpa, hpb]
  have hS0_pos : 0 < S 0 := hS 0
  have hS2_pos : 0 < S 2 := hS 2
  have hS3_pos : 0 < S 3 := hS 3
  have hC_pos : 0 < 4 * (phi q * phi r - phi s * (1 + phi p) / 2) := by
    have hrhs : 0 < (1 - phi s ^ 2) * S 2 * S 3 := by positivity
    have hS0_sq : 0 < (S 0) ^ 2 := sq_pos_of_pos hS0_pos
    nlinarith only [hpos_id, hrhs, hS0_sq]
  have hZ_eq : (al ^ 2 * R ^ 2 - be ^ 2 * U ^ 2) / 4 = q * r := by
    dsimp only [q, r]; rw [hq', hr']; ring
  have hW_eq : (al ^ 2 * R ^ 2 + be ^ 2 * U ^ 2) / 2 = q ^ 2 + r ^ 2 := by
    dsimp only [q, r]; rw [hq', hr']; ring
  have hC_eq : 4 * (phi q * phi r - phi s * (1 + phi p) / 2) =
      (q * r) * (9 - 3 * (q ^ 2 + r ^ 2) + (q * r) ^ 2) - phi s * (2 + 3 * p - p ^ 3) := by
    unfold phi; ring
  dsimp only
  rw [hZ_eq, hW_eq]
  change 0 < (q * r) * (9 - 3 * (q ^ 2 + r ^ 2) + (q * r) ^ 2) - phi s * (2 + 3 * p - p ^ 3)
  rw [← hC_eq]
  exact hC_pos

private lemma single_reflection_ordered_contra (K : FaceMatrix) (hs : Kᵀ = K)
    (hd : ∀ i, K i i = 1) (ho : ∀ i j, i ≠ j → 1 < K i j ∧ K i j < 2)
    (hp : (normalGram K).PosSemidef) (hr : (normalGram K).rank = 3)
    (S d : Fin 4 → ℝ) (hS : ∀ i, 0 < S i) (hker : (normalGram K).mulVec S = 0)
    (hd_pos : ∀ i, 0 < d i)
    (hreg : normalGram K = K * ((4 : ℝ) • diagonal (fun i => d i ^ 2) - vecMulVec d d) * K)
    (hq_eq : K 1 2 = K 0 2) (hr_eq : K 1 3 = K 0 3)
    (hS01 : S 1 = S 0) (hd01 : d 1 = d 0)
    (hbc : d 3 < d 2) : False := by
  have hsym : ∀ i j, K i j = K j i := fun i j => by
    have := congrFun (congrFun hs j) i
    simpa [Matrix.transpose_apply] using this
  let p := K 0 1; let q := K 0 2; let r := K 0 3; let s := K 2 3
  let a := d 0; let b := d 2; let c := d 3
  have ha0 : 0 < a := hd_pos 0
  have hb0 : 0 < b := hd_pos 2
  have hc0 : 0 < c := hd_pos 3
  have hp1 : 1 < p := (ho 0 1 (by decide)).1
  have hp2 : p < 2 := (ho 0 1 (by decide)).2
  have hs1 : 1 < s := (ho 2 3 (by decide)).1
  have hs2 : s < 2 := (ho 2 3 (by decide)).2
  let r2 := Real.sqrt 2
  have hr2 : r2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hM : ∀ i j : Fin 4,
      normalGram K i j =
        4 * (K i 0 * a ^ 2 * K 0 j + K i 1 * a ^ 2 * K 1 j + K i 2 * b ^ 2 * K 2 j + K i 3 * c ^ 2 * K 3 j) -
        (K i 0 * a + K i 1 * a + K i 2 * b + K i 3 * c) *
        (a * K 0 j + a * K 1 j + b * K 2 j + c * K 3 j) := by
    intro i j
    have hij := congrFun (congrFun hreg i) j
    rw [hij]
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.diagonal_apply, Matrix.vecMulVec_apply, Fin.sum_univ_four, hd01,
      Fin.isValue, Fin.reduceEq, ↓reduceIte]
    dsimp only [a, b, c]
    ring
  let n0x := r2 * a * (1 - p); let n0y := r2 * (b * q - c * r); let n0z := a * (1 + p) - b * q - c * r
  let n2y := r2 * (b - c * s); let n2z := 2 * a * q - b - c * s
  let n3y := r2 * (b * s - c); let n3z := 2 * a * r - b * s - c
  have h00 : n0x ^ 2 + n0y ^ 2 + n0z ^ 2 = 1 := by
    have h := hM 0 0
    simp only [normalGram_apply, hd 0, phi_one, hsym 1 0, hsym 2 0, hsym 3 0] at h
    dsimp only [n0x, n0y, n0z, p, q, r]
    linear_combination -h + (a ^ 2 * (1 - p) ^ 2 + (b * q - c * r) ^ 2) * hr2
  have h01 : -n0x ^ 2 + n0y ^ 2 + n0z ^ 2 = phi p := by
    have h := hM 0 1
    simp only [normalGram_apply, hd 0, hd 1, hsym 2 1, hsym 3 1, hq_eq, hr_eq] at h
    dsimp only [n0x, n0y, n0z, p, q, r]
    linear_combination -h + (-a ^ 2 * (1 - p) ^ 2 + (b * q - c * r) ^ 2) * hr2
  have h22 : n2y ^ 2 + n2z ^ 2 = 1 := by
    have h := hM 2 2
    simp only [normalGram_apply, hd 2, phi_one, hsym 2 0, hsym 2 1, hsym 3 2, hq_eq] at h
    dsimp only [n2y, n2z, q, s]
    linear_combination -h + (b - c * s) ^ 2 * hr2
  have h33 : n3y ^ 2 + n3z ^ 2 = 1 := by
    have h := hM 3 3
    simp only [normalGram_apply, hd 3, phi_one, hsym 3 0, hsym 3 1, hsym 3 2, hr_eq] at h
    dsimp only [n3y, n3z, r, s]
    linear_combination -h + (b * s - c) ^ 2 * hr2
  have h23 : n2y * n3y + n2z * n3z = phi s := by
    have h := hM 2 3
    simp only [normalGram_apply, hd 2, hd 3, hsym 2 0, hsym 2 1, hq_eq, hr_eq] at h
    dsimp only [n2y, n2z, n3y, n3z, q, r, s]
    linear_combination -h + (b - c * s) * (b * s - c) * hr2
  have h02 : n0y * n2y + n0z * n2z = phi q := by
    have h := hM 0 2
    simp only [normalGram_apply, hd 0, hd 2, hsym 3 2, hq_eq] at h
    dsimp only [n0y, n0z, n2y, n2z, p, q, r, s]
    linear_combination -h + (b * q - c * r) * (b - c * s) * hr2
  have h03 : n0y * n3y + n0z * n3z = phi r := by
    have h := hM 0 3
    simp only [normalGram_apply, hd 0, hd 3, hr_eq] at h
    dsimp only [n0y, n0z, n3y, n3z, p, q, r, s]
    linear_combination -h + (b * q - c * r) * (b * s - c) * hr2
  have ha2 : a ^ 2 = (p + 2) / 8 := by
    have h1 := one_sub_phi p
    have h2 : 4 * a ^ 2 * (1 - p) ^ 2 = 1 - phi p := by
      dsimp only [n0x] at h00 h01
      linear_combination (h00 - h01) - 2 * a ^ 2 * (1 - p) ^ 2 * hr2
    have h3 : (1 - p) ^ 2 * (8 * a ^ 2 - (p + 2)) = 0 := by linarith only [h1, h2]
    have h1p_ne : (1 - p) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith only [hp1])
    linarith only [(mul_eq_zero.mp h3).resolve_left h1p_ne]
  let R := (b + c) / a; let U := (b - c) / a; let X := R ^ 2; let Y := U ^ 2
  have hR0 : 0 < R := div_pos (by linarith only [hb0, hc0]) ha0
  have hU0 : 0 < U := div_pos (by linarith only [hbc]) ha0
  have hXY : Y < X := by
    have hUR : U < R := by
      dsimp only [R, U]; rw [div_lt_div_iff_of_pos_right ha0]; linarith only [hc0]
    dsimp only [X, Y]; nlinarith only [hU0, hUR]
  have hb_eq : b = a * (R + U) / 2 := by dsimp only [R, U]; field_simp [ha0.ne']; ring
  have hc_eq : c = a * (R - U) / 2 := by dsimp only [R, U]; field_simp [ha0.ne']; ring
  let u1 := r2 * a * U
  let u2 := a * (2 * (q + r) / (s + 1) - R)
  let w1 := -(r2 * a * R)
  let w2 := a * (2 * (q - r) / (s - 1) + U)
  have hs1_ne : s + 1 ≠ 0 := by linarith only [hs1]
  have hsm1_ne : s - 1 ≠ 0 := by linarith only [hs1]
  have hn23p_y : n2y + n3y = (s + 1) * u1 := by
    dsimp only [n2y, n3y, u1]; rw [hb_eq, hc_eq]; ring
  have hn23p_z : n2z + n3z = (s + 1) * u2 := by
    dsimp only [n2z, n3z, u2]; rw [hb_eq, hc_eq]; field_simp [hs1_ne]; ring
  have hn23m_y : n2y - n3y = (s - 1) * w1 := by
    dsimp only [n2y, n3y, w1]; rw [hb_eq, hc_eq]; ring
  have hn23m_z : n2z - n3z = (s - 1) * w2 := by
    dsimp only [n2z, n3z, w2]; rw [hb_eq, hc_eq]; field_simp [hsm1_ne]; ring
  have huw : u1 * w1 + u2 * w2 = 0 := by
    have h : (s + 1) * (s - 1) * (u1 * w1 + u2 * w2) = 0 := by
      have h1 : (n2y + n3y) * (n2y - n3y) + (n2z + n3z) * (n2z - n3z) = 0 := by
        linear_combination h22 - h33
      rw [hn23p_y, hn23p_z, hn23m_y, hn23m_z] at h1
      linarith only [h1]
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hs1_ne hsm1_ne)
  have hu2 : u1 ^ 2 + u2 ^ 2 = 2 - s := by
    have h1 := one_add_phi s
    have h2 : (s + 1) ^ 2 * (u1 ^ 2 + u2 ^ 2) = (s + 1) ^ 2 * (2 - s) := by
      have : (n2y + n3y) ^ 2 + (n2z + n3z) ^ 2 = 2 * (1 + phi s) := by
        linear_combination h22 + h33 + 2 * h23
      rw [hn23p_y, hn23p_z] at this
      linear_combination this + 2 * h1
    exact mul_left_cancel₀ (pow_ne_zero 2 hs1_ne) h2
  have hw2 : w1 ^ 2 + w2 ^ 2 = s + 2 := by
    have h1 := one_sub_phi s
    have h2 : (s - 1) ^ 2 * (w1 ^ 2 + w2 ^ 2) = (s - 1) ^ 2 * (s + 2) := by
      have : (n2y - n3y) ^ 2 + (n2z - n3z) ^ 2 = 2 * (1 - phi s) := by
        linear_combination h22 + h33 - 2 * h23
      rw [hn23m_y, hn23m_z] at this
      linear_combination this + 2 * h1
    exact mul_left_cancel₀ (pow_ne_zero 2 hsm1_ne) h2
  let Tm := Real.sqrt ((2 - s) / (2 * (s + 2)))
  have hTm_pos : 0 < Tm := Real.sqrt_pos.mpr (div_pos (by linarith only [hs2]) (by linarith only [hs1]))
  have hTm2 : Tm ^ 2 = (2 - s) / (2 * (s + 2)) :=
    Real.sq_sqrt (div_nonneg (by linarith only [hs2]) (by linarith only [hs1]))
  have hdet_sq : (u1 * w2 - u2 * w1) ^ 2 = (r2 * Tm * (s + 2)) ^ 2 := by
    have hlag : (u1 * w2 - u2 * w1) ^ 2 = (u1 ^ 2 + u2 ^ 2) * (w1 ^ 2 + w2 ^ 2) - (u1 * w1 + u2 * w2) ^ 2 := by ring
    rw [hlag, hu2, hw2, huw]
    have h2Tm : 2 * Tm ^ 2 * (s + 2) = 2 - s := by
      rw [hTm2]; field_simp [show (s + 2 : ℝ) ≠ 0 by linarith only [hs1]]
    linear_combination -((s + 2) * h2Tm) - Tm ^ 2 * (s + 2) ^ 2 * hr2
  obtain ⟨T, hT_pm, hdet⟩ : ∃ T : ℝ, (T = Tm ∨ T = -Tm) ∧ u1 * w2 - u2 * w1 = r2 * T * (s + 2) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hdet_sq with hpos | hneg
    · exact ⟨Tm, Or.inl rfl, hpos⟩
    · exact ⟨-Tm, Or.inr rfl, by linarith only [hneg]⟩
  have hT2 : T ^ 2 = (2 - s) / (2 * (s + 2)) := by
    rcases hT_pm with rfl | rfl <;> [exact hTm2; simpa using hTm2]
  have hT_ne : T ≠ 0 := by
    rcases hT_pm with rfl | rfl <;> [exact hTm_pos.ne'; exact neg_ne_zero.mpr hTm_pos.ne']
  have hT_hi : T ^ 2 < 1 / 6 := by
    rw [hT2, div_lt_div_iff₀ (by linarith only [hs1]) (by norm_num)]
    linarith only [hs1]
  have hQ_pos : 0 < 1 + 2 * T ^ 2 := by positivity
  have hs_eq : s = (2 - 4 * T ^ 2) / (1 + 2 * T ^ 2) := by
    have h1 : 2 * (s + 2) * T ^ 2 = 2 - s := by
      rw [hT2]; field_simp [show (s + 2 : ℝ) ≠ 0 by linarith only [hs1]]
    rw [eq_div_iff hQ_pos.ne']; linarith only [h1]
  have hu1_eq : u1 = r2 * T * w2 := by
    have h : (w1 ^ 2 + w2 ^ 2) * (u1 - r2 * T * w2) = 0 := by
      have : (w1 ^ 2 + w2 ^ 2) * (u1 - r2 * T * w2) =
          w1 * (u1 * w1 + u2 * w2) + w2 * ((u1 * w2 - u2 * w1) - r2 * T * (w1 ^ 2 + w2 ^ 2)) := by ring
      rw [this, huw, hw2, hdet]; ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by rw [hw2]; linarith only [hs1]))
  have hu2_eq : u2 = -(r2 * T * w1) := by
    have h : (w1 ^ 2 + w2 ^ 2) * (u2 + r2 * T * w1) = 0 := by
      have : (w1 ^ 2 + w2 ^ 2) * (u2 + r2 * T * w1) =
          w2 * (u1 * w1 + u2 * w2) - w1 * ((u1 * w2 - u2 * w1) - r2 * T * (w1 ^ 2 + w2 ^ 2)) := by ring
      rw [this, huw, hw2, hdet]; ring
    linarith only [(mul_eq_zero.mp h).resolve_left (by rw [hw2]; linarith only [hs1])]
  let Q := 1 + 2 * T ^ 2
  let al := p1Eval appB_al T / (2 * Q)
  let be := p1Eval appB_be T / (2 * T * Q)
  have hal_s : al = (s + 1) * (1 + 2 * T) / 2 := by
    dsimp only [al, Q]
    rw [hs_eq]
    simp only [appB_al, appB_sp1, p1Eval_mul, p1Eval_cons, p1Eval_nil]
    push_cast; field_simp [hQ_pos.ne']; ring
  have hbe_s : be = (s - 1) * (T⁻¹ - 1) / 2 := by
    dsimp only [be, Q]
    rw [hs_eq]
    simp only [appB_be, appB_sm1, p1Eval_mul, p1Eval_cons, p1Eval_nil]
    push_cast; field_simp [hQ_pos.ne', hT_ne]; ring
  have hqr_sum : q + r = al * R := by
    have h1 : a * (2 * (q + r) / (s + 1) - R) = 2 * T * a * R := by
      dsimp only [u2, w1] at hu2_eq
      linear_combination hu2_eq + T * a * R * hr2
    have h2 : 2 * (q + r) / (s + 1) - R = 2 * T * R :=
      mul_left_cancel₀ ha0.ne' (by linarith only [h1])
    rw [hal_s]
    have h3 : 2 * (q + r) = (s + 1) * (1 + 2 * T) * R := by
      have := congrArg (· * (s + 1)) h2
      field_simp [hs1_ne] at this ⊢; linarith only [this]
    linarith only [h3]
  have hqr_dif : q - r = be * U := by
    have h1 : r2 * a * U = r2 * T * a * (2 * (q - r) / (s - 1) + U) := by
      dsimp only [u1, w2] at hu1_eq; linarith only [hu1_eq]
    have hr2_pos : 0 < r2 := Real.sqrt_pos.mpr (by norm_num)
    have h2 : U = T * (2 * (q - r) / (s - 1) + U) :=
      mul_left_cancel₀ (mul_ne_zero hr2_pos.ne' ha0.ne') (by linarith only [h1])
    rw [hbe_s]
    field_simp [hsm1_ne, hT_ne] at h2 ⊢
    linarith only [h2]
  have hL0_rat : (p + 2) * (X / (s + 2) + Y / (2 - s)) = 4 := by
    have h1 : 2 * a ^ 2 * Y + 4 * T ^ 2 * a ^ 2 * X = 2 - s := by
      have hu2' : u2 = 2 * T * a * R := by
        dsimp only [w1] at hu2_eq; linear_combination hu2_eq + T * a * R * hr2
      rw [hu2'] at hu2
      dsimp only [u1, X, Y] at hu2 ⊢
      linear_combination hu2 - a ^ 2 * U ^ 2 * hr2
    rw [ha2, hT2] at h1
    field_simp [show (s + 2 : ℝ) ≠ 0 by linarith only [hs1], show (2 - s : ℝ) ≠ 0 by linarith only [hs2]] at h1 ⊢
    linarith only [h1]
  let Dstar := p + 1 - (q + r) ^ 2 / (s + 1) + (q - r) ^ 2 / (s - 1)
  have hDstar : Dstar < 0 := appB_Dstar_neg K hs hd ho hp hr S hS hker hq_eq hr_eq
  have hT0 : 0 < T := by
    have hsc := scale_eq_of_kernel_local K hs S d (by rw [← hreg]; exact hker)
    have hKv0 : 0 < (K.mulVec S) 0 := mulVec_pos_local K hd ho S hS 0
    let c0 := d 0 * (K.mulVec S) 0
    have hc0_pos : 0 < c0 := mul_pos ha0 hKv0
    let S0 := S 0 * a / c0; let S2 := S 2 * a / c0; let S3 := S 3 * a / c0
    have hS0_pos : 0 < S0 := div_pos (mul_pos (hS 0) ha0) hc0_pos
    have hKv_eq : ∀ i : Fin 4, (K.mulVec S) i = c0 / d i := fun i => by
      rw [eq_div_iff (hd_pos i).ne', mul_comm]; exact hsc i
    have hk0 : (1 + p) * S0 + q * S2 + r * S3 = 1 := by
      have h := hKv_eq 0
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hd 0, hS01] at h
      dsimp only [S0, S2, S3, p, q, r, a]
      rw [eq_div_iff ha0.ne'] at h
      field_simp [hc0_pos.ne']
      linarith only [h]
    have hk2 : 2 * q * S0 + S2 + s * S3 = a / b := by
      have h := hKv_eq 2
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hd 2, hsym 2 0, hsym 2 1, hq_eq, hS01] at h
      dsimp only [S0, S2, S3, q, s, a, b]
      field_simp [hc0_pos.ne', hb0.ne'] at h ⊢
      linear_combination a * h
    have hk3 : 2 * r * S0 + s * S2 + S3 = a / c := by
      have h := hKv_eq 3
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hd 3, hsym 3 0, hsym 3 1, hsym 3 2, hr_eq, hS01] at h
      dsimp only [S0, S2, S3, r, s, a, c]
      field_simp [hc0_pos.ne', hc0.ne'] at h ⊢
      linear_combination a * h
    have hS0_id : Dstar * S0 * (X - Y) = -8 * T * (s + 2) / (p + 2) := by
      have hsum_bc : a / b + a / c = 4 * R / (X - Y) := by
        rw [hb_eq, hc_eq]; dsimp only [X, Y]
        have hRU_ne : R + U ≠ 0 := by linarith only [hR0, hU0]
        have hRmU_ne : R - U ≠ 0 := by
          have : U < R := by dsimp only [R, U]; rw [div_lt_div_iff_of_pos_right ha0]; linarith only [hc0]
          linarith only [this]
        field_simp [ha0.ne', hRU_ne, hRmU_ne, show R ^ 2 - U ^ 2 ≠ 0 by nlinarith only [hXY]]
        ring
      have hdif_bc : a / b - a / c = -4 * U / (X - Y) := by
        rw [hb_eq, hc_eq]; dsimp only [X, Y]
        have hRU_ne : R + U ≠ 0 := by linarith only [hR0, hU0]
        have hRmU_ne : R - U ≠ 0 := by
          have : U < R := by dsimp only [R, U]; rw [div_lt_div_iff_of_pos_right ha0]; linarith only [hc0]
          linarith only [this]
        field_simp [ha0.ne', hRU_ne, hRmU_ne, show R ^ 2 - U ^ 2 ≠ 0 by nlinarith only [hXY]]
        ring
      have hS_sum : (s + 1) * (S2 + S3) = 4 * R / (X - Y) - 2 * (q + r) * S0 := by
        linear_combination hk2 + hk3 + hsum_bc
      have hS_dif : (s - 1) * (S2 - S3) = 4 * U / (X - Y) + 2 * (q - r) * S0 := by
        linear_combination hk3 - hk2 - hdif_bc
      have h2T2s : 2 * T ^ 2 * (s + 2) = 2 - s := by
        rw [hT2]; field_simp [show (s + 2 : ℝ) ≠ 0 by linarith only [hs1]]
      exact appB_T_pos_id p q r s R U T al be S0 S2 S3 hs1_ne hsm1_ne
        (by linarith only [hs1]) (by linarith only [hs2]) (by linarith only [hp1])
        hT_ne (by dsimp only [X, Y] at hXY; linarith only [hXY])
        hk0 hS_sum hS_dif hqr_sum hqr_dif hal_s hbe_s h2T2s hL0_rat
    have hnum_pos : 0 < -Dstar * S0 * (X - Y) := by
      have h1 : 0 < -Dstar := by linarith only [hDstar]
      have h2 : 0 < X - Y := by linarith only [hXY]
      positivity
    have hsp_pos : 0 < (s + 2) / (p + 2) := div_pos (by linarith only [hs1]) (by linarith only [hp1])
    have h8T : 8 * T * ((s + 2) / (p + 2)) = -Dstar * S0 * (X - Y) := by
      have h1 : 8 * T * ((s + 2) / (p + 2)) = -(-8 * T * (s + 2) / (p + 2)) := by ring
      rw [h1, ← hS0_id]; ring
    nlinarith only [h8T, hnum_pos, hsp_pos]
  have hL0 : p2Eval appB_A0 T p * X + p2Eval appB_B0 T p * Y + p2Eval appB_C0 T p = 0 :=
    appB_L0_id T p X Y s hs_eq hT0.ne' hQ_pos.ne' hL0_rat
  have hq_eq' : q = (al * R + be * U) / 2 := by linarith only [hqr_sum, hqr_dif]
  have hr_eq' : r = (al * R - be * U) / 2 := by linarith only [hqr_sum, hqr_dif]
  have hL1 : p2Eval appB_A1 T p * X + p2Eval appB_B1 T p * Y + p2Eval appB_C1 T p = 0 := by
    have hid := appB_L1_id T p R U a r2 hr2 ha2 hT0.ne' hR0.ne' hQ_pos.ne'
    dsimp only at hid
    change p2Eval appB_A1 T p * R ^ 2 + p2Eval appB_B1 T p * U ^ 2 + p2Eval appB_C1 T p = 0
    rw [hid]
    have hdiff : n0y * (n2y + n3y) + n0z * (n2z + n3z) - (phi q + phi r) = 0 := by linarith only [h02, h03]
    dsimp only [n0y, n0z, n2y, n2z, n3y, n3z] at hdiff
    rw [hb_eq, hc_eq, hq_eq', hr_eq', hs_eq] at hdiff
    dsimp only [al, be, Q] at hdiff
    rw [hdiff, mul_zero]
  have hL2 : p2Eval appB_A2 T p * X + p2Eval appB_B2 T p * Y + p2Eval appB_C2 T p = 0 := by
    have hid := appB_L2_id T p R U a r2 hr2 ha2 hT0.ne' hU0.ne' hQ_pos.ne'
    dsimp only at hid
    change p2Eval appB_A2 T p * R ^ 2 + p2Eval appB_B2 T p * U ^ 2 + p2Eval appB_C2 T p = 0
    rw [hid]
    have hdiff : n0y * (n2y - n3y) + n0z * (n2z - n3z) - (phi q - phi r) = 0 := by linarith only [h02, h03]
    dsimp only [n0y, n0z, n2y, n2z, n3y, n3z] at hdiff
    rw [hb_eq, hc_eq, hq_eq', hr_eq', hs_eq] at hdiff
    dsimp only [al, be, Q] at hdiff
    rw [hdiff, mul_zero]
  have hU : (p + 2) * (32 * T ^ 2 * (1 + 2 * T ^ 2) ^ 2 * (p - 1) ^ 2 +
          2 * (p1Eval appB_albe T) ^ 2 * X * Y +
          (4 * T * (1 + 2 * T ^ 2) * (p + 1) - T * p1Eval appB_al T * X - p1Eval appB_be T * Y) ^ 2) -
        128 * T ^ 2 * (1 + 2 * T ^ 2) ^ 2 = 0 := by
    have hid := appB_U_id T p R U a r2 hr2 ha2 hT0.ne' hQ_pos.ne'
    dsimp only at hid
    have hdiff : n0x ^ 2 + n0y ^ 2 + n0z ^ 2 - 1 = 0 := by linarith only [h00]
    dsimp only [n0x, n0y, n0z] at hdiff
    rw [hb_eq, hc_eq, hq_eq', hr_eq'] at hdiff
    dsimp only [al, be, Q] at hdiff
    dsimp only [X, Y]
    rw [hid, hdiff, mul_zero]
  have hC4 : let Q' := 1 + 2 * T ^ 2
         let s' := (2 - 4 * T ^ 2) / Q'
         let al' := p1Eval appB_al T / (2 * Q')
         let be' := p1Eval appB_be T / (2 * T * Q')
         let Z := (al' ^ 2 * X - be' ^ 2 * Y) / 4
         let W := (al' ^ 2 * X + be' ^ 2 * Y) / 2
         0 < Z * (9 - 3 * W + Z ^ 2) - phi s' * (2 + 3 * p - p ^ 3) := by
    dsimp only
    rw [← hs_eq]
    exact appB_C4_pos K hs hd ho S hS hker hq_eq hr_eq hS01 al be R U hq_eq' hr_eq'
  exact appB_no_solution T p X Y hT0 hT_hi hp1 hp2 hL0 hL1 hL2 hU hC4

private lemma relabel_hypotheses (K : FaceMatrix) (hs : Kᵀ = K)
    (hd : ∀ i, K i i = 1) (ho : ∀ i j, i ≠ j → 1 < K i j ∧ K i j < 2)
    (hp : (normalGram K).PosSemidef) (hr : (normalGram K).rank = 3)
    (S d : Fin 4 → ℝ) (hS : ∀ i, 0 < S i) (hker : (normalGram K).mulVec S = 0)
    (hd_pos : ∀ i, 0 < d i)
    (hreg : normalGram K = K * ((4 : ℝ) • diagonal (fun i => d i ^ 2) - vecMulVec d d) * K)
    (π : Equiv.Perm (Fin 4)) :
    let K' : FaceMatrix := K.submatrix π π
    let S' : Fin 4 → ℝ := S ∘ π
    let d' : Fin 4 → ℝ := d ∘ π
    K'ᵀ = K' ∧ (∀ i, K' i i = 1) ∧ (∀ i j, i ≠ j → 1 < K' i j ∧ K' i j < 2) ∧
    (normalGram K').PosSemidef ∧ (normalGram K').rank = 3 ∧
    (∀ i, 0 < S' i) ∧ (normalGram K').mulVec S' = 0 ∧
    (∀ i, 0 < d' i) ∧
    normalGram K' = K' * ((4 : ℝ) • diagonal (fun i => d' i ^ 2) - vecMulVec d' d') * K' := by
  dsimp only
  have hNG : normalGram (K.submatrix π π) = (normalGram K).submatrix π π := by
    ext i j; simp [normalGram_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; simp only [Matrix.transpose_apply, Matrix.submatrix_apply]
    have := congrFun (congrFun hs (π i)) (π j)
    simpa [Matrix.transpose_apply] using this
  · intro i; exact hd (π i)
  · intro i j hij; exact ho (π i) (π j) (π.injective.ne hij)
  · rw [hNG]; exact hp.submatrix π
  · rw [hNG]
    have heq : (normalGram K).submatrix π π =
        Matrix.reindex π.symm π.symm (normalGram K) := by
      ext i j; simp [Matrix.reindex_apply]
    rw [heq, Matrix.rank_reindex]
    exact hr
  · intro i; exact hS (π i)
  · rw [hNG]
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply, Pi.zero_apply]
    rw [Equiv.sum_comp π (fun j => normalGram K (π i) j * S j)]
    exact congrFun hker (π i)
  · intro i; exact hd_pos (π i)
  · rw [hNG]
    ext i j
    simp only [Matrix.submatrix_apply]
    rw [hreg]
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.diagonal_apply, Matrix.vecMulVec_apply, Function.comp_apply]
    rw [← Equiv.sum_comp π (fun k =>
      (∑ x, K (π i) x * (4 * (if x = k then d x ^ 2 else 0) - d x * d k)) * K k (π j))]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    rw [← Equiv.sum_comp π (fun x => K (π i) x * (4 * (if x = π k then d x ^ 2 else 0) - d x * d (π k)))]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [π.injective.eq_iff]

private lemma single_reflection_case (K : FaceMatrix) (hs : Kᵀ = K)
    (hd : ∀ i, K i i = 1) (ho : ∀ i j, i ≠ j → 1 < K i j ∧ K i j < 2)
    (hp : (normalGram K).PosSemidef) (hr : (normalGram K).rank = 3)
    (S d : Fin 4 → ℝ) (hS : ∀ i, 0 < S i) (hker : (normalGram K).mulVec S = 0)
    (hd_pos : ∀ i, 0 < d i)
    (hreg : normalGram K = K * ((4 : ℝ) • diagonal (fun i => d i ^ 2) - vecMulVec d d) * K)
    (hinv : ∀ i j, K (Equiv.swap (0 : Fin 4) 1 i) (Equiv.swap (0 : Fin 4) 1 j) = K i j) :
    K 0 2 = K 0 3 ∧ K 0 2 = K 1 2 ∧ K 0 2 = K 1 3 := by
  have hs0 : Equiv.swap (0 : Fin 4) 1 0 = 1 := by decide
  have hs2 : Equiv.swap (0 : Fin 4) 1 2 = 2 := by decide
  have hs3 : Equiv.swap (0 : Fin 4) 1 3 = 3 := by decide
  have hq_eq : K 1 2 = K 0 2 := by simpa [hs0, hs2] using hinv 0 2
  have hr_eq : K 1 3 = K 0 3 := by simpa [hs0, hs3] using hinv 0 3
  have ⟨hSinv, hdinv⟩ := symmetry_inherits_S_and_d K hs hd ho hr S hS hker d hreg
    (Equiv.swap (0 : Fin 4) 1) hinv
  have hS01 : S 1 = S 0 := by simpa [hs0] using hSinv 0
  have hd01 : d 1 = d 0 := by simpa [hs0] using hdinv 0
  rcases lt_trichotomy (d 3) (d 2) with hlt | heq | hgt
  · exact False.elim (single_reflection_ordered_contra K hs hd ho hp hr S d hS hker hd_pos hreg
      hq_eq hr_eq hS01 hd01 hlt)
  · have hqr := single_reflection_eq_scales K hs hd ho d hd_pos hreg hq_eq hr_eq hd01 heq.symm
    exact ⟨hqr, hq_eq.symm, by rw [hqr, hr_eq]⟩
  · let π : Equiv.Perm (Fin 4) := Equiv.swap 2 3
    obtain ⟨hs', hd', ho', hp', hr', hS', hker', hd_pos', hreg'⟩ :=
      relabel_hypotheses K hs hd ho hp hr S d hS hker hd_pos hreg π
    have hp0 : π 0 = 0 := by decide
    have hp1 : π 1 = 1 := by decide
    have hp2 : π 2 = 3 := by decide
    have hp3 : π 3 = 2 := by decide
    have hq_sub : K.submatrix π π 1 2 = K.submatrix π π 0 2 := by simp [hp0, hp1, hp2, hr_eq]
    have hr_sub : K.submatrix π π 1 3 = K.submatrix π π 0 3 := by simp [hp0, hp1, hp3, hq_eq]
    have hS01' : (S ∘ π) 1 = (S ∘ π) 0 := by simp [hp0, hp1, hS01]
    have hd01' : (d ∘ π) 1 = (d ∘ π) 0 := by simp [hp0, hp1, hd01]
    have hbc' : (d ∘ π) 3 < (d ∘ π) 2 := by simpa [hp2, hp3] using hgt
    exact False.elim (single_reflection_ordered_contra _ hs' hd' ho' hp' hr' _ _ hS' hker'
      hd_pos' hreg' hq_sub hr_sub hS01' hd01' hbc')

private lemma two_pairs_case (K : FaceMatrix) (hs : Kᵀ = K)
    (hd : ∀ i, K i i = 1) (ho : ∀ i j, i ≠ j → 1 < K i j ∧ K i j < 2)
    (hp : (normalGram K).PosSemidef) (hr : (normalGram K).rank = 3)
    (S d : Fin 4 → ℝ) (hS : ∀ i, 0 < S i) (hker : (normalGram K).mulVec S = 0)
    (hd_pos : ∀ i, 0 < d i)
    (hreg : normalGram K = K * ((4 : ℝ) • diagonal (fun i => d i ^ 2) - vecMulVec d d) * K)
    (hinv : ∀ i j, K ((Equiv.swap (0 : Fin 4) 1 * Equiv.swap (2 : Fin 4) 3 : Equiv.Perm (Fin 4)) i)
                      ((Equiv.swap (0 : Fin 4) 1 * Equiv.swap (2 : Fin 4) 3 : Equiv.Perm (Fin 4)) j) = K i j) :
    ∃ σ : Equiv.Perm (Fin 4),
      K (σ 0) (σ 2) = K (σ 0) (σ 3) ∧
      K (σ 0) (σ 2) = K (σ 1) (σ 2) ∧
      K (σ 0) (σ 2) = K (σ 1) (σ 3) := by
  have hsym : ∀ i j, K i j = K j i := fun i j => by
    have := congrFun (congrFun hs j) i
    simpa [Matrix.transpose_apply] using this
  let τ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
  have ht0 : τ 0 = 1 := by decide
  have ht2 : τ 2 = 3 := by decide
  have ht3 : τ 3 = 2 := by decide
  have hq_eq : K 0 2 = K 1 3 := by
    have h := hinv 0 2
    change K (τ 0) (τ 2) = K 0 2 at h
    rw [ht0, ht2] at h
    exact h.symm
  have hr_eq : K 0 3 = K 1 2 := by
    have h := hinv 0 3
    change K (τ 0) (τ 3) = K 0 3 at h
    rw [ht0, ht3] at h
    exact h.symm
  by_cases hqr : K 0 2 = K 0 3
  · refine ⟨1, ?_, ?_, ?_⟩
    · simp [hqr]
    · simp [hqr, hr_eq]
    · simp [hq_eq]
  · have ⟨hSinv, hdinv⟩ := symmetry_inherits_S_and_d K hs hd ho hr S hS hker d hreg τ hinv
    have hS01 : S 1 = S 0 := by simpa [ht0] using hSinv 0
    have hS23 : S 3 = S 2 := by simpa [ht2] using hSinv 2
    have hd01 : d 1 = d 0 := by simpa [ht0] using hdinv 0
    have hd23 : d 3 = d 2 := by simpa [ht2] using hdinv 2
    rcases lt_trichotomy (K 2 3) (K 0 1) with hlt | heq | hgt
    · exact False.elim (two_pairs_ordered_impossible K hs hd ho hp hr S hS hker d hd_pos hreg
        hq_eq hr_eq hS01 hS23 hd01 hd23 hlt hqr)
    · exact isosceles_case K hs hd ho hr S hS hker d hd_pos hreg heq.symm hq_eq hr_eq
    · let π : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
      obtain ⟨hs', hd', ho', hp', hr', hS', hker', hd_pos', hreg'⟩ :=
        relabel_hypotheses K hs hd ho hp hr S d hS hker hd_pos hreg π
      have hp0 : π 0 = 2 := by decide
      have hp1 : π 1 = 3 := by decide
      have hp2 : π 2 = 0 := by decide
      have hp3 : π 3 = 1 := by decide
      have hq_sub : K.submatrix π π 0 2 = K.submatrix π π 1 3 := by simp [hp0, hp1, hp2, hp3, hsym 2 0, hsym 3 1, hq_eq]
      have hr_sub : K.submatrix π π 0 3 = K.submatrix π π 1 2 := by simp [hp0, hp1, hp2, hp3, hsym 2 1, hsym 3 0, hr_eq]
      have hS01' : (S ∘ π) 1 = (S ∘ π) 0 := by simp [hp0, hp1, hS23]
      have hS23' : (S ∘ π) 3 = (S ∘ π) 2 := by simp [hp2, hp3, hS01]
      have hd01' : (d ∘ π) 1 = (d ∘ π) 0 := by simp [hp0, hp1, hd23]
      have hd23' : (d ∘ π) 3 = (d ∘ π) 2 := by simp [hp2, hp3, hd01]
      have hps' : K.submatrix π π 2 3 < K.submatrix π π 0 1 := by simpa [hp0, hp1, hp2, hp3] using hgt
      have hqr' : K.submatrix π π 0 2 ≠ K.submatrix π π 0 3 := by
        simp only [Matrix.submatrix_apply, hp0, hp2, hp3]
        rw [hsym 2 0, hsym 2 1, ← hr_eq]
        exact hqr
      exact False.elim (two_pairs_ordered_impossible _ hs' hd' ho' hp' hr' _ hS' hker' _
        hd_pos' hreg' hq_sub hr_sub hS01' hS23' hd01' hd23' hps' hqr')

private lemma perm_fin4_conj_classify (τ : Equiv.Perm (Fin 4)) (hτ : τ ≠ 1) :
    ∃ π : Equiv.Perm (Fin 4),
      let τ' := π.symm * τ * π
      τ' = Equiv.swap (0 : Fin 4) 1 ∨
      τ' = Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 ∨
      (τ' 0 = 1 ∧ τ' 1 = 2 ∧ τ' 2 = 0 ∧ τ' 3 = 3) ∨
      (τ' 0 = 1 ∧ τ' 1 = 2 ∧ τ' 2 = 3 ∧ τ' 3 = 0) := by
  revert τ hτ
  decide

private theorem H2_proof : OMA.R_arxiv_2609_06553_R1.H2 := by
  intro K hs hd ho hp hr hS_ex hm hsym_ex
  obtain ⟨S, hS, hker⟩ := hS_ex
  obtain ⟨d, hd_pos, hreg⟩ := hm
  obtain ⟨τ, hτ_ne, hτ_inv⟩ := hsym_ex
  obtain ⟨π, hclass⟩ := perm_fin4_conj_classify τ hτ_ne
  let K' : FaceMatrix := K.submatrix π π
  let S' : Fin 4 → ℝ := S ∘ π
  let d' : Fin 4 → ℝ := d ∘ π
  obtain ⟨hs', hd', ho', hp', hr', hS', hker', hd_pos', hreg'⟩ :=
    relabel_hypotheses K hs hd ho hp hr S d hS hker hd_pos hreg π
  have hsym' : ∀ i j, K' i j = K' j i := fun i j => by
    have := congrFun (congrFun hs' j) i
    exact this
  let τ' : Equiv.Perm (Fin 4) := π.symm * τ * π
  have hτ'_inv : ∀ i j, K' (τ' i) (τ' j) = K' i j := fun i j => by
    change K (π ((π.symm * τ * π) i)) (π ((π.symm * τ * π) j)) = K (π i) (π j)
    simp only [Equiv.Perm.mul_apply, Equiv.apply_symm_apply]
    exact hτ_inv (π i) (π j)
  suffices h' : ∃ σ' : Equiv.Perm (Fin 4),
      K' (σ' 0) (σ' 2) = K' (σ' 0) (σ' 3) ∧
      K' (σ' 0) (σ' 2) = K' (σ' 1) (σ' 2) ∧
      K' (σ' 0) (σ' 2) = K' (σ' 1) (σ' 3) by
    obtain ⟨σ', h1, h2, h3⟩ := h'
    exact ⟨σ'.trans π, h1, h2, h3⟩
  dsimp only at hclass
  change τ' = Equiv.swap (0 : Fin 4) 1 ∨
      τ' = Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 ∨
      (τ' 0 = 1 ∧ τ' 1 = 2 ∧ τ' 2 = 0 ∧ τ' 3 = 3) ∨
      (τ' 0 = 1 ∧ τ' 1 = 2 ∧ τ' 2 = 3 ∧ τ' 3 = 0) at hclass
  rcases hclass with hswap | hdouble | h3cyc | h4cyc
  · rw [hswap] at hτ'_inv
    have hres := single_reflection_case K' hs' hd' ho' hp' hr' S' d' hS' hker' hd_pos' hreg' hτ'_inv
    exact ⟨1, hres.1, hres.2.1, hres.2.2⟩
  · rw [hdouble] at hτ'_inv
    exact two_pairs_case K' hs' hd' ho' hp' hr' S' d' hS' hker' hd_pos' hreg' hτ'_inv
  · obtain ⟨h0, h1, h2, h3⟩ := h3cyc
    have h01_12 : K' 1 2 = K' 0 1 := by simpa [h0, h1] using hτ'_inv 0 1
    have h12_20 : K' 2 0 = K' 1 2 := by simpa [h1, h2] using hτ'_inv 1 2
    have h03_13 : K' 1 3 = K' 0 3 := by simpa [h0, h3] using hτ'_inv 0 3
    have sw0 : Equiv.swap (0 : Fin 4) 1 0 = 1 := by decide
    have sw1 : Equiv.swap (0 : Fin 4) 1 1 = 0 := by decide
    have sw2 : Equiv.swap (0 : Fin 4) 1 2 = 2 := by decide
    have sw3 : Equiv.swap (0 : Fin 4) 1 3 = 3 := by decide
    have hdK' : ∀ i, K' i i = 1 := hd'
    have hfin4 : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
    have hswap_inv : ∀ i j, K' (Equiv.swap (0 : Fin 4) 1 i) (Equiv.swap (0 : Fin 4) 1 j) = K' i j := by
      intro i j
      rcases hfin4 i with rfl | rfl | rfl | rfl <;> rcases hfin4 j with rfl | rfl | rfl | rfl <;>
        simp only [sw0, sw1, sw2, sw3]
      all_goals try (rw [hdK' 0, hdK' 1])
      all_goals try exact hsym' _ _
      all_goals try (rw [hsym' 0 2]; linarith only [h01_12, h12_20])
      all_goals try (rw [hsym' 2 1]; linarith only [h01_12, h12_20])
      all_goals try exact h03_13
      all_goals try exact h03_13.symm
      all_goals try (rw [hsym' 3 1, hsym' 3 0]; exact h03_13)
      all_goals try (rw [hsym' 3 0, hsym' 3 1]; exact h03_13.symm)
    have hres := single_reflection_case K' hs' hd' ho' hp' hr' S' d' hS' hker' hd_pos' hreg' hswap_inv
    exact ⟨1, hres.1, hres.2.1, hres.2.2⟩
  · obtain ⟨h0, h1, h2, h3⟩ := h4cyc
    have e01_12 : K' 1 2 = K' 0 1 := by simpa [h0, h1] using hτ'_inv 0 1
    have e12_23 : K' 2 3 = K' 1 2 := by simpa [h1, h2] using hτ'_inv 1 2
    have e23_30 : K' 3 0 = K' 2 3 := by simpa [h2, h3] using hτ'_inv 2 3
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 1 2
    have s0 : σ 0 = 0 := by decide
    have s1 : σ 1 = 2 := by decide
    have s2 : σ 2 = 1 := by decide
    have s3 : σ 3 = 3 := by decide
    refine ⟨σ, ?_, ?_, ?_⟩
    · rw [s0, s2, s3, hsym' 0 3, e23_30, e12_23, e01_12]
    · rw [s0, s1, s2, hsym' 2 1, e01_12]
    · rw [s0, s1, s2, s3, e12_23, e01_12]

end OMA.Proof_arxiv_2609_06553_R1_H2

theorem OMA.solution : OMA.R_arxiv_2609_06553_R1.H2 :=
  OMA.Proof_arxiv_2609_06553_R1_H2.H2_proof
