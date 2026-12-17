import OMAStatements.S_mo_508248
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Complex.BigOperators
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace QubitSubalgebraEntropy

open OMA.S_mo_508248

private lemma bias_even (b : ℝ) : biasEntropy (-b) = biasEntropy b := by
  unfold biasEntropy
  rw [show (1 + -b) / 2 = 1 - (1 + b) / 2 by ring, Real.binEntropy_one_sub]

private lemma bias_abs (b : ℝ) : biasEntropy |b| = biasEntropy b := by
  by_cases hb : 0 ≤ b
  · rw [abs_of_nonneg hb]
  · rw [abs_of_neg (lt_of_not_ge hb), bias_even]

private lemma bias_antitone {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    biasEntropy y ≤ biasEntropy x := by
  unfold biasEntropy
  apply Real.binEntropy_strictAntiOn.antitoneOn
  · constructor <;> linarith
  · constructor <;> linarith
  · linarith

private lemma pair_scale (m d : ℝ) :
    pairEntropy m (m * d) = Real.negMulLog (2 * m) / 2 + m * biasEntropy d := by
  unfold pairEntropy biasEntropy
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  rw [show m + m * d = (2 * m) * ((1 + d) / 2) by ring,
    show m - m * d = (2 * m) * (1 - (1 + d) / 2) by ring]
  rw [Real.negMulLog_mul (2 * m) ((1 + d) / 2),
    Real.negMulLog_mul (2 * m) (1 - (1 + d) / 2)]
  ring

private lemma rotated_sq_le {c s x z : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
    (hxz : x ^ 2 + z ^ 2 ≤ 1) : (c * z + s * x) ^ 2 ≤ 1 := by
  have h := mul_le_mul_of_nonneg_left hxz (by positivity : 0 ≤ c ^ 2 + s ^ 2)
  rw [hcs, one_mul, one_mul] at h
  have he : (c * z + s * x) ^ 2 + (c * x - s * z) ^ 2 = x ^ 2 + z ^ 2 := by
    calc
      _ = (c ^ 2 + s ^ 2) * (x ^ 2 + z ^ 2) := by ring
      _ = _ := by rw [hcs, one_mul]
  nlinarith only [h, he, sq_nonneg (c * x - s * z)]

private lemma edge_at_s {c s : ℝ} (hc : 0 ≤ c) (hcs : c ^ 2 + s ^ 2 = 1) :
    candidate c s s = biasEntropy 0 - biasEntropy s := by
  unfold candidate
  rw [show 1 - s ^ 2 = c ^ 2 by linarith, Real.sqrt_sq hc, mul_comm c s, sub_self]

private lemma state_bound_nonneg {c s z₀ x z : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s)
    (hcs : c ^ 2 + s ^ 2 = 1) (hmax : IsMaxOn (candidate c s) (Set.Icc s 1) z₀)
    (hz : 0 ≤ z) (hxz : x ^ 2 + z ^ 2 ≤ 1) :
    biasEntropy (c * z + s * x) - biasEntropy z ≤ candidate c s z₀ := by
  have hz₁ : z ≤ 1 := (sq_le_one_iff₀ hz).mp (by nlinarith [sq_nonneg x])
  have hs₁ : s ≤ 1 := (sq_le_one_iff₀ hs).mp (by nlinarith [sq_nonneg c])
  have hbabs : |c * z + s * x| ≤ 1 := (sq_le_one_iff_abs_le_one _).mp (rotated_sq_le hcs hxz)
  by_cases hzsmall : z ≤ s
  · have hb : biasEntropy (c * z + s * x) ≤ biasEntropy 0 := by
      rw [← bias_abs (c * z + s * x)]
      exact bias_antitone le_rfl (abs_nonneg _) hbabs
    have ha := bias_antitone hz hzsmall hs₁
    have hm := isMaxOn_iff.mp hmax s ⟨le_rfl, hs₁⟩
    rw [edge_at_s hc hcs] at hm
    linarith only [hb, ha, hm]
  · have hsz : s ≤ z := le_of_not_ge hzsmall
    let r := Real.sqrt (1 - z ^ 2)
    have hszsq : s ^ 2 ≤ z ^ 2 := (sq_le_sq₀ hs hz).mpr hsz
    have hr : 0 ≤ r := Real.sqrt_nonneg _
    have hr₂ : r ^ 2 = 1 - z ^ 2 := Real.sq_sqrt (by nlinarith [(sq_le_one_iff₀ hz).mpr hz₁])
    have hx : -r ≤ x := (abs_le_of_sq_le_sq' (by linarith only [hxz, hr₂]) hr).1
    have hv0 : 0 ≤ c * z - s * r := by
      apply sub_nonneg.mpr
      apply (sq_le_sq₀ (mul_nonneg hs hr) (mul_nonneg hc hz)).mp
      have hv : (c * z) ^ 2 - (s * r) ^ 2 = z ^ 2 - s ^ 2 := by
        calc
          _ = c ^ 2 * z ^ 2 - s ^ 2 * r ^ 2 := by ring
          _ = z ^ 2 - s ^ 2 := by
            rw [hr₂, show c ^ 2 = 1 - s ^ 2 by linarith]
            ring
      linarith only [hv, hszsq]
    have hvb : c * z - s * r ≤ c * z + s * x := by
      have h := mul_le_mul_of_nonneg_left hx hs
      linarith only [h]
    have hb₁ : c * z + s * x ≤ 1 := (le_abs_self _).trans hbabs
    have hb := bias_antitone hv0 hvb hb₁
    have hm := isMaxOn_iff.mp hmax z ⟨hsz, hz₁⟩
    change biasEntropy (c * z - s * r) - biasEntropy z ≤ candidate c s z₀ at hm
    linarith only [hb, hm]

private lemma state_bound {c s z₀ x z : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s)
    (hcs : c ^ 2 + s ^ 2 = 1) (hmax : IsMaxOn (candidate c s) (Set.Icc s 1) z₀)
    (hxz : x ^ 2 + z ^ 2 ≤ 1) :
    biasEntropy (c * z + s * x) - biasEntropy z ≤ candidate c s z₀ := by
  by_cases hz : 0 ≤ z
  · exact state_bound_nonneg hc hs hcs hmax hz hxz
  · have h := state_bound_nonneg hc hs hcs hmax (x := -x) (z := -z) (by linarith)
      (by simpa using hxz)
    simpa only [mul_neg, ← neg_add, bias_even] using h

private lemma effect_le {c s z₀ : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s)
    (hcs : c ^ 2 + s ^ 2 = 1) (hmax : IsMaxOn (candidate c s) (Set.Icc s 1) z₀)
    (e : Effect) (he : Positive e) : score c s e ≤ e.mass * candidate c s z₀ := by
  rcases e with ⟨m, x, y, z⟩
  obtain ⟨hm, hxyz⟩ := he
  change 0 ≤ m at hm
  change x ^ 2 + y ^ 2 + z ^ 2 ≤ m ^ 2 at hxyz
  by_cases hzero : m = 0
  · subst m
    have hx : x = 0 := by nlinarith [sq_nonneg y, sq_nonneg z]
    have hz : z = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    simp [score, hx, hz]
  · have hm' : 0 < m := lt_of_le_of_ne hm (Ne.symm hzero)
    have hstate : (x / m) ^ 2 + (z / m) ^ 2 ≤ 1 := by
      rw [show (x / m) ^ 2 + (z / m) ^ 2 = (x ^ 2 + z ^ 2) / m ^ 2 by ring]
      apply (div_le_iff₀ (sq_pos_of_pos hm')).mpr
      nlinarith [sq_nonneg y]
    have h := state_bound hc hs hcs hmax hstate
    change pairEntropy m (c * z + s * x) - pairEntropy m z ≤ m * candidate c s z₀
    have ha := pair_scale m (z / m)
    have hb := pair_scale m (c * (z / m) + s * (x / m))
    rw [show m * (z / m) = z by field_simp] at ha
    rw [show m * (c * (z / m) + s * (x / m)) = c * z + s * x by field_simp] at hb
    rw [ha, hb]
    have hmul := mul_le_mul_of_nonneg_left h hm
    linarith only [hmul]

private lemma partition_upper {c s z₀ : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s)
    (hcs : c ^ 2 + s ^ 2 = 1) (hmax : IsMaxOn (candidate c s) (Set.Icc s 1) z₀)
    (ι : Type) [Fintype ι] (a : ι → Effect) (ha : IsPartition a) :
    (∑ i, score c s (a i)) ≤ candidate c s z₀ := by
  calc
    _ ≤ ∑ i, (a i).mass * candidate c s z₀ :=
      Finset.sum_le_sum (fun i _ ↦ effect_le hc hs hcs hmax (a i) (ha.1 i))
    _ = _ := by rw [← Finset.sum_mul, ha.2.1, one_mul]

private lemma antipodal_partition {z : ℝ} (hz : 0 ≤ z) (hz₁ : z ≤ 1) :
    IsPartition (antipodal z) := by
  have hroot : (Real.sqrt (1 - z ^ 2)) ^ 2 = 1 - z ^ 2 :=
    Real.sq_sqrt (by nlinarith [(sq_le_one_iff₀ hz).mpr hz₁])
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [antipodal, Positive] <;> nlinarith only [hroot]
  · norm_num [antipodal, Fin.sum_univ_two]
  · simp [antipodal, Fin.sum_univ_two]; ring
  · simp [antipodal, Fin.sum_univ_two]
  · simp [antipodal, Fin.sum_univ_two]; ring

private lemma antipodal_attains (c s z : ℝ) :
    (∑ i, score c s (antipodal z i)) = candidate c s z := by
  let t := c * z - s * Real.sqrt (1 - z ^ 2)
  simp only [Fin.sum_univ_two]
  rw [show antipodal z 0 = ⟨1 / 2, -Real.sqrt (1 - z ^ 2) / 2, 0, z / 2⟩ by simp [antipodal],
    show antipodal z 1 = ⟨1 / 2, Real.sqrt (1 - z ^ 2) / 2, 0, -z / 2⟩ by simp [antipodal]]
  change (pairEntropy (1 / 2) (c * (z / 2) + s * (-Real.sqrt (1 - z ^ 2) / 2)) -
    pairEntropy (1 / 2) (z / 2)) +
    (pairEntropy (1 / 2) (c * (-z / 2) + s * (Real.sqrt (1 - z ^ 2) / 2)) -
      pairEntropy (1 / 2) (-z / 2)) = candidate c s z
  rw [show c * (z / 2) + s * (-Real.sqrt (1 - z ^ 2) / 2) = (1 / 2) * t by dsimp [t]; ring,
    show c * (-z / 2) + s * (Real.sqrt (1 - z ^ 2) / 2) = (1 / 2) * (-t) by dsimp [t]; ring,
    show z / 2 = (1 / 2) * z by ring, show -z / 2 = (1 / 2) * (-z) by ring]
  simp only [pair_scale, bias_even, candidate]
  change
    (Real.negMulLog (2 * (1 / 2)) / 2 + (1 / 2) * biasEntropy t -
      (Real.negMulLog (2 * (1 / 2)) / 2 + (1 / 2) * biasEntropy z)) +
      (Real.negMulLog (2 * (1 / 2)) / 2 + (1 / 2) * biasEntropy t -
        (Real.negMulLog (2 * (1 / 2)) / 2 + (1 / 2) * biasEntropy z)) =
      biasEntropy t - biasEntropy z
  ring

end QubitSubalgebraEntropy

open Matrix
open scoped BigOperators ComplexOrder

namespace QubitEntropyMatrix

open OMA.S_mo_508248

private lemma matrix_hermitian (e : Effect) : (blochMatrix e).IsHermitian := by
  show (blochMatrix e)ᴴ = blochMatrix e
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_re, Complex.conj_im] <;>
    norm_num [blochMatrix]

private lemma posSemidef_iff_trace_det {M : QubitMatrix} (hM : M.IsHermitian) :
    M.PosSemidef ↔ 0 ≤ M.trace.re ∧ 0 ≤ M.det.re := by
  have ht : M.trace.re = hM.eigenvalues 0 + hM.eigenvalues 1 := by
    rw [hM.trace_eq_sum_eigenvalues, Fin.sum_univ_two]
    simp
  have hd : M.det.re = hM.eigenvalues 0 * hM.eigenvalues 1 := by
    rw [hM.det_eq_prod_eigenvalues, Fin.prod_univ_two]
    simp
  rw [hM.posSemidef_iff_eigenvalues_nonneg, ht, hd]
  constructor
  · intro h
    have h₀ : 0 ≤ hM.eigenvalues 0 := h 0
    have h₁ : 0 ≤ hM.eigenvalues 1 := h 1
    exact ⟨add_nonneg h₀ h₁, mul_nonneg h₀ h₁⟩
  · intro h i
    have h₀ : 0 ≤ hM.eigenvalues 0 := by
      by_contra h₀
      have h₀' := lt_of_not_ge h₀
      have h₁' : 0 < hM.eigenvalues 1 := by linarith only [h.1, h₀']
      exact (not_lt_of_ge h.2) (mul_neg_of_neg_of_pos h₀' h₁')
    have h₁ : 0 ≤ hM.eigenvalues 1 := by
      by_contra h₁
      have h₁' := lt_of_not_ge h₁
      have h₀' : 0 < hM.eigenvalues 0 := by linarith only [h.1, h₁']
      exact (not_lt_of_ge h.2) (mul_neg_of_pos_of_neg h₀' h₁')
    fin_cases i
    · exact h₀
    · exact h₁

private lemma matrix_positive (e : Effect) : (blochMatrix e).PosSemidef ↔ Positive e := by
  have ht : (blochMatrix e).trace.re = 2 * e.mass := by
    norm_num [Matrix.trace, Fin.sum_univ_two, blochMatrix]
    ring
  have hd : (blochMatrix e).det.re = e.mass ^ 2 - (e.x ^ 2 + e.y ^ 2 + e.z ^ 2) := by
    norm_num [Matrix.det_fin_two, blochMatrix]
    ring
  rw [posSemidef_iff_trace_det (matrix_hermitian e), ht, hd, Positive]
  constructor <;> intro h <;> exact ⟨by linarith only [h.1], by linarith only [h.2]⟩

private noncomputable def matrixCoordinates (M : QubitMatrix) : Effect :=
  ⟨((M 0 0).re + (M 1 1).re) / 2, (M 0 1).re, -(M 0 1).im,
    ((M 0 0).re - (M 1 1).re) / 2⟩

private lemma matrix_reconstruction (M : QubitMatrix) (hM : M.IsHermitian) :
    blochMatrix (matrixCoordinates M) = M := by
  have h00 := congrArg (fun A : QubitMatrix ↦ (A 0 0).im) hM.eq
  have h11 := congrArg (fun A : QubitMatrix ↦ (A 1 1).im) hM.eq
  have h10re := congrArg (fun A : QubitMatrix ↦ (A 1 0).re) hM.eq
  have h10im := congrArg (fun A : QubitMatrix ↦ (A 1 0).im) hM.eq
  simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h00 h11 h10im
  simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_re] at h10re
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;> norm_num [blochMatrix, matrixCoordinates] <;> linarith

private lemma identity_coordinates {ι : Type} [Fintype ι] (a : ι → Effect) :
    (∑ i, blochMatrix (a i)) = 1 ↔
      (∑ i, (a i).mass) = 1 ∧ (∑ i, (a i).x) = 0 ∧
      (∑ i, (a i).y) = 0 ∧ (∑ i, (a i).z) = 0 := by
  constructor
  · intro h
    have h00 := congrArg (fun A : QubitMatrix ↦ (A 0 0).re) h
    have h11 := congrArg (fun A : QubitMatrix ↦ (A 1 1).re) h
    have h01re := congrArg (fun A : QubitMatrix ↦ (A 0 1).re) h
    have h01im := congrArg (fun A : QubitMatrix ↦ (A 0 1).im) h
    norm_num [Matrix.sum_apply, blochMatrix, Complex.re_sum, Complex.im_sum,
      Finset.sum_add_distrib, Finset.sum_neg_distrib] at h00 h11 h01re h01im
    exact ⟨by linarith only [h00, h11], h01re, by linarith only [h01im], by linarith only [h00, h11]⟩
  · rintro ⟨hm, hx, hy, hz⟩
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      norm_num [Matrix.sum_apply, blochMatrix, Complex.re_sum, Complex.im_sum, Finset.sum_add_distrib,
        Finset.sum_neg_distrib, hm, hx, hy, hz]

theorem matrix_partition_iff {ι : Type} [Fintype ι] (a : ι → Effect) :
    IsMatrixPartition (fun i ↦ blochMatrix (a i)) ↔ IsPartition a := by
  simp only [IsMatrixPartition, IsPartition, matrix_positive, identity_coordinates]

theorem axis_is_projective (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    axisProjector c s true + axisProjector c s false = 1 ∧
    ∀ p : Bool, (axisProjector c s p).PosSemidef ∧
      axisProjector c s p * axisProjector c s p = axisProjector c s p ∧
      (axisProjector c s p).trace = 1 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      norm_num [axisProjector, blochMatrix] <;> ring
  · intro p
    refine ⟨?_, ?_, ?_⟩
    · apply (matrix_positive _).mpr
      cases p <;> norm_num [Positive] <;> nlinarith only [hcs]
    · cases p <;> ext i j <;> fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
        norm_num [axisProjector, blochMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;>
        nlinarith only [hcs]
    · cases p <;> apply Complex.ext <;>
        norm_num [axisProjector, blochMatrix, Matrix.trace, Fin.sum_univ_two] <;> ring

theorem antipodal_projective {z : ℝ} (hz : 0 ≤ z) (hz₁ : z ≤ 1) (i : Fin 2) :
    blochMatrix (antipodal z i) * blochMatrix (antipodal z i) = blochMatrix (antipodal z i) ∧
    (blochMatrix (antipodal z i)).trace = 1 := by
  let r := Real.sqrt (1 - z ^ 2)
  have hr : r ^ 2 = 1 - z ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr ((sq_le_one_iff₀ hz).mpr hz₁))
  have hcs : z ^ 2 + (-r) ^ 2 = 1 := by nlinarith only [hr]
  have h := (axis_is_projective z (-r) hcs).2
  fin_cases i
  · simpa [axisProjector, antipodal, r] using (h true).2
  · simpa [axisProjector, antipodal, r] using (h false).2

private lemma axis_trace (c s : ℝ) (e : Effect) (p : Bool) :
    (Matrix.trace (axisProjector c s p * blochMatrix e)).re =
      e.mass + (if p then c * e.z + s * e.x else -(c * e.z + s * e.x)) := by
  cases p <;>
    norm_num [axisProjector, blochMatrix, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem score_eq_matrix (c s : ℝ) (e : Effect) :
    matrixScore c s (blochMatrix e) = score c s e := by
  simp [matrixScore, matrixPinchingEntropy, score, pairEntropy, axis_trace, sub_eq_add_neg]

theorem matrix_upper {c s z : ℝ} {ι : Type} [Fintype ι] (a : ι → QubitMatrix)
    (ha : IsMatrixPartition a)
    (bound : ∀ (b : ι → Effect), IsPartition b → (∑ i, score c s (b i)) ≤ candidate c s z) :
    (∑ i, matrixScore c s (a i)) ≤ candidate c s z := by
  let b : ι → Effect := fun i ↦ matrixCoordinates (a i)
  have hba : (fun i ↦ blochMatrix (b i)) = a :=
    funext fun i ↦ matrix_reconstruction (a i) (ha.1 i).isHermitian
  have hb : IsPartition b := (matrix_partition_iff b).mp (hba ▸ ha)
  rw [← hba]
  simpa only [score_eq_matrix] using bound b hb

theorem matrix_partition_attains {c s z : ℝ} (h : IsPartition (antipodal z))
    (hs : (∑ i, score c s (antipodal z i)) = candidate c s z) :
    IsMatrixPartition (fun i ↦ blochMatrix (antipodal z i)) ∧
      (∑ i, matrixScore c s (blochMatrix (antipodal z i))) = candidate c s z :=
  ⟨(matrix_partition_iff _).mpr h, by simpa only [score_eq_matrix] using hs⟩

end QubitEntropyMatrix

namespace QubitEntropyExample

private lemma scaled_entropy (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 250) :
    250 * Real.binEntropy (a / 250) = 250 * Real.log 250 - a * Real.log a - b * Real.log b := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  have h : 1 - a / 250 = b / 250 := by linarith only [hab]
  rw [h]
  unfold Real.negMulLog
  rw [Real.log_div (ne_of_gt ha) (by norm_num), Real.log_div (ne_of_gt hb) (by norm_num)]
  linear_combination (Real.log 250) * hab

theorem binary_example :
    Real.binEntropy (4 / 5) < Real.binEntropy (169 / 250) - Real.binEntropy (49 / 50) := by
  have hquantum := scaled_entropy 169 81 (by norm_num) (by norm_num) (by norm_num)
  have hwitness := scaled_entropy 245 5 (by norm_num) (by norm_num) (by norm_num)
  have hbaseline := scaled_entropy 200 50 (by norm_num) (by norm_num) (by norm_num)
  have hnat : (250 : ℕ)^250 * 169^169 * 81^81 < 245^245 * 5^5 * 200^200 * 50^50 := by
    norm_num
  have hreal : (250 : ℝ)^250 * 169^169 * 81^81 < 245^245 * 5^5 * 200^200 * 50^50 := by
    exact_mod_cast hnat
  have hlog := Real.log_lt_log (by positivity) hreal
  simp (disch := positivity) only [Real.log_mul, Real.log_pow, Nat.cast_ofNat] at hlog
  rw [show (200 / 250 : ℝ) = 4 / 5 by norm_num] at hbaseline
  rw [show (245 / 250 : ℝ) = 49 / 50 by norm_num] at hwitness
  linarith only [hquantum, hwitness, hbaseline, hlog]

end QubitEntropyExample

open OMA.S_mo_508248 QubitSubalgebraEntropy QubitEntropyMatrix QubitEntropyExample in
theorem OMA.solution : type_of% @OMA.S_mo_508248.main := by
  constructor
  · intro c s hc hs hcs
    refine ⟨axis_is_projective c s hcs, ?_⟩
    have hs₁ : s ≤ 1 := (sq_le_one_iff₀ hs).mp (by nlinarith [sq_nonneg c])
    have hcon : Continuous (candidate c s) := by
      unfold candidate biasEntropy
      fun_prop
    obtain ⟨z, hz, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hs₁) hcon.continuousOn
    have hz₀ : 0 ≤ z := hs.trans hz.1
    have hpair := matrix_partition_attains (antipodal_partition hz₀ hz.2) (antipodal_attains c s z)
    refine ⟨z, hz, hmax, ?_, hpair.1, antipodal_projective hz₀ hz.2, hpair.2⟩
    intro ι _ a ha
    exact matrix_upper a ha (partition_upper hc hs hcs hmax ι)
  · simp only [score_eq_matrix, antipodal_attains]
    unfold candidate biasEntropy
    have hroot : Real.sqrt (1 - (24 / 25 : ℝ) ^ 2) = 7 / 25 := by
      rw [show 1 - (24 / 25 : ℝ) ^ 2 = (7 / 25 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hroot]
    convert binary_example using 1
    norm_num
