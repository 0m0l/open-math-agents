import OMAStatements.S_mo_359838
import Mathlib

namespace OMA.P_mo_359838

open OMA.S_mo_359838
open scoped BigOperators

private noncomputable def mkVec {d : ℕ} (f : Fin d → ℝ) : Space d :=
  WithLp.toLp 2 f

private lemma mkVec_apply {d : ℕ} (f : Fin d → ℝ) (i : Fin d) :
    mkVec f i = f i := rfl

private lemma inner_eq_sum {d : ℕ} (x y : Space d) :
    inner ℝ x y = ∑ i : Fin d, x i * y i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_comm]

private lemma norm_sq_eq_sum {d : ℕ} (x : Space d) :
    ‖x‖ ^ 2 = ∑ i : Fin d, (x i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma norm_eq_one_of_sq {d : ℕ} {x : Space d} (h : ∑ i : Fin d, (x i) ^ 2 = 1) :
    ‖x‖ = 1 := by
  have hsq : ‖x‖ ^ 2 = 1 := by rw [norm_sq_eq_sum, h]
  nlinarith [norm_nonneg x]

private lemma normal_injective {d : ℕ} (P : Polytope d) : Function.Injective P.normal := by
  intro i j hij
  by_contra hne
  obtain ⟨x, hxi, hxj⟩ := P.irredundant i
  obtain ⟨y, hyj, hyi⟩ := P.irredundant j
  have h1 : P.offset i < P.offset j := by
    rw [← hxi, hij]
    exact hxj j (Ne.symm hne)
  have h2 : P.offset j < P.offset i := by
    rw [← hyj, ← hij]
    exact hyi i hne
  linarith

private lemma not_ray_in_carrier {d : ℕ} (P : Polytope d) {x v : Space d}
    (hv : v ≠ 0) (hx : x ∈ P.carrier) (hdir : ∀ i, inner ℝ (P.normal i) v ≤ 0) : False := by
  have hbdd := P.bounded
  rw [Metric.isBounded_iff_subset_closedBall (0 : Space d)] at hbdd
  obtain ⟨C, hC⟩ := hbdd
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  set t : ℝ := (|C| + ‖x‖ + 1) / ‖v‖
  have ht : 0 ≤ t := by positivity
  have hmem : x + t • v ∈ P.carrier := by
    intro i
    rw [inner_add_right, inner_smul_right]
    have h1 : inner ℝ (P.normal i) x ≤ P.offset i := hx i
    have h2 : t * inner ℝ (P.normal i) v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht (hdir i)
    linarith
  have hball : x + t • v ∈ Metric.closedBall (0 : Space d) C := hC hmem
  rw [Metric.mem_closedBall, dist_zero_right] at hball
  have htri : ‖t • v‖ - ‖x‖ ≤ ‖x + t • v‖ := by
    have h1 := norm_add_le (x + t • v) (-x)
    simp only [add_neg_cancel_comm, norm_neg] at h1
    linarith
  have htv : ‖t • v‖ = |C| + ‖x‖ + 1 := by
    rw [norm_smul, Real.norm_of_nonneg ht]
    dsimp [t]
    field_simp [hvpos.ne']
  have hle : C ≤ |C| := le_abs_self C
  linarith

private lemma polytope_one_m_eq_two (Q : Polytope 1) : Q.m = 2 := by
  have hvals : ∀ i : Fin Q.m, Q.normal i 0 = 1 ∨ Q.normal i 0 = -1 := by
    intro i
    have hsq : ‖Q.normal i‖ ^ 2 = 1 := by rw [Q.unit_normal i]; norm_num
    rw [norm_sq_eq_sum, Fin.sum_univ_one] at hsq
    have h0 : (Q.normal i 0 - 1) * (Q.normal i 0 + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp h0 with h | h
    · left; linarith
    · right; linarith
  have hinj : Function.Injective (fun i : Fin Q.m => Q.normal i 0) := by
    intro i j hij
    apply normal_injective Q
    ext k
    fin_cases k
    exact hij
  have hle : Q.m ≤ 2 := by
    let f : Fin Q.m → Bool := fun i => decide (Q.normal i 0 = 1)
    have hf : Function.Injective f := by
      intro i j hij
      apply hinj
      rcases hvals i with hi | hi <;> rcases hvals j with hj | hj
      · linarith
      · simp only [f, hi, hj] at hij; norm_num at hij
      · simp only [f, hi, hj] at hij; norm_num at hij
      · linarith
    have hc := Fintype.card_le_of_injective f hf
    simpa using hc
  have hne0 : Q.m ≠ 0 := by
    intro hm
    obtain ⟨x₀, hx₀⟩ := Q.has_interior
    have hx₀c : x₀ ∈ Q.carrier := fun i => le_of_lt (hx₀ i)
    let v : Space 1 := mkVec (fun _ => 1)
    have hv : v ≠ 0 := by
      intro h
      have : v 0 = 0 := by rw [h]; rfl
      norm_num [v, mkVec_apply] at this
    exact not_ray_in_carrier Q hv hx₀c fun i => Fin.elim0 (hm ▸ i)
  have hne1 : Q.m ≠ 1 := by
    intro hm
    obtain ⟨x₀, hx₀⟩ := Q.has_interior
    have hx₀c : x₀ ∈ Q.carrier := fun i => le_of_lt (hx₀ i)
    let i0 : Fin Q.m := ⟨0, by omega⟩
    let v : Space 1 := -Q.normal i0
    have hv : v ≠ 0 := by
      intro h
      have h1 : ‖v‖ = 0 := by rw [h, norm_zero]
      have h2 : ‖v‖ = 1 := by rw [norm_neg, Q.unit_normal i0]
      linarith
    refine not_ray_in_carrier Q hv hx₀c fun i => ?_
    have hi : i = i0 := by ext; omega
    subst hi
    rw [inner_neg_right, real_inner_self_eq_norm_sq, Q.unit_normal i0]
    norm_num
  omega

-- ============================================================
-- Part 1: Rational pentagon in ℝ² (proves d = 2 for arccos(-1/2))
-- ============================================================

private noncomputable def pentNormal (i : Fin 5) : Space 2 :=
  mkVec <| match i with
    | ⟨0, _⟩ => ![1, 0]
    | ⟨1, _⟩ => ![5 / 13, 12 / 13]
    | ⟨2, _⟩ => ![-4 / 5, 3 / 5]
    | ⟨3, _⟩ => ![-4 / 5, -3 / 5]
    | ⟨4, _⟩ => ![5 / 13, -12 / 13]

private lemma pentNormal_norm (i : Fin 5) : ‖pentNormal i‖ = 1 := by
  apply norm_eq_one_of_sq
  rw [Fin.sum_univ_two]
  fin_cases i <;> norm_num [pentNormal, mkVec_apply]

private lemma pentNormal_inner_lt (i j : Fin 5) (hij : i ≠ j) :
    inner ℝ (pentNormal i) (pentNormal j) ≤ 5 / 13 := by
  rw [inner_eq_sum, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp_all [pentNormal, mkVec_apply] <;> norm_num

private noncomputable def pentagon : Polytope 2 where
  m := 5
  normal := pentNormal
  offset := fun _ => 1
  unit_normal := pentNormal_norm
  bounded := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Space 2)]
    refine ⟨4, fun x hx => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have h0 : x 0 ≤ 1 := by
      have := hx 0
      rw [inner_eq_sum, Fin.sum_univ_two] at this
      simpa [pentNormal, mkVec_apply] using this
    have h2 : (-4 / 5 : ℝ) * x 0 + (3 / 5 : ℝ) * x 1 ≤ 1 := by
      have := hx 2
      rw [inner_eq_sum, Fin.sum_univ_two] at this
      simpa [pentNormal, mkVec_apply] using this
    have h3 : (-4 / 5 : ℝ) * x 0 + (-3 / 5 : ℝ) * x 1 ≤ 1 := by
      have := hx 3
      rw [inner_eq_sum, Fin.sum_univ_two] at this
      simpa [pentNormal, mkVec_apply] using this
    have hx0_lo : -5 / 4 ≤ x 0 := by linarith
    have hx1_hi : x 1 ≤ 3 := by linarith
    have hx1_lo : -3 ≤ x 1 := by linarith
    have hsq : ‖x‖ ^ 2 ≤ 4 ^ 2 := by
      rw [norm_sq_eq_sum, Fin.sum_univ_two]
      nlinarith
    nlinarith [norm_nonneg x]
  has_interior := ⟨0, fun i => by simp⟩
  irredundant := fun i => by
    refine ⟨pentNormal i, ?_, fun j hji => ?_⟩
    · rw [real_inner_self_eq_norm_sq, pentNormal_norm i]; norm_num
    · linarith [pentNormal_inner_lt j i hji]

private lemma pentagon_not_simplex : ¬ pentagon.IsSimplex := by
  change (5 : ℕ) ≠ 2 + 1
  omega

private lemma pentagon_not_prism : ¬ pentagon.IsPrism := by
  rintro ⟨Q, e, _⟩
  have hQ : Q.m = 2 := polytope_one_m_eq_two Q
  have hc := Fintype.card_congr e
  simp only [hQ, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool] at hc
  change (5 : ℕ) = 2 + 2 at hc
  omega

private lemma pentagon_angles (i j : Fin 5) (hadj : pentagon.Adjacent i j) :
    pentagon.dihedralAngle i j < Real.arccos (-(1 / (2 : ℝ))) := by
  unfold Polytope.dihedralAngle pentagon
  dsimp only
  have hle : inner ℝ (pentNormal i) (pentNormal j) ≤ 5 / 13 :=
    pentNormal_inner_lt i j hadj.1
  have hge : -1 ≤ inner ℝ (pentNormal i) (pentNormal j) := by
    have hcs := abs_real_inner_le_norm (pentNormal i) (pentNormal j)
    rw [pentNormal_norm i, pentNormal_norm j, mul_one] at hcs
    linarith [(abs_le.mp hcs).1]
  exact Real.arccos_lt_arccos (by norm_num) (by linarith) (by linarith)

-- ============================================================
-- Part 2: Tall (d-1)-cube pyramid in ℝᵈ for all d ≥ 3
-- ============================================================

private noncomputable def stdBasis {d : ℕ} (k : Fin d) : Space d :=
  mkVec (fun i => if i = k then 1 else 0)

private lemma inner_stdBasis_left {d : ℕ} (k : Fin d) (x : Space d) :
    inner ℝ (stdBasis k) x = x k := by
  rw [inner_eq_sum]
  simp [stdBasis, mkVec_apply]

private lemma inner_stdBasis_right {d : ℕ} (x : Space d) (k : Fin d) :
    inner ℝ x (stdBasis k) = x k := by
  rw [real_inner_comm, inner_stdBasis_left]

private lemma inner_stdBasis_stdBasis {d : ℕ} (k₁ k₂ : Fin d) :
    inner ℝ (stdBasis k₁) (stdBasis k₂) = if k₁ = k₂ then 1 else 0 := by
  rw [inner_stdBasis_left]
  simp [stdBasis, mkVec_apply, eq_comm]

private noncomputable def pyrNormal (d : ℕ) (hd : 3 ≤ d) (h : ℝ) (i : Fin (2 * d - 1)) : Space d :=
  let last : Fin d := ⟨d - 1, by omega⟩
  let s : ℝ := Real.sqrt (h ^ 2 + 1)
  if h0 : i.val = 0 then
    -stdBasis last
  else if h1 : i.val < d then
    (s⁻¹) • (h • stdBasis ⟨i.val - 1, by omega⟩ + stdBasis last)
  else
    (s⁻¹) • ((-h) • stdBasis ⟨i.val - d, by omega⟩ + stdBasis last)

private noncomputable def pyrOffset (d : ℕ) (h : ℝ) (i : Fin (2 * d - 1)) : ℝ :=
  if i.val = 0 then 0 else h / Real.sqrt (h ^ 2 + 1)

private lemma pyr_s_pos (h : ℝ) : 0 < Real.sqrt (h ^ 2 + 1) :=
  Real.sqrt_pos.mpr (by positivity)

private lemma pyrNormal_inner_base_of {d : ℕ} (hd : 3 ≤ d) (h : ℝ)
    {i : Fin (2 * d - 1)} (hi0 : i.val = 0) (x : Space d) :
    inner ℝ (pyrNormal d hd h i) x = -x ⟨d - 1, by omega⟩ := by
  unfold pyrNormal
  simp only [hi0, ↓reduceDIte, inner_neg_left, inner_stdBasis_left]

private lemma pyrNormal_inner_pos_of {d : ℕ} (hd : 3 ≤ d) (h : ℝ)
    {i : Fin (2 * d - 1)} (hi0 : i.val ≠ 0) (hi1 : i.val < d) (x : Space d) :
    inner ℝ (pyrNormal d hd h i) x =
      (h * x ⟨i.val - 1, by omega⟩ + x ⟨d - 1, by omega⟩) / Real.sqrt (h ^ 2 + 1) := by
  unfold pyrNormal
  simp only [hi0, hi1, ↓reduceDIte]
  rw [inner_smul_left, inner_add_left, inner_smul_left, inner_stdBasis_left, inner_stdBasis_left]
  simp [div_eq_inv_mul]

private lemma pyrNormal_inner_neg_of {d : ℕ} (hd : 3 ≤ d) (h : ℝ)
    {i : Fin (2 * d - 1)} (hi0 : i.val ≠ 0) (hi1 : ¬ i.val < d) (x : Space d) :
    inner ℝ (pyrNormal d hd h i) x =
      (-h * x ⟨i.val - d, by have := i.isLt; omega⟩ + x ⟨d - 1, by omega⟩) / Real.sqrt (h ^ 2 + 1) := by
  unfold pyrNormal
  simp only [hi0, hi1, ↓reduceDIte]
  rw [inner_smul_left, inner_add_left, inner_smul_left, inner_stdBasis_left, inner_stdBasis_left]
  simp [div_eq_inv_mul]

private lemma pyrOffset_base_of {d : ℕ} (h : ℝ) {i : Fin (2 * d - 1)} (hi0 : i.val = 0) :
    pyrOffset d h i = 0 := by
  unfold pyrOffset; simp [hi0]

private lemma pyrOffset_side_of {d : ℕ} (h : ℝ) {i : Fin (2 * d - 1)} (hi0 : i.val ≠ 0) :
    pyrOffset d h i = h / Real.sqrt (h ^ 2 + 1) := by
  unfold pyrOffset; simp [hi0]

private lemma pyrNormal_side_inner_calc {d : ℕ} (hd : 3 ≤ d) (h s1 s2 : ℝ) (k1 k2 : Fin d)
    (hk1 : k1 ≠ ⟨d - 1, by omega⟩) (hk2 : k2 ≠ ⟨d - 1, by omega⟩) :
    inner ℝ ((Real.sqrt (h ^ 2 + 1))⁻¹ • (s1 • stdBasis k1 + stdBasis ⟨d - 1, by omega⟩))
            ((Real.sqrt (h ^ 2 + 1))⁻¹ • (s2 • stdBasis k2 + stdBasis ⟨d - 1, by omega⟩)) =
      ((if k1 = k2 then s1 * s2 else 0) + 1) / (h ^ 2 + 1) := by
  have hs : 0 < Real.sqrt (h ^ 2 + 1) := pyr_s_pos h
  have hsq : (Real.sqrt (h ^ 2 + 1)) ^ 2 = h ^ 2 + 1 := Real.sq_sqrt (by positivity)
  rw [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_add_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    inner_stdBasis_stdBasis, inner_stdBasis_stdBasis, inner_stdBasis_stdBasis,
    inner_stdBasis_stdBasis]
  simp only [RCLike.conj_to_real, ite_true, hk1, hk2.symm, ite_false]
  split_ifs <;> (field_simp [hs.ne']; rw [hsq]; ring)

private lemma pyrNormal_norm (d : ℕ) (hd : 3 ≤ d) (h : ℝ) (i : Fin (2 * d - 1)) :
    ‖pyrNormal d hd h i‖ = 1 := by
  have hpos : 0 < h ^ 2 + 1 := by positivity
  have hnorm_sq : ‖pyrNormal d hd h i‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    unfold pyrNormal
    dsimp only
    split_ifs with h0 h1
    · rw [inner_neg_left, inner_neg_right, neg_neg, inner_stdBasis_stdBasis]; simp
    · have hne : (⟨i.val - 1, by omega⟩ : Fin d) ≠ ⟨d - 1, by omega⟩ := by
        intro heq; have := congrArg Fin.val heq; dsimp at this; omega
      rw [pyrNormal_side_inner_calc hd h h h _ _ hne hne]
      simp only [ite_true]
      field_simp [hpos.ne']
    · have hi_lt := i.isLt
      have hne : (⟨i.val - d, by omega⟩ : Fin d) ≠ ⟨d - 1, by omega⟩ := by
        intro heq; have := congrArg Fin.val heq; dsimp at this; omega
      rw [pyrNormal_side_inner_calc hd h (-h) (-h) _ _ hne hne]
      simp only [ite_true]
      field_simp [hpos.ne']
  nlinarith [norm_nonneg (pyrNormal d hd h i)]

private lemma pyrNormal_last_coord_side {d : ℕ} (hd : 3 ≤ d) (h : ℝ)
    {i : Fin (2 * d - 1)} (hi0 : i.val ≠ 0) :
    pyrNormal d hd h i ⟨d - 1, by omega⟩ = 1 / Real.sqrt (h ^ 2 + 1) := by
  rw [← inner_stdBasis_right]
  by_cases hi1 : i.val < d
  · rw [pyrNormal_inner_pos_of hd h hi0 hi1]
    simp [stdBasis, mkVec_apply, show (i.val - 1 : ℕ) ≠ d - 1 by omega]
  · have hi_lt := i.isLt
    rw [pyrNormal_inner_neg_of hd h hi0 hi1]
    simp [stdBasis, mkVec_apply, show (i.val - d : ℕ) ≠ d - 1 by omega]

private lemma pyrNormal_inner_le (d : ℕ) (hd : 3 ≤ d) (h : ℝ) (hh : 1 ≤ h)
    (i j : Fin (2 * d - 1)) (hij : i ≠ j) :
    inner ℝ (pyrNormal d hd h i) (pyrNormal d hd h j) ≤ 1 / (h ^ 2 + 1) := by
  have hs : 0 < Real.sqrt (h ^ 2 + 1) := pyr_s_pos h
  have hpos_den : 0 < h ^ 2 + 1 := by positivity
  by_cases hi0 : i.val = 0
  · have hj0 : j.val ≠ 0 := fun h' => hij (Fin.ext (hi0.trans h'.symm))
    rw [pyrNormal_inner_base_of hd h hi0, pyrNormal_last_coord_side hd h hj0]
    have h1 : 0 ≤ 1 / Real.sqrt (h ^ 2 + 1) := div_nonneg zero_le_one hs.le
    have h2 : 0 ≤ 1 / (h ^ 2 + 1) := div_nonneg zero_le_one hpos_den.le
    linarith
  · by_cases hj0 : j.val = 0
    · rw [real_inner_comm, pyrNormal_inner_base_of hd h hj0, pyrNormal_last_coord_side hd h hi0]
      have h1 : 0 ≤ 1 / Real.sqrt (h ^ 2 + 1) := div_nonneg zero_le_one hs.le
      have h2 : 0 ≤ 1 / (h ^ 2 + 1) := div_nonneg zero_le_one hpos_den.le
      linarith
    · have hi_lt := i.isLt
      have hj_lt := j.isLt
      unfold pyrNormal
      dsimp only
      simp only [hi0, hj0, ↓reduceDIte]
      split_ifs with hi1 hj1 hj2
      · rw [pyrNormal_side_inner_calc hd h h h ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩
          (by intro he; have := congrArg Fin.val he; dsimp at this; omega)
          (by intro he; have := congrArg Fin.val he; dsimp at this; omega)]
        have hne : (⟨i.val - 1, by omega⟩ : Fin d) ≠ ⟨j.val - 1, by omega⟩ := by
          intro he; apply hij; apply Fin.ext; have := congrArg Fin.val he; dsimp at this; omega
        simp [hne]
      · rw [pyrNormal_side_inner_calc hd h h (-h) ⟨i.val - 1, by omega⟩ ⟨j.val - d, by omega⟩
          (by intro he; have := congrArg Fin.val he; dsimp at this; omega)
          (by intro he; have := congrArg Fin.val he; dsimp at this; omega)]
        split_ifs
        · apply div_le_div_of_nonneg_right _ hpos_den.le; nlinarith
        · simp
      · rw [pyrNormal_side_inner_calc hd h (-h) h ⟨i.val - d, by omega⟩ ⟨j.val - 1, by omega⟩
          (by intro he; have := congrArg Fin.val he; dsimp at this; omega)
          (by intro he; have := congrArg Fin.val he; dsimp at this; omega)]
        split_ifs
        · apply div_le_div_of_nonneg_right _ hpos_den.le; nlinarith
        · simp
      · rw [pyrNormal_side_inner_calc hd h (-h) (-h) ⟨i.val - d, by omega⟩ ⟨j.val - d, by omega⟩
          (by intro he; have := congrArg Fin.val he; dsimp at this; omega)
          (by intro he; have := congrArg Fin.val he; dsimp at this; omega)]
        have hne : (⟨i.val - d, by omega⟩ : Fin d) ≠ ⟨j.val - d, by omega⟩ := by
          intro he; apply hij; apply Fin.ext; have := congrArg Fin.val he; dsimp at this; omega
        simp [hne]

private noncomputable def pyramid (d : ℕ) (hd : 3 ≤ d) (h : ℝ) (hh : 1 ≤ h) : Polytope d where
  m := 2 * d - 1
  normal := pyrNormal d hd h
  offset := pyrOffset d h
  unit_normal := pyrNormal_norm d hd h
  bounded := by
    have hs : 0 < Real.sqrt (h ^ 2 + 1) := pyr_s_pos h
    have hhpos : 0 < h := by linarith
    rw [Metric.isBounded_iff_subset_closedBall (0 : Space d)]
    refine ⟨(d : ℝ) * h, fun x hx => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hlast_ge : 0 ≤ x ⟨d - 1, by omega⟩ := by
      have h0 := hx ⟨0, by omega⟩
      rw [pyrNormal_inner_base_of hd h rfl, pyrOffset_base_of h rfl] at h0
      linarith
    have hcoord_bound : ∀ r : Fin d, |x r| ≤ h := by
      intro r
      have hr_lt := r.isLt
      by_cases hr : r.val = d - 1
      · have hreq : r = ⟨d - 1, by omega⟩ := Fin.ext hr
        rw [hreq]
        have hp := hx ⟨1, by omega⟩
        have hn := hx ⟨d, by omega⟩
        rw [pyrNormal_inner_pos_of hd h (by simp) (by dsimp; omega),
          pyrOffset_side_of h (by simp)] at hp
        rw [pyrNormal_inner_neg_of hd h (by dsimp; omega) (by dsimp; omega),
          pyrOffset_side_of h (by dsimp; omega)] at hn
        have hp2 : h * x ⟨0, by omega⟩ + x ⟨d - 1, by omega⟩ ≤ h := by
          simpa using (div_le_div_iff_of_pos_right hs).mp hp
        have hn2 : -h * x ⟨0, by omega⟩ + x ⟨d - 1, by omega⟩ ≤ h := by
          simpa using (div_le_div_iff_of_pos_right hs).mp hn
        rw [abs_of_nonneg hlast_ge]
        linarith
      · have hp := hx ⟨r.val + 1, by omega⟩
        have hn := hx ⟨d + r.val, by omega⟩
        rw [pyrNormal_inner_pos_of hd h (by dsimp; omega) (by dsimp; omega),
          pyrOffset_side_of h (by dsimp; omega)] at hp
        rw [pyrNormal_inner_neg_of hd h (by dsimp; omega) (by dsimp; omega),
          pyrOffset_side_of h (by dsimp; omega)] at hn
        have hr1 : (⟨r.val + 1 - 1, by omega⟩ : Fin d) = r := Fin.ext (by dsimp)
        have hr2 : (⟨d + r.val - d, by omega⟩ : Fin d) = r := Fin.ext (by dsimp; omega)
        simp only [hr1] at hp
        simp only [hr2] at hn
        have hp2 : h * x r + x ⟨d - 1, by omega⟩ ≤ h := (div_le_div_iff_of_pos_right hs).mp hp
        have hn2 : -h * x r + x ⟨d - 1, by omega⟩ ≤ h := (div_le_div_iff_of_pos_right hs).mp hn
        have hx1 : x r ≤ 1 := by nlinarith
        have hx2 : -1 ≤ x r := by nlinarith
        rw [abs_le]
        constructor <;> linarith
    have hsq : ‖x‖ ^ 2 ≤ ((d : ℝ) * h) ^ 2 := by
      rw [norm_sq_eq_sum]
      have h1 : ∑ r : Fin d, (x r) ^ 2 ≤ ∑ _r : Fin d, h ^ 2 := by
        refine Finset.sum_le_sum fun r _ => ?_
        have := hcoord_bound r
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) this 2
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
      nlinarith [sq_nonneg h]
    have hd_nonneg : 0 ≤ (d : ℝ) * h := by positivity
    nlinarith [norm_nonneg x]
  has_interior := by
    have hs : 0 < Real.sqrt (h ^ 2 + 1) := pyr_s_pos h
    have hhpos : 0 < h := by linarith
    refine ⟨(h / 2) • stdBasis ⟨d - 1, by omega⟩, fun i => ?_⟩
    have hi_lt := i.isLt
    by_cases hi0 : i.val = 0
    · rw [pyrNormal_inner_base_of hd h hi0, pyrOffset_base_of h hi0]
      simp only [PiLp.smul_apply, smul_eq_mul, stdBasis, mkVec_apply, ite_true]
      linarith
    · by_cases hi1 : i.val < d
      · rw [pyrNormal_inner_pos_of hd h hi0 hi1, pyrOffset_side_of h hi0]
        have hc1 : ((h / 2) • stdBasis (⟨d - 1, by omega⟩ : Fin d)) ⟨i.val - 1, by omega⟩ = 0 := by
          simp [stdBasis, mkVec_apply, show (i.val - 1 : ℕ) ≠ d - 1 by omega]
        have hc2 : ((h / 2) • stdBasis (⟨d - 1, by omega⟩ : Fin d)) ⟨d - 1, by omega⟩ = h / 2 := by
          simp [stdBasis, mkVec_apply]
        rw [hc1, hc2]
        exact (div_lt_div_iff_of_pos_right hs).mpr (by linarith)
      · rw [pyrNormal_inner_neg_of hd h hi0 hi1, pyrOffset_side_of h hi0]
        have hc1 : ((h / 2) • stdBasis (⟨d - 1, by omega⟩ : Fin d)) ⟨i.val - d, by omega⟩ = 0 := by
          simp [stdBasis, mkVec_apply, show (i.val - d : ℕ) ≠ d - 1 by omega]
        have hc2 : ((h / 2) • stdBasis (⟨d - 1, by omega⟩ : Fin d)) ⟨d - 1, by omega⟩ = h / 2 := by
          simp [stdBasis, mkVec_apply]
        rw [hc1, hc2]
        exact (div_lt_div_iff_of_pos_right hs).mpr (by linarith)
  irredundant := fun i => by
    have hs : 0 < Real.sqrt (h ^ 2 + 1) := pyr_s_pos h
    have hhpos : 0 < h := by linarith
    have hi_lt := i.isLt
    by_cases hi0 : i.val = 0
    · refine ⟨0, ?_, fun j hji => ?_⟩
      · rw [inner_zero_right, pyrOffset_base_of h hi0]
      · have hj0 : j.val ≠ 0 := fun h' => hji (Fin.ext (h'.trans hi0.symm))
        rw [inner_zero_right, pyrOffset_side_of h hj0]
        exact div_pos hhpos hs
    · by_cases hi1 : i.val < d
      · set k : ℕ := i.val - 1
        set x : Space d := (1 / 2 : ℝ) • stdBasis ⟨k, by omega⟩ + (h / 2) • stdBasis ⟨d - 1, by omega⟩
        have hx_coord : ∀ r : Fin d, x r =
            (if r.val = k then (1 / 2 : ℝ) else 0) + (if r.val = d - 1 then h / 2 else 0) := by
          intro r
          simp only [x, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, stdBasis, mkVec_apply, Fin.ext_iff]
          split_ifs <;> ring
        refine ⟨x, ?_, fun j hji => ?_⟩
        · rw [pyrNormal_inner_pos_of hd h hi0 hi1, pyrOffset_side_of h hi0, hx_coord, hx_coord]
          simp only [show i.val - 1 = k from rfl, ite_true, show d - 1 ≠ k by omega,
            show k ≠ d - 1 by omega, ite_false]
          ring
        · have hj_lt := j.isLt
          by_cases hj0 : j.val = 0
          · rw [pyrNormal_inner_base_of hd h hj0, pyrOffset_base_of h hj0, hx_coord]
            simp only [show d - 1 ≠ k by omega, ite_false, ite_true]
            linarith
          · by_cases hj1 : j.val < d
            · have hkne : j.val - 1 ≠ k := by
                intro heq; apply hji; apply Fin.ext; omega
              rw [pyrNormal_inner_pos_of hd h hj0 hj1, pyrOffset_side_of h hj0, hx_coord, hx_coord]
              simp only [hkne, show j.val - 1 ≠ d - 1 by omega, show d - 1 ≠ k by omega, ite_false, ite_true]
              exact (div_lt_div_iff_of_pos_right hs).mpr (by linarith)
            · rw [pyrNormal_inner_neg_of hd h hj0 hj1, pyrOffset_side_of h hj0, hx_coord, hx_coord]
              simp only [show j.val - d ≠ d - 1 by omega, show d - 1 ≠ k by omega, ite_false, ite_true]
              split_ifs <;> exact (div_lt_div_iff_of_pos_right hs).mpr (by linarith)
      · set k : ℕ := i.val - d
        set x : Space d := (-1 / 2 : ℝ) • stdBasis ⟨k, by omega⟩ + (h / 2) • stdBasis ⟨d - 1, by omega⟩
        have hx_coord : ∀ r : Fin d, x r =
            (if r.val = k then (-1 / 2 : ℝ) else 0) + (if r.val = d - 1 then h / 2 else 0) := by
          intro r
          simp only [x, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, stdBasis, mkVec_apply, Fin.ext_iff]
          split_ifs <;> ring
        refine ⟨x, ?_, fun j hji => ?_⟩
        · rw [pyrNormal_inner_neg_of hd h hi0 hi1, pyrOffset_side_of h hi0, hx_coord, hx_coord]
          simp only [show i.val - d = k from rfl, ite_true, show d - 1 ≠ k by omega,
            show k ≠ d - 1 by omega, ite_false]
          ring
        · have hj_lt := j.isLt
          by_cases hj0 : j.val = 0
          · rw [pyrNormal_inner_base_of hd h hj0, pyrOffset_base_of h hj0, hx_coord]
            simp only [show d - 1 ≠ k by omega, ite_false, ite_true]
            linarith
          · by_cases hj1 : j.val < d
            · rw [pyrNormal_inner_pos_of hd h hj0 hj1, pyrOffset_side_of h hj0, hx_coord, hx_coord]
              simp only [show j.val - 1 ≠ d - 1 by omega, show d - 1 ≠ k by omega, ite_false, ite_true]
              split_ifs <;> exact (div_lt_div_iff_of_pos_right hs).mpr (by linarith)
            · have hkne : j.val - d ≠ k := by
                intro heq; apply hji; apply Fin.ext; omega
              rw [pyrNormal_inner_neg_of hd h hj0 hj1, pyrOffset_side_of h hj0, hx_coord, hx_coord]
              simp only [hkne, show j.val - d ≠ d - 1 by omega, show d - 1 ≠ k by omega, ite_false, ite_true]
              exact (div_lt_div_iff_of_pos_right hs).mpr (by linarith)

private lemma pyramid_facets_meet (d : ℕ) (hd : 3 ≤ d) (h : ℝ) (hh : 1 ≤ h)
    (i j : Fin (pyramid d hd h hh).m) :
    ∃ x ∈ (pyramid d hd h hh).carrier,
      x ∈ (pyramid d hd h hh).facet i ∧ x ∈ (pyramid d hd h hh).facet j := by
  have hs : 0 < Real.sqrt (h ^ 2 + 1) := pyr_s_pos h
  have hhpos : 0 < h := by linarith
  have hm_eq : (pyramid d hd h hh).m = 2 * d - 1 := rfl
  let zeroIdx : Fin (pyramid d hd h hh).m := ⟨0, by rw [hm_eq]; omega⟩
  have hapex_car : h • stdBasis (⟨d - 1, by omega⟩ : Fin d) ∈ (pyramid d hd h hh).carrier := by
    intro r
    have hr_lt : r.val < 2 * d - 1 := by simpa only [hm_eq] using r.isLt
    change inner ℝ (pyrNormal d hd h r) _ ≤ pyrOffset d h r
    by_cases hr0 : r.val = 0
    · rw [pyrNormal_inner_base_of hd h hr0, pyrOffset_base_of h hr0]
      simp [stdBasis, mkVec_apply]; linarith
    · by_cases hr1 : r.val < d
      · rw [pyrNormal_inner_pos_of hd h hr0 hr1, pyrOffset_side_of h hr0]
        simp [stdBasis, mkVec_apply, show (r.val - 1 : ℕ) ≠ d - 1 by omega]
      · rw [pyrNormal_inner_neg_of hd h hr0 hr1, pyrOffset_side_of h hr0]
        simp [stdBasis, mkVec_apply, show (r.val - d : ℕ) ≠ d - 1 by omega]
  have hapex_side : ∀ r : Fin (pyramid d hd h hh).m, r.val ≠ 0 →
      h • stdBasis (⟨d - 1, by omega⟩ : Fin d) ∈ (pyramid d hd h hh).facet r := by
    intro r hr0
    have hr_lt : r.val < 2 * d - 1 := by simpa only [hm_eq] using r.isLt
    refine ⟨hapex_car, ?_⟩
    change inner ℝ (pyrNormal d hd h r) _ = pyrOffset d h r
    by_cases hr1 : r.val < d
    · rw [pyrNormal_inner_pos_of hd h hr0 hr1, pyrOffset_side_of h hr0]
      simp [stdBasis, mkVec_apply, show (r.val - 1 : ℕ) ≠ d - 1 by omega]
    · rw [pyrNormal_inner_neg_of hd h hr0 hr1, pyrOffset_side_of h hr0]
      simp [stdBasis, mkVec_apply, show (r.val - d : ℕ) ≠ d - 1 by omega]
  have hbase_side : ∀ r : Fin (pyramid d hd h hh).m, r.val ≠ 0 →
      ∃ x ∈ (pyramid d hd h hh).carrier,
        x ∈ (pyramid d hd h hh).facet zeroIdx ∧ x ∈ (pyramid d hd h hh).facet r := by
    intro r hr0
    have hr_lt : r.val < 2 * d - 1 := by simpa only [hm_eq] using r.isLt
    by_cases hr1 : r.val < d
    · set k : ℕ := r.val - 1
      set x : Space d := stdBasis ⟨k, by omega⟩
      have hxcar : x ∈ (pyramid d hd h hh).carrier := by
        intro q
        have hq_lt : q.val < 2 * d - 1 := by simpa only [hm_eq] using q.isLt
        change inner ℝ (pyrNormal d hd h q) x ≤ pyrOffset d h q
        by_cases hq0 : q.val = 0
        · rw [pyrNormal_inner_base_of hd h hq0, pyrOffset_base_of h hq0]
          simp [x, stdBasis, mkVec_apply, show d - 1 ≠ k by omega]
        · by_cases hq1 : q.val < d
          · rw [pyrNormal_inner_pos_of hd h hq0 hq1, pyrOffset_side_of h hq0]
            simp only [x, stdBasis, mkVec_apply, Fin.ext_iff, show d - 1 ≠ k by omega, ite_false, add_zero]
            apply div_le_div_of_nonneg_right _ hs.le
            split_ifs <;> linarith
          · rw [pyrNormal_inner_neg_of hd h hq0 hq1, pyrOffset_side_of h hq0]
            simp only [x, stdBasis, mkVec_apply, Fin.ext_iff, show d - 1 ≠ k by omega, ite_false, add_zero]
            apply div_le_div_of_nonneg_right _ hs.le
            split_ifs <;> linarith
      refine ⟨x, hxcar, ⟨hxcar, ?_⟩, ⟨hxcar, ?_⟩⟩
      · change inner ℝ (pyrNormal d hd h ⟨0, by omega⟩) x = pyrOffset d h ⟨0, by omega⟩
        rw [pyrNormal_inner_base_of hd h rfl, pyrOffset_base_of h rfl]
        simp [x, stdBasis, mkVec_apply, show d - 1 ≠ k by omega]
      · change inner ℝ (pyrNormal d hd h r) x = pyrOffset d h r
        rw [pyrNormal_inner_pos_of hd h hr0 hr1, pyrOffset_side_of h hr0]
        simp only [x, stdBasis, mkVec_apply, Fin.ext_iff, show r.val - 1 = k from rfl,
          ite_true, show d - 1 ≠ k by omega, ite_false]
        ring
    · set k : ℕ := r.val - d
      set x : Space d := -stdBasis ⟨k, by omega⟩
      have hxcar : x ∈ (pyramid d hd h hh).carrier := by
        intro q
        have hq_lt : q.val < 2 * d - 1 := by simpa only [hm_eq] using q.isLt
        change inner ℝ (pyrNormal d hd h q) x ≤ pyrOffset d h q
        by_cases hq0 : q.val = 0
        · rw [pyrNormal_inner_base_of hd h hq0, pyrOffset_base_of h hq0]
          simp [x, stdBasis, mkVec_apply, show d - 1 ≠ k by omega]
        · by_cases hq1 : q.val < d
          · rw [pyrNormal_inner_pos_of hd h hq0 hq1, pyrOffset_side_of h hq0]
            simp only [x, PiLp.neg_apply, stdBasis, mkVec_apply, Fin.ext_iff,
              show d - 1 ≠ k by omega, ite_false, neg_zero, add_zero]
            apply div_le_div_of_nonneg_right _ hs.le
            split_ifs <;> linarith
          · rw [pyrNormal_inner_neg_of hd h hq0 hq1, pyrOffset_side_of h hq0]
            simp only [x, PiLp.neg_apply, stdBasis, mkVec_apply, Fin.ext_iff,
              show d - 1 ≠ k by omega, ite_false, neg_zero, add_zero]
            apply div_le_div_of_nonneg_right _ hs.le
            split_ifs <;> linarith
      refine ⟨x, hxcar, ⟨hxcar, ?_⟩, ⟨hxcar, ?_⟩⟩
      · change inner ℝ (pyrNormal d hd h ⟨0, by omega⟩) x = pyrOffset d h ⟨0, by omega⟩
        rw [pyrNormal_inner_base_of hd h rfl, pyrOffset_base_of h rfl]
        simp [x, stdBasis, mkVec_apply, show d - 1 ≠ k by omega]
      · change inner ℝ (pyrNormal d hd h r) x = pyrOffset d h r
        rw [pyrNormal_inner_neg_of hd h hr0 hr1, pyrOffset_side_of h hr0]
        simp only [x, PiLp.neg_apply, stdBasis, mkVec_apply, Fin.ext_iff, show r.val - d = k from rfl,
          ite_true, show d - 1 ≠ k by omega, ite_false]
        ring
  by_cases hi0 : i.val = 0
  · have hi_eq : i = zeroIdx := Fin.ext hi0
    by_cases hj0 : j.val = 0
    · have hj_eq : j = zeroIdx := Fin.ext hj0
      rw [hi_eq, hj_eq]
      obtain ⟨x, hx1, hx2⟩ := (pyramid d hd h hh).irredundant zeroIdx
      have hxcar : x ∈ (pyramid d hd h hh).carrier := fun r => by
        by_cases h' : r = zeroIdx
        · rw [h']; exact le_of_eq hx1
        · exact le_of_lt (hx2 r h')
      exact ⟨x, hxcar, ⟨hxcar, hx1⟩, ⟨hxcar, hx1⟩⟩
    · rw [hi_eq]
      exact hbase_side j hj0
  · by_cases hj0 : j.val = 0
    · have hj_eq : j = zeroIdx := Fin.ext hj0
      rw [hj_eq]
      obtain ⟨x, hxcar, h0, hi⟩ := hbase_side i hi0
      exact ⟨x, hxcar, hi, h0⟩
    · exact ⟨h • stdBasis ⟨d - 1, by omega⟩, hapex_car, hapex_side i hi0, hapex_side j hj0⟩

private lemma pyramid_not_simplex (d : ℕ) (hd : 3 ≤ d) (h : ℝ) (hh : 1 ≤ h) :
    ¬ (pyramid d hd h hh).IsSimplex := by
  change (2 * d - 1 : ℕ) ≠ d + 1
  omega

private lemma pyramid_not_prism (d : ℕ) (hd : 3 ≤ d) (h : ℝ) (hh : 1 ≤ h) :
    ¬ (pyramid d hd h hh).IsPrism := by
  rintro ⟨Q, e, he⟩
  set i0 : Fin (pyramid d hd h hh).m := e.symm (Sum.inr false)
  set i1 : Fin (pyramid d hd h hh).m := e.symm (Sum.inr true)
  obtain ⟨x, hxcar, hx0, hx1⟩ := pyramid_facets_meet d hd h hh i0 i1
  have hS : ∃ x ∈ (pyramid d hd h hh).carrier, ∀ i ∈ ({i0, i1} : Finset _),
      x ∈ (pyramid d hd h hh).facet i := by
    refine ⟨x, hxcar, fun i hi => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> assumption
  have hbad := (he {i0, i1}).mp hS
  exact hbad.1 ⟨Finset.mem_insert_self i0 {i1},
    Finset.mem_insert_of_mem (Finset.mem_singleton_self i1)⟩

private lemma arccos_bound_strong (d : ℕ) (hd : 3 ≤ d) :
    Real.arccos (-(1 / ((3 * (d : ℝ)) ^ 2 + 1))) <
      (Real.pi + Real.arccos (-(1 / (d : ℝ)))) / 3 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hinv_le : (1 : ℝ) / (d : ℝ) ≤ 1 := by
    rw [div_le_one hd_pos]; linarith
  have hconv : ∀ x : ℝ, Real.arccos (-x) = Real.pi / 2 + Real.arcsin x := by
    intro x
    rw [Real.arccos, Real.arcsin_neg]
    ring
  rw [hconv, hconv]
  suffices hlt : Real.arcsin (1 / ((3 * (d : ℝ)) ^ 2 + 1)) < Real.arcsin (1 / (d : ℝ)) / 3 by
    linarith
  set β : ℝ := Real.arcsin (1 / (d : ℝ)) / 3
  have hβ_pos : 0 < β := by
    have : 0 < Real.arcsin (1 / (d : ℝ)) := Real.arcsin_pos.mpr (by positivity)
    dsimp only [β]; linarith
  have hβ_le : β ≤ Real.pi / 2 := by
    have : Real.arcsin (1 / (d : ℝ)) ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
    dsimp only [β]; linarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ_pos (by linarith [Real.pi_pos])
  have hsin3 : Real.sin (3 * β) = 1 / (d : ℝ) := by
    have : 3 * β = Real.arcsin (1 / (d : ℝ)) := by ring
    rw [this, Real.sin_arcsin (by linarith [div_nonneg zero_le_one hd_pos.le]) hinv_le]
  have hsin_gt : 1 / (3 * (d : ℝ)) < Real.sin β := by
    have htriple : Real.sin (3 * β) = 3 * Real.sin β - 4 * Real.sin β ^ 3 := Real.sin_three_mul β
    have hcube : 0 < Real.sin β ^ 3 := pow_pos hsin_pos 3
    have : 1 / (d : ℝ) < 3 * Real.sin β := by linarith
    have : 1 / (3 * (d : ℝ)) = (1 / (d : ℝ)) / 3 := by ring
    linarith
  have hfrac_lt : 1 / ((3 * (d : ℝ)) ^ 2 + 1) < Real.sin β := by
    have h1 : 1 / ((3 * (d : ℝ)) ^ 2 + 1) < 1 / (3 * (d : ℝ)) := by
      apply one_div_lt_one_div_of_lt (by positivity)
      nlinarith
    linarith
  have hsin_le1 : Real.sin β ≤ 1 := Real.sin_le_one β
  have harc : Real.arcsin (Real.sin β) = β := Real.arcsin_sin (by linarith [Real.pi_pos]) hβ_le
  rw [← harc]
  have hfrac_nonneg : 0 ≤ 1 / ((3 * (d : ℝ)) ^ 2 + 1) := by positivity
  exact Real.arcsin_lt_arcsin (by linarith) hfrac_lt hsin_le1

private lemma strong_lt_weak (d : ℕ) (hd : 2 ≤ d) :
    (Real.pi + Real.arccos (-(1 / (d : ℝ)))) / 3 < Real.arccos (-(1 / (d : ℝ))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hinv_pos : (0 : ℝ) < 1 / (d : ℝ) := by positivity
  have hinv_le : (1 : ℝ) / (d : ℝ) ≤ 1 := by
    rw [div_le_one hd_pos]
    exact_mod_cast (by omega : 1 ≤ d)
  have hgt : Real.pi / 2 < Real.arccos (-(1 / (d : ℝ))) := by
    rw [← Real.arccos_zero]
    exact Real.arccos_lt_arccos (by linarith) (by linarith) (by norm_num)
  linarith

private lemma pyramid_angles_strong (d : ℕ) (hd : 3 ≤ d) :
    let h : ℝ := 3 * (d : ℝ)
    let hh : 1 ≤ h := by
      have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    ∀ i j, (pyramid d hd h hh).Adjacent i j →
      (pyramid d hd h hh).dihedralAngle i j <
        (Real.pi + Real.arccos (-(1 / (d : ℝ)))) / 3 := by
  intro h hh i j hadj
  unfold Polytope.dihedralAngle pyramid
  dsimp only
  have hle : inner ℝ (pyrNormal d hd h i) (pyrNormal d hd h j) ≤ 1 / (h ^ 2 + 1) :=
    pyrNormal_inner_le d hd h hh i j hadj.1
  have harc_le : Real.arccos (-(inner ℝ (pyrNormal d hd h i) (pyrNormal d hd h j))) ≤
      Real.arccos (-(1 / (h ^ 2 + 1))) :=
    Real.arccos_le_arccos (by linarith)
  exact lt_of_le_of_lt harc_le (arccos_bound_strong d hd)

-- ============================================================
-- Part 3: d = 2 impossibility for (π + arccos(-1/2)) / 3 = 5π/9
-- ============================================================

private noncomputable def unitVec2 (θ : ℝ) : Space 2 :=
  mkVec ![Real.cos θ, Real.sin θ]

private lemma unitVec2_zero (θ : ℝ) : unitVec2 θ 0 = Real.cos θ := rfl
private lemma unitVec2_one (θ : ℝ) : unitVec2 θ 1 = Real.sin θ := rfl

private lemma inner_unitVec2 (α β : ℝ) :
    inner ℝ (unitVec2 α) (unitVec2 β) = Real.cos (α - β) := by
  rw [inner_eq_sum, Fin.sum_univ_two, Real.cos_sub]
  simp [unitVec2_zero, unitVec2_one]

private lemma unitVec2_norm (θ : ℝ) : ‖unitVec2 θ‖ = 1 := by
  apply norm_eq_one_of_sq
  rw [Fin.sum_univ_two, unitVec2_zero, unitVec2_one]
  exact Real.cos_sq_add_sin_sq θ

private lemma unitVec2_pos_comb (a b c : ℝ) :
    Real.sin (c - a) • unitVec2 b =
      Real.sin (c - b) • unitVec2 a + Real.sin (b - a) • unitVec2 c := by
  ext k
  fin_cases k
  · change Real.sin (c - a) * unitVec2 b 0 =
      Real.sin (c - b) * unitVec2 a 0 + Real.sin (b - a) * unitVec2 c 0
    rw [unitVec2_zero, unitVec2_zero, unitVec2_zero, Real.sin_sub, Real.sin_sub, Real.sin_sub]
    ring
  · change Real.sin (c - a) * unitVec2 b 1 =
      Real.sin (c - b) * unitVec2 a 1 + Real.sin (b - a) * unitVec2 c 1
    rw [unitVec2_one, unitVec2_one, unitVec2_one, Real.sin_sub, Real.sin_sub, Real.sin_sub]
    ring

private lemma normal_eq_unitVec2 {P : Polytope 2} (i : Fin P.m) :
    let θ := Complex.arg (⟨P.normal i 0, P.normal i 1⟩ : ℂ)
    P.normal i = unitVec2 θ := by
  intro θ
  set z : ℂ := ⟨P.normal i 0, P.normal i 1⟩
  have hz_norm : ‖z‖ = 1 := by
    have hsq : ‖z‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hp := P.unit_normal i
      have hp2 : ‖P.normal i‖ ^ 2 = 1 := by rw [hp]; norm_num
      rw [norm_sq_eq_sum, Fin.sum_univ_two] at hp2
      dsimp [z]
      nlinarith
    nlinarith [norm_nonneg z]
  have hzne : z ≠ 0 := by intro h; rw [h, norm_zero] at hz_norm; norm_num at hz_norm
  have hcos : Real.cos θ = P.normal i 0 := by
    have := Complex.cos_arg hzne
    rw [hz_norm, div_one] at this
    exact this
  have hsin : Real.sin θ = P.normal i 1 := by
    have := Complex.sin_arg z
    rw [hz_norm, div_one] at this
    exact this
  ext k
  fin_cases k
  · change P.normal i 0 = unitVec2 θ 0
    rw [unitVec2_zero, hcos]
  · change P.normal i 1 = unitVec2 θ 1
    rw [unitVec2_one, hsin]

private lemma polytope_two_m_ge_three (P : Polytope 2) : 3 ≤ P.m := by
  by_contra hlt
  have hcases : P.m = 0 ∨ P.m = 1 ∨ P.m = 2 := by omega
  obtain ⟨x₀, hx₀⟩ := P.has_interior
  have hx₀c : x₀ ∈ P.carrier := fun i => le_of_lt (hx₀ i)
  rcases hcases with hm | hm | hm
  · exact not_ray_in_carrier P (v := unitVec2 0) (by
      intro h; have h1 := unitVec2_norm 0; rw [h, norm_zero] at h1; norm_num at h1)
      hx₀c fun i => Fin.elim0 (hm ▸ i)
  · let i0 : Fin P.m := ⟨0, by omega⟩
    let v : Space 2 := -P.normal i0
    have hv : v ≠ 0 := by
      intro h
      have h1 : ‖v‖ = 0 := by rw [h, norm_zero]
      have h2 : ‖v‖ = 1 := by rw [norm_neg, P.unit_normal i0]
      linarith
    refine not_ray_in_carrier P hv hx₀c fun i => ?_
    have hi : i = i0 := by ext; omega
    subst hi
    rw [inner_neg_right, real_inner_self_eq_norm_sq, P.unit_normal i0]
    norm_num
  · let i0 : Fin P.m := ⟨0, by omega⟩
    let i1 : Fin P.m := ⟨1, by omega⟩
    by_cases hsum : P.normal i0 + P.normal i1 = 0
    · let v : Space 2 := mkVec ![-P.normal i0 1, P.normal i0 0]
      have hv : v ≠ 0 := by
        intro h
        have hsq : ‖v‖ ^ 2 = 1 := by
          rw [norm_sq_eq_sum, Fin.sum_univ_two]
          have h0 : ‖P.normal i0‖ ^ 2 = 1 := by rw [P.unit_normal i0]; norm_num
          rw [norm_sq_eq_sum, Fin.sum_univ_two] at h0
          simp only [v, mkVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          nlinarith
        rw [h, norm_zero] at hsq; norm_num at hsq
      refine not_ray_in_carrier P hv hx₀c fun i => ?_
      have hi : i = i0 ∨ i = i1 := by
        have hilt : i.val < 2 := by have := i.isLt; omega
        by_cases h0 : i.val = 0
        · left; exact Fin.ext h0
        · right; exact Fin.ext (by dsimp [i1]; omega)
      rcases hi with rfl | rfl
      · rw [inner_eq_sum, Fin.sum_univ_two]; simp [v, mkVec_apply]; ring_nf; linarith
      · have h10 : P.normal i1 = -P.normal i0 := eq_neg_of_add_eq_zero_right hsum
        rw [h10, inner_neg_left, inner_eq_sum, Fin.sum_univ_two]
        simp [v, mkVec_apply]; ring_nf; linarith
    · let v : Space 2 := -(P.normal i0 + P.normal i1)
      have hv : v ≠ 0 := neg_ne_zero.mpr hsum
      have hcs : -1 ≤ inner ℝ (P.normal i0) (P.normal i1) := by
        have h := abs_real_inner_le_norm (P.normal i0) (P.normal i1)
        rw [P.unit_normal i0, P.unit_normal i1, mul_one] at h
        linarith [(abs_le.mp h).1]
      refine not_ray_in_carrier P hv hx₀c fun i => ?_
      have hi : i = i0 ∨ i = i1 := by
        have hilt : i.val < 2 := by have := i.isLt; omega
        by_cases h0 : i.val = 0
        · left; exact Fin.ext h0
        · right; exact Fin.ext (by dsimp [i1]; omega)
      rcases hi with rfl | rfl
      · rw [inner_neg_right, inner_add_right, real_inner_self_eq_norm_sq, P.unit_normal i0]
        linarith
      · rw [inner_neg_right, inner_add_right, real_inner_self_eq_norm_sq, P.unit_normal i1,
          real_inner_comm]
        linarith

private lemma sorted_angles_of_polytope2 (P : Polytope 2) :
    ∃ (σ : Fin P.m ≃ Fin P.m) (φ : Fin P.m → ℝ),
      StrictMono φ ∧
      (∀ k, -Real.pi < φ k ∧ φ k ≤ Real.pi) ∧
      (∀ k, P.normal (σ k) = unitVec2 (φ k)) := by
  let θ : Fin P.m → ℝ := fun i => Complex.arg (⟨P.normal i 0, P.normal i 1⟩ : ℂ)
  have hθ_inj : Function.Injective θ := by
    intro i j hij
    apply normal_injective P
    rw [normal_eq_unitVec2 i, normal_eq_unitVec2 j]
    exact congrArg unitVec2 hij
  let S : Finset ℝ := Finset.univ.image θ
  have hScard : S.card = P.m := by
    rw [Finset.card_image_of_injective _ hθ_inj, Finset.card_univ, Fintype.card_fin]
  let emb : Fin P.m ↪o ℝ := S.orderEmbOfFin hScard
  have hmem : ∀ k : Fin P.m, ∃ i : Fin P.m, θ i = emb k := by
    intro k
    have hk : emb k ∈ S := Finset.orderEmbOfFin_mem S hScard k
    simpa [S] using hk
  let σfn : Fin P.m → Fin P.m := fun k => Classical.choose (hmem k)
  have hσθ : ∀ k, θ (σfn k) = emb k := fun k => Classical.choose_spec (hmem k)
  have hσinj : Function.Injective σfn := by
    intro a b hab
    apply emb.injective
    rw [← hσθ a, ← hσθ b, hab]
  let σ : Fin P.m ≃ Fin P.m := Equiv.ofBijective σfn (Finite.injective_iff_bijective.mp hσinj)
  refine ⟨σ, emb, emb.strictMono, fun k => ?_, fun k => ?_⟩
  · rw [← hσθ k]
    exact ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
  · change P.normal (σfn k) = unitVec2 (emb k)
    rw [← hσθ k]
    exact normal_eq_unitVec2 (σfn k)

private def cycNext {m : ℕ} (hm : 0 < m) (k : Fin m) : Fin m :=
  if h : k.val + 1 < m then ⟨k.val + 1, h⟩ else ⟨0, hm⟩

private noncomputable def cycGap {m : ℕ} (hm : 0 < m) (φ : Fin m → ℝ) (k : Fin m) : ℝ :=
  if h : k.val + 1 < m then φ ⟨k.val + 1, h⟩ - φ k else φ ⟨0, hm⟩ + 2 * Real.pi - φ k

private lemma cycGap_pos {m : ℕ} (hm : 0 < m) {φ : Fin m → ℝ}
    (hmono : StrictMono φ) (hbnd : ∀ k, -Real.pi < φ k ∧ φ k ≤ Real.pi) (k : Fin m) :
    0 < cycGap hm φ k := by
  unfold cycGap
  split_ifs with h
  · exact sub_pos.mpr (hmono (show k < ⟨k.val + 1, h⟩ from Nat.lt_succ_self _))
  · have h1 := (hbnd ⟨0, hm⟩).1
    have h2 := (hbnd k).2
    linarith

private lemma sum_cycGap {m : ℕ} (hm : 0 < m) (φ : Fin m → ℝ) :
    ∑ k : Fin m, cycGap hm φ k = 2 * Real.pi := by
  have haux : ∀ (r : ℕ) (hr : r < m),
      (∑ k ∈ (Finset.univ : Finset (Fin m)).filter (fun k => k.val < r), cycGap hm φ k) =
        φ ⟨r, hr⟩ - φ ⟨0, hm⟩ := by
    intro r
    induction r with
    | zero =>
      intro hr
      have hempty : (Finset.univ : Finset (Fin m)).filter (fun k => k.val < 0) = ∅ := by
        ext k; simp
      rw [hempty, Finset.sum_empty, sub_self]
    | succ r ih =>
      intro hr
      have hsplit : (Finset.univ : Finset (Fin m)).filter (fun k => k.val < r + 1) =
          insert ⟨r, by omega⟩ ((Finset.univ : Finset (Fin m)).filter (fun k => k.val < r)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnotmem : (⟨r, by omega⟩ : Fin m) ∉
          (Finset.univ : Finset (Fin m)).filter (fun k => k.val < r) := by
        simp
      rw [hsplit, Finset.sum_insert hnotmem, ih (by omega)]
      unfold cycGap
      simp only [hr, ↓reduceDIte]
      ring
  have hfull : (Finset.univ : Finset (Fin m)) =
      insert ⟨m - 1, by omega⟩ ((Finset.univ : Finset (Fin m)).filter (fun k => k.val < m - 1)) := by
    ext k
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, Fin.ext_iff, true_iff]
    omega
  have hnotmem : (⟨m - 1, by omega⟩ : Fin m) ∉
      (Finset.univ : Finset (Fin m)).filter (fun k => k.val < m - 1) := by
    simp
  rw [hfull, Finset.sum_insert hnotmem, haux (m - 1) (by omega)]
  unfold cycGap
  have hnot : ¬ (m - 1 + 1 < m) := by omega
  simp only [hnot, ↓reduceDIte]
  ring

private lemma cycGap_lt_pi {P : Polytope 2} (hm : 0 < P.m)
    {σ : Fin P.m ≃ Fin P.m} {φ : Fin P.m → ℝ}
    (hmono : StrictMono φ) (hbnd : ∀ k, -Real.pi < φ k ∧ φ k ≤ Real.pi)
    (hnorm : ∀ k, P.normal (σ k) = unitVec2 (φ k)) (k : Fin P.m) :
    cycGap hm φ k < Real.pi := by
  by_contra hge
  push Not at hge
  obtain ⟨x₀, hx₀⟩ := P.has_interior
  have hx₀c : x₀ ∈ P.carrier := fun i => le_of_lt (hx₀ i)
  set α : ℝ := φ k + cycGap hm φ k / 2
  have hw : unitVec2 α ≠ 0 := by
    intro h; have h1 := unitVec2_norm α; rw [h, norm_zero] at h1; norm_num at h1
  refine not_ray_in_carrier P hw hx₀c fun i => ?_
  set j : Fin P.m := σ.symm i
  have hj : σ j = i := σ.apply_symm_apply i
  rw [← hj, hnorm j, inner_unitVec2]
  unfold cycGap at hge
  split_ifs at hge with h
  · have hα : α = (φ k + φ ⟨k.val + 1, h⟩) / 2 := by
      dsimp only [α, cycGap]; simp only [h, ↓reduceDIte]; ring
    by_cases hjk : j.val ≤ k.val
    · have hφj : φ j ≤ φ k := hmono.monotone hjk
      have hhi : φ j - α ≤ -(Real.pi / 2) := by linarith
      have hlo : -(3 * Real.pi / 2) ≤ φ j - α := by
        have h1 := (hbnd j).1
        have h2 := (hbnd ⟨k.val + 1, h⟩).2
        linarith
      have hcos_eq : Real.cos (φ j - α) = Real.cos (-(φ j - α)) := (Real.cos_neg _).symm
      rw [hcos_eq]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
    · have hjk' : k.val + 1 ≤ j.val := by omega
      have hφj : φ ⟨k.val + 1, h⟩ ≤ φ j := hmono.monotone hjk'
      have hlo : Real.pi / 2 ≤ φ j - α := by linarith
      have hhi : φ j - α ≤ 3 * Real.pi / 2 := by
        have h1 := (hbnd k).1
        have h2 := (hbnd j).2
        linarith
      exact Real.cos_nonpos_of_pi_div_two_le_of_le hlo (by linarith)
  · have hα : α = (φ ⟨0, hm⟩ + φ k) / 2 + Real.pi := by
      dsimp only [α, cycGap]; simp only [h, ↓reduceDIte]; ring
    have hφlo : φ ⟨0, hm⟩ ≤ φ j := hmono.monotone (Nat.zero_le _)
    have hφhi : φ j ≤ φ k := hmono.monotone (by show j.val ≤ k.val; have := j.isLt; omega)
    set β : ℝ := (φ ⟨0, hm⟩ + φ k) / 2
    have hsub : φ j - α = (φ j - β) - Real.pi := by rw [hα]; ring
    rw [hsub, Real.cos_sub_pi]
    have hnonneg : 0 ≤ Real.cos (φ j - β) := by
      apply Real.cos_nonneg_of_mem_Icc
      dsimp only [β]
      constructor <;> linarith
    linarith

private lemma cyc_adjacent {P : Polytope 2} (hm : 3 ≤ P.m)
    {σ : Fin P.m ≃ Fin P.m} {φ : Fin P.m → ℝ}
    (hmono : StrictMono φ) (hbnd : ∀ k, -Real.pi < φ k ∧ φ k ≤ Real.pi)
    (hnorm : ∀ k, P.normal (σ k) = unitVec2 (φ k)) (k : Fin P.m) :
    P.Adjacent (σ k) (σ (cycNext (by omega) k)) := by
  have hm0 : 0 < P.m := by omega
  set i := σ k
  set kn := cycNext hm0 k
  set j := σ kn
  have hkne : k ≠ kn := by
    unfold kn cycNext
    split_ifs with h
    · intro he; have := congrArg Fin.val he; dsimp at this; omega
    · intro he; have := congrArg Fin.val he; dsimp at this; omega
  have hij : i ≠ j := fun h => hkne (σ.injective h)
  have hΔpos : 0 < cycGap hm0 φ k := cycGap_pos hm0 hmono hbnd k
  have hΔlt : cycGap hm0 φ k < Real.pi := cycGap_lt_pi hm0 hmono hbnd hnorm k
  let shift : Fin P.m → ℝ := fun r =>
    if k.val ≤ r.val then φ r - φ k else φ r + 2 * Real.pi - φ k
  have hshift_u : ∀ r, P.normal (σ r) = unitVec2 (φ k + shift r) := by
    intro r
    rw [hnorm r]
    dsimp only [shift]
    split_ifs
    · congr 1; ring
    · ext c
      fin_cases c
      · change unitVec2 (φ r) 0 = unitVec2 (φ k + (φ r + 2 * Real.pi - φ k)) 0
        rw [unitVec2_zero, unitVec2_zero, show φ k + (φ r + 2 * Real.pi - φ k) = φ r + 2 * Real.pi by ring,
          Real.cos_add_two_pi]
      · change unitVec2 (φ r) 1 = unitVec2 (φ k + (φ r + 2 * Real.pi - φ k)) 1
        rw [unitVec2_one, unitVec2_one, show φ k + (φ r + 2 * Real.pi - φ k) = φ r + 2 * Real.pi by ring,
          Real.sin_add_two_pi]
  have hshift_k : shift k = 0 := by simp [shift]
  have hshift_kn : shift kn = cycGap hm0 φ k := by
    dsimp only [shift, kn, cycNext, cycGap]
    by_cases h1 : k.val + 1 < P.m
    · have h2 : k.val ≤ k.val + 1 := by omega
      simp only [h1, ↓reduceDIte, h2, ↓reduceIte]
    · have hk_pos : 0 < k.val := by omega
      have h2 : ¬ k.val ≤ 0 := by omega
      simp only [h1, ↓reduceDIte, h2, ↓reduceIte]
  have hshift_range : ∀ r, 0 ≤ shift r ∧ shift r < 2 * Real.pi := by
    intro r
    dsimp only [shift]
    split_ifs with h
    · constructor
      · linarith [hmono.monotone h]
      · linarith [(hbnd k).1, (hbnd r).2]
    · constructor
      · linarith [(hbnd r).1, (hbnd k).2]
      · have hlt : r.val < k.val := by omega
        linarith [hmono hlt]
  have hshift_gt_gap : ∀ r, r ≠ k → r ≠ kn → cycGap hm0 φ k < shift r := by
    intro r hrk hrkn
    have hkn_val : kn.val = if k.val + 1 < P.m then k.val + 1 else 0 := by
      unfold kn cycNext; split_ifs <;> rfl
    dsimp only [shift, cycGap]
    by_cases h1 : k.val + 1 < P.m
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : k.val ≤ r.val
      · simp only [h2, ↓reduceIte]
        have hne1 : r.val ≠ k.val := fun h => hrk (Fin.ext h)
        have hne2 : r.val ≠ k.val + 1 := by
          intro h; apply hrkn; apply Fin.ext; rw [hkn_val]; simp [h1, h]
        have hlt : k.val + 1 < r.val := by omega
        linarith [hmono (show (⟨k.val + 1, h1⟩ : Fin P.m) < r from hlt)]
      · simp only [h2, ↓reduceIte]
        have h1' := (hbnd r).1
        have h2' := (hbnd ⟨k.val + 1, h1⟩).2
        linarith
    · simp only [h1, ↓reduceDIte]
      have hk_last : k.val = P.m - 1 := by have := k.isLt; omega
      have hr_lt : r.val < k.val := by
        have := r.isLt; have hne1 : r.val ≠ k.val := fun h => hrk (Fin.ext h); omega
      have hnot : ¬ k.val ≤ r.val := by omega
      simp only [hnot, ↓reduceIte]
      have hne0 : r.val ≠ 0 := by
        intro h; apply hrkn; apply Fin.ext; rw [hkn_val]; simp [h1, h]
      have hpos : 0 < r.val := by omega
      linarith [hmono (show (⟨0, hm0⟩ : Fin P.m) < r from hpos)]
  set v : Space 2 := unitVec2 (φ k + Real.pi / 2)
  have hv_inner : ∀ r, inner ℝ (P.normal (σ r)) v = Real.sin (shift r) := by
    intro r
    rw [hshift_u r, inner_unitVec2]
    have : φ k + shift r - (φ k + Real.pi / 2) = shift r - Real.pi / 2 := by ring
    rw [this, Real.cos_sub_pi_div_two]
  obtain ⟨xi, hxi_eq, hxi_lt⟩ := P.irredundant i
  have hxi_car : xi ∈ P.carrier := fun q => by
    by_cases h : q = i
    · subst h; exact le_of_eq hxi_eq
    · exact le_of_lt (hxi_lt q h)
  let posSet : Finset (Fin P.m) := Finset.univ.filter (fun r => 0 < inner ℝ (P.normal (σ r)) v)
  have hkn_mem : kn ∈ posSet := by
    simp only [posSet, Finset.mem_filter, Finset.mem_univ, true_and, hv_inner, hshift_kn]
    exact Real.sin_pos_of_pos_of_lt_pi hΔpos hΔlt
  have hpos_ne : posSet.Nonempty := ⟨kn, hkn_mem⟩
  let ratio : Fin P.m → ℝ := fun r =>
    (P.offset (σ r) - inner ℝ (P.normal (σ r)) xi) / inner ℝ (P.normal (σ r)) v
  obtain ⟨rstar, hrstar_mem, hrstar_min⟩ := posSet.exists_min_image ratio hpos_ne
  set tstar : ℝ := ratio rstar
  have hrstar_pos : 0 < inner ℝ (P.normal (σ rstar)) v := (Finset.mem_filter.mp hrstar_mem).2
  have hrstar_ne_k : rstar ≠ k := by
    intro h; subst h; rw [hv_inner, hshift_k, Real.sin_zero] at hrstar_pos; linarith
  have htstar_pos : 0 < tstar := by
    apply div_pos _ hrstar_pos
    have := hxi_lt (σ rstar) (fun h => hrstar_ne_k (σ.injective h))
    linarith
  set xstar : Space 2 := xi + tstar • v
  have hxstar_eq_i : inner ℝ (P.normal i) xstar = P.offset i := by
    rw [inner_add_right, inner_smul_right, hxi_eq]
    have : inner ℝ (P.normal i) v = 0 := by
      change inner ℝ (P.normal (σ k)) v = 0
      rw [hv_inner, hshift_k, Real.sin_zero]
    rw [this, mul_zero, add_zero]
  have hxstar_le : ∀ r : Fin P.m, inner ℝ (P.normal (σ r)) xstar ≤ P.offset (σ r) := by
    intro r
    rw [inner_add_right, inner_smul_right]
    by_cases hpos : 0 < inner ℝ (P.normal (σ r)) v
    · have hmem : r ∈ posSet := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hpos⟩
      have hle : tstar ≤ ratio r := hrstar_min r hmem
      have hmul : tstar * inner ℝ (P.normal (σ r)) v ≤ P.offset (σ r) - inner ℝ (P.normal (σ r)) xi := by
        exact (le_div_iff₀ hpos).mp hle
      linarith
    · push Not at hpos
      have hle0 : tstar * inner ℝ (P.normal (σ r)) v ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos htstar_pos.le hpos
      linarith [hxi_car (σ r)]
  have hunique_active : ∀ r : Fin P.m, r ≠ k → inner ℝ (P.normal (σ r)) xstar = P.offset (σ r) → r = kn := by
    intro r hrk heq
    by_contra hrkn
    have hpos_r : 0 < inner ℝ (P.normal (σ r)) v := by
      by_contra hle
      push Not at hle
      have h1 : inner ℝ (P.normal (σ r)) xi < P.offset (σ r) :=
        hxi_lt (σ r) (fun h => hrk (σ.injective h))
      have h2 : tstar * inner ℝ (P.normal (σ r)) v ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos htstar_pos.le hle
      rw [inner_add_right, inner_smul_right] at heq
      linarith
    have hsin_pos : 0 < Real.sin (shift r) := by rwa [← hv_inner r]
    have hshift_lt_pi : shift r < Real.pi := by
      by_contra hge
      push Not at hge
      have h2pi := (hshift_range r).2
      have hsub_nonneg : 0 ≤ Real.sin (shift r - Real.pi) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      rw [Real.sin_sub_pi] at hsub_nonneg
      linarith
    have hgt_gap : cycGap hm0 φ k < shift r := hshift_gt_gap r hrk hrkn
    have hcomb := unitVec2_pos_comb (φ k) (φ k + cycGap hm0 φ k) (φ k + shift r)
    have ha : unitVec2 (φ k) = P.normal (σ k) := (hnorm k).symm
    have hb : unitVec2 (φ k + cycGap hm0 φ k) = P.normal (σ kn) := by
      rw [← hshift_kn, ← hshift_u kn]
    have hc : unitVec2 (φ k + shift r) = P.normal (σ r) := (hshift_u r).symm
    rw [ha, hb, hc] at hcomb
    have hca : φ k + shift r - φ k = shift r := by ring
    have hcb : φ k + shift r - (φ k + cycGap hm0 φ k) = shift r - cycGap hm0 φ k := by ring
    have hba : φ k + cycGap hm0 φ k - φ k = cycGap hm0 φ k := by ring
    rw [hca, hcb, hba] at hcomb
    have hs1 : 0 < Real.sin (shift r) := hsin_pos
    have hs2 : 0 < Real.sin (shift r - cycGap hm0 φ k) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hs3 : 0 < Real.sin (cycGap hm0 φ k) := Real.sin_pos_of_pos_of_lt_pi hΔpos hΔlt
    have h1 : Real.sin (shift r - cycGap hm0 φ k) * P.offset (σ k) +
        Real.sin (cycGap hm0 φ k) * P.offset (σ r) ≤
        Real.sin (shift r) * P.offset (σ kn) := by
      have hinner := congrArg (fun u => inner ℝ u xstar) hcomb
      rw [inner_smul_left, inner_add_left, inner_smul_left, inner_smul_left] at hinner
      simp only [RCLike.conj_to_real] at hinner
      rw [hxstar_eq_i, heq] at hinner
      have hle_kn := hxstar_le kn
      nlinarith
    obtain ⟨xj, hxj_eq, hxj_lt⟩ := P.irredundant (σ kn)
    have h2 : Real.sin (shift r) * P.offset (σ kn) <
        Real.sin (shift r - cycGap hm0 φ k) * P.offset (σ k) +
        Real.sin (cycGap hm0 φ k) * P.offset (σ r) := by
      have hinner := congrArg (fun u => inner ℝ u xj) hcomb
      rw [inner_smul_left, inner_add_left, inner_smul_left, inner_smul_left] at hinner
      simp only [RCLike.conj_to_real] at hinner
      rw [hxj_eq] at hinner
      have hk_lt := hxj_lt (σ k) (fun h => hkne (σ.injective h))
      have hr_lt := hxj_lt (σ r) (fun h => hrkn (σ.injective h))
      nlinarith
    linarith
  have hrstar_eq_at : inner ℝ (P.normal (σ rstar)) xstar = P.offset (σ rstar) := by
    rw [inner_add_right, inner_smul_right]
    dsimp only [tstar, ratio]
    field_simp [hrstar_pos.ne']
    ring
  have hrstar_is_kn : rstar = kn := hunique_active rstar hrstar_ne_k hrstar_eq_at
  refine ⟨hij, xstar, hxstar_eq_i, ?_, fun q hqi hqj => ?_⟩
  · change inner ℝ (P.normal (σ kn)) xstar = P.offset (σ kn)
    rw [← hrstar_is_kn]; exact hrstar_eq_at
  · set r := σ.symm q
    have hr : σ r = q := σ.apply_symm_apply q
    have hrk : r ≠ k := fun h => hqi (by rw [← hr, h])
    have hrkn : r ≠ kn := fun h => hqj (by rw [← hr, h])
    have hle := hxstar_le r
    rw [hr] at hle
    exact lt_of_le_of_ne hle fun heq => hrkn (hunique_active r hrk (by rw [hr]; exact heq))

private lemma opposite_facets_disjoint_four {P : Polytope 2}
    {σ : Fin P.m ≃ Fin P.m} {φ : Fin P.m → ℝ}
    (hmono : StrictMono φ) (hbnd : ∀ k, -Real.pi < φ k ∧ φ k ≤ Real.pi)
    (hnorm : ∀ k, P.normal (σ k) = unitVec2 (φ k))
    (a b c : Fin P.m) (hab : a.val < b.val) (hbc : b.val < c.val)
    (hother : ∃ d : Fin P.m, d ≠ a ∧ d ≠ b ∧ d ≠ c ∧
      (d.val < a.val ∨ c.val < d.val)) :
    ¬ ∃ x ∈ P.carrier, x ∈ P.facet (σ a) ∧ x ∈ P.facet (σ c) := by
  rintro ⟨x, hxcar, hxa, hxc⟩
  have hfa : inner ℝ (P.normal (σ a)) x = P.offset (σ a) := hxa.2
  have hfc : inner ℝ (P.normal (σ c)) x = P.offset (σ c) := hxc.2
  have hdif_pos : 0 < φ c - φ a := sub_pos.mpr (hmono (by show a < c; omega))
  have hdif_lt : φ c - φ a < 2 * Real.pi := by linarith [(hbnd a).1, (hbnd c).2]
  by_cases hpi : φ c - φ a = Real.pi
  · have hanti : P.normal (σ c) = -P.normal (σ a) := by
      rw [hnorm c, hnorm a]
      ext idx
      fin_cases idx
      · change unitVec2 (φ c) 0 = -(unitVec2 (φ a) 0)
        rw [unitVec2_zero, unitVec2_zero, show φ c = φ a + Real.pi by linarith, Real.cos_add_pi]
      · change unitVec2 (φ c) 1 = -(unitVec2 (φ a) 1)
        rw [unitVec2_one, unitVec2_one, show φ c = φ a + Real.pi by linarith, Real.sin_add_pi]
    obtain ⟨x₀, hx₀⟩ := P.has_interior
    have h1 := hx₀ (σ a)
    have h2 := hx₀ (σ c)
    rw [hanti, inner_neg_left] at h2 hfc
    linarith
  · by_cases hlt : φ c - φ a < Real.pi
    · have hcomb := unitVec2_pos_comb (φ a) (φ b) (φ c)
      rw [← hnorm a, ← hnorm b, ← hnorm c] at hcomb
      have hs1 : 0 < Real.sin (φ c - φ a) := Real.sin_pos_of_pos_of_lt_pi hdif_pos hlt
      have hs2 : 0 < Real.sin (φ c - φ b) :=
        Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr (hmono hbc)) (by linarith [hmono hab])
      have hs3 : 0 < Real.sin (φ b - φ a) :=
        Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr (hmono hab)) (by linarith [hmono hbc])
      have h1 : Real.sin (φ c - φ b) * P.offset (σ a) + Real.sin (φ b - φ a) * P.offset (σ c) ≤
          Real.sin (φ c - φ a) * P.offset (σ b) := by
        have hi := congrArg (fun u => inner ℝ u x) hcomb
        rw [inner_smul_left, inner_add_left, inner_smul_left, inner_smul_left] at hi
        simp only [RCLike.conj_to_real] at hi
        rw [hfa, hfc] at hi
        nlinarith [hxcar (σ b)]
      obtain ⟨xb, hxb_eq, hxb_lt⟩ := P.irredundant (σ b)
      have h2 : Real.sin (φ c - φ a) * P.offset (σ b) <
          Real.sin (φ c - φ b) * P.offset (σ a) + Real.sin (φ b - φ a) * P.offset (σ c) := by
        have hi := congrArg (fun u => inner ℝ u xb) hcomb
        rw [inner_smul_left, inner_add_left, inner_smul_left, inner_smul_left] at hi
        simp only [RCLike.conj_to_real] at hi
        rw [hxb_eq] at hi
        have hla := hxb_lt (σ a) (fun h => by have := σ.injective h; omega)
        have hlc := hxb_lt (σ c) (fun h => by have := σ.injective h; omega)
        nlinarith
      linarith
    · have hgt : Real.pi < φ c - φ a := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hpi)
      obtain ⟨d, hda, hdb, hdc, hposd⟩ := hother
      set ψd : ℝ := if d.val < a.val then φ d + 2 * Real.pi else φ d
      have hd_norm : P.normal (σ d) = unitVec2 ψd := by
        rw [hnorm d]
        dsimp only [ψd]
        split_ifs
        · ext idx
          fin_cases idx
          · change unitVec2 (φ d) 0 = unitVec2 (φ d + 2 * Real.pi) 0
            rw [unitVec2_zero, unitVec2_zero, Real.cos_add_two_pi]
          · change unitVec2 (φ d) 1 = unitVec2 (φ d + 2 * Real.pi) 1
            rw [unitVec2_one, unitVec2_one, Real.sin_add_two_pi]
        · rfl
      have ha_norm : P.normal (σ a) = unitVec2 (φ a + 2 * Real.pi) := by
        rw [hnorm a]
        ext idx
        fin_cases idx
        · change unitVec2 (φ a) 0 = unitVec2 (φ a + 2 * Real.pi) 0
          rw [unitVec2_zero, unitVec2_zero, Real.cos_add_two_pi]
        · change unitVec2 (φ a) 1 = unitVec2 (φ a + 2 * Real.pi) 1
          rw [unitVec2_one, unitVec2_one, Real.sin_add_two_pi]
      have hcd_pos : 0 < ψd - φ c := by
        dsimp only [ψd]
        rcases hposd with h1 | h2
        · simp only [h1, ↓reduceIte]; linarith [(hbnd d).1, (hbnd c).2]
        · have : ¬ (d.val < a.val) := by omega
          simp only [this, ↓reduceIte]; exact sub_pos.mpr (hmono h2)
      have hda_pos : 0 < φ a + 2 * Real.pi - ψd := by
        dsimp only [ψd]
        rcases hposd with h1 | h2
        · simp only [h1, ↓reduceIte]; linarith [hmono h1]
        · have : ¬ (d.val < a.val) := by omega
          simp only [this, ↓reduceIte]; linarith [(hbnd a).1, (hbnd d).2]
      have hca_lt : φ a + 2 * Real.pi - φ c < Real.pi := by linarith
      have hcomb := unitVec2_pos_comb (φ c) ψd (φ a + 2 * Real.pi)
      rw [← hnorm c, ← hd_norm, ← ha_norm] at hcomb
      have hs1 : 0 < Real.sin (φ a + 2 * Real.pi - φ c) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) hca_lt
      have hs2 : 0 < Real.sin (φ a + 2 * Real.pi - ψd) :=
        Real.sin_pos_of_pos_of_lt_pi hda_pos (by linarith)
      have hs3 : 0 < Real.sin (ψd - φ c) :=
        Real.sin_pos_of_pos_of_lt_pi hcd_pos (by linarith)
      have h1 : Real.sin (φ a + 2 * Real.pi - ψd) * P.offset (σ c) +
          Real.sin (ψd - φ c) * P.offset (σ a) ≤
          Real.sin (φ a + 2 * Real.pi - φ c) * P.offset (σ d) := by
        have hi := congrArg (fun u => inner ℝ u x) hcomb
        rw [inner_smul_left, inner_add_left, inner_smul_left, inner_smul_left] at hi
        simp only [RCLike.conj_to_real] at hi
        rw [hfa, hfc] at hi
        nlinarith [hxcar (σ d)]
      obtain ⟨xd, hxd_eq, hxd_lt⟩ := P.irredundant (σ d)
      have h2 : Real.sin (φ a + 2 * Real.pi - φ c) * P.offset (σ d) <
          Real.sin (φ a + 2 * Real.pi - ψd) * P.offset (σ c) +
          Real.sin (ψd - φ c) * P.offset (σ a) := by
        have hi := congrArg (fun u => inner ℝ u xd) hcomb
        rw [inner_smul_left, inner_add_left, inner_smul_left, inner_smul_left] at hi
        simp only [RCLike.conj_to_real] at hi
        rw [hxd_eq] at hi
        have hlc := hxd_lt (σ c) (fun h => hdc (σ.injective h).symm)
        have hla := hxd_lt (σ a) (fun h => hda (σ.injective h).symm)
        nlinarith
      linarith

private noncomputable def unitIntervalPolytope : Polytope 1 where
  m := 2
  normal := fun i => mkVec (fun _ => if i.val = 0 then 1 else -1)
  offset := fun _ => 1
  unit_normal := fun i => by
    apply norm_eq_one_of_sq
    rw [Fin.sum_univ_one]
    fin_cases i <;> norm_num [mkVec_apply]
  bounded := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Space 1)]
    refine ⟨1, fun x hx => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have h0 := hx 0
    have h1 := hx 1
    rw [inner_eq_sum, Fin.sum_univ_one] at h0 h1
    simp only [mkVec_apply, Fin.val_zero, ↓reduceIte, one_mul, Fin.val_one, one_ne_zero,
      neg_mul] at h0 h1
    have hsq : ‖x‖ ^ 2 ≤ 1 ^ 2 := by
      rw [norm_sq_eq_sum, Fin.sum_univ_one]; nlinarith
    nlinarith [norm_nonneg x]
  has_interior := ⟨0, fun i => by simp⟩
  irredundant := fun i => by
    fin_cases i
    · refine ⟨mkVec (fun _ => 1), ?_, fun j hj => ?_⟩
      · rw [inner_eq_sum, Fin.sum_univ_one]; simp [mkVec_apply]
      · fin_cases j
        · exact (hj rfl).elim
        · rw [inner_eq_sum, Fin.sum_univ_one]; norm_num [mkVec_apply]
    · refine ⟨mkVec (fun _ => -1), ?_, fun j hj => ?_⟩
      · rw [inner_eq_sum, Fin.sum_univ_one]; simp [mkVec_apply]
      · fin_cases j
        · rw [inner_eq_sum, Fin.sum_univ_one]; norm_num [mkVec_apply]
        · exact (hj rfl).elim

private lemma polytope_two_m_eq_four_isPrism (P : Polytope 2) (hm : P.m = 4) : P.IsPrism := by
  obtain ⟨σ, φ, hmono, hbnd, hnorm⟩ := sorted_angles_of_polytope2 P
  let k0 : Fin P.m := ⟨0, by omega⟩
  let k1 : Fin P.m := ⟨1, by omega⟩
  let k2 : Fin P.m := ⟨2, by omega⟩
  let k3 : Fin P.m := ⟨3, by omega⟩
  have hadj_meet : ∀ k : Fin P.m,
      ∃ x ∈ P.carrier, x ∈ P.facet (σ k) ∧ x ∈ P.facet (σ (cycNext (by omega) k)) := by
    intro k
    obtain ⟨_, x, h1, h2, h3⟩ := cyc_adjacent (by omega) hmono hbnd hnorm k
    have hxcar : x ∈ P.carrier := fun q => by
      by_cases hq1 : q = σ k
      · subst hq1; exact le_of_eq h1
      · by_cases hq2 : q = σ (cycNext (by omega) k)
        · subst hq2; exact le_of_eq h2
        · exact le_of_lt (h3 q hq1 hq2)
    exact ⟨x, hxcar, ⟨hxcar, h1⟩, ⟨hxcar, h2⟩⟩
  have hnext0 : cycNext (by omega) k0 = k1 := by unfold cycNext; simp [k0, k1, hm]
  have hnext1 : cycNext (by omega) k1 = k2 := by unfold cycNext; simp [k1, k2, hm]
  have hnext2 : cycNext (by omega) k2 = k3 := by unfold cycNext; simp [k2, k3, hm]
  have hnext3 : cycNext (by omega) k3 = k0 := by unfold cycNext; simp [k3, k0, hm]
  have hmeet01 : ∃ x ∈ P.carrier, x ∈ P.facet (σ k0) ∧ x ∈ P.facet (σ k1) := by
    simpa only [hnext0] using hadj_meet k0
  have hmeet12 : ∃ x ∈ P.carrier, x ∈ P.facet (σ k1) ∧ x ∈ P.facet (σ k2) := by
    simpa only [hnext1] using hadj_meet k1
  have hmeet23 : ∃ x ∈ P.carrier, x ∈ P.facet (σ k2) ∧ x ∈ P.facet (σ k3) := by
    simpa only [hnext2] using hadj_meet k2
  have hmeet30 : ∃ x ∈ P.carrier, x ∈ P.facet (σ k3) ∧ x ∈ P.facet (σ k0) := by
    simpa only [hnext3] using hadj_meet k3
  have hdisj02 : ¬ ∃ x ∈ P.carrier, x ∈ P.facet (σ k0) ∧ x ∈ P.facet (σ k2) :=
    opposite_facets_disjoint_four hmono hbnd hnorm k0 k1 k2 (by simp [k0, k1]) (by simp [k1, k2])
      ⟨k3, by intro h; have := congrArg Fin.val h; simp [k3, k0] at this,
           by intro h; have := congrArg Fin.val h; simp [k3, k1] at this,
           by intro h; have := congrArg Fin.val h; simp [k3, k2] at this,
           Or.inr (by simp [k2, k3])⟩
  have hdisj13 : ¬ ∃ x ∈ P.carrier, x ∈ P.facet (σ k1) ∧ x ∈ P.facet (σ k3) :=
    opposite_facets_disjoint_four hmono hbnd hnorm k1 k2 k3 (by simp [k1, k2]) (by simp [k2, k3])
      ⟨k0, by intro h; have := congrArg Fin.val h; simp [k0, k1] at this,
           by intro h; have := congrArg Fin.val h; simp [k0, k2] at this,
           by intro h; have := congrArg Fin.val h; simp [k0, k3] at this,
           Or.inl (by simp [k0, k1])⟩
  let e0 : Fin P.m ≃ Fin unitIntervalPolytope.m ⊕ Bool :=
    { toFun := fun i =>
        match (σ.symm i).val with
        | 0 => Sum.inr false
        | 1 => Sum.inl ⟨0, by decide⟩
        | 2 => Sum.inr true
        | _ => Sum.inl ⟨1, by decide⟩
      invFun := fun s =>
        match s with
        | Sum.inr false => σ k0
        | Sum.inl ⟨0, _⟩ => σ k1
        | Sum.inr true => σ k2
        | Sum.inl ⟨1, _⟩ => σ k3
      left_inv := fun i => by
        have hlt : (σ.symm i).val < 4 := by omega
        rcases (show (σ.symm i).val = 0 ∨ (σ.symm i).val = 1 ∨
            (σ.symm i).val = 2 ∨ (σ.symm i).val = 3 by omega) with h | h | h | h
        · have heq : σ.symm i = k0 := Fin.ext h
          simp [h, ← heq]
        · have heq : σ.symm i = k1 := Fin.ext h
          simp [h, ← heq]
        · have heq : σ.symm i = k2 := Fin.ext h
          simp [h, ← heq]
        · have heq : σ.symm i = k3 := Fin.ext h
          simp [h, ← heq]
      right_inv := fun s => by
        rcases s with ⟨j, hj⟩ | b
        · have hj2 : j = 0 ∨ j = 1 := by
            change j < 2 at hj; omega
          rcases hj2 with rfl | rfl <;> simp [k1, k3]
        · cases b <;> simp [k0, k2] }
  refine ⟨unitIntervalPolytope, e0, fun S => ?_⟩
  have hf0 : e0.symm (Sum.inr false) = σ k0 := rfl
  have hf1 : e0.symm (Sum.inr true) = σ k2 := rfl
  have hl0 : e0.symm (Sum.inl ⟨0, by decide⟩) = σ k1 := rfl
  have hl1 : e0.symm (Sum.inl ⟨1, by decide⟩) = σ k3 := rfl
  rw [hf0, hf1]
  have hQ_iff : (∃ y ∈ unitIntervalPolytope.carrier,
      ∀ j : Fin unitIntervalPolytope.m, e0.symm (Sum.inl j) ∈ S → y ∈ unitIntervalPolytope.facet j) ↔
      ¬ (σ k1 ∈ S ∧ σ k3 ∈ S) := by
    constructor
    · rintro ⟨y, _, hy⟩ ⟨h1, h3⟩
      have hy0 := (hy ⟨0, by decide⟩ (by rw [hl0]; exact h1)).2
      have hy1 := (hy ⟨1, by decide⟩ (by rw [hl1]; exact h3)).2
      rw [inner_eq_sum, Fin.sum_univ_one] at hy0 hy1
      simp only [unitIntervalPolytope, mkVec_apply, ↓reduceIte, one_mul, one_ne_zero, neg_mul] at hy0 hy1
      linarith
    · intro hnot
      have hone_car : mkVec (fun _ : Fin 1 => (1 : ℝ)) ∈ unitIntervalPolytope.carrier := by
        intro r; fin_cases r <;> (rw [inner_eq_sum, Fin.sum_univ_one]; simp only [unitIntervalPolytope, mkVec_apply]; norm_num)
      have hneg_car : mkVec (fun _ : Fin 1 => (-1 : ℝ)) ∈ unitIntervalPolytope.carrier := by
        intro r; fin_cases r <;> (rw [inner_eq_sum, Fin.sum_univ_one]; simp only [unitIntervalPolytope, mkVec_apply]; norm_num)
      by_cases h1 : σ k1 ∈ S
      · have h3 : σ k3 ∉ S := fun h => hnot ⟨h1, h⟩
        refine ⟨mkVec (fun _ => 1), hone_car, fun j hj => ?_⟩
        fin_cases j
        · refine ⟨hone_car, ?_⟩
          rw [inner_eq_sum, Fin.sum_univ_one]; simp only [unitIntervalPolytope, mkVec_apply]; norm_num
        · exfalso; exact h3 (by simpa only [hl1] using hj)
      · refine ⟨mkVec (fun _ => -1), hneg_car, fun j hj => ?_⟩
        fin_cases j
        · exfalso; exact h1 (by simpa only [hl0] using hj)
        · refine ⟨hneg_car, ?_⟩
          rw [inner_eq_sum, Fin.sum_univ_one]; simp only [unitIntervalPolytope, mkVec_apply]; norm_num
  rw [hQ_iff]
  constructor
  · rintro ⟨x, hxcar, hxS⟩
    refine ⟨fun ⟨h0, h2⟩ => hdisj02 ⟨x, hxcar, hxS _ h0, hxS _ h2⟩,
            fun ⟨h1, h3⟩ => hdisj13 ⟨x, hxcar, hxS _ h1, hxS _ h3⟩⟩
  · rintro ⟨hnot02, hnot13⟩
    have hall : ∀ i : Fin P.m, i = σ k0 ∨ i = σ k1 ∨ i = σ k2 ∨ i = σ k3 := by
      intro i
      have hlt : (σ.symm i).val < 4 := by omega
      rcases (show (σ.symm i).val = 0 ∨ (σ.symm i).val = 1 ∨
          (σ.symm i).val = 2 ∨ (σ.symm i).val = 3 by omega) with h | h | h | h
      · left; rw [← σ.apply_symm_apply i]; congr 1; exact Fin.ext h
      · right; left; rw [← σ.apply_symm_apply i]; congr 1; exact Fin.ext h
      · right; right; left; rw [← σ.apply_symm_apply i]; congr 1; exact Fin.ext h
      · right; right; right; rw [← σ.apply_symm_apply i]; congr 1; exact Fin.ext h
    by_cases h0 : σ k0 ∈ S
    · have h2 : σ k2 ∉ S := fun h => hnot02 ⟨h0, h⟩
      by_cases h1 : σ k1 ∈ S
      · have h3 : σ k3 ∉ S := fun h => hnot13 ⟨h1, h⟩
        obtain ⟨x, hxcar, hx0, hx1⟩ := hmeet01
        refine ⟨x, hxcar, fun i hi => ?_⟩
        rcases hall i with rfl | rfl | rfl | rfl
        · exact hx0
        · exact hx1
        · exact (h2 hi).elim
        · exact (h3 hi).elim
      · obtain ⟨x, hxcar, hx3, hx0⟩ := hmeet30
        refine ⟨x, hxcar, fun i hi => ?_⟩
        rcases hall i with rfl | rfl | rfl | rfl
        · exact hx0
        · exact (h1 hi).elim
        · exact (h2 hi).elim
        · exact hx3
    · by_cases h1 : σ k1 ∈ S
      · have h3 : σ k3 ∉ S := fun h => hnot13 ⟨h1, h⟩
        obtain ⟨x, hxcar, hx1, hx2⟩ := hmeet12
        refine ⟨x, hxcar, fun i hi => ?_⟩
        rcases hall i with rfl | rfl | rfl | rfl
        · exact (h0 hi).elim
        · exact hx1
        · exact hx2
        · exact (h3 hi).elim
      · obtain ⟨x, hxcar, hx2, hx3⟩ := hmeet23
        refine ⟨x, hxcar, fun i hi => ?_⟩
        rcases hall i with rfl | rfl | rfl | rfl
        · exact (h0 hi).elim
        · exact (h1 hi).elim
        · exact hx2
        · exact hx3

private lemma no_strong_polytope_two :
    ¬ ∃ P : Polytope 2, ¬ P.IsSimplex ∧ ¬ P.IsPrism ∧
        ∀ i j, P.Adjacent i j →
          P.dihedralAngle i j < (Real.pi + Real.arccos (-(1 / (2 : ℝ)))) / 3 := by
  rintro ⟨P, hns, hnp, hang⟩
  have hm3 : 3 ≤ P.m := polytope_two_m_ge_three P
  have hmne3 : P.m ≠ 3 := hns
  have hmne4 : P.m ≠ 4 := fun h => hnp (polytope_two_m_eq_four_isPrism P h)
  have hm5 : 5 ≤ P.m := by omega
  have hm0 : 0 < P.m := by omega
  obtain ⟨σ, φ, hmono, hbnd, hnorm⟩ := sorted_angles_of_polytope2 P
  have hex : ∃ k : Fin P.m, cycGap hm0 φ k ≤ 2 * Real.pi / 5 := by
    by_contra hall
    push Not at hall
    have hsum_gt : ∑ _k : Fin P.m, (2 * Real.pi / 5) < ∑ k : Fin P.m, cycGap hm0 φ k :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, hm0⟩, Finset.mem_univ _⟩ (fun k _ => hall k)
    rw [sum_cycGap, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_gt
    have hm5r : (5 : ℝ) ≤ (P.m : ℝ) := by exact_mod_cast hm5
    have hpi : 0 < Real.pi := Real.pi_pos
    nlinarith
  obtain ⟨k, hk_le⟩ := hex
  have hadj : P.Adjacent (σ k) (σ (cycNext hm0 k)) := cyc_adjacent hm3 hmono hbnd hnorm k
  have hlt := hang _ _ hadj
  have hΔpos : 0 < cycGap hm0 φ k := cycGap_pos hm0 hmono hbnd k
  have hΔlt : cycGap hm0 φ k < Real.pi := cycGap_lt_pi hm0 hmono hbnd hnorm k
  have hinner : inner ℝ (P.normal (σ k)) (P.normal (σ (cycNext hm0 k))) =
      Real.cos (cycGap hm0 φ k) := by
    rw [hnorm k, hnorm (cycNext hm0 k), inner_unitVec2]
    unfold cycNext cycGap
    split_ifs with h
    · rw [← Real.cos_neg]; congr 1; ring
    · rw [show φ k - φ ⟨0, hm0⟩ = 2 * Real.pi - (φ ⟨0, hm0⟩ + 2 * Real.pi - φ k) by ring,
        Real.cos_two_pi_sub]
  have hang_eq : P.dihedralAngle (σ k) (σ (cycNext hm0 k)) = Real.pi - cycGap hm0 φ k := by
    unfold Polytope.dihedralAngle
    rw [hinner, ← Real.cos_pi_sub]
    exact Real.arccos_cos (by linarith) (by linarith)
  have harccos_half : Real.arccos (-(1 / (2 : ℝ))) = 2 * Real.pi / 3 := by
    have hcos : Real.cos (2 * Real.pi / 3) = -(1 / (2 : ℝ)) := by
      rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
        Real.cos_pi_sub, Real.cos_pi_div_three]
    rw [← hcos]
    exact Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  rw [hang_eq, harccos_half] at hlt
  linarith [Real.pi_pos]

end OMA.P_mo_359838

theorem OMA.solution : type_of% @OMA.S_mo_359838.main := by
  constructor
  · intro d hd
    by_cases hd2 : d = 2
    · subst hd2
      exact ⟨OMA.P_mo_359838.pentagon, OMA.P_mo_359838.pentagon_not_simplex,
        OMA.P_mo_359838.pentagon_not_prism, OMA.P_mo_359838.pentagon_angles⟩
    · have hd3 : 3 ≤ d := by omega
      let h : ℝ := 3 * (d : ℝ)
      have hh : 1 ≤ h := by
        have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
        linarith
      refine ⟨OMA.P_mo_359838.pyramid d hd3 h hh, OMA.P_mo_359838.pyramid_not_simplex d hd3 h hh,
        OMA.P_mo_359838.pyramid_not_prism d hd3 h hh, fun i j hadj => ?_⟩
      exact lt_trans (OMA.P_mo_359838.pyramid_angles_strong d hd3 i j hadj)
        (OMA.P_mo_359838.strong_lt_weak d hd)
  · intro d hd
    constructor
    · intro hex
      by_contra hlt
      have hd2 : d = 2 := by omega
      subst hd2
      exact OMA.P_mo_359838.no_strong_polytope_two hex
    · intro hd3
      let h : ℝ := 3 * (d : ℝ)
      have hh : 1 ≤ h := by
        have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
        linarith
      exact ⟨OMA.P_mo_359838.pyramid d hd3 h hh, OMA.P_mo_359838.pyramid_not_simplex d hd3 h hh,
        OMA.P_mo_359838.pyramid_not_prism d hd3 h hh,
        OMA.P_mo_359838.pyramid_angles_strong d hd3⟩
