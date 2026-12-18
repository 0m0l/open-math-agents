import OMAStatements.S_mo_17712

namespace OMA.X_mo_17712
open OMA.S_mo_17712

variable {N : ℕ}

noncomputable def T (A : Coeff N) (x : Fin N → ℝ) (i : Fin N) : ℝ :=
  ∑ j, ∑ k, ∑ l, A i j k l * x j * x k * x l

noncomputable def S (x : Fin N → ℝ) : ℝ := ∑ i, x i ^ 2

theorem q_eq (A : Coeff N) (x : Fin N → ℝ) : quartic A x = ∑ i, x i * T A x i := by
  unfold quartic T
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_
  ring

theorem q_smul (A : Coeff N) (c : ℝ) (x : Fin N → ℝ) :
    quartic A (c • x) = c ^ 4 * quartic A x := by
  unfold quartic
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem S_smul (c : ℝ) (x : Fin N → ℝ) : S (c • x) = c ^ 2 * S x := by
  unfold S; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem q_zero (A : Coeff N) : quartic A 0 = 0 := by simp [quartic]

theorem lin_deriv (x e : Fin N → ℝ) (i : Fin N) :
    HasDerivAt (fun t : ℝ => x i + t * e i) (e i) 0 := by
  simpa using ((hasDerivAt_id (0:ℝ)).mul_const (e i)).const_add (x i)

theorem hq_raw (A : Coeff N) (x e : Fin N → ℝ) :
    HasDerivAt (fun t : ℝ => quartic A (x + t • e))
      (∑ i, ∑ j, ∑ k, ∑ l, (A i j k l * e i * x j * x k * x l + A i j k l * x i * e j * x k * x l
        + A i j k l * x i * x j * e k * x l + A i j k l * x i * x j * x k * e l)) 0 := by
  unfold quartic
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  apply HasDerivAt.fun_sum; intro i _
  apply HasDerivAt.fun_sum; intro j _
  apply HasDerivAt.fun_sum; intro k _
  apply HasDerivAt.fun_sum; intro l _
  have := ((((lin_deriv x e i).const_mul (A i j k l)).mul (lin_deriv x e j)).mul
    (lin_deriv x e k)).mul (lin_deriv x e l)
  convert this using 1
  all_goals (try funext t)
  all_goals (try simp only [Pi.mul_apply, Pi.pow_apply, zero_mul, add_zero])
  all_goals (try ring)
  all_goals rfl

theorem rearr (A : Coeff N) (hA : TotallySymmetric A) (x e : Fin N → ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ l, (A i j k l * e i * x j * x k * x l + A i j k l * x i * e j * x k * x l
        + A i j k l * x i * x j * e k * x l + A i j k l * x i * x j * x k * e l))
      = 4 * ∑ i, e i * T A x i := by
  have P1 : (∑ i, ∑ j, ∑ k, ∑ l, A i j k l * e i * x j * x k * x l) = ∑ i, e i * T A x i := by
    unfold T
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_
    ring
  have P2 : (∑ i, ∑ j, ∑ k, ∑ l, A i j k l * x i * e j * x k * x l)
      = ∑ i, ∑ j, ∑ k, ∑ l, A i j k l * e i * x j * x k * x l := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [(hA j i k l).1]; ring
  have P3 : (∑ i, ∑ j, ∑ k, ∑ l, A i j k l * x i * x j * e k * x l)
      = ∑ i, ∑ j, ∑ k, ∑ l, A i j k l * e i * x j * x k * x l := by
    conv_lhs => enter [2, i]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [(hA j k i l).2.1, (hA j i k l).1]; ring
  have P4 : (∑ i, ∑ j, ∑ k, ∑ l, A i j k l * x i * x j * x k * e l)
      = ∑ i, ∑ j, ∑ k, ∑ l, A i j k l * e i * x j * x k * x l := by
    conv_lhs => enter [2, i, 2, j]; rw [Finset.sum_comm]
    conv_lhs => enter [2, i]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [(hA j k l i).2.2, (hA j k i l).2.1, (hA j i k l).1]; ring
  simp only [Finset.sum_add_distrib]
  rw [P2, P3, P4, P1]; ring

theorem hS (x e : Fin N → ℝ) :
    HasDerivAt (fun t : ℝ => S (x + t • e)) (∑ i, 2 * x i * e i) 0 := by
  unfold S
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  apply HasDerivAt.fun_sum; intro i _
  have := (lin_deriv x e i).pow 2
  convert this using 1
  all_goals (try funext t)
  all_goals (try simp only [Pi.mul_apply, Pi.pow_apply, zero_mul, add_zero])
  all_goals (try push_cast)
  all_goals (try ring)
  all_goals rfl

theorem S_nonneg (x : Fin N → ℝ) : 0 ≤ S x := Finset.sum_nonneg fun i _ => sq_nonneg _

end OMA.X_mo_17712

open OMA.S_mo_17712 OMA.X_mo_17712 in
theorem OMA.solution : type_of% @OMA.S_mo_17712.main := by
  intro N A hA
  constructor
  · rintro ⟨b, hb⟩ r ⟨x, hx, hr⟩
    have hq0 : ∀ y, 0 ≤ quartic A y := by
      intro y; by_contra hneg; push Not at hneg
      set t := (|b| + 1) / (-quartic A y) + 1 with ht
      have ht1 : 1 ≤ t := by
        have : 0 ≤ (|b|+1)/(-quartic A y) := div_nonneg (by positivity) (by linarith)
        linarith
      have h1 := hb (t • y)
      rw [q_smul] at h1
      have hne : quartic A y ≠ 0 := hneg.ne
      have h2 : t * quartic A y = -(|b|+1) + quartic A y := by
        rw [ht]; field_simp; try ring
      have h3 : t ≤ t ^ 4 := le_self_pow₀ ht1 (by norm_num)
      have h4 : t ^ 4 * quartic A y ≤ t * quartic A y := mul_le_mul_of_nonpos_right h3 hneg.le
      have := neg_abs_le b
      linarith
    have : quartic A x = r := by
      rw [q_eq]; simp only [T, hr]
      rw [show ∑ i, x i * (r * x i) = r * ∑ i, x i ^ 2 by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring, hx, mul_one]
    rw [← this]; exact hq0 x
  · intro hev
    refine ⟨0, fun y => ?_⟩
    by_cases hy : y = 0
    · subst hy; rw [q_zero]
    set K : Set (Fin N → ℝ) := {x | S x = 1} with hKdef
    have hcont : Continuous (fun x : Fin N → ℝ => S x) := by unfold S; fun_prop
    have hqcont : Continuous (fun x : Fin N → ℝ => quartic A x) := by unfold quartic; fun_prop
    have hK : IsCompact K := by
      apply Metric.isCompact_of_isClosed_isBounded
      · exact isClosed_eq hcont continuous_const
      · rw [Metric.isBounded_iff_subset_closedBall 0]
        refine ⟨1, fun x hx => ?_⟩
        rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
        intro i
        have : x i ^ 2 ≤ S x := Finset.single_le_sum (f := fun i => x i ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ i)
        rw [show S x = 1 from hx] at this
        rw [Real.norm_eq_abs]; exact (sq_le_one_iff_abs_le_one _).mp this
    have hSpos : ∀ z : Fin N → ℝ, z ≠ 0 → 0 < S z := by
      intro z hz
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
      exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ _, by have : z i ≠ 0 := hi; positivity⟩
    have hunit : ∀ z : Fin N → ℝ, z ≠ 0 → (Real.sqrt (S z))⁻¹ • z ∈ K := by
      intro z hz
      show S _ = 1
      rw [S_smul, inv_pow, Real.sq_sqrt (S_nonneg z)]
      exact inv_mul_cancel₀ (hSpos z hz).ne'
    obtain ⟨x0, hx0K, hmin⟩ := hK.exists_isMinOn ⟨_, hunit y hy⟩ hqcont.continuousOn
    set m := quartic A x0 with hm
    have hbound : ∀ z, m * S z ^ 2 ≤ quartic A z := by
      intro z
      by_cases hz : z = 0
      · subst hz; rw [q_zero]; simp [S]
      have h1 : m ≤ quartic A ((Real.sqrt (S z))⁻¹ • z) := hmin (hunit z hz)
      have hs := Real.sqrt_pos.mpr (hSpos z hz)
      have heq : z = Real.sqrt (S z) • ((Real.sqrt (S z))⁻¹ • z) := by
        rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
      have h2 : quartic A z = Real.sqrt (S z) ^ 4 * quartic A ((Real.sqrt (S z))⁻¹ • z) := by
        conv_lhs => rw [heq]
        rw [q_smul]
      have h3 : Real.sqrt (S z) ^ 4 = S z ^ 2 := by
        rw [show (4:ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (S_nonneg z)]
      rw [h2, h3]
      have := sq_nonneg (S z)
      nlinarith
    have hx0 : S x0 = 1 := hx0K
    have hgrad : ∀ e : Fin N → ℝ, ∑ i, e i * (T A x0 i - m * x0 i) = 0 := by
      intro e
      have hφ : HasDerivAt (fun t : ℝ => quartic A (x0 + t • e) - m * S (x0 + t • e) ^ 2)
          (4 * ∑ i, e i * T A x0 i - m * (↑2 * S (x0 + (0:ℝ) • e) ^ (2 - 1) * ∑ i, 2 * x0 i * e i)) 0 := by
        have := (hq_raw A x0 e).sub (((hS x0 e).pow 2).const_mul m)
        rw [rearr A hA] at this
        exact this
      have hmin' : IsLocalMin (fun t : ℝ => quartic A (x0 + t • e) - m * S (x0 + t • e) ^ 2) 0 := by
        apply Filter.Eventually.of_forall
        intro t
        simp only [zero_smul, add_zero, hx0]
        have := hbound (x0 + t • e)
        rw [← hm]; linarith
      have h0 := hmin'.hasDerivAt_eq_zero hφ
      simp only [zero_smul, add_zero, hx0] at h0
      have : ∑ i, e i * (T A x0 i - m * x0 i) = ∑ i, e i * T A x0 i - m * ∑ i, x0 i * e i := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [this]
      have h5 : ∑ i, 2 * x0 i * e i = 2 * ∑ i, x0 i * e i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [h5] at h0
      norm_num at h0
      linarith
    have hT : ∀ i, T A x0 i = m * x0 i := by
      have h := hgrad (fun i => T A x0 i - m * x0 i)
      have h' : ∀ i ∈ Finset.univ, (T A x0 i - m * x0 i) * (T A x0 i - m * x0 i) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg _)).mp h
      intro i
      have := h' i (Finset.mem_univ i)
      have := mul_self_eq_zero.mp this
      linarith
    have hm0 : 0 ≤ m := hev m ⟨x0, hx0, fun i => hT i⟩
    have := hbound y
    have := sq_nonneg (S y)
    nlinarith
