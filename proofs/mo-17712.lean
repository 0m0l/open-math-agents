import OMAStatements.S_mo_17712

open OMA.S_mo_17712

namespace OMA.P_mo_17712

variable {N : ℕ}

noncomputable def M (A : Coeff N) (a b c d : Fin N → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, A i j k l * a i * b j * c k * d l

theorem quartic_eq (A : Coeff N) (x : Fin N → ℝ) : quartic A x = M A x x x x := rfl

theorem M_swap12 (A : Coeff N) (hA : TotallySymmetric A) (a b c d : Fin N → ℝ) :
    M A a b c d = M A b a c d := by
  unfold M
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [(hA j i k l).1]; ring

theorem M_swap23 (A : Coeff N) (hA : TotallySymmetric A) (a b c d : Fin N → ℝ) :
    M A a b c d = M A a c b d := by
  unfold M
  conv_rhs => enter [2, i]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [(hA i k j l).2.1]; ring

theorem M_swap34 (A : Coeff N) (hA : TotallySymmetric A) (a b c d : Fin N → ℝ) :
    M A a b c d = M A a b d c := by
  unfold M
  conv_rhs => enter [2, i, 2, j]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [(hA i j l k).2.2]; ring

theorem term_deriv (A a1 b1 a2 b2 a3 b3 a4 b4 : ℝ) :
    HasDerivAt (fun t => A * (a1 + t * b1) * (a2 + t * b2) * (a3 + t * b3) * (a4 + t * b4))
      (A * b1 * a2 * a3 * a4 + A * a1 * b2 * a3 * a4 + A * a1 * a2 * b3 * a4 +
        A * a1 * a2 * a3 * b4) 0 := by
  have h : ∀ a b : ℝ, HasDerivAt (fun t => a + t * b) b 0 := fun a b => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
  have := ((((h a1 b1).const_mul A).mul (h a2 b2)).mul (h a3 b3)).mul (h a4 b4)
  exact this.congr_deriv (by simp only [Pi.mul_apply]; ring)

theorem line_deriv (A : Coeff N) (x v : Fin N → ℝ) :
    HasDerivAt (fun t : ℝ => M A (x + t • v) (x + t • v) (x + t • v) (x + t • v))
      (M A v x x x + M A x v x x + M A x x v x + M A x x x v) 0 := by
  have : M A v x x x + M A x v x x + M A x x v x + M A x x x v =
      ∑ i, ∑ j, ∑ k, ∑ l, (A i j k l * v i * x j * x k * x l + A i j k l * x i * v j * x k * x l +
        A i j k l * x i * x j * v k * x l + A i j k l * x i * x j * x k * v l) := by
    simp only [M, ← Finset.sum_add_distrib]
  rw [this]
  unfold M
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
    HasDerivAt.fun_sum fun k _ => HasDerivAt.fun_sum fun l _ => ?_
  exact term_deriv _ _ _ _ _ _ _ _ _

theorem quartic_smul (A : Coeff N) (c : ℝ) (x : Fin N → ℝ) :
    quartic A (c • x) = c ^ 4 * quartic A x := by
  unfold quartic
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem quartic_eq_dot (A : Coeff N) (x : Fin N → ℝ) :
    quartic A x = ∑ i, x i * ∑ j, ∑ k, ∑ l, A i j k l * x j * x k * x l := by
  unfold quartic
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem M_single (A : Coeff N) (x : Fin N → ℝ) (i : Fin N) :
    M A (Pi.single i 1) x x x = ∑ j, ∑ k, ∑ l, A i j k l * x j * x k * x l := by
  unfold M
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    simp [Pi.single_apply, hb]
  · simp

theorem nonneg_of_bdd (A : Coeff N) (b : ℝ) (hb : ∀ x, b ≤ quartic A x) (x : Fin N → ℝ) :
    0 ≤ quartic A x := by
  by_contra hneg
  push_neg at hneg
  set q := quartic A x with hq
  set t : ℝ := (|b| + 1) / (-q) + 1 with ht
  have ht1 : 1 ≤ t := by
    have : 0 ≤ (|b| + 1) / (-q) := div_nonneg (by positivity) (by linarith)
    linarith
  have htq : t * q = -(|b| + 1) + q := by
    have hq0 : q ≠ 0 := hneg.ne
    rw [ht]
    field_simp
  have ht4 : t ≤ t ^ 4 := by
    have : 1 ≤ t ^ 3 := one_le_pow₀ ht1
    nlinarith
  have h1 := hb (t • x)
  rw [quartic_smul, ← hq] at h1
  have h2 : t ^ 4 * q ≤ t * q := by nlinarith
  have h3 : b ≥ -|b| := neg_abs_le b
  linarith

end OMA.P_mo_17712

open OMA.P_mo_17712 in
theorem OMA.solution : type_of% @OMA.S_mo_17712.main := by
  intro N A hA
  constructor
  · rintro ⟨b, hb⟩ r ⟨x, hx1, hx2⟩
    have h0 := nonneg_of_bdd A b hb x
    rw [quartic_eq_dot] at h0
    simp only [hx2] at h0
    have : ∑ i, x i * (r * x i) = r * ∑ i, x i ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, hx1, mul_one] at h0
    exact h0
  · intro hev
    refine ⟨0, ?_⟩
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN
      intro x; simp [quartic]
    let S : Set (Fin N → ℝ) := {x | ∑ i, x i ^ 2 = 1}
    have hcont : Continuous (quartic A) := by unfold quartic; fun_prop
    have hSc : IsCompact S := by
      apply Metric.isCompact_of_isClosed_isBounded
      · exact isClosed_eq (by fun_prop) continuous_const
      · rw [Metric.isBounded_iff_subset_closedBall 0]
        refine ⟨1, fun x hx => ?_⟩
        rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
        intro i
        have hxi : x i ^ 2 ≤ ∑ j, x j ^ 2 :=
          Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
        have hx : ∑ j, x j ^ 2 = 1 := hx
        rw [Real.norm_eq_abs]
        rw [hx] at hxi
        exact abs_le_one_iff_mul_self_le_one.mpr (by nlinarith)
    have hSne : S.Nonempty := ⟨Pi.single ⟨0, hN⟩ 1, by
      show ∑ i, (Pi.single (⟨0, hN⟩ : Fin N) (1 : ℝ) : Fin N → ℝ) i ^ 2 = 1
      rw [Finset.sum_eq_single ⟨0, hN⟩]
      · simp
      · intro b _ hb; simp [Pi.single_apply, hb]
      · simp⟩
    obtain ⟨x0, hx0S, hmin⟩ := hSc.exists_isMinOn hSne hcont.continuousOn
    set m := quartic A x0 with hm
    have hx0 : ∑ i, x0 i ^ 2 = 1 := hx0S
    -- key inequality
    have key : ∀ y : Fin N → ℝ, m * (∑ i, y i ^ 2) ^ 2 ≤ quartic A y := by
      intro y
      set s := ∑ i, y i ^ 2 with hs
      have hs0 : 0 ≤ s := Finset.sum_nonneg fun i _ => sq_nonneg _
      rcases hs0.eq_or_lt with hs0 | hs0
      · have hy : y = 0 := by
          funext i
          have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (y j))).mp hs0.symm i
            (Finset.mem_univ i)
          simpa using this
        rw [← hs0, hy]
        have : quartic A 0 = 0 := by simp [quartic]
        rw [this]; simp
      · set c := Real.sqrt s with hc
        have hcpos : 0 < c := Real.sqrt_pos.mpr hs0
        have hcsq : c ^ 2 = s := Real.sq_sqrt hs0.le
        have huS : c⁻¹ • y ∈ S := by
          show ∑ i, (c⁻¹ • y) i ^ 2 = 1
          simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
          rw [← Finset.mul_sum, ← hs, inv_pow, hcsq, inv_mul_cancel₀ hs0.ne']
        have h1 := hmin huS
        simp only [Set.mem_setOf_eq] at h1
        have hy : y = c • (c⁻¹ • y) := by
          rw [smul_smul, mul_inv_cancel₀ hcpos.ne', one_smul]
        have h2 : quartic A y = c ^ 4 * quartic A (c⁻¹ • y) := by
          conv_lhs => rw [hy]
          exact quartic_smul A c _
        rw [h2]
        have : s ^ 2 = c ^ 4 := by rw [← hcsq]; ring
        rw [this]
        have hc4 : 0 ≤ c ^ 4 := by positivity
        nlinarith
    -- derivative condition
    have hderiv : ∀ v : Fin N → ℝ, M A v x0 x0 x0 = m * ∑ i, x0 i * v i := by
      intro v
      let g : ℝ → ℝ := fun t => M A (x0 + t • v) (x0 + t • v) (x0 + t • v) (x0 + t • v) -
        m * (∑ i, (x0 i + t * v i) ^ 2) ^ 2
      have hs : HasDerivAt (fun t => ∑ i, (x0 i + t * v i) ^ 2) (∑ i, 2 * x0 i * v i) 0 := by
        refine HasDerivAt.fun_sum fun i _ => ?_
        have h1 : HasDerivAt (fun t => x0 i + t * v i) (v i) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (x0 i)
        refine (h1.pow 2).congr_deriv ?_
        norm_num
      have h2 : HasDerivAt (fun t => m * (∑ i, (x0 i + t * v i) ^ 2) ^ 2)
          (m * (2 * 1 * ∑ i, 2 * x0 i * v i)) 0 := by
        have := (hs.pow 2).const_mul m
        refine this.congr_deriv ?_
        norm_num [hx0]
      have hg : HasDerivAt g ((M A v x0 x0 x0 + M A x0 v x0 x0 + M A x0 x0 v x0 + M A x0 x0 x0 v)
          - m * (2 * 1 * ∑ i, 2 * x0 i * v i)) 0 :=
        (line_deriv A x0 v).sub h2
      have hloc : IsLocalMin g 0 := by
        refine Filter.Eventually.of_forall fun t => ?_
        have h0 : g 0 = 0 := by
          simp only [g, zero_smul, add_zero, zero_mul]
          rw [hx0, ← quartic_eq, ← hm]; ring
        rw [h0]
        have := key (x0 + t • v)
        rw [quartic_eq] at this
        simp only [g, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
        linarith
      have := hloc.hasDerivAt_eq_zero hg
      have e2 : M A x0 v x0 x0 = M A v x0 x0 x0 := M_swap12 A hA x0 v x0 x0
      have e3 : M A x0 x0 v x0 = M A v x0 x0 x0 :=
        (M_swap23 A hA x0 x0 v x0).trans e2
      have e4 : M A x0 x0 x0 v = M A v x0 x0 x0 :=
        (M_swap34 A hA x0 x0 x0 v).trans e3
      rw [e2, e3, e4] at this
      have hsum : ∑ i, 2 * x0 i * v i = 2 * ∑ i, x0 i * v i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [hsum] at this
      linarith
    have heig : IsRealUnitEigenvalue A m := by
      refine ⟨x0, hx0, fun i => ?_⟩
      have := hderiv (Pi.single i 1)
      rw [M_single] at this
      rw [this]
      congr 1
      rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hb; simp [Pi.single_apply, hb]
      · simp
    have hm0 := hev m heig
    intro y
    have := key y
    have : 0 ≤ m * (∑ i, y i ^ 2) ^ 2 := by positivity
    linarith
