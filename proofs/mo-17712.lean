import OMAStatements.S_mo_17712
open OMA.S_mo_17712
namespace OMAAux_S_mo_17712

theorem main_aux : ∀ (N : ℕ) (A : Coeff N), TotallySymmetric A →
    ((∃ b : ℝ, ∀ x : Fin N → ℝ, b ≤ quartic A x) ↔
      ∀ r : ℝ, IsRealUnitEigenvalue A r → 0 ≤ r)  := by
  intro N A hA
  have s12 : ∀ i j k l, A i j k l = A j i k l := fun i j k l => (hA i j k l).1
  have s23 : ∀ i j k l, A i j k l = A i k j l := fun i j k l => (hA i j k l).2.1
  have s34 : ∀ i j k l, A i j k l = A i j l k := fun i j k l => (hA i j k l).2.2
  let T : (Fin N → ℝ) → Fin N → ℝ := fun x i => ∑ j, ∑ k, ∑ l, A i j k l * x j * x k * x l
  have qT : ∀ x, quartic A x = ∑ i, x i * T x i := by
    intro x
    unfold quartic
    simp only [T, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  have qhom : ∀ (t : ℝ) x, quartic A (t • x) = t^4 * quartic A x := by
    intro t x
    unfold quartic
    simp only [Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  constructor
  · rintro ⟨b, hb⟩ r ⟨x, hx, he⟩
    have hq : quartic A x = r := by
      rw [qT]
      have : ∀ i, x i * T x i = r * x i^2 := by
        intro i
        have : T x i = r * x i := he i
        rw [this]; ring
      simp only [this, ← Finset.mul_sum, hx, mul_one]
    by_contra hr
    push Not at hr
    set t : ℝ := 1 + |b| / (-r) with ht
    have hnr : 0 < -r := by linarith
    have ht1 : 1 ≤ t := by
      have : 0 ≤ |b| / (-r) := div_nonneg (abs_nonneg _) hnr.le
      linarith
    have h1 := hb (t • x)
    rw [qhom, hq] at h1
    have h2 : t ≤ t^4 := le_self_pow₀ ht1 (by norm_num)
    have h3 : t * (-r) = -r + |b| := by
      rw [ht, add_mul, one_mul, div_mul_cancel₀ _ hnr.ne']
    have h4 := mul_le_mul_of_nonneg_right h2 hnr.le
    have := neg_abs_le b
    nlinarith
  · intro h
    refine ⟨0, fun y => ?_⟩
    by_cases hy : y = 0
    · subst hy
      simp [quartic]
    let n2 : (Fin N → ℝ) → ℝ := fun x => ∑ i, x i ^ 2
    have n2pos : ∀ x : Fin N → ℝ, x ≠ 0 → 0 < n2 x := by
      intro x hx
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
      exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ _, by
        have : x i ≠ 0 := hi
        positivity⟩
    have n2hom : ∀ (t : ℝ) x, n2 (t • x) = t^2 * n2 x := by
      intro t x
      simp only [n2, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_pow]
    have normalize : ∀ x : Fin N → ℝ, x ≠ 0 → ∃ t : ℝ, 0 < t ∧ n2 (t • x) = 1 := by
      intro x hx
      have hp := n2pos x hx
      refine ⟨(Real.sqrt (n2 x))⁻¹, inv_pos.mpr (Real.sqrt_pos.mpr hp), ?_⟩
      rw [n2hom, inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
    let S : Set (Fin N → ℝ) := {x | n2 x = 1}
    have hcont : Continuous n2 := by
      exact continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2
    have hqc : Continuous (quartic A) := by
      unfold quartic
      refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun l _ => ?_
      exact (((continuous_const.mul (continuous_apply i)).mul (continuous_apply j)).mul (continuous_apply k)).mul (continuous_apply l)
    have hS : IsCompact S := by
      refine (isCompact_univ_pi (fun _ : Fin N => isCompact_Icc (a := (-1:ℝ)) (b := 1))).of_isClosed_subset
        (isClosed_eq hcont continuous_const) ?_
      intro x hx i _
      have : x i ^ 2 ≤ 1 := by
        rw [← show n2 x = 1 from hx]
        exact Finset.single_le_sum (f := fun i => x i ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      exact abs_le.mp ((sq_le_one_iff_abs_le_one _).mp this)
    have hSne : S.Nonempty := by
      obtain ⟨t, _, ht⟩ := normalize y hy
      exact ⟨_, ht⟩
    obtain ⟨x0, hx0, hmin⟩ := hS.exists_isMinOn hSne hqc.continuousOn
    set r := quartic A x0 with hr
    have hbound : ∀ x : Fin N → ℝ, r * (n2 x)^2 ≤ quartic A x := by
      intro x
      by_cases hx : x = 0
      · subst hx
        simp [quartic, n2]
      obtain ⟨t, ht0, ht⟩ := normalize x hx
      have := hmin (show t • x ∈ S from ht)
      change r ≤ quartic A (t • x) at this
      rw [qhom] at this
      rw [n2hom] at ht
      have e : (t^2 * n2 x)^2 = 1 := by rw [ht, one_pow]
      have a := mul_le_mul_of_nonneg_right this (sq_nonneg (n2 x))
      have b : t^4 * quartic A x * (n2 x)^2 = quartic A x := by
        linear_combination (quartic A x) * e
      rwa [b] at a
    have eig : ∀ i, T x0 i = r * x0 i := by
      intro m
      let v : Fin N → ℝ := Pi.single m 1
      let c : ℝ → (Fin N → ℝ) := fun s => x0 + s • v
      have hc : ∀ i, HasDerivAt (fun s => c s i) (v i) 0 := by
        intro i
        have := ((hasDerivAt_id (0:ℝ)).mul_const (v i)).const_add (x0 i)
        simpa [c] using this
      have c0 : ∀ i, c 0 i = x0 i := by
        intro i; simp [c]
      have dq : HasDerivAt (fun s => quartic A (c s))
          (∑ i, ∑ j, ∑ k, ∑ l, (A i j k l * v i * x0 j * x0 k * x0 l + A i j k l * x0 i * v j * x0 k * x0 l
            + A i j k l * x0 i * x0 j * v k * x0 l + A i j k l * x0 i * x0 j * x0 k * v l)) 0 := by
        unfold quartic
        refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => HasDerivAt.fun_sum fun k _ => HasDerivAt.fun_sum fun l _ => ?_
        have := ((((hc i).const_mul (A i j k l)).mul (hc j)).mul (hc k)).mul (hc l)
        refine this.congr_deriv ?_
        simp only [c0, Pi.mul_apply]
        ring
      have e4 : (∑ i, ∑ j, ∑ k, ∑ l, (A i j k l * v i * x0 j * x0 k * x0 l + A i j k l * x0 i * v j * x0 k * x0 l
            + A i j k l * x0 i * x0 j * v k * x0 l + A i j k l * x0 i * x0 j * x0 k * v l)) = 4 * T x0 m := by
        have a1 : ∑ i, ∑ j, ∑ k, ∑ l, A i j k l * v i * x0 j * x0 k * x0 l = T x0 m := by
          rw [Finset.sum_eq_single m]
          · simp [T, v]
          · intro i _ hi
            simp [v, Pi.single_eq_of_ne hi]
          · simp
        have a2 : ∑ i, ∑ j, ∑ k, ∑ l, A i j k l * x0 i * v j * x0 k * x0 l = T x0 m := by
          rw [← a1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
          rw [s12 j i k l]; ring
        have a3 : ∑ i, ∑ j, ∑ k, ∑ l, A i j k l * x0 i * x0 j * v k * x0 l = T x0 m := by
          rw [← a2]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
          rw [s23 i k j l]; ring
        have a4 : ∑ i, ∑ j, ∑ k, ∑ l, A i j k l * x0 i * x0 j * x0 k * v l = T x0 m := by
          rw [← a3]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
          rw [s34 i j l k]; ring
        simp only [Finset.sum_add_distrib]
        rw [a1, a2, a3, a4]
        ring
      rw [e4] at dq
      have dn : HasDerivAt (fun s => n2 (c s)) (2 * x0 m) 0 := by
        have : HasDerivAt (fun s => n2 (c s)) (∑ i, 2 * x0 i * v i) 0 := by
          refine HasDerivAt.fun_sum fun i _ => ?_
          refine ((hc i).pow 2).congr_deriv ?_
          rw [c0]; norm_num
        refine this.congr_deriv ?_
        rw [Finset.sum_eq_single m]
        · simp [v]
        · intro i _ hi
          simp [v, Pi.single_eq_of_ne hi]
        · simp
      have dg := dq.sub ((dn.pow 2).const_mul r)
      have gmin : IsLocalMin (fun s => quartic A (c s) - r * (n2 (c s))^2) 0 := by
        refine Filter.Eventually.of_forall fun s => ?_
        have c00 : c 0 = x0 := by funext i; exact c0 i
        have : n2 x0 = 1 := hx0
        show quartic A (c 0) - r * (n2 (c 0))^2 ≤ quartic A (c s) - r * (n2 (c s))^2
        rw [c00, this, ← hr]
        have := hbound (c s)
        linarith
      have z := gmin.hasDerivAt_eq_zero dg
      have c00 : c 0 = x0 := by funext i; exact c0 i
      have n1 : n2 x0 = 1 := hx0
      simp only [c00, n1] at z
      norm_num at z
      linarith
    have hr0 : 0 ≤ r := h r ⟨x0, hx0, eig⟩
    exact le_trans (mul_nonneg hr0 (sq_nonneg _)) (hbound y)
end OMAAux_S_mo_17712

theorem OMA.solution : type_of% @OMA.S_mo_17712.main := by exact @OMAAux_S_mo_17712.main_aux
