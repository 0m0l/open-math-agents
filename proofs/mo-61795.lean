import OMAStatements.S_mo_61795
import Mathlib
-- Credit: @pankajarm
-- Proof: f = (prod x_i)^s * (sum x_i^2)^g with r < ns + 2g < ns, g < 0, is C^r (homogeneous),
-- but F restricted to lines in the e_n direction has unbounded s-th derivative near 0.

open Polynomial Filter Topology

namespace X332A

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem hom_norm (f : E → ℝ) (β : ℝ)
    (hsm : ∀ x ≠ 0, ∀ k : ℕ, ContDiffAt ℝ k f x)
    (hhom : ∀ t : ℝ, 0 < t → ∀ x, f (t • x) = t ^ β * f x)
    (k : ℕ) (x : E) (hx : x ≠ 0) (t : ℝ) (ht : 0 < t) :
    ‖iteratedFDeriv ℝ k f (t • x)‖ = t ^ (β - k) * ‖iteratedFDeriv ℝ k f x‖ := by
  set L : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (Units.mk0 t ht.ne') with hL
  have hLx : ∀ y, L y = t • y := fun y => rfl
  have h1 : f ∘ L = fun y => t ^ β * f y := by
    funext y; simp [hLx, hhom t ht]
  have h2 : iteratedFDeriv ℝ k (f ∘ L) x =
      (iteratedFDeriv ℝ k f (L x)).compContinuousLinearMap fun _ => (L : E →L[ℝ] E) := by
    simpa [iteratedFDerivWithin_univ] using
      L.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ (Set.mem_univ (L x)) k
  have h3 : iteratedFDeriv ℝ k (fun y => t ^ β * f y) x = t ^ β • iteratedFDeriv ℝ k f x := by
    simpa [smul_eq_mul] using iteratedFDeriv_const_smul_apply' (a := t ^ β) (hsm x hx k)
  have h4 : (iteratedFDeriv ℝ k f (L x)).compContinuousLinearMap
      (fun _ => (L : E →L[ℝ] E)) = t ^ k • iteratedFDeriv ℝ k f (L x) := by
    ext m
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.smul_apply]
    have : (fun i => (L : E →L[ℝ] E) (m i)) = fun i => (fun _ => t) i • m i := by
      funext i; exact hLx (m i)
    rw [this, ContinuousMultilinearMap.map_smul_univ]
    simp [Finset.prod_const]
  rw [h1, h4, h3, hLx] at h2
  have h5 : ‖t ^ k • iteratedFDeriv ℝ k f (t • x)‖ = ‖t ^ β • iteratedFDeriv ℝ k f x‖ := by
    rw [h2]
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos ht k),
    abs_of_pos (Real.rpow_pos_of_pos ht β)] at h5
  rw [Real.rpow_sub ht, Real.rpow_natCast, div_mul_eq_mul_div, ← h5]
  field_simp

theorem small_pow (M p : ℝ) (hp : 0 < p) :
    Tendsto (fun x : E => M * ‖x‖ ^ p) (𝓝 0) (𝓝 0) := by
  have h1 : Tendsto (fun x : E => ‖x‖) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_norm.tendsto (0 : E))
  have h2 : Tendsto (fun y : ℝ => y ^ p) (𝓝 0) (𝓝 0) := by
    simpa [Real.zero_rpow hp.ne'] using
      (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto
  simpa using (h2.comp h1).const_mul M

theorem hom_bound (f : E → ℝ) (β : ℝ)
    (hsm : ∀ x ≠ 0, ∀ k : ℕ, ContDiffAt ℝ k f x)
    (hhom : ∀ t : ℝ, 0 < t → ∀ x, f (t • x) = t ^ β * f x) (k : ℕ) :
    ∃ M, 0 ≤ M ∧ ∀ x ≠ 0, ‖iteratedFDeriv ℝ k f x‖ ≤ M * ‖x‖ ^ (β - k) := by
  have hc : ContinuousOn (fun y => ‖iteratedFDeriv ℝ k f y‖) (Metric.sphere (0 : E) 1) := by
    intro y hy
    have hy0 : y ≠ 0 := by
      intro h; simp [h] at hy
    have := ((hsm y hy0 (k + 1)).differentiableAt_iteratedFDeriv
      (by exact_mod_cast Nat.lt_succ_self k)).continuousAt
    exact this.norm.continuousWithinAt
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : E) 1).exists_bound_of_continuousOn hc
  refine ⟨max M 0, le_max_right _ _, fun x hx => ?_⟩
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  set y := ‖x‖⁻¹ • x with hy
  have hy1 : y ∈ Metric.sphere (0 : E) 1 := by
    simp [hy, norm_smul, hxn.ne']
  have hy0 : y ≠ 0 := by
    intro h; simp [h] at hy1
  have hxy : x = ‖x‖ • y := by
    simp [hy, smul_smul, hxn.ne']
  have e := hom_norm f β hsm hhom k y hy0 ‖x‖ hxn
  rw [← hxy] at e
  rw [e]
  have := hM y hy1
  simp only [Real.norm_eq_abs, abs_norm] at this
  rw [mul_comm]
  have hpos : 0 ≤ ‖x‖ ^ (β - k) := Real.rpow_nonneg hxn.le _
  exact mul_le_mul_of_nonneg_right (this.trans (le_max_left _ _)) hpos

theorem hom_bound' (f : E → ℝ) (β : ℝ)
    (hsm : ∀ x ≠ 0, ∀ k : ℕ, ContDiffAt ℝ k f x)
    (hhom : ∀ t : ℝ, 0 < t → ∀ x, f (t • x) = t ^ β * f x) (k : ℕ)
    (h0 : iteratedFDeriv ℝ k f 0 = 0) (hk : (k : ℝ) < β) :
    ∃ M, 0 ≤ M ∧ ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ M * ‖x‖ ^ (β - k) := by
  obtain ⟨M, hM0, hM⟩ := hom_bound f β hsm hhom k
  refine ⟨M, hM0, fun x => ?_⟩
  by_cases hx : x = 0
  · subst hx
    rw [h0, norm_zero]
    exact mul_nonneg hM0 (Real.rpow_nonneg (norm_nonneg _) _)
  · exact hM x hx

theorem hom_hasFDerivAt (f : E → ℝ) (β : ℝ)
    (hsm : ∀ x ≠ 0, ∀ k : ℕ, ContDiffAt ℝ k f x)
    (hhom : ∀ t : ℝ, 0 < t → ∀ x, f (t • x) = t ^ β * f x) (k : ℕ)
    (h0 : iteratedFDeriv ℝ k f 0 = 0) (hk : (k : ℝ) + 1 < β) :
    HasFDerivAt (iteratedFDeriv ℝ k f) (0 : E →L[ℝ] _) 0 := by
  obtain ⟨M, hM0, hM⟩ := hom_bound' f β hsm hhom k h0 (by linarith)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  simp only [zero_add, h0, sub_zero, ContinuousLinearMap.zero_apply]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have ht := (small_pow (E := E) M (β - k - 1) (by linarith)).eventually (gt_mem_nhds hc)
  filter_upwards [ht] with x hx
  by_cases hx0 : x = 0
  · simp [hx0, h0]
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have e : ‖x‖ ^ (β - k) = ‖x‖ ^ (β - k - 1) * ‖x‖ := by
    rw [Real.rpow_sub_one hxn.ne']; field_simp
  calc ‖iteratedFDeriv ℝ k f x‖ ≤ M * ‖x‖ ^ (β - k) := hM x
    _ = (M * ‖x‖ ^ (β - k - 1)) * ‖x‖ := by rw [e]; ring
    _ ≤ c * ‖x‖ := mul_le_mul_of_nonneg_right hx.le (norm_nonneg _)

theorem hom_contAt0 (f : E → ℝ) (β : ℝ)
    (hsm : ∀ x ≠ 0, ∀ k : ℕ, ContDiffAt ℝ k f x)
    (hhom : ∀ t : ℝ, 0 < t → ∀ x, f (t • x) = t ^ β * f x) (k : ℕ)
    (h0 : iteratedFDeriv ℝ k f 0 = 0) (hk : (k : ℝ) < β) :
    ContinuousAt (iteratedFDeriv ℝ k f) 0 := by
  obtain ⟨M, hM0, hM⟩ := hom_bound' f β hsm hhom k h0 hk
  rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) hM (small_pow M (β - k) (by linarith))

theorem hom_contDiff (f : E → ℝ) (β : ℝ) (r : ℕ) (hβ : (r : ℝ) < β) (hf0 : f 0 = 0)
    (hsm : ∀ x ≠ 0, ∀ k : ℕ, ContDiffAt ℝ k f x)
    (hhom : ∀ t : ℝ, 0 < t → ∀ x, f (t • x) = t ^ β * f x) :
    ContDiff ℝ r f := by
  have key : ∀ m : ℕ, m ≤ r → iteratedFDeriv ℝ m f 0 = 0 := by
    intro m
    induction m with
    | zero =>
      intro _
      ext v; simp [hf0]
    | succ m ih =>
      intro hm
      have h0 := ih (by omega)
      have hmr : (m : ℝ) + 1 < β := by
        have : ((m + 1 : ℕ) : ℝ) ≤ r := by exact_mod_cast hm
        push_cast at this; linarith
      have hd := hom_hasFDerivAt f β hsm hhom m h0 hmr
      rw [iteratedFDeriv_succ_eq_comp_left]
      rw [Function.comp_apply, hd.fderiv]; exact LinearIsometryEquiv.map_zero _
  rw [show ((r : ℕ) : WithTop ℕ∞) = ((r : ℕ∞) : WithTop ℕ∞) from rfl,
    contDiff_iff_continuous_differentiable]
  refine ⟨fun m hm => ?_, fun m hm => ?_⟩
  · have hm' : m ≤ r := by exact_mod_cast hm
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x = 0
    · subst hx
      exact hom_contAt0 f β hsm hhom m (key m hm') (by
        have : (m : ℝ) ≤ r := by exact_mod_cast hm'
        linarith)
    · exact ((hsm x hx (m + 1)).differentiableAt_iteratedFDeriv
        (by exact_mod_cast Nat.lt_succ_self m)).continuousAt
  · have hm' : m < r := by exact_mod_cast hm
    intro x
    by_cases hx : x = 0
    · subst hx
      exact (hom_hasFDerivAt f β hsm hhom m (key m hm'.le) (by
        have : ((m + 1 : ℕ) : ℝ) ≤ r := by exact_mod_cast hm'
        push_cast at this; linarith)).differentiableAt
    · exact (hsm x hx (m + 1)).differentiableAt_iteratedFDeriv
        (by exact_mod_cast Nat.lt_succ_self m)

end X332A

namespace X332B

theorem lead_coeff (k : ℕ) (x : Fin k → ℝ) : (∏ i, (X - C (x i))).coeff k = 1 := by
  have hm : (∏ i, (X - C (x i))).Monic := monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)
  have hd : (∏ i, (X - C (x i))).natDegree = k := by
    rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]; simp
  have := hm.coeff_natDegree; rwa [hd] at this

theorem newton2 (m : ℕ) (x : Fin (m + 2) → ℝ) :
    (∏ i, (X - C (x i))).coeff (m + 1) = -∑ i, x i ∧
    ∑ i, x i ^ 2 = ((∏ i, (X - C (x i))).coeff (m + 1)) ^ 2 -
      2 * (∏ i, (X - C (x i))).coeff m := by
  induction m with
  | zero =>
    rw [Fin.prod_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    have e : (X - C (x 0)) * (X - C (x 1)) =
        X ^ 2 - C (x 0 + x 1) * X + C (x 0 * x 1) := by
      simp only [C_add, C_mul]; ring
    rw [e]
    simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X, coeff_C]
    norm_num
    ring
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih (fun i => x (Fin.castSucc i))
    rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc (f := fun i => x i),
      Fin.sum_univ_castSucc (f := fun i => x i ^ 2)]
    have hl := lead_coeff (m + 2) (fun i => x (Fin.castSucc i))
    set P := ∏ i : Fin (m + 2), (X - C (x i.castSucc)) with hP
    set a := x (Fin.last (m + 2))
    have e1 : (P * (X - C a)).coeff (m + 1 + 1) = P.coeff (m + 1) - P.coeff (m + 1 + 1) * a :=
      coeff_mul_X_sub_C
    have e2 : (P * (X - C a)).coeff (m + 1) = P.coeff m - P.coeff (m + 1) * a :=
      coeff_mul_X_sub_C
    rw [e1, e2, hl, h1]
    refine ⟨by ring, ?_⟩
    rw [h2, h1]
    ring

theorem elem_zero {n : ℕ} (x : Fin n → ℝ) (h : 0 < n) :
    OMA.S_mo_61795.elementary x ⟨0, h⟩ = ∏ i, x i := by
  unfold OMA.S_mo_61795.elementary OMA.S_mo_61795.rootPoly
  rw [coeff_zero_eq_eval_zero, eval_prod]
  simp only [eval_sub, eval_X, eval_C, zero_sub]
  rw [Finset.prod_neg]
  simp only [Finset.card_univ, Fintype.card_fin]
  rw [← mul_assoc, ← pow_add, Nat.sub_zero, ← two_mul, pow_mul]
  simp

theorem coeff_cont {n : ℕ} (k : ℕ) :
    Continuous (fun x : Fin n → ℝ => (∏ i, (X - C (x i))).coeff k) := by
  have : ∀ (s : Finset (Fin n)) (k : ℕ),
      Continuous (fun x : Fin n → ℝ => (∏ i ∈ s, (X - C (x i))).coeff k) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro k; simp only [Finset.prod_empty]; exact continuous_const
    | insert a s ha ih =>
      intro k
      simp only [Finset.prod_insert ha]
      cases k with
      | zero =>
        simp only [mul_coeff_zero, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub]
        exact ((continuous_apply a).neg).mul (ih 0)
      | succ k =>
        simp only [coeff_X_sub_C_mul]
        exact (ih k).sub ((continuous_apply a).mul (ih (k + 1)))
  exact this Finset.univ k

theorem elem_cont {n : ℕ} : Continuous (fun x : Fin n → ℝ => OMA.S_mo_61795.elementary x) := by
  apply continuous_pi
  intro i
  unfold OMA.S_mo_61795.elementary OMA.S_mo_61795.rootPoly
  exact continuous_const.mul (coeff_cont i.val)

theorem elem_at_zero {n : ℕ} : OMA.S_mo_61795.elementary (0 : Fin n → ℝ) = 0 := by
  funext i
  unfold OMA.S_mo_61795.elementary OMA.S_mo_61795.rootPoly
  simp only [Pi.zero_apply, map_zero, sub_zero, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, coeff_X_pow]
  simp [i.isLt.ne]

theorem above_bound (ε : ℝ) (hε : 0 < ε) : ∀ m : ℕ, ∀ y : ℝ, ε * ((m : ℝ) - 1 / 2) ≤ y →
    (ε / 2) ^ m ≤ ∏ i ∈ Finset.range m, (y - ε * i) := by
  intro m
  induction m with
  | zero => intro y _; simp
  | succ m ih =>
    intro y hy
    push_cast at hy
    rw [Finset.prod_range_succ, pow_succ]
    have h1 := ih y (by nlinarith)
    have h2 : ε / 2 ≤ y - ε * m := by nlinarith
    exact mul_le_mul h1 h2 (by positivity) (le_trans (by positivity) h1)

theorem sign_bound (ε : ℝ) (hε : 0 < ε) : ∀ m k : ℕ, k ≤ m →
    (ε / 2) ^ m ≤ (-1) ^ (m - k) * ∏ i ∈ Finset.range m, (ε * ((k : ℝ) - 1 / 2) - ε * i) := by
  intro m
  induction m with
  | zero => intro k hk; simp
  | succ m ih =>
    intro k hk
    rcases Nat.lt_or_ge k (m + 1) with hlt | hge
    · have hkm : k ≤ m := by omega
      have h1 := ih k hkm
      rw [Finset.prod_range_succ, pow_succ, show m + 1 - k = (m - k) + 1 by omega, pow_succ]
      have hkr : (k : ℝ) ≤ m := by exact_mod_cast hkm
      have h2 : ε / 2 ≤ -(ε * ((k : ℝ) - 1 / 2) - ε * m) := by nlinarith
      have := mul_le_mul h1 h2 (by positivity) (le_trans (by positivity) h1)
      linarith [this]
    · have hk' : k = m + 1 := by omega
      subst hk'
      rw [Nat.sub_self, pow_zero, one_mul, Finset.prod_range_succ, pow_succ]
      push_cast
      have h1 := above_bound ε hε m (ε * ((m : ℝ) + 1 - 1 / 2)) (by nlinarith)
      have h2 : ε / 2 ≤ ε * ((m : ℝ) + 1 - 1 / 2) - ε * m := by nlinarith
      exact mul_le_mul h1 h2 (by positivity) (le_trans (by positivity) h1)

theorem ivt_root (Q : ℝ[X]) (a b : ℝ) (hab : a ≤ b) (h : Q.eval a * Q.eval b < 0) :
    ∃ z ∈ Set.Ioo a b, Q.eval z = 0 := by
  have hc : ContinuousOn (fun y => Q.eval y) (Set.Icc a b) := Q.continuousOn
  rcases lt_or_gt_of_ne (show Q.eval a ≠ 0 by intro h0; simp [h0] at h) with ha | ha
  · have hb : 0 < Q.eval b := by nlinarith
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Ioo hab hc ⟨ha, hb⟩
    exact ⟨z, hz, hz0⟩
  · have hb : Q.eval b < 0 := by nlinarith
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Ioo' hab hc ⟨hb, ha⟩
    exact ⟨z, hz, hz0⟩

theorem roots_exist (n : ℕ) (hn : 1 ≤ n) (ε : ℝ) (hε : 0 < ε) (c : ℝ)
    (hc : |c| < (ε / 2) ^ n) : ∃ z : Fin n → ℝ, (∀ i, |z i| ≤ ε * n) ∧
      ∏ i, (X - C (z i)) = ∏ i : Fin n, (X - C (ε * (i : ℝ))) + C c := by
  set Q := ∏ i : Fin n, (X - C (ε * (i : ℝ))) + C c with hQ
  have hev : ∀ y, Q.eval y = (∏ i ∈ Finset.range n, (y - ε * i)) + c := by
    intro y
    rw [hQ, eval_add, eval_prod, eval_C]
    simp only [eval_sub, eval_X, eval_C]
    rw [Fin.prod_univ_eq_prod_range (fun i => y - ε * (i : ℝ)) n]
  have hsign : ∀ k : ℕ, k ≤ n → 0 < (-1) ^ (n - k) * Q.eval (ε * ((k : ℝ) - 1 / 2)) := by
    intro k hk
    rw [hev, mul_add]
    have h1 := sign_bound ε hε n k hk
    have h2 : |(-1 : ℝ) ^ (n - k) * c| = |c| := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have h3 := neg_abs_le ((-1 : ℝ) ^ (n - k) * c)
    linarith
  have hroot : ∀ k : Fin n, ∃ z ∈ Set.Ioo (ε * ((k : ℝ) - 1 / 2)) (ε * (((k : ℕ) + 1 : ℕ) - 1 / 2)),
      Q.eval z = 0 := by
    intro k
    apply ivt_root
    · push_cast; nlinarith
    · have h1 := hsign k k.isLt.le
      have h2 := hsign (k + 1) k.isLt
      have e : n - k = (n - (k + 1)) + 1 := by omega
      rw [e, pow_succ] at h1
      have : 0 < ((-1 : ℝ) ^ (n - (k + 1))) ^ 2 * (-(Q.eval (ε * ((k : ℝ) - 1 / 2)) *
          Q.eval (ε * (((k + 1 : ℕ) : ℝ) - 1 / 2)))) := by nlinarith
      have hp : ((-1 : ℝ) ^ (n - (k + 1))) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [hp, one_mul] at this
      linarith
  choose z hz hz0 using hroot
  have hlt : ∀ k l : Fin n, k < l → z k < z l := by
    intro k l hkl
    have hk := (hz k).2
    have hl := (hz l).1
    have : ((k : ℕ) + 1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hkl
    push_cast at hk
    nlinarith
  have hinj : Function.Injective z := by
    intro k l h
    by_contra hne
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact (hlt k l h').ne h
    · exact (hlt l k h').ne h.symm
  refine ⟨z, fun i => ?_, ?_⟩
  · have h1 := (hz i).1
    have h2 := (hz i).2
    have hi : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
    push_cast at h2
    rw [abs_le]; constructor <;> nlinarith
  · have hmono : (∏ i, (X - C (z i))).Monic :=
      monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)
    have hdeg : (∏ i, (X - C (z i))).natDegree = n := by
      rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]; simp
    have hP : (∏ i : Fin n, (X - C (ε * (i : ℝ)))).Monic :=
      monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)
    have hPdeg : (∏ i : Fin n, (X - C (ε * (i : ℝ)))).natDegree = n := by
      rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
      simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one]
    have hQm : Q.Monic := by
      apply hP.add_of_left
      refine lt_of_le_of_lt degree_C_le ?_
      rw [degree_eq_natDegree hP.ne_zero, hPdeg]
      exact_mod_cast hn
    have hQdeg : Q.natDegree = n := by
      rw [hQ, natDegree_add_C, hPdeg]
    have hdvd : (∏ i, (X - C (z i))) ∣ Q := by
      apply Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C hinj)
      intro i
      exact dvd_iff_isRoot.mpr (hz0 i)
    exact (eq_of_monic_of_dvd_of_natDegree_le hmono hQm hdvd (by rw [hQdeg, hdeg])).symm

end X332B


namespace X332C

open X332A X332B

noncomputable def fF (n s : ℕ) (γ : ℝ) (x : Fin n → ℝ) : ℝ :=
  (∏ i, x i) ^ s * (∑ i, x i ^ 2) ^ γ

theorem fF_zero (n s : ℕ) (γ : ℝ) (hn : 1 ≤ n) (hs : 1 ≤ s) : fF n s γ 0 = 0 := by
  unfold fF
  have : (∏ i : Fin n, (0 : Fin n → ℝ) i) = 0 :=
    Finset.prod_eq_zero (i := ⟨0, by omega⟩) (Finset.mem_univ _) rfl
  rw [this, zero_pow (by omega), zero_mul]

theorem fF_perm (n s : ℕ) (γ : ℝ) (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    fF n s γ (x ∘ σ) = fF n s γ x := by
  unfold fF
  simp only [Function.comp_apply]
  rw [Equiv.prod_comp σ (fun i => x i), Equiv.sum_comp σ (fun i => x i ^ 2)]

theorem fF_hom (n s : ℕ) (γ : ℝ) (t : ℝ) (ht : 0 < t) (x : Fin n → ℝ) :
    fF n s γ (t • x) = t ^ (((n * s : ℕ) : ℝ) + 2 * γ) * fF n s γ x := by
  unfold fF
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have e : ∑ i, (t * x i) ^ 2 = t ^ 2 * ∑ i, x i ^ 2 := by
    rw [Finset.mul_sum]; congr 1; funext i; ring
  rw [e, Real.mul_rpow (by positivity) (Finset.sum_nonneg (fun i _ => sq_nonneg (x i))),
    Real.rpow_add ht, ← Real.rpow_natCast_mul ht.le 2 γ, Real.rpow_natCast]
  push_cast
  ring

theorem sumsq_pos {n : ℕ} (x : Fin n → ℝ) (hx : x ≠ 0) : 0 < ∑ i, x i ^ 2 := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra h; push_neg at h; exact hx (funext h)
  have h1 : x i ^ 2 ≤ ∑ j, x j ^ 2 :=
    Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
  have h2 : 0 < x i ^ 2 := by positivity
  linarith

theorem fF_smooth (n s : ℕ) (γ : ℝ) (x : Fin n → ℝ) (hx : x ≠ 0) (k : ℕ) :
    ContDiffAt ℝ k (fF n s γ) x := by
  unfold fF
  apply ContDiffAt.mul
  · apply ContDiffAt.pow
    apply ContDiff.contDiffAt
    exact contDiff_prod (fun i _ => contDiff_apply ℝ ℝ i)
  · apply ContDiffAt.rpow_const_of_ne
    · apply ContDiff.contDiffAt
      exact ContDiff.sum (fun i _ => (contDiff_apply ℝ ℝ i).pow 2)
    · exact (sumsq_pos x hx).ne'

theorem fF_contDiff (n s r : ℕ) (hn : 1 ≤ n) (hs : 1 ≤ s) (γ : ℝ)
    (hβ : (r : ℝ) < ((n * s : ℕ) : ℝ) + 2 * γ) : ContDiff ℝ r (fF n s γ) :=
  hom_contDiff (fF n s γ) _ r hβ (fF_zero n s γ hn hs) (fun x hx k => fF_smooth n s γ x hx k)
    (fun t ht x => fF_hom n s γ t ht x)

end X332C

namespace X332D

theorem line_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : E → ℝ) (U : Set E)
    (hU : IsOpen U) (s : ℕ) (hFU : ContDiffOn ℝ s F U) (y v : E) (hy : y ∈ U) :
    iteratedDeriv s (fun u : ℝ => F (y + u • v)) 0 = iteratedFDeriv ℝ s F y (fun _ => v) := by
  set G : E → ℝ := fun w => F (y + w) with hG
  set V : Set E := (fun w => y + w) ⁻¹' U with hV
  have hVo : IsOpen V := hU.preimage (continuous_const.add continuous_id)
  have hGV : ContDiffOn ℝ s G V :=
    hFU.comp (contDiffOn_const.add contDiffOn_id) (fun w hw => hw)
  set L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight v with hL
  have hLu : ∀ u : ℝ, L u = u • v := fun u => rfl
  have hLo : IsOpen (L ⁻¹' V) := hVo.preimage L.continuous
  have h0V : L 0 ∈ V := by simp [hV, hLu, hy]
  have h0LV : (0 : ℝ) ∈ L ⁻¹' V := h0V
  have hg : (fun u : ℝ => F (y + u • v)) = G ∘ L := by
    funext u; simp [hG, hLu]
  rw [iteratedDeriv_eq_iteratedFDeriv, hg,
    ← iteratedFDerivWithin_of_isOpen s hLo h0LV,
    L.iteratedFDerivWithin_comp_right hGV hVo.uniqueDiffOn hLo.uniqueDiffOn h0V le_rfl,
    iteratedFDerivWithin_of_isOpen s hVo h0V]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, hLu, one_smul,
    map_zero]
  rw [hG, iteratedFDeriv_comp_add_left, zero_smul, add_zero]

end X332D

namespace X332E

open X332A X332B X332C X332D OMA.S_mo_61795

theorem no_F (m s : ℕ) (hs : 1 ≤ s) (γ : ℝ) (hγ : γ < 0) (F : (Fin (m + 2) → ℝ) → ℝ)
    (hF : ContDiffAt ℝ s F 0)
    (hE : ∀ᶠ x in 𝓝 (0 : Fin (m + 2) → ℝ), fF (m + 2) s γ x = F (elementary x)) : False := by
  obtain ⟨ρ, hρ, hρE⟩ := Metric.eventually_nhds_iff.mp hE
  obtain ⟨U, hU, hFU⟩ := hF.contDiffOn (m := s) le_rfl (by simp)
  obtain ⟨ρ1, hρ1, hballU⟩ := Metric.mem_nhds_iff.mp hU
  have hFb : ContDiffOn ℝ s F (Metric.ball 0 ρ1) := hFU.mono hballU
  have hcont : ContinuousOn (iteratedFDeriv ℝ s F) (Metric.ball 0 ρ1) :=
    (hFb.continuousOn_iteratedFDerivWithin le_rfl Metric.isOpen_ball.uniqueDiffOn).congr
      (fun y hy => (iteratedFDerivWithin_of_isOpen s Metric.isOpen_ball hy).symm)
  have hcA := hcont.continuousAt (Metric.ball_mem_nhds 0 hρ1)
  set M := ‖iteratedFDeriv ℝ s F 0‖ + 1 with hM
  obtain ⟨ρ2, hρ2, hρ2M⟩ := Metric.eventually_nhds_iff.mp
    (hcA.norm.eventually (gt_mem_nhds (lt_add_one ‖iteratedFDeriv ℝ s F 0‖)))
  set e0 : Fin (m + 2) → ℝ := Pi.single 0 1 with he0
  set K := M * ‖e0‖ ^ s with hK
  set S2 : ℝ := ∑ i : Fin (m + 2), ((i : ℕ) : ℝ) ^ 2 with hS2def
  have hS2 : 0 < S2 := by
    have h1 : (((1 : Fin (m + 2)) : ℕ) : ℝ) ^ 2 ≤ S2 :=
      Finset.single_le_sum (f := fun i : Fin (m + 2) => ((i : ℕ) : ℝ) ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ _)
    have h2 : (((1 : Fin (m + 2)) : ℕ) : ℝ) ^ 2 = 1 := by
      simp [Fin.val_one]
    linarith
  set b : Fin (m + 2) → ℝ := fun i => ((i : ℕ) : ℝ) with hb
  have ev1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * ((m + 2 : ℕ) : ℝ) < ρ := by
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    have : Tendsto (fun ε : ℝ => ε * ((m + 2 : ℕ) : ℝ)) (𝓝 0) (𝓝 (0 * ((m + 2 : ℕ) : ℝ))) :=
      tendsto_id.mul_const _
    rw [zero_mul] at this
    exact this.eventually (gt_mem_nhds hρ)
  have ev2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), dist (elementary (ε • b)) 0 < min ρ1 ρ2 := by
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    have hc : Continuous fun ε : ℝ => elementary (ε • b) :=
      elem_cont.comp (continuous_id.smul continuous_const)
    have := hc.tendsto 0
    simp only [zero_smul, elem_at_zero] at this
    exact (Metric.tendsto_nhds.mp this) _ (lt_min hρ1 hρ2)
  have ev3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), K < (ε ^ 2 * S2) ^ γ := by
    have t1 : Tendsto (fun ε : ℝ => ε ^ 2 * S2) (𝓝[>] 0) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · apply Tendsto.mono_left _ nhdsWithin_le_nhds
        have : Tendsto (fun ε : ℝ => ε ^ 2 * S2) (𝓝 0) (𝓝 ((0 : ℝ) ^ 2 * S2)) :=
          (tendsto_id.pow 2).mul_const _
        simpa using this
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        exact mul_pos (pow_pos hε 2) hS2
    exact ((tendsto_rpow_neg_nhdsGT_zero hγ).comp t1).eventually (eventually_gt_atTop K)
  obtain ⟨ε, ⟨⟨h1, h2⟩, h3⟩, hεpos⟩ := (((ev1.and ev2).and ev3).and self_mem_nhdsWithin).exists
  have hε : 0 < ε := hεpos
  set y := elementary (ε • b) with hy
  have hrp : rootPoly (ε • b) = ∏ i : Fin (m + 2), (X - C (ε * ((i : ℕ) : ℝ))) := rfl
  have hy0 : y 0 = 0 := by
    have := elem_zero (ε • b) (by omega)
    rw [show (⟨0, by omega⟩ : Fin (m + 2)) = 0 from rfl] at this
    rw [hy, this]
    exact Finset.prod_eq_zero (i := 0) (Finset.mem_univ _) (by simp [hb])
  set κ : ℝ := if m = 0 then 2 else 0 with hκ
  set A := ε ^ 2 * S2 with hA
  have hsumb : ∑ i, (ε • b) i ^ 2 = A := by
    rw [hA, hS2def, Finset.mul_sum]
    congr 1; funext i; simp [hb]; ring
  have key : ∀ u : ℝ, |u| < (ε / 2) ^ (m + 2) → F (y + u • e0) = u ^ s * (A - κ * u) ^ γ := by
    intro u hu
    obtain ⟨z, hzb, hzp⟩ := roots_exist (m + 2) (by omega) ε hε ((-1) ^ (m + 2) * u) (by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact hu)
    have hzpoly : rootPoly z = rootPoly (ε • b) + C ((-1) ^ (m + 2) * u) := by
      rw [hrp]; exact hzp
    have hel : elementary z = y + u • e0 := by
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hy]
      unfold elementary
      rw [hzpoly, coeff_add, coeff_C]
      by_cases hi : i = 0
      · subst hi
        simp only [Fin.val_zero, if_true, he0, Pi.single_eq_same, mul_one, Nat.sub_zero]
        rw [mul_add, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
        norm_num
      · have hi' : (i : ℕ) ≠ 0 := by
          intro h; apply hi; exact Fin.ext h
        simp [hi', he0, Pi.single_eq_of_ne hi]
    have hzn : ‖z‖ < ρ := by
      refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_) h1
      intro i; rw [Real.norm_eq_abs]; exact hzb i
    have hFz := hρE (show dist z 0 < ρ by simpa using hzn)
    rw [← hel, ← hFz]
    unfold fF
    have hprod : ∏ i, z i = u := by
      rw [← elem_zero z (by omega), hel]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [show (⟨0, by omega⟩ : Fin (m + 2)) = 0 from rfl, hy0, he0, Pi.single_eq_same]
      ring
    have hsum : ∑ i, z i ^ 2 = A - κ * u := by
      obtain ⟨_, hz2⟩ := newton2 m z
      obtain ⟨_, hb2⟩ := newton2 m (ε • b)
      have hz' : (∏ i, (X - C (z i))) = rootPoly (ε • b) + C ((-1) ^ (m + 2) * u) := hzpoly
      have hb' : (∏ i, (X - C ((ε • b) i))) = rootPoly (ε • b) := rfl
      rw [hz2, hz', coeff_add, coeff_add, coeff_C, coeff_C, ← hsumb, hb2, hb', hκ]
      by_cases hm : m = 0
      · subst hm; simp; ring
      · simp [hm]
    rw [hprod, hsum]
  have hEv : (fun u : ℝ => F (y + u • e0)) =ᶠ[𝓝 0] fun u => u ^ s * (A - κ * u) ^ γ := by
    rw [Filter.EventuallyEq, Metric.eventually_nhds_iff]
    refine ⟨(ε / 2) ^ (m + 2), by positivity, fun u hu => key u ?_⟩
    simpa [Real.dist_eq] using hu
  have hApos : 0 < A := mul_pos (pow_pos hε 2) hS2
  have hD2 : iteratedDeriv s (fun u : ℝ => u ^ s * (A - κ * u) ^ γ) 0 = s.factorial * A ^ γ := by
    have hc1 : ContDiffAt ℝ s (fun u : ℝ => u ^ s) 0 := (contDiff_id.pow s).contDiffAt
    have hc2 : ContDiffAt ℝ s (fun u : ℝ => (A - κ * u) ^ γ) 0 := by
      apply ContDiffAt.rpow_const_of_ne
      · exact (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id))
      · simp [hApos.ne']
    rw [iteratedDeriv_fun_mul hc1 hc2, Finset.sum_eq_single s]
    · simp [Nat.descFactorial_self]
    · intro i hi hne
      simp only [Finset.mem_range] at hi
      simp only [iteratedDeriv_pow]
      have : s - i ≠ 0 := by omega
      simp [this]
    · intro h; simp at h
  have hymem : y ∈ Metric.ball (0 : Fin (m + 2) → ℝ) ρ1 :=
    lt_of_lt_of_le h2 (min_le_left _ _)
  have hD3 := line_deriv F (Metric.ball 0 ρ1) Metric.isOpen_ball s hFb y e0 hymem
  rw [hEv.iteratedDeriv_eq s, hD2] at hD3
  have hbd : ‖iteratedFDeriv ℝ s F y‖ < M := hρ2M (lt_of_lt_of_le h2 (min_le_right _ _))
  have hle : |(s.factorial : ℝ) * A ^ γ| ≤ K := by
    rw [hD3, ← Real.norm_eq_abs]
    refine le_trans (ContinuousMultilinearMap.le_opNorm _ _) ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hK]
    exact mul_le_mul_of_nonneg_right hbd.le (by positivity)
  have hfac : (1 : ℝ) ≤ s.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero s)
  have hpos : 0 < A ^ γ := Real.rpow_pos_of_pos hApos γ
  rw [abs_of_pos (by positivity)] at hle
  have : A ^ γ ≤ (s.factorial : ℝ) * A ^ γ := le_mul_of_one_le_left hpos.le hfac
  linarith

end X332E

theorem OMA.solution : type_of% @OMA.S_mo_61795.main := by
  intro n r s hn hrs
  have hs : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · subst h; simp at hrs
    · exact h
  set γ : ℝ := ((r : ℝ) + 1 / 2 - ((n * s : ℕ) : ℝ)) / 2 with hγdef
  have hrs' : ((r : ℕ) : ℝ) + 1 ≤ ((n * s : ℕ) : ℝ) := by exact_mod_cast hrs
  have hγ : γ < 0 := by rw [hγdef]; linarith
  refine ⟨X332C.fF n s γ, ?_, ?_, ?_⟩
  · exact X332C.fF_contDiff n s r (by omega) hs γ (by rw [hγdef]; linarith)
  · intro σ x; exact X332C.fF_perm n s γ σ x
  · rintro ⟨F, hF, hE⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    exact X332E.no_F m s hs γ hγ F hF hE
