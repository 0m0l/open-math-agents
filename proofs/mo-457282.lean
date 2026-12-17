import OMAStatements.S_mo_457282
import Mathlib

namespace OMA.W265

open MeasureTheory Set OMA.S_mo_457282
open scoped ContDiff

noncomputable def bump : ContDiffBump (3 / 4 : ℝ) := ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩

noncomputable def psi : ℝ → ℝ := fun x => bump x

theorem psi_smooth : ContDiff ℝ ∞ psi := bump.contDiff

theorem psi_nonneg (x : ℝ) : 0 ≤ psi x := bump.nonneg

theorem psi_zero (x : ℝ) (h : x ∉ Icc (5 / 8 : ℝ) (7 / 8)) : psi x = 0 := by
  apply bump.zero_of_le_dist
  change (1 / 8 : ℝ) ≤ dist x (3 / 4)
  rw [Real.dist_eq]
  by_contra hc
  push Not at hc
  rw [abs_lt] at hc
  exact h ⟨by linarith [hc.1], by linarith [hc.2]⟩

theorem dpsi_zero (x : ℝ) (h : x ∉ Icc (5 / 8 : ℝ) (7 / 8)) : deriv psi x = 0 := by
  apply deriv_of_notMem_tsupport
  have : tsupport psi = Metric.closedBall (3 / 4 : ℝ) (1 / 8) := bump.tsupport_eq
  rw [this, Metric.mem_closedBall, Real.dist_eq]
  intro hc
  rw [abs_le] at hc
  exact h ⟨by linarith [hc.1], by linarith [hc.2]⟩

theorem psi_one (x : ℝ) (h : x ∈ Icc (11 / 16 : ℝ) (13 / 16)) : psi x = 1 := by
  apply bump.one_of_mem_closedBall
  change x ∈ Metric.closedBall (3 / 4 : ℝ) (1 / 16)
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem psi_hd (y : ℝ) : HasDerivAt psi (deriv psi y) y :=
  (psi_smooth.differentiable (by simp)).differentiableAt.hasDerivAt

theorem dpsi_cont : Continuous (deriv psi) := psi_smooth.continuous_deriv (by simp)

theorem psi_cont : Continuous psi := psi_smooth.continuous

noncomputable def q (n : ℕ) : ℝ := 2 ^ (n + 1)

theorem q_ge (n : ℕ) : 2 ≤ q n := by
  unfold q
  calc (2 : ℝ) = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)

theorem q_lt {n m : ℕ} (h : n < m) : 2 * q n ≤ q m := by
  unfold q
  calc 2 * (2 : ℝ) ^ (n + 1) = 2 ^ (n + 2) := by ring
    _ ≤ 2 ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (by omega)

def act (a x : ℝ) : Prop :=
  a * x ∈ Icc (5 / 8 : ℝ) (7 / 8) ∨ a * (1 - x) ∈ Icc (5 / 8 : ℝ) (7 / 8)

theorem pos_of (a t : ℝ) (ha : 2 ≤ a) (h : 5 / 8 ≤ a * t) : 0 < t := by
  by_contra hx
  push Not at hx
  have := mul_nonpos_of_nonneg_of_nonpos (by linarith : (0 : ℝ) ≤ a) hx
  linarith

theorem small_of (a t : ℝ) (ha : 2 ≤ a) (h1 : 5 / 8 ≤ a * t) (h2 : a * t ≤ 7 / 8) :
    t ≤ 7 / 16 := by
  have ht := pos_of a t ha h1
  nlinarith [mul_nonneg (sub_nonneg.2 ha) ht.le]

theorem big_of (a b t : ℝ) (ha : 2 ≤ a) (hab : 2 * a ≤ b) (h1 : 5 / 8 ≤ a * t)
    (h2 : b * t ≤ 7 / 8) : False := by
  have ht := pos_of a t ha h1
  nlinarith [mul_nonneg (sub_nonneg.2 hab) ht.le]

theorem act_excl (a b x : ℝ) (ha : 2 ≤ a) (hab : 2 * a ≤ b) (h1 : act a x) (h2 : act b x) :
    False := by
  have hb : 2 ≤ b := by linarith
  rcases h1 with ⟨h1l, h1u⟩ | ⟨h1l, h1u⟩ <;> rcases h2 with ⟨h2l, h2u⟩ | ⟨h2l, h2u⟩
  · exact big_of a b x ha hab h1l h2u
  · have := small_of a x ha h1l h1u
    have := small_of b (1 - x) hb h2l h2u
    linarith
  · have := small_of a (1 - x) ha h1l h1u
    have := small_of b x hb h2l h2u
    linarith
  · exact big_of a b (1 - x) ha hab h1l h2u

theorem act_unique (n m : ℕ) (x : ℝ) (h1 : act (q n) x) (h2 : act (q m) x) : n = m := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact act_excl _ _ x (q_ge n) (q_lt h) h1 h2
  · exact act_excl _ _ x (q_ge m) (q_lt h) h2 h1

theorem out_of (n : ℕ) (x : ℝ) (hx : x ∉ Ioo (0 : ℝ) 1) : q n * x ∉ Icc (5 / 8 : ℝ) (7 / 8) := by
  rintro ⟨h1, h2⟩
  have := pos_of _ _ (q_ge n) h1
  have := small_of _ _ (q_ge n) h1 h2
  exact hx ⟨by linarith, by linarith⟩

noncomputable def an (n : ℕ) : ℝ :=
  ∫ x in Ioo (0 : ℝ) 1, x ^ 2 * (deriv psi (q n * (1 - x)) * (q n * -1)) ^ 2

noncomputable def Ac : ℝ := ∫ y : ℝ, y ^ 2 * deriv psi y ^ 2

noncomputable def Bc : ℝ := ∫ y : ℝ, psi y ^ 2

noncomputable def Mn (n : ℕ) : ℝ := 1 + an n * q n / Bc

noncomputable def u (n : ℕ) : ℝ → ℝ := fun x => psi (q n * (1 - x)) + Mn n * psi (q n * x)

noncomputable def du (n : ℕ) : ℝ → ℝ := fun x =>
  deriv psi (q n * (1 - x)) * (q n * -1) + Mn n * (deriv psi (q n * x) * q n)

theorem u_hd (n : ℕ) (x : ℝ) : HasDerivAt (u n) (du n x) x := by
  have h1 : HasDerivAt (fun y : ℝ => q n * (1 - y)) (q n * -1) x :=
    ((hasDerivAt_id x).const_sub 1).const_mul (q n)
  have h2 : HasDerivAt (fun y : ℝ => q n * y) (q n) x := by
    simpa using (hasDerivAt_id x).const_mul (q n)
  have h3 := (psi_hd (q n * (1 - x))).comp x h1
  have h4 := ((psi_hd (q n * x)).comp x h2).const_mul (Mn n)
  exact h3.add h4

theorem u_smooth (n : ℕ) : ContDiff ℝ ∞ (u n) :=
  (psi_smooth.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))).add
    (contDiff_const.mul (psi_smooth.comp (contDiff_const.mul contDiff_id)))

theorem u_cont (n : ℕ) : Continuous (u n) := (u_smooth n).continuous

theorem du_cont (n : ℕ) : Continuous (du n) := by
  unfold du
  have := dpsi_cont
  fun_prop

theorem u_zero (n : ℕ) (x : ℝ) (h : ¬ act (q n) x) : u n x = 0 := by
  unfold u
  rw [psi_zero _ (fun hh => h (Or.inr hh)), psi_zero _ (fun hh => h (Or.inl hh))]
  simp

theorem du_zero (n : ℕ) (x : ℝ) (h : ¬ act (q n) x) : du n x = 0 := by
  unfold du
  rw [dpsi_zero _ (fun hh => h (Or.inr hh)), dpsi_zero _ (fun hh => h (Or.inl hh))]
  simp

theorem sq_sum_disj (s : Finset ℕ) (a : ℕ → ℝ)
    (h : ∀ n ∈ s, ∀ m ∈ s, a n ≠ 0 → a m ≠ 0 → n = m) :
    (∑ n ∈ s, a n) ^ 2 = ∑ n ∈ s, a n ^ 2 := by
  by_cases hex : ∃ n0 ∈ s, a n0 ≠ 0
  · obtain ⟨n0, hn0, hne⟩ := hex
    have h0 : ∀ m ∈ s, m ≠ n0 → a m = 0 := by
      intro m hm hmn
      by_contra hm0
      exact hmn (h m hm n0 hn0 hm0 hne)
    rw [Finset.sum_eq_single_of_mem n0 hn0 h0,
      Finset.sum_eq_single_of_mem n0 hn0 (fun m hm hmn => by rw [h0 m hm hmn]; ring)]
  · push Not at hex
    rw [Finset.sum_eq_zero hex, Finset.sum_eq_zero (fun m hm => by rw [hex m hm]; ring)]
    ring

theorem ci (f : ℝ → ℝ) (hf : Continuous f) : IntegrableOn f (Ioo (0 : ℝ) 1) :=
  (hf.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioo_subset_Icc_self

theorem Bc_pos : 0 < Bc := by
  unfold Bc
  refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 3 / 4)
    (psi_cont.pow 2) ?_ (fun y => sq_nonneg _) ?_
  · exact (bump.hasCompactSupport).comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  · rw [psi_one _ ⟨by norm_num, by norm_num⟩]
    norm_num

theorem Ac_nonneg : 0 ≤ Ac := integral_nonneg fun y => by positivity

theorem an_nonneg (n : ℕ) : 0 ≤ an n := integral_nonneg fun y => by positivity

theorem Rn (n : ℕ) :
    ∫ x in Ioo (0 : ℝ) 1, x ^ 2 * (deriv psi (q n * x) * q n) ^ 2 = (q n)⁻¹ * Ac := by
  have hq : 0 < q n := by linarith [q_ge n]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => by rw [dpsi_zero _ (out_of n x hx)]; ring)]
  have e : ∀ x : ℝ, x ^ 2 * (deriv psi (q n * x) * q n) ^ 2
      = (fun y : ℝ => y ^ 2 * deriv psi y ^ 2) (q n * x) := by
    intro x
    ring
  simp_rw [e]
  rw [Measure.integral_comp_mul_left (fun y : ℝ => y ^ 2 * deriv psi y ^ 2) (q n),
    abs_of_pos (inv_pos.2 hq), smul_eq_mul]
  rfl

theorem Tn (n : ℕ) : ∫ x in Ioo (0 : ℝ) 1, psi (q n * x) ^ 2 = (q n)⁻¹ * Bc := by
  have hq : 0 < q n := by linarith [q_ge n]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => by rw [psi_zero _ (out_of n x hx)]; ring)]
  rw [Measure.integral_comp_mul_left (fun y : ℝ => psi y ^ 2) (q n),
    abs_of_pos (inv_pos.2 hq), smul_eq_mul]
  rfl

noncomputable def Cc : ℝ := 2 * (Ac + Bc) / Bc

theorem Cc_pos : 0 < Cc := by
  unfold Cc
  have := Bc_pos
  have := Ac_nonneg
  positivity

theorem Hn (n : ℕ) :
    ∫ x in Ioo (0 : ℝ) 1, x ^ 2 * du n x ^ 2 ≤ Cc * ∫ x in Ioo (0 : ℝ) 1, u n x ^ 2 := by
  have hq : 0 < q n := by linarith [q_ge n]
  have hB := Bc_pos
  have hA := Ac_nonneg
  have ha := an_nonneg n
  have hM1 : 1 ≤ Mn n := by
    unfold Mn
    have : 0 ≤ an n * q n / Bc := by positivity
    linarith
  have c1 : Continuous fun x : ℝ => x ^ 2 * (deriv psi (q n * (1 - x)) * (q n * -1)) ^ 2 := by
    have := dpsi_cont
    fun_prop
  have c2 : Continuous fun x : ℝ => x ^ 2 * (deriv psi (q n * x) * q n) ^ 2 := by
    have := dpsi_cont
    fun_prop
  have c3 : Continuous fun x : ℝ => psi (q n * x) ^ 2 := by
    have := psi_cont
    fun_prop
  have c4 : Continuous fun x : ℝ => x ^ 2 * du n x ^ 2 := by
    have := du_cont n
    fun_prop
  have c5 : Continuous fun x : ℝ => u n x ^ 2 := (u_cont n).pow 2
  have I_le : ∫ x in Ioo (0 : ℝ) 1, x ^ 2 * du n x ^ 2
      ≤ 2 * an n + 2 * Mn n ^ 2 * ((q n)⁻¹ * Ac) := by
    have pt : ∀ x : ℝ, x ^ 2 * du n x ^ 2
        ≤ 2 * (x ^ 2 * (deriv psi (q n * (1 - x)) * (q n * -1)) ^ 2)
          + 2 * Mn n ^ 2 * (x ^ 2 * (deriv psi (q n * x) * q n) ^ 2) := by
      intro x
      unfold du
      nlinarith [mul_nonneg (sq_nonneg x) (sq_nonneg (deriv psi (q n * (1 - x)) * (q n * -1)
        - Mn n * (deriv psi (q n * x) * q n)))]
    have := setIntegral_mono (ci _ c4)
      (((ci _ c1).const_mul 2).add ((ci _ c2).const_mul (2 * Mn n ^ 2))) pt
    refine this.trans_eq ?_
    rw [integral_add' ((ci _ c1).const_mul 2) ((ci _ c2).const_mul (2 * Mn n ^ 2)),
      integral_const_mul, integral_const_mul, Rn]
    rfl
  have I_ge : Mn n ^ 2 * ((q n)⁻¹ * Bc) ≤ ∫ x in Ioo (0 : ℝ) 1, u n x ^ 2 := by
    rw [← Tn, ← integral_const_mul]
    refine setIntegral_mono ((ci _ c3).const_mul _) (ci _ c5) ?_
    intro x
    change Mn n ^ 2 * psi (q n * x) ^ 2 ≤ u n x ^ 2
    unfold u
    nlinarith [mul_nonneg (psi_nonneg (q n * (1 - x)))
      (mul_nonneg (by linarith : (0 : ℝ) ≤ Mn n) (psi_nonneg (q n * x))),
      sq_nonneg (psi (q n * (1 - x)))]
  have e : Mn n * ((q n)⁻¹ * Bc) = (q n)⁻¹ * Bc + an n := by
    unfold Mn
    field_simp
  have hqB : 0 ≤ (q n)⁻¹ * Bc := by positivity
  have hqA : 0 ≤ (q n)⁻¹ * Ac := by positivity
  have hMa : an n ≤ Mn n ^ 2 * ((q n)⁻¹ * Bc) := by
    have : Mn n * ((q n)⁻¹ * Bc) ≤ Mn n ^ 2 * ((q n)⁻¹ * Bc) := by
      apply mul_le_mul_of_nonneg_right _ hqB
      nlinarith
    linarith
  have e2 : Cc * (Mn n ^ 2 * ((q n)⁻¹ * Bc))
      = 2 * (Mn n ^ 2 * ((q n)⁻¹ * Bc)) + 2 * Mn n ^ 2 * ((q n)⁻¹ * Ac) := by
    unfold Cc
    field_simp
    ring
  have := mul_le_mul_of_nonneg_left I_ge Cc_pos.le
  linarith

theorem weak (w : ℝ → ℝ) (hw : ContDiff ℝ ∞ w) : IsWeakDeriv w (deriv w) := by
  intro φ hφ hc hsupp
  have hwd : ∀ x, HasDerivAt w (deriv w x) x := fun x =>
    (hw.differentiable (by simp)).differentiableAt.hasDerivAt
  have hφd : ∀ x, HasDerivAt φ (deriv φ x) x := fun x =>
    (hφ.differentiable (by simp)).differentiableAt.hasDerivAt
  have hwc : Continuous w := hw.continuous
  have hφc : Continuous φ := hφ.continuous
  have hwdc : Continuous (deriv w) := hw.continuous_deriv (by simp)
  have hφdc : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
  have key := integral_mul_deriv_eq_deriv_mul_of_integrable (u := w) (v := φ) (u' := deriv w)
    (v' := deriv φ) (fun x _ => hwd x) (fun x _ => hφd x)
    ((hwc.mul hφdc).integrable_of_hasCompactSupport hc.deriv.mul_left)
    ((hwdc.mul hφc).integrable_of_hasCompactSupport hc.mul_left)
    ((hwc.mul hφc).integrable_of_hasCompactSupport hc.mul_left)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact key
  · intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hsupp h)), mul_zero]
  · intro x hx
    rw [deriv_of_notMem_tsupport (fun h => hx (hsupp h)), mul_zero]

theorem inH (w : ℝ → ℝ) (hw : ContDiff ℝ ∞ w) : InH w (deriv w) := by
  have hwdc : Continuous (deriv w) := hw.continuous_deriv (by simp)
  refine ⟨hw.continuous.locallyIntegrable.locallyIntegrableOn _,
    hwdc.locallyIntegrable.locallyIntegrableOn _, weak w hw, ci _ ?_, ci _ ?_⟩
  · fun_prop
  · exact hw.continuous.pow 2

theorem inW (w : ℝ → ℝ) (hw : w ∈ Submodule.span ℝ (Set.range u)) :
    ∃ v, InH w v ∧
      ∫ x in Ioo (0 : ℝ) 1, x ^ 2 * v x ^ 2 ≤ Cc * ∫ x in Ioo (0 : ℝ) 1, w x ^ 2 := by
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hw
  have hw_eq : w = fun x => ∑ n ∈ c.support, c n * u n x := by
    rw [← hc]
    funext x
    simp [Finsupp.sum, Finset.sum_apply]
  have hsm : ContDiff ℝ ∞ w := by
    rw [hw_eq]
    exact ContDiff.sum fun n _ => contDiff_const.mul (u_smooth n)
  have hd : ∀ x, deriv w x = ∑ n ∈ c.support, c n * du n x := by
    intro x
    rw [hw_eq]
    exact (HasDerivAt.fun_sum fun n _ => (u_hd n x).const_mul (c n)).deriv
  refine ⟨deriv w, inH w hsm, ?_⟩
  have e1 : ∀ x : ℝ, x ^ 2 * deriv w x ^ 2
      = ∑ n ∈ c.support, c n ^ 2 * (x ^ 2 * du n x ^ 2) := by
    intro x
    rw [hd, sq_sum_disj, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun n _ => ?_
      ring
    · intro n _ m _ hn hm
      apply act_unique n m x
      · by_contra hna
        exact hn (by rw [du_zero n x hna, mul_zero])
      · by_contra hna
        exact hm (by rw [du_zero m x hna, mul_zero])
  have e2 : ∀ x : ℝ, w x ^ 2 = ∑ n ∈ c.support, c n ^ 2 * u n x ^ 2 := by
    intro x
    rw [hw_eq]
    change (∑ n ∈ c.support, c n * u n x) ^ 2 = _
    rw [sq_sum_disj]
    · refine Finset.sum_congr rfl fun n _ => ?_
      ring
    · intro n _ m _ hn hm
      apply act_unique n m x
      · by_contra hna
        exact hn (by rw [u_zero n x hna, mul_zero])
      · by_contra hna
        exact hm (by rw [u_zero m x hna, mul_zero])
  simp_rw [e1, e2]
  rw [integral_finsetSum, integral_finsetSum, Finset.mul_sum]
  · refine Finset.sum_le_sum fun n _ => ?_
    rw [integral_const_mul, integral_const_mul]
    have := mul_le_mul_of_nonneg_left (Hn n) (sq_nonneg (c n))
    linarith
  · intro n _
    refine (ci _ ?_).const_mul _
    exact (u_cont n).pow 2
  · intro n _
    refine (ci _ ?_).const_mul _
    have := du_cont n
    fun_prop

end OMA.W265

open MeasureTheory Set in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_457282.main) := by
  intro h
  obtain ⟨N, hN⟩ := h OMA.W265.Cc OMA.W265.Cc_pos (Submodule.span ℝ (Set.range OMA.W265.u))
    OMA.W265.inW (1 / 2) ⟨by norm_num, by norm_num⟩
  obtain ⟨c, hc0, hae⟩ := hN (fun i => OMA.W265.u i) (fun i => Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨i0, hi0⟩ : ∃ i, c i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hc0 (funext hcon)
  have hq := OMA.W265.q_ge i0
  have hqpos : 0 < OMA.W265.q (i0 : ℕ) := by linarith
  rw [ae_restrict_iff' measurableSet_Ioo, ae_iff] at hae
  have hsub : Ioo (1 - 13 / 16 / OMA.W265.q (i0 : ℕ)) (1 - 11 / 16 / OMA.W265.q (i0 : ℕ))
      ⊆ {x | ¬ (x ∈ Ioo (1 / 2 : ℝ) 1 → ∑ i, c i * OMA.W265.u i x = 0)} := by
    rintro x ⟨hx1, hx2⟩
    have h1 : 11 / 16 < OMA.W265.q (i0 : ℕ) * (1 - x) := by
      have : 11 / 16 / OMA.W265.q (i0 : ℕ) < 1 - x := by linarith
      rw [div_lt_iff₀ hqpos] at this
      linarith
    have h2 : OMA.W265.q (i0 : ℕ) * (1 - x) < 13 / 16 := by
      have : 1 - x < 13 / 16 / OMA.W265.q (i0 : ℕ) := by linarith
      rw [lt_div_iff₀ hqpos] at this
      linarith
    have hx0 : 0 < 1 - x := by
      by_contra hneg
      push Not at hneg
      have := mul_nonpos_of_nonneg_of_nonpos hqpos.le hneg
      linarith
    have hxhalf : 1 - x < 1 / 2 := by nlinarith
    have hact : OMA.W265.act (OMA.W265.q (i0 : ℕ)) x := Or.inr ⟨by linarith, by linarith⟩
    have hu0 : OMA.W265.u i0 x = 1 := by
      unfold OMA.W265.u
      rw [OMA.W265.psi_one _ ⟨h1.le, h2.le⟩, OMA.W265.psi_zero, mul_zero, add_zero]
      rintro ⟨_, hh⟩
      nlinarith
    have hsum : ∑ i, c i * OMA.W265.u i x = c i0 := by
      rw [Finset.sum_eq_single i0]
      · rw [hu0, mul_one]
      · intro j _ hj
        rw [OMA.W265.u_zero, mul_zero]
        intro hactj
        exact hj (Fin.ext (OMA.W265.act_unique _ _ x hactj hact))
      · intro hni
        exact absurd (Finset.mem_univ i0) hni
    intro himp
    rw [hsum] at himp
    exact hi0 (himp ⟨by linarith, by linarith⟩)
  have hz := measure_mono_null hsub hae
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hz
  have : (0 : ℝ) < 13 / 16 / OMA.W265.q (i0 : ℕ) - 11 / 16 / OMA.W265.q (i0 : ℕ) := by
    rw [← sub_div]
    positivity
  linarith
