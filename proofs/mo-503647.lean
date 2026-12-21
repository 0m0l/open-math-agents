import OMAStatements.S_mo_503647

open OMA.S_mo_503647

namespace OMA.P_mo_503647

lemma order_eq (s : DiscSection) :
    meromorphicOrderAt s.value 0 = (s.exponent : WithTop ℤ) := by
  have hu : AnalyticAt ℂ (fun z => Complex.exp (s.logUnit z)) 0 :=
    s.analytic.cexp'
  have hz : MeromorphicAt (fun z : ℂ => z ^ s.exponent) 0 :=
    (analyticAt_id.meromorphicAt.zpow s.exponent)
  have hv : MeromorphicAt s.value 0 := hz.mul hu.meromorphicAt
  refine (meromorphicOrderAt_eq_int_iff hv).2
    ⟨_, hu, Complex.exp_ne_zero _, Filter.Eventually.of_forall ?_⟩
  intro z
  simp [DiscSection.value, smul_eq_mul]

lemma winding_eq (s : DiscSection) (b : BoundaryLog)
    (hb : ∀ t : ℝ, Complex.exp (b.path t) = s.value (circleParam t)) :
    winding b = s.exponent := by
  let L (t : ℝ) : ℂ := (s.exponent : ℂ) * ((t : ℂ) * periodC) +
    s.logUnit (circleParam t)
  have hL (t : ℝ) : Complex.exp (L t) = s.value (circleParam t) := by
    simp only [L, Complex.exp_add, Complex.exp_int_mul, DiscSection.value, circleParam]
  have hc : Continuous circleParam := by
    unfold circleParam
    fun_prop
  have hu := s.cont.comp hc
  have hLc : Continuous L := by
    dsimp only [L]
    fun_prop
  let D (t : ℝ) := b.path t - L t
  have hD (t : ℝ) : Complex.exp (D t) = 1 := by
    change Complex.exp (b.path t - L t) = 1
    rw [Complex.exp_sub, hb, ← hL, div_self (Complex.exp_ne_zero _)]
  have hconst := Complex.isCoveringMap_exp.const_of_comp (g := D)
    (b.cont.sub hLc) (fun a a' => Subtype.ext ((hD a).trans (hD a').symm))
    (1 : ℝ) (0 : ℝ)
  have hzero : circleParam 0 = 1 := by simp [circleParam]
  have hone : circleParam 1 = 1 := by
    simpa [circleParam, periodC] using Complex.exp_int_mul_two_pi_mul_I 1
  have hnum : b.path 1 = b.path 0 + (winding b : ℂ) * periodC :=
    Classical.choose_spec (Complex.exp_eq_exp_iff_exists_int.mp b.closedExp)
  change b.path 1 - L 1 = b.path 0 - L 0 at hconst
  simp only [L, hzero, hone, Complex.ofReal_zero, Complex.ofReal_one,
    zero_mul, one_mul, zero_add] at hconst
  have heq : (winding b : ℂ) * periodC = (s.exponent : ℂ) * periodC := by
    linear_combination hconst - hnum
  have hne : periodC ≠ 0 := by
    unfold periodC
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
      Complex.I_ne_zero
  exact_mod_cast mul_right_cancel₀ hne heq

end OMA.P_mo_503647

open OMA.P_mo_503647

theorem OMA.solution : type_of% @OMA.S_mo_503647.main := by
  constructor
  · intro s b hb
    rw [order_eq s, winding_eq s b hb]
  · intro I F _ ν s b hb
    have heq : degree s = obstruction b (curveChain ν) := by
      simp only [degree, curveChain, obstruction, map_sum, FreeAbelianGroup.lift_apply_of,
        order_eq, WithTop.untopD_coe]
      exact Finset.sum_congr rfl fun i _ => (winding_eq (s i) (b (ν i)) (hb i)).symm
    refine ⟨heq, ?_⟩
    intro B hB hd k hk hmem
    apply mul_ne_zero hk hd
    simpa [map_zsmul, zsmul_eq_mul, ← heq] using hB _ hmem
