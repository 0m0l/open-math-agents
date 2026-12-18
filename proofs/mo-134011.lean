import OMAStatements.S_mo_134011

open Set Real Polynomial OMA.S_mo_134011
open scoped Topology

private theorem coeff_dx (P : Bivar) (k : ℕ) : (dx P).coeff k = (P.coeff k).derivative := rfl

private theorem coeff_euler (P : Bivar) (k : ℕ) :
    (P.derivative * X).coeff k = P.coeff k * (k : Polynomial ℝ) := by
  cases k with
  | zero => simp
  | succ k => simp [coeff_mul_X,coeff_derivative,Nat.cast_succ]

private theorem euler_degree (P : Bivar) : (P.derivative * X).natDegree ≤ P.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [coeff_euler,coeff_eq_zero_of_natDegree_lt hk,zero_mul]

private theorem degreeRule (H P : Bivar) (hH : 2 ≤ H.natDegree) (hP : P ≠ 0)
    (eq : dx P + H * P.derivative = P * H.derivative) : P.natDegree = H.natDegree := by
  let m := P.natDegree
  let n := H.natDegree
  have hn : 2 ≤ n := hH
  have e : dx P * X + H * (P.derivative * X) = P * (H.derivative * X) := by
    calc
      _ = (dx P + H * P.derivative) * X := by ring
      _ = _ := by rw [eq]; ring
  have hd : (dx P * X).coeff (m+n) = 0 := by
    obtain ⟨k,hk⟩ : ∃ k, n = k+1 := ⟨n-1,by omega⟩
    rw [hk,←Nat.add_assoc,coeff_mul_X,coeff_dx,coeff_eq_zero_of_natDegree_lt,derivative_zero]
    change m < m+k
    omega
  have top := congrArg (fun Q : Bivar ↦ Q.coeff (m+n)) e
  change (dx P * X + H * (P.derivative * X)).coeff (m+n) =
    (P * (H.derivative * X)).coeff (m+n) at top
  rw [coeff_add,hd,zero_add,coeff_mul_add_eq_of_natDegree_le (le_refl m) (euler_degree H)] at top
  conv at top => lhs; rw [Nat.add_comm,coeff_mul_add_eq_of_natDegree_le (le_refl n) (euler_degree P)]
  simp only [coeff_euler] at top
  have nz : H.coeff n * P.coeff m ≠ 0 := mul_ne_zero
    (leadingCoeff_ne_zero.mpr (by intro h; simp [h] at hH))
    (leadingCoeff_ne_zero.mpr hP)
  have he : (H.coeff n * P.coeff m) * ((m : Polynomial ℝ) - n) = 0 := by
    linear_combination top
  exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left nz)

private theorem characteristic (h L : ℝ × ℝ → ℝ) (hh : ContDiff ℝ 1 h) (hL : ContDiff ℝ 1 L)
    (y : ℝ → ℝ) (hy : Continuous y) (a b : ℝ) (_hab : a < b)
    (curve : ∀ t ∈ Ioo a b, HasDerivAt y (h (t,y t)) t) :
    (∀ t ∈ Ioo a b, fderiv ℝ L (t,y t) (1,h (t,y t)) =
       L (t,y t) * vertical h (t,y t)) ↔
    (∀ t ∈ Icc a b, L (t,y t) = L (a,y a) * exp (∫ s in a..t, vertical h (s,y s))) := by
  let F (t : ℝ) := L (t,y t)
  let v (t : ℝ) := vertical h (t,y t)
  let B (t : ℝ) := ∫ s in a..t, v s
  have cv : Continuous v :=
    (hh.continuous_fderiv (by norm_num)).clm_apply continuous_const |>.comp (continuous_id.prodMk hy)
  have cF : Continuous F := hL.continuous.comp (continuous_id.prodMk hy)
  have dB (t : ℝ) : HasDerivAt B (v t) t := (cv.integral_hasStrictDerivAt a t).hasDerivAt
  have cB : Continuous B := continuous_iff_continuousAt.mpr fun t ↦ (dB t).continuousAt
  have dF (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt F (fderiv ℝ L (t,y t) (1,h (t,y t))) t :=
    ((hL.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (curve t ht))
  change (∀ t ∈ Ioo a b, _ = F t * v t) ↔ ∀ t ∈ Icc a b, F t = F a * exp (B t)
  constructor
  · intro p t ht
    let Q (s : ℝ) := F s * exp (-B s)
    have cQ : Continuous Q := cF.mul (Real.continuous_exp.comp cB.neg)
    have dQ (s : ℝ) (hs : s ∈ Ioo a b) : HasDerivAt Q 0 s := by
      apply ((dF s hs).mul ((dB s).neg.exp)).congr_deriv
      rw [p s hs]
      ring
    rcases eq_or_lt_of_le ht.1 with h0 | hlt
    · subst t
      simp [B]
    obtain ⟨s,hs,eq⟩ := exists_hasDerivAt_eq_slope Q (fun _ ↦ 0) hlt cQ.continuousOn
      (fun r hr ↦ dQ r ⟨hr.1,hr.2.trans_le ht.2⟩)
    have eqQ := sub_eq_zero.mp ((div_eq_zero_iff.mp eq.symm).resolve_right (sub_ne_zero.mpr hlt.ne'))
    change F t * exp (-B t) = F a * exp (-B a) at eqQ
    have ba : B a = 0 := by simp [B]
    rw [ba,neg_zero,exp_zero,mul_one,exp_neg,←div_eq_mul_inv] at eqQ
    exact (div_eq_iff (exp_ne_zero _)).mp eqQ
  · intro form t ht
    have ev : F =ᶠ[𝓝 t] (fun s ↦ F a * exp (B s)) :=
      Filter.mem_of_superset (Icc_mem_nhds ht.1 ht.2) (fun s hs ↦ form s hs)
    have D := (((dB t).exp.const_mul (F a)).congr_of_eventuallyEq ev)
    rw [(dF t ht).unique D,form t ⟨ht.1.le,ht.2.le⟩]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_134011.main := by
  refine ⟨characteristic,?_,degreeRule,?_⟩
  · intro H P
    simp only [Polynomial.ext_iff,coeff_add,coeff_dx,coeff_mul,coeff_derivative]
  · intro N
    let P : Bivar := X^(N+1)
    refine ⟨P,P,by simp [P],by simp [P],?_⟩
    suffices dx P = 0 by rw [this,zero_add]
    apply Polynomial.ext
    intro k
    by_cases hk : k = N+1 <;> simp [coeff_dx,P,coeff_X_pow,hk]
