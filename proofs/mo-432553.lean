import OMAStatements.S_mo_432553

open OMA.S_mo_432553
open Set Filter Topology

namespace OMA.P_mo_432553

lemma growth (n : ℕ) (hn : 5 ≤ n) :
    (n : ℝ)^2 + 3 * n + 3 ≤ 3 * (2 : ℝ)^n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [Nat.cast_succ, pow_succ (2 : ℝ) n]
    have hnr : (5 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [sq_nonneg ((n : ℝ) - 5)]

lemma separation (n : ℕ) (hn : 5 ≤ n) :
    taylorApprox (1 / (n : ℝ)) (0, 0, 1) n = flow 1 (0, 0, 1) ∧
      1 ≤ dist (twoStepApprox (1 / (n : ℝ)) (0, 0, 1) n) (flow 1 (0, 0, 1)) := by
  have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ht : (n : ℝ) * (1 / (n : ℝ)) = 1 := by field_simp
  constructor
  · rw [taylorApprox, ht]
  · simp only [twoStepApprox, ht, Prod.dist_eq, flow, Real.dist_eq]
    apply le_trans _ (le_max_left _ _)
    have hg := growth n hn
    have hh : 1 ≤ 3 * (1 / (n : ℝ))^2 * ((2 : ℝ)^n - (n : ℝ) - 1) := by
      rw [div_pow, one_pow]
      rw [← mul_div_assoc, div_mul_eq_mul_div₀]
      apply (le_div_iff₀ (sq_pos_of_pos hp)).mpr
      linarith
    apply le_trans _ (neg_le_abs _)
    linarith

end OMA.P_mo_432553

theorem OMA.solution : type_of% @OMA.S_mo_432553.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, OMA.P_mo_432553.separation, ?_, ?_⟩
  · intro u v huv
    obtain ⟨a,b,c⟩ := u
    obtain ⟨d,e,f⟩ := v
    have h0 := congrFun huv 0
    have h1 := congrFun huv 1
    have hm := congrFun huv (-1)
    norm_num [profile] at h0 h1 hm
    have hab : a = d := by linarith
    have hbe : b = e := by linarith
    have hcf : c = f := by linarith
    simp [hab,hbe,hcf]
  · unfold flow
    fun_prop
  · rintro ⟨a,b,c⟩
    simp [flow]
  · rintro t s ⟨a,b,c⟩
    simp [flow]
    constructor <;> (try simp) <;> ring <;> simp
  · rintro t ⟨a,b,c⟩ x
    simp [profile, flow]
    ring
  · rintro t ⟨a,b,c⟩ x
    constructor
    · have ht := (((hasDerivAt_id t).const_mul b).const_add a).add
          ((hasDerivAt_pow 2 t).const_mul c)
      have ht'' := (ht.add ((((hasDerivAt_id t).const_mul (2*c)).const_add b).mul_const x)).add_const (c*x^2)
      refine (ht''.congr_deriv ?_).congr_of_eventuallyEq ?_
      · simp [profile, spatial, flow]
        ring
      · filter_upwards with s
        simp [profile, flow] <;> ring
    · have hx := ((((hasDerivAt_id x).const_mul (b + 2*c*t)).const_add
          (a + b*t + c*t^2))).add ((hasDerivAt_pow 2 x).const_mul c)
      refine (hx.congr_deriv ?_).congr_of_eventuallyEq ?_
      · simp [profile, spatial, flow]
        ring
      · filter_upwards with y
        simp [profile, flow] <;> ring
  · intro t ε hε
    have hcont : Continuous (fun c : ℝ => flow t (0,0,c)) := by unfold flow; fun_prop
    have hc : IsCompact (reachable t) := isCompact_Icc.image hcont
    obtain ⟨s, -, hf, hs⟩ := hc.finite_cover_balls hε
    refine ⟨hf.toFinset, ?_⟩
    intro v hv
    have h := hs hv
    simp only [mem_iUnion, Metric.mem_ball] at h
    obtain ⟨c, hc, hd⟩ := h
    exact ⟨c, hf.mem_toFinset.mpr hc, hd⟩
  · intro t ε hε centers hc
    have h1 : flow t (0,0,1) ∈ reachable t := ⟨1, by norm_num, rfl⟩
    have h2 : flow t (0,0,2) ∈ reachable t := ⟨2, by norm_num, rfl⟩
    obtain ⟨p, hp, hp'⟩ := hc _ h1
    obtain ⟨q, hq, hq'⟩ := hc _ h2
    by_contra! h
    have he : p = q := Finset.card_le_one.mp (by omega) _ hp _ hq
    rw [← he] at hq'
    have hd := dist_triangle (flow t (0,0,1)) p (flow t (0,0,2))
    rw [dist_comm p] at hd
    have hb : (1 : ℝ) ≤ dist (flow t (0,0,1)) (flow t (0,0,2)) := by
      simp only [Prod.dist_eq, flow]
      apply le_trans _ (le_max_right _ _)
      apply le_trans _ (le_max_right _ _)
      norm_num [Real.dist_eq]
    linarith
  · rintro h ⟨a,b,c⟩ k
    simp [taylorApprox, taylorStep, spatial, flow, Nat.cast_add, smul_eq_mul]
    constructor <;> (try simp) <;> ring <;> simp
  · rintro h ⟨a,b,c⟩
    norm_num [twoStepApprox, flow]
  · rintro h ⟨a,b,c⟩ k
    simp [twoStepApprox, twoStep, spatial, flow, Nat.cast_add, pow_add, smul_eq_mul]
    constructor <;> (try simp) <;> ring <;> simp
  · rintro h ⟨a,b,c⟩ k
    simp [taylorApprox, twoStep, spatial, flow, Nat.cast_add, smul_eq_mul]
    constructor <;> (try simp) <;> ring <;> simp
  · simpa [one_div] using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
  · intro ht
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht 1 (by norm_num)
    have h := hN (max N 5) (le_max_left _ _)
    have h' := (OMA.P_mo_432553.separation (max N 5) (le_max_right _ _)).2
    linarith
