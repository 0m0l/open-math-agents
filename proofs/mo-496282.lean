import OMAStatements.S_mo_496282

open OMA.S_mo_496282 Real MeasureTheory

namespace OMA.P496282

lemma int_cos_int (k : ℤ) (hk : k ≠ 0) :
    ∫ θ in (0 : ℝ)..2 * π, Real.cos (k * θ) = 0 := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hk', integral_cos]
  have : Real.sin (k * (2 * π)) = 0 := by
    have := Real.sin_int_mul_pi (2 * k)
    rw [← this]; push_cast; ring_nf
  simp [this]

lemma int_sin_int (k : ℤ) (hk : k ≠ 0) :
    ∫ θ in (0 : ℝ)..2 * π, Real.sin (k * θ) = 0 := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  rw [intervalIntegral.integral_comp_mul_left (fun x => Real.sin x) hk', integral_sin]
  have : Real.cos (k * (2 * π)) = 1 := Real.cos_int_mul_two_pi k
  simp [this]

lemma int_cos_cos (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ∫ θ in (0 : ℝ)..2 * π, Real.cos (n * θ) * Real.cos (m * θ) = if n = m then π else 0 := by
  have h : ∀ θ : ℝ, Real.cos (n * θ) * Real.cos (m * θ)
      = (Real.cos (((n : ℤ) - m : ℤ) * θ) + Real.cos (((n : ℤ) + m : ℤ) * θ)) / 2 := by
    intro θ
    have e1 : (((n : ℤ) - m : ℤ) : ℝ) * θ = n * θ - m * θ := by push_cast; ring
    have e2 : (((n : ℤ) + m : ℤ) : ℝ) * θ = n * θ + m * θ := by push_cast; ring
    rw [e1, e2, Real.cos_sub, Real.cos_add]; ring
  simp_rw [h]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add]
  · have h2 : ∫ θ in (0 : ℝ)..2 * π, Real.cos (((n : ℤ) + m : ℤ) * θ) = 0 :=
      int_cos_int _ (by omega)
    rw [h2]
    by_cases hnm : n = m
    · subst hnm
      simp
    · have : ((n : ℤ) - m : ℤ) ≠ 0 := by omega
      rw [int_cos_int _ this]; simp [hnm]
  · exact (by fun_prop : Continuous fun θ : ℝ => Real.cos (((n : ℤ) - m : ℤ) * θ)).intervalIntegrable _ _
  · exact (by fun_prop : Continuous fun θ : ℝ => Real.cos (((n : ℤ) + m : ℤ) * θ)).intervalIntegrable _ _

lemma int_sin_sin (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ∫ θ in (0 : ℝ)..2 * π, Real.sin (n * θ) * Real.sin (m * θ) = if n = m then π else 0 := by
  have h : ∀ θ : ℝ, Real.sin (n * θ) * Real.sin (m * θ)
      = (Real.cos (((n : ℤ) - m : ℤ) * θ) - Real.cos (((n : ℤ) + m : ℤ) * θ)) / 2 := by
    intro θ
    have e1 : (((n : ℤ) - m : ℤ) : ℝ) * θ = n * θ - m * θ := by push_cast; ring
    have e2 : (((n : ℤ) + m : ℤ) : ℝ) * θ = n * θ + m * θ := by push_cast; ring
    rw [e1, e2, Real.cos_sub, Real.cos_add]; ring
  simp_rw [h]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub]
  · have h2 : ∫ θ in (0 : ℝ)..2 * π, Real.cos (((n : ℤ) + m : ℤ) * θ) = 0 :=
      int_cos_int _ (by omega)
    rw [h2]
    by_cases hnm : n = m
    · subst hnm
      simp
    · have : ((n : ℤ) - m : ℤ) ≠ 0 := by omega
      rw [int_cos_int _ this]; simp [hnm]
  · exact (by fun_prop : Continuous fun θ : ℝ => Real.cos (((n : ℤ) - m : ℤ) * θ)).intervalIntegrable _ _
  · exact (by fun_prop : Continuous fun θ : ℝ => Real.cos (((n : ℤ) + m : ℤ) * θ)).intervalIntegrable _ _

lemma int_sin_cos (n m : ℕ) :
    ∫ θ in (0 : ℝ)..2 * π, Real.sin (n * θ) * Real.cos (m * θ) = 0 := by
  have h : ∀ θ : ℝ, Real.sin (n * θ) * Real.cos (m * θ)
      = (Real.sin (((n : ℤ) + m : ℤ) * θ) + Real.sin (((n : ℤ) - m : ℤ) * θ)) / 2 := by
    intro θ
    have e1 : (((n : ℤ) - m : ℤ) : ℝ) * θ = n * θ - m * θ := by push_cast; ring
    have e2 : (((n : ℤ) + m : ℤ) : ℝ) * θ = n * θ + m * θ := by push_cast; ring
    rw [e1, e2, Real.sin_sub, Real.sin_add]; ring
  simp_rw [h]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add]
  · have h1 : ∫ θ in (0 : ℝ)..2 * π, Real.sin (((n : ℤ) + m : ℤ) * θ) = 0 := by
      by_cases h0 : ((n : ℤ) + m : ℤ) = 0
      · rw [h0]; simp
      · exact int_sin_int _ h0
    have h2 : ∫ θ in (0 : ℝ)..2 * π, Real.sin (((n : ℤ) - m : ℤ) * θ) = 0 := by
      by_cases h0 : ((n : ℤ) - m : ℤ) = 0
      · rw [h0]; simp
      · exact int_sin_int _ h0
    rw [h1, h2]; simp
  · exact (by fun_prop : Continuous fun θ : ℝ => Real.sin (((n : ℤ) + m : ℤ) * θ)).intervalIntegrable _ _
  · exact (by fun_prop : Continuous fun θ : ℝ => Real.sin (((n : ℤ) - m : ℤ) * θ)).intervalIntegrable _ _

lemma int_norm_sq_sum (S : Finset ℕ) (hS : ∀ n ∈ S, 1 ≤ n) (s : ℕ → ℝ)
    (p q : ℕ → EuclideanSpace ℝ (Fin 3)) :
    ∫ θ in (0 : ℝ)..2 * π, ‖∑ n ∈ S, ((s n * Real.cos (n * θ)) • p n
        + (s n * Real.sin (n * θ)) • q n)‖ ^ 2
      = π * ∑ n ∈ S, s n ^ 2 * (‖p n‖ ^ 2 + ‖q n‖ ^ 2) := by
  have key : ∀ θ : ℝ, ‖∑ n ∈ S, ((s n * Real.cos (n * θ)) • p n
        + (s n * Real.sin (n * θ)) • q n)‖ ^ 2
      = ∑ n ∈ S, ∑ m ∈ S, ((s n * s m * inner ℝ (p n) (p m)) * (Real.cos (n * θ) * Real.cos (m * θ))
        + (s n * s m * inner ℝ (p n) (q m)) * (Real.cos (n * θ) * Real.sin (m * θ))
        + (s n * s m * inner ℝ (q n) (p m)) * (Real.sin (n * θ) * Real.cos (m * θ))
        + (s n * s m * inner ℝ (q n) (q m)) * (Real.sin (n * θ) * Real.sin (m * θ))) := by
    intro θ
    rw [← real_inner_self_eq_norm_sq]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    ring
  have hnm : ∀ n ∈ S, ∀ m ∈ S, ∫ θ in (0 : ℝ)..2 * π,
      ((s n * s m * inner ℝ (p n) (p m)) * (Real.cos (n * θ) * Real.cos (m * θ))
        + (s n * s m * inner ℝ (p n) (q m)) * (Real.cos (n * θ) * Real.sin (m * θ))
        + (s n * s m * inner ℝ (q n) (p m)) * (Real.sin (n * θ) * Real.cos (m * θ))
        + (s n * s m * inner ℝ (q n) (q m)) * (Real.sin (n * θ) * Real.sin (m * θ)))
      = if n = m then π * (s n ^ 2 * (‖p n‖ ^ 2 + ‖q n‖ ^ 2)) else 0 := by
    intro n hn m hm
    have hcs : ∫ θ in (0 : ℝ)..2 * π, Real.cos (n * θ) * Real.sin (m * θ) = 0 := by
      simp_rw [mul_comm (Real.cos _)]
      exact int_sin_cos m n
    rw [intervalIntegral.integral_add, intervalIntegral.integral_add, intervalIntegral.integral_add,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hcs,
      int_sin_cos, int_cos_cos n m (hS n hn) (hS m hm), int_sin_sin n m (hS n hn) (hS m hm)]
    · by_cases h : n = m
      · subst h
        simp only [if_true, real_inner_self_eq_norm_sq]
        ring
      · simp [h]
    all_goals (apply Continuous.intervalIntegrable; fun_prop)
  simp_rw [key]
  rw [intervalIntegral.integral_finsetSum]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [intervalIntegral.integral_finsetSum]
    · rw [Finset.sum_congr rfl (fun m hm => hnm n hn m hm)]
      simp [Finset.sum_ite_eq, hn]
    · intro m _
      apply Continuous.intervalIntegrable; fun_prop
  · intro n _
    apply Continuous.intervalIntegrable
    refine continuous_finsetSum _ fun m _ => ?_
    fun_prop

lemma ii_congr {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ} (h : ∀ x ∈ Set.Ioo a b, f x = g x) :
    ∫ x in a..b, f x = ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo (fun x hx => h x hx)

lemma ext_deriv_r (N : ℕ) (a b : ℕ → EuclideanSpace ℝ (Fin 3)) (θ r : ℝ) :
    deriv (fun ρ => ext N a b ρ θ) r
      = ∑ n ∈ Finset.Icc 1 N, ((((n : ℝ) * r ^ (n - 1)) * Real.cos (n * θ)) • a n
          + (((n : ℝ) * r ^ (n - 1)) * Real.sin (n * θ)) • b n) := by
  unfold ext
  have h : ∀ n ∈ Finset.Icc 1 N, HasDerivAt
      (fun ρ : ℝ => (ρ ^ n * Real.cos (n * θ)) • a n + (ρ ^ n * Real.sin (n * θ)) • b n)
      ((((n : ℝ) * r ^ (n - 1)) * Real.cos (n * θ)) • a n
          + (((n : ℝ) * r ^ (n - 1)) * Real.sin (n * θ)) • b n) r := by
    intro n _
    exact (((hasDerivAt_pow n r).mul_const _).smul_const (a n)).add
      (((hasDerivAt_pow n r).mul_const _).smul_const (b n))
  exact ((HasDerivAt.fun_sum h).const_add (a 0)).deriv

lemma ext_deriv_t (N : ℕ) (a b : ℕ → EuclideanSpace ℝ (Fin 3)) (θ r : ℝ) :
    deriv (fun t => ext N a b r t) θ
      = ∑ n ∈ Finset.Icc 1 N, (((r ^ n * (n : ℝ)) * Real.cos (n * θ)) • b n
          + ((r ^ n * (n : ℝ)) * Real.sin (n * θ)) • (-a n)) := by
  unfold ext
  have h : ∀ n ∈ Finset.Icc 1 N, HasDerivAt
      (fun t : ℝ => (r ^ n * Real.cos (n * t)) • a n + (r ^ n * Real.sin (n * t)) • b n)
      (((r ^ n * (n : ℝ)) * Real.cos (n * θ)) • b n
          + ((r ^ n * (n : ℝ)) * Real.sin (n * θ)) • (-a n)) θ := by
    intro n _
    have hc : HasDerivAt (fun t : ℝ => r ^ n * Real.cos (n * t))
        (r ^ n * (-(Real.sin (n * θ) * n))) θ := by
      have := (((hasDerivAt_id θ).const_mul (n : ℝ)).cos).const_mul (r ^ n)
      simpa using this
    have hs : HasDerivAt (fun t : ℝ => r ^ n * Real.sin (n * t))
        (r ^ n * (Real.cos (n * θ) * n)) θ := by
      have := (((hasDerivAt_id θ).const_mul (n : ℝ)).sin).const_mul (r ^ n)
      simpa using this
    have := (hc.smul_const (a n)).add (hs.smul_const (b n))
    refine this.congr_deriv ?_
    module
  exact ((HasDerivAt.fun_sum h).const_add (a 0)).deriv

lemma dirichlet_value (N : ℕ) (a b : ℕ → EuclideanSpace ℝ (Fin 3)) :
    dirichletEnergy (ext N a b)
      = π / 2 * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * (‖a n‖ ^ 2 + ‖b n‖ ^ 2) := by
  unfold dirichletEnergy
  have hS : ∀ n ∈ Finset.Icc 1 N, 1 ≤ n := fun n hn => (Finset.mem_Icc.mp hn).1
  have hin : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∫ θ in (0 : ℝ)..2 * π,
      (‖deriv (fun ρ => ext N a b ρ θ) r‖ ^ 2 + ‖deriv (fun t => ext N a b r t) θ‖ ^ 2 / r ^ 2) * r
      = ∑ n ∈ Finset.Icc 1 N, (2 * π * (n : ℝ) ^ 2 * (‖a n‖ ^ 2 + ‖b n‖ ^ 2))
          * r ^ (2 * (n - 1) + 1) := by
    intro r hr
    have hr0 : r ≠ 0 := hr.1.ne'
    simp_rw [ext_deriv_r, ext_deriv_t]
    have h1 := int_norm_sq_sum (Finset.Icc 1 N) hS (fun n => (n : ℝ) * r ^ (n - 1)) a b
    have h2 := int_norm_sq_sum (Finset.Icc 1 N) hS (fun n => r ^ n * (n : ℝ)) b (fun n => -a n)
    beta_reduce at h1 h2
    simp only [norm_neg] at h2
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_add,
      intervalIntegral.integral_div, h1, h2]
    · simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n hn => ?_
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := hS n hn; omega⟩
      simp only [Nat.add_sub_cancel]
      field_simp
      ring
    · exact ((continuous_finsetSum _ fun n _ => by fun_prop).norm.pow 2).intervalIntegrable _ _
    · refine Continuous.intervalIntegrable ?_ _ _
      exact ((continuous_finsetSum _ fun n _ => by fun_prop).norm.pow 2).div_const _
  rw [ii_congr (by norm_num) hin, intervalIntegral.integral_finsetSum]
  · rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := hS n hn; omega⟩
    rw [intervalIntegral.integral_const_mul, integral_pow]
    simp only [Nat.add_sub_cancel]
    push_cast
    field_simp
    ring
  · intro n _
    exact (by fun_prop : Continuous fun r : ℝ => (2 * π * (n : ℝ) ^ 2 * (‖a n‖ ^ 2 + ‖b n‖ ^ 2))
          * r ^ (2 * (n - 1) + 1)).intervalIntegrable _ _

lemma abs_sin_nat_le (n : ℕ) (x : ℝ) : |Real.sin (n * x)| ≤ n * |Real.sin x| := by
  induction n with
  | zero => simp
  | succ k ih =>
    have e : Real.sin (((k + 1 : ℕ) : ℝ) * x) = Real.sin (k * x) * Real.cos x
        + Real.cos (k * x) * Real.sin x := by
      rw [← Real.sin_add]; congr 1; push_cast; ring
    rw [e]
    calc |Real.sin (k * x) * Real.cos x + Real.cos (k * x) * Real.sin x|
        ≤ |Real.sin (k * x) * Real.cos x| + |Real.cos (k * x) * Real.sin x| := abs_add_le _ _
      _ ≤ |Real.sin (k * x)| * 1 + 1 * |Real.sin x| := by
        rw [abs_mul, abs_mul]
        gcongr
        · exact Real.abs_cos_le_one _
        · exact Real.abs_cos_le_one _
      _ ≤ k * |Real.sin x| + |Real.sin x| := by linarith
      _ = ((k + 1 : ℕ) : ℝ) * |Real.sin x| := by push_cast; ring

lemma sin_odd (k : ℕ) (x : ℝ) :
    Real.sin ((2 * k + 1) * x)
      = Real.sin x * (1 + 2 * ∑ j ∈ Finset.Icc 1 k, Real.cos (2 * j * x)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have e1 : Real.sin ((2 * ((k + 1 : ℕ) : ℝ) + 1) * x)
        = Real.sin ((2 * (k : ℝ) + 1) * x) + 2 * Real.cos (2 * ((k + 1 : ℕ) : ℝ) * x) * Real.sin x := by
      have a1 : (2 * ((k + 1 : ℕ) : ℝ) + 1) * x = 2 * ((k + 1 : ℕ) : ℝ) * x + x := by ring
      have a2 : (2 * (k : ℝ) + 1) * x = 2 * ((k + 1 : ℕ) : ℝ) * x - x := by push_cast; ring
      rw [a1, a2, Real.sin_add, Real.sin_sub]; ring
    rw [e1, ih]
    ring

lemma sin_sq_sum (n : ℕ) (x : ℝ) :
    Real.sin (n * x) ^ 2 = Real.sin x * ∑ k ∈ Finset.range n, Real.sin ((2 * k + 1) * x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ← ih]
    have a1 : ((n + 1 : ℕ) : ℝ) * x = n * x + x := by push_cast; ring
    have a2 : (2 * (n : ℝ) + 1) * x = n * x + (n * x + x) := by ring
    have a3 : Real.sin (n * x) ^ 2 + Real.sin x * Real.sin ((2 * (n : ℝ) + 1) * x)
        = Real.sin (n * x + x) ^ 2 := by
      rw [a2, Real.sin_add (n * x) (n * x + x), Real.sin_add, Real.cos_add]
      have := Real.sin_sq_add_cos_sq (n * x)
      have := Real.sin_sq_add_cos_sq x
      nlinarith [this]
    rw [a1, ← a3]

lemma fejer_pt (n : ℕ) (x : ℝ) (hx : Real.sin x ≠ 0) :
    Real.sin (n * x) ^ 2 / Real.sin x ^ 2
      = ∑ k ∈ Finset.range n, (1 + 2 * ∑ j ∈ Finset.Icc 1 k, Real.cos (2 * j * x)) := by
  rw [sin_sq_sum, pow_two, ← div_div, mul_div_assoc, mul_div_cancel_left₀ _ hx,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sin_odd, mul_div_cancel_left₀ _ hx]

lemma fejer_int (n : ℕ) :
    ∫ δ in (0 : ℝ)..2 * π, Real.sin (n * (δ / 2)) ^ 2 / Real.sin (δ / 2) ^ 2 = 2 * π * n := by
  have hpt : ∀ δ ∈ Set.Ioo (0 : ℝ) (2 * π), Real.sin (n * (δ / 2)) ^ 2 / Real.sin (δ / 2) ^ 2
      = ∑ k ∈ Finset.range n, (1 + 2 * ∑ j ∈ Finset.Icc 1 k, Real.cos (j * δ)) := by
    intro δ hδ
    have hs : Real.sin (δ / 2) ≠ 0 := by
      apply (Real.sin_pos_of_pos_of_lt_pi _ _).ne'
      · linarith [hδ.1]
      · linarith [hδ.2, Real.pi_pos]
    rw [fejer_pt n _ hs]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : ∑ j ∈ Finset.Icc 1 k, Real.cos (2 * j * (δ / 2)) = ∑ j ∈ Finset.Icc 1 k, Real.cos (j * δ) :=
      Finset.sum_congr rfl fun j _ => by congr 1; ring
    rw [this]
  rw [ii_congr (a := 0) (b := 2 * π) (by positivity) hpt, intervalIntegral.integral_finsetSum]
  · have : ∀ k ∈ Finset.range n, ∫ δ in (0 : ℝ)..2 * π,
        (1 + 2 * ∑ j ∈ Finset.Icc 1 k, Real.cos (j * δ)) = 2 * π := by
      intro k _
      rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_finsetSum]
      · have h0 : ∀ j ∈ Finset.Icc 1 k, ∫ δ in (0 : ℝ)..2 * π, Real.cos (j * δ) = 0 := by
          intro j hj
          have := int_cos_int (j : ℤ) (by have := (Finset.mem_Icc.mp hj).1; omega)
          simpa using this
        rw [Finset.sum_congr rfl h0]
        simp
      · intro j _
        exact (by fun_prop : Continuous fun δ : ℝ => Real.cos (j * δ)).intervalIntegrable _ _
      · exact intervalIntegrable_const
      · exact (continuous_const.mul (continuous_finsetSum _ fun j _ => by fun_prop)).intervalIntegrable _ _
    rw [Finset.sum_congr rfl this]
    simp
    ring
  · intro k _
    exact (continuous_const.add (continuous_const.mul
      (continuous_finsetSum _ fun j _ => by fun_prop))).intervalIntegrable _ _

lemma bdry_sub (N : ℕ) (a b : ℕ → EuclideanSpace ℝ (Fin 3)) (φ δ : ℝ) :
    bdry N a b (φ + δ) - bdry N a b φ
      = ∑ n ∈ Finset.Icc 1 N, (((2 * Real.sin (n * δ / 2)) * Real.cos (n * (φ + δ / 2))) • b n
          + ((2 * Real.sin (n * δ / 2)) * Real.sin (n * (φ + δ / 2))) • (-a n)) := by
  unfold bdry
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  have h1 : Real.cos (n * (φ + δ)) - Real.cos (n * φ)
      = -(2 * Real.sin (n * δ / 2)) * Real.sin (n * (φ + δ / 2)) := by
    have e1 : (n : ℝ) * (φ + δ) = n * (φ + δ / 2) + n * δ / 2 := by ring
    have e2 : (n : ℝ) * φ = n * (φ + δ / 2) - n * δ / 2 := by ring
    rw [e1, e2, Real.cos_add, Real.cos_sub]; ring
  have h2 : Real.sin (n * (φ + δ)) - Real.sin (n * φ)
      = (2 * Real.sin (n * δ / 2)) * Real.cos (n * (φ + δ / 2)) := by
    have e1 : (n : ℝ) * (φ + δ) = n * (φ + δ / 2) + n * δ / 2 := by ring
    have e2 : (n : ℝ) * φ = n * (φ + δ / 2) - n * δ / 2 := by ring
    rw [e1, e2, Real.sin_add, Real.sin_sub]; ring
  have : Real.cos (n * (φ + δ)) • a n + Real.sin (n * (φ + δ)) • b n
        - (Real.cos (n * φ) • a n + Real.sin (n * φ) • b n)
      = (Real.cos (n * (φ + δ)) - Real.cos (n * φ)) • a n
        + (Real.sin (n * (φ + δ)) - Real.sin (n * φ)) • b n := by module
  rw [this, h1, h2]
  module

lemma bdry_periodic (N : ℕ) (a b : ℕ → EuclideanSpace ℝ (Fin 3)) (θ : ℝ) :
    bdry N a b (θ + 2 * π) = bdry N a b θ := by
  unfold bdry
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [mul_add, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]

lemma shift_int {f : ℝ → ℝ} (hf : Function.Periodic f (2 * π)) (c : ℝ) :
    ∫ x in (0 : ℝ)..2 * π, f (x + c) = ∫ x in (0 : ℝ)..2 * π, f x := by
  rw [intervalIntegral.integral_comp_add_right (f := f) c]
  have := hf.intervalIntegral_add_eq c 0
  rw [zero_add] at this ⊢
  rw [add_comm (2 * π) c]
  exact this

lemma norm_diff_int (N : ℕ) (a b : ℕ → EuclideanSpace ℝ (Fin 3)) (δ : ℝ) :
    ∫ φ in (0 : ℝ)..2 * π, ‖bdry N a b (φ + δ) - bdry N a b φ‖ ^ 2
      = π * ∑ n ∈ Finset.Icc 1 N, (2 * Real.sin (n * δ / 2)) ^ 2 * (‖b n‖ ^ 2 + ‖a n‖ ^ 2) := by
  have hS : ∀ n ∈ Finset.Icc 1 N, 1 ≤ n := fun n hn => (Finset.mem_Icc.mp hn).1
  simp_rw [bdry_sub]
  set s : ℕ → ℝ := fun n => 2 * Real.sin (n * δ / 2) with hs
  have hper : Function.Periodic (fun θ : ℝ => ‖∑ n ∈ Finset.Icc 1 N, (((s n) * Real.cos (n * θ)) • b n
          + ((s n) * Real.sin (n * θ)) • (-a n))‖ ^ 2) (2 * π) := by
    intro θ
    simp only [mul_add, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  have := shift_int hper (δ / 2)
  have h2 := int_norm_sq_sum (Finset.Icc 1 N) hS s b (fun n => -a n)
  simp only [norm_neg] at h2
  rw [← h2, ← this]

lemma norm_diff_le (N : ℕ) (a b : ℕ → EuclideanSpace ℝ (Fin 3)) (φ δ : ℝ) :
    ‖bdry N a b (φ + δ) - bdry N a b φ‖
      ≤ (2 * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * (‖a n‖ + ‖b n‖)) * |Real.sin (δ / 2)| := by
  rw [bdry_sub]
  refine (norm_sum_le _ _).trans ?_
  have hfin : ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * (‖a n‖ + ‖b n‖) * (2 * |Real.sin (δ / 2)|)
      = (2 * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * (‖a n‖ + ‖b n‖)) * |Real.sin (δ / 2)| := by
    rw [← Finset.sum_mul]; ring
  refine le_trans ?_ hfin.le
  refine Finset.sum_le_sum fun n _ => ?_
  have hsn : |Real.sin (n * δ / 2)| ≤ n * |Real.sin (δ / 2)| := by
    have := abs_sin_nat_le n (δ / 2)
    rwa [← mul_div_assoc] at this
  calc ‖((2 * Real.sin (n * δ / 2)) * Real.cos (n * (φ + δ / 2))) • b n
          + ((2 * Real.sin (n * δ / 2)) * Real.sin (n * (φ + δ / 2))) • (-a n)‖
      ≤ ‖((2 * Real.sin (n * δ / 2)) * Real.cos (n * (φ + δ / 2))) • b n‖
          + ‖((2 * Real.sin (n * δ / 2)) * Real.sin (n * (φ + δ / 2))) • (-a n)‖ := norm_add_le _ _
    _ = 2 * |Real.sin (n * δ / 2)| * (|Real.cos (n * (φ + δ / 2))| * ‖b n‖)
          + 2 * |Real.sin (n * δ / 2)| * (|Real.sin (n * (φ + δ / 2))| * ‖a n‖) := by
        rw [norm_smul, norm_smul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs]
        simp only [abs_mul, abs_two]
        ring
    _ ≤ 2 * |Real.sin (n * δ / 2)| * (1 * ‖b n‖) + 2 * |Real.sin (n * δ / 2)| * (1 * ‖a n‖) := by
        gcongr
        · exact Real.abs_cos_le_one _
        · exact Real.abs_sin_le_one _
    _ ≤ 2 * (n * |Real.sin (δ / 2)|) * (1 * ‖b n‖) + 2 * (n * |Real.sin (δ / 2)|) * (1 * ‖a n‖) := by
        gcongr
    _ = (n : ℝ) * (‖a n‖ + ‖b n‖) * (2 * |Real.sin (δ / 2)|) := by ring

lemma sq_div_le {x t L : ℝ} (h : |x| ≤ L * |t|) : x ^ 2 / t ^ 2 ≤ L ^ 2 := by
  by_cases ht : t = 0
  · subst ht
    have h0 : |x| ≤ 0 := by simpa using h
    have : x = 0 := abs_nonpos_iff.mp h0
    simp [this]
    positivity
  · rw [div_le_iff₀ (by positivity)]
    have := pow_le_pow_left₀ (abs_nonneg x) h 2
    simpa [mul_pow, sq_abs] using this

lemma fejer_ii (n : ℕ) :
    IntervalIntegrable (fun δ : ℝ => Real.sin (n * (δ / 2)) ^ 2 / Real.sin (δ / 2) ^ 2)
      MeasureTheory.volume 0 (2 * π) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
  refine Integrable.of_bound (C := (n : ℝ) ^ 2) ?_ ?_
  · exact (by fun_prop : Measurable fun δ : ℝ =>
      Real.sin (n * (δ / 2)) ^ 2 / Real.sin (δ / 2) ^ 2).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun δ => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact sq_div_le (abs_sin_nat_le n (δ / 2))

lemma inner_phi (g : ℝ → EuclideanSpace ℝ (Fin 3)) (hper : ∀ x, g (x + 2 * π) = g x) (θ : ℝ) :
    ∫ φ in (0 : ℝ)..2 * π, ‖g θ - g φ‖ ^ 2 / Real.sin ((θ - φ) / 2) ^ 2
      = ∫ δ in (0 : ℝ)..2 * π, ‖g θ - g (θ - δ)‖ ^ 2 / Real.sin (δ / 2) ^ 2 := by
  set f : ℝ → ℝ := fun φ => ‖g θ - g φ‖ ^ 2 / Real.sin ((θ - φ) / 2) ^ 2 with hf
  have hfp : Function.Periodic f (2 * π) := by
    intro φ
    simp only [hf, hper]
    have : Real.sin ((θ - (φ + 2 * π)) / 2) = - Real.sin ((θ - φ) / 2) := by
      rw [show (θ - (φ + 2 * π)) / 2 = (θ - φ) / 2 - π by ring, Real.sin_sub_pi]
    rw [this, neg_sq]
  have h1 : ∫ δ in (0 : ℝ)..2 * π, f (θ - δ) = ∫ x in θ - 2 * π..θ - 0, f x :=
    intervalIntegral.integral_comp_sub_left f θ
  have h2 := hfp.intervalIntegral_add_eq (θ - 2 * π) 0
  simp only [zero_add, sub_add_cancel] at h2
  have h3 : ∀ δ, f (θ - δ) = ‖g θ - g (θ - δ)‖ ^ 2 / Real.sin (δ / 2) ^ 2 := by
    intro δ; simp only [hf, sub_sub_cancel]
  simp_rw [h3] at h1
  rw [h1, sub_zero, h2]

lemma douglas_value (N : ℕ) (a b : ℕ → EuclideanSpace ℝ (Fin 3)) :
    douglasA (bdry N a b) = π / 2 * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * (‖a n‖ ^ 2 + ‖b n‖ ^ 2) := by
  have hgc : Continuous (bdry N a b) := by
    unfold bdry
    exact continuous_const.add (continuous_finsetSum _ fun n _ => by fun_prop)
  have hgm : Measurable (bdry N a b) := hgc.measurable
  have hper := bdry_periodic N a b
  unfold douglasA
  simp_rw [inner_phi (bdry N a b) hper]
  have hswap : ∫ θ in (0 : ℝ)..2 * π, ∫ δ in (0 : ℝ)..2 * π,
        ‖bdry N a b θ - bdry N a b (θ - δ)‖ ^ 2 / Real.sin (δ / 2) ^ 2
      = ∫ δ in (0 : ℝ)..2 * π, ∫ θ in (0 : ℝ)..2 * π,
        ‖bdry N a b θ - bdry N a b (θ - δ)‖ ^ 2 / Real.sin (δ / 2) ^ 2 := by
    simp only [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 2 * π by positivity)]
    refine integral_integral_swap ?_
    refine Integrable.of_bound
      (C := (2 * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * (‖a n‖ + ‖b n‖)) ^ 2) ?_ ?_
    · exact (by fun_prop : Measurable fun p : ℝ × ℝ =>
        ‖bdry N a b p.1 - bdry N a b (p.1 - p.2)‖ ^ 2
          / Real.sin (p.2 / 2) ^ 2).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun p => ?_
      rw [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      apply sq_div_le
      rw [abs_of_nonneg (norm_nonneg _)]
      have := norm_diff_le N a b (p.1 - p.2) p.2
      rwa [sub_add_cancel] at this
  rw [hswap]
  have hinner : ∀ δ : ℝ, ∫ θ in (0 : ℝ)..2 * π,
        ‖bdry N a b θ - bdry N a b (θ - δ)‖ ^ 2 / Real.sin (δ / 2) ^ 2
      = (π * ∑ n ∈ Finset.Icc 1 N, (2 * Real.sin (n * δ / 2)) ^ 2 * (‖b n‖ ^ 2 + ‖a n‖ ^ 2))
          / Real.sin (δ / 2) ^ 2 := by
    intro δ
    rw [intervalIntegral.integral_div]
    congr 1
    have hp : Function.Periodic (fun θ : ℝ => ‖bdry N a b θ - bdry N a b (θ - δ)‖ ^ 2) (2 * π) := by
      intro θ
      simp only [hper]
      rw [show θ + 2 * π - δ = (θ - δ) + 2 * π by ring, hper]
    have := shift_int hp δ
    simp only [add_sub_cancel_right] at this
    rw [← this, norm_diff_int]
  rw [intervalIntegral.integral_congr (fun δ _ => hinner δ)]
  have hform : ∀ δ : ℝ,
      (π * ∑ n ∈ Finset.Icc 1 N, (2 * Real.sin (n * δ / 2)) ^ 2 * (‖b n‖ ^ 2 + ‖a n‖ ^ 2))
          / Real.sin (δ / 2) ^ 2
      = π * ∑ n ∈ Finset.Icc 1 N, (4 * (‖b n‖ ^ 2 + ‖a n‖ ^ 2))
          * (Real.sin (n * (δ / 2)) ^ 2 / Real.sin (δ / 2) ^ 2) := by
    intro δ
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun n _ => ?_
    have : (n : ℝ) * δ / 2 = n * (δ / 2) := by ring
    rw [this]
    ring
  simp_rw [hform]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
  · have : ∀ n ∈ Finset.Icc 1 N, ∫ δ in (0 : ℝ)..2 * π, (4 * (‖b n‖ ^ 2 + ‖a n‖ ^ 2))
          * (Real.sin (n * (δ / 2)) ^ 2 / Real.sin (δ / 2) ^ 2)
        = (4 * (‖b n‖ ^ 2 + ‖a n‖ ^ 2)) * (2 * π * n) := by
      intro n _
      rw [intervalIntegral.integral_const_mul, fejer_int]
    rw [Finset.sum_congr rfl this]
    have e : ∑ n ∈ Finset.Icc 1 N, (4 * (‖b n‖ ^ 2 + ‖a n‖ ^ 2)) * (2 * π * n)
        = 8 * π * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * (‖a n‖ ^ 2 + ‖b n‖ ^ 2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ => by ring
    rw [e]
    field_simp
    ring
  · intro n _
    exact (fejer_ii n).const_mul _

theorem douglas_eq (N : ℕ) (a b : ℕ → EuclideanSpace ℝ (Fin 3)) :
    douglasA (bdry N a b) = dirichletEnergy (ext N a b) := by
  rw [douglas_value, dirichlet_value]

end OMA.P496282

theorem OMA.solution : type_of% @OMA.S_mo_496282.main := by
  intro N a b
  exact OMA.P496282.douglas_eq N a b
