import OMAStatements.S_mo_145699

namespace OMA.S_mo_145699

open Set Filter Complex
open scoped Topology

noncomputable section

private theorem int_count (a b : ℝ) :
    max 0 (b - a - 1) ≤ (((range ((↑) : ℤ → ℝ)) ∩ Icc a b).ncard : ℝ) ∧
    (((range ((↑) : ℤ → ℝ)) ∩ Icc a b).ncard : ℝ) ≤ max 0 (b - a + 1) := by
  have he : (((↑) : ℤ → ℝ) '' Icc ⌈a⌉ ⌊b⌋) = range ((↑) : ℤ → ℝ) ∩ Icc a b := by
    ext x
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨k, rfl⟩, Int.ceil_le.mp hk.1, Int.le_floor.mp hk.2⟩
    · rintro ⟨⟨k, rfl⟩, hk⟩
      exact ⟨k, ⟨Int.ceil_le.mpr hk.1, Int.le_floor.mpr hk.2⟩, rfl⟩
  rw [← he, Set.ncard_image_of_injective _ Int.cast_injective]
  rw [← Finset.coe_Icc, Set.ncard_coe_finset, Int.card_Icc]
  have h₁ := Int.floor_le b
  have h₂ := Int.lt_floor_add_one b
  have h₃ := Int.le_ceil a
  have h₄ := Int.ceil_lt_add_one a
  by_cases h : 0 ≤ ⌊b⌋ + 1 - ⌈a⌉
  · have hc : (((⌊b⌋ + 1 - ⌈a⌉).toNat : ℕ) : ℝ) =
        (⌊b⌋ : ℝ) + 1 - (⌈a⌉ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg h
    rw [hc]
    constructor
    · exact max_le (by exact_mod_cast h) (by linarith)
    · exact (show _ ≤ b - a + 1 by linarith).trans (le_max_right _ _)
  · have hz : (⌊b⌋ + 1 - ⌈a⌉).toNat = 0 := by omega
    have hc : (⌊b⌋ : ℝ) + 1 - (⌈a⌉ : ℝ) ≤ 0 := by
      exact_mod_cast (show ⌊b⌋ + 1 - ⌈a⌉ ≤ 0 by omega)
    rw [hz, Nat.cast_zero]
    exact ⟨max_le le_rfl (by linarith), le_max_left _ _⟩

private theorem lattice_finite (a b : ℝ) :
    (range ((↑) : ℤ → ℝ) ∩ Icc a b).Finite := by
  refine (((Finset.Icc ⌈a⌉ ⌊b⌋ : Finset ℤ).finite_toSet).image ((↑) : ℤ → ℝ)).subset ?_
  rintro x ⟨⟨k, rfl⟩, hk⟩
  exact ⟨k, Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr hk.1, Int.le_floor.mpr hk.2⟩, rfl⟩

private theorem square_count (x r : ℝ) (hr : 0 ≤ r) :
    ((squares ∩ Icc x (x + r)).ncard : ℝ) ≤ Real.sqrt r + 1 := by
  let a := Real.sqrt (max x 0)
  let b := Real.sqrt (max (x + r) 0)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hab : b ≤ a + Real.sqrt r := by
    have hw : max (x + r) 0 ≤ max x 0 + r :=
      max_le (add_le_add_left (le_max_left _ _) _) (by positivity)
    have hbs : b ^ 2 = max (x + r) 0 := Real.sq_sqrt (le_max_right _ _)
    have has : a ^ 2 = max x 0 := Real.sq_sqrt (le_max_right _ _)
    have hrs := Real.sq_sqrt hr
    nlinarith [Real.sqrt_nonneg r, mul_nonneg ha (Real.sqrt_nonneg r),
      sq_nonneg (b - (a + Real.sqrt r))]
  have hc : (squares ∩ Icc x (x + r)).ncard ≤
        (range ((↑) : ℤ → ℝ) ∩ Icc a b).ncard := by
    refine Set.ncard_le_ncard_of_injOn Real.sqrt ?_ ?_ (lattice_finite a b)
    · rintro y ⟨⟨n, rfl⟩, hy⟩
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      have hh : Real.sqrt ((n : ℝ) ^ 2) = (n : ℝ) := Real.sqrt_sq hn
      rw [hh]
      refine ⟨⟨(n : ℤ), by simp⟩, ?_, ?_⟩
      · rw [← hh]
        exact Real.sqrt_le_sqrt (max_le hy.1 (sq_nonneg _))
      · rw [← hh]
        exact Real.sqrt_le_sqrt (hy.2.trans (le_max_left _ _))
    · rintro y ⟨⟨n, rfl⟩, _⟩ z ⟨⟨k, rfl⟩, _⟩ h
      have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hkk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hnk : (n : ℝ) = k := by simpa only [Real.sqrt_sq hnn, Real.sqrt_sq hkk] using h
      exact congrArg (fun t : ℝ => t ^ 2) hnk
  exact (Nat.cast_le.mpr hc).trans ((int_count a b).2.trans
    (max_le (by positivity) (by linarith)))

private theorem squares_density : density squares 0 := by
  have hlim : Tendsto (fun r : ℝ => (Real.sqrt r)⁻¹ + r⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).add
      (tendsto_inv_atTop_zero : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    have hb : BddAbove (range (fun x : ℝ => (((squares ∩ Icc x (x + r)).ncard : ℕ) : ℝ))) :=
      ⟨Real.sqrt r + 1, by rintro _ ⟨x, rfl⟩; exact square_count x r (by linarith)⟩
    exact div_nonneg ((Nat.cast_nonneg _).trans (le_ciSup hb (0 : ℝ))) (by linarith)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    have hr' : 0 < r := by linarith
    have hs : Real.sqrt r ≠ 0 := (Real.sqrt_pos.2 hr').ne'
    calc
      _ ≤ (Real.sqrt r + 1) / r :=
        div_le_div_of_nonneg_right (ciSup_le fun x => square_count x r hr'.le) hr'.le
      _ = _ := by
        have hs2 : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr'.le
        field_simp
        nlinarith [mul_assoc (Real.sqrt r) (Real.sqrt r) r]

private theorem cutoff_mem (R : ℝ) (hR : 0 < R) (j : ℕ) :
    j < squareCut R ↔ ((j : ℝ) + 1) ^ 2 < R := by
  have hc : j + 1 < ⌈Real.sqrt R⌉₊ ↔ ((j : ℝ) + 1) < Real.sqrt R := by
    exact_mod_cast (Nat.lt_ceil : j + 1 < ⌈Real.sqrt R⌉₊ ↔ _)
  have hs := Real.sq_sqrt hR.le
  have hp := Real.sqrt_nonneg R
  rw [squareCut, (show j < ⌈Real.sqrt R⌉₊ - 1 ↔ j + 1 < ⌈Real.sqrt R⌉₊ by omega), hc]
  constructor <;> intro h <;> nlinarith [Nat.cast_nonneg (α := ℝ) j]

private theorem cutoff_atTop : Tendsto squareCut atTop atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [eventually_gt_atTop (((n : ℝ) + 1) ^ 2)] with r hr
  exact (cutoff_mem r (lt_of_le_of_lt (sq_nonneg _) hr) n).2 hr |>.le

/-- The sine series in the squared argument removes the apparent singularity at zero. -/
private def squareTerm (n : ℕ) (z : ℂ) : ℂ :=
  (-1) ^ n * ((Real.pi : ℂ) ^ 2 * z) ^ n / ((2 * n + 1).factorial : ℂ)

private def squareSeries (z : ℂ) : ℂ := ∑' n, squareTerm n z

private theorem squareSeries_entire : Differentiable ℂ squareSeries := by
  intro z
  let R := ‖z‖ + 1
  let B := Real.pi ^ 2 * R
  let A := 1 + B
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hA : 1 ≤ A := by dsimp [A]; linarith
  have hm : z ∈ Metric.ball (0 : ℂ) R := by simp [R, Metric.mem_ball, dist_zero_right]
  apply DifferentiableOn.differentiableAt _ (Metric.isOpen_ball.mem_nhds hm)
  refine Complex.differentiableOn_tsum_of_summable_norm (Real.hasSum_sinh A).summable
    (fun n => by unfold squareTerm; fun_prop) Metric.isOpen_ball (fun n w hw => ?_)
  have hw' : ‖w‖ ≤ R := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hw)
  have hpi : ‖(Real.pi : ℂ)‖ = Real.pi := by simp [Complex.norm_real, abs_of_nonneg Real.pi_pos.le]
  simp only [squareTerm, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Complex.norm_natCast, hpi]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ B ^ n := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hw' (by positivity)) _
    _ ≤ (A ^ 2) ^ n := pow_le_pow_left₀ hB (by dsimp [A]; nlinarith [sq_nonneg B]) _
    _ ≤ A ^ (2 * n + 1) := by
      rw [pow_succ A (2 * n), pow_mul A 2 n]
      exact le_mul_of_one_le_right (by positivity) hA

private theorem squares_product_limit (z : ℂ) :
    Tendsto (fun R => squareProduct R z) atTop (𝓝 (squareSeries z)) := by
  by_cases hz : z = 0
  · subst z
    have he : squareSeries 0 = 1 := by
      have h : ∀ n : ℕ, n ≠ 0 → squareTerm n 0 = 0 := by
        intro n hn
        simp [squareTerm, zero_pow hn]
      rw [squareSeries, tsum_eq_single 0 h]
      norm_num [squareTerm]
    simp [squareProduct, he]
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq z (by decide : 0 < (2 : ℕ))
  have hpi : (Real.pi : ℂ) * w ≠ 0 := by
    refine mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) ?_
    intro h
    exact hz (by simpa [h] using hw.symm)
  have hseries : squareSeries z = (↑Real.pi * w)⁻¹ * Complex.sin (↑Real.pi * w) := by
    rw [squareSeries, Complex.sin_eq_tsum, ← tsum_mul_left]
    congr 1
    funext n
    rw [squareTerm, ← hw, ← mul_pow (Real.pi : ℂ) w 2,
      pow_succ ((Real.pi : ℂ) * w) (2 * n), pow_mul ((Real.pi : ℂ) * w) 2 n]
    calc
      _ = (((Real.pi : ℂ) * w)⁻¹ * ((Real.pi : ℂ) * w)) *
          ((-1) ^ n * (((Real.pi : ℂ) * w) ^ 2) ^ n) / ((2 * n + 1).factorial : ℂ) := by
        rw [inv_mul_cancel₀ hpi, one_mul]
      _ = _ := by rw [← mul_div_assoc]; ac_rfl
  rw [hseries]
  have h := tendsto_const_nhds.mul (Complex.tendsto_euler_sin_prod w)
    (f := fun _ : ℕ => ((Real.pi : ℂ) * w)⁻¹)
  refine (h.comp cutoff_atTop).congr' (Eventually.of_forall fun R => ?_)
  simp only [Function.comp_apply, inv_mul_cancel_left₀ hpi, squareProduct, hw]

private theorem lower_bound {f : ℂ → ℂ}
    (hf : ∀ z, Tendsto (fun R => squareProduct R z) atTop (𝓝 (f z)))
    (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    ((t + 1) / ((n : ℝ) + 1) ^ 2) ^ n ≤ ‖f (- (t : ℂ))‖ := by
  let K : ℝ := ((n : ℝ) + 1) ^ 2
  let F : ℕ → ℝ := fun j => 1 + t / ((j : ℝ) + 1) ^ 2
  have hF (j : ℕ) : 1 ≤ F j := by dsimp [F]; exact le_add_of_nonneg_right (by positivity)
  have hFn : ((t + 1) / K) ^ n ≤ ∏ j ∈ Finset.range n, F j := by
    have hp : (∏ _j ∈ Finset.range n, (t + 1) / K) = ((t + 1) / K) ^ n := by simp [div_pow]
    rw [← hp]
    refine Finset.prod_le_prod (fun _ _ => by positivity) fun j hj => ?_
    have hjn : (j : ℝ) ≤ n := by exact_mod_cast (Finset.mem_range.mp hj).le
    have hK : 1 ≤ K := by dsimp [K]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hjK : ((j : ℝ) + 1) ^ 2 ≤ K := by
      dsimp [K]; nlinarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) n]
    have hdiv := div_le_div_of_nonneg_left ht (by positivity : 0 < ((j : ℝ) + 1) ^ 2) hjK
    have hine : 1 / K ≤ 1 := (div_le_one (by positivity)).2 hK
    rw [add_div]
    dsimp [F]
    linarith
  refine ge_of_tendsto (hf (- (t : ℂ))).norm ?_
  filter_upwards [(tendsto_atTop.1 cutoff_atTop) n] with R hR
  have hnorm : ‖squareProduct R (-(t : ℂ))‖ = ∏ j ∈ Finset.range (squareCut R), F j := by
    rw [squareProduct, norm_prod]
    apply Finset.prod_congr rfl
    intro j _
    have he : (1 - -(t : ℂ) / ((j : ℂ) + 1) ^ 2) = (F j : ℂ) := by
      dsimp [F]; push_cast; ring
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hF j])]
  rw [hnorm]
  have hmono : Monotone (fun k : ℕ => ∏ j ∈ Finset.range k, F j) := by
    refine monotone_nat_of_le_succ (fun k => ?_)
    rw [Finset.prod_range_succ]
    exact le_mul_of_one_le_right (Finset.prod_nonneg (fun j _ => zero_le_one.trans (hF j))) (hF k)
  exact hFn.trans (hmono hR)

private theorem no_growth {f : ℂ → ℂ}
    (hf : ∀ z, Tendsto (fun R => squareProduct R z) atTop (𝓝 (f z)))
    (a C m : ℝ) : ¬ ∀ z : ℂ, ‖f z‖ ≤ C * (‖z‖ + 1) ^ m * Real.exp (a * |z.im|) := by
  intro H
  let d := ⌈m⌉₊
  let K : ℝ := ((d + 1 : ℕ) + 1 : ℝ) ^ 2
  let t := (|C| + 1) * K ^ (d + 1)
  have hK : 0 < K := by dsimp [K]; positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hd : m ≤ (d : ℝ) := Nat.le_ceil _
  have hm := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ t + 1 by linarith) hd
  rw [Real.rpow_natCast] at hm
  have h := H (-(t : ℂ))
  simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht] at h
  have hu : ‖f (-(t : ℂ))‖ ≤ |C| * (t + 1) ^ d :=
    h.trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans
      (mul_le_mul_of_nonneg_left hm (abs_nonneg _)))
  have hl := (lower_bound hf (d + 1) t ht).trans hu
  change ((t + 1) / K) ^ (d + 1) ≤ _ at hl
  rw [div_pow, div_le_iff₀ (pow_pos hK _), pow_succ (t + 1)] at hl
  have h' : (t + 1) ^ d * (t + 1) ≤ (t + 1) ^ d * (|C| * K ^ (d + 1)) := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using hl
  have ht' := (mul_le_mul_iff_right₀ (by positivity : 0 < (t + 1) ^ d)).1 h'
  dsimp [t] at ht'
  linarith [pow_pos hK (d + 1)]

private theorem pair_density (u : ℝ) : density (closePairSet u) 1 := by
  have hi : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hl : Tendsto (fun r : ℝ => 1 - r⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hi
  have hu : Tendsto (fun r : ℝ => 1 + 2 * r⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hi.const_mul 2)
  have hcount (r x : ℝ) (hr : 0 < r) :
      r - 1 ≤ ((closePairSet u ∩ Icc x (x + r)).ncard : ℝ) ∧
      ((closePairSet u ∩ Icc x (x + r)).ncard : ℝ) ≤ r + 2 := by
    let T := Icc x (x + r)
    have hf : (closePairSet u ∩ T).Finite := by
      rw [closePairSet, union_inter_distrib_right]
      exact (lattice_finite _ _).union ((finite_singleton u).subset inter_subset_left)
    have hsub := Set.ncard_le_ncard (show (range ((↑) : ℤ → ℝ) ∩ T) ⊆ closePairSet u ∩ T
      from fun _ h => ⟨Or.inl h.1, h.2⟩) hf
    have hupper : (closePairSet u ∩ T).ncard ≤ (range ((↑) : ℤ → ℝ) ∩ T).ncard + 1 := by
      rw [closePairSet, union_inter_distrib_right]
      refine (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ?_ _)
      simpa using Set.ncard_le_ncard (inter_subset_left : {u} ∩ T ⊆ {u}) (finite_singleton u)
    have h₁ := (int_count x (x + r)).1
    have h₂ := (int_count x (x + r)).2
    rw [max_eq_right (by linarith : 0 ≤ x + r - x + 1)] at h₂
    have hs : (r - 1) ≤ max 0 (x + r - x - 1) := by
      calc _ = x + r - x - 1 := by ring
           _ ≤ _ := le_max_right _ _
    exact ⟨hs.trans (h₁.trans (by exact_mod_cast hsub)), by
      change (↑(closePairSet u ∩ T).ncard : ℝ) ≤ _
      have h₃ : (↑(closePairSet u ∩ T).ncard : ℝ) ≤ (↑(range ((↑) : ℤ → ℝ) ∩ T).ncard : ℝ) + 1 := by exact_mod_cast hupper
      dsimp [T] at h₃
      linarith⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hb : BddAbove (range (fun x : ℝ => ((closePairSet u ∩ Icc x (x + r)).ncard : ℝ))) :=
      ⟨r + 2, by rintro _ ⟨x, rfl⟩; exact (hcount r x hr).2⟩
    calc
      _ = (r - 1) / r := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right ((hcount r 0 hr).1.trans (le_ciSup hb 0)) hr.le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    calc
      _ ≤ (r + 2) / r := div_le_div_of_nonneg_right (ciSup_le fun x => (hcount r x hr).2) hr.le
      _ = _ := by field_simp

private theorem pair_separation {u : ℝ} (hu : 0 < u) (hub : u < 1 / 2) :
    (closePairSet u).Pairwise (fun x y => u ≤ |x - y|) := by
  have hint (k : ℤ) : u ≤ |(k : ℝ) - u| := by
    by_cases hk : k ≤ 0
    · have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast hk
      rw [abs_sub_comm]
      exact (show u ≤ u - k by linarith).trans (le_abs_self _)
    · have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      exact (show u ≤ (k : ℝ) - u by linarith).trans (le_abs_self _)
  rintro x (⟨k, rfl⟩ | rfl) y (⟨l, rfl⟩ | rfl) hne
  · have hkl : k ≠ l := fun h => hne (by rw [h])
    rcases lt_or_gt_of_ne hkl with h | h
    · have hh : (k : ℝ) + 1 ≤ l := by exact_mod_cast (show k + 1 ≤ l by omega)
      rw [abs_sub_comm]
      exact (show u ≤ (l : ℝ) - k by linarith).trans (le_abs_self _)
    · have hh : (l : ℝ) + 1 ≤ k := by exact_mod_cast (show l + 1 ≤ k by omega)
      exact (show u ≤ (k : ℝ) - l by linarith).trans (le_abs_self _)
  · exact hint k
  · rw [abs_sub_comm]
    exact hint l
  · exact (hne rfl).elim

private theorem upper_growth {a C : ℝ} {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hr : ∀ x : ℝ, ‖g (x : ℂ)‖ ≤ 1)
    (hC : ∀ z, ‖g z‖ ≤ C * Real.exp (a * |z.im|)) {z : ℂ} (hz : 0 ≤ z.im) :
    ‖g z‖ ≤ Real.exp (a * z.im) := by
  let G : ℂ → ℂ := fun w => Complex.exp (-(a : ℂ) * w) * g (I * w)
  have hG : Differentiable ℂ G := by fun_prop
  have he (w : ℂ) : ‖G w‖ = Real.exp (-a * w.re) * ‖g (I * w)‖ := by
    simp [G, Complex.norm_exp, Complex.mul_re]
  have hi (w : ℂ) : (I * w).im = w.re := by simp [Complex.mul_im]
  have hb (w : ℂ) (hw : 0 ≤ w.re) : ‖G w‖ ≤ C := by
    rw [he]
    calc
      _ ≤ Real.exp (-a * w.re) * (C * Real.exp (a * w.re)) := by
        exact mul_le_mul_of_nonneg_left (by simpa [hi, abs_of_nonneg hw] using hC (I * w)) (by positivity)
      _ = C := by rw [mul_left_comm, ← Real.exp_add]; simp
  have haxis (x : ℝ) : ‖G ((x : ℂ) * I)‖ ≤ 1 := by
    rw [he]
    have h0 : ((x : ℂ) * I).re = 0 := by simp [Complex.mul_re]
    have h1 : I * ((x : ℂ) * I) = ((-x : ℝ) : ℂ) := by
      rw [← mul_assoc, mul_comm I (x : ℂ), mul_assoc, I_mul_I]; simp
    simpa [h0, h1] using hr (-x)
  have hzero (w : ℂ) (hw : 0 ≤ w.re) : ‖G w‖ ≤ 1 := by
    refine PhragmenLindelof.right_half_plane_of_bounded_on_real hG.diffContOnCl ?_ ?_ haxis hw
    · refine ⟨0, by norm_num, 0, Asymptotics.IsBigO.of_bound C ?_⟩
      refine eventually_inf_principal.mpr (Eventually.of_forall fun v hv => ?_)
      simpa using hb v (le_of_lt hv)
    · refine ⟨C, ?_⟩
      exact (eventually_ge_atTop (0 : ℝ)).mono (fun x hx => hb x (by simpa using hx))
  let w := -I * z
  have hw : w.re = z.im := by simp [w, Complex.mul_re]
  have hwz : I * w = z := by simp [w, ← mul_assoc, I_mul_I]
  have H := hzero w (by rwa [hw])
  rw [he, hw, hwz, neg_mul, Real.exp_neg, ← div_eq_inv_mul] at H
  simpa using (div_le_iff₀ (Real.exp_pos (a * z.im))).1 H

private theorem no_kernel {a u : ℝ} (ha : 0 ≤ a) (hu : 0 < u)
    (hs : Real.exp a * u < 1) : ¬ ContractiveKernel (closePairSet u) a := by
  rintro ⟨g, hg, hg0, hgu, hr, C, hC⟩
  have hreal (z : ℂ) : ‖g z‖ ≤ Real.exp (a * |z.im|) := by
    by_cases hz : 0 ≤ z.im
    · simpa [abs_of_nonneg hz] using upper_growth hg hr hC hz
    · have hd : Differentiable ℂ (fun w : ℂ => g (-w)) := by fun_prop
      have hu' := upper_growth hd (by simpa using fun x : ℝ => hr (-x))
        (fun w => by simpa using hC (-w)) (z := -z) (by simp; linarith)
      simpa [abs_of_neg (lt_of_not_ge hz)] using hu'
  let S : Set ℂ := {z | z.im = 0}
  have hconv : Convex ℝ S := by
    change Convex ℝ (Complex.imCLM.toLinearMap.ker : Set ℂ)
    exact Submodule.convex _
  have hderiv (z : ℂ) (hz : z ∈ S) : ‖deriv g z‖ ≤ Real.exp a := by
    have hz' : z.im = 0 := hz
    have H := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (R := 1) (C := Real.exp a) (c := z) (by norm_num) hg.diffContOnCl ?_
    · simpa using H
    · intro w hw
      have hi : |w.im| ≤ 1 := calc
        _ = |(w - z).im| := by simp [hz']
        _ ≤ ‖w - z‖ := Complex.abs_im_le_norm _
        _ = _ := by simpa [Metric.mem_sphere, dist_eq_norm] using hw
      exact (hreal w).trans (Real.exp_le_exp.mpr (by nlinarith))
  have H := hconv.norm_image_sub_le_of_norm_deriv_le (fun z _ => hg z) hderiv
    (x := (0 : ℂ)) (y := (u : ℂ)) (by simp [S]) (by simp [S])
  rw [hgu u (Or.inr rfl) hu.ne', hg0, zero_sub, norm_neg, norm_one, sub_zero,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu] at H
  exact hs.not_ge H

/-- The radial product has no bound of the proposed form in general, and
there is no finite density-only threshold for contractive interpolation. -/
private theorem complete :
    (0 ∈ squares ∧ density squares 0 ∧
      (∀ R > 0, ∀ j, j < squareCut R ↔ ((j : ℝ) + 1) ^ 2 < R) ∧
      ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∀ z, Tendsto (fun R => squareProduct R z) atTop (𝓝 (f z))) ∧
        ∀ a > (0 : ℝ), ∀ C m : ℝ,
          ¬ ∀ z : ℂ, ‖f z‖ ≤ C * (‖z‖ + 1) ^ m * Real.exp (a * |z.im|)) ∧
    (∀ a > (1 : ℝ), ∃ u : ℝ, 0 < u ∧ u < 1 / 2 ∧
      density (closePairSet u) 1 ∧ (closePairSet u).Pairwise (fun x y => u ≤ |x - y|) ∧
      ¬ ContractiveKernel (closePairSet u) a) := by
  constructor
  · exact ⟨⟨0, by simp⟩, squares_density, cutoff_mem, squareSeries, squareSeries_entire,
      squares_product_limit, fun a _ C m => no_growth squares_product_limit a C m⟩
  · intro a ha
    let u := (4 * Real.exp a)⁻¹
    have hu : 0 < u := by dsimp [u]; positivity
    have he := Real.one_le_exp (by linarith : 0 ≤ a)
    have hub : u < 1 / 2 := by dsimp [u]; rw [inv_eq_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hs : Real.exp a * u < 1 := by dsimp [u]; rw [inv_eq_one_div, ← mul_div_assoc, mul_one, div_lt_one (by positivity)]; linarith
    exact ⟨u, hu, hub, pair_density u, pair_separation hu hub, no_kernel (by linarith) hu hs⟩


end
end OMA.S_mo_145699

theorem OMA.solution : type_of% @OMA.S_mo_145699.main :=
  @OMA.S_mo_145699.complete
