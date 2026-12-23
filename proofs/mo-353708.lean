import OMAStatements.S_mo_353708

namespace OMA.X_mo_353708

open Filter Topology

noncomputable def e (n : ℕ) : ℝ := 1 / 2 + 1 / ((n : ℝ) + 2)
noncomputable def c (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n
noncomputable def q (k : ℕ) : ℝ := 1 / ((k : ℝ) + 2)
noncomputable def A (x : ℝ) : ℝ := ∑' n, c n * |x| ^ e n
noncomputable def B (x : ℝ) : ℝ := ∑' k, c k * |x - q k|
noncomputable def F (x : ℝ) : ℝ := A x - B x

theorem e_gt (n : ℕ) : 1 / 2 < e n := by
  unfold e; have : (0:ℝ) < 1 / ((n : ℝ) + 2) := by positivity
  linarith

theorem e_pos (n : ℕ) : 0 < e n := lt_trans (by norm_num) (e_gt n)

theorem e_le (n : ℕ) : e n ≤ 1 := by
  unfold e
  have h : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le (by norm_num)
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  linarith

theorem c_pos (n : ℕ) : 0 < c n := by unfold c; positivity

theorem c_summable : Summable c := by
  unfold c; exact summable_geometric_two

theorem c_tsum : ∑' n, c n = 2 := by
  unfold c; exact tsum_geometric_two

theorem rpow_le_max (x : ℝ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    |x| ^ p ≤ max 1 |x| := by
  rcases le_total |x| 1 with h | h
  · exact le_trans (Real.rpow_le_one (abs_nonneg x) h hp0) (le_max_left _ _)
  · calc |x| ^ p ≤ |x| ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h hp1
      _ = |x| := Real.rpow_one _
      _ ≤ max 1 |x| := le_max_right _ _

theorem A_summable (x : ℝ) : Summable (fun n => c n * |x| ^ e n) := by
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg (c_pos n).le (Real.rpow_nonneg (abs_nonneg x) _))
    (fun n => mul_le_mul_of_nonneg_left (rpow_le_max x (e_pos n).le (e_le n)) (c_pos n).le)
    (c_summable.mul_right (max 1 |x|))

theorem B_summable (x : ℝ) : Summable (fun k => c k * |x - q k|) := by
  refine Summable.of_nonneg_of_le
    (fun k => mul_nonneg (c_pos k).le (abs_nonneg _))
    (fun k => mul_le_mul_of_nonneg_left ?_ (c_pos k).le)
    (c_summable.mul_right (|x| + 1))
  have hq : |q k| ≤ 1 := by
    unfold q
    rw [abs_of_pos (by positivity)]
    apply div_le_one_of_le₀ _ (by positivity)
    have : (0:ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  calc |x - q k| ≤ |x| + |q k| := abs_sub _ _
    _ ≤ |x| + 1 := by linarith

theorem pow_diff {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |x ^ p - y ^ p| ≤ |x - y| ^ p := by
  rcases le_total y x with hxy | hxy
  · have h1 : x ^ p ≤ y ^ p + (x - y) ^ p := by
      have := Real.rpow_add_le_add_rpow hy (sub_nonneg.2 hxy) hp0 hp1
      rwa [add_sub_cancel] at this
    have h2 : y ^ p ≤ x ^ p := Real.rpow_le_rpow hy hxy hp0
    rw [abs_of_nonneg (sub_nonneg.2 h2), abs_of_nonneg (sub_nonneg.2 hxy)]
    linarith
  · have h1 : y ^ p ≤ x ^ p + (y - x) ^ p := by
      have := Real.rpow_add_le_add_rpow hx (sub_nonneg.2 hxy) hp0 hp1
      rwa [add_sub_cancel] at this
    have h2 : x ^ p ≤ y ^ p := Real.rpow_le_rpow hx hxy hp0
    rw [abs_of_nonpos (sub_nonpos.2 h2), abs_of_nonpos (sub_nonpos.2 hxy)]
    rw [neg_sub, neg_sub]
    linarith

theorem A_diff {x y h : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hh : 0 ≤ h) (hxy : |x - y| ≤ h) :
    |A x - A y| ≤ ∑' n, c n * h ^ e n := by
  have hs : Summable (fun n => c n * h ^ e n) := by
    have := A_summable h
    simpa [abs_of_nonneg hh] using this
  have hterm : ∀ n, |c n * |x| ^ e n - c n * |y| ^ e n| ≤ c n * h ^ e n := by
    intro n
    rw [← mul_sub, abs_mul, abs_of_pos (c_pos n), abs_of_nonneg hx, abs_of_nonneg hy]
    apply mul_le_mul_of_nonneg_left _ (c_pos n).le
    calc |x ^ e n - y ^ e n| ≤ |x - y| ^ e n := pow_diff (e_pos n).le (e_le n) hx hy
      _ ≤ h ^ e n := Real.rpow_le_rpow (abs_nonneg _) hxy (e_pos n).le
  have hd : A x - A y = ∑' n, (c n * |x| ^ e n - c n * |y| ^ e n) := by
    unfold A; rw [Summable.tsum_sub (A_summable x) (A_summable y)]
  rw [hd, abs_le]
  constructor
  · rw [← tsum_neg]
    exact Summable.tsum_le_tsum (fun n => (abs_le.1 (hterm n)).1) hs.neg
      ((A_summable x).sub (A_summable y))
  · exact Summable.tsum_le_tsum (fun n => (abs_le.1 (hterm n)).2)
      ((A_summable x).sub (A_summable y)) hs

theorem B_diff (x y : ℝ) : |B x - B y| ≤ 2 * |x - y| := by
  have hs : Summable (fun k => c k * |x - y|) := c_summable.mul_right _
  have hterm : ∀ k, abs (c k * |x - q k| - c k * |y - q k|) ≤ c k * |x - y| := by
    intro k
    rw [← mul_sub, abs_mul, abs_of_pos (c_pos k)]
    apply mul_le_mul_of_nonneg_left _ (c_pos k).le
    have := abs_abs_sub_abs_le_abs_sub (x - q k) (y - q k)
    rwa [sub_sub_sub_cancel_right] at this
  have hd : B x - B y = ∑' k, (c k * |x - q k| - c k * |y - q k|) := by
    unfold B; rw [Summable.tsum_sub (B_summable x) (B_summable y)]
  have h2 : ∑' k, c k * |x - y| = 2 * |x - y| := by
    rw [Summable.tsum_mul_right _ c_summable, c_tsum]
  rw [hd, ← h2, abs_le]
  constructor
  · rw [← tsum_neg]
    exact Summable.tsum_le_tsum (fun n => (abs_le.1 (hterm n)).1) hs.neg
      ((B_summable x).sub (B_summable y))
  · exact Summable.tsum_le_tsum (fun n => (abs_le.1 (hterm n)).2)
      ((B_summable x).sub (B_summable y)) hs

/-- Modulus of continuity of `F` on `[0, ∞)`. -/
noncomputable def ω (h : ℝ) : ℝ := ∑' n, c n * h ^ e n + 2 * h

theorem F_mod {x y h : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hh : 0 ≤ h) (hxy : |x - y| ≤ h) :
    |F x - F y| ≤ ω h := by
  unfold F ω
  have h1 := A_diff hx hy hh hxy
  have h2 := B_diff x y
  have : A x - B x - (A y - B y) = (A x - A y) - (B x - B y) := by ring
  rw [this]
  calc |(A x - A y) - (B x - B y)| ≤ |A x - A y| + |B x - B y| := abs_sub _ _
    _ ≤ _ := by linarith

end OMA.X_mo_353708
namespace OMA.X_mo_353708

open Filter Topology

theorem F_holder {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    |F x - F y| ≤ 4 * |x - y| ^ (1 / 2 : ℝ) := by
  set h := |x - y| with hh
  have h0 : 0 ≤ h := abs_nonneg _
  have h1 : h ≤ 1 := by
    rw [hh, abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have hm := F_mod hx.1 hy.1 h0 le_rfl
  unfold ω at hm
  have hs1 : ∑' n, c n * h ^ e n ≤ ∑' n, c n * h ^ (1 / 2 : ℝ) := by
    apply Summable.tsum_le_tsum _ (by simpa [abs_of_nonneg h0] using A_summable h)
      (c_summable.mul_right _)
    intro n
    apply mul_le_mul_of_nonneg_left _ (c_pos n).le
    exact Real.rpow_le_rpow_of_exponent_ge' h0 h1 (by norm_num) (e_gt n).le
  have hs2 : ∑' n, c n * h ^ (1 / 2 : ℝ) = 2 * h ^ (1 / 2 : ℝ) := by
    rw [Summable.tsum_mul_right _ c_summable, c_tsum]
  have hs3 : h ≤ h ^ (1 / 2 : ℝ) := by
    calc h = h ^ (1 : ℝ) := (Real.rpow_one h).symm
      _ ≤ h ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge' h0 h1 (by norm_num) (by norm_num)
  linarith

theorem rpow_cont (p : ℝ) (hp : 0 < p) : Continuous (fun x : ℝ => |x| ^ p) :=
  (Real.continuous_rpow_const hp.le).comp continuous_abs

theorem A_contOn : ContinuousOn A (Set.Icc 0 1) := by
  unfold A
  refine continuousOn_tsum (u := c) (fun n => ((continuous_const.mul (rpow_cont _ (e_pos n))).continuousOn)) c_summable ?_
  intro n x hx
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (c_pos n), abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  have : |x| ^ e n ≤ 1 := Real.rpow_le_one (abs_nonneg _) (by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]) (e_pos n).le
  nlinarith [c_pos n]

theorem q_mem (k : ℕ) : q k ∈ Set.Ioo (0:ℝ) 1 := by
  unfold q
  have : (0:ℝ) ≤ k := Nat.cast_nonneg k
  constructor
  · positivity
  · rw [div_lt_one (by positivity)]; linarith

theorem B_contOn : ContinuousOn B (Set.Icc 0 1) := by
  unfold B
  refine continuousOn_tsum (u := c) (fun n => (by fun_prop : Continuous fun x => c n * |x - q n|).continuousOn) c_summable ?_
  intro n x hx
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (c_pos n), abs_abs]
  have hq := q_mem n
  have : |x - q n| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hq.1, hq.2]
  nlinarith [c_pos n]

theorem F_contOn : ContinuousOn F (Set.Icc 0 1) := by
  unfold F
  exact A_contOn.sub B_contOn

theorem inLip : OMA.S_mo_353708.InLip 0 (1 / 2) 0 1 F := by
  refine ⟨?_, 4, ?_⟩
  · simpa using F_contOn
  · intro x hx y hy
    simp only [iteratedDerivWithin_zero]
    exact F_holder hx hy

theorem A_zero : A 0 = 0 := by
  unfold A
  have : ∀ n, c n * |(0:ℝ)| ^ e n = 0 := by
    intro n; rw [abs_zero, Real.zero_rpow (e_pos n).ne', mul_zero]
  rw [show (fun n => c n * |(0:ℝ)| ^ e n) = fun _ => (0:ℝ) from funext this]
  exact tsum_zero

theorem F_lower {t : ℝ} (ht : 0 < t) (m : ℕ) : c m * t ^ e m - 2 * t ≤ F t - F 0 := by
  have h1 : c m * t ^ e m ≤ A t := by
    have := Summable.le_tsum (A_summable t) m (fun j _ => mul_nonneg (c_pos j).le
      (Real.rpow_nonneg (abs_nonneg _) _))
    simpa [A, abs_of_pos ht] using this
  have h2 := B_diff t 0
  rw [sub_zero, abs_of_pos ht] at h2
  have h3 := (abs_le.1 h2).2
  unfold F
  rw [A_zero]
  linarith

theorem rpow_tendsto_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun t : ℝ => t ^ p) (𝓝 0) (𝓝 0) := by
  have := (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto
  simpa [Real.zero_rpow hp.ne'] using this

theorem notLip (ε : ℝ) (hε : 0 < ε) : ¬ OMA.S_mo_353708.InLip 0 (1 / 2 + ε) 0 1 F := by
  rintro ⟨-, C, hC⟩
  simp only [iteratedDerivWithin_zero] at hC
  set m : ℕ := ⌈1 / ε⌉₊ + 1 with hm
  have hm1 : (1:ℝ) ≤ m := by rw [hm]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈1 / ε⌉₊]
  have hmε : 1 / ((m:ℝ) + 2) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have := Nat.le_ceil (1 / ε)
    have h' : (1:ℝ) / ε < m + 2 := by rw [hm]; push_cast; linarith
    rw [div_lt_iff₀ hε] at h'
    linarith
  have hem1 : e m < 1 := by
    unfold e
    have : 1 / ((m:ℝ) + 2) < 1 / 2 := by
      apply one_div_lt_one_div_of_lt (by norm_num); linarith
    linarith
  have hemε : e m < 1 / 2 + ε := by unfold e; linarith
  set d1 := 1 - e m with hd1
  set d2 := 1 / 2 + ε - e m with hd2
  have hd1p : 0 < d1 := by rw [hd1]; linarith
  have hd2p : 0 < d2 := by rw [hd2]; linarith
  have hlim : Tendsto (fun t : ℝ => 2 * t ^ d1 + |C| * t ^ d2) (𝓝 0) (𝓝 0) := by
    have := ((rpow_tendsto_zero hd1p).const_mul 2).add ((rpow_tendsto_zero hd2p).const_mul |C|)
    simpa using this
  have hev : ∀ᶠ t in 𝓝[>] (0:ℝ), 2 * t ^ d1 + |C| * t ^ d2 < c m ∧ 0 < t ∧ t ≤ 1 := by
    refine (Filter.Eventually.filter_mono nhdsWithin_le_nhds (hlim.eventually (gt_mem_nhds (c_pos m)))).and ?_
    have : Set.Ioc (0:ℝ) 1 ∈ 𝓝[>] (0:ℝ) := Ioc_mem_nhdsGT (by norm_num)
    filter_upwards [this] with t ht using ⟨ht.1, ht.2⟩
  obtain ⟨t, ht1, ht0, ht2⟩ := hev.exists
  have hb := hC t ⟨ht0.le, ht2⟩ 0 ⟨le_rfl, zero_le_one⟩
  rw [sub_zero, abs_of_pos ht0] at hb
  have hlow := F_lower ht0 m
  have hF : F t - F 0 ≤ |C| * t ^ (1 / 2 + ε) := by
    calc F t - F 0 ≤ |F t - F 0| := le_abs_self _
      _ ≤ C * t ^ (1 / 2 + ε) := hb
      _ ≤ |C| * t ^ (1 / 2 + ε) := by
        apply mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg ht0.le _)
  have ht_eq : t = t ^ e m * t ^ d1 := by
    rw [← Real.rpow_add ht0, hd1, add_sub_cancel, Real.rpow_one]
  have ht_eq2 : t ^ (1 / 2 + ε) = t ^ e m * t ^ d2 := by
    rw [← Real.rpow_add ht0, hd2, add_sub_cancel]
  have hpos : 0 < t ^ e m := Real.rpow_pos_of_pos ht0 _
  have key : t ^ e m * c m ≤ t ^ e m * (2 * t ^ d1 + |C| * t ^ d2) := by
    have : c m * t ^ e m ≤ 2 * t + |C| * t ^ (1 / 2 + ε) := by linarith
    rw [ht_eq2] at this
    nth_rewrite 2 [ht_eq] at this
    nlinarith
  have := le_of_mul_le_mul_left key hpos
  linarith

end OMA.X_mo_353708
namespace OMA.X_mo_353708

open Filter Topology
open scoped ContDiff

theorem tsum_combo {u v w : ℕ → ℝ} (hu : Summable u) (hv : Summable v) (hw : Summable w) :
    ∑' n, u n + ∑' n, v n - 2 * ∑' n, w n = ∑' n, (u n + v n - 2 * w n) := by
  rw [Summable.tsum_sub (hu.add hv) (hw.mul_left 2), Summable.tsum_add hu hv,
    Summable.tsum_mul_left 2 hw]

theorem A_second {x t : ℝ} (ht : 0 < t) (htx : t < x) :
    A (x + t) + A (x - t) - 2 * A x ≤ 0 := by
  unfold A
  rw [tsum_combo (A_summable _) (A_summable _) (A_summable _)]
  apply tsum_nonpos
  intro n
  have hc := Real.concaveOn_rpow (e_pos n).le (e_le n)
  have h1 : (0:ℝ) ≤ x + t := by linarith
  have h2 : (0:ℝ) ≤ x - t := by linarith
  have hconc := hc.2 (Set.mem_Ici.2 h1) (Set.mem_Ici.2 h2) (by norm_num : (0:ℝ) ≤ 1 / 2)
    (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconc
  have hmid : 1 / 2 * (x + t) + 1 / 2 * (x - t) = x := by ring
  rw [hmid] at hconc
  rw [abs_of_nonneg h1, abs_of_nonneg h2, abs_of_nonneg (by linarith : (0:ℝ) ≤ x)]
  have := c_pos n
  nlinarith

theorem B_second {t : ℝ} (ht : 0 < t) (k : ℕ) :
    2 * c k * t ≤ B (q k + t) + B (q k - t) - 2 * B (q k) := by
  unfold B
  rw [tsum_combo (B_summable _) (B_summable _) (B_summable _)]
  have hnn : ∀ j, 0 ≤ c j * |q k + t - q j| + c j * |q k - t - q j| - 2 * (c j * |q k - q j|) := by
    intro j
    have h := abs_add_le (q k + t - q j) (q k - t - q j)
    have h2 : q k + t - q j + (q k - t - q j) = 2 * (q k - q j) := by ring
    rw [h2, abs_mul, abs_two] at h
    have := c_pos j
    nlinarith
  have hle := Summable.le_tsum (((B_summable (q k + t)).add (B_summable (q k - t))).sub
    ((B_summable (q k)).mul_left 2)) k (fun j _ => hnn j)
  have hk : c k * |q k + t - q k| + c k * |q k - t - q k| - 2 * (c k * |q k - q k|) = 2 * c k * t := by
    rw [add_sub_cancel_left, sub_self, abs_zero, show q k - t - q k = -t by ring, abs_neg,
      abs_of_pos ht]
    ring
  rw [hk] at hle
  exact hle

theorem F_not_diff (k : ℕ) : ¬ DifferentiableAt ℝ F (q k) := by
  intro hd
  have hD := hd.hasDerivAt
  set D := deriv F (q k)
  have h1 : HasDerivAt (fun t => F (q k + t)) D 0 :=
    HasDerivAt.comp_const_add (q k) 0 (by rwa [add_zero])
  have h2 : HasDerivAt (fun t => F (q k - t)) (-D) 0 :=
    HasDerivAt.comp_const_sub (q k) 0 (by rwa [sub_zero])
  have hG := (h1.add h2).tendsto_slope_zero_right
  have hq := q_mem k
  have hev : ∀ᶠ t in 𝓝[>] (0:ℝ),
      t⁻¹ • ((F (q k + (0 + t)) + F (q k - (0 + t))) - (F (q k + 0) + F (q k - 0))) ≤ -(2 * c k) := by
    filter_upwards [Ioo_mem_nhdsGT hq.1] with t ht
    rw [zero_add, add_zero, sub_zero, smul_eq_mul]
    have ha := A_second ht.1 ht.2
    have hb := B_second ht.1 k
    have hsec : F (q k + t) + F (q k - t) - (F (q k) + F (q k)) ≤ -(2 * c k) * t := by
      unfold F; linarith
    rw [inv_mul_le_iff₀ ht.1]
    linarith
  have hlim := le_of_tendsto hG hev
  have := c_pos k
  linarith

theorem infSet : {x ∈ Set.Ioo (0:ℝ) 1 | ¬ ContDiffAt ℝ ∞ F x}.Infinite := by
  apply Set.infinite_of_injective_forall_mem (f := q)
  · intro a b hab
    unfold q at hab
    have : (a:ℝ) + 2 = b + 2 := by
      have := congrArg (fun x : ℝ => x⁻¹) hab
      simpa using this
    exact_mod_cast (add_right_cancel this)
  · intro k
    refine ⟨q_mem k, fun h => F_not_diff k (h.differentiableAt (by simp))⟩

end OMA.X_mo_353708
namespace OMA.X_mo_353708

open Filter Topology

/-- Hat function of the node `i/N`. -/
noncomputable def hat (N i : ℕ) (x : ℝ) : ℝ := max 0 (1 - |(N : ℝ) * x - i|)

/-- Piecewise linear interpolant of `F` on the grid `i/N`. -/
noncomputable def fh (N : ℕ) (x : ℝ) : ℝ := ∑ i ∈ Finset.range (N + 1), F ((i : ℝ) / N) * hat N i x

theorem fh_cell {N k : ℕ} (hk : k < N) {x : ℝ} (h1 : (k : ℝ) ≤ N * x) (h2 : (N : ℝ) * x ≤ k + 1) :
    fh N x = F ((k : ℝ) / N) * (k + 1 - N * x) + F (((k : ℝ) + 1) / N) * (N * x - k) := by
  unfold fh
  rw [Finset.sum_eq_add_of_mem k (k + 1) (Finset.mem_range.2 (by omega))
    (Finset.mem_range.2 (by omega)) (by omega)]
  · have hk1 : hat N k x = k + 1 - N * x := by
      unfold hat
      rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]
      ring
    have hk2 : hat N (k + 1) x = N * x - k := by
      unfold hat
      push_cast
      rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]
      ring
    rw [hk1, hk2]
    push_cast
    ring
  · intro j _ hj
    have hz : hat N j x = 0 := by
      unfold hat
      apply max_eq_left
      have : 1 ≤ |(N : ℝ) * x - j| := by
        rcases Nat.lt_or_gt_of_ne hj.1 with h | h
        · have : (j : ℝ) + 1 ≤ k := by exact_mod_cast h
          rw [abs_of_nonneg (by linarith)]; linarith
        · have : (k : ℝ) + 2 ≤ j := by
            have : k + 2 ≤ j := by omega
            exact_mod_cast this
          rw [abs_of_nonpos (by linarith)]; linarith
      linarith
    rw [hz, mul_zero]

theorem step_eq (N : ℕ) : OMA.S_mo_353708.step 0 1 N = 1 / N := by
  unfold OMA.S_mo_353708.step; ring

theorem spline (N : ℕ) (hN : 0 < N) : OMA.S_mo_353708.IsSplineInterpolant 0 0 1 N F (fh N) := by
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  refine ⟨?_, ?_, ?_⟩
  · have : Continuous (fh N) := by
      unfold fh hat
      fun_prop
    simpa using this.continuousOn
  · intro i hi
    rw [step_eq, zero_add]
    have hx : (i : ℝ) * (1 / N) = i / N := by ring
    rw [hx]
    have hNx : (N : ℝ) * (i / N) = i := by field_simp
    rcases Nat.lt_or_ge i N with h | h
    · rw [fh_cell h (by rw [hNx]) (by rw [hNx]; linarith), hNx]
      ring
    · have hiN : i = N := le_antisymm hi h
      subst hiN
      obtain ⟨M, rfl⟩ : ∃ M, i = M + 1 := ⟨i - 1, by omega⟩
      have hM : M < M + 1 := Nat.lt_succ_self M
      rw [fh_cell hM (by rw [hNx]; push_cast; linarith) (by rw [hNx]; push_cast; linarith), hNx]
      push_cast
      ring
  · intro i hi
    refine ⟨Polynomial.C ((N : ℝ) * (F (((i : ℝ) + 1) / N) - F ((i : ℝ) / N))) * Polynomial.X +
      Polynomial.C (F ((i : ℝ) / N) * (i + 1) - F (((i : ℝ) + 1) / N) * i),
      le_trans Polynomial.natDegree_linear_le (by norm_num), ?_⟩
    intro x hx
    rw [step_eq, zero_add, zero_add] at hx
    have h1 : (i : ℝ) ≤ N * x := by
      have := mul_le_mul_of_nonneg_left hx.1 hNr.le
      rwa [show (N : ℝ) * ((i : ℝ) * (1 / N)) = i by field_simp] at this
    have h2 : (N : ℝ) * x ≤ i + 1 := by
      have := mul_le_mul_of_nonneg_left hx.2 hNr.le
      rwa [show (N : ℝ) * (((i : ℝ) + 1) * (1 / N)) = i + 1 by field_simp] at this
    rw [fh_cell hi h1 h2]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    ring

theorem fh_err (N : ℕ) (hN : 0 < N) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    |F x - fh N x| ≤ ω (1 / N) := by
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  obtain ⟨k, hk, h1, h2⟩ : ∃ k : ℕ, k < N ∧ (k : ℝ) ≤ N * x ∧ (N : ℝ) * x ≤ k + 1 := by
    rcases lt_or_eq_of_le hx.2 with hx1 | hx1
    · refine ⟨⌊(N : ℝ) * x⌋₊, ?_, Nat.floor_le (by nlinarith [hx.1]), (Nat.lt_floor_add_one _).le⟩
      rw [Nat.floor_lt (by nlinarith [hx.1])]
      nlinarith
    · refine ⟨N - 1, by omega, ?_, ?_⟩
      · rw [hx1, Nat.cast_sub (by omega)]; simp
      · rw [hx1, Nat.cast_sub (by omega)]; simp
  rw [fh_cell hk h1 h2]
  set s := (N : ℝ) * x - k with hs
  have hs0 : 0 ≤ s := by rw [hs]; linarith
  have hs1 : s ≤ 1 := by rw [hs]; linarith
  have hh : (0:ℝ) ≤ 1 / N := by positivity
  have hxk : |x - k / N| ≤ 1 / N := by
    rw [abs_le]; constructor
    · rw [div_eq_mul_one_div (k:ℝ)]
      have : (k : ℝ) * (1 / N) ≤ x := by
        rw [← div_eq_mul_one_div, div_le_iff₀ hNr]; linarith
      linarith [this, hh]
    · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hNr]; linarith
  have hxk1 : |x - (k + 1) / N| ≤ 1 / N := by
    rw [abs_le]; constructor
    · rw [le_sub_iff_add_le, ← sub_eq_neg_add, ← sub_div, div_le_iff₀ hNr]; linarith
    · rw [sub_le_iff_le_add]
      have : x ≤ ((k:ℝ) + 1) / N := by rw [le_div_iff₀ hNr]; linarith
      linarith
  have e1 := F_mod hx.1 (by positivity) hh hxk
  have e2 := F_mod hx.1 (by positivity) hh hxk1
  have hrw : F x - (F (k / N) * (k + 1 - N * x) + F ((k + 1) / N) * (N * x - k)) =
      (1 - s) * (F x - F (k / N)) + s * (F x - F ((k + 1) / N)) := by
    rw [hs]; ring
  rw [hrw]
  calc |(1 - s) * (F x - F (k / N)) + s * (F x - F ((k + 1) / N))|
      ≤ |(1 - s) * (F x - F (k / N))| + |s * (F x - F ((k + 1) / N))| := abs_add_le _ _
    _ = (1 - s) * |F x - F (k / N)| + s * |F x - F ((k + 1) / N)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - s), abs_of_nonneg hs0]
    _ ≤ (1 - s) * ω (1 / N) + s * ω (1 / N) := by
        gcongr
    _ = ω (1 / N) := by ring

/-- `ω h / h^(1/2)`. -/
noncomputable def ratio (h : ℝ) : ℝ := ∑' n, c n * h ^ (e n - 1 / 2) + 2 * h ^ (1 / 2 : ℝ)

theorem ω_eq {h : ℝ} (hh : 0 < h) : ω h = h ^ (1 / 2 : ℝ) * ratio h := by
  unfold ω ratio
  have h1 : ∀ n, c n * h ^ e n = h ^ (1 / 2 : ℝ) * (c n * h ^ (e n - 1 / 2)) := by
    intro n
    rw [mul_left_comm, ← Real.rpow_add hh, add_sub_cancel]
  have h2 : h = h ^ (1 / 2 : ℝ) * h ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hh]; norm_num
  rw [show (fun n => c n * h ^ e n) = fun n => h ^ (1 / 2 : ℝ) * (c n * h ^ (e n - 1 / 2)) from
    funext h1, tsum_mul_left, mul_add]
  congr 1
  linear_combination 2 * h2

theorem ratio_tendsto : Tendsto ratio (𝓝[>] 0) (𝓝 0) := by
  have hterm : ∀ n, Tendsto (fun h : ℝ => c n * h ^ (e n - 1 / 2)) (𝓝[>] 0) (𝓝 (c n * 0)) := by
    intro n
    have hp : 0 < e n - 1 / 2 := by linarith [e_gt n]
    exact ((rpow_tendsto_zero hp).const_mul (c n)).mono_left nhdsWithin_le_nhds
  have hsum : Tendsto (fun h : ℝ => ∑' n, c n * h ^ (e n - 1 / 2)) (𝓝[>] 0)
      (𝓝 (∑' n : ℕ, c n * 0)) := by
    refine tendsto_tsum_of_dominated_convergence c_summable hterm ?_
    filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1)] with h hh n
    have hp : 0 ≤ e n - 1 / 2 := by linarith [e_gt n]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (c_pos n),
      abs_of_nonneg (Real.rpow_nonneg hh.1.le _)]
    have := Real.rpow_le_one hh.1.le hh.2 hp
    nlinarith [c_pos n]
  have h2 : Tendsto (fun h : ℝ => 2 * h ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 (2 * 0)) :=
    ((rpow_tendsto_zero (by norm_num)).const_mul 2).mono_left nhdsWithin_le_nhds
  have := hsum.add h2
  simp only [mul_zero, tsum_zero, add_zero] at this
  exact this

theorem small_error (C₁ : ℝ) (hC : 0 < C₁) :
    ∃ N : ℕ, 0 < N ∧ ∀ x ∈ Set.Icc (0:ℝ) 1, |F x - fh N x| < C₁ * (1 / (N : ℝ)) ^ (1 / 2 : ℝ) := by
  have hN : Tendsto (fun N : ℕ => (1 : ℝ) / N) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_atTop_nhds_zero_nat, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with N hN
    exact Set.mem_Ioi.2 (by positivity)
  have hev := (ratio_tendsto.comp hN).eventually (gt_mem_nhds hC)
  obtain ⟨N, hN0, hNr⟩ := ((eventually_gt_atTop 0).and hev).exists
  refine ⟨N, hN0, fun x hx => ?_⟩
  have hpos : (0:ℝ) < 1 / N := by
    have : (0:ℝ) < N := by exact_mod_cast hN0
    positivity
  calc |F x - fh N x| ≤ ω (1 / N) := fh_err N hN0 hx
    _ = (1 / (N : ℝ)) ^ (1 / 2 : ℝ) * ratio (1 / N) := ω_eq hpos
    _ < (1 / (N : ℝ)) ^ (1 / 2 : ℝ) * C₁ := by
        apply mul_lt_mul_of_pos_left hNr (Real.rpow_pos_of_pos hpos _)
    _ = C₁ * (1 / (N : ℝ)) ^ (1 / 2 : ℝ) := by ring

end OMA.X_mo_353708

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_353708.main) := by
  intro h
  obtain ⟨C₁, hC₁, hall⟩ := h 0 (1 / 2) 0 1 OMA.X_mo_353708.F (by norm_num) (by norm_num)
    (by norm_num) OMA.X_mo_353708.inLip OMA.X_mo_353708.notLip OMA.X_mo_353708.infSet
    OMA.X_mo_353708.fh OMA.X_mo_353708.spline
  obtain ⟨N, hN, herr⟩ := OMA.X_mo_353708.small_error C₁ hC₁
  obtain ⟨x, hx, hle⟩ := hall N hN
  have := herr x hx
  rw [OMA.X_mo_353708.step_eq] at hle
  norm_num at hle this
  linarith
