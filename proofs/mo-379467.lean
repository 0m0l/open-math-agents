import OMAStatements.S_mo_379467

open Filter Topology Polynomial
open scoped BigOperators

namespace OMA.MO379467

noncomputable section

section BumpPartition

/-- Smooth bump equal to `1` on `[-1/2, 1/2]` and `0` outside `(-1, 1)`. -/
def bump : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- Dyadic partition pieces `ψ_n(t) = b(2^{n-1} t) - b(2^n t)`. -/
def psi (n : ℕ) (t : ℝ) : ℝ := bump ((2 : ℝ) ^ (n - 1) * t) - bump ((2 : ℝ) ^ n * t)

lemma psi_contDiff (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (psi n) :=
  (bump.contDiff.comp (contDiff_const.mul contDiff_id)).sub
    (bump.contDiff.comp (contDiff_const.mul contDiff_id))

lemma psi_eq_zero_of_ge {n : ℕ} {t : ℝ} (ht : 1 ≤ (2 : ℝ) ^ (n - 1) * |t|) : psi n t = 0 := by
  have hle : (2 : ℝ) ^ (n - 1) * |t| ≤ (2 : ℝ) ^ n * |t| :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.sub_le n 1)) (abs_nonneg t)
  rw [psi, bump.zero_of_le_dist (by simpa [bump, Real.dist_eq, abs_mul, abs_pow] using ht),
    bump.zero_of_le_dist (by simpa [bump, Real.dist_eq, abs_mul, abs_pow] using le_trans ht hle), sub_self]

lemma psi_eq_zero_of_le {n : ℕ} {t : ℝ} (ht : (2 : ℝ) ^ n * |t| ≤ 1 / 2) : psi n t = 0 := by
  have hle : (2 : ℝ) ^ (n - 1) * |t| ≤ (2 : ℝ) ^ n * |t| :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.sub_le n 1)) (abs_nonneg t)
  rw [psi, bump.one_of_mem_closedBall (by simpa [bump, Metric.mem_closedBall, Real.dist_eq, abs_mul, abs_pow] using le_trans hle ht),
    bump.one_of_mem_closedBall (by simpa [bump, Metric.mem_closedBall, Real.dist_eq, abs_mul, abs_pow] using ht), sub_self]

lemma iteratedDeriv_psi_eq_zero_of_gt {n s : ℕ} {t : ℝ} (ht : 1 < (2 : ℝ) ^ (n - 1) * |t|) :
    iteratedDeriv s (psi n) t = 0 := by
  have hev : psi n =ᶠ[𝓝 t] 0 :=
    Filter.eventually_of_mem ((isOpen_lt continuous_const (continuous_const.mul continuous_abs)).mem_nhds ht)
      fun _ hu => psi_eq_zero_of_ge hu.le
  rw [hev.iteratedDeriv_eq]; simp

lemma iteratedDeriv_psi_eq_zero_of_lt {n s : ℕ} {t : ℝ} (ht : (2 : ℝ) ^ n * |t| < 1 / 2) :
    iteratedDeriv s (psi n) t = 0 := by
  have hev : psi n =ᶠ[𝓝 t] 0 :=
    Filter.eventually_of_mem ((isOpen_lt (continuous_const.mul continuous_abs) continuous_const).mem_nhds ht)
      fun _ hu => psi_eq_zero_of_le hu.le
  rw [hev.iteratedDeriv_eq]; simp

lemma sum_psi_eq_sub (K : ℕ) (t : ℝ) :
    ∑ n ∈ Finset.Icc 1 K, psi n t = bump t - bump ((2 : ℝ) ^ K * t) := by
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_Icc_succ_top (Nat.succ_pos K), ih, psi]; simp only [Nat.add_sub_cancel]; ring

lemma sum_iteratedDeriv_psi {K s : ℕ} {t : ℝ} (h1 : |t| < 1 / 2) (h2 : 1 < (2 : ℝ) ^ K * |t|) :
    ∑ n ∈ Finset.Icc 1 K, iteratedDeriv s (psi n) t = if s = 0 then 1 else 0 := by
  have hev : (fun u => ∑ n ∈ Finset.Icc 1 K, psi n u) =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
    refine Filter.eventually_of_mem (((isOpen_lt continuous_abs continuous_const).inter
      (isOpen_lt continuous_const (continuous_const.mul continuous_abs))).mem_nhds ⟨h1, h2⟩) fun u ⟨hu1, hu2⟩ => ?_
    dsimp only; rw [sum_psi_eq_sub,
      bump.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, Real.dist_eq] using hu1.le),
      bump.zero_of_le_dist (by simpa [Real.dist_eq, abs_mul, abs_pow] using hu2.le), sub_zero]
  have hcomm : iteratedDeriv s (fun u => ∑ n ∈ Finset.Icc 1 K, psi n u) t =
      ∑ n ∈ Finset.Icc 1 K, iteratedDeriv s (psi n) t := by
    clear h1 h2 hev
    induction (Finset.Icc 1 K) using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      have hsle : (s : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := by exact_mod_cast le_top
      have hS : ContDiff ℝ s (fun u => ∑ n ∈ S, psi n u) := ContDiff.sum fun n _ => (psi_contDiff n).of_le hsle
      have h1 : (fun u => ∑ n ∈ insert a S, psi n u) = (fun u => psi a u + ∑ n ∈ S, psi n u) := by
        ext u; exact Finset.sum_insert ha
      rw [h1, iteratedDeriv_fun_add ((psi_contDiff a).of_le hsle).contDiffAt hS.contDiffAt, ih, Finset.sum_insert ha]
  rw [← hcomm, hev.iteratedDeriv_eq]; cases s <;> simp [iteratedDeriv_const]

lemma exists_psi_deriv_bound (s : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n t, |iteratedDeriv s (psi n) t| ≤ M * ((2 : ℝ) ^ n) ^ s := by
  have hcont : Continuous (iteratedDeriv s bump) :=
    (bump.contDiff (n := (⊤ : ℕ∞))).continuous_iteratedDeriv s (by exact_mod_cast le_top)
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn hcont.continuousOn
  have hbd : ∀ u : ℝ, |iteratedDeriv s bump u| ≤ max M₀ 0 := fun u => by
    by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
    · exact le_trans (by simpa [Real.norm_eq_abs] using hM₀ u hu) (le_max_left _ _)
    · have hgt : 1 < |u| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hu
        rcases hu with h | h <;> [exact lt_of_lt_of_le (by linarith) (neg_le_abs u); exact lt_of_lt_of_le h (le_abs_self u)]
      have hev : (bump : ℝ → ℝ) =ᶠ[𝓝 u] 0 :=
        Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_abs).mem_nhds hgt) fun x hx =>
          bump.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact hx.le)
      rw [hev.iteratedDeriv_eq]; simp
  refine ⟨2 * max M₀ 0, by positivity, fun n t => ?_⟩
  have hcd : ContDiff ℝ s (bump : ℝ → ℝ) := bump.contDiff (n := (s : ℕ∞))
  have hf1 : ContDiff ℝ s (fun u : ℝ => bump ((2 : ℝ) ^ (n - 1) * u)) := hcd.comp (contDiff_const.mul contDiff_id)
  have hf2 : ContDiff ℝ s (fun u : ℝ => bump ((2 : ℝ) ^ n * u)) := hcd.comp (contDiff_const.mul contDiff_id)
  have hsub : iteratedDeriv s (psi n) t =
      ((2 : ℝ) ^ (n - 1)) ^ s * iteratedDeriv s bump ((2 : ℝ) ^ (n - 1) * t) -
      ((2 : ℝ) ^ n) ^ s * iteratedDeriv s bump ((2 : ℝ) ^ n * t) := by
    change iteratedDeriv s (fun u => bump ((2 : ℝ) ^ (n - 1) * u) - bump ((2 : ℝ) ^ n * u)) t = _
    rw [iteratedDeriv_fun_sub hf1.contDiffAt hf2.contDiffAt,
      iteratedDeriv_comp_const_mul hcd ((2 : ℝ) ^ (n - 1)),
      iteratedDeriv_comp_const_mul hcd ((2 : ℝ) ^ n)]
  rw [hsub]
  have hp1 : ((2 : ℝ) ^ (n - 1)) ^ s ≤ ((2 : ℝ) ^ n) ^ s :=
    pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.sub_le n 1)) s
  have htri : |((2 : ℝ) ^ (n - 1)) ^ s * iteratedDeriv s bump ((2 : ℝ) ^ (n - 1) * t) -
      ((2 : ℝ) ^ n) ^ s * iteratedDeriv s bump ((2 : ℝ) ^ n * t)| ≤
      ((2 : ℝ) ^ (n - 1)) ^ s * |iteratedDeriv s bump ((2 : ℝ) ^ (n - 1) * t)| +
      ((2 : ℝ) ^ n) ^ s * |iteratedDeriv s bump ((2 : ℝ) ^ n * t)| := by
    have hnn1 : 0 ≤ ((2 : ℝ) ^ (n - 1)) ^ s := by positivity
    have hnn2 : 0 ≤ ((2 : ℝ) ^ n) ^ s := by positivity
    calc _ ≤ |((2 : ℝ) ^ (n - 1)) ^ s * iteratedDeriv s bump ((2 : ℝ) ^ (n - 1) * t)| +
          |((2 : ℝ) ^ n) ^ s * iteratedDeriv s bump ((2 : ℝ) ^ n * t)| := abs_sub _ _
      _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg hnn1, abs_of_nonneg hnn2]
  calc _ ≤ _ := htri
    _ ≤ ((2 : ℝ) ^ n) ^ s * max M₀ 0 + ((2 : ℝ) ^ n) ^ s * max M₀ 0 :=
        add_le_add (mul_le_mul hp1 (hbd _) (abs_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_left (hbd _) (by positivity))
    _ = (2 * max M₀ 0) * ((2 : ℝ) ^ n) ^ s := by ring

end BumpPartition

section LagrangeBounds

def node (n r : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ n * ((r + 1 : ℝ) / (n + 1 : ℝ))
lemma node_pos (n r : ℕ) : 0 < node n r := by unfold node; positivity
lemma node_le {n r : ℕ} (hr : r ≤ n) : node n r ≤ (2 : ℝ)⁻¹ ^ n := by
  unfold node
  simpa using mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 (by exact_mod_cast Nat.succ_le_succ hr))
    (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ n)

lemma node_injOn (n : ℕ) : Set.InjOn (node n) (Finset.range (n + 1)) := fun a _ b _ hab => by
  unfold node at hab
  have h3 : (n + 1 : ℝ) ≠ 0 := by positivity
  have h1 := mul_left_cancel₀ (by positivity : ((2 : ℝ)⁻¹ ^ n) ≠ 0) hab
  rw [div_eq_div_iff h3 h3] at h1
  exact_mod_cast add_right_cancel (mul_right_cancel₀ h3 h1)

def lagPoly (n r : ℕ) : ℝ[X] := Lagrange.basis (Finset.range (n + 1)) (node n) r

lemma sum_lagPoly_pow {n j : ℕ} (hj : j ≤ n) :
    ∑ r ∈ Finset.range (n + 1), C (node n r ^ j) * lagPoly n r = X ^ j := by
  have hdeg : (X ^ j : ℝ[X]).degree < (Finset.range (n + 1)).card := by
    rw [Finset.card_range, degree_X_pow]; exact_mod_cast Nat.lt_succ_of_le hj
  have h := Lagrange.eq_interpolate (node_injOn n) hdeg
  rw [Lagrange.interpolate_apply] at h; conv_rhs => rw [h]
  exact Finset.sum_congr rfl fun r _ => by simp [lagPoly]

private lemma derivative_iter_sum {ι : Type*} (T : Finset ι) (g : ι → ℝ[X]) (m : ℕ) :
    derivative^[m] (∑ j ∈ T, g j) = ∑ j ∈ T, derivative^[m] (g j) := by
  induction m with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply', ih, map_sum]

private lemma derivative_iter_C_mul (a : ℝ) (P : ℝ[X]) (m : ℕ) :
    derivative^[m] (C a * P) = C a * derivative^[m] P := by
  induction m with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply', ih, derivative_C_mul]

private lemma derivative_prod_linear {ι : Type*} [DecidableEq ι] (S : Finset ι) (c : ι → ℝ) :
    derivative (∏ j ∈ S, (X - C (c j))) = ∑ j ∈ S, ∏ i ∈ S.erase j, (X - C (c i)) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero,
      one_mul, ih, Finset.mul_sum, Finset.sum_insert ha, Finset.erase_insert ha]
    congr 1; refine Finset.sum_congr rfl fun j hj => ?_
    have hne : a ≠ j := fun h => by subst h; exact ha hj
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha])]

lemma eval_iterated_deriv_prod_le {ι : Type*} [DecidableEq ι] (S : Finset ι) (c : ι → ℝ)
    {R t : ℝ} (hR : 0 ≤ R) (ht : ∀ j ∈ S, |t - c j| ≤ R) :
    ∀ m : ℕ, |((derivative^[m] (∏ j ∈ S, (X - C (c j)))).eval t)| ≤
      if m ≤ S.card then (S.card : ℝ) ^ m * R ^ (S.card - m) else 0 := fun m => by
  induction m generalizing S with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Nat.zero_le, ↓reduceIte, pow_zero, one_mul,
      Nat.sub_zero, eval_prod, eval_sub, eval_X, eval_C, Finset.abs_prod]
    calc ∏ j ∈ S, |t - c j| ≤ ∏ _j ∈ S, R := Finset.prod_le_prod (fun _ _ => abs_nonneg _) ht
      _ = R ^ S.card := by simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, derivative_prod_linear, derivative_iter_sum, eval_finsetSum]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    split_ifs with hm
    · calc
        ∑ j ∈ S, |(derivative^[m] (∏ i ∈ S.erase j, (X - C (c i)))).eval t|
          ≤ ∑ _j ∈ S, (S.card : ℝ) ^ m * R ^ (S.card - (m + 1)) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hih := ih (S.erase j) (fun i hi => ht i (Finset.mem_of_mem_erase hi))
            rw [Finset.card_erase_of_mem hj, if_pos (by omega), show S.card - 1 - m = S.card - (m + 1) by omega] at hih
            exact le_trans hih (mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.sub_le S.card 1) m) (by positivity))
        _ = (S.card : ℝ) ^ (m + 1) * R ^ (S.card - (m + 1)) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    · refine le_trans (Finset.sum_le_sum fun j hj => ?_) (by rw [Finset.sum_const_zero])
      have hpos : 0 < S.card := Finset.card_pos.2 ⟨j, hj⟩
      have hih := ih (S.erase j) (fun i hi => ht i (Finset.mem_of_mem_erase hi))
      rwa [Finset.card_erase_of_mem hj, if_neg (by omega)] at hih

lemma prod_abs_sub_nat_eq (n r : ℕ) (hr : r ≤ n) :
    ∏ j ∈ (Finset.range (n + 1)).erase r, |(r : ℝ) - j| =
      (r.factorial : ℝ) * ((n - r).factorial : ℝ) := by
  have hsplit : (Finset.range (n + 1)).erase r = Finset.range r ∪ Finset.Ioc r n := by
    ext j; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.range r) (Finset.Ioc r n) :=
    Finset.disjoint_left.2 fun j hj1 hj2 => by simp only [Finset.mem_range, Finset.mem_Ioc] at hj1 hj2; omega
  rw [hsplit, Finset.prod_union hdisj]
  have h1 : ∏ j ∈ Finset.range r, |(r : ℝ) - j| = (r.factorial : ℝ) := by
    have : ∏ j ∈ Finset.range r, |(r : ℝ) - j| = ∏ j ∈ Finset.range r, ((r - j : ℕ) : ℝ) :=
      Finset.prod_congr rfl fun j hj => by
        have hlt := Finset.mem_range.1 hj
        rw [abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast hlt.le)), Nat.cast_sub hlt.le]
    rw [this, ← Nat.cast_prod]; congr 1
    clear hr hsplit hdisj this n
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.prod_range_succ', Nat.sub_zero, Nat.factorial_succ, mul_comm]
      exact congrArg _ ((Finset.prod_congr rfl fun j _ => by omega).trans ih)
  have h2 : ∏ j ∈ Finset.Ioc r n, |(r : ℝ) - j| = ((n - r).factorial : ℝ) := by
    have hbij : ∏ j ∈ Finset.Ioc r n, |(r : ℝ) - j| = ∏ k ∈ Finset.range (n - r), ((k + 1 : ℕ) : ℝ) :=
      Finset.prod_bij (fun j _ => j - r - 1)
        (fun j hj => by simp only [Finset.mem_Ioc, Finset.mem_range] at hj ⊢; omega)
        (fun a ha b hb hab => by simp only [Finset.mem_Ioc] at ha hb; omega)
        (fun k hk => ⟨r + k + 1, by simp only [Finset.mem_range, Finset.mem_Ioc] at hk ⊢; omega, by omega⟩)
        (fun j hj => by
          simp only [Finset.mem_Ioc] at hj
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast hj.1.le)),
            show (j - r - 1 + 1 : ℕ) = j - r by omega, Nat.cast_sub hj.1.le])
    rw [hbij, ← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]
  rw [h1, h2]

lemma eval_iteratedDeriv_lagPoly_le {n r m : ℕ} (hr : r ≤ n) {t : ℝ}
    (ht : |t| ≤ 2 * (2 : ℝ)⁻¹ ^ n) :
    |(derivative^[m] (lagPoly n r)).eval t| ≤ 3 * (n : ℝ) ^ m * (18 : ℝ) ^ n * ((2 : ℝ) ^ n) ^ m := by
  have hcard : ((Finset.range (n + 1)).erase r).card = n := by
    rw [Finset.card_erase_of_mem (Finset.mem_range.2 (Nat.lt_succ_of_le hr)), Finset.card_range]; omega
  have hlag : lagPoly n r =
      C (∏ j ∈ (Finset.range (n + 1)).erase r, (node n r - node n j))⁻¹ *
        ∏ j ∈ (Finset.range (n + 1)).erase r, (X - C (node n j)) := by
    unfold lagPoly Lagrange.basis Lagrange.basisDivisor
    rw [Finset.prod_mul_distrib, ← map_prod, ← Finset.prod_inv_distrib, mul_comm]
  rw [hlag, derivative_iter_C_mul, eval_mul, eval_C, abs_mul, abs_inv, Finset.abs_prod]
  have hden : ∏ j ∈ (Finset.range (n + 1)).erase r, |node n r - node n j| =
      ((2 : ℝ)⁻¹ ^ n / (n + 1 : ℝ)) ^ n * ((r.factorial : ℝ) * ((n - r).factorial : ℝ)) := by
    have hfac : ∀ j ∈ (Finset.range (n + 1)).erase r,
        |node n r - node n j| = ((2 : ℝ)⁻¹ ^ n / (n + 1 : ℝ)) * |(r : ℝ) - j| := fun j _ => by
      unfold node
      have heq : (2 : ℝ)⁻¹ ^ n * ((r + 1 : ℝ) / (n + 1 : ℝ)) -
          (2 : ℝ)⁻¹ ^ n * ((j + 1 : ℝ) / (n + 1 : ℝ)) = ((2 : ℝ)⁻¹ ^ n / (n + 1 : ℝ)) * ((r : ℝ) - j) := by ring
      rw [heq, abs_mul, abs_of_pos (by positivity)]
    rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const, hcard, prod_abs_sub_nat_eq n r hr]
  have hnum_bd := eval_iterated_deriv_prod_le ((Finset.range (n + 1)).erase r) (node n)
    (R := 3 * (2 : ℝ)⁻¹ ^ n) (t := t) (by positivity) (fun j hj => by
      have hjle : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_of_mem_erase hj))
      have h1 : |t - node n j| ≤ |t| + node n j := by
        simpa [abs_of_pos (node_pos n j)] using abs_sub t (node n j)
      linarith [node_le hjle]) m
  rw [hcard] at hnum_bd
  by_cases hm : m ≤ n
  · rw [if_pos hm] at hnum_bd; rw [hden]
    have hchoose : (Nat.choose n r : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.choose_le_two_pow n r
    have hpow_fac : ((n + 1 : ℝ) ^ (n + 1)) / ((n + 1).factorial : ℝ) ≤ (3 : ℝ) ^ (n + 1) := by
      have h1 := Real.pow_div_factorial_le_exp (n + 1 : ℝ) (by positivity) (n + 1)
      have h2 : Real.exp (n + 1 : ℝ) = (Real.exp 1) ^ (n + 1) := by rw [← Real.exp_nat_mul]; simp
      exact le_trans h1 (h2 ▸ pow_le_pow_left₀ (by positivity) (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))) (n + 1))
    have hcomb : ((n + 1 : ℝ) ^ n) / ((r.factorial : ℝ) * ((n - r).factorial : ℝ)) ≤ 3 * (6 : ℝ) ^ n := by
      have hch_eq : (Nat.choose n r : ℝ) * ((r.factorial : ℝ) * ((n - r).factorial : ℝ)) = (n.factorial : ℝ) := by
        rw [← mul_assoc]; exact_mod_cast Nat.choose_mul_factorial_mul_factorial hr
      have hn1 : ((n + 1 : ℝ) ^ n) / (n.factorial : ℝ) = ((n + 1 : ℝ) ^ (n + 1)) / ((n + 1).factorial : ℝ) := by
        rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        field_simp [Nat.factorial_ne_zero]
      have hsplit : ((n + 1 : ℝ) ^ n) / ((r.factorial : ℝ) * ((n - r).factorial : ℝ)) =
          ((n + 1 : ℝ) ^ n / (n.factorial : ℝ)) * (Nat.choose n r : ℝ) := by
        rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity), ← hch_eq]; ring
      calc _ = _ := hsplit
        _ ≤ (3 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n := by rw [hn1]; exact mul_le_mul hpow_fac hchoose (by positivity) (by positivity)
        _ = 3 * (6 : ℝ) ^ n := by rw [pow_succ', mul_assoc, ← mul_pow]; norm_num
    have h2pow : (((2 : ℝ)⁻¹ ^ n) ^ n)⁻¹ * ((2 : ℝ)⁻¹ ^ n) ^ (n - m) = ((2 : ℝ) ^ n) ^ m := by
      rw [inv_pow, inv_pow, inv_inv, inv_pow, ← pow_mul, ← pow_mul, ← div_eq_mul_inv,
        div_eq_iff (by positivity), ← pow_mul, ← pow_add, ← Nat.mul_add, Nat.add_sub_of_le hm]
    calc
      (((2 : ℝ)⁻¹ ^ n / (n + 1 : ℝ)) ^ n * ((r.factorial : ℝ) * ((n - r).factorial : ℝ)))⁻¹ *
          |(derivative^[m] (∏ j ∈ (Finset.range (n + 1)).erase r, (X - C (node n j)))).eval t|
        ≤ (((2 : ℝ)⁻¹ ^ n / (n + 1 : ℝ)) ^ n * ((r.factorial : ℝ) * ((n - r).factorial : ℝ)))⁻¹ *
            ((n : ℝ) ^ m * (3 * (2 : ℝ)⁻¹ ^ n) ^ (n - m)) := mul_le_mul_of_nonneg_left hnum_bd (by positivity)
      _ = (n : ℝ) ^ m * (3 : ℝ) ^ (n - m) * ((((2 : ℝ)⁻¹ ^ n) ^ n)⁻¹ * ((2 : ℝ)⁻¹ ^ n) ^ (n - m)) *
            (((n + 1 : ℝ) ^ n) / ((r.factorial : ℝ) * ((n - r).factorial : ℝ))) := by
          rw [div_pow, mul_pow]; field_simp [Nat.factorial_ne_zero]
      _ = (n : ℝ) ^ m * (3 : ℝ) ^ (n - m) * ((2 : ℝ) ^ n) ^ m *
            (((n + 1 : ℝ) ^ n) / ((r.factorial : ℝ) * ((n - r).factorial : ℝ))) := by rw [h2pow]
      _ ≤ (n : ℝ) ^ m * (3 : ℝ) ^ n * ((2 : ℝ) ^ n) ^ m * (3 * (6 : ℝ) ^ n) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (by norm_num) (Nat.sub_le n m)) (by positivity)) (by positivity))
            hcomb (by positivity) (by positivity)
      _ = 3 * (n : ℝ) ^ m * (18 : ℝ) ^ n * ((2 : ℝ) ^ n) ^ m := by
          have h18 : (3 : ℝ) ^ n * (6 : ℝ) ^ n = (18 : ℝ) ^ n := by rw [← mul_pow]; norm_num
          calc (n : ℝ) ^ m * (3 : ℝ) ^ n * ((2 : ℝ) ^ n) ^ m * (3 * (6 : ℝ) ^ n)
              = 3 * (n : ℝ) ^ m * ((3 : ℝ) ^ n * (6 : ℝ) ^ n) * ((2 : ℝ) ^ n) ^ m := by ring
            _ = _ := by rw [h18]
  · rw [if_neg hm] at hnum_bd; rw [le_antisymm hnum_bd (abs_nonneg _), mul_zero]; positivity

end LagrangeBounds

section TVSDeriv

universe u
variable {V : Type u} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]

open OMA.S_mo_379467

lemma ev_nhdsWithin_zero {P : ℝ → Prop} :
    (∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ, P t) ↔ ∃ δ > 0, ∀ t, |t| < δ → t ≠ 0 → P t := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  simp only [Real.dist_eq, sub_zero, Set.mem_compl_iff, Set.mem_singleton_iff]

lemma seminorm_sum_le {ι : Type*} (p : Seminorm ℝ V) (S : Finset ι) (g : ι → V) :
    p (∑ i ∈ S, g i) ≤ ∑ i ∈ S, p (g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have := map_add_le_add p (g a) (∑ i ∈ S, g i)
    linarith

lemma hasDerivAtTVS_congr {f g : ℝ → V} {v : V} {t : ℝ} (hfg : f =ᶠ[𝓝 t] g)
    (hf : HasDerivAtTVS f v t) : HasDerivAtTVS g v t := by
  have ht : f t = g t := hfg.eq_of_nhds
  refine hf.congr' ?_
  have h0 : Tendsto (fun h : ℝ => t + h) (𝓝 0) (𝓝 (t + 0)) :=
    (continuous_const.add continuous_id).continuousAt.tendsto
  have hadd : Tendsto (fun h : ℝ => t + h) (nhdsWithin 0 {0}ᶜ) (𝓝 t) := by
    simpa using h0.mono_left nhdsWithin_le_nhds
  exact (hadd.eventually hfg).mono fun h hh => by simp [hh, ht]

lemma hasDerivAtTVS_add {f g : ℝ → V} {v w : V} {t : ℝ}
    (hf : HasDerivAtTVS f v t) (hg : HasDerivAtTVS g w t) :
    HasDerivAtTVS (fun x => f x + g x) (v + w) t :=
  (hf.add hg).congr fun _ => by simp only [← smul_add]; congr 1; abel

lemma hasDerivAtTVS_sub {f g : ℝ → V} {v w : V} {t : ℝ}
    (hf : HasDerivAtTVS f v t) (hg : HasDerivAtTVS g w t) :
    HasDerivAtTVS (fun x => f x - g x) (v - w) t :=
  (hf.sub hg).congr fun _ => by simp only [← smul_sub]; congr 1; abel

lemma hasDerivAtTVS_sum {ι : Type*} (S : Finset ι) {f : ι → ℝ → V} {d : ι → V} {t : ℝ}
    (h : ∀ i ∈ S, HasDerivAtTVS (f i) (d i) t) :
    HasDerivAtTVS (fun x => ∑ i ∈ S, f i x) (∑ i ∈ S, d i) t := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [HasDerivAtTVS, tendsto_const_nhds]
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact hasDerivAtTVS_add (h a (Finset.mem_insert_self a S)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma hasDerivAtTVS_smul_const {a : ℝ → ℝ} {a' t : ℝ} (ha : HasDerivAt a a' t) (w : V) :
    HasDerivAtTVS (fun x => a x • w) (a' • w) t := by
  have h0 : Tendsto (fun h : ℝ => t + h) (𝓝 0) (𝓝 (t + 0)) :=
    (continuous_const.add continuous_id).continuousAt.tendsto
  have hadd : Tendsto (fun h : ℝ => t + h) (nhdsWithin 0 {0}ᶜ) (nhdsWithin t {t}ᶜ) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using h0.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun h hh => by simpa [Set.mem_compl_iff] using hh)
  have h1 : Tendsto (fun h : ℝ => h⁻¹ * (a (t + h) - a t)) (nhdsWithin 0 {0}ᶜ) (𝓝 a') :=
    ((hasDerivAt_iff_tendsto_slope.1 ha).comp hadd).congr fun _ => by simp [slope_def_field, div_eq_inv_mul]
  exact (h1.smul tendsto_const_nhds).congr fun _ => by rw [← sub_smul, smul_smul]

/-- Mean value theorem in a locally convex space for `F 0 = 0`, `F → 0`, `F' = G → 0`. -/
lemma hasDerivAtTVS_zero_of_tendsto_deriv [LocallyConvexSpace ℝ V]
    {F G : ℝ → V} {δ : ℝ} (hδ : 0 < δ) (hF0 : F 0 = 0)
    (hFlim : Tendsto F (nhdsWithin 0 {0}ᶜ) (𝓝 0))
    (hFG : ∀ t, t ≠ 0 → |t| < δ → HasDerivAtTVS F (G t) t)
    (hGlim : Tendsto G (nhdsWithin 0 {0}ᶜ) (𝓝 0)) : HasDerivAtTVS F 0 0 := by
  have hws := with_gaugeSeminormFamily (𝕜 := ℝ) (E := V)
  rw [HasDerivAtTVS, hws.tendsto_nhds]
  intro i ε hε
  let p := gaugeSeminormFamily ℝ V i
  have hp_cont : Continuous p := hws.continuous_seminorm i
  obtain ⟨δ₁, hδ₁, hGbd⟩ := ev_nhdsWithin_zero.1 ((hws.tendsto_nhds G 0).1 hGlim i (ε / 4) (by linarith))
  refine ev_nhdsWithin_zero.2 ⟨min δ δ₁, lt_min hδ hδ₁, fun h hh hhne => ?_⟩
  have hmvt_seg : ∀ a b : ℝ, a ≤ b → (∀ s ∈ Set.Icc a b, s ≠ 0 ∧ |s| < min δ δ₁) →
      p (F b - F a) ≤ (ε / 2) * (b - a) := fun a b hab hseg => by
    let S : Set ℝ := {t ∈ Set.Icc a b | ∀ x ∈ Set.Icc a t, p (F x - F a) ≤ (ε / 2) * (x - a)}
    have haS : a ∈ S := ⟨⟨le_rfl, hab⟩, fun x hx => by
      have : x = a := le_antisymm hx.2 hx.1; subst this; simp⟩
    have hBdd : BddAbove S := ⟨b, fun _ ht => ht.1.2⟩
    set c := sSup S
    have hc_ge : a ≤ c := le_csSup hBdd haS
    have hc_le : c ≤ b := csSup_le ⟨a, haS⟩ fun _ ht => ht.1.2
    have hstep : ∀ s ∈ Set.Icc a b, ∃ r > 0, ∀ y, |y - s| < r → y ≠ s →
        p (F y - F s) ≤ (ε / 2) * |y - s| := fun s hs => by
      have hGlt : p (G s) < ε / 4 := by
        simpa [sub_zero] using hGbd s (lt_of_lt_of_le (hseg s hs).2 (min_le_right _ _)) (hseg s hs).1
      have hds := (hws.tendsto_nhds _ _).1 (hFG s (hseg s hs).1 (lt_of_lt_of_le (hseg s hs).2 (min_le_left _ _))) i (ε / 4) (by linarith)
      obtain ⟨r, hr, hrb⟩ := ev_nhdsWithin_zero.1 hds
      refine ⟨r, hr, fun y hy hne => ?_⟩
      have hsub_ne : y - s ≠ 0 := sub_ne_zero.2 hne
      have h1 := hrb (y - s) hy hsub_ne
      rw [add_sub_cancel] at h1
      have htri : p ((y - s)⁻¹ • (F y - F s)) ≤ p ((y - s)⁻¹ • (F y - F s) - G s) + p (G s) := by
        simpa [sub_add_cancel] using map_add_le_add p ((y - s)⁻¹ • (F y - F s) - G s) (G s)
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_inv] at htri
      have h2 : |y - s|⁻¹ * p (F y - F s) ≤ ε / 2 := by linarith
      have h3 := mul_le_mul_of_nonneg_left h2 (abs_nonneg (y - s))
      rwa [← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.2 hsub_ne), one_mul, mul_comm] at h3
    have hcS : c ∈ S := by
      refine ⟨⟨hc_ge, hc_le⟩, fun x hx => ?_⟩
      by_cases hlt : x < c
      · obtain ⟨t, htS, hxt⟩ := (lt_csSup_iff hBdd ⟨a, haS⟩).1 hlt
        exact htS.2 x ⟨hx.1, hxt.le⟩
      · have hxc : x = c := le_antisymm hx.2 (not_lt.1 hlt)
        subst hxc
        rcases eq_or_lt_of_le hc_ge with hca | hac
        · rw [← hca]; simp
        · refine le_of_forall_pos_le_add fun η hη => ?_
          obtain ⟨r, hr, hrc⟩ := hstep c ⟨hc_ge, hc_le⟩
          set y₀ := max a (c - min r (η / (ε / 2)))
          have hy₀_lt : y₀ < c := max_lt hac (by have : 0 < min r (η / (ε / 2)) := lt_min hr (by positivity); linarith)
          obtain ⟨t, htS, hyt⟩ := (lt_csSup_iff hBdd ⟨a, haS⟩).1 hy₀_lt
          have htc : t ≤ c := le_csSup hBdd htS
          rcases eq_or_lt_of_le htc with htc_eq | htc_lt
          · rw [← htc_eq]; linarith [htS.2 t ⟨htS.1.1, le_rfl⟩]
          · have hdist : |t - c| < r := by
              rw [abs_of_neg (sub_neg.2 htc_lt), neg_sub]
              have : c - min r (η / (ε / 2)) < t := lt_of_le_of_lt (le_max_right _ _) hyt
              have := min_le_left r (η / (ε / 2))
              linarith
            have hstep_t := hrc t hdist htc_lt.ne
            rw [← map_neg_eq_map p, neg_sub] at hstep_t
            have htri : p (F c - F a) ≤ p (F c - F t) + p (F t - F a) := by
              simpa [sub_add_sub_cancel] using map_add_le_add p (F c - F t) (F t - F a)
            have ht_bd := htS.2 t ⟨htS.1.1, le_rfl⟩
            rw [abs_of_neg (sub_neg.2 htc_lt), neg_sub] at hstep_t
            linarith
    have hcb : c = b := by
      by_contra hne
      have hcb_lt : c < b := lt_of_le_of_ne hc_le hne
      obtain ⟨r, hr, hrc⟩ := hstep c ⟨hc_ge, hc_le⟩
      set d := min b (c + r / 2)
      have hcd : c < d := lt_min hcb_lt (by linarith)
      have hdS : d ∈ S := by
        refine ⟨⟨le_trans hc_ge hcd.le, min_le_left _ _⟩, fun x hx => ?_⟩
        by_cases hxc : x ≤ c
        · exact hcS.2 x ⟨hx.1, hxc⟩
        · have hcx : c < x := not_le.1 hxc
          have hdist : |x - c| < r := by
            rw [abs_of_pos (sub_pos.2 hcx)]
            have : x ≤ c + r / 2 := le_trans hx.2 (min_le_right _ _)
            linarith
          have hstep_x := hrc x hdist hcx.ne'
          rw [abs_of_pos (sub_pos.2 hcx)] at hstep_x
          have htri : p (F x - F a) ≤ p (F x - F c) + p (F c - F a) := by
            simpa [sub_add_sub_cancel] using map_add_le_add p (F x - F c) (F c - F a)
          linarith [hcS.2 c ⟨hc_ge, le_rfl⟩]
      linarith [le_csSup hBdd hdS]
    exact hcb ▸ hcS.2 b ⟨hab, hcb.symm.le⟩
  have hbound : p (F h) ≤ (ε / 2) * |h| := by
    have hid : ∀ S : Set ℝ, Tendsto (fun a : ℝ => a) (nhdsWithin 0 S) (𝓝 0) := fun S =>
      continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rcases lt_or_gt_of_ne hhne with hneg | hpos
    · have hF0' : Tendsto F (nhdsWithin 0 (Set.Iio 0)) (𝓝 0) :=
        hFlim.mono_left (nhdsWithin_mono 0 fun _ hx => ne_of_lt hx)
      have hlim1 : Tendsto (fun a => p (F h - F a)) (nhdsWithin 0 (Set.Iio 0)) (𝓝 (p (F h))) := by
        have hcomp := hp_cont.continuousAt.tendsto.comp (tendsto_const_nhds (x := F h) |>.sub hF0')
        simpa [Function.comp_def, sub_zero] using hcomp
      have hlim2 : Tendsto (fun a : ℝ => (ε / 2) * (a - h)) (nhdsWithin 0 (Set.Iio 0)) (𝓝 ((ε / 2) * |h|)) := by
        rw [abs_of_neg hneg]; simpa using tendsto_const_nhds.mul ((hid _).sub tendsto_const_nhds)
      refine le_of_tendsto_of_tendsto hlim1 hlim2 ?_
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds hneg), self_mem_nhdsWithin] with a ha1 ha2
      have hseg : ∀ s ∈ Set.Icc h a, s ≠ 0 ∧ |s| < min δ δ₁ := fun s hs =>
        ⟨by linarith [hs.2, show a < 0 from ha2], by
          rw [abs_of_neg (by linarith [hs.2, show a < 0 from ha2])]; linarith [hs.1, abs_of_neg hneg]⟩
      have h1 := hmvt_seg h a ha1.le hseg
      rwa [← map_neg_eq_map p, neg_sub] at h1
    · have hF0' : Tendsto F (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
        hFlim.mono_left (nhdsWithin_mono 0 fun _ hx => ne_of_gt hx)
      have hlim1 : Tendsto (fun a => p (F h - F a)) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (p (F h))) := by
        have hcomp := hp_cont.continuousAt.tendsto.comp (tendsto_const_nhds (x := F h) |>.sub hF0')
        simpa [Function.comp_def, sub_zero] using hcomp
      have hlim2 : Tendsto (fun a : ℝ => (ε / 2) * (h - a)) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 ((ε / 2) * |h|)) := by
        rw [abs_of_pos hpos]; simpa using tendsto_const_nhds.mul (tendsto_const_nhds.sub (hid _))
      refine le_of_tendsto_of_tendsto hlim1 hlim2 ?_
      filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds hpos)] with a ha1 ha2
      exact hmvt_seg a h ha2.le fun s hs =>
        ⟨by linarith [hs.1, show 0 < a from ha1], by
          rw [abs_of_pos (by linarith [hs.1, show 0 < a from ha1])]; linarith [hs.2, abs_of_pos hpos]⟩
  simp only [zero_add, hF0, sub_zero, map_smul_eq_mul, Real.norm_eq_abs, abs_inv]
  calc |h|⁻¹ * p (F h) ≤ |h|⁻¹ * ((ε / 2) * |h|) := mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = ε / 2 := by field_simp [abs_ne_zero.2 hhne]
    _ < ε := half_lt_self hε

end TVSDeriv

section MainProof

universe u
variable {V : Type u} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V]

open OMA.S_mo_379467

def qDeriv (f : ℝ → V) (m n : ℕ) (t : ℝ) : V :=
  ∑ r ∈ Finset.range (n + 1), (derivative^[m] (lagPoly n r)).eval t • f (node n r)

def pDeriv (v : ℕ → V) (m N : ℕ) (t : ℝ) : V :=
  ∑ j ∈ Finset.range (N + 1), (derivative^[m] (C ((j.factorial : ℝ)⁻¹) * X ^ j)).eval t • v j

lemma pDeriv_eval_zero (v : ℕ → V) {m N : ℕ} (hm : m ≤ N) : pDeriv v m N 0 = v m := by
  unfold pDeriv
  have hcoeff : ∀ j : ℕ, (derivative^[m] (C ((j.factorial : ℝ)⁻¹) * X ^ j)).eval 0 =
      if m = j then 1 else 0 := fun j => by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative, zero_add,
      Nat.descFactorial_self, Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · subst h; rw [nsmul_eq_mul]; exact mul_inv_cancel₀ (by positivity)
    · rw [nsmul_zero]
  rw [Finset.sum_eq_single m (fun j _ hne => by rw [hcoeff j, if_neg (Ne.symm hne), zero_smul])
    (fun hnot => absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hm)) hnot), hcoeff m, if_pos rfl, one_smul]

lemma pDeriv_hasDerivAt (v : ℕ → V) (m N : ℕ) (t : ℝ) :
    HasDerivAtTVS (pDeriv v m N) (pDeriv v (m + 1) N t) t :=
  hasDerivAtTVS_sum (Finset.range (N + 1)) fun j _ => by
    have hd := (derivative^[m] (C ((j.factorial : ℝ)⁻¹) * X ^ j)).hasDerivAt t
    rw [← Function.iterate_succ_apply' derivative m] at hd
    exact hasDerivAtTVS_smul_const hd (v j)

lemma qDeriv_sub_pDeriv (v : ℕ → V) (f : ℝ → V) {m N n : ℕ} (hNn : N ≤ n) (t : ℝ) :
    qDeriv f m n t - pDeriv v m N t =
      ∑ r ∈ Finset.range (n + 1), (derivative^[m] (lagPoly n r)).eval t •
        (f (node n r) - ∑ j ∈ Finset.range (N + 1), (node n r ^ j / (j.factorial : ℝ)) • v j) := by
  have hrepro : ∀ j ∈ Finset.range (N + 1),
      ∑ r ∈ Finset.range (n + 1),
        (derivative^[m] (lagPoly n r)).eval t * (node n r ^ j / (j.factorial : ℝ)) =
      (derivative^[m] (C ((j.factorial : ℝ)⁻¹) * X ^ j)).eval t := fun j hj => by
    have hjle : j ≤ n := le_trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) hNn
    have hpoly : C ((j.factorial : ℝ)⁻¹) * X ^ j =
        ∑ r ∈ Finset.range (n + 1), C (node n r ^ j / (j.factorial : ℝ)) * lagPoly n r := by
      rw [← sum_lagPoly_pow hjle, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by rw [← mul_assoc, ← map_mul, div_eq_inv_mul]
    rw [hpoly, derivative_iter_sum, eval_finsetSum]
    exact Finset.sum_congr rfl fun _ _ => by rw [derivative_iter_C_mul, eval_mul, eval_C, mul_comm]
  simp only [qDeriv, pDeriv, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]
  congr 1; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j hj => by rw [← Finset.sum_smul, hrepro j hj]

def smoothD (v : ℕ → V) (f : ℝ → V) (k : ℕ) (t : ℝ) : V :=
  if t = 0 then v k
  else ∑ n ∈ Finset.Icc 1 (Nat.ceil |t|⁻¹ + 2),
    ∑ s ∈ Finset.range (k + 1), (Nat.choose k s : ℝ) •
      (iteratedDeriv s (psi n) t • qDeriv f (k - s) n t)

omit [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V] in
lemma smoothD_eq_sum {v : ℕ → V} {f : ℝ → V} {k K : ℕ} {t : ℝ}
    (ht : t ≠ 0) (hK : 1 < (2 : ℝ) ^ K * |t|) :
    smoothD v f k t = ∑ n ∈ Finset.Icc 1 K,
      ∑ s ∈ Finset.range (k + 1), (Nat.choose k s : ℝ) •
        (iteratedDeriv s (psi n) t • qDeriv f (k - s) n t) := by
  rw [smoothD, if_neg ht]
  set M := Nat.ceil |t|⁻¹ + 2
  have hM : 1 < (2 : ℝ) ^ M * |t| := by
    have hgt : |t|⁻¹ < (M : ℝ) := by
      have := Nat.le_ceil |t|⁻¹; change |t|⁻¹ < ((Nat.ceil |t|⁻¹ + 2 : ℕ) : ℝ); push_cast; linarith
    have h1 : |t|⁻¹ < (2 : ℝ) ^ M := lt_of_lt_of_le hgt (by exact_mod_cast (Nat.lt_two_pow_self (n := M)).le)
    calc (1 : ℝ) = |t|⁻¹ * |t| := (inv_mul_cancel₀ (abs_pos.2 ht).ne').symm
      _ < (2 : ℝ) ^ M * |t| := mul_lt_mul_of_pos_right h1 (abs_pos.2 ht)
  have hsub : ∀ A B : ℕ, 1 < (2 : ℝ) ^ A * |t| → A ≤ B →
      ∑ n ∈ Finset.Icc 1 B, ∑ s ∈ Finset.range (k + 1), (Nat.choose k s : ℝ) •
        (iteratedDeriv s (psi n) t • qDeriv f (k - s) n t) =
      ∑ n ∈ Finset.Icc 1 A, ∑ s ∈ Finset.range (k + 1), (Nat.choose k s : ℝ) •
        (iteratedDeriv s (psi n) t • qDeriv f (k - s) n t) := fun A B hA hAB => by
    symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right hAB) fun n hn hnot => ?_
    simp only [Finset.mem_Icc, not_and_or, not_le] at hn hnot
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [iteratedDeriv_psi_eq_zero_of_gt (lt_of_lt_of_le hA
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (abs_nonneg t))),
      zero_smul, smul_zero]
  rw [← hsub M (max M K) hM (le_max_left _ _), hsub K (max M K) hK (le_max_right _ _)]

lemma smoothD_hasDerivAt_ne_zero (v : ℕ → V) (f : ℝ → V) (k : ℕ) {t₀ : ℝ} (ht₀ : t₀ ≠ 0) :
    HasDerivAtTVS (smoothD v f k) (smoothD v f (k + 1) t₀) t₀ := by
  let K := Nat.ceil (2 * |t₀|⁻¹) + 2
  have hK_open : ∀ t, |t₀| / 2 < |t| → 1 < (2 : ℝ) ^ K * |t| := fun t ht => by
    have hgt : 2 * |t₀|⁻¹ < (K : ℝ) := by
      have := Nat.le_ceil (2 * |t₀|⁻¹); change 2 * |t₀|⁻¹ < ((Nat.ceil (2 * |t₀|⁻¹) + 2 : ℕ) : ℝ); push_cast; linarith
    have h1 : 2 * |t₀|⁻¹ < (2 : ℝ) ^ K := lt_of_lt_of_le hgt (by exact_mod_cast (Nat.lt_two_pow_self (n := K)).le)
    calc (1 : ℝ) = (2 * |t₀|⁻¹) * (|t₀| / 2) := by field_simp [abs_ne_zero.2 ht₀]
      _ < (2 : ℝ) ^ K * |t| := mul_lt_mul'' h1 ht (by positivity) (half_pos (abs_pos.2 ht₀)).le
  have hev : (fun t => ∑ n ∈ Finset.Icc 1 K, ∑ s ∈ Finset.range (k + 1), (Nat.choose k s : ℝ) •
      (iteratedDeriv s (psi n) t • qDeriv f (k - s) n t)) =ᶠ[𝓝 t₀] smoothD v f k :=
    Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_abs).mem_nhds (half_lt_self (abs_pos.2 ht₀)))
      fun t ht => (smoothD_eq_sum (abs_pos.1 (lt_trans (half_pos (abs_pos.2 ht₀)) ht)) (hK_open t ht)).symm
  refine hasDerivAtTVS_congr hev ?_
  rw [smoothD_eq_sum ht₀ (hK_open t₀ (half_lt_self (abs_pos.2 ht₀)))]
  refine hasDerivAtTVS_sum (Finset.Icc 1 K) fun n _ => ?_
  have hterm : ∀ s ∈ Finset.range (k + 1),
      HasDerivAtTVS (fun t => (Nat.choose k s : ℝ) • (iteratedDeriv s (psi n) t • qDeriv f (k - s) n t))
        ((Nat.choose k s : ℝ) • (iteratedDeriv (s + 1) (psi n) t₀ • qDeriv f (k - s) n t₀ +
          iteratedDeriv s (psi n) t₀ • qDeriv f (k - s + 1) n t₀)) t₀ := fun s _ => by
    have h1 : (fun t => (Nat.choose k s : ℝ) • (iteratedDeriv s (psi n) t • qDeriv f (k - s) n t)) =
        fun t => ∑ r ∈ Finset.range (n + 1),
          ((Nat.choose k s : ℝ) * (iteratedDeriv s (psi n) t * (derivative^[k - s] (lagPoly n r)).eval t)) • f (node n r) := by
      ext t; simp only [qDeriv, Finset.smul_sum, smul_smul]
    have hrhs : (Nat.choose k s : ℝ) • (iteratedDeriv (s + 1) (psi n) t₀ • qDeriv f (k - s) n t₀ +
        iteratedDeriv s (psi n) t₀ • qDeriv f (k - s + 1) n t₀) =
        ∑ r ∈ Finset.range (n + 1),
          ((Nat.choose k s : ℝ) * (iteratedDeriv (s + 1) (psi n) t₀ * (derivative^[k - s] (lagPoly n r)).eval t₀ +
            iteratedDeriv s (psi n) t₀ * (derivative^[k - s + 1] (lagPoly n r)).eval t₀)) • f (node n r) := by
      simp only [qDeriv, Finset.smul_sum, ← Finset.sum_add_distrib, smul_smul, ← add_smul, mul_add]
    rw [h1, hrhs]
    refine hasDerivAtTVS_sum (Finset.range (n + 1)) fun r _ => ?_
    have hd_psi : HasDerivAt (iteratedDeriv s (psi n)) (iteratedDeriv (s + 1) (psi n) t₀) t₀ := by
      rw [iteratedDeriv_succ]
      exact ((psi_contDiff n).differentiable_iteratedDeriv s (by exact_mod_cast WithTop.coe_lt_top s) t₀).hasDerivAt
    have hd_poly : HasDerivAt (fun t => (derivative^[k - s] (lagPoly n r)).eval t)
        ((derivative^[k - s + 1] (lagPoly n r)).eval t₀) t₀ := by
      simpa [Function.iterate_succ_apply'] using (derivative^[k - s] (lagPoly n r)).hasDerivAt t₀
    exact hasDerivAtTVS_smul_const ((hd_psi.mul hd_poly).const_mul (Nat.choose k s : ℝ)) (f (node n r))
  have hsum_d := hasDerivAtTVS_sum (Finset.range (k + 1)) hterm
  have hpascal : ∑ s ∈ Finset.range (k + 1),
      (Nat.choose k s : ℝ) • (iteratedDeriv (s + 1) (psi n) t₀ • qDeriv f (k - s) n t₀ +
        iteratedDeriv s (psi n) t₀ • qDeriv f (k - s + 1) n t₀) =
      ∑ s ∈ Finset.range (k + 2), (Nat.choose (k + 1) s : ℝ) •
        (iteratedDeriv s (psi n) t₀ • qDeriv f (k + 1 - s) n t₀) := by
    let F : ℕ → ℕ → V := fun a b => iteratedDeriv a (psi n) t₀ • qDeriv f b n t₀
    change ∑ s ∈ Finset.range (k + 1), (Nat.choose k s : ℝ) • (F (s + 1) (k - s) + F s (k - s + 1)) =
      ∑ s ∈ Finset.range (k + 2), (Nat.choose (k + 1) s : ℝ) • F s (k + 1 - s)
    simp only [smul_add, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ (fun s => (Nat.choose k s : ℝ) • F (s + 1) (k - s)) k,
      Finset.sum_range_succ' (fun s => (Nat.choose k s : ℝ) • F s (k - s + 1)) k,
      Finset.sum_range_succ' (fun s => (Nat.choose (k + 1) s : ℝ) • F s (k + 1 - s)) (k + 1),
      Finset.sum_range_succ (fun s => (Nat.choose (k + 1) (s + 1) : ℝ) • F (s + 1) (k + 1 - (s + 1))) k]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self, Nat.cast_one]
    have hmid : ∑ s ∈ Finset.range k, (Nat.choose k s : ℝ) • F (s + 1) (k - s) +
        ∑ s ∈ Finset.range k, (Nat.choose k (s + 1) : ℝ) • F (s + 1) (k - (s + 1) + 1) =
        ∑ s ∈ Finset.range k, (Nat.choose (k + 1) (s + 1) : ℝ) • F (s + 1) (k + 1 - (s + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hslt : s < k := Finset.mem_range.1 hs
      rw [show k - (s + 1) + 1 = k - s by omega, show k + 1 - (s + 1) = k - s by omega,
        Nat.choose_succ_succ, Nat.cast_add, add_smul]
    rw [← hmid]; abel
  rwa [hpascal] at hsum_d

lemma smoothD_sub_pDeriv_tendsto_zero {v : ℕ → V} {f : ℝ → V}
    (hf : ∀ N : ℕ, Tendsto (fun t : ℝ => (t ^ N)⁻¹ •
      (f t - ∑ j ∈ Finset.range (N + 1), (t ^ j / (j.factorial : ℝ)) • v j))
      (nhdsWithin 0 {0}ᶜ) (𝓝 0))
    (k N : ℕ) (hN : k + 6 ≤ N) :
    Tendsto (fun t => smoothD v f k t - pDeriv v k N t) (nhdsWithin 0 {0}ᶜ) (𝓝 0) := by
  have hws := with_gaugeSeminormFamily (𝕜 := ℝ) (E := V)
  rw [hws.tendsto_nhds]
  intro i ε hε
  let p := gaugeSeminormFamily ℝ V i
  choose Ms hMs0 hMs using exists_psi_deriv_bound
  let C_psi : ℝ := ∑ s ∈ Finset.range (k + 1), (Nat.choose k s : ℝ) * Ms s
  have hC_psi : 0 ≤ C_psi := Finset.sum_nonneg fun s _ => mul_nonneg (Nat.cast_nonneg _) (hMs0 s)
  have hdecay : Tendsto (fun n : ℕ => ((n + 1 : ℝ) * (n : ℝ) ^ k) * ((18 : ℝ) / 64) ^ n) atTop (𝓝 0) := by
    have h1 := tendsto_pow_const_mul_const_pow_of_lt_one (k + 1) (by norm_num : (0 : ℝ) ≤ 18 / 64) (by norm_num)
    have h2 := tendsto_pow_const_mul_const_pow_of_lt_one k (by norm_num : (0 : ℝ) ≤ 18 / 64) (by norm_num)
    simpa [add_mul, pow_succ', mul_assoc] using h1.add h2
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 hdecay 1 zero_lt_one
  let B : ℝ := max 1 (∑ n ∈ Finset.range N₀, ((n + 1 : ℝ) * (n : ℝ) ^ k) * ((18 : ℝ) / 64) ^ n)
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hB_ge : ∀ n : ℕ, ((n + 1 : ℝ) * (n : ℝ) ^ k) * ((18 : ℝ) / 64) ^ n ≤ B := fun n => by
    by_cases hn : n < N₀
    · exact le_trans (Finset.single_le_sum
        (f := fun m : ℕ => ((m + 1 : ℝ) * (m : ℝ) ^ k) * ((18 : ℝ) / 64) ^ m)
        (fun m _ => by positivity) (Finset.mem_range.2 hn)) (le_max_right _ _)
    · have h1 := hN₀ n (Nat.le_of_not_lt hn)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
      exact le_trans h1.le (le_max_left _ _)
  let η : ℝ := ε / (9 * (C_psi + 1) * B)
  have hη : 0 < η := div_pos hε (mul_pos (mul_pos (by norm_num) (by linarith)) hB_pos)
  obtain ⟨δ, hδ, hδb⟩ := ev_nhdsWithin_zero.1 ((hws.tendsto_nhds _ 0).1 (hf N) i η hη)
  refine ev_nhdsWithin_zero.2 ⟨min (min (1 / 2) (δ / 2)) ((2 : ℝ)⁻¹ ^ (N + 1)),
    lt_min (lt_min (by norm_num) (half_pos hδ)) (by positivity), fun t ht htne => ?_⟩
  have ht_half : |t| < 1 / 2 := lt_of_lt_of_le ht (le_trans (min_le_left _ _) (min_le_left _ _))
  have ht_δ : |t| < δ / 2 := lt_of_lt_of_le ht (le_trans (min_le_left _ _) (min_le_right _ _))
  have ht_pow : |t| < (2 : ℝ)⁻¹ ^ (N + 1) := lt_of_lt_of_le ht (min_le_right _ _)
  let K := Nat.ceil |t|⁻¹ + 2
  have hK : 1 < (2 : ℝ) ^ K * |t| := by
    have hgt : |t|⁻¹ < (K : ℝ) := by
      have := Nat.le_ceil |t|⁻¹; change |t|⁻¹ < ((Nat.ceil |t|⁻¹ + 2 : ℕ) : ℝ); push_cast; linarith
    have h1 : |t|⁻¹ < (2 : ℝ) ^ K := lt_of_lt_of_le hgt (by exact_mod_cast (Nat.lt_two_pow_self (n := K)).le)
    calc (1 : ℝ) = |t|⁻¹ * |t| := (inv_mul_cancel₀ (abs_pos.2 htne).ne').symm
      _ < (2 : ℝ) ^ K * |t| := mul_lt_mul_of_pos_right h1 (abs_pos.2 htne)
  have hp_repr : pDeriv v k N t = ∑ n ∈ Finset.Icc 1 K, ∑ s ∈ Finset.range (k + 1),
      (Nat.choose k s : ℝ) • (iteratedDeriv s (psi n) t • pDeriv v (k - s) N t) := by
    rw [Finset.sum_comm, Finset.sum_eq_single 0]
    · simp only [Nat.choose_zero_right, Nat.cast_one, one_smul, Nat.sub_zero, ← Finset.sum_smul]
      rw [sum_iteratedDeriv_psi ht_half hK, if_pos rfl, one_smul]
    · intro s _ hs; simp only [← Finset.smul_sum, ← Finset.sum_smul]
      rw [sum_iteratedDeriv_psi ht_half hK, if_neg hs, zero_smul, smul_zero]
    · intro h0; exact absurd (Finset.mem_range.2 (Nat.succ_pos k)) h0
  rw [sub_zero, smoothD_eq_sum htne hK, hp_repr, ← Finset.sum_sub_distrib]
  have hterm_eq : ∀ n ∈ Finset.Icc 1 K,
      (∑ s ∈ Finset.range (k + 1), (Nat.choose k s : ℝ) • (iteratedDeriv s (psi n) t • qDeriv f (k - s) n t)) -
      (∑ s ∈ Finset.range (k + 1), (Nat.choose k s : ℝ) • (iteratedDeriv s (psi n) t • pDeriv v (k - s) N t)) =
      ∑ s ∈ Finset.range (k + 1), (Nat.choose k s : ℝ) • (iteratedDeriv s (psi n) t •
        (qDeriv f (k - s) n t - pDeriv v (k - s) N t)) := fun _ _ => by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by rw [← smul_sub, ← smul_sub]
  rw [Finset.sum_congr rfl hterm_eq]
  let A := (Finset.Icc 1 K).filter fun n => (1 / 2 : ℝ) ≤ (2 : ℝ) ^ n * |t| ∧ (2 : ℝ) ^ (n - 1) * |t| ≤ 1
  have hsum_filter :
      ∑ n ∈ Finset.Icc 1 K, ∑ s ∈ Finset.range (k + 1), (Nat.choose k s : ℝ) •
        (iteratedDeriv s (psi n) t • (qDeriv f (k - s) n t - pDeriv v (k - s) N t)) =
      ∑ n ∈ A, ∑ s ∈ Finset.range (k + 1), (Nat.choose k s : ℝ) •
        (iteratedDeriv s (psi n) t • (qDeriv f (k - s) n t - pDeriv v (k - s) N t)) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnot => ?_
    simp only [A, Finset.mem_filter, hn, true_and, not_and_or, not_le] at hnot
    refine Finset.sum_eq_zero fun s _ => ?_
    rcases hnot with hlt | hgt
    · rw [iteratedDeriv_psi_eq_zero_of_lt hlt, zero_smul, smul_zero]
    · rw [iteratedDeriv_psi_eq_zero_of_gt hgt, zero_smul, smul_zero]
  rw [hsum_filter]
  have hcardA : A.card ≤ 3 := by
    by_cases hneA : A.Nonempty
    · let m := A.min' hneA
      have hm1 : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ m * |t| := (Finset.mem_filter.1 (Finset.min'_mem A hneA)).2.1
      have hsub : A ⊆ Finset.Icc m (m + 2) := fun n hn => by
        refine Finset.mem_Icc.2 ⟨Finset.min'_le A n hn, ?_⟩
        have hn2 : (2 : ℝ) ^ (n - 1) * |t| ≤ 1 := (Finset.mem_filter.1 hn).2.2
        have h2le : (2 : ℝ) ^ (n - 1) ≤ (2 : ℝ) ^ (m + 1) :=
          le_of_mul_le_mul_right (by rw [pow_succ']; linarith) (abs_pos.2 htne)
        have : n - 1 ≤ m + 1 := by
          by_contra h; push Not at h; linarith [pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) h]
        omega
      calc A.card ≤ (Finset.Icc m (m + 2)).card := Finset.card_le_card hsub
        _ = 3 := by rw [Nat.card_Icc]; omega
    · rw [Finset.not_nonempty_iff_eq_empty.1 hneA]; simp
  have hterm_bd : ∀ n ∈ A,
      p (∑ s ∈ Finset.range (k + 1), (Nat.choose k s : ℝ) •
        (iteratedDeriv s (psi n) t • (qDeriv f (k - s) n t - pDeriv v (k - s) N t))) ≤
      3 * C_psi * B * η := fun n hnA => by
    obtain ⟨hnIcc, hn1, hn2⟩ := Finset.mem_filter.1 hnA
    have hn1_pos : 1 ≤ n := (Finset.mem_Icc.1 hnIcc).1
    have ht_le_n : |t| ≤ 2 * (2 : ℝ)⁻¹ ^ n := by
      have h1 : (2 : ℝ) ^ n * |t| ≤ 2 := by
        have h2n : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hn1_pos, pow_succ']
        rw [h2n, mul_assoc]; linarith
      rw [inv_pow]
      calc |t| = (2 : ℝ) ^ n * |t| * ((2 : ℝ) ^ n)⁻¹ := by field_simp
        _ ≤ 2 * ((2 : ℝ) ^ n)⁻¹ := mul_le_mul_of_nonneg_right h1 (by positivity)
    have hinv_le : (2 : ℝ)⁻¹ ^ n ≤ 2 * |t| := by
      rw [inv_pow]
      calc ((2 : ℝ) ^ n)⁻¹ = 2 * ((1 / 2 : ℝ) * ((2 : ℝ) ^ n)⁻¹) := by ring
        _ ≤ 2 * ((2 : ℝ) ^ n * |t| * ((2 : ℝ) ^ n)⁻¹) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn1 (by positivity)) (by norm_num)
        _ = 2 * |t| := by field_simp
    have hNn : N ≤ n := by
      by_contra h; push Not at h
      have h1 : (2 : ℝ) ^ n * |t| < (2 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ (N + 1) := mul_lt_mul_of_pos_left ht_pow (by positivity)
      have h2 : (2 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ (N + 1) ≤ 1 / 2 := by
        rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
        have h3 : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) h.le
        rw [pow_succ]; linarith
      linarith
    have hrem_bd : ∀ r ∈ Finset.range (n + 1),
        p (f (node n r) - ∑ j ∈ Finset.range (N + 1), (node n r ^ j / (j.factorial : ℝ)) • v j) ≤
        η * ((2 : ℝ)⁻¹ ^ n) ^ N := fun r hr => by
      have hpos := node_pos n r
      have hle := node_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hr))
      have hres := hδb (node n r) (by rw [abs_of_pos hpos]; linarith) hpos.ne'
      rw [sub_zero, map_smul_eq_mul, Real.norm_eq_abs, abs_inv, abs_pow, abs_of_pos hpos] at hres
      have h1 : p (f (node n r) - ∑ j ∈ Finset.range (N + 1), (node n r ^ j / (j.factorial : ℝ)) • v j) ≤
          η * (node n r) ^ N := by
        have := mul_le_mul_of_nonneg_left hres.le (by positivity : (0 : ℝ) ≤ (node n r) ^ N)
        rwa [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, mul_comm] at this
      exact le_trans h1 (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos.le hle N) hη.le)
    refine le_trans (seminorm_sum_le p _ _) ?_
    calc
      ∑ s ∈ Finset.range (k + 1), p ((Nat.choose k s : ℝ) •
          (iteratedDeriv s (psi n) t • (qDeriv f (k - s) n t - pDeriv v (k - s) N t)))
        ≤ ∑ s ∈ Finset.range (k + 1), (Nat.choose k s : ℝ) * Ms s * (3 * B * η) := by
          refine Finset.sum_le_sum fun s hs => ?_
          have hsle : s ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)
          have hMs_s : 0 ≤ Ms s := hMs0 s
          rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (Nat.cast_nonneg _), qDeriv_sub_pDeriv v f hNn t]
          have hqbd : p (∑ r ∈ Finset.range (n + 1), (derivative^[k - s] (lagPoly n r)).eval t •
              (f (node n r) - ∑ j ∈ Finset.range (N + 1), (node n r ^ j / (j.factorial : ℝ)) • v j)) ≤
              (n + 1 : ℝ) * (3 * (n : ℝ) ^ (k - s) * (18 : ℝ) ^ n * ((2 : ℝ) ^ n) ^ (k - s) *
                (η * ((2 : ℝ)⁻¹ ^ n) ^ N)) := by
            refine le_trans (seminorm_sum_le p _ _) ?_
            calc
              ∑ r ∈ Finset.range (n + 1), p ((derivative^[k - s] (lagPoly n r)).eval t •
                  (f (node n r) - ∑ j ∈ Finset.range (N + 1), (node n r ^ j / (j.factorial : ℝ)) • v j))
                ≤ ∑ _r ∈ Finset.range (n + 1),
                    (3 * (n : ℝ) ^ (k - s) * (18 : ℝ) ^ n * ((2 : ℝ) ^ n) ^ (k - s)) * (η * ((2 : ℝ)⁻¹ ^ n) ^ N) := by
                  refine Finset.sum_le_sum fun r hr => ?_
                  rw [map_smul_eq_mul, Real.norm_eq_abs]
                  exact mul_le_mul (eval_iteratedDeriv_lagPoly_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)) ht_le_n)
                    (hrem_bd r hr) (apply_nonneg p _) (by positivity)
              _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl
          have hpow2 : ((2 : ℝ) ^ n) ^ s * ((2 : ℝ) ^ n) ^ (k - s) * ((2 : ℝ)⁻¹ ^ n) ^ N ≤ ((64 : ℝ)⁻¹) ^ n := by
            rw [← pow_add, Nat.add_sub_of_le hsle, inv_pow, inv_pow, ← pow_mul, ← pow_mul, ← div_eq_mul_inv]
            calc (2 : ℝ) ^ (n * k) / (2 : ℝ) ^ (n * N)
                ≤ (2 : ℝ) ^ (n * k) / (2 : ℝ) ^ (n * k + 6 * n) :=
                  div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ (by norm_num) (by nlinarith))
              _ = ((64 : ℝ)⁻¹) ^ n := by
                  rw [pow_add, pow_mul, pow_mul, show (2 : ℝ) ^ 6 = 64 by norm_num, inv_pow]; field_simp
          have hnk : (n : ℝ) ^ (k - s) ≤ (n : ℝ) ^ k :=
            pow_le_pow_right₀ (by exact_mod_cast hn1_pos) (Nat.sub_le k s)
          calc
            (Nat.choose k s : ℝ) * (|iteratedDeriv s (psi n) t| * p _)
              ≤ (Nat.choose k s : ℝ) * ((Ms s * ((2 : ℝ) ^ n) ^ s) *
                  ((n + 1 : ℝ) * (3 * (n : ℝ) ^ (k - s) * (18 : ℝ) ^ n * ((2 : ℝ) ^ n) ^ (k - s) *
                    (η * ((2 : ℝ)⁻¹ ^ n) ^ N)))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul (hMs s n t) hqbd (apply_nonneg p _) (by positivity)) (Nat.cast_nonneg _)
            _ = (Nat.choose k s : ℝ) * Ms s * (3 * η * ((n + 1 : ℝ) * (n : ℝ) ^ (k - s) * (18 : ℝ) ^ n *
                  (((2 : ℝ) ^ n) ^ s * ((2 : ℝ) ^ n) ^ (k - s) * ((2 : ℝ)⁻¹ ^ n) ^ N))) := by ring
            _ ≤ (Nat.choose k s : ℝ) * Ms s * (3 * η * ((n + 1 : ℝ) * (n : ℝ) ^ k * (18 : ℝ) ^ n * ((64 : ℝ)⁻¹) ^ n)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                  (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnk (by positivity)) (by positivity))
                    hpow2 (by positivity) (by positivity)) (by positivity)) (by positivity)
            _ = (Nat.choose k s : ℝ) * Ms s * (3 * (((n + 1 : ℝ) * (n : ℝ) ^ k) * ((18 : ℝ) / 64) ^ n) * η) := by
                rw [div_eq_mul_inv, mul_pow]; ring
            _ ≤ (Nat.choose k s : ℝ) * Ms s * (3 * B * η) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (hB_ge n) (by norm_num)) hη.le) (by positivity)
      _ = 3 * C_psi * B * η := by rw [← Finset.sum_mul]; ring
  calc
    p (∑ n ∈ A, ∑ s ∈ Finset.range (k + 1), (Nat.choose k s : ℝ) •
        (iteratedDeriv s (psi n) t • (qDeriv f (k - s) n t - pDeriv v (k - s) N t)))
      ≤ ∑ n ∈ A, p (∑ s ∈ Finset.range (k + 1), (Nat.choose k s : ℝ) •
          (iteratedDeriv s (psi n) t • (qDeriv f (k - s) n t - pDeriv v (k - s) N t))) := seminorm_sum_le p _ _
    _ ≤ ∑ _n ∈ A, (3 * C_psi * B * η) := Finset.sum_le_sum hterm_bd
    _ = (A.card : ℝ) * (3 * C_psi * B * η) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 3 * (3 * C_psi * B * η) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcardA) (by positivity)
    _ = (9 * C_psi * B) * (ε / (9 * (C_psi + 1) * B)) := by ring
    _ < (9 * (C_psi + 1) * B) * (ε / (9 * (C_psi + 1) * B)) := mul_lt_mul_of_pos_right (by nlinarith) hη
    _ = ε := by field_simp

lemma smoothD_hasDerivAt_zero {v : ℕ → V} {f : ℝ → V}
    (hf : ∀ N : ℕ, Tendsto (fun t : ℝ => (t ^ N)⁻¹ •
      (f t - ∑ j ∈ Finset.range (N + 1), (t ^ j / (j.factorial : ℝ)) • v j))
      (nhdsWithin 0 {0}ᶜ) (𝓝 0))
    (k : ℕ) : HasDerivAtTVS (smoothD v f k) (v (k + 1)) 0 := by
  let N := k + 7
  have hF0 : smoothD v f k 0 - pDeriv v k N 0 = 0 := by
    rw [smoothD, if_pos rfl, pDeriv_eval_zero v (m := k) (N := N) (by omega), sub_self]
  have hFG : ∀ t, t ≠ 0 → |t| < 1 →
      HasDerivAtTVS (fun x => smoothD v f k x - pDeriv v k N x)
        (smoothD v f (k + 1) t - pDeriv v (k + 1) N t) t :=
    fun t ht _ => hasDerivAtTVS_sub (smoothD_hasDerivAt_ne_zero v f k ht) (pDeriv_hasDerivAt v k N t)
  have hdiff0 := hasDerivAtTVS_zero_of_tendsto_deriv zero_lt_one hF0
    (smoothD_sub_pDeriv_tendsto_zero hf k N (by omega)) hFG
    (smoothD_sub_pDeriv_tendsto_zero hf (k + 1) N (by omega))
  have hp0 : HasDerivAtTVS (pDeriv v k N) (v (k + 1)) 0 := by
    have := pDeriv_hasDerivAt v k N 0
    rwa [pDeriv_eval_zero v (m := k + 1) (N := N) (by omega)] at this
  simpa using hasDerivAtTVS_add hdiff0 hp0

end MainProof
end
end OMA.MO379467

theorem OMA.solution : type_of% @OMA.S_mo_379467.main := by
  intro V _ _ _ _ _ _ hPeano v
  obtain ⟨f, hf⟩ := hPeano v
  refine ⟨OMA.MO379467.smoothD v f, fun j t => ?_, fun j => by simp [OMA.MO379467.smoothD]⟩
  by_cases ht : t = 0
  · subst ht; simpa [OMA.MO379467.smoothD] using OMA.MO379467.smoothD_hasDerivAt_zero hf j
  · exact OMA.MO379467.smoothD_hasDerivAt_ne_zero v f j ht
