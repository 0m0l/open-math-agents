import OMAStatements.S_mo_27334

/-!
Proof of MathOverflow 27334 (locally integrable case, scalar weak-limit reading).
Idea: for small `h` and `b = h/√2` every test function `ψ` decomposes as
`ψ = A_h φ₁ + A_b φ₂` with test functions `φᵢ` (`A_r φ t = ∫_{t-r}^{t+r} φ`).
This is a Bezout-type identity: periodize with period `2h`, solve the small-divisor
equation `A_b g = per ψ` by Fourier series (using the Diophantine bound for `√2`),
then invert `A_h` on functions with vanishing periodization. Fubini moves `A_r` onto `f_λ`.
-/

open Filter Topology MeasureTheory
open scoped ContDiff

namespace OMA.S27334

/-- support bound -/
def Bdd (R : ℝ) (ρ : ℝ → ℝ) : Prop := ∀ x, R < |x| → ρ x = 0

lemma bdd_of_hasCompactSupport {ρ : ℝ → ℝ} (h : HasCompactSupport ρ) : ∃ R, 0 ≤ R ∧ Bdd R ρ := by
  obtain ⟨R, hR⟩ := h.isCompact.isBounded.subset_closedBall 0
  refine ⟨max R 0, le_max_right _ _, fun x hx => ?_⟩
  apply image_eq_zero_of_notMem_tsupport
  intro hx'
  have := hR hx'
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
  have := le_max_left R 0
  linarith

lemma hasCompactSupport_of_bdd {ρ : ℝ → ℝ} {R : ℝ} (h : Bdd R ρ) : HasCompactSupport ρ := by
  apply HasCompactSupport.intro (isCompact_closedBall (0:ℝ) R)
  intro x hx
  apply h
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hx
  linarith [not_le.mp hx]

lemma contDiff_tsum_locfin {ι : Type*} (u : ι → ℝ → ℝ) (hu : ∀ k, ContDiff ℝ ∞ (u k))
    (hfin : ∀ T, ∃ S : Finset ι, ∀ k ∉ S, ∀ s, |s| ≤ T → u k s = 0) :
    ContDiff ℝ ∞ (fun s => ∑' k, u k s) := by
  rw [contDiff_iff_contDiffAt]; intro x
  obtain ⟨S, hS⟩ := hfin (|x|+1)
  have : (fun s => ∑ k ∈ S, u k s) =ᶠ[𝓝 x] (fun s => ∑' k, u k s) := by
    filter_upwards [Metric.ball_mem_nhds x one_pos] with s hs
    rw [tsum_eq_sum (fun k hk => hS k hk s ?_)]
    rw [Metric.mem_ball, Real.dist_eq] at hs
    have := abs_sub_abs_le_abs_sub s x
    linarith
  exact (ContDiff.contDiffAt (ContDiff.sum fun k _ => hu k)).congr_of_eventuallyEq this.symm

/-- periodization -/
noncomputable def per (a : ℝ) (ρ : ℝ → ℝ) (s : ℝ) : ℝ := ∑' k : ℤ, ρ (s + k * a)

lemma per_fin {a R : ℝ} (ha : 0 < a) {ρ : ℝ → ℝ} (hρ : Bdd R ρ) (T : ℝ) :
    ∃ S : Finset ℤ, ∀ k ∉ S, ∀ s, |s| ≤ T → ρ (s + k * a) = 0 := by
  refine ⟨Finset.Icc (-(⌈(R+T)/a⌉₊ : ℤ)) (⌈(R+T)/a⌉₊), fun k hk s hs => hρ _ ?_⟩
  set N := ⌈(R+T)/a⌉₊
  have h1 : (N : ℤ) + 1 ≤ |k| := by
    simp only [Finset.mem_Icc, not_and_or, not_le] at hk
    rcases hk with hk | hk
    · rw [abs_of_neg (by omega)]; omega
    · rw [abs_of_pos (by omega)]; omega
  have h2 : ((N:ℝ) + 1) ≤ |(k:ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast h1
  have h3 : (R+T)/a ≤ N := Nat.le_ceil _
  have h4 : R + T < |(k:ℝ)| * a := by
    rw [div_le_iff₀ ha] at h3; nlinarith
  have h5 : |(k:ℝ) * a| ≤ |s + k * a| + |s| := by
    have := abs_sub (s + (k:ℝ)*a) s
    simpa using this
  rw [abs_mul, abs_of_pos ha] at h5
  linarith


lemma per_contDiff {a R : ℝ} (ha : 0 < a) {ρ : ℝ → ℝ} (hρ : Bdd R ρ) (hs : ContDiff ℝ ∞ ρ) :
    ContDiff ℝ ∞ (per a ρ) := by
  unfold per
  exact contDiff_tsum_locfin (fun (k:ℤ) s => ρ (s + k * a))
    (fun k => hs.comp (contDiff_id.add contDiff_const)) (per_fin ha hρ)

lemma per_periodic (a : ℝ) (ρ : ℝ → ℝ) : Function.Periodic (per a ρ) a := by
  intro s
  unfold per
  have := (Equiv.addRight (1:ℤ)).tsum_eq (fun k : ℤ => ρ (s + k * a))
  rw [← this]
  congr 1; ext k; simp; ring_nf

lemma per_mul {a : ℝ} {g χ : ℝ → ℝ} (hg : Function.Periodic g a) (s : ℝ) :
    per a (fun x => g x * χ x) s = g s * per a χ s := by
  unfold per
  rw [← tsum_mul_left]
  congr 1; ext k
  show g _ * χ _ = _
  rw [(hg.int_mul k) s]

/-- interval average operator (unnormalized) -/
noncomputable def A (b : ℝ) (φ : ℝ → ℝ) (t : ℝ) : ℝ := ∫ x in (t-b)..(t+b), φ x

lemma A_bdd {b R : ℝ} {φ : ℝ → ℝ} (hb : 0 ≤ b) (hR : 0 ≤ R) (h : Bdd R φ) : Bdd (R + b) (A b φ) := by
  intro t ht
  unfold A
  rw [← intervalIntegral.integral_zero (a := t-b) (b := t+b) (μ := volume)]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le (by linarith)] at hx
  apply h
  rcases le_or_gt 0 t with h0 | h0
  · rw [abs_of_nonneg h0] at ht; rw [abs_of_pos (by linarith [hx.1])]; linarith [hx.1]
  · rw [abs_of_neg h0] at ht; rw [abs_of_neg (by linarith [hx.2])]; linarith [hx.2]

lemma A_eq {b : ℝ} {φ : ℝ → ℝ} (hc : Continuous φ) (t : ℝ) :
    A b φ t = (∫ x in (0:ℝ)..(t+b), φ x) - ∫ x in (0:ℝ)..(t-b), φ x := by
  unfold A
  rw [intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]

lemma prim_contDiff {φ : ℝ → ℝ} (hs : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (fun u => ∫ x in (0:ℝ)..u, φ x) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun u => (hs.continuous.integral_hasStrictDerivAt 0 u).hasDerivAt.differentiableAt, ?_⟩
  have : deriv (fun u => ∫ x in (0:ℝ)..u, φ x) = φ := by
    ext u; exact hs.continuous.deriv_integral _ 0 u
  rw [this]; exact hs

lemma A_contDiff {b : ℝ} {φ : ℝ → ℝ} (hs : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (A b φ) := by
  have : A b φ = fun t => (∫ x in (0:ℝ)..(t+b), φ x) - ∫ x in (0:ℝ)..(t-b), φ x := by
    ext t; exact A_eq hs.continuous t
  rw [this]
  exact ((prim_contDiff hs).comp (contDiff_id.add contDiff_const)).sub
    ((prim_contDiff hs).comp (contDiff_id.sub contDiff_const))

lemma per_A {a b R : ℝ} (ha : 0 < a) (hb : 0 ≤ b) {φ : ℝ → ℝ} (hc : Continuous φ) (hφ : Bdd R φ)
    (s : ℝ) : per a (A b φ) s = A b (per a φ) s := by
  obtain ⟨S, hS⟩ := per_fin ha hφ (|s| + b)
  have hx : ∀ x ∈ Set.uIcc (s - b) (s + b), |x| ≤ |s| + b := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2, abs_le.mp (le_refl |s|)]
  unfold per A
  have e1 : ∀ k : ℤ, (∫ x in (s + k*a - b)..(s + k*a + b), φ x)
      = ∫ x in (s - b)..(s + b), φ (x + k * a) := by
    intro k
    rw [intervalIntegral.integral_comp_add_right]; ring_nf
  simp_rw [e1]
  rw [tsum_eq_sum (s := S)]
  · rw [← intervalIntegral.integral_finsetSum]
    · apply intervalIntegral.integral_congr
      intro x hxx
      simp only
      rw [tsum_eq_sum (fun k hk => hS k hk x (hx x hxx))]
    · intro k _
      exact (hc.comp (continuous_id.add continuous_const)).intervalIntegrable _ _
  · intro k hk
    rw [← intervalIntegral.integral_zero (a := s-b) (b := s+b) (μ := volume)]
    apply intervalIntegral.integral_congr
    intro x hxx
    exact hS k hk x (hx x hxx)

lemma phi_fin {a R : ℝ} (ha : 0 < a) (hR : 0 ≤ R) {ρ : ℝ → ℝ} (hρ : Bdd R ρ) (T : ℝ) :
    ∃ S : Finset ℕ, ∀ k ∉ S, ∀ s, |s| ≤ T → ρ (s - a/2 - k * a) = 0 := by
  refine ⟨Finset.range (⌈(R+T+a)/a⌉₊ + 1), fun k hk s hs => hρ _ ?_⟩
  simp only [Finset.mem_range, not_lt] at hk
  have h3 : (R+T+a)/a ≤ ⌈(R+T+a)/a⌉₊ := Nat.le_ceil _
  have h4 : ((⌈(R+T+a)/a⌉₊ : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast hk
  rw [div_le_iff₀ ha] at h3
  have h5 : R + T + a < k * a := by nlinarith
  have h6 := neg_abs_le s
  have h7 := le_abs_self s
  rw [abs_of_neg (by linarith)]
  linarith

lemma solve_A_of_per_zero {a R : ℝ} (ha : 0 < a) (hR : 0 ≤ R) {ρ : ℝ → ℝ}
    (hs : ContDiff ℝ ∞ ρ) (hρ : Bdd R ρ) (hp : ∀ s, per a ρ s = 0) :
    ∃ φ, OMA.S_mo_27334.IsTest φ ∧ ∀ t, A (a/2) φ t = ρ t := by
  set Φ : ℝ → ℝ := fun s => ∑' k : ℕ, ρ (s - a/2 - k * a) with hΦdef
  have hΦs : ContDiff ℝ ∞ Φ := contDiff_tsum_locfin (fun (k:ℕ) s => ρ (s - a/2 - k * a))
    (fun k => hs.comp ((contDiff_id.sub contDiff_const).sub contDiff_const)) (phi_fin ha hR hρ)
  have hsum : ∀ x : ℝ, Summable (fun k : ℕ => ρ (x - k * a)) := by
    intro x
    obtain ⟨S, hS⟩ := phi_fin ha hR hρ (|x + a/2|)
    apply summable_of_ne_finset_zero (s := S)
    intro k hk
    have := hS k hk (x + a/2) le_rfl
    rw [← this]; ring_nf
  have hsumZ : ∀ x : ℝ, Summable (fun k : ℕ => ρ (x + (k+1) * a)) := by
    intro x
    obtain ⟨S, hS⟩ := per_fin ha hρ (|x + a|)
    apply summable_of_ne_finset_zero (s := S.preimage (fun k : ℕ => (k:ℤ)) Nat.cast_injective.injOn)
    intro k hk
    have := hS k (by simpa using hk) (x + a) le_rfl
    rw [← this]; push_cast; ring_nf
  have hneg : ∀ s, s < -R → Φ s = 0 := by
    intro s hs'
    simp only [hΦdef]
    rw [← tsum_zero (α := ℝ) (β := ℕ)]
    congr 1; ext k
    apply hρ
    have : (0:ℝ) ≤ k * a := by positivity
    rw [abs_of_neg (by linarith)]; linarith
  have hpos : ∀ s, R + a/2 < s → Φ s = 0 := by
    intro s hs'
    set x := s - a/2
    have hx : R < x := by simp only [x]; linarith
    have h1 := hp x
    unfold per at h1
    rw [← (Equiv.neg ℤ).tsum_eq] at h1
    rw [tsum_of_nat_of_neg_add_one (f := fun k : ℤ => ρ (x + ((Equiv.neg ℤ) k : ℤ) * a))] at h1
    · have h2 : ∑' n : ℕ, ρ (x + ((Equiv.neg ℤ) (-((n:ℤ)+1)) : ℤ) * a) = 0 := by
        rw [← tsum_zero (α := ℝ) (β := ℕ)]
        congr 1; ext n
        apply hρ
        simp only [Equiv.neg_apply, neg_neg]; push_cast
        have : (0:ℝ) ≤ n * a := by positivity
        rw [abs_of_pos (by nlinarith)]; nlinarith
      rw [h2, add_zero] at h1
      simp only [hΦdef]
      rw [← h1]
      congr 1; ext k; simp only [Equiv.neg_apply, x]; push_cast; ring_nf
    · convert hsum x using 2 with k; simp only [Equiv.neg_apply]; push_cast; ring_nf
    · convert hsumZ x using 2 with k; simp only [Equiv.neg_apply]; push_cast; ring_nf
  have hdiff : Differentiable ℝ Φ := hΦs.differentiable (by simp)
  refine ⟨deriv Φ, ⟨(contDiff_infty_iff_deriv.mp hΦs).2, ?_⟩, ?_⟩
  · apply hasCompactSupport_of_bdd (R := R + a/2)
    intro s hs'
    rcases le_or_gt 0 s with h0 | h0
    · rw [abs_of_nonneg h0] at hs'
      have : Φ =ᶠ[𝓝 s] fun _ => (0:ℝ) := by
        filter_upwards [lt_mem_nhds hs'] with y hy using hpos y hy
      rw [this.deriv_eq]; simp
    · rw [abs_of_neg h0] at hs'
      have : Φ =ᶠ[𝓝 s] fun _ => (0:ℝ) := by
        filter_upwards [gt_mem_nhds (show s < -R by linarith)] with y hy using hneg y hy
      rw [this.deriv_eq]; simp
  · intro t
    unfold A
    rw [intervalIntegral.integral_deriv_eq_sub (fun x _ => hdiff x)
      (((contDiff_infty_iff_deriv.mp hΦs).2).continuous.intervalIntegrable _ _)]
    simp only [hΦdef]
    have e1 : (fun k : ℕ => ρ (t + a/2 - a/2 - k * a)) = fun k : ℕ => ρ (t - k * a) := by
      ext k; ring_nf
    have e2 : (fun k : ℕ => ρ (t - a/2 - a/2 - k * a)) = fun k : ℕ => ρ (t - (k+1:ℕ) * a) := by
      ext k; push_cast; ring_nf
    rw [e1, e2, (hsum t).tsum_eq_zero_add]
    simp

lemma exists_chi {a : ℝ} (ha : 0 < a) :
    ∃ χ : ℝ → ℝ, ∃ R, 0 ≤ R ∧ Bdd R χ ∧ ContDiff ℝ ∞ χ ∧ ∀ s, per a χ s = 1 := by
  let β : ContDiffBump (0:ℝ) := ⟨a, 2*a, ha, by linarith⟩
  obtain ⟨R, hR, hβR⟩ := bdd_of_hasCompactSupport (β.hasCompactSupport (E := ℝ))
  have hβs : ContDiff ℝ ∞ (fun x => β x) := β.contDiff
  set q := per a (fun x => β x) with hq
  have hqs : ContDiff ℝ ∞ q := per_contDiff ha hβR hβs
  have hq1 : ∀ s, 1 ≤ q s := by
    intro s
    obtain ⟨S, hS⟩ := per_fin ha hβR (|s|)
    have hsum : Summable (fun k : ℤ => β (s + k * a)) :=
      summable_of_ne_finset_zero (s := S) (fun k hk => hS k hk s le_rfl)
    have h1 : β (s + ((-⌊s/a⌋ : ℤ) : ℝ) * a) = 1 := by
      apply β.one_of_mem_closedBall
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      have f1 := Int.floor_le (s/a)
      have f2 := Int.sub_one_lt_floor (s/a)
      have e : s = (s/a) * a := by field_simp
      push_cast
      rw [abs_le]; constructor <;> nlinarith
    rw [← h1]
    exact hsum.le_tsum _ (fun j _ => β.nonneg)
  have hqp : Function.Periodic q a := per_periodic a _
  refine ⟨fun x => β x / q x, R, hR, ?_, hβs.div hqs (fun x => by linarith [hq1 x]), ?_⟩
  · intro x hx; simp [hβR x hx]
  · intro s
    unfold per
    have : ∀ k : ℤ, β (s + k * a) / q (s + k * a) = β (s + k * a) / q s := by
      intro k; rw [(hqp.int_mul k) s]
    simp_rw [this]
    rw [tsum_div_const]
    have : ∑' k : ℤ, β (s + k * a) = q s := rfl
    rw [this, div_self (by linarith [hq1 s])]

lemma sq_ne_two_sq (n m : ℤ) (hn : n ≠ 0) : n^2 - 2*m^2 ≠ 0 := by
  intro h
  have hm : m ≠ 0 := by rintro rfl; apply hn; nlinarith
  have hnm : ((|n| : ℤ) : ℝ) / (|m| : ℤ) = √2 := by
    rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)]
    have hm' : ((|m|:ℤ):ℝ) ≠ 0 := by exact_mod_cast abs_ne_zero.mpr hm
    field_simp
    have : ((n^2 : ℤ):ℝ) = ((2*m^2 : ℤ):ℝ) := by rw [sub_eq_zero] at h; rw [h]
    push_cast at this ⊢
    rw [sq_abs, sq_abs]; linarith
  exact irrational_sqrt_two.ne_rational _ _ hnm.symm

lemma dioph (n : ℤ) (hn : n ≠ 0) : 1 / (3 * |(n:ℝ)|) ≤ |Real.sin (Real.pi * n / √2)| := by
  set r := √2 with hr
  have hr2 : r^2 = 2 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 < r := by positivity
  have hr15 : r < 3/2 := by nlinarith
  have hn1 : (1:ℝ) ≤ |(n:ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn
  set x := (n:ℝ) / r with hx
  set m := round x
  have hxm := abs_sub_round x
  have key : (1:ℝ) ≤ |(n:ℝ)^2 - 2 * (m:ℝ)^2| := by
    have := Int.one_le_abs (sq_ne_two_sq n m hn)
    have h' : ((|n^2 - 2*m^2| : ℤ) : ℝ) = |(n:ℝ)^2 - 2 * (m:ℝ)^2| := by push_cast; rfl
    rw [← h']; exact_mod_cast this
  have hnx : (n:ℝ) = r * x := by rw [hx]; field_simp
  have fac : (n:ℝ)^2 - 2 * (m:ℝ)^2 = (r * (x - m)) * ((n:ℝ) + m * r) := by
    rw [← hr2]; rw [hnx]; ring
  have hm_le : |(m:ℝ)| ≤ |(n:ℝ)| / r + 1/2 := by
    have : |(m:ℝ)| ≤ |x| + |x - m| := by
      have := abs_sub_abs_le_abs_sub x (m:ℝ)
      have := abs_sub_comm x (m:ℝ)
      have := abs_sub (x:ℝ) (x - m)
      simp at this; linarith [abs_sub_abs_le_abs_sub (m:ℝ) x, abs_sub_comm (m:ℝ) x]
    rw [hx, abs_div, abs_of_pos hr0] at this
    linarith
  have h2 : |(n:ℝ) + m * r| ≤ 3 * |(n:ℝ)| := by
    have := abs_add_le (n:ℝ) (m * r)
    rw [abs_mul (m:ℝ) r, abs_of_pos hr0] at this
    have h3 : |(m:ℝ)| * r ≤ |(n:ℝ)| + r/2 := by
      have := mul_le_mul_of_nonneg_right hm_le hr0.le
      rw [add_mul, div_mul_cancel₀ _ hr0.ne'] at this; linarith
    linarith
  have h4 : 1 ≤ r * |x - m| * (3 * |(n:ℝ)|) := by
    rw [fac, abs_mul, abs_mul, abs_of_pos hr0] at key
    calc (1:ℝ) ≤ r * |x - m| * |(n:ℝ) + m * r| := key
      _ ≤ r * |x - m| * (3 * |(n:ℝ)|) := by
        apply mul_le_mul_of_nonneg_left h2; positivity
  have h5 : |Real.sin (Real.pi * x)| = |Real.sin (Real.pi * (x - m))| := by
    have : Real.pi * x = Real.pi * (x - m) + m * Real.pi := by ring
    rw [this, Real.sin_add_int_mul_pi, abs_mul]; simp
  have h6 : 2 / Real.pi * |Real.pi * (x - m)| ≤ |Real.sin (Real.pi * (x - m))| := by
    apply Real.mul_abs_le_abs_sin
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  rw [abs_mul, abs_of_pos Real.pi_pos] at h6
  have h7 : 2 / Real.pi * (Real.pi * |x - m|) = 2 * |x - m| := by field_simp
  rw [h7] at h6
  have h8 : Real.pi * n / r = Real.pi * x := by rw [hx]; ring
  rw [h8, h5]
  rw [div_le_iff₀ (by positivity)]
  have hpos : 0 ≤ |x - m| := abs_nonneg _
  have h9 : 2/9 ≤ |x - m| * |(n:ℝ)| := by
    have : r * |x - m| * (3 * |(n:ℝ)|) ≤ (3/2) * |x - m| * (3 * |(n:ℝ)|) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right hr15.le hpos
    nlinarith
  nlinarith [abs_nonneg (n:ℝ)]

lemma norm_fourier_coe (T : ℝ) (n : ℤ) (x : ℝ) : ‖fourier n (x : AddCircle T)‖ = 1 := by
  rw [fourier_coe_apply, Complex.norm_exp]; simp

lemma coeff_decay {a : ℝ} (ha : 0 < a) (j : ℕ) : ∀ F : ℝ → ℂ, ContDiff ℝ ∞ F →
    Function.Periodic F a →
    ∃ C, ∀ n : ℤ, n ≠ 0 → ‖fourierCoeffOn ha F n‖ ≤ C / |(n:ℝ)|^j := by
  induction j with
  | zero =>
    intro F hF _
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hF.continuous.continuousOn (s := Set.Icc 0 a))
    refine ⟨M, fun n _ => ?_⟩
    rw [fourierCoeffOn_eq_integral, norm_smul, pow_zero, div_one]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := a) (C := M)
      (f := fun x => fourier (-n) (x : AddCircle (a - 0)) • F x) (fun x hx => by
        rw [norm_smul, norm_fourier_coe, one_mul]
        rw [Set.uIoc_of_le ha.le] at hx
        exact hM x ⟨hx.1.le, hx.2⟩)
    rw [sub_zero] at this ⊢
    rw [abs_of_pos ha] at this
    calc ‖1 / a‖ * ‖∫ x in (0:ℝ)..a, fourier (-n) (x : AddCircle a) • F x‖
        ≤ ‖1 / a‖ * (M * a) := by gcongr
      _ = M := by rw [Real.norm_eq_abs, abs_of_pos (by positivity)]; field_simp
  | succ j ih =>
    intro F hF hper
    have hF' : ContDiff ℝ ∞ (deriv F) := (contDiff_infty_iff_deriv.mp hF).2
    have hper' : Function.Periodic (deriv F) a := by
      intro x
      have h1 : (fun y => F (y + a)) = F := funext hper
      have := deriv_comp_add_const (f := F) (a := a) (x := x)
      rw [h1] at this
      exact this.symm
    obtain ⟨C, hC⟩ := ih (deriv F) hF' hper'
    refine ⟨a * C / (2 * Real.pi), fun n hn => ?_⟩
    have e := fourierCoeffOn_of_hasDerivAt ha hn (f := F) (f' := deriv F)
      (fun x _ => (hF.differentiable (by simp) x).hasDerivAt) (hF'.continuous.intervalIntegrable _ _)
    have h0 : F a = F 0 := by simpa using hper 0
    rw [e, h0, sub_self, mul_zero, zero_sub, norm_mul, norm_neg, norm_mul]
    have hn0 : (0:ℝ) < |(n:ℝ)| := by positivity
    have hn' : ‖(1:ℂ) / (-2 * Real.pi * Complex.I * n)‖ = 1 / (2 * Real.pi * |(n:ℝ)|) := by
      rw [norm_div, norm_one, norm_mul, norm_mul, norm_mul, norm_neg]
      simp [Complex.norm_intCast, abs_of_pos Real.pi_pos]
    rw [hn']
    have hC' := hC n hn
    have ha' : ‖(a:ℂ) - ((0:ℝ):ℂ)‖ = a := by simp [abs_of_pos ha]
    rw [ha']
    calc 1 / (2 * Real.pi * |(n:ℝ)|) * (a * ‖fourierCoeffOn ha (deriv F) n‖)
        ≤ 1 / (2 * Real.pi * |(n:ℝ)|) * (a * (C / |(n:ℝ)|^j)) := by gcongr
      _ = a * C / (2 * Real.pi) / |(n:ℝ)| ^ (j + 1) := by
        field_simp; ring

lemma fourier_inv {a : ℝ} (ha : 0 < a) (F : ℝ → ℂ) (hF : Continuous F)
    (hper : Function.Periodic F a) (hs : Summable (fourierCoeffOn ha F)) (t : ℝ) :
    HasSum (fun n => fourierCoeffOn ha F n * fourier n (t : AddCircle a)) (F t) := by
  have : Fact (0 < a) := ⟨ha⟩
  have h0 : F 0 = F (0 + a) := by simpa using (hper 0).symm
  have hc : Continuous (AddCircle.liftIoc a 0 F) := by
    rw [AddCircle.liftIoc_eq_liftIco h0]
    exact AddCircle.liftIco_continuous h0 hF.continuousOn
  let f : C(AddCircle a, ℂ) := ⟨AddCircle.liftIoc a 0 F, hc⟩
  have hcoef : ∀ n, fourierCoeff f n = fourierCoeffOn ha F n := by
    intro n
    rw [show fourierCoeff f n = fourierCoeff (AddCircle.liftIoc a 0 F) n from rfl,
      fourierCoeff_liftIoc_eq]
    have gen : ∀ b (hb : 0 < b), b = a → fourierCoeffOn hb F n = fourierCoeffOn ha F n := by
      rintro b hb rfl; rfl
    exact gen _ _ (zero_add a)
  have hval : f t = F t := by
    show AddCircle.liftIoc a 0 F t = F t
    have hm := toIocMod_mem_Ioc ha 0 t
    have hcoe : ((toIocMod ha 0 t : ℝ) : AddCircle a) = (t : AddCircle a) := by
      rw [← self_sub_toIocDiv_zsmul]
      simp only [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_zsmul, AddCircle.coe_period,
        smul_zero, sub_zero]
    rw [← hcoe, AddCircle.liftIoc_coe_apply hm, ← self_sub_toIocDiv_zsmul, hper.sub_zsmul_eq]
  have hs' : Summable (fourierCoeff f) := by
    have : fourierCoeff f = fourierCoeffOn ha F := funext hcoef
    rw [this]; exact hs
  have := has_pointwise_sum_fourier_series_of_summable hs' (t : AddCircle a)
  rw [hval] at this
  simpa [hcoef] using this

/-- multiplier -/
noncomputable def mult (h : ℝ) (n : ℤ) : ℝ :=
  if n = 0 then 2 * (h / √2) else 2 * h * Real.sin (Real.pi * n / √2) / (Real.pi * n)

lemma mult_formula {h : ℝ} (hh : 0 < h) (n : ℤ) (t : ℝ) :
    ∫ x in (t - h/√2)..(t + h/√2), fourier n (x : AddCircle (2*h))
      = (mult h n : ℂ) * fourier n (t : AddCircle (2*h)) := by
  by_cases hn : n = 0
  · subst hn
    simp [mult]
    ring
  · simp only [mult, hn, if_false]
    simp_rw [fourier_coe_apply]
    set c : ℂ := Real.pi * Complex.I * n / h with hc
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    have hc0 : c ≠ 0 := by
      rw [hc]; exact div_ne_zero (mul_ne_zero (mul_ne_zero hpi Complex.I_ne_zero) hn') hh'
    have e : ∀ x : ℝ, 2 * Real.pi * Complex.I * n * x / ((2 * h : ℝ) : ℂ) = c * x := by
      intro x; rw [hc]; push_cast; field_simp
    simp_rw [e]
    rw [integral_exp_mul_complex hc0]
    set θ : ℝ := Real.pi * n / √2 with hθ
    have hs2 : (√2 : ℝ) ≠ 0 := by positivity
    have e1 : c * ((t + h / √2 : ℝ) : ℂ) = c * t + θ * Complex.I := by
      rw [hc, hθ]; push_cast; field_simp
    have e2 : c * ((t - h / √2 : ℝ) : ℂ) = c * t + (-θ : ℝ) * Complex.I := by
      rw [hc, hθ]; push_cast; field_simp; ring
    rw [e1, e2, Complex.exp_add, Complex.exp_add, Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg, hc]
    field_simp
    ring_nf

lemma mult_bound {h : ℝ} (hh : 0 < h) (n : ℤ) (hn : n ≠ 0) :
    2 * h / (3 * Real.pi * |(n:ℝ)|^2) ≤ |mult h n| := by
  simp only [mult, hn, if_false]
  have hd := dioph n hn
  have hn0 : (0:ℝ) < |(n:ℝ)| := by positivity
  rw [abs_div, abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos hh, abs_of_pos Real.pi_pos]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : 1 ≤ |Real.sin (Real.pi * n / √2)| * (3 * |(n:ℝ)|) := by
    rwa [div_le_iff₀ (by positivity)] at hd
  have hk := mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ 2 * h * Real.pi * |(n:ℝ)|)
  nlinarith

lemma mult_ne {h : ℝ} (hh : 0 < h) (n : ℤ) : mult h n ≠ 0 := by
  by_cases hn : n = 0
  · simp [mult, hn]; exact hh.ne'
  · intro h0
    have := mult_bound hh n hn
    rw [h0, abs_zero] at this
    have : 0 < 2 * h / (3 * Real.pi * |(n:ℝ)|^2) := by
      have : (0:ℝ) < |(n:ℝ)| := by positivity
      positivity
    linarith

lemma iter_fourier (a : ℝ) (D : ℂ) (n : ℤ) (k : ℕ) :
    iteratedDeriv k (fun t : ℝ => D * fourier n (t : AddCircle a))
      = fun t : ℝ => D * (2 * Real.pi * Complex.I * n / a)^k * fourier n (t : AddCircle a) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    ext t
    rw [((hasDerivAt_fourier a n t).const_mul (D * (2 * Real.pi * Complex.I * n / a)^k)).deriv]
    ring

lemma fourier_contDiff (a : ℝ) (D : ℂ) (n : ℤ) :
    ContDiff ℝ ∞ (fun t : ℝ => D * fourier n (t : AddCircle a)) := by
  simp_rw [fourier_coe_apply]
  apply contDiff_const.mul
  apply Complex.contDiff_exp.comp
  apply ContDiff.div_const
  exact contDiff_const.mul Complex.ofRealCLM.contDiff

lemma norm_iter_fourier {a : ℝ} (ha : 0 < a) (D : ℂ) (n : ℤ) (k : ℕ) (x : ℝ) :
    ‖iteratedFDeriv ℝ k (fun t : ℝ => D * fourier n (t : AddCircle a)) x‖
      = ‖D‖ * (2 * Real.pi * |(n:ℝ)| / a)^k := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iter_fourier, norm_mul, norm_mul,
    norm_fourier_coe, norm_pow, mul_one]
  congr 2
  rw [norm_div, norm_mul, norm_mul, norm_mul]
  simp [abs_of_pos Real.pi_pos, abs_of_pos ha, Complex.norm_intCast]

lemma solve_periodic {h : ℝ} (hh : 0 < h) (p : ℝ → ℝ) (hp : ContDiff ℝ ∞ p)
    (hper : Function.Periodic p (2*h)) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ Function.Periodic g (2*h) ∧ ∀ t, A (h/√2) g t = p t := by
  have ha : (0:ℝ) < 2*h := by positivity
  set P : ℝ → ℂ := fun t => (p t : ℂ) with hPdef
  have hP : ContDiff ℝ ∞ P := Complex.ofRealCLM.contDiff.comp hp
  have hPper : Function.Periodic P (2*h) := fun t => by simp [P, hper t]
  set c := fourierCoeffOn ha P with hcdef
  set d : ℤ → ℂ := fun n => c n / (mult h n : ℂ) with hddef
  have hd_bound : ∀ j : ℕ, ∃ C, ∀ n : ℤ, n ≠ 0 → ‖d n‖ ≤ C / |(n:ℝ)|^j := by
    intro j
    obtain ⟨C, hC⟩ := coeff_decay ha (j+2) P hP hPper
    refine ⟨C * (3 * Real.pi / (2*h)), fun n hn => ?_⟩
    have hm := mult_bound hh n hn
    have hn0 : (0:ℝ) < |(n:ℝ)| := by positivity
    simp only [d, norm_div, Complex.norm_real, Real.norm_eq_abs]
    have hC0 : 0 ≤ C / |(n:ℝ)|^(j+2) := le_trans (norm_nonneg _) (hC n hn)
    calc ‖c n‖ / |mult h n| ≤ (C / |(n:ℝ)|^(j+2)) / (2 * h / (3 * Real.pi * |(n:ℝ)|^2)) :=
          div_le_div₀ hC0 (hC n hn) (by positivity) hm
      _ = C * (3 * Real.pi / (2*h)) / |(n:ℝ)|^j := by field_simp; ring
  have hsum_v : ∀ k : ℕ, Summable (fun n : ℤ => ‖d n‖ * (2 * Real.pi * |(n:ℝ)| / (2*h))^k) := by
    intro k
    obtain ⟨C, hC⟩ := hd_bound (k+2)
    apply Summable.of_norm_bounded_eventually
      (g := fun n : ℤ => C * (2*Real.pi/(2*h))^k * (1 / (n:ℝ)^2))
    · exact (Real.summable_one_div_int_pow.mpr (by norm_num)).mul_left _
    · filter_upwards [eventually_cofinite_ne 0] with n hn
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hn0 : (0:ℝ) < |(n:ℝ)| := by positivity
      calc ‖d n‖ * (2 * Real.pi * |(n:ℝ)| / (2*h))^k
          ≤ C / |(n:ℝ)|^(k+2) * (2 * Real.pi * |(n:ℝ)| / (2*h))^k := by gcongr; exact hC n hn
        _ = C * (2*Real.pi/(2*h))^k * (1 / (n:ℝ)^2) := by
          rw [← sq_abs]; field_simp; ring
  have hc_sum : Summable c := by
    obtain ⟨C, hC⟩ := coeff_decay ha 2 P hP hPper
    apply Summable.of_norm_bounded_eventually (g := fun n : ℤ => C * (1 / (n:ℝ)^2))
    · exact (Real.summable_one_div_int_pow.mpr (by norm_num)).mul_left _
    · filter_upwards [eventually_cofinite_ne 0] with n hn
      have := hC n hn
      rw [sq_abs] at this
      simpa [div_eq_mul_inv] using this
  set u : ℤ → ℝ → ℂ := fun n t => d n * fourier n (t : AddCircle (2*h)) with hudef
  set G : ℝ → ℂ := fun t => ∑' n, u n t with hGdef
  have hG : ContDiff ℝ ∞ G := contDiff_tsum (fun n => fourier_contDiff _ _ _)
    (fun k _ => hsum_v k) (fun k n x _ => (norm_iter_fourier ha (d n) n k x).le)
  have hGper : Function.Periodic G (2*h) := by
    intro t; simp only [G, u]; congr 1; ext n; rw [AddCircle.coe_add_period]
  have hAG : ∀ t, ∫ x in (t - h/√2)..(t + h/√2), G x = P t := by
    intro t
    let f : ℤ → C(ℝ, ℂ) := fun n => ⟨u n, (fourier_contDiff _ _ _).continuous⟩
    have hs := intervalIntegral.hasSum_intervalIntegral_of_summable_norm
      (a := t - h/√2) (b := t + h/√2) (f := f) ?_
    · have e : ∀ n, ∫ x in (t - h/√2)..(t + h/√2), f n x
          = c n * fourier n (t : AddCircle (2*h)) := by
        intro n
        show ∫ x in (t - h/√2)..(t + h/√2), d n * fourier n (x : AddCircle (2*h)) = _
        rw [intervalIntegral.integral_const_mul, mult_formula hh]
        have := mult_ne hh n
        simp only [d]
        have : (mult h n : ℂ) ≠ 0 := by exact_mod_cast this
        field_simp
      simp_rw [e] at hs
      have h2 := fourier_inv ha P hP.continuous hPper hc_sum t
      exact hs.unique h2
    · apply (hsum_v 0).of_nonneg_of_le (fun _ => norm_nonneg _)
      intro n
      simp only [pow_zero, mul_one]
      apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
      intro x
      show ‖d n * fourier n (((x:ℝ)) : AddCircle (2*h))‖ ≤ ‖d n‖
      rw [norm_mul, norm_fourier_coe, mul_one]
  refine ⟨fun t => (G t).re, Complex.reCLM.contDiff.comp hG, fun t => by simp only [hGper t],
    fun t => ?_⟩
  unfold A
  have := Complex.reCLM.intervalIntegral_comp_comm (μ := volume) (a := t - h/√2) (b := t + h/√2)
    (hG.continuous.intervalIntegrable _ _)
  simp only [Complex.reCLM_apply] at this
  rw [this, hAG t]
  simp [P]

lemma bdd_mono {R R' : ℝ} {f : ℝ → ℝ} (h : Bdd R f) (hR : R ≤ R') : Bdd R' f :=
  fun x hx => h x (by linarith)

lemma per_summable {a R : ℝ} (ha : 0 < a) {ρ : ℝ → ℝ} (hρ : Bdd R ρ) (s : ℝ) :
    Summable (fun k : ℤ => ρ (s + k * a)) := by
  obtain ⟨S, hS⟩ := per_fin ha hρ (|s|)
  exact summable_of_ne_finset_zero (s := S) (fun k hk => hS k hk s le_rfl)

lemma decomp {h : ℝ} (hh : 0 < h) (ψ : ℝ → ℝ) (hψ : OMA.S_mo_27334.IsTest ψ) :
    ∃ φ1 φ2, OMA.S_mo_27334.IsTest φ1 ∧ OMA.S_mo_27334.IsTest φ2 ∧
      ∀ t, ψ t = A h φ1 t + A (h/√2) φ2 t := by
  have ha : (0:ℝ) < 2*h := by positivity
  have hb : (0:ℝ) ≤ h/√2 := by positivity
  obtain ⟨R, hR, hψR⟩ := bdd_of_hasCompactSupport hψ.2
  obtain ⟨g, hgs, hgp, hgA⟩ := solve_periodic hh (per (2*h) ψ) (per_contDiff ha hψR hψ.1)
    (per_periodic _ _)
  obtain ⟨χ, Rχ, hRχ, hχR, hχs, hχ1⟩ := exists_chi ha
  set φ2 : ℝ → ℝ := fun x => g x * χ x with hφ2
  have hφ2R : Bdd Rχ φ2 := fun x hx => by simp [φ2, hχR x hx]
  have hφ2s : ContDiff ℝ ∞ φ2 := hgs.mul hχs
  have hφ2per : ∀ s, per (2*h) φ2 s = g s := by
    intro s; rw [hφ2, per_mul hgp, hχ1, mul_one]
  set ρ : ℝ → ℝ := fun t => ψ t - A (h/√2) φ2 t with hρ
  have hAR : Bdd (Rχ + h/√2) (A (h/√2) φ2) := A_bdd hb hRχ hφ2R
  have hρR : Bdd (R + (Rχ + h/√2)) ρ := by
    intro x hx
    simp only [ρ]
    rw [bdd_mono hψR (by linarith) x hx, bdd_mono hAR (by linarith) x hx, sub_zero]
  have hρs : ContDiff ℝ ∞ ρ := hψ.1.sub (A_contDiff hφ2s)
  have hρper : ∀ s, per (2*h) ρ s = 0 := by
    intro s
    have e1 : per (2*h) ρ s = per (2*h) ψ s - per (2*h) (A (h/√2) φ2) s := by
      unfold per
      rw [← (per_summable ha hψR s).tsum_sub (per_summable ha hAR s)]
    rw [e1, per_A ha hb hφ2s.continuous hφ2R]
    have : A (h/√2) (per (2*h) φ2) s = A (h/√2) g s := by
      unfold A; congr 1; ext x; exact hφ2per x
    rw [this, hgA, sub_self]
  obtain ⟨φ1, hφ1, hφ1A⟩ := solve_A_of_per_zero ha (by positivity) hρs hρR hρper
  refine ⟨φ1, φ2, hφ1, ⟨hφ2s, hasCompactSupport_of_bdd hφ2R⟩, fun t => ?_⟩
  have e : (2*h)/2 = h := by ring
  rw [e] at hφ1A
  rw [hφ1A t]
  simp [ρ]

lemma ind_eq (h t τ : ℝ) :
    Set.indicator (Set.Icc (-h) h) (fun _ => (1:ℝ)) (τ - t)
      = Set.indicator (Set.Icc (t - h) (t + h)) (fun _ => (1:ℝ)) τ := by
  by_cases hm : τ - t ∈ Set.Icc (-h) h
  · have hm' : τ ∈ Set.Icc (t - h) (t + h) := ⟨by linarith [hm.1], by linarith [hm.2]⟩
    rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm']
  · have hm' : τ ∉ Set.Icc (t - h) (t + h) := fun h' => hm ⟨by linarith [h'.1], by linarith [h'.2]⟩
    rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm']

lemma ind_eq' (h t τ : ℝ) :
    Set.indicator (Set.Icc (-h) h) (fun _ => (1:ℝ)) (τ - t)
      = Set.indicator (Set.Icc (τ - h) (τ + h)) (fun _ => (1:ℝ)) t := by
  rw [ind_eq]
  by_cases hm : τ ∈ Set.Icc (t - h) (t + h)
  · have hm' : t ∈ Set.Icc (τ - h) (τ + h) := ⟨by linarith [hm.2], by linarith [hm.1]⟩
    rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm']
  · have hm' : t ∉ Set.Icc (τ - h) (τ + h) := fun h' => hm ⟨by linarith [h'.2], by linarith [h'.1]⟩
    rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm']

lemma int_ind (G : ℝ → ℝ) {u v : ℝ} (huv : u ≤ v) :
    ∫ τ, Set.indicator (Set.Icc u v) (fun _ => (1:ℝ)) τ * G τ = ∫ τ in u..v, G τ := by
  have : (fun τ => Set.indicator (Set.Icc u v) (fun _ => (1:ℝ)) τ * G τ)
      = Set.indicator (Set.Icc u v) G := by
    ext τ
    by_cases hm : τ ∈ Set.Icc u v
    · simp [Set.indicator_of_mem hm]
    · simp [Set.indicator_of_notMem hm]
  rw [this, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le huv]

lemma pairing {F : ℝ → ℝ} (hF : LocallyIntegrable F) {φ : ℝ → ℝ} (hc : Continuous φ)
    (hφ : HasCompactSupport φ) {h : ℝ} (hh : 0 < h) :
    ∫ t, φ t * ((1 / (2*h)) * ∫ τ in (t-h)..(t+h), F τ)
      = (1/(2*h)) * ∫ τ, F τ * A h φ τ := by
  obtain ⟨R, hR, hφR⟩ := bdd_of_hasCompactSupport hφ
  set I : ℝ → ℝ := Set.indicator (Set.Icc (-h) h) (fun _ => (1:ℝ)) with hI
  set K : ℝ → ℝ → ℝ := fun t τ => φ t * (I (τ - t) * F τ) with hK
  have hK1 : ∀ t, ∫ τ, K t τ = φ t * ∫ τ in (t-h)..(t+h), F τ := by
    intro t
    simp only [K, I]
    rw [integral_const_mul]
    congr 1
    simp_rw [ind_eq h t]
    exact int_ind F (by linarith)
  have hK2 : ∀ τ, ∫ t, K t τ = F τ * A h φ τ := by
    intro τ
    simp only [K, I]
    have : ∀ t, φ t * (Set.indicator (Set.Icc (-h) h) (fun _ => (1:ℝ)) (τ - t) * F τ)
        = (Set.indicator (Set.Icc (τ - h) (τ + h)) (fun _ => (1:ℝ)) t * φ t) * F τ := by
      intro t; rw [ind_eq']; ring
    simp_rw [this]
    rw [integral_mul_const, int_ind φ (by linarith), mul_comm]
    rfl
  have hint : Integrable (Function.uncurry K) (volume.prod volume) := by
    have hg1 : Integrable (fun t => |φ t|) volume :=
      (hc.abs).integrable_of_hasCompactSupport hφ.abs
    have hg2 : Integrable (Set.indicator (Set.Icc (-(R+h)) (R+h)) (fun τ => |F τ|)) volume := by
      rw [integrable_indicator_iff measurableSet_Icc]
      exact (hF.integrableOn_isCompact isCompact_Icc).norm
    refine (hg1.mul_prod hg2).mono' ?_ ?_
    · apply AEStronglyMeasurable.mul
      · exact hc.aestronglyMeasurable.comp_fst
      · apply AEStronglyMeasurable.mul
        · apply Measurable.aestronglyMeasurable
          exact (measurable_const.indicator measurableSet_Icc).comp
            (measurable_snd.sub measurable_fst)
        · exact hF.aestronglyMeasurable.comp_snd
    · refine Filter.Eventually.of_forall (fun z => ?_)
      obtain ⟨t, τ⟩ := z
      simp only [Function.uncurry_apply_pair, K, I, Real.norm_eq_abs]
      by_cases ht : R < |t|
      · rw [hφR t ht]; simp
      by_cases hm : τ - t ∈ Set.Icc (-h) h
      · have hτ : τ ∈ Set.Icc (-(R+h)) (R+h) := by
          have := abs_le.mp (not_lt.mp ht)
          exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
        rw [Set.indicator_of_mem hm, Set.indicator_of_mem hτ, one_mul, abs_mul]
      · rw [Set.indicator_of_notMem hm, zero_mul, mul_zero, abs_zero]
        exact mul_nonneg (abs_nonneg _) (Set.indicator_nonneg (fun _ _ => abs_nonneg _) _)
  have := integral_integral_swap hint
  simp only [hK1, hK2] at this
  rw [← this, ← integral_const_mul]
  congr 1; ext t; ring

lemma A_test {H : ℝ} (hH : 0 < H) {φ : ℝ → ℝ} (hφ : OMA.S_mo_27334.IsTest φ) :
    Continuous (A H φ) ∧ HasCompactSupport (A H φ) := by
  obtain ⟨R, hR, hφR⟩ := bdd_of_hasCompactSupport hφ.2
  exact ⟨(A_contDiff hφ.1).continuous, hasCompactSupport_of_bdd (A_bdd hH.le hR hφR)⟩

end OMA.S27334

theorem OMA.solution : type_of% @OMA.S_mo_27334.main := by
  intro f lam0 hf hRHS ψ hψ
  obtain ⟨U, hU, -⟩ := hRHS
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hU
  have hu0 : (0:ℝ) < u := hu
  set h := u / 2 with hhdef
  have hh : 0 < h := by positivity
  have hs2 : 1 < √2 := by
    rw [show (1:ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hb : 0 < h / √2 := by positivity
  have hbh : h / √2 < h := div_lt_self hh hs2
  have conv : ∀ H, 0 < H → H < u → ∀ φ, OMA.S_mo_27334.IsTest φ →
      Tendsto (fun l => ∫ τ, f l τ * OMA.S27334.A H φ τ) (𝓝[≠] lam0) (𝓝 (2 * H * U H φ)) := by
    intro H hH hHu φ hφ
    have := (hsub ⟨hH, hHu⟩ φ hφ).const_mul (2 * H)
    refine this.congr (fun l => ?_)
    rw [OMA.S27334.pairing (hf l) hφ.1.continuous hφ.2 hH]
    field_simp
  obtain ⟨φ1, φ2, hφ1, hφ2, hdec⟩ := OMA.S27334.decomp hh ψ hψ
  refine ⟨2 * h * U h φ1 + 2 * (h/√2) * U (h/√2) φ2, ?_⟩
  have h1 := conv h hh (by linarith) φ1 hφ1
  have h2 := conv (h/√2) hb (by linarith) φ2 hφ2
  refine (h1.add h2).congr (fun l => ?_)
  obtain ⟨c1, s1⟩ := OMA.S27334.A_test hh hφ1
  obtain ⟨c2, s2⟩ := OMA.S27334.A_test hb hφ2
  have i1 := (hf l).integrable_smul_right_of_hasCompactSupport c1 s1
  have i2 := (hf l).integrable_smul_right_of_hasCompactSupport c2 s2
  simp only [smul_eq_mul] at i1 i2
  rw [← integral_add i1 i2]
  congr 1; ext t
  rw [hdec t]; ring
