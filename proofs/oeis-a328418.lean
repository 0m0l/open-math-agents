import OMAStatements.S_oeis_a328418

/-!
# OEIS A328418: A328412 is unbounded

A328412(n) is the number of moduli `m` with `(Z/mZ)* ≅ C_2 × C_(2n)`. The entries A328417
(the indices of its records) and A328418 (the record values) state the same conjecture: there are
infinitely many records, that is, A328412 is unbounded.

Almost all of this file is COPIED. The merged proof proofs/oeis-a328417.lean of the companion
entry A328417 proves the unboundedness of A328412 as an intermediate theorem
(`unitGroupMult_unbounded_of_lp`, through a Landau–Page bound, primes in progressions and a
coprime-pair count) and then deduces that there are infinitely many records. The block below is
lines 2 to 6060 of that file, unchanged; its last 21 lines (the deduction of the record statement
and the solution line for A328417) are left out.

New in this file: only the last lines. The function `c` of the statement of A328418 is, by
definition, the copied `unitGroupMult`, so the copied theorem is the statement.
-/

-- ===== Copied block =====
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2833412018b05ee918168e6fb62de938663c18a3/proofs/oeis-a328417.lean#L2-L6060 (via LTS Wiki)
namespace OeisA328417
section
open Complex Filter Finset MeasureTheory Metric Set Topology
private lemma entire_factor_point {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {s₀ : ℂ} (hf₀ : f s₀ ≠ 0) (ρ : ℂ) :
    ∃ (k : ℕ) (g : ℂ → ℂ), Differentiable ℂ g ∧ g ρ ≠ 0 ∧
      (f ρ = 0 → 1 ≤ k) ∧ ∀ z : ℂ, f z = (z - ρ) ^ k * g z := by
  have hord : analyticOrderAt f ρ ≠ ⊤ :=
    AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected (fun z _ => hf.analyticAt z)
      isPreconnected_univ (mem_univ s₀) (mem_univ ρ)
      (((hf.analyticAt s₀).analyticOrderAt_eq_zero.mpr hf₀).trans_ne ENat.zero_ne_top)
  have hrec : ∀ (n : ℕ) (h : ℂ → ℂ), Differentiable ℂ h → analyticOrderAt h ρ = (n : ENat) →
      ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g ρ ≠ 0 ∧ ∀ z, h z = (z - ρ) ^ n * g z := by
    intro n; induction n with
    | zero =>
      exact fun h hh h0 => ⟨h, hh, (hh.analyticAt ρ).analyticOrderAt_eq_zero.mp (by simpa using h0),
        fun _ => by simp⟩
    | succ n ih =>
      intro h hh hn
      have hhρ : h ρ = 0 := by_contra fun hne =>
        Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
          (((hh.analyticAt ρ).analyticOrderAt_eq_zero.mpr hne).symm.trans hn).symm
      have hd : Differentiable ℂ (dslope h ρ) :=
        differentiableOn_univ.mp ((Complex.differentiableOn_dslope univ_mem).mpr hh.differentiableOn)
      have hfac : ∀ z, h z = (z - ρ) * dslope h ρ z := fun z => by
        simpa [hhρ, smul_eq_mul] using (sub_smul_dslope h ρ z).symm
      have h1 : (n.succ : ENat) = 1 + analyticOrderAt (dslope h ρ) ρ := by
        set d := dslope h ρ
        rw [← hn, show h = (fun z => z - ρ) * d from funext hfac,
          analyticOrderAt_mul (f := fun z => z - ρ) (g := d)
            ((analyticAt_id (𝕜 := ℂ)).sub analyticAt_const) (hd.analyticAt ρ),
          show analyticOrderAt (fun z : ℂ => z - ρ) ρ = 1 by have := analyticOrderAt_centeredMonomial (𝕜 := ℂ) (z₀ := ρ) (n := 1); simpa only [pow_one, Nat.cast_one] using this]
      have hod : analyticOrderAt (dslope h ρ) ρ = (n : ENat) := by
        cases hdo : analyticOrderAt (dslope h ρ) ρ with
        | top => simp [hdo] at h1
        | coe m => rw [hdo, add_comm] at h1; norm_cast at h1; exact congrArg Nat.cast (Nat.succ.inj h1.symm)
      obtain ⟨g, hgd, hg0, hgfac⟩ := ih (dslope h ρ) hd hod
      exact ⟨g, hgd, hg0, fun z => by rw [hfac z, hgfac z, pow_succ', mul_assoc]⟩
  obtain ⟨g, hgd, hgρ, hfg⟩ := hrec (analyticOrderNatAt f ρ) f hf (Nat.cast_analyticOrderNatAt hord).symm
  refine ⟨analyticOrderNatAt f ρ, g, hgd, hgρ, fun hfρ => Nat.pos_of_ne_zero fun hk0 => ?_, hfg⟩
  have h0 := hfg ρ; rw [hk0, pow_zero, one_mul, hfρ] at h0; exact hgρ h0.symm
private lemma entire_factor_closedBall {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {s₀ : ℂ} (hf₀ : f s₀ ≠ 0) (r : ℝ) :
    ∃ (Z : Finset ℂ) (g : ℂ → ℂ),
      (∀ ρ : ℂ, ρ ∈ Z ↔ ρ ∈ closedBall s₀ r ∧ f ρ = 0) ∧
      (∀ ρ ∈ Z, 1 ≤ analyticOrderNatAt f ρ) ∧ Differentiable ℂ g ∧
      (∀ z ∈ closedBall s₀ r, g z ≠ 0) ∧
      (∀ z : ℂ, f z = g z * ∏ ρ ∈ Z, (z - ρ) ^ analyticOrderNatAt f ρ) := by
  have hfin : ({z ∈ closedBall s₀ r | f z = 0}).Finite := by
    refine ((isCompact_closedBall s₀ r).inter_right
      (isClosed_singleton.preimage hf.continuous)).finite
      ⟨discreteTopology_iff_isOpen_singleton.mpr fun ⟨z, _⟩ => ?_⟩
    refine ((hf.analyticAt z).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun h0 =>
      hf₀ (AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (fun w _ => hf.analyticAt w)
        isPreconnected_univ (mem_univ z) h0 (mem_univ s₀))) |> fun hne => ?_
    obtain ⟨ε, hε, hU⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hne)
    exact isOpen_induced_iff.mpr ⟨ball z ε, isOpen_ball, Set.ext fun ⟨w, hw⟩ =>
      ⟨fun hwU => Subtype.ext (by_contra fun hwz => hU hwU hwz hw.2), fun h => by rw [mem_singleton_iff.mp h]; exact mem_ball_self hε⟩⟩
  have hrec : ∀ S : Finset ℂ, (∀ ρ ∈ S, f ρ = 0) → ∃ (m : ℂ → ℕ) (g : ℂ → ℂ),
      (∀ ρ ∈ S, 1 ≤ m ρ) ∧ Differentiable ℂ g ∧ (∀ ρ ∈ S, g ρ ≠ 0) ∧
      ∀ z, f z = g z * ∏ ρ ∈ S, (z - ρ) ^ m ρ := fun S => by
    induction S using Finset.induction_on with
    | empty => exact fun _ => ⟨fun _ => 0, f, by simp, hf, by simp, fun _ => by simp⟩
    | @insert a S haS ih =>
      intro hS
      obtain ⟨m, g, hm1, hgd, hgS, hfg⟩ := ih fun ρ hρ => hS ρ (mem_insert_of_mem hρ)
      have hga : g a = 0 := (mul_eq_zero.mp (hfg a ▸ hS a (mem_insert_self a S))).resolve_right
        (prod_ne_zero_iff.mpr fun ρ hρ => pow_ne_zero _ (sub_ne_zero.mpr fun h => haS (by rwa [h])))
      obtain ⟨k, g₁, hg₁d, hg₁a, hk1, hgg₁⟩ :=
        entire_factor_point hgd (fun h0 => hf₀ (by rw [hfg s₀, h0, zero_mul])) a
      refine ⟨Function.update m a k, g₁, fun ρ hρ => ?_, hg₁d, fun ρ hρ => ?_, fun z => ?_⟩
      · rcases mem_insert.mp hρ with rfl | h
        · simpa using hk1 hga
        · simpa [ne_of_mem_of_not_mem h haS] using hm1 ρ h
      · rcases mem_insert.mp hρ with rfl | h
        · exact hg₁a
        · exact fun h0 => hgS ρ h (by rw [hgg₁ ρ, h0, mul_zero])
      · rw [hfg z, hgg₁ z, prod_insert haS, Function.update_self, show ∏ ρ ∈ S,
          (z - ρ) ^ Function.update m a k ρ = ∏ ρ ∈ S, (z - ρ) ^ m ρ from prod_congr rfl fun ρ hρ => by
            rw [Function.update_of_ne (ne_of_mem_of_not_mem hρ haS)]]; ring
  set Z := hfin.toFinset
  have hZm : ∀ ρ, ρ ∈ Z ↔ ρ ∈ closedBall s₀ r ∧ f ρ = 0 := fun _ => Set.Finite.mem_toFinset _
  obtain ⟨m, g, hm1, hgd, hgZ, hfg⟩ := hrec Z fun ρ hρ => ((hZm ρ).mp hρ).2
  have hmeq : ∀ ρ ∈ Z, m ρ = analyticOrderNatAt f ρ := fun ρ hρ => by
    let h₂ : ℂ → ℂ := fun z => g z * ∏ u ∈ Z.erase ρ, (z - u) ^ m u
    have hd₂ : Differentiable ℂ (fun z => ∏ u ∈ Z.erase ρ, (z - u) ^ m u) := fun z => by
      have hp := (Z.erase ρ).prod_induction (fun u (w : ℂ) => (w - u) ^ m u)
        (fun q : ℂ → ℂ => DifferentiableAt ℂ q z) (fun _ _ a b => a.mul b)
        (differentiableAt_const 1) fun u _ => (differentiableAt_fun_id.sub_const u).pow (m u)
      simpa only [Finset.prod_fn] using hp
    have hh₂ : AnalyticAt ℂ h₂ ρ := (hgd.analyticAt ρ).mul (hd₂.analyticAt ρ)
    have hnz : h₂ ρ ≠ 0 := mul_ne_zero (hgZ ρ hρ) (prod_ne_zero_iff.mpr fun u hu =>
      pow_ne_zero _ (sub_ne_zero.mpr (ne_of_mem_erase hu).symm))
    have hord : analyticOrderAt f ρ = (m ρ : ENat) := by
      rw [show f = (fun z => (z - ρ) ^ m ρ) * h₂ from funext fun z => by
          simp only [Pi.mul_apply, h₂, hfg z, ← mul_prod_erase Z _ hρ]; ring,
        analyticOrderAt_mul (f := fun z => (z - ρ) ^ m ρ) (g := h₂)
          (((analyticAt_id (𝕜 := ℂ)).sub analyticAt_const).pow (m ρ)) hh₂,
        show analyticOrderAt (fun z : ℂ => (z - ρ) ^ m ρ) ρ = (m ρ : ENat) from analyticOrderAt_centeredMonomial (𝕜 := ℂ) (z₀ := ρ) (n := m ρ), hh₂.analyticOrderAt_eq_zero.mpr hnz, add_zero]
    exact Nat.cast_injective ((Nat.cast_analyticOrderNatAt (hord ▸ ENat.natCast_ne_top _)).trans hord).symm
  exact ⟨Z, g, hZm, fun ρ hρ => hmeq ρ hρ ▸ hm1 ρ hρ, hgd,
    fun z hz h0 => hgZ z ((hZm z).mpr ⟨hz, by rw [hfg z, h0, zero_mul]⟩) h0,
    fun z => (hfg z).trans (congrArg (g z * ·) (prod_congr rfl fun ρ hρ => by rw [hmeq ρ hρ]))⟩
private lemma logDeriv_le_of_nonvanishing_ball {g : ℂ → ℂ} {s₀ : ℂ} {r B : ℝ}
    (hr : 0 < r) (hB : 0 < B) (hg : Differentiable ℂ g) (hgnz : ∀ z ∈ ball s₀ r, g z ≠ 0)
    (hbound : ∀ z ∈ ball s₀ r, ‖g z‖ ≤ ‖g s₀‖ * Real.exp B) :
    ∀ z ∈ closedBall s₀ (r / 2), ‖deriv g z / g z‖ ≤ 24 * B / r := by
  obtain ⟨H, hH₀, hH⟩ := (hg.deriv.differentiableOn.div hg.differentiableOn hgnz)
    |>.isExactOn_ball.with_val_at s₀ 0
  have hHd : DifferentiableOn ℂ H (ball s₀ r) := fun z hz =>
    (hH z hz).differentiableAt.differentiableWithinAt
  have hφ' : ∀ z ∈ ball s₀ r, HasDerivAt (fun w => g w * Complex.exp (-H w)) 0 z := fun z hz => by
    have h0 : deriv g z * Complex.exp (-H z) +
        g z * (Complex.exp (-H z) * -(deriv g z / g z)) = 0 := by
      rw [mul_neg, mul_neg, mul_left_comm (g z), mul_div_cancel₀ _ (hgnz z hz),
        mul_comm (Complex.exp _), add_neg_cancel]
    exact h0 ▸ (hg z).hasDerivAt.mul ((hH z hz).neg.cexp)
  have hHre : ∀ z ∈ ball s₀ r, (H z).re ≤ B := fun z hz => by
    have hc := Convex.is_const_of_fderivWithin_eq_zero (𝕜 := ℂ) (convex_ball s₀ r)
      (fun w hw => (hφ' w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => by rw [(hφ' w hw).hasFDerivAt.hasFDerivWithinAt.fderivWithin
        (isOpen_ball.uniqueDiffWithinAt hw)]; ext; simp) hz (mem_ball_self hr)
    have hid : g z = g s₀ * Complex.exp (H z) := by
      simpa [mul_assoc, ← Complex.exp_add, hH₀] using congrArg (· * Complex.exp (H z)) hc
    exact Real.exp_le_exp.mp (le_of_mul_le_mul_left
      (by simpa only [hid, norm_mul, Complex.norm_exp] using hbound z hz)
      (norm_pos_iff.mpr (hgnz s₀ (mem_ball_self hr))))
  intro z hz
  have hzr : z ∈ ball s₀ r := mem_ball.mpr (lt_of_le_of_lt (mem_closedBall.mp hz) (half_lt_self hr))
  rw [show deriv g z / g z = (deriv g / g) z from rfl, ← (hH z hzr).deriv]
  have hr4 : 0 < r / 4 := div_pos hr (by norm_num)
  have hsub : closure (ball z (r / 4)) ⊆ ball s₀ r := by
    rw [closure_ball z hr4.ne']; exact fun u hu => mem_ball.mpr
      ((dist_triangle u z s₀).trans_lt (by linarith only [mem_closedBall.mp hu, mem_closedBall.mp hz, hr]))
  refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr4 (C := 6 * B)
    (hHd.mono hsub).diffContOnCl fun u hu => ?_).trans_eq (by ring)
  have hd : ‖u - s₀‖ ≤ 3 * r / 4 := (dist_eq_norm u s₀).symm.trans_le
    ((dist_triangle u z s₀).trans (by linarith only [(mem_sphere.mp hu).le, mem_closedBall.mp hz]))
  have hbc := Complex.borelCaratheodory_zero hB
    (hHd.comp (differentiableOn_id.const_add s₀) fun w hw => by simpa [mem_ball, dist_eq_norm] using hw)
    (fun w hw => hHre (s₀ + w) (by simpa [mem_ball, dist_eq_norm] using hw)) hr
    (mem_ball_zero_iff.mpr (by linarith only [hd, hr])) (by simp [hH₀])
  dsimp only [Function.comp_apply, id_eq] at hbc; rw [add_sub_cancel] at hbc
  exact hbc.trans ((div_le_iff₀ (by linarith only [hd, hr])).mpr
    (by nlinarith only [hd, hr, hB, norm_nonneg (u - s₀)]))
private lemma hadamard_landau_logDeriv {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {s₀ : ℂ} (hf₀ : f s₀ ≠ 0) {R B : ℝ} (hR : 0 < R) (hB : 0 < B)
    (hbound : ∀ z ∈ sphere s₀ R, ‖f z‖ ≤ ‖f s₀‖ * Real.exp B) :
    ∃ Z : Finset ℂ,
      (∀ ρ : ℂ, ρ ∈ Z ↔ ρ ∈ closedBall s₀ (R / 2) ∧ f ρ = 0) ∧
      (∀ ρ ∈ Z, 1 ≤ analyticOrderNatAt f ρ) ∧
      ∀ z ∈ closedBall s₀ (R / 4), f z ≠ 0 →
        ‖-deriv f z / f z + ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (z - ρ)‖ ≤
          48 * B / R := by
  obtain ⟨Z, g, hZ, hm1, hgd, hgnz, hfg⟩ := entire_factor_closedBall hf hf₀ (R / 2)
  have hpp : 0 < ∏ ρ ∈ Z, ‖s₀ - ρ‖ ^ analyticOrderNatAt f ρ :=
    prod_pos fun ρ hρ => pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr fun h =>
      hf₀ (by rw [h]; exact ((hZ ρ).mp hρ).2))) _
  have hgs : ∀ z ∈ sphere s₀ R, ‖g z‖ ≤ ‖g s₀‖ * Real.exp B := fun z hz => by
    have hple : ∏ ρ ∈ Z, ‖s₀ - ρ‖ ^ analyticOrderNatAt f ρ ≤
        ∏ ρ ∈ Z, ‖z - ρ‖ ^ analyticOrderNatAt f ρ :=
      prod_le_prod (fun _ _ => by positivity) fun ρ hρ => pow_le_pow_left₀ (norm_nonneg _) (by
        have h1 : ‖ρ - s₀‖ ≤ R / 2 := by simpa [mem_closedBall, dist_eq_norm] using ((hZ ρ).mp hρ).1
        have h2 : ‖z - s₀‖ = R := by simpa [mem_sphere, dist_eq_norm] using hz
        have h3 : ‖z - s₀‖ - ‖ρ - s₀‖ ≤ ‖z - ρ‖ := by simpa using norm_sub_norm_le (z - s₀) (ρ - s₀)
        rw [norm_sub_rev s₀ ρ]; linarith only [h1, h2, h3]) _
    refine le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_left hple (norm_nonneg _)).trans ?_) hpp
    exact (by simp [hfg z, norm_prod] : _ = ‖f z‖).trans_le ((hbound z hz).trans_eq (by simp [hfg s₀, norm_prod]; ring))
  have hgld := logDeriv_le_of_nonvanishing_ball (half_pos hR) hB hgd
    (fun z hz => hgnz z (ball_subset_closedBall hz)) fun z hz =>
      Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hgd.diffContOnCl
        (fun u hu => hgs u (by rwa [frontier_ball s₀ hR.ne'] at hu))
        (subset_closure (ball_subset_ball (half_le_self hR.le) hz))
  refine ⟨Z, hZ, hm1, fun z hz hfz => ?_⟩
  have hgz : g z ≠ 0 := hgnz z (closedBall_subset_closedBall (by linarith only [hR]) hz)
  have hpnz : ∀ ρ ∈ Z, z - ρ ≠ 0 := fun ρ hρ h => hfz (sub_eq_zero.mp h ▸ ((hZ ρ).mp hρ).2)
  let P : ℂ → ℂ := fun w => ∏ ρ ∈ Z, (w - ρ) ^ analyticOrderNatAt f ρ
  have hPd : DifferentiableAt ℂ P z := by
    have hp := Z.prod_induction (fun ρ (w : ℂ) => (w - ρ) ^ analyticOrderNatAt f ρ)
      (fun h : ℂ → ℂ => DifferentiableAt ℂ h z) (fun _ _ a b => a.mul b)
      (differentiableAt_const 1) fun ρ _ => (differentiableAt_fun_id.sub_const ρ).pow _
    simpa only [P, Finset.prod_fn] using hp
  have h1 : logDeriv f z = logDeriv g z + ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (z - ρ) := by
    have h1a : logDeriv f z = logDeriv g z + logDeriv P z := by
      rw [show f = g * P from funext hfg]
      exact logDeriv_mul z hgz (prod_ne_zero_iff.mpr fun ρ hρ => pow_ne_zero _ (hpnz ρ hρ)) (hgd z) hPd
    rw [h1a,
      logDeriv_prod (s := Z) (x := z) (f := fun ρ w => (w - ρ) ^ analyticOrderNatAt f ρ)
        (fun ρ hρ => pow_ne_zero _ (hpnz ρ hρ))
        fun ρ _ => (differentiableAt_fun_id.sub_const ρ).pow _]
    refine congrArg (logDeriv g z + ·) (sum_congr rfl fun ρ hρ => ?_)
    have hd : HasDerivAt (fun w : ℂ => (w - ρ) ^ analyticOrderNatAt f ρ) ((analyticOrderNatAt f ρ : ℂ) * (z - ρ) ^ (analyticOrderNatAt f ρ - 1) * 1) z := ((hasDerivAt_id z).sub_const ρ).pow _
    rw [logDeriv_apply, hd.deriv, mul_one]
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp (hm1 ρ hρ))
    rw [hk, Nat.succ_sub_one, pow_succ, mul_div_assoc, div_mul_eq_div_div,
      div_self (pow_ne_zero k (hpnz ρ hρ)), mul_one_div]
  simp only [logDeriv_apply] at h1
  rw [show -deriv f z / f z + ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (z - ρ) = -(deriv g z / g z)
    by rw [neg_div, h1]; ring, norm_neg]
  exact (hgld z (by rwa [div_div, show (2 : ℝ) * 2 = 4 by norm_num])).trans_eq (by ring)
private lemma differentiableOn_and_bound_integral_Ioi {A : ℝ → ℂ} {K : ℝ} (hK : 0 ≤ K)
    (hmeas : AEStronglyMeasurable A (volume.restrict (Ioi (1 : ℝ))))
    (hA : ∀ t : ℝ, 1 < t → ‖A t‖ ≤ K) :
    DifferentiableOn ℂ (fun s : ℂ => ∫ t in Ioi (1 : ℝ), A t * (t : ℂ) ^ (-(s + 1)))
      {s : ℂ | 0 < s.re} ∧
    ∀ s : ℂ, (1 : ℝ) / 2 ≤ s.re →
      ‖∫ t in Ioi (1 : ℝ), A t * (t : ℂ) ^ (-(s + 1))‖ ≤ 2 * K := by
  have hnc : ∀ (s : ℂ) {t : ℝ}, 1 < t → ‖(t : ℂ) ^ (-(s + 1))‖ = t ^ (-(s.re + 1)) := fun s {t} ht => by
    simp [norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht)]
  have hcm : ∀ s : ℂ, AEStronglyMeasurable (fun t : ℝ => A t * (t : ℂ) ^ (-(s + 1)))
      (volume.restrict (Ioi 1)) := fun s => hmeas.mul (ContinuousOn.aestronglyMeasurable
    (fun t (ht : 1 < t) => (continuousAt_ofReal_cpow_const t (-(s + 1))
      (Or.inr (zero_lt_one.trans ht).ne')).continuousWithinAt) measurableSet_Ioi)
  have hint : ∀ s : ℂ, 0 < s.re →
      IntegrableOn (fun t : ℝ => A t * (t : ℂ) ^ (-(s + 1))) (Ioi 1) := fun s hs =>
    ((integrableOn_Ioi_rpow_of_lt (show -(s.re + 1) < -1 by linarith only [hs]) zero_lt_one).const_mul K).mono' (hcm s)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
          rw [norm_mul, hnc s ht]
          exact mul_le_mul_of_nonneg_right (hA t ht) (Real.rpow_nonneg (zero_le_one.trans ht.le) _))
  refine ⟨fun s₀ (hs₀ : 0 < s₀.re) => ?_, fun s hs => ?_⟩
  · set ε : ℝ := s₀.re / 2
    have hε : 0 < ε := half_pos hs₀
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := ball s₀ ε)
      (F' := fun s t => A t * (-(Complex.log (t : ℂ) * (t : ℂ) ^ (-(s + 1)))))
      (bound := fun t => K * (2 / ε) * t ^ (-(1 + ε / 2)))
      (ball_mem_nhds s₀ hε) (Eventually.of_forall hcm) (hint s₀ hs₀)
      (hmeas.mul (ContinuousOn.aestronglyMeasurable (fun t (ht : 1 < t) =>
        (((Complex.continuous_ofReal.continuousAt.comp
          (Real.continuousAt_log (zero_lt_one.trans ht).ne')).congr
          (by filter_upwards [lt_mem_nhds (zero_lt_one.trans ht)] with u hu
              exact Complex.ofReal_log hu.le)).mul (continuousAt_ofReal_cpow_const t (-(s₀ + 1))
          (Or.inr (zero_lt_one.trans ht).ne'))).neg.continuousWithinAt) measurableSet_Ioi)) ?_
      ((integrableOn_Ioi_rpow_of_lt (show -(1 + ε / 2) < -1 by linarith only [hε]) zero_lt_one).const_mul _) ?_).2
      |>.differentiableAt.differentiableWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t) s hs
      have ht0 : 0 < t := zero_lt_one.trans ht
      have hsre : ε ≤ s.re := by
        have := (abs_lt.mp ((Complex.abs_re_le_norm (s - s₀)).trans_lt
          (by simpa [dist_eq_norm] using mem_ball.mp hs))).1
        rw [sub_re] at this; dsimp only [ε] at this ⊢; linarith only [this]
      have hlg : Real.log t ≤ (2 / ε) * t ^ (ε / 2) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hε, Real.rpow_def_of_pos ht0]
        linarith only [Real.add_one_le_exp (Real.log t * (ε / 2))]
      rw [norm_mul, norm_neg, norm_mul, ← Complex.ofReal_log ht0.le, Complex.norm_real,
        Real.norm_of_nonneg (Real.log_nonneg ht.le), hnc s ht,
        show -(1 + ε / 2) = ε / 2 + -(ε + 1) by ring, Real.rpow_add ht0]
      exact (mul_le_mul (hA t ht) (mul_le_mul hlg
        (Real.rpow_le_rpow_of_exponent_le ht.le (show -(s.re + 1) ≤ -(ε + 1) by linarith only [hsre]))
        (Real.rpow_nonneg ht0.le _) (by positivity))
        (mul_nonneg (Real.log_nonneg ht.le) (Real.rpow_nonneg ht0.le _)) hK).trans_eq (by ring)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t) s _
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        (((hasDerivAt_id s).add_const 1).neg.const_cpow
          (Or.inl (ofReal_ne_zero.mpr (zero_lt_one.trans ht).ne'))).const_mul (A t)
  · refine ((norm_integral_le_integral_norm _).trans (setIntegral_mono_on
      (hint s (by linarith only [hs])).norm
      ((integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 : ℝ) / 2 < -1) zero_lt_one).const_mul K)
      measurableSet_Ioi fun t (ht : 1 < t) => ?_)).trans_eq ?_
    · rw [norm_mul, hnc s ht]
      exact mul_le_mul (hA t ht) (Real.rpow_le_rpow_of_exponent_le ht.le (by linarith only [hs]))
        (Real.rpow_nonneg (zero_le_one.trans ht.le) _) hK
    · rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]; ring
private lemma norm_LFunction_le {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {χ : DirichletCharacter ℂ d} (hχ : χ ≠ 1) {s : ℂ}
    (hs₁ : (1 : ℝ) / 2 ≤ s.re) (hs₂ : s.re ≤ 3) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ 2 * (d : ℝ) * (|s.im| + 4) := by
  have hsum : ∀ n : ℕ, ‖∑ k ∈ Finset.Icc 1 n, χ k‖ ≤ (d : ℝ) := fun n => by
    have hfull : ∀ q : ℕ, ∑ k ∈ range d, χ (d * q + k : ℕ) = 0 := fun q =>
      (sum_congr rfl fun k _ => by simp : _ = ∑ k ∈ range d, χ (k : ZMod d)).trans
        ((Finset.sum_bij (s := Finset.range d) (t := Finset.univ) (fun k _ => (k : ZMod d)) (fun _ _ => mem_univ _)
          (fun a ha b hb (h : (a : ZMod d) = (b : ZMod d)) => (ZMod.val_natCast_of_lt (mem_range.mp ha)).symm.trans ((congrArg ZMod.val h).trans (ZMod.val_natCast_of_lt (mem_range.mp hb))))
          (fun x _ => ⟨x.val, mem_range.mpr x.val_lt, x.natCast_zmod_val⟩)
          fun _ _ => rfl).trans (χ.sum_eq_zero_of_ne_one hχ))
    have hblk : ∀ q : ℕ, ∑ k ∈ range (d * q), χ (k : ℕ) = 0 := fun q => by
      induction q with
      | zero => simp
      | succ q ih => rw [Nat.mul_succ, sum_range_add, ih, zero_add, hfull q]
    rw [show Finset.Icc 1 n = (range (n + 1)).erase 0 by ext k; simp [Nat.one_le_iff_ne_zero],
      sum_erase _ (by simp [χ.map_zero' (by omega : d ≠ 1)]),
      ← Nat.div_add_mod (n + 1) d, sum_range_add, hblk, zero_add]
    exact ((norm_sum_le _ _).trans (sum_le_card_nsmul _ _ 1 fun _ _ => χ.norm_le_one _)).trans
      (by simpa using (Nat.mod_lt (n + 1) (by omega)).le)
  let A : ℝ → ℂ := fun t => ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ k
  obtain ⟨hJd, hJb⟩ := differentiableOn_and_bound_integral_Ioi (Nat.cast_nonneg d)
    (((measurable_from_nat (f := fun n => ∑ k ∈ Finset.Icc 1 n, χ k)).comp
      measurable_id.nat_floor).aestronglyMeasurable) fun t _ => hsum ⌊t⌋₊
  have hUo : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have heq : DirichletCharacter.LFunction χ s =
      s * ∫ t in Ioi (1 : ℝ), A t * (t : ℂ) ^ (-(s + 1)) :=
    ((DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd hUo)
      |>.eqOn_of_preconnected_of_eventuallyEq ((differentiableOn_id.mul hJd).analyticOnNhd hUo)
      (convex_halfSpace_re_gt 0).isPreconnected (by norm_num : (0 : ℝ) < (2 : ℂ).re)
      (by filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
            (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with w (hw : 1 < w.re)
          exact (χ.LFunction_eq_LSeries hw).trans (LSeries_eq_mul_integral (fun n => χ n) le_rfl
            (zero_lt_one.trans hw) (χ.LSeriesSummable_of_one_lt_re hw)
            (Asymptotics.IsBigO.of_bound (d : ℝ) (Eventually.of_forall fun n => by simpa using hsum n))))
      (by linarith only [hs₁] : 0 < s.re)
  rw [heq, norm_mul, mul_comm (2 * (d : ℝ))]
  exact mul_le_mul ((Complex.norm_le_abs_re_add_abs_im s).trans
    (by rw [abs_of_pos (by linarith only [hs₁])]; linarith only [hs₂]))
    (hJb s hs₁) (norm_nonneg _) (by linarith only [abs_nonneg s.im])
private lemma riemannZeta₁_eq_euler_maclaurin :
    (∀ s : ℂ, 0 < s.re → riemannZeta₁ s = s - (s - 1) * s *
      ∫ t in Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) ∧
    ∀ s : ℂ, (1 : ℝ) / 2 ≤ s.re →
      ‖∫ t in Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖ ≤ 2 := by
  let A : ℝ → ℂ := fun t => ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ)
  have hm : AEStronglyMeasurable A (volume.restrict (Ioi 1)) :=
    (Complex.measurable_ofReal.comp (measurable_id.sub
      (measurable_from_nat.comp measurable_id.nat_floor))).aestronglyMeasurable
  have hb : ∀ t : ℝ, 1 < t → ‖A t‖ ≤ 1 := fun t ht => by
    rw [Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (Nat.floor_le (by linarith only [ht])))]
    linarith only [Nat.lt_floor_add_one t]
  obtain ⟨hJd, hJb⟩ := differentiableOn_and_bound_integral_Ioi zero_le_one hm hb
  have hUo : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  refine ⟨fun s hs => (differentiable_riemannZeta₁.differentiableOn.analyticOnNhd hUo)
    |>.eqOn_of_preconnected_of_eventuallyEq ((differentiableOn_id.sub
      (((differentiableOn_id.sub (differentiableOn_const 1)).mul differentiableOn_id).mul hJd))
      |>.analyticOnNhd hUo) (convex_halfSpace_re_gt 0).isPreconnected
      (by norm_num : (0 : ℝ) < (2 : ℂ).re) ?_ hs, fun s hs => by simpa only [mul_one] using hJb s hs⟩
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with w (hw : 1 < w.re)
  have hw1 : w ≠ 1 := fun h => by simp [h] at hw
  have hsub : w - 1 ≠ 0 := sub_ne_zero.mpr hw1
  have hAi : IntegrableOn (fun t : ℝ => A t * (t : ℂ) ^ (-(w + 1))) (Ioi 1) :=
    ((integrableOn_Ioi_rpow_of_lt (by linarith only [hw] : -(w.re + 1) < -1)
      zero_lt_one).const_mul 1).mono'
      (hm.mul (ContinuousOn.aestronglyMeasurable (fun t (ht : 1 < t) =>
        (continuousAt_ofReal_cpow_const t (-(w + 1))
          (Or.inr (zero_lt_one.trans ht).ne')).continuousWithinAt) measurableSet_Ioi))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
          rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht)]
          simpa using mul_le_mul_of_nonneg_right (hb t ht) (Real.rpow_nonneg (by linarith only [ht]) _))
  calc riemannZeta₁ w = (w - 1) * riemannZeta w := by
        rw [riemannZeta_eq_inv_sub_mul hw1, ← mul_assoc, mul_inv_cancel₀ hsub, one_mul]
    _ = (w - 1) * (w * ∫ t in Ioi (1 : ℝ),
          ((t : ℂ) ^ (-w) - A t * (t : ℂ) ^ (-(w + 1)))) := by
        rw [← LSeries_one_eq_riemannZeta hw, LSeries_eq_mul_integral (1 : ℕ → ℂ) zero_le_one hw
          (LSeriesSummable_one_iff.mpr hw)
          (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun n : ℕ => by simp))]
        congr 2; refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 1 < t) => ?_
        have htne : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (zero_lt_one.trans ht).ne'
        have hcp : (t : ℂ) * (t : ℂ) ^ (-(w + 1)) = (t : ℂ) ^ (-w) := by
          rw [show -(w + 1) = -w - 1 by ring, cpow_sub _ _ htne, cpow_one, mul_div_cancel₀ _ htne]
        simp only [Pi.one_apply, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
          mul_one, A, ofReal_sub, ofReal_natCast, sub_mul, hcp]; ring
    _ = _ := by
        rw [integral_sub (integrableOn_Ioi_cpow_of_lt (by simp; linarith only [hw]) zero_lt_one) hAi,
          integral_Ioi_cpow_of_lt (by simp; linarith only [hw]) zero_lt_one, ofReal_one, one_cpow,
          show -w + 1 = -(w - 1) by ring, neg_div_neg_eq]; dsimp only [Pi.sub_apply, Pi.mul_apply, id_eq]; field_simp [hsub]
private lemma norm_riemannZeta₁_le {s : ℂ} (hs₁ : (1 : ℝ) / 2 ≤ s.re) (hs₂ : s.re ≤ 3) :
    ‖riemannZeta₁ s‖ ≤ 3 * (|s.im| + 4) ^ (2 : ℕ) := by
  obtain ⟨hrep, hbnd⟩ := riemannZeta₁_eq_euler_maclaurin
  rw [hrep s (by linarith only [hs₁])]
  have hsn : ‖s‖ ≤ |s.im| + 4 := (Complex.norm_le_abs_re_add_abs_im s).trans
    (by rw [abs_of_pos (by linarith only [hs₁])]; linarith only [hs₂])
  have hs1 : ‖s - 1‖ ≤ |s.im| + 4 := (Complex.norm_le_abs_re_add_abs_im (s - 1)).trans
    (by simp only [sub_re, one_re, sub_im, one_im, sub_zero]
        linarith only [(abs_le.mpr ⟨by linarith only [hs₁], by linarith only [hs₂]⟩ : |s.re - 1| ≤ 2)])
  have hm := mul_le_mul (mul_le_mul hs1 hsn (norm_nonneg _) (by linarith only [abs_nonneg s.im]))
    (hbnd s hs₁) (norm_nonneg _) (by positivity)
  exact ((norm_sub_le _ _).trans (by rw [norm_mul, norm_mul]; exact add_le_add hsn hm)).trans
    (show (|s.im| + 4) + (|s.im| + 4) * (|s.im| + 4) * 2 ≤ 3 * (|s.im| + 4) ^ 2 by nlinarith only [abs_nonneg s.im])
private lemma norm_LFunction_ge_of_one_lt_re {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    {s : ℂ} (hs₁ : 1 < s.re) (hs₂ : s.re ≤ 2) :
    (s.re - 1) / 6 ≤ ‖DirichletCharacter.LFunction χ s‖ := by
  have hre : 1 < (s.re : ℂ).re := by simpa using hs₁
  have hζle : ‖riemannZeta (s.re : ℂ)‖ ≤ 6 / (s.re - 1) := by
    obtain ⟨hrep, hbnd⟩ := riemannZeta₁_eq_euler_maclaurin
    have h1 : ‖riemannZeta₁ (s.re : ℂ)‖ ≤ 6 := by
      rw [hrep _ (by simp; linarith only [hs₁])]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith only [hs₁]),
        show (s.re : ℂ) - 1 = ((s.re - 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_of_nonneg (by linarith only [hs₁])]
      set J := ∫ t in Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-((s.re : ℂ) + 1))
      have hJ : ‖J‖ ≤ 2 := hbnd (s.re : ℂ) (by simp; linarith only [hs₁])
      have : (s.re - 1) * s.re ≤ 2 := by nlinarith only [hs₁, hs₂]
      nlinarith only [hs₂, hJ, this, norm_nonneg J]
    rw [le_div_iff₀ (sub_pos.mpr hs₁), riemannZeta_eq_inv_sub_mul (ofReal_ne_one.mpr hs₁.ne'),
      norm_mul, norm_inv, show (s.re : ℂ) - 1 = ((s.re - 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (sub_pos.mpr hs₁).le,
      mul_right_comm, inv_mul_cancel₀ (sub_pos.mpr hs₁).ne', one_mul]
    exact h1
  let μc : ℕ → ℂ := fun n => (ArithmeticFunction.moebius n : ℂ)
  have hsμ := (χ.LSeriesSummable_mul (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs₁)).norm
  have hinv : ‖LSeries ((fun m : ℕ => χ m) * μc) s‖ ≤ 6 / (s.re - 1) := by
    refine ((norm_tsum_le_tsum_norm hsμ).trans (hsμ.tsum_le_tsum (fun n => ?_)
      (LSeriesSummable_one_iff.mpr hre).norm)).trans (le_trans (le_of_eq ?_) hζle)
    · rcases eq_or_ne n 0 with rfl | hn
      · simp
      · simp only [LSeries.term_of_ne_zero hn, Pi.mul_apply, Pi.one_apply, norm_div, norm_mul,
          norm_one, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), ofReal_re]
        exact div_le_div_of_nonneg_right ((mul_le_mul (χ.norm_le_one _)
          (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one) (norm_nonneg _) zero_le_one)
          |>.trans_eq (one_mul 1)) (by positivity)
    · have h1 : ∑' n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) (s.re : ℂ) n‖ = (riemannZeta (s.re : ℂ)).re := by
        rw [← LSeries_one_eq_riemannZeta hre, LSeries, Complex.re_tsum (LSeriesSummable_one_iff.mpr hre)]
        refine tsum_congr fun n => ?_
        rcases eq_or_ne n 0 with rfl | hn
        · simp
        · rw [LSeries.term_of_ne_zero hn, Pi.one_apply, ← ofReal_natCast,
            ← ofReal_cpow (Nat.cast_nonneg n), ← ofReal_one, ← ofReal_div, ofReal_re,
            Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [h1, ← Complex.re_add_im (riemannZeta (s.re : ℂ)), riemannZeta_im_eq_zero_of_one_lt hs₁]
      simp [abs_of_pos (riemannZeta_re_pos_of_one_lt hs₁)]
  have h1 : (1 : ℝ) ≤ ‖DirichletCharacter.LFunction χ s‖ * (6 / (s.re - 1)) := by
    have hm := congrArg norm (χ.LFunction_eq_LSeries hs₁ ▸ DirichletCharacter.LSeries.mul_mu_eq_one χ hs₁)
    rw [norm_mul, norm_one] at hm
    exact hm.symm.trans_le (mul_le_mul_of_nonneg_left hinv (norm_nonneg _))
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 6)]
  have hp : 0 < s.re - 1 := sub_pos.mpr hs₁
  simpa only [one_mul, mul_assoc, div_mul_cancel₀ _ hp.ne'] using mul_le_mul_of_nonneg_right h1 hp.le
private lemma norm_riemannZeta₁_ge_of_one_lt_re {s : ℂ} (hs₁ : 1 < s.re) (hs₂ : s.re ≤ 2) :
    (s.re - 1) ^ (2 : ℕ) / 6 ≤ ‖riemannZeta₁ s‖ := by
  have hne : s ≠ 1 := fun h => by simp [h] at hs₁
  have hζ : (s.re - 1) / 6 ≤ ‖riemannZeta s‖ := by
    simpa using norm_LFunction_ge_of_one_lt_re (1 : DirichletCharacter ℂ 1) hs₁ hs₂
  have h0 : 0 < s.re - 1 := sub_pos.mpr hs₁
  rw [show ‖riemannZeta₁ s‖ = ‖s - 1‖ * ‖riemannZeta s‖ by
    rw [riemannZeta_eq_inv_sub_mul hne, norm_mul, norm_inv, ← mul_assoc,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)), one_mul], sq, mul_div_assoc]
  exact mul_le_mul (by simpa using Complex.re_le_norm (s - 1)) hζ (div_nonneg h0.le (by norm_num))
    (norm_nonneg _)
private lemma neg_logDeriv_riemannZeta₁ {s : ℂ} (hs1 : s ≠ 1) (hsζ : riemannZeta s ≠ 0) :
    -deriv riemannZeta₁ s / riemannZeta₁ s =
      -deriv riemannZeta s / riemannZeta s - 1 / (s - 1) := by
  have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hζ₁ : riemannZeta₁ s ≠ 0 := fun h0 => hsζ (by rw [riemannZeta_eq_inv_sub_mul hs1, h0, mul_zero])
  rw [deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add hs1, riemannZeta_eq_inv_sub_mul hs1]
  field_simp [hsub, hζ₁]; ring
private lemma exists_zeta_pole_logDeriv_bound :
    ∃ A : ℝ, 1 ≤ A ∧
      (∀ σ : ℝ, 1 < σ → σ ≤ 2 →
        ‖-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ) - 1 / ((σ : ℂ) - 1)‖ ≤ A) ∧
      (∀ s : ℂ, 1 < s.re → s.re ≤ 2 →
        ‖-deriv riemannZeta s / riemannZeta s‖ ≤ 1 / (s.re - 1) + A) ∧
      (∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d) (s : ℂ), 1 < s.re → s.re ≤ 2 →
        ‖-deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖ ≤
          1 / (s.re - 1) + A) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    (f := fun x : ℝ => -deriv riemannZeta₁ (x : ℂ) / riemannZeta₁ (x : ℂ))
    (((differentiable_riemannZeta₁.deriv.continuous.comp Complex.continuous_ofReal).neg.continuousOn).div
      ((differentiable_riemannZeta₁.continuous.comp Complex.continuous_ofReal).continuousOn)
      fun x hx => (eq_or_lt_of_le hx.1).elim (fun h => by simp [← h]) fun hlt h0 =>
        riemannZeta_ne_zero_of_one_lt_re (s := (x : ℂ)) (by simpa using hlt)
          (by rw [riemannZeta_eq_inv_sub_mul (ofReal_ne_one.mpr hlt.ne'), h0, mul_zero]))
  obtain ⟨A, hA1, hAC⟩ : ∃ A : ℝ, 1 ≤ A ∧ C ≤ A := ⟨max 1 C, le_max_left _ _, le_max_right _ _⟩
  have hreal : ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
      ‖-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ) - 1 / ((σ : ℂ) - 1)‖ ≤ A := fun σ h1 h2 => by
    rw [← neg_logDeriv_riemannZeta₁ (ofReal_ne_one.mpr h1.ne')
      (riemannZeta_ne_zero_of_one_lt_re (by simpa using h1))]
    exact (hC σ ⟨h1.le, h2⟩).trans hAC
  have hL : ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d) (s : ℂ), 1 < s.re → s.re ≤ 2 →
      ‖-deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖ ≤
        1 / (s.re - 1) + A := fun d _ χ s hs1 hs2 => by
    have hre : 1 < (s.re : ℂ).re := by simpa using hs1
    rw [χ.LFunction_eq_LSeries hs1, χ.deriv_LFunction_eq_deriv_LSeries hs1,
      ← DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs1]
    have hsA := DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs1
    have hsB := ArithmeticFunction.LSeriesSummable_vonMangoldt hre
    refine ((norm_tsum_le_tsum_norm hsA.norm).trans (hsA.norm.tsum_le_tsum (fun n => ?_) hsB.norm)).trans ?_
    · rcases eq_or_ne n 0 with rfl | hn
      · simp
      · simp only [LSeries.term_of_ne_zero hn, Pi.mul_apply, norm_div, norm_mul,
          Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), ofReal_re]
        exact div_le_div_of_nonneg_right
          (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)) (by positivity)
    · have heq : ∑' n : ℕ, ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (s.re : ℂ) n‖ =
          (-deriv riemannZeta (s.re : ℂ) / riemannZeta (s.re : ℂ)).re := by
        rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre, LSeries,
          Complex.re_tsum hsB]
        refine tsum_congr fun n => ?_
        rcases eq_or_ne n 0 with rfl | hn
        · simp
        · rw [LSeries.term_of_ne_zero hn, ← ofReal_natCast, ← ofReal_cpow (Nat.cast_nonneg n),
            ← ofReal_div, ofReal_re, Complex.norm_real,
            Real.norm_of_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))]
      have hd := (Complex.re_le_norm _).trans (hreal s.re hs1 hs2)
      rw [sub_re, show (s.re : ℂ) - 1 = ((s.re - 1 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_one,
        ← ofReal_div, ofReal_re] at hd
      rw [heq]; linarith only [hd]
  exact ⟨A, hA1, hreal, fun s h1 h2 => by simpa using hL 1 (1 : DirichletCharacter ℂ 1) s h1 h2, hL⟩
private lemma one_lt_log_of_four_le {x : ℝ} (hx : 4 ≤ x) : 1 < Real.log x :=
  (Real.lt_log_iff_exp_lt (by linarith only [hx])).mpr (by linarith only [hx, Real.exp_one_lt_d9])
private lemma one_div_sub_re_eq {s₀ ρ : ℂ} :
    (1 / (s₀ - ρ)).re = (s₀.re - ρ.re) / Complex.normSq (s₀ - ρ) := by
  rw [one_div, Complex.inv_re, sub_re]
private lemma mem_closedBall_nine_eighths {ρ : ℂ} {t : ℝ}
    (h1 : (7 : ℝ) / 8 ≤ ρ.re) (h2 : ρ.re ≤ 1) (h3 : |ρ.im - t| ≤ (1 : ℝ) / 8) :
    ρ ∈ closedBall (((9 : ℝ) / 8 : ℂ) + I * (t : ℂ)) ((5 : ℝ) / 16) := by
  rw [mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (by norm_num),
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  rw [show (ρ - (((9 : ℝ) / 8 : ℂ) + I * (t : ℂ))).re = ρ.re - 9 / 8 by simp,
    show (ρ - (((9 : ℝ) / 8 : ℂ) + I * (t : ℂ))).im = ρ.im - t by simp]
  have := abs_le.mp h3; nlinarith only [h1, h2, this.1, this.2]
private lemma entire_landau_zeros {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hnz1 : ∀ {z : ℂ}, 1 ≤ z.re → f z ≠ 0) {σ t K a : ℝ} {m : ℕ} (hσ₁ : 1 < σ)
    (hσ₂ : σ ≤ (9 : ℝ) / 8) (hK4 : 4 ≤ K) (ha : 0 < a) (hm : 1 ≤ m)
    (hlo : a ≤ ‖f (((9 : ℝ) / 8 : ℂ) + I * (t : ℂ))‖)
    (hhi : ∀ {z : ℂ}, (1 : ℝ) / 2 ≤ z.re → z.re ≤ 3 → |z.im| + 4 ≤ (5 : ℝ) / 4 * (|t| + 4) →
      ‖f z‖ ≤ a * K ^ m) :
    ∃ Z : Finset ℂ,
      (∀ ρ : ℂ, ρ ∈ Z ↔ ρ ∈ closedBall (((9 : ℝ) / 8 : ℂ) + I * (t : ℂ)) ((5 : ℝ) / 16) ∧ f ρ = 0) ∧
      (∀ ρ ∈ Z, 1 ≤ analyticOrderNatAt f ρ) ∧
      (∀ ρ ∈ Z, 0 ≤ (1 / (((σ : ℂ) + I * (t : ℂ)) - ρ)).re) ∧
      (-deriv f ((σ : ℂ) + I * (t : ℂ)) / f ((σ : ℂ) + I * (t : ℂ))).re +
        ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) * (1 / (((σ : ℂ) + I * (t : ℂ)) - ρ)).re ≤
        (77 * (m : ℝ)) * Real.log K := by
  set s₁ : ℂ := ((9 : ℝ) / 8 : ℂ) + I * (t : ℂ)
  set s₀ : ℂ := (σ : ℂ) + I * (t : ℂ)
  have hB : 0 < (m : ℝ) * Real.log K :=
    mul_pos (Nat.cast_pos.mpr hm) (zero_lt_one.trans (one_lt_log_of_four_le hK4))
  obtain ⟨Z, hZ, hm1, hld⟩ := hadamard_landau_logDeriv hf
    (norm_pos_iff.mp (lt_of_lt_of_le ha hlo)) (by norm_num : (0 : ℝ) < 5 / 8) hB fun z hz => by
      have hzn : ‖z - s₁‖ = (5 : ℝ) / 8 := by simpa [mem_sphere, dist_eq_norm] using hz
      have hre := abs_le.mp ((show |z.re - 9 / 8| ≤ ‖z - s₁‖ by simpa [s₁] using Complex.abs_re_le_norm (z - s₁)).trans_eq hzn)
      have him : |z.im - t| ≤ (5 : ℝ) / 8 :=
        (show |z.im - t| ≤ ‖z - s₁‖ by simpa [s₁] using Complex.abs_im_le_norm (z - s₁)).trans_eq hzn
      have htri := abs_add_le (z.im - t) t; rw [sub_add_cancel] at htri
      have he : K ^ m = Real.exp ((m : ℝ) * Real.log K) := by
        rw [Real.exp_nat_mul, Real.exp_log (by linarith only [hK4])]
      exact (hhi (by linarith only [hre.1]) (by linarith only [hre.2])
        (by linarith only [him, htri, abs_nonneg t])).trans
        (he ▸ mul_le_mul_of_nonneg_right hlo (pow_nonneg (by linarith only [hK4]) m))
  have hZ' : ∀ ρ, ρ ∈ Z ↔ ρ ∈ closedBall s₁ ((5 : ℝ) / 16) ∧ f ρ = 0 := by
    simpa [show ((5 : ℝ) / 8) / 2 = (5 : ℝ) / 16 by norm_num] using hZ
  have hmain := (Complex.re_le_norm _).trans (hld s₀ (by
    rw [mem_closedBall, dist_eq_norm, show s₀ - s₁ = ((σ - (9 : ℝ) / 8 : ℝ) : ℂ) by simp [s₀, s₁],
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hσ₂)]
    linarith only [hσ₁, hσ₂]) (hnz1 (by simp [s₀, hσ₁.le])))
  rw [add_re, Complex.re_sum, show ∑ ρ ∈ Z, ((analyticOrderNatAt f ρ : ℂ) / (s₀ - ρ)).re =
    ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) * (1 / (s₀ - ρ)).re from sum_congr rfl fun _ _ => by
      rw [div_eq_mul_one_div, ← ofReal_natCast, re_ofReal_mul]] at hmain
  refine ⟨Z, hZ', hm1, fun ρ hρ => by
    rw [one_div_sub_re_eq]; exact div_nonneg (sub_nonneg.mpr ((lt_of_not_ge fun hg =>
      hnz1 hg ((hZ' ρ).mp hρ).2).trans (by simpa [s₀] using hσ₁)).le) (normSq_nonneg _),
    hmain.trans (by linarith only [hB])⟩
private lemma landau_dirichlet_zeros {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {χ : DirichletCharacter ℂ d} (hχ : χ ≠ 1) {σ : ℝ} (hσ₁ : 1 < σ) (hσ₂ : σ ≤ (9 : ℝ) / 8) (t : ℝ) :
    ∃ Z : Finset ℂ,
      (∀ ρ, ρ ∈ Z ↔ ρ ∈ closedBall (((9 : ℝ) / 8 : ℂ) + I * (t : ℂ)) ((5 : ℝ) / 16) ∧
        DirichletCharacter.LFunction χ ρ = 0) ∧
      (∀ ρ ∈ Z, 1 ≤ analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ) ∧
      (∀ ρ ∈ Z, 0 ≤ (1 / (((σ : ℂ) + I * (t : ℂ)) - ρ)).re) ∧
      (-deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + I * (t : ℂ)) /
          DirichletCharacter.LFunction χ ((σ : ℂ) + I * (t : ℂ))).re +
        ∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) *
          (1 / (((σ : ℂ) + I * (t : ℂ)) - ρ)).re ≤ 310 * Real.log ((d : ℝ) * (|t| + 4)) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hX8 : 8 ≤ (d : ℝ) * (|t| + 4) := by nlinarith only [hd2, abs_nonneg t]
  obtain ⟨Z, h1, h2, h3, h4⟩ := entire_landau_zeros (DirichletCharacter.differentiable_LFunction hχ)
    (fun hs => DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) hs) hσ₁ hσ₂
    (show 4 ≤ (d : ℝ) * (|t| + 4) by linarith only [hX8]) (a := (1 : ℝ) / 48) (m := 4) (by norm_num) (by norm_num)
    (by simpa [show ((9 : ℝ) / 8 - 1) / 6 = 1 / 48 by norm_num] using norm_LFunction_ge_of_one_lt_re χ
          (s := ((9 : ℝ) / 8 : ℂ) + I * (t : ℂ)) (by simp; norm_num) (by simp; norm_num))
    fun hz1 hz2 hzi => (norm_LFunction_le hd hχ hz1 hz2).trans
      ((mul_le_mul_of_nonneg_left hzi (show 0 ≤ 2 * (d : ℝ) by linarith only [hd2])).trans (by
        have : (120 : ℝ) ≤ ((d : ℝ) * (|t| + 4)) ^ 3 :=
          (by norm_num : (120 : ℝ) ≤ 8 ^ 3).trans (pow_le_pow_left₀ (by norm_num) hX8 3)
        rw [show ((d : ℝ) * (|t| + 4)) ^ 4 = ((d : ℝ) * (|t| + 4)) ^ 3 * ((d : ℝ) * (|t| + 4)) by ring]; nlinarith only [this, hX8]))
  exact ⟨Z, h1, h2, h3, h4.trans (mul_le_mul_of_nonneg_right (by norm_num)
    (Real.log_nonneg (by linarith only [hX8])))⟩
private lemma landau_dirichlet_re_no_zero {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {χ : DirichletCharacter ℂ d} (hχ : χ ≠ 1) {σ : ℝ} (hσ₁ : 1 < σ) (hσ₂ : σ ≤ (9 : ℝ) / 8) (t : ℝ) :
    (-deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + I * (t : ℂ)) /
        DirichletCharacter.LFunction χ ((σ : ℂ) + I * (t : ℂ))).re ≤
      310 * Real.log ((d : ℝ) * (|t| + 4)) := by
  obtain ⟨Z, _, _, hp, hle⟩ := landau_dirichlet_zeros hd hχ hσ₁ hσ₂ t
  exact (le_add_of_nonneg_right (sum_nonneg fun ρ hρ => mul_nonneg (Nat.cast_nonneg _) (hp ρ hρ))).trans hle
private lemma landau_dirichlet_re_one_zero {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {χ : DirichletCharacter ℂ d} (hχ : χ ≠ 1) {σ : ℝ} (hσ₁ : 1 < σ) (hσ₂ : σ ≤ (9 : ℝ) / 8)
    (t : ℝ) {ρ : ℂ} (hρ0 : DirichletCharacter.LFunction χ ρ = 0) (hρre : (7 : ℝ) / 8 ≤ ρ.re)
    (hρim : |ρ.im - t| ≤ (1 : ℝ) / 8) :
    (-deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + I * (t : ℂ)) /
        DirichletCharacter.LFunction χ ((σ : ℂ) + I * (t : ℂ))).re ≤
      310 * Real.log ((d : ℝ) * (|t| + 4)) - (1 / (((σ : ℂ) + I * (t : ℂ)) - ρ)).re := by
  obtain ⟨Z, hZ, hm1, hp, hle⟩ := landau_dirichlet_zeros hd hχ hσ₁ hσ₂ t
  have hρZ : ρ ∈ Z := (hZ ρ).mpr ⟨mem_closedBall_nine_eighths hρre (le_of_not_gt fun h =>
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) h.le hρ0) hρim, hρ0⟩
  linarith only [hle, (le_mul_of_one_le_left (hp ρ hρZ) (Nat.one_le_cast.mpr (hm1 ρ hρZ))).trans
    (single_le_sum (fun u hu => mul_nonneg (Nat.cast_nonneg _) (hp u hu)) hρZ)]
private lemma landau_dirichlet_re_mult_zero {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {χ : DirichletCharacter ℂ d} (hχ : χ ≠ 1) {σ : ℝ} (hσ₁ : 1 < σ) (hσ₂ : σ ≤ (9 : ℝ) / 8)
    {ρ : ℂ} (hρ0 : DirichletCharacter.LFunction χ ρ = 0) (hρre : (7 : ℝ) / 8 ≤ ρ.re)
    (hρim : |ρ.im| ≤ (1 : ℝ) / 8) (hm2 : 2 ≤ analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ) :
    (-deriv (DirichletCharacter.LFunction χ) (σ : ℂ) / DirichletCharacter.LFunction χ (σ : ℂ)).re ≤
      310 * Real.log ((d : ℝ) * 4) - 2 * (1 / ((σ : ℂ) - ρ)).re := by
  obtain ⟨Z, hZ, _, hp, hle⟩ := landau_dirichlet_zeros hd hχ hσ₁ hσ₂ 0
  simp only [ofReal_zero, mul_zero, add_zero, abs_zero, zero_add] at hZ hp hle
  have hρ1 : ρ.re ≤ 1 := le_of_not_gt fun h =>
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) h.le hρ0
  have hρZ : ρ ∈ Z := (hZ ρ).mpr
    ⟨by simpa using mem_closedBall_nine_eighths (t := 0) hρre hρ1 (by simpa using hρim), hρ0⟩
  linarith only [hle, (mul_le_mul_of_nonneg_right (by exact_mod_cast hm2 : (2 : ℝ) ≤ _) (hp ρ hρZ)).trans
    (single_le_sum (fun u hu => mul_nonneg (Nat.cast_nonneg _) (hp u hu)) hρZ)]
private lemma landau_dirichlet_re_two_zeros {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {χ : DirichletCharacter ℂ d} (hχ : χ ≠ 1) {σ : ℝ} (hσ₁ : 1 < σ) (hσ₂ : σ ≤ (9 : ℝ) / 8)
    {ρ₁ ρ₂ : ℂ} (hne : ρ₁ ≠ ρ₂)
    (h10 : DirichletCharacter.LFunction χ ρ₁ = 0) (h1re : (7 : ℝ) / 8 ≤ ρ₁.re) (h1im : |ρ₁.im| ≤ (1 : ℝ) / 8)
    (h20 : DirichletCharacter.LFunction χ ρ₂ = 0) (h2re : (7 : ℝ) / 8 ≤ ρ₂.re) (h2im : |ρ₂.im| ≤ (1 : ℝ) / 8) :
    (-deriv (DirichletCharacter.LFunction χ) (σ : ℂ) / DirichletCharacter.LFunction χ (σ : ℂ)).re ≤
      310 * Real.log ((d : ℝ) * 4) - (1 / ((σ : ℂ) - ρ₁)).re - (1 / ((σ : ℂ) - ρ₂)).re := by
  obtain ⟨Z, hZ, hm1, hp, hle⟩ := landau_dirichlet_zeros hd hχ hσ₁ hσ₂ 0
  simp only [ofReal_zero, mul_zero, add_zero, abs_zero, zero_add] at hZ hp hle
  have hm : ∀ {ρ}, DirichletCharacter.LFunction χ ρ = 0 → (7 : ℝ) / 8 ≤ ρ.re → |ρ.im| ≤ 1 / 8 → ρ ∈ Z :=
    fun h0 hr hi => (hZ _).mpr ⟨by simpa using mem_closedBall_nine_eighths (t := 0) hr (le_of_not_gt
      fun h => DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) h.le h0) (by simpa using hi), h0⟩
  have h1Z := hm h10 h1re h1im; have h2Z := hm h20 h2re h2im
  have hs := sum_le_sum_of_subset_of_nonneg (s := {ρ₁, ρ₂}) (t := Z)
    (f := fun u => (analyticOrderNatAt (DirichletCharacter.LFunction χ) u : ℝ) * (1 / ((σ : ℂ) - u)).re)
    (fun u hu => by rcases mem_insert.mp hu with rfl | h; exact h1Z; exact mem_singleton.mp h ▸ h2Z)
    fun u hu _ => mul_nonneg (Nat.cast_nonneg _) (hp u hu)
  rw [sum_pair hne] at hs
  linarith only [hle, hs, le_mul_of_one_le_left (hp ρ₁ h1Z) (Nat.one_le_cast.mpr (hm1 ρ₁ h1Z)),
    le_mul_of_one_le_left (hp ρ₂ h2Z) (Nat.one_le_cast.mpr (hm1 ρ₂ h2Z))]
private lemma riemannZeta₁_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) : riemannZeta₁ s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | hne
  · simp
  · exact fun h0 => riemannZeta_ne_zero_of_one_le_re hs (by rw [riemannZeta_eq_inv_sub_mul hne, h0, mul_zero])
private lemma landau_zeta_zeros {σ : ℝ} (hσ₁ : 1 < σ) (hσ₂ : σ ≤ (9 : ℝ) / 8) (t : ℝ) :
    ∃ Z : Finset ℂ,
      (∀ ρ, ρ ∈ Z ↔ ρ ∈ closedBall (((9 : ℝ) / 8 : ℂ) + I * (t : ℂ)) ((5 : ℝ) / 16) ∧ riemannZeta₁ ρ = 0) ∧
      (∀ ρ ∈ Z, 1 ≤ analyticOrderNatAt riemannZeta₁ ρ) ∧
      (∀ ρ ∈ Z, 0 ≤ (1 / (((σ : ℂ) + I * (t : ℂ)) - ρ)).re) ∧
      (-deriv riemannZeta ((σ : ℂ) + I * (t : ℂ)) / riemannZeta ((σ : ℂ) + I * (t : ℂ))).re +
        ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta₁ ρ : ℝ) * (1 / (((σ : ℂ) + I * (t : ℂ)) - ρ)).re ≤
        (1 / (((σ : ℂ) + I * (t : ℂ)) - 1)).re + 620 * Real.log (|t| + 4) := by
  have hY4 : 4 ≤ |t| + 4 := by linarith only [abs_nonneg t]
  obtain ⟨Z, h1, h2, h3, h4⟩ := entire_landau_zeros differentiable_riemannZeta₁
    riemannZeta₁_ne_zero_of_one_le_re hσ₁ hσ₂ hY4 (a := 1 / 384) (m := 8) (by norm_num) (by norm_num)
    (by simpa [show ((9 : ℝ) / 8 - 1) ^ 2 / 6 = 1 / 384 by norm_num] using
          norm_riemannZeta₁_ge_of_one_lt_re (s := ((9 : ℝ) / 8 : ℂ) + I * (t : ℂ))
            (by simp; norm_num) (by simp; norm_num))
    fun {z} hz1 hz2 hzi => (norm_riemannZeta₁_le hz1 hz2).trans
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [abs_nonneg z.im]) hzi 2)
        zero_le_three).trans (by
        have h6 : (1800 : ℝ) ≤ (|t| + 4) ^ 6 :=
          (by norm_num : (1800 : ℝ) ≤ 4 ^ 6).trans (pow_le_pow_left₀ (by norm_num) hY4 6)
        rw [show (|t| + 4) ^ 8 = (|t| + 4) ^ 6 * (|t| + 4) ^ 2 by ring]
        nlinarith only [h6, sq_nonneg (|t| + 4)]))
  have hs : 1 < ((σ : ℂ) + I * (t : ℂ)).re := by simp [hσ₁]
  have h5 := h4.trans (mul_le_mul_of_nonneg_right (by norm_num)
    (Real.log_nonneg (by linarith only [hY4])) : _ ≤ 620 * Real.log (|t| + 4))
  rw [neg_logDeriv_riemannZeta₁ (fun e => by simp [e] at hs) (riemannZeta_ne_zero_of_one_lt_re hs),
    sub_re] at h5
  exact ⟨Z, h1, h2, h3, by linarith only [h5]⟩
private lemma neg_logDeriv_LFunction_re_tsum {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    let g : ℕ → ℝ := fun n => if n = 0 then 0 else
      ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) * (χ n * (n : ℂ) ^ (-(I * (t : ℂ)))).re
    Summable g ∧ (-deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + I * (t : ℂ)) /
      DirichletCharacter.LFunction χ ((σ : ℂ) + I * (t : ℂ))).re = ∑' n, g n := by
  have hs : 1 < ((σ : ℂ) + I * (t : ℂ)).re := by simpa using hσ
  have hsum := DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs
  have heq : (fun n => (LSeries.term ((fun m : ℕ => χ m) * fun k => (ArithmeticFunction.vonMangoldt k : ℂ))
      ((σ : ℂ) + I * (t : ℂ)) n).re) = fun n => if n = 0 then 0 else
      ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) * (χ n * (n : ℂ) ^ (-(I * (t : ℂ)))).re := by
    ext n; rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [if_neg hn, LSeries.term_of_ne_zero hn, Pi.mul_apply, div_eq_mul_inv, ← cpow_neg, neg_add,
        cpow_add _ _ (Nat.cast_ne_zero.mpr hn), show (n : ℂ) ^ (-(σ : ℂ)) = (((n : ℝ) ^ (-σ) : ℝ) : ℂ) by
          rw [← ofReal_natCast, ← ofReal_neg, ofReal_cpow (Nat.cast_nonneg n)],
        show χ n * (ArithmeticFunction.vonMangoldt n : ℂ) *
          ((((n : ℝ) ^ (-σ) : ℝ) : ℂ) * (n : ℂ) ^ (-(I * (t : ℂ)))) =
          ((ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) : ℝ) : ℂ) *
            (χ n * (n : ℂ) ^ (-(I * (t : ℂ)))) by push_cast; ring, re_ofReal_mul]
  exact ⟨heq ▸ Complex.reCLM.summable hsum, by
    rw [χ.LFunction_eq_LSeries hs, χ.deriv_LFunction_eq_deriv_LSeries hs,
      ← DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs, LSeries, Complex.re_tsum hsum, heq]⟩
private lemma trig_341_aux {z : ℂ} (hz : ‖z‖ = 1) : 0 ≤ 3 + 4 * z.re + (z ^ (2 : ℕ)).re := by
  have h1 : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq z; rw [hz, one_pow, Complex.normSq_apply] at h; linarith only [h]
  simp only [sq, mul_re] at h1 ⊢; nlinarith only [h1, sq_nonneg (1 + z.re)]
private lemma trig_ineq_gen {d₁ d₂ : ℕ} [NeZero d₁] [NeZero d₂] (χ : DirichletCharacter ℂ d₁)
    (ψ : DirichletCharacter ℂ d₂) {σ : ℝ} (hσ : 1 < σ) (t : ℝ)
    (hψ : ∀ n : ℕ, n ≠ 0 → (IsUnit (n : ZMod d₁) → ψ n = χ n ^ 2) ∧ (¬IsUnit (n : ZMod d₁) → ‖ψ n‖ ≤ 1)) :
    0 ≤ 3 * (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re +
      4 * (-deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + I * (t : ℂ)) /
        DirichletCharacter.LFunction χ ((σ : ℂ) + I * (t : ℂ))).re +
      (-deriv (DirichletCharacter.LFunction ψ) ((σ : ℂ) + I * ((2 * t : ℝ) : ℂ)) /
        DirichletCharacter.LFunction ψ ((σ : ℂ) + I * ((2 * t : ℝ) : ℂ))).re := by
  obtain ⟨s0, e0⟩ := neg_logDeriv_LFunction_re_tsum (1 : DirichletCharacter ℂ 1) hσ 0
  obtain ⟨s1, e1⟩ := neg_logDeriv_LFunction_re_tsum χ hσ t
  obtain ⟨s2, e2⟩ := neg_logDeriv_LFunction_re_tsum ψ hσ (2 * t)
  dsimp only at s0 e0 s1 e1 s2 e2
  simp only [DirichletCharacter.LFunction_modOne_eq, ofReal_zero, mul_zero, add_zero] at s0 e0
  rw [e0, e1, e2, ← s0.tsum_mul_left 3, ← s1.tsum_mul_left 4,
    ← (s0.mul_left 3).tsum_add (s1.mul_left 4), ← ((s0.mul_left 3).add (s1.mul_left 4)).tsum_add s2]
  refine tsum_nonneg fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hnw : ∀ u : ℝ, ‖(n : ℂ) ^ (-(I * (u : ℂ)))‖ = 1 := fun u => by
      rw [← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))]; simp
    simp only [if_neg hn, neg_zero, cpow_zero, mul_one,
      show (1 : DirichletCharacter ℂ 1) n = 1 by simp [Subsingleton.elim (n : ZMod 1) 1], one_re]
    rw [show 3 * (ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ)) +
        4 * (ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) * (χ n * (n : ℂ) ^ (-(I * (t : ℂ)))).re) +
        ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) * (ψ n * (n : ℂ) ^ (-(I * ((2 * t : ℝ) : ℂ)))).re =
      ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) *
        (3 + 4 * (χ n * (n : ℂ) ^ (-(I * (t : ℂ)))).re + (ψ n * (n : ℂ) ^ (-(I * ((2 * t : ℝ) : ℂ)))).re) by ring]
    refine mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)) ?_
    by_cases hu : IsUnit (n : ZMod d₁)
    · rw [(hψ n hn).1 hu, show χ n ^ 2 * (n : ℂ) ^ (-(I * ((2 * t : ℝ) : ℂ))) =
        (χ n * (n : ℂ) ^ (-(I * (t : ℂ)))) ^ 2 by
          rw [mul_pow, ← cpow_nat_mul]; congr 2; push_cast; ring]
      exact trig_341_aux (by rw [norm_mul, ← hu.unit_spec, χ.unit_norm_eq_one, hnw t, one_mul])
    · rw [MulChar.map_nonunit χ hu, zero_mul, zero_re, mul_zero, add_zero]
      have := (abs_le.mp ((Complex.abs_re_le_norm (ψ n * (n : ℂ) ^ (-(I * ((2 * t : ℝ) : ℂ))))).trans
        (show ‖ψ n * (n : ℂ) ^ (-(I * ((2 * t : ℝ) : ℂ)))‖ ≤ 1 by
          rw [norm_mul, hnw, mul_one]; exact (hψ n hn).2 hu))).1
      linarith only [this]
private lemma trig_ineq_complex {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re +
      4 * (-deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + I * (t : ℂ)) /
        DirichletCharacter.LFunction χ ((σ : ℂ) + I * (t : ℂ))).re +
      (-deriv (DirichletCharacter.LFunction (χ ^ 2)) ((σ : ℂ) + I * ((2 * t : ℝ) : ℂ)) /
        DirichletCharacter.LFunction (χ ^ 2) ((σ : ℂ) + I * ((2 * t : ℝ) : ℂ))).re :=
  trig_ineq_gen χ (χ ^ 2) hσ t fun _ _ => ⟨fun _ => by simp [sq], fun _ => (χ ^ 2).norm_le_one _⟩
private lemma trig_ineq_quadratic {d : ℕ} [NeZero d] {χ : DirichletCharacter ℂ d}
    (hχ2 : χ ^ 2 = 1) {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re +
      4 * (-deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + I * (t : ℂ)) /
        DirichletCharacter.LFunction χ ((σ : ℂ) + I * (t : ℂ))).re +
      (-deriv riemannZeta ((σ : ℂ) + I * ((2 * t : ℝ) : ℂ)) /
        riemannZeta ((σ : ℂ) + I * ((2 * t : ℝ) : ℂ))).re := by
  simpa [DirichletCharacter.LFunction_modOne_eq] using trig_ineq_gen χ (1 : DirichletCharacter ℂ 1) hσ t
    fun n _ => ⟨fun hu => by rw [sq, ← MulChar.mul_apply, ← sq, hχ2, MulChar.one_apply hu]
                             simp [Subsingleton.elim (n : ZMod 1) 1],
      fun _ => DirichletCharacter.norm_le_one _ _⟩
private lemma quadratic_char_im_and_re {d : ℕ} {χ : DirichletCharacter ℂ d} (hχ2 : χ ^ 2 = 1)
    (a : ZMod d) : (χ a).im = 0 ∧ 0 ≤ 1 + (χ a).re := by
  rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ2 a with h | h | h <;> simp [h]
private lemma LFunction_conj_of_quadratic {d : ℕ} [NeZero d] {χ : DirichletCharacter ℂ d}
    (hχ : χ ≠ 1) (hχ2 : χ ^ 2 = 1) (s : ℂ) :
    DirichletCharacter.LFunction χ (starRingEnd ℂ s) =
      starRingEnd ℂ (DirichletCharacter.LFunction χ s) := by
  have hd : Differentiable ℂ (fun z => starRingEnd ℂ (DirichletCharacter.LFunction χ (starRingEnd ℂ z))) :=
    fun z => differentiableAt_conj_conj_iff.mpr (DirichletCharacter.differentiable_LFunction hχ _)
  simpa using (AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (fun z _ => hd.analyticAt z)
    (fun z _ => (DirichletCharacter.differentiable_LFunction hχ).analyticAt z)
    isPreconnected_univ (mem_univ (2 : ℂ)) (by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with z (hz : 1 < z.re)
      rw [χ.LFunction_eq_LSeries (by simpa using hz), χ.LFunction_eq_LSeries hz, LSeries, LSeries,
        Complex.conj_tsum]
      refine tsum_congr fun n => ?_
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, map_div₀,
          Complex.conj_eq_iff_im.mpr (quadratic_char_im_and_re hχ2 n).1,
          ← Complex.conj_cpow _ _ (by rw [Complex.natCast_arg]; exact Real.pi_ne_zero.symm),
          Complex.conj_natCast]) (mem_univ (starRingEnd ℂ s))).symm
private lemma real_ineq_one_add_char {d : ℕ} [NeZero d] {χ : DirichletCharacter ℂ d}
    (hχ2 : χ ^ 2 = 1) {σ : ℝ} (hσ : 1 < σ) :
    0 ≤ (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re +
      (-deriv (DirichletCharacter.LFunction χ) (σ : ℂ) / DirichletCharacter.LFunction χ (σ : ℂ)).re := by
  obtain ⟨s0, e0⟩ := neg_logDeriv_LFunction_re_tsum (1 : DirichletCharacter ℂ 1) hσ 0
  obtain ⟨s1, e1⟩ := neg_logDeriv_LFunction_re_tsum χ hσ 0
  dsimp only at s0 e0 s1 e1
  simp only [DirichletCharacter.LFunction_modOne_eq, ofReal_zero, mul_zero, add_zero] at s0 e0 s1 e1
  rw [e0, e1, ← s0.tsum_add s1]
  refine tsum_nonneg fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp only [if_neg hn, neg_zero, cpow_zero, mul_one,
      show (1 : DirichletCharacter ℂ 1) n = 1 by simp [Subsingleton.elim (n : ZMod 1) 1], one_re]
    rw [show ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) +
        ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) * (χ n).re =
      ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) * (1 + (χ n).re) by ring]
    exact mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
      (quadratic_char_im_and_re hχ2 n).2
private noncomputable def prodChar {d₁ d₂ : ℕ}
    (χ₁ : DirichletCharacter ℂ d₁) (χ₂ : DirichletCharacter ℂ d₂) :
    DirichletCharacter ℂ (d₁ * d₂) :=
  DirichletCharacter.changeLevel (Nat.dvd_mul_right d₁ d₂) χ₁ *
    DirichletCharacter.changeLevel (Nat.dvd_mul_left d₂ d₁) χ₂
private lemma dirichletChar_mul_ne_one_of_distinct_primitive_quadratic
    {d₁ d₂ : ℕ} [NeZero d₁] [NeZero d₂] {χ₁ : DirichletCharacter ℂ d₁} {χ₂ : DirichletCharacter ℂ d₂}
    (hp1 : χ₁.IsPrimitive) (hp2 : χ₂.IsPrimitive) (hq1 : χ₁ ^ 2 = 1)
    (hne : ¬ ∃ h : d₁ = d₂, h ▸ χ₁ = χ₂) : prodChar χ₁ χ₂ ≠ 1 := fun hmul => by
  have : NeZero (d₁ * d₂) := NeZero.mul
  have hsq : DirichletCharacter.changeLevel (Nat.dvd_mul_right d₁ d₂) χ₁ *
      DirichletCharacter.changeLevel (Nat.dvd_mul_right d₁ d₂) χ₁ = 1 := by
    rw [← sq, ← map_pow, hq1, map_one]
  have heq : DirichletCharacter.changeLevel (Nat.dvd_mul_right d₁ d₂) χ₁ =
      DirichletCharacter.changeLevel (Nat.dvd_mul_left d₂ d₁) χ₂ := by
    calc _ = _ * (prodChar χ₁ χ₂) := by rw [hmul, mul_one]
      _ = _ := by rw [prodChar, ← mul_assoc, hsq, one_mul]
  have hd : d₁ = d₂ := by
    have hc := congrArg DirichletCharacter.conductor heq
    rwa [DirichletCharacter.conductor_changeLevel, DirichletCharacter.conductor_changeLevel,
      show χ₁.conductor = d₁ from hp1, show χ₂.conductor = d₂ from hp2] at hc
  subst hd
  exact hne ⟨rfl, DirichletCharacter.changeLevel_injective (Nat.dvd_mul_right d₁ d₁) heq⟩
private lemma real_ineq_landau_page {d₁ d₂ : ℕ} [NeZero d₁] [NeZero d₂] [NeZero (d₁ * d₂)]
    {χ₁ : DirichletCharacter ℂ d₁} {χ₂ : DirichletCharacter ℂ d₂}
    (hq1 : χ₁ ^ 2 = 1) (hq2 : χ₂ ^ 2 = 1) {σ : ℝ} (hσ : 1 < σ) :
    0 ≤ (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re +
      (-deriv (DirichletCharacter.LFunction χ₁) (σ : ℂ) / DirichletCharacter.LFunction χ₁ (σ : ℂ)).re +
      (-deriv (DirichletCharacter.LFunction χ₂) (σ : ℂ) / DirichletCharacter.LFunction χ₂ (σ : ℂ)).re +
      (-deriv (DirichletCharacter.LFunction (prodChar χ₁ χ₂)) (σ : ℂ) /
        DirichletCharacter.LFunction (prodChar χ₁ χ₂) (σ : ℂ)).re := by
  obtain ⟨s0, e0⟩ := neg_logDeriv_LFunction_re_tsum (1 : DirichletCharacter ℂ 1) hσ 0
  obtain ⟨s1, e1⟩ := neg_logDeriv_LFunction_re_tsum χ₁ hσ 0
  obtain ⟨s2, e2⟩ := neg_logDeriv_LFunction_re_tsum χ₂ hσ 0
  obtain ⟨s3, e3⟩ := neg_logDeriv_LFunction_re_tsum (prodChar χ₁ χ₂) hσ 0
  dsimp only at s0 e0 s1 e1 s2 e2 s3 e3
  simp only [DirichletCharacter.LFunction_modOne_eq, ofReal_zero, mul_zero, add_zero] at s0 e0 s1 e1 s2 e2 s3 e3
  rw [e0, e1, e2, e3, ← s0.tsum_add s1, ← (s0.add s1).tsum_add s2, ← ((s0.add s1).add s2).tsum_add s3]
  refine tsum_nonneg fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hpm : prodChar χ₁ χ₂ (n : ZMod (d₁ * d₂)) = χ₁ n * χ₂ n := by
      by_cases hc : IsCoprime (n : ℤ) ((d₁ * d₂ : ℕ) : ℤ)
      · simpa [prodChar, Int.cast_natCast] using congrArg₂ (· * ·)
          (χ₁.changeLevel_eq_cast_of_dvd' (Nat.dvd_mul_right d₁ d₂) hc)
          (χ₂.changeLevel_eq_cast_of_dvd' (Nat.dvd_mul_left d₂ d₁) hc)
      · have h0 : prodChar χ₁ χ₂ (n : ZMod (d₁ * d₂)) = 0 := by
          simpa using ((prodChar χ₁ χ₂).apply_eq_zero_iff (n : ℤ)).mpr hc
        rw [Nat.cast_mul, IsCoprime.mul_right_iff, not_and_or] at hc
        rw [h0]; rcases hc with c1 | c2
        · have z := (χ₁.apply_eq_zero_iff n).mpr c1; simp only [Int.cast_natCast] at z; simp [z]
        · have z := (χ₂.apply_eq_zero_iff n).mpr c2; simp only [Int.cast_natCast] at z; simp [z]
    obtain ⟨i1, r1⟩ := quadratic_char_im_and_re hq1 n
    obtain ⟨i2, r2⟩ := quadratic_char_im_and_re hq2 n
    simp only [if_neg hn, neg_zero, cpow_zero, mul_one, hpm,
      show (1 : DirichletCharacter ℂ 1) n = 1 by simp [Subsingleton.elim (n : ZMod 1) 1],
      one_re, mul_re, i1, i2, mul_zero, sub_zero]
    rw [show ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) +
        ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) * (χ₁ n).re +
        ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) * (χ₂ n).re +
        ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) * ((χ₁ n).re * (χ₂ n).re) =
      ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) * ((1 + (χ₁ n).re) * (1 + (χ₂ n).re)) by ring]
    exact mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)) (mul_nonneg r1 r2)
private lemma log_two_mul_le {d : ℝ} (hd : 1 ≤ d) (t : ℝ) :
    Real.log (d * (|2 * t| + 4)) ≤ 2 * Real.log (d * (|t| + 4)) := by
  rw [show 2 * Real.log (d * (|t| + 4)) = Real.log ((d * (|t| + 4)) ^ (2 : ℕ)) by
    rw [Real.log_pow]; norm_num]
  refine Real.log_le_log (by positivity) ?_
  rw [abs_mul, abs_of_pos zero_lt_two]
  have : d * (2 * |t| + 4) ≤ d * (|t| + 4) ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith only [abs_nonneg t]) (zero_le_one.trans hd)
  nlinarith only [this, hd, sq_nonneg (|t| + 4)]
private lemma zeta_real_ld_le {A dl : ℝ}
    (hAreal : ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
      ‖-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ) - 1 / ((σ : ℂ) - 1)‖ ≤ A)
    (h1 : 0 < dl) (h2 : dl ≤ 1 / 8) :
    (-deriv riemannZeta ((1 + dl : ℝ) : ℂ) / riemannZeta ((1 + dl : ℝ) : ℂ)).re ≤ 1 / dl + A := by
  have h := (Complex.re_le_norm _).trans (hAreal (1 + dl) (by linarith only [h1]) (by linarith only [h2]))
  rw [sub_re, show ((1 + dl : ℝ) : ℂ) - 1 = (dl : ℂ) by push_cast; ring, ← ofReal_one,
    ← ofReal_div, ofReal_re] at h
  linarith only [h]
private lemma inv_sub_same_im_re (σ : ℝ) (s : ℂ) :
    (1 / (((σ : ℂ) + I * (s.im : ℂ)) - s)).re = 1 / (σ - s.re) := by
  rw [show ((σ : ℂ) + I * (s.im : ℂ)) - s = ((σ - s.re : ℝ) : ℂ) by rw [Complex.ext_iff]; simp,
    ← ofReal_one, ← ofReal_div, ofReal_re]
private lemma zfr_341_false {dl gap z0 z1 z2 A B1 B2 : ℝ} (hdl : 0 < dl) (hgp : 0 < gap)
    (hghi : gap ≤ (9 / 8) * dl) (htrig : 0 ≤ 3 * z0 + 4 * z1 + z2)
    (h0 : z0 ≤ 1 / dl + A) (h1 : z1 ≤ B1 - 1 / gap) (h2 : z2 ≤ B2)
    (hsum : 3 * A + 4 * B1 + B2 ≤ (1 / 4) * (1 / dl)) : False := by
  have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (show 4 * (1 / gap) ≤ (13 / 4) * (1 / dl) by linarith only [htrig, h0, h1, h2, hsum]) hdl.le) hgp.le
  rw [one_div, one_div, show gap * (dl * (4 * gap⁻¹)) = 4 * dl * (gap * gap⁻¹) by ring,
    mul_inv_cancel₀ hgp.ne', mul_one,
    show gap * (dl * (13 / 4 * dl⁻¹)) = 13 / 4 * gap * (dl * dl⁻¹) by ring,
    mul_inv_cancel₀ hdl.ne', mul_one] at hm
  linarith only [hdl, hghi, hm]
private lemma zeta_zero_free :
    ∃ c_ζ : ℝ, 0 < c_ζ ∧ c_ζ ≤ (1 : ℝ) / 128 ∧
      ∀ s : ℂ, 1 - c_ζ / Real.log (|s.im| + 4) ≤ s.re → riemannZeta₁ s ≠ 0 := by
  obtain ⟨A, hA1, hAreal, _, _⟩ := exists_zeta_pole_logDeriv_bound
  set K : ℝ := 3 * A + 3725
  have hK : 3728 ≤ K := by dsimp only [K]; linarith only [hA1]
  set c₁ : ℝ := 1 / (32 * K)
  have hc₁_pos : 0 < c₁ := one_div_pos.mpr (by linarith only [hK])
  have hlarge : ∀ s : ℂ, 1 ≤ |s.im| → 1 - c₁ / Real.log (|s.im| + 4) ≤ s.re →
      riemannZeta₁ s ≠ 0 := fun s ht hs h0 => by
    have hs1 : s.re < 1 := lt_of_not_ge fun h => riemannZeta₁_ne_zero_of_one_le_re h h0
    set Lg := Real.log (|s.im| + 4)
    have hL1 : 1 < Lg := one_lt_log_of_four_le (by linarith only [abs_nonneg s.im])
    set dl : ℝ := 1 / (4 * K * Lg)
    have hKpos : 0 < K * Lg := mul_pos (by linarith only [hK]) (zero_lt_one.trans hL1)
    have hδ_pos : 0 < dl := one_div_pos.mpr (by linarith only [hKpos])
    have hδ_sm : dl ≤ 1 / 8 := (div_le_iff₀ (show 0 < 4 * K * Lg by linarith only [hKpos])).mpr
      (by nlinarith only [hK, hL1])
    have hc_dl : c₁ / Lg = dl / 8 := by dsimp only [c₁, dl]; rw [div_div]; ring
    have htrig := trig_ineq_quadratic (d := 1) (χ := 1) (by simp) (lt_add_of_pos_right 1 hδ_pos) s.im
    simp only [DirichletCharacter.LFunction_modOne_eq] at htrig
    have hpole : ∀ u : ℝ, 1 ≤ |u| →
        (1 / ((((1 + dl : ℝ) : ℂ) + I * (u : ℂ)) - 1)).re ≤ 1 := fun u hu => by
      have hns : 1 ≤ Complex.normSq ((((1 + dl : ℝ) : ℂ) + I * (u : ℂ)) - 1) := by
        rw [Complex.normSq_apply, show (((1 + dl : ℝ) : ℂ) + I * (u : ℂ) - 1).im = u by simp]
        nlinarith only [hu, sq_abs u, sq_nonneg (((1 + dl : ℝ) : ℂ) + I * (u : ℂ) - 1).re]
      rw [one_div_sub_re_eq, show (((1 + dl : ℝ) : ℂ) + I * (u : ℂ)).re - (1 : ℂ).re = dl by simp]
      exact (div_le_iff₀ (zero_lt_one.trans_le hns)).mpr (by linarith only [hδ_sm, hns])
    obtain ⟨Z1, hZ1, hm1, hpos1, hld1⟩ :=
      landau_zeta_zeros (show 1 < 1 + dl by linarith only [hδ_pos]) (by linarith only [hδ_sm]) s.im
    have hsZ1 : s ∈ Z1 := (hZ1 s).mpr
      ⟨mem_closedBall_nine_eighths (by linarith only [hs, hc_dl, hδ_sm]) hs1.le (by simp), h0⟩
    have ht1 : 1 / (1 + dl - s.re) ≤ ∑ ρ ∈ Z1, (analyticOrderNatAt riemannZeta₁ ρ : ℝ) *
        (1 / (((1 + dl : ℝ) : ℂ) + I * (s.im : ℂ) - ρ)).re :=
      inv_sub_same_im_re (1 + dl) s ▸ (le_mul_of_one_le_left (hpos1 s hsZ1)
        (Nat.one_le_cast.mpr (hm1 s hsZ1))).trans
        (Finset.single_le_sum (fun ρ hρ => mul_nonneg (Nat.cast_nonneg _) (hpos1 ρ hρ)) hsZ1)
    obtain ⟨Z2, _, _, hpos2, hld2⟩ :=
      landau_zeta_zeros (show 1 < 1 + dl by linarith only [hδ_pos]) (by linarith only [hδ_sm]) (2 * s.im)
    have hnn2 := Finset.sum_nonneg fun ρ (hρ : ρ ∈ Z2) =>
      mul_nonneg (Nat.cast_nonneg (analyticOrderNatAt riemannZeta₁ ρ)) (hpos2 ρ hρ)
    have hlog2 : Real.log (|2 * s.im| + 4) ≤ 2 * Lg := by simpa using log_two_mul_le le_rfl s.im
    have h2t : 1 ≤ |2 * s.im| := by rw [abs_mul, abs_of_pos zero_lt_two]; linarith only [ht]
    have hKL : K * Lg = (1 / 4) * (1 / dl) := by dsimp only [dl]; field_simp [hKpos.ne']
    exact zfr_341_false (gap := 1 + dl - s.re) (B1 := 620 * Lg + 1) (B2 := 1240 * Lg + 1) hδ_pos
      (by linarith only [hs1, hδ_pos]) (by linarith only [hs, hc_dl])
      htrig (zeta_real_ld_le hAreal hδ_pos hδ_sm)
      (by linarith only [hld1, ht1, hpole s.im ht])
      (by linarith only [hld2, hnn2, hpole (2 * s.im) h2t, hlog2])
      (by rw [← hKL]; dsimp only [K]; nlinarith only [hA1, hL1])
  set S : Set ℂ := {s : ℂ | (7 : ℝ) / 8 ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ 1 ∧ riemannZeta₁ s = 0}
  have hSc : IsCompact S := (isCompact_closedBall (1 : ℂ) 2).of_isClosed_subset
    ((isClosed_le continuous_const Complex.continuous_re).inter
      ((isClosed_le Complex.continuous_re continuous_const).inter
        ((isClosed_le Complex.continuous_im.abs continuous_const).inter
          (isClosed_eq differentiable_riemannZeta₁.continuous continuous_const))))
    fun s hs => by
      rw [mem_closedBall, dist_eq_norm]
      have ha := Complex.norm_le_abs_re_add_abs_im (s - 1)
      simp only [sub_re, one_re, sub_im, one_im, sub_zero] at ha
      have hr : |s.re - 1| ≤ 1 / 8 := abs_le.mpr ⟨by linarith only [hs.1], by linarith only [hs.2.1]⟩
      linarith only [ha, hr, hs.2.2.1]
  obtain ⟨ε₀, hε₀, hsm⟩ : ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ s : ℂ, |s.im| ≤ 1 → 1 - ε₀ ≤ s.re → riemannZeta₁ s ≠ 0 := by
    rcases S.eq_empty_or_nonempty with he | hne
    · exact ⟨1 / 8, by norm_num, fun s hi hr h0 => (le_or_gt 1 s.re).elim
        (fun h => riemannZeta₁_ne_zero_of_one_le_re h h0)
        fun h => he.subset ⟨by linarith only [hr], h.le, hi, h0⟩⟩
    · obtain ⟨z₀, hz₀, hmin⟩ := hSc.exists_isMinOn hne
        (continuous_const.sub Complex.continuous_re).continuousOn
      have hlt : z₀.re < 1 := lt_of_not_ge fun h => riemannZeta₁_ne_zero_of_one_le_re h hz₀.2.2.2
      refine ⟨min (1 / 8) ((1 - z₀.re) / 2), lt_min (by norm_num) (by linarith only [hlt]),
        fun s hi hr h0 => (le_or_gt 1 s.re).elim (fun h => riemannZeta₁_ne_zero_of_one_le_re h h0)
          fun h => ?_⟩
      have hm : 1 - z₀.re ≤ 1 - s.re :=
        hmin ⟨by linarith only [hr, min_le_left (1 / 8) ((1 - z₀.re) / 2)], h.le, hi, h0⟩
      linarith only [hr, hm, hlt, min_le_right (1 / 8) ((1 - z₀.re) / 2)]
  have hlog4 : 0 < Real.log 4 := zero_lt_one.trans (one_lt_log_of_four_le le_rfl)
  set c_ζ := min (min c₁ (1 / 128)) (ε₀ * Real.log 4)
  refine ⟨c_ζ, lt_min (lt_min hc₁_pos (by norm_num)) (mul_pos hε₀ hlog4),
    (min_le_left _ _).trans (min_le_right _ _), fun s hs => ?_⟩
  have hL4 : Real.log 4 ≤ Real.log (|s.im| + 4) :=
    Real.log_le_log (by norm_num) (by linarith only [abs_nonneg s.im])
  rcases le_or_gt 1 |s.im| with ht | ht
  · exact hlarge s ht ((sub_le_sub_left (div_le_div_of_nonneg_right
      ((min_le_left _ _).trans (min_le_left _ _)) (hlog4.trans_le hL4).le) 1).trans hs)
  · exact hsm s ht.le ((sub_le_sub_left ((div_le_iff₀ (hlog4.trans_le hL4)).mpr
      ((min_le_right _ _).trans (mul_le_mul_of_nonneg_left hL4 hε₀.le))) 1).trans hs)
private lemma dirichlet_complex_zero_free :
    ∃ c_cx : ℝ, 0 < c_cx ∧ c_cx ≤ (1 : ℝ) / 128 ∧
      ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 → χ ^ 2 ≠ 1 →
        ∀ s : ℂ, 1 - c_cx / Real.log ((d : ℝ) * (|s.im| + 4)) ≤ s.re →
          DirichletCharacter.LFunction χ s ≠ 0 := by
  obtain ⟨A, hA1, hAreal, _, _⟩ := exists_zeta_pole_logDeriv_bound
  set K : ℝ := 3 * A + 1860
  have hK : 1863 ≤ K := by dsimp only [K]; linarith only [hA1]
  refine ⟨1 / (32 * K), one_div_pos.mpr (by linarith only [hK]),
    (div_le_div_iff₀ (by linarith only [hK]) (by norm_num)).mpr (by linarith only [hK]),
    fun d _ hd χ hχ hχ2 s hs h0 => ?_⟩
  have hs1 : s.re < 1 := lt_of_not_ge fun h =>
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) h h0
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set Lg := Real.log ((d : ℝ) * (|s.im| + 4))
  have hL1 : 1 < Lg := one_lt_log_of_four_le (by nlinarith only [hd2, abs_nonneg s.im])
  set dl : ℝ := 1 / (4 * K * Lg)
  have hKp : 0 < K * Lg := mul_pos (by linarith only [hK]) (zero_lt_one.trans hL1)
  have hδp : 0 < dl := one_div_pos.mpr (by linarith only [hKp])
  have hδs : dl ≤ 1 / 8 := (div_le_iff₀ (show 0 < 4 * K * Lg by linarith only [hKp])).mpr
    (by nlinarith only [hK, hL1])
  have hcd : (1 / (32 * K)) / Lg = dl / 8 := by dsimp only [dl]; rw [div_div]; ring
  have h1dl : 1 < 1 + dl := lt_add_of_pos_right 1 hδp
  have h98 : 1 + dl ≤ (9 : ℝ) / 8 := by linarith only [hδs]
  have hb1 := landau_dirichlet_re_one_zero hd hχ h1dl h98
    s.im h0 (by linarith only [hs, hcd, hδs]) (by simp)
  rw [inv_sub_same_im_re] at hb1
  have hb2 := (landau_dirichlet_re_no_zero hd hχ2 h1dl h98
    (2 * s.im)).trans (mul_le_mul_of_nonneg_left
      (log_two_mul_le (by linarith only [hd2]) s.im) (by norm_num))
  have hKL : K * Lg = (1 / 4) * (1 / dl) := by dsimp only [dl]; field_simp [hKp.ne']
  exact zfr_341_false hδp (sub_pos.mpr (hs1.trans h1dl))
    (show 1 + dl - s.re ≤ (9 / 8) * dl by linarith only [hs, hcd])
    (trig_ineq_complex χ h1dl s.im) (zeta_real_ld_le hAreal hδp hδs) hb1 hb2
    (show 3 * A + 4 * (310 * Lg) + 310 * (2 * Lg) ≤ (1 / 4) * (1 / dl) by
      rw [← hKL]; dsimp only [K]; nlinarith only [hA1, hL1])
private lemma dirichlet_real_large_im_ne_zero {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {χ : DirichletCharacter ℂ d} (hχ : χ ≠ 1) (hχ2 : χ ^ 2 = 1) {A : ℝ} (hA1 : 1 ≤ A)
    (hAreal : ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
      ‖-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ) - 1 / ((σ : ℂ) - 1)‖ ≤ A)
    {ρ : ℂ} (hρ0 : DirichletCharacter.LFunction χ ρ = 0) (hρ78 : (7 : ℝ) / 8 ≤ ρ.re)
    (hρre : 1 - (1 / (128 * (3 * A + 2480))) / Real.log ((d : ℝ) * (|ρ.im| + 4)) ≤ ρ.re)
    (hbig : 1 / (8 * (3 * A + 2480) * Real.log ((d : ℝ) * (|ρ.im| + 4))) ≤ |ρ.im|) : False := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set K₂ : ℝ := 3 * A + 2480
  have hK₂ : 2483 ≤ K₂ := by dsimp only [K₂]; linarith only [hA1]
  set Lg := Real.log ((d : ℝ) * (|ρ.im| + 4))
  have hL1 : 1 < Lg := one_lt_log_of_four_le (by nlinarith only [hd2, abs_nonneg ρ.im])
  set dl : ℝ := 1 / (16 * K₂ * Lg)
  have hKp : 0 < K₂ * Lg := mul_pos (by linarith only [hK₂]) (zero_lt_one.trans hL1)
  have hδp : 0 < dl := one_div_pos.mpr (by linarith only [hKp])
  have hδs : dl ≤ 1 / 8 := (div_le_iff₀ (show 0 < 16 * K₂ * Lg by linarith only [hKp])).mpr
    (by nlinarith only [hK₂, hL1])
  have hρ1 : ρ.re < 1 := lt_of_not_ge fun h =>
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) h hρ0
  have h2δ : 2 * dl ≤ |ρ.im| := (show 2 * dl = 1 / (8 * K₂ * Lg) by
    dsimp only [dl]; field_simp [hKp.ne']; ring).trans_le hbig
  have h1dl : 1 < 1 + dl := lt_add_of_pos_right 1 hδp
  have h98 : 1 + dl ≤ (9 : ℝ) / 8 := by linarith only [hδs]
  have hb1 := landau_dirichlet_re_one_zero hd hχ h1dl h98 ρ.im hρ0 hρ78 (by simp)
  rw [inv_sub_same_im_re] at hb1
  obtain ⟨Z2, _, _, hpos2, hld2⟩ := landau_zeta_zeros h1dl h98 (2 * ρ.im)
  have hnn2 := Finset.sum_nonneg fun u (hu : u ∈ Z2) =>
    mul_nonneg (Nat.cast_nonneg (analyticOrderNatAt riemannZeta₁ u)) (hpos2 u hu)
  have hp2 : (1 / ((((1 + dl : ℝ) : ℂ) + I * ((2 * ρ.im : ℝ) : ℂ)) - 1)).re ≤ (1 / 17) * (1 / dl) := by
    rw [one_div_sub_re_eq,
      show (((1 + dl : ℝ) : ℂ) + I * ((2 * ρ.im : ℝ) : ℂ)).re - (1 : ℂ).re = dl by simp]
    have hns : 17 * dl ^ 2 ≤ Complex.normSq (((1 + dl : ℝ) : ℂ) + I * ((2 * ρ.im : ℝ) : ℂ) - 1) := by
      rw [Complex.normSq_apply]
      have hr : (((1 + dl : ℝ) : ℂ) + I * ((2 * ρ.im : ℝ) : ℂ) - 1).re = dl := by simp
      have hi : (((1 + dl : ℝ) : ℂ) + I * ((2 * ρ.im : ℝ) : ℂ) - 1).im = 2 * ρ.im := by simp
      rw [hr, hi]; nlinarith only [h2δ, hδp, sq_abs ρ.im]
    rw [show (1 / 17) * (1 / dl) = 1 / (17 * dl) by ring,
      div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hns) (by linarith only [hδp])]
    nlinarith only [hns, hδp]
  have hlog2 : Real.log (|2 * ρ.im| + 4) ≤ 2 * Lg :=
    (show Real.log (|2 * ρ.im| + 4) ≤ 2 * Real.log (|ρ.im| + 4) by
      simpa using log_two_mul_le (le_rfl : (1 : ℝ) ≤ 1) ρ.im).trans (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by linarith only [abs_nonneg ρ.im])
        (by nlinarith only [hd2, abs_nonneg ρ.im])) zero_le_two)
  have hKL : K₂ * Lg = (1 / 16) * (1 / dl) := by dsimp only [dl]; field_simp [hKp.ne']
  have hcd : (1 / (128 * K₂)) / Lg = dl / 8 := by dsimp only [dl]; rw [div_div]; ring
  have hks : 3 * A + 2480 * Lg ≤ (1 / 16) * (1 / dl) := by
    rw [← hKL]; dsimp only [K₂]; nlinarith only [hA1, hL1]
  have hdi := one_div_pos.mpr hδp
  exact zfr_341_false (B1 := 310 * Lg) (B2 := 1240 * Lg + (1 / 17) * (1 / dl)) hδp
    (sub_pos.mpr (hρ1.trans h1dl))
    (show 1 + dl - ρ.re ≤ (9 / 8) * dl by linarith only [hρre, hcd])
    (trig_ineq_quadratic hχ2 h1dl ρ.im) (zeta_real_ld_le hAreal hδp hδs) hb1
    (by linarith only [hld2, hnn2, hp2, hlog2]) (by linarith only [hks, hdi])
private lemma dirichlet_real_at_most_one_zero :
    ∃ c_re : ℝ, 0 < c_re ∧ c_re ≤ (1 : ℝ) / 128 ∧
      ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 → χ ^ 2 = 1 →
        (∀ ρ : ℂ, 1 - c_re / Real.log ((d : ℝ) * (|ρ.im| + 4)) ≤ ρ.re →
          DirichletCharacter.LFunction χ ρ = 0 →
          ρ.im = 0 ∧ ρ.re < 1 ∧
            analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ = 1) ∧
        (∀ ρ₁ ρ₂ : ℂ,
          1 - c_re / Real.log ((d : ℝ) * (|ρ₁.im| + 4)) ≤ ρ₁.re →
          1 - c_re / Real.log ((d : ℝ) * (|ρ₂.im| + 4)) ≤ ρ₂.re →
          DirichletCharacter.LFunction χ ρ₁ = 0 →
          DirichletCharacter.LFunction χ ρ₂ = 0 → ρ₁ = ρ₂) := by
  obtain ⟨A, hA1, hAreal, _, _⟩ := exists_zeta_pole_logDeriv_bound
  set K₁ : ℝ := A + 310; set K₂ : ℝ := 3 * A + 2480
  have hK₁ : 311 ≤ K₁ := by dsimp only [K₁]; linarith only [hA1]
  have hK₂ : 2483 ≤ K₂ := by dsimp only [K₂]; linarith only [hA1]
  have hK12 : K₁ ≤ K₂ := by dsimp only [K₁, K₂]; linarith only [hA1]
  set c_re : ℝ := 1 / (128 * K₂)
  refine ⟨c_re, one_div_pos.mpr (by linarith only [hK₂]),
    (div_le_div_iff₀ (by linarith only [hK₂]) (by norm_num)).mpr (by linarith only [hK₂]),
    fun d _ hd χ hχ hχ2 => ?_⟩
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set L₀ := Real.log ((d : ℝ) * 4)
  have hL₀1 : 1 < L₀ := one_lt_log_of_four_le (by linarith only [hd2])
  set δ₀ : ℝ := 1 / (4 * K₁ * L₀)
  have hK₁p : 0 < K₁ * L₀ := mul_pos (by linarith only [hK₁]) (zero_lt_one.trans hL₀1)
  have hδp : 0 < δ₀ := one_div_pos.mpr (by linarith only [hK₁p])
  have hδs : δ₀ ≤ 1 / 8 := (div_le_iff₀ (show 0 < 4 * K₁ * L₀ by linarith only [hK₁p])).mpr
    (by nlinarith only [hK₁, hL₀1])
  set σ₀ : ℝ := 1 + δ₀
  have hσ₀1 : 1 < σ₀ := by linarith only [hδp]
  have hσ₀2 : σ₀ ≤ 9 / 8 := by linarith only [hδs]
  have hsum_bd : (-deriv (DirichletCharacter.LFunction χ) (σ₀ : ℂ) /
      DirichletCharacter.LFunction χ (σ₀ : ℂ)).re ≥
      310 * L₀ - (5 / 4) * (1 / δ₀) := by
    have hb0 := zeta_real_ld_le hAreal hδp hδs
    have hpi := real_ineq_one_add_char hχ2 hσ₀1
    have hKL : K₁ * L₀ = (1 / 4) * (1 / δ₀) := by dsimp only [δ₀]; field_simp [hK₁p.ne']
    have h1 : A + 310 * L₀ ≤ (1 / 4) * (1 / δ₀) := by
      rw [← hKL]; dsimp only [K₁]; nlinarith only [hA1, hL₀1]
    linarith only [hb0, hpi, h1]
  have hinv0 : ∀ {ρ : ℂ}, ρ.im = 0 → 1 - δ₀ / 4 ≤ ρ.re → ρ.re < 1 →
      (4 / 5) * (1 / δ₀) ≤ (1 / ((σ₀ : ℂ) - ρ)).re := fun {ρ} hi hr hlt => by
    rw [show (σ₀ : ℂ) - ρ = ((σ₀ - ρ.re : ℝ) : ℂ) by rw [Complex.ext_iff]; simp [hi],
      ← ofReal_one, ← ofReal_div, ofReal_re, show (4 / 5) * (1 / δ₀) = 4 / (5 * δ₀) by ring,
      div_le_div_iff₀ (by linarith only [hδp]) (by linarith only [hlt, hδp])]
    linarith only [hr]
  have hc_le : ∀ t : ℝ, c_re / Real.log ((d : ℝ) * (|t| + 4)) ≤ δ₀ / 4 := fun t => by
    have hLt : L₀ ≤ Real.log ((d : ℝ) * (|t| + 4)) :=
      Real.log_le_log (by linarith only [hd2]) (by nlinarith only [hd2, abs_nonneg t])
    exact (div_le_div_of_nonneg_left (one_div_nonneg.mpr (by linarith only [hK₂]))
      (zero_lt_one.trans hL₀1) hLt).trans
      (by rw [show c_re / L₀ = 1 / (128 * K₂ * L₀) by dsimp only [c_re]; rw [div_div],
              show δ₀ / 4 = 1 / (16 * (K₁ * L₀)) by dsimp only [δ₀]; rw [div_div]; ring]
          exact one_div_le_one_div_of_le (mul_pos (by norm_num : (0 : ℝ) < 16) hK₁p)
            (by have hm := mul_le_mul_of_nonneg_right hK12 (zero_lt_one.trans hL₀1).le
                linarith only [hm, hK₁p]))
  have hdi := one_div_pos.mpr hδp
  have hreal : ∀ ρ : ℂ, 1 - c_re / Real.log ((d : ℝ) * (|ρ.im| + 4)) ≤ ρ.re →
      DirichletCharacter.LFunction χ ρ = 0 →
      ρ.im = 0 ∧ ρ.re < 1 ∧ analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ = 1 :=
    fun ρ hρre hρ0 => by
      have hρ1 : ρ.re < 1 := lt_of_not_ge fun h =>
        DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) h hρ0
      have hρd : 1 - δ₀ / 4 ≤ ρ.re := by linarith only [hρre, hc_le ρ.im]
      have hρ78 : (7 : ℝ) / 8 ≤ ρ.re := by linarith only [hρd, hδs]
      have him0 : ρ.im = 0 := by
        by_contra hne0
        rcases le_or_gt (δ₀ / 2) |ρ.im| with hbig | hsm
        · have hL0 : L₀ ≤ Real.log ((d : ℝ) * (|ρ.im| + 4)) :=
            Real.log_le_log (by linarith only [hd2]) (by nlinarith only [hd2, abs_nonneg ρ.im])
          exact dirichlet_real_large_im_ne_zero hd hχ hχ2 hA1 hAreal hρ0 hρ78 hρre
            ((show 1 / (8 * K₂ * Real.log ((d : ℝ) * (|ρ.im| + 4))) ≤ δ₀ / 2 by
                rw [show δ₀ / 2 = 1 / (8 * (K₁ * L₀)) by dsimp only [δ₀]; ring]
                exact one_div_le_one_div_of_le (mul_pos (by norm_num) hK₁p)
                  (by have := mul_le_mul hK12 hL0 (zero_lt_one.trans hL₀1).le
                        (by linarith only [hK₂])
                      linarith only [this])).trans hbig)
        · set ρ' := starRingEnd ℂ ρ
          have hne : ρ ≠ ρ' := fun e => hne0 (by have := congrArg Complex.im e; simp [ρ'] at this; linarith)
          have hρ'0 : DirichletCharacter.LFunction χ ρ' = 0 := by
            rw [LFunction_conj_of_quadratic hχ hχ2, hρ0, map_zero]
          have hi8 : |ρ.im| ≤ 1 / 8 := by linarith only [hsm, hδs]
          have hb1 := landau_dirichlet_re_two_zeros hd hχ hσ₀1 hσ₀2 hne hρ0 hρ78 hi8 hρ'0
            (by simpa [ρ'] using hρ78) (by simpa [ρ'] using hi8)
          have hr1 : (16 / 25) * (1 / δ₀) ≤ (1 / ((σ₀ : ℂ) - ρ)).re := by
            set u := σ₀ - ρ.re
            have hns : Complex.normSq ((σ₀ : ℂ) - ρ) = u ^ 2 + ρ.im ^ 2 := by
              rw [Complex.normSq_apply]; simp [u, sq]
            have hle : u ^ 2 + ρ.im ^ 2 ≤ (5 / 4) * u ^ 2 := by
              have h1 : ρ.im ^ 2 ≤ (δ₀ / 2) ^ 2 := (sq_abs ρ.im).symm.trans_le ((sq_le_sq₀ (abs_nonneg _) (half_pos hδp).le).mpr hsm.le)
              have h2 : δ₀ < u := by dsimp only [u, σ₀]; linarith only [hρ1]
              nlinarith only [h1, h2, hδp]
            rw [one_div_sub_re_eq, hns, ofReal_re,
              show (16 / 25) * (1 / δ₀) = 16 / (25 * δ₀) by ring,
              div_le_div_iff₀ (by linarith only [hδp]) (by nlinarith only [hρ1, hδp, sq_nonneg ρ.im])]
            nlinarith only [hle, hρ1, hρd, hδp]
          have hr2 : (1 / ((σ₀ : ℂ) - ρ')).re = (1 / ((σ₀ : ℂ) - ρ)).re := by
            simp [Complex.normSq_apply, ρ']
          linarith only [hsum_bd, hb1, hr1, hr2, hdi]
      refine ⟨him0, hρ1, ?_⟩
      have han : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) univ :=
        fun z _ => (DirichletCharacter.differentiable_LFunction hχ).analyticAt z
      have hnt : analyticOrderAt (DirichletCharacter.LFunction χ) ρ ≠ ⊤ :=
        han.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ 2) (mem_univ ρ)
          (by rw [(han 2 trivial).analyticOrderAt_eq_zero.mpr
                (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) (by norm_num))]
              exact ENat.zero_ne_top)
      have hmp : 1 ≤ analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ :=
        Nat.pos_of_ne_zero fun h0 => ((han ρ trivial).analyticOrderAt_eq_zero.mp
          (by rw [← Nat.cast_analyticOrderNatAt hnt, h0, Nat.cast_zero])) hρ0
      by_contra hne1
      have hb1 := landau_dirichlet_re_mult_zero hd hχ hσ₀1 hσ₀2 hρ0 hρ78 (by simp [him0]) (by omega)
      linarith only [hsum_bd, hb1, hinv0 him0 hρd hρ1, hdi]
  refine ⟨hreal, fun ρ₁ ρ₂ hr1 hr2 h01 h02 => by_contra fun hne => ?_⟩
  obtain ⟨hi1, hl1, _⟩ := hreal ρ₁ hr1 h01; obtain ⟨hi2, hl2, _⟩ := hreal ρ₂ hr2 h02
  have hd1 : 1 - δ₀ / 4 ≤ ρ₁.re := by linarith only [hr1, hc_le ρ₁.im]
  have hd2' : 1 - δ₀ / 4 ≤ ρ₂.re := by linarith only [hr2, hc_le ρ₂.im]
  have hb1 := landau_dirichlet_re_two_zeros hd hχ hσ₀1 hσ₀2 hne h01 (by linarith only [hd1, hδs])
    (by simp [hi1]) h02 (by linarith only [hd2', hδs]) (by simp [hi2])
  linarith only [hsum_bd, hb1, hinv0 hi1 hd1 hl1, hinv0 hi2 hd2' hl2, hdi]
private lemma isPrimitive_ne_one {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {χ : DirichletCharacter ℂ d} (hχ : χ.IsPrimitive) : χ ≠ 1 := by
  intro h1
  have hc : χ.conductor = d := hχ
  rw [h1, DirichletCharacter.conductor_one] at hc
  omega
private lemma landau_page_unique :
    ∃ c_lp : ℝ, 0 < c_lp ∧ c_lp ≤ (1 : ℝ) / 128 ∧
      ∀ M : ℕ, 4 ≤ M →
        ∀ (d₁ : ℕ) [NeZero d₁], d₁ ∈ Finset.Icc 2 M →
        ∀ (d₂ : ℕ) [NeZero d₂], d₂ ∈ Finset.Icc 2 M →
        ∀ (χ₁ : DirichletCharacter ℂ d₁) (χ₂ : DirichletCharacter ℂ d₂),
          χ₁.IsPrimitive → χ₂.IsPrimitive → χ₁ ^ 2 = 1 → χ₂ ^ 2 = 1 →
          (¬ ∃ h : d₁ = d₂, h ▸ χ₁ = χ₂) →
          ∀ β₁ β₂ : ℝ,
            1 - c_lp / Real.log ((M : ℝ) * 4) ≤ β₁ → β₁ < 1 →
            1 - c_lp / Real.log ((M : ℝ) * 4) ≤ β₂ → β₂ < 1 →
            DirichletCharacter.LFunction χ₁ (β₁ : ℂ) = 0 →
            DirichletCharacter.LFunction χ₂ (β₂ : ℂ) = 0 → False := by
  obtain ⟨A, hA1, hAreal, _, _⟩ := exists_zeta_pole_logDeriv_bound
  set K : ℝ := A + 1240
  have hK : 1241 ≤ K := by simp only [K]; linarith
  set c_lp : ℝ := 1 / (16 * K)
  refine ⟨c_lp, by positivity, by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith,
    fun M hM d₁ _ hd₁ d₂ _ hd₂ χ₁ χ₂ hp1 hp2 hq1 hq2 hne β₁ β₂ hβ₁ hβ₁1 hβ₂ hβ₂1 h01 h02 => ?_⟩
  obtain ⟨hd₁2, hd₁M⟩ := Finset.mem_Icc.mp hd₁
  obtain ⟨hd₂2, hd₂M⟩ := Finset.mem_Icc.mp hd₂
  have hM4 : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  set Lg := Real.log ((M : ℝ) * 4)
  have hL1 : 1 < Lg := one_lt_log_of_four_le (by linarith)
  set dl : ℝ := 1 / (4 * K * Lg)
  have hδ_pos : 0 < dl := by positivity
  have hδ_small : dl ≤ (1 : ℝ) / 8 := by rw [div_le_iff₀ (by positivity)]; nlinarith
  set σ : ℝ := 1 + dl
  have hσ1 : 1 < σ := by linarith
  have hσ2 : σ ≤ (9 : ℝ) / 8 := by linarith
  have hc_eq : c_lp / Lg = dl / 4 := by simp only [c_lp, dl, div_div]; ring_nf
  have : NeZero (d₁ * d₂) := NeZero.mul
  have hψne : prodChar χ₁ χ₂ ≠ 1 :=
    dirichletChar_mul_ne_one_of_distinct_primitive_quadratic hp1 hp2 hq1 hne
  have hlp := real_ineq_landau_page hq1 hq2 hσ1
  have hb0 : (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re ≤ 1 / dl + A := by
    have h := (Complex.re_le_norm _).trans (hAreal σ hσ1 (by linarith))
    have hp : (1 / ((σ : ℂ) - 1)).re = 1 / dl := by
      rw [show (σ : ℂ) - 1 = (dl : ℂ) by simp [σ], ← ofReal_one, ← ofReal_div, ofReal_re]
    rw [sub_re, hp] at h; linarith
  have hb1 := landau_dirichlet_re_one_zero hd₁2 (isPrimitive_ne_one hd₁2 hp1) hσ1 hσ2 0
    h01 (by simp; linarith) (by simp)
  have hb2 := landau_dirichlet_re_one_zero hd₂2 (isPrimitive_ne_one hd₂2 hp2) hσ1 hσ2 0
    h02 (by simp; linarith) (by simp)
  have hb3 := landau_dirichlet_re_no_zero (show 2 ≤ d₁ * d₂ by nlinarith) hψne hσ1 hσ2 0
  simp only [ofReal_zero, mul_zero, add_zero, abs_zero, zero_add] at hb1 hb2 hb3
  have hr1 : (1 / ((σ : ℂ) - (β₁ : ℂ))).re = 1 / (σ - β₁) := by
    rw [← ofReal_sub, ← ofReal_one, ← ofReal_div, ofReal_re]
  have hr2 : (1 / ((σ : ℂ) - (β₂ : ℂ))).re = 1 / (σ - β₂) := by
    rw [← ofReal_sub, ← ofReal_one, ← ofReal_div, ofReal_re]
  rw [hr1] at hb1
  rw [hr2] at hb2
  have hld1 : Real.log ((d₁ : ℝ) * 4) ≤ Lg :=
    Real.log_le_log (by positivity)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd₁M) (by norm_num))
  have hld2 : Real.log ((d₂ : ℝ) * 4) ≤ Lg :=
    Real.log_le_log (by positivity)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd₂M) (by norm_num))
  have hld3 : Real.log (((d₁ * d₂ : ℕ) : ℝ) * 4) ≤ 2 * Lg := by
    rw [show 2 * Lg = Real.log (((M : ℝ) * 4) ^ (2 : ℕ)) by
      simp only [Lg]; rw [Real.log_pow]; norm_num]
    refine Real.log_le_log (by positivity) ?_
    have h1 : (d₁ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hd₁M
    have h2 : (d₂ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hd₂M
    have h3 : (d₁ : ℝ) * (d₂ : ℝ) ≤ (M : ℝ) * (M : ℝ) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    push_cast
    nlinarith
  have hcomb : 1 / (σ - β₁) + 1 / (σ - β₂) ≤ 1 / dl + K * Lg := by
    have : A + 1240 * Lg ≤ K * Lg := by simp only [K]; nlinarith
    linarith
  have hKL : K * Lg = 1 / (4 * dl) := by
    simp only [dl]; field_simp [hL1.ne', (show K ≠ 0 by linarith)]
  have hl1 : (4 : ℝ) / (5 * dl) ≤ 1 / (σ - β₁) := by
    rw [div_le_div_iff₀ (by positivity) (by linarith)]; simp only [σ]; linarith
  have hl2 : (4 : ℝ) / (5 * dl) ≤ 1 / (σ - β₂) := by
    rw [div_le_div_iff₀ (by positivity) (by linarith)]; simp only [σ]; linarith
  have hrhs : 1 / dl + K * Lg = (5 : ℝ) / (4 * dl) := by
    rw [hKL]; field_simp [hδ_pos.ne']; ring
  have hcontra : (8 : ℝ) / (5 * dl) ≤ (5 : ℝ) / (4 * dl) := by
    have h8 : (4 : ℝ) / (5 * dl) + (4 : ℝ) / (5 * dl) = (8 : ℝ) / (5 * dl) := by ring
    linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at hcontra
  linarith
private lemma log_shift_le_two_mul {m : ℝ} (hm : 1 ≤ m) {t u : ℝ} (hu : |u - t| ≤ 1) :
    Real.log (m * (|u| + 4)) ≤ 2 * Real.log (m * (|t| + 4)) := by
  have hu_le : |u| ≤ |t| + 1 := by
    have htri := abs_add_le (u - t) t
    rw [sub_add_cancel] at htri
    linarith
  rw [show (2 : ℝ) * Real.log (m * (|t| + 4)) =
    Real.log ((m * (|t| + 4)) ^ (2 : ℕ)) by rw [Real.log_pow]; norm_num]
  refine Real.log_le_log (by positivity) ?_
  have h1 : |u| + 4 ≤ (|t| + 4) ^ (2 : ℕ) := by nlinarith [abs_nonneg t]
  have h2 : m * (|u| + 4) ≤ m * (|t| + 4) ^ (2 : ℕ) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  have h3 : m ≤ m ^ (2 : ℕ) := by nlinarith
  nlinarith [sq_nonneg (|t| + 4)]
private lemma entire_logDeriv_on_zfr {c₀ A : ℝ} (hc₀ : 0 < c₀)
    (hc₀_hi : c₀ ≤ (1 : ℝ) / 2048) (hA1 : 1 ≤ A) :
    ∃ C_u : ℝ, 0 < C_u ∧
      ∀ (K : ℝ), 1 ≤ K → ∀ (f : ℂ → ℂ), Differentiable ℂ f →
        (∀ s : ℂ, 1 < s.re → s.re ≤ 2 → ‖-deriv f s / f s‖ ≤ 2 / (s.re - 1) + A) →
        (∀ s : ℂ, 1 < s.re → s.re ≤ 5 / 4 → (s.re - 1) ^ (2 : ℕ) / 6 ≤ ‖f s‖) →
        (∀ z : ℂ, (1 : ℝ) / 2 ≤ z.re → z.re ≤ 3 → ‖f z‖ ≤ 3 * (K * (|z.im| + 4)) ^ (2 : ℕ)) →
        ∀ (S₀ : Finset ℂ), S₀.card ≤ 1 →
          (∀ ρ ∈ S₀, f ρ = 0 ∧ ρ.re < 1 ∧ analyticOrderNatAt f ρ = 1) →
          (∀ z : ℂ, 1 - 16 * c₀ / Real.log (K * (|z.im| + 4)) ≤ z.re → f z = 0 → z ∈ S₀) →
          ∀ s : ℂ, 1 - c₀ / Real.log (K * (|s.im| + 4)) ≤ s.re → s.re ≤ 2 →
            (∀ ρ ∈ S₀, s ≠ ρ) →
            f s ≠ 0 ∧ ‖-deriv f s / f s + ∑ ρ ∈ S₀, 1 / (s - ρ)‖ ≤
              C_u * (Real.log (K * (|s.im| + 4))) ^ (3 : ℕ) := by
  have hc₀2 : 0 < c₀ ^ (2 : ℕ) := sq_pos_of_pos hc₀
  set Kb : ℝ := Real.log (21 / (8 * c₀ ^ (2 : ℕ)))
  have hKb : 0 < Kb := Real.log_pos ((one_lt_div (mul_pos (by norm_num) hc₀2)).mpr
    (by nlinarith only [hc₀, hc₀_hi]))
  set C_u : ℝ := max (3 / (4 * c₀) + A) (2 * (Kb + 4) / c₀ + 1 / (6 * c₀))
  refine ⟨C_u, lt_of_lt_of_le (by positivity) (le_max_left _ _),
    fun K hK1 f hf hfr hflo hfhi S₀ hSc hSp hzfr s hs1 hs2 hsne => ?_⟩
  set Lg := Real.log (K * (|s.im| + 4))
  have hKs4 : 4 ≤ K * (|s.im| + 4) :=
    (by norm_num : (4 : ℝ) ≤ 1 * 4).trans (mul_le_mul hK1 (by linarith only [abs_nonneg s.im])
      (by norm_num) (zero_le_one.trans hK1))
  have hL1 : 1 < Lg := one_lt_log_of_four_le hKs4
  have hL_L3 : Lg ≤ Lg ^ (3 : ℕ) := le_self_pow₀ hL1.le (by norm_num)
  have hL2_L3 : Lg ^ (2 : ℕ) ≤ Lg ^ (3 : ℕ) := by
    simpa [pow_succ] using mul_le_mul_of_nonneg_left hL1.le (sq_nonneg Lg)
  have hsf : f s ≠ 0 := fun h0 => hsne s (hzfr s (le_trans (sub_le_sub_left
    (div_le_div_of_nonneg_right (by linarith only [hc₀]) (zero_le_one.trans hL1.le)) 1) hs1) h0) rfl
  refine ⟨hsf, ?_⟩
  set η : ℝ := 4 * c₀ / Lg
  have hη_pos : 0 < η := div_pos (mul_pos (by norm_num) hc₀) (zero_lt_one.trans hL1)
  have hL3_nn : 0 ≤ Lg ^ (3 : ℕ) := pow_nonneg (zero_le_one.trans hL1.le) 3
  rcases le_or_gt (1 + η) s.re with hright | hleft
  · have h1 := (hfr s (by linarith only [hright, hη_pos]) hs2).trans
      (add_le_add_left (div_le_div_of_nonneg_left zero_le_two hη_pos (by linarith only [hright])) A)
    have h2 : ‖∑ ρ ∈ S₀, (1 : ℂ) / (s - ρ)‖ ≤ 1 / η :=
      ((norm_sum_le _ _).trans (Finset.sum_le_sum (g := fun _ => 1 / η) fun ρ hρ => by
        rw [norm_div, norm_one]; exact one_div_le_one_div_of_le hη_pos
          ((by linarith only [hright, (hSp ρ hρ).2.1] : η ≤ s.re - ρ.re).trans
            ((by simp : s.re - ρ.re = (s - ρ).re).trans_le (Complex.re_le_norm _))))).trans
        (by rw [Finset.sum_const, nsmul_eq_mul]; exact (mul_le_mul_of_nonneg_right
              (by exact_mod_cast hSc) (one_div_nonneg.mpr hη_pos.le)).trans (one_mul _).le)
    have h3 : 2 / η + 1 / η = 3 / (4 * c₀) * Lg := by
      dsimp only [η]; field_simp [hc₀.ne', (zero_lt_one.trans hL1).ne']; ring
    have ha := mul_le_mul_of_nonneg_left hL_L3 (div_nonneg zero_le_three (by positivity) : 0 ≤ 3 / (4 * c₀))
    have hb := mul_le_mul_of_nonneg_left (hL1.le.trans hL_L3) (zero_le_one.trans hA1)
    exact ((norm_add_le _ _).trans (add_le_add h1 h2)).trans
      ((by rw [add_mul]; linarith only [h3, ha, hb] : _ ≤ (3 / (4 * c₀) + A) * Lg ^ (3 : ℕ)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hL3_nn))
  · set s₀ : ℂ := ((1 + η : ℝ) : ℂ) + I * (s.im : ℂ)
    set R : ℝ := 24 * c₀ / Lg
    have hR_pos : 0 < R := div_pos (mul_pos (by norm_num) hc₀) (zero_lt_one.trans hL1)
    have hR_hi : R ≤ (1 : ℝ) / 4 := (div_le_iff₀ (zero_lt_one.trans hL1)).mpr (by linarith only [hc₀_hi, hL1])
    have hη_hi : η ≤ (1 : ℝ) / 4 := (div_le_iff₀ (zero_lt_one.trans hL1)).mpr (by linarith only [hc₀_hi, hL1])
    have ha_pos : 0 < (8 * c₀ ^ (2 : ℕ) / 3) / Lg ^ (2 : ℕ) := by positivity
    have hs₀_lo : (8 * c₀ ^ (2 : ℕ) / 3) / Lg ^ (2 : ℕ) ≤ ‖f s₀‖ :=
      (by dsimp only [η]; ring_nf; exact le_rfl : _ ≤ η ^ (2 : ℕ) / 6).trans
        (by simpa [s₀] using hflo s₀ (by simp [s₀, hη_pos]) (by simp [s₀]; linarith only [hη_hi]))
    set B : ℝ := (Kb + 4) * Lg
    have hB_pos : 0 < B := mul_pos (by linarith only [hKb]) (zero_lt_one.trans hL1)
    obtain ⟨Z, hZ, _, hld⟩ := hadamard_landau_logDeriv hf
      (norm_pos_iff.mp (lt_of_lt_of_le ha_pos hs₀_lo)) hR_pos hB_pos fun z hz => by
        have hzn : ‖z - s₀‖ = R := by simpa [mem_sphere, dist_eq_norm] using hz
        have hre := abs_le.mp ((show |z.re - (1 + η)| ≤ ‖z - s₀‖ by
          simpa [s₀] using Complex.abs_re_le_norm (z - s₀)).trans_eq hzn)
        have habs : |z.im - s.im| ≤ R := (show |z.im - s.im| ≤ ‖z - s₀‖ by
          simpa [s₀] using Complex.abs_im_le_norm (z - s₀)).trans_eq hzn
        have htri := abs_add_le (z.im - s.im) s.im; rw [sub_add_cancel] at htri
        have hzim : K * (|z.im| + 4) ≤ (3 : ℝ) / 2 * (K * (|s.im| + 4)) := by
          rw [← mul_left_comm]; exact mul_le_mul_of_nonneg_left
            (by linarith only [habs, htri, hR_hi, abs_nonneg s.im]) (zero_le_one.trans hK1)
        have hLsq : Lg ^ (2 : ℕ) ≤ Real.exp (2 * Lg) :=
          ((sq_le_sq₀ (zero_le_one.trans hL1.le) (Real.exp_nonneg Lg)).mpr
            (by linarith only [Real.add_one_le_exp Lg])).trans_eq
            (by rw [← Real.exp_nat_mul]; norm_num)
        have hKexp : 21 / (8 * c₀ ^ (2 : ℕ)) ≤ Real.exp (Kb * Lg) := by
          rw [← Real.exp_log (by positivity : 0 < 21 / (8 * c₀ ^ (2 : ℕ)))]
          exact Real.exp_le_exp.mpr (le_mul_of_one_le_right hKb.le hL1.le)
        have hexp2L : (K * (|s.im| + 4)) ^ (2 : ℕ) = Real.exp (2 * Lg) := by
          rw [show (2 : ℝ) * Lg = ((2 : ℕ) : ℝ) * Lg by norm_num, Real.exp_nat_mul,
            Real.exp_log (lt_of_lt_of_le (by norm_num) hKs4)]
        calc ‖f z‖ ≤ 3 * ((3 : ℝ) / 2 * (K * (|s.im| + 4))) ^ (2 : ℕ) :=
              (hfhi z (by linarith only [hre.1, hη_pos, hR_hi])
                (by linarith only [hre.2, hη_hi, hR_hi])).trans
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hzim 2) zero_le_three)
          _ ≤ 7 * Real.exp (2 * Lg) := by
              rw [← hexp2L, mul_pow, ← mul_assoc]
              exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
          _ = ((8 * c₀ ^ (2 : ℕ) / 3) / Lg ^ (2 : ℕ)) *
                ((21 / (8 * c₀ ^ (2 : ℕ))) * Lg ^ (2 : ℕ) * Real.exp (2 * Lg)) := by
              field_simp [hc₀.ne', (zero_lt_one.trans hL1).ne']; ring
          _ ≤ ((8 * c₀ ^ (2 : ℕ) / 3) / Lg ^ (2 : ℕ)) * Real.exp B :=
              mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
                (mul_le_mul hKexp hLsq (sq_nonneg Lg) (Real.exp_nonneg _))
                (Real.exp_nonneg _)).trans_eq
                (by rw [← Real.exp_add, ← Real.exp_add]; dsimp only [B]; ring_nf)) ha_pos.le
          _ ≤ ‖f s₀‖ * Real.exp B := mul_le_mul_of_nonneg_right hs₀_lo (Real.exp_nonneg _)
    have hZ_sub : Z ⊆ S₀ := fun ρ hρ => by
      obtain ⟨hρb, hρ0⟩ := (hZ ρ).mp hρ
      have hρn : ‖ρ - s₀‖ ≤ R / 2 := by simpa [mem_closedBall, dist_eq_norm] using hρb
      have hre := (abs_le.mp (by simpa [s₀] using (Complex.abs_re_le_norm (ρ - s₀)).trans hρn)).1
      have him : |ρ.im - s.im| ≤ 1 :=
        (by simpa [s₀] using (Complex.abs_im_le_norm (ρ - s₀)).trans hρn : _ ≤ R / 2).trans
          (by linarith only [hR_hi])
      have hlogρ : 0 < Real.log (K * (|ρ.im| + 4)) := zero_lt_one.trans (one_lt_log_of_four_le
        ((by norm_num : (4 : ℝ) ≤ 1 * 4).trans (mul_le_mul hK1 (by linarith only [abs_nonneg ρ.im])
          (by norm_num) (zero_le_one.trans hK1))))
      have h2 : 8 * c₀ / Lg ≤ 16 * c₀ / Real.log (K * (|ρ.im| + 4)) := by
        rw [show 8 * c₀ / Lg = 16 * c₀ / (2 * Lg) by ring]
        exact div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hc₀.le) hlogρ
          (log_shift_le_two_mul hK1 him)
      have heq : η - R / 2 = -(8 * c₀ / Lg) := by dsimp only [η, R]; ring
      exact hzfr ρ (by linarith only [hre, heq, h2]) hρ0
    have hs_mem : s ∈ closedBall s₀ (R / 4) := by
      rw [mem_closedBall, dist_eq_norm, show s - s₀ = ((s.re - (1 + η) : ℝ) : ℂ) by
        rw [Complex.ext_iff]; simp [s₀], Complex.norm_real, Real.norm_eq_abs,
        abs_of_neg (sub_neg.mpr hleft)]
      have : η + c₀ / Lg ≤ R / 4 := by
        dsimp only [η, R]
        rw [show 4 * c₀ / Lg + c₀ / Lg = 5 * c₀ / Lg by ring,
          show 24 * c₀ / Lg / 4 = 6 * c₀ / Lg by ring]
        exact div_le_div_of_nonneg_right (by linarith only [hc₀]) (zero_le_one.trans hL1.le)
      linarith only [hs1, this]
    have hres := hld s hs_mem hsf
    rw [show ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (s - ρ) = ∑ ρ ∈ Z, (1 : ℂ) / (s - ρ) from
      Finset.sum_congr rfl fun ρ hρ => by rw [(hSp ρ (hZ_sub hρ)).2.2, Nat.cast_one],
      show 48 * B / R = (2 * (Kb + 4) / c₀) * Lg ^ (2 : ℕ) by
        dsimp only [B, R]; field_simp [hc₀.ne', (zero_lt_one.trans hL1).ne']; ring] at hres
    have hsd : ‖∑ ρ ∈ S₀ \ Z, (1 : ℂ) / (s - ρ)‖ ≤ (1 / (6 * c₀)) * Lg :=
      ((norm_sum_le _ _).trans (Finset.sum_le_sum (g := fun _ => 1 / (R / 4)) fun ρ hρ => by
        obtain ⟨hρS, hρnZ⟩ := Finset.mem_sdiff.mp hρ
        have hnb : R / 2 < dist ρ s₀ := lt_of_not_ge fun hb => hρnZ ((hZ ρ).mpr ⟨hb, (hSp ρ hρS).1⟩)
        rw [norm_div, norm_one]; exact one_div_le_one_div_of_le (div_pos hR_pos (by norm_num))
          (by rw [← dist_eq_norm, dist_comm]
              linarith only [dist_triangle ρ s s₀, hnb, mem_closedBall.mp hs_mem]))).trans
        (by rw [Finset.sum_const, nsmul_eq_mul]
            exact (mul_le_mul_of_nonneg_right (by exact_mod_cast
              (Finset.card_le_card Finset.sdiff_subset).trans hSc : ((S₀ \ Z).card : ℝ) ≤ 1)
              (by positivity)).trans_eq (by
                dsimp only [R]; field_simp [hc₀.ne', (zero_lt_one.trans hL1).ne']; ring))
    rw [show -deriv f s / f s + ∑ ρ ∈ S₀, (1 : ℂ) / (s - ρ) =
      (-deriv f s / f s + ∑ ρ ∈ Z, (1 : ℂ) / (s - ρ)) + ∑ ρ ∈ S₀ \ Z, (1 : ℂ) / (s - ρ) by
        rw [← Finset.sum_sdiff hZ_sub]; ring]
    have ha := mul_le_mul_of_nonneg_left hL2_L3 (by positivity : 0 ≤ 2 * (Kb + 4) / c₀)
    have hb := mul_le_mul_of_nonneg_left hL_L3 (by positivity : 0 ≤ 1 / (6 * c₀))
    exact ((norm_add_le _ _).trans (add_le_add hres hsd)).trans
      ((show _ ≤ (2 * (Kb + 4) / c₀ + 1 / (6 * c₀)) * Lg ^ (3 : ℕ) by
          rw [add_mul]; linarith only [ha, hb]).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hL3_nn))
private lemma zeta_logDeriv_on_zfr {c₀ A : ℝ} (hc₀ : 0 < c₀) (hc₀_hi : c₀ ≤ (1 : ℝ) / 2048)
    (hA1 : 1 ≤ A)
    (hζ_le : ∀ s : ℂ, 1 < s.re → s.re ≤ 2 →
      ‖-deriv riemannZeta s / riemannZeta s‖ ≤ 1 / (s.re - 1) + A)
    (hzfr : ∀ z : ℂ, 1 - 16 * c₀ / Real.log (|z.im| + 4) ≤ z.re → riemannZeta₁ z ≠ 0) :
    ∃ C_z : ℝ, 0 < C_z ∧
      ∀ s : ℂ, 1 - c₀ / Real.log (|s.im| + 4) ≤ s.re → s.re ≤ 2 → s ≠ 1 →
        riemannZeta s ≠ 0 ∧
          ‖-deriv riemannZeta s / riemannZeta s - 1 / (s - 1)‖ ≤
            C_z * (Real.log (|s.im| + 4)) ^ (3 : ℕ) := by
  obtain ⟨C_u, hC, hu⟩ := entire_logDeriv_on_zfr hc₀ hc₀_hi hA1
  refine ⟨C_u, hC, fun s hs1 hs2 hsne => ?_⟩
  obtain ⟨hnz1, hbd⟩ := hu 1 le_rfl riemannZeta₁ differentiable_riemannZeta₁
    (fun w hw1 hw2 => by
      have hne : w ≠ 1 := fun e => by simp [e] at hw1
      rw [neg_logDeriv_riemannZeta₁ hne (riemannZeta_ne_zero_of_one_lt_re hw1)]
      have hp : ‖(1 : ℂ) / (w - 1)‖ ≤ 1 / (w.re - 1) := by
        rw [norm_div, norm_one]; exact one_div_le_one_div_of_le (sub_pos.mpr hw1)
          ((by simp : w.re - 1 = (w - 1).re).trans_le (Complex.re_le_norm _))
      exact (norm_sub_le _ _).trans (by
        rw [show 2 / (w.re - 1) = 1 / (w.re - 1) + 1 / (w.re - 1) by ring]
        linarith only [hζ_le w hw1 hw2, hp]))
    (fun _ h1 h2 => norm_riemannZeta₁_ge_of_one_lt_re h1 (h2.trans (by norm_num)))
    (fun _ h1 h2 => by simpa using norm_riemannZeta₁_le h1 h2)
    ∅ (by simp) (by simp) (fun z hz h0 => (hzfr z (by simpa using hz) h0).elim)
    s (by simpa using hs1) hs2 (by simp)
  have hsζ : riemannZeta s ≠ 0 := by
    rw [riemannZeta_eq_inv_sub_mul hsne]; exact mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr hsne)) hnz1
  exact ⟨hsζ, by simpa [neg_logDeriv_riemannZeta₁ hsne hsζ] using hbd⟩
private lemma dirichlet_logDeriv_on_zfr {c₀ A : ℝ} (hc₀ : 0 < c₀)
    (hc₀_hi : c₀ ≤ (1 : ℝ) / 2048) (hA1 : 1 ≤ A)
    (hL_le : ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d) (s : ℂ),
      1 < s.re → s.re ≤ 2 →
      ‖-deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖ ≤
        1 / (s.re - 1) + A) :
    ∃ C_d : ℝ, 0 < C_d ∧
      ∀ (M : ℕ), 4 ≤ M → ∀ (d : ℕ) [NeZero d], d ∈ Finset.Icc 2 M →
        ∀ (χ : DirichletCharacter ℂ d), χ ≠ 1 →
        ∀ (S₀ : Finset ℂ), S₀.card ≤ 1 →
          (∀ ρ ∈ S₀, DirichletCharacter.LFunction χ ρ = 0 ∧ ρ.re < 1 ∧
            analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ = 1) →
          (∀ z : ℂ, 1 - 16 * c₀ / Real.log ((M : ℝ) * (|z.im| + 4)) ≤ z.re →
            DirichletCharacter.LFunction χ z = 0 → z ∈ S₀) →
          ∀ s : ℂ, 1 - c₀ / Real.log ((M : ℝ) * (|s.im| + 4)) ≤ s.re → s.re ≤ 2 →
            (∀ ρ ∈ S₀, s ≠ ρ) →
            DirichletCharacter.LFunction χ s ≠ 0 ∧
              ‖-deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s +
                  ∑ ρ ∈ S₀, 1 / (s - ρ)‖ ≤
                C_d * (Real.log ((M : ℝ) * (|s.im| + 4))) ^ (3 : ℕ) := by
  obtain ⟨C_u, hC, hu⟩ := entire_logDeriv_on_zfr hc₀ hc₀_hi hA1
  refine ⟨C_u, hC, fun M hM d _ hd χ hχ S₀ hSc hSp hzfr s hs1 hs2 hsne => ?_⟩
  obtain ⟨hd2, hdM⟩ := Finset.mem_Icc.mp hd
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
  exact hu M hM1 _ (DirichletCharacter.differentiable_LFunction hχ)
    (fun w hw1 hw2 => (hL_le d χ w hw1 hw2).trans (add_le_add_left
      (div_le_div_of_nonneg_right one_le_two (sub_pos.mpr hw1).le) A))
    (fun w hw1 hw2 => (div_le_div_of_nonneg_right
      (by simpa [sq] using mul_le_of_le_one_right (sub_pos.mpr hw1).le (by linarith only [hw2]))
      (by norm_num)).trans (norm_LFunction_ge_of_one_lt_re χ hw1 (hw2.trans (by norm_num))))
    (fun z hz1 hz2 => by
      have hMz : 1 ≤ (M : ℝ) * (|z.im| + 4) :=
        one_le_mul_of_one_le_of_one_le hM1 (by linarith only [abs_nonneg z.im])
      calc ‖DirichletCharacter.LFunction χ z‖ ≤ 2 * ((M : ℝ) * (|z.im| + 4)) := by
            rw [← mul_assoc]; exact (norm_LFunction_le hd2 hχ hz1 hz2).trans
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hdM)
                zero_le_two) (by linarith only [abs_nonneg z.im]))
        _ ≤ 3 * ((M : ℝ) * (|z.im| + 4)) ^ (2 : ℕ) :=
            (mul_le_mul_of_nonneg_right (by norm_num) (zero_le_one.trans hMz)).trans
              (mul_le_mul_of_nonneg_left (le_self_pow₀ hMz (by norm_num)) zero_le_three))
    S₀ hSc hSp hzfr s hs1 hs2 hsne
private def CleanLogDeriv (c₀ C₀ : ℝ) (M : ℕ) {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) : Prop :=
  ∀ s : ℂ,
    1 - c₀ / Real.log ((M : ℝ) * (|s.im| + 4)) ≤ s.re → s.re ≤ 2 →
    DirichletCharacter.LFunction χ s ≠ 0 ∧
      ‖-deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖
        ≤ C₀ * (Real.log ((M : ℝ) * (|s.im| + 4))) ^ (3 : ℕ)
private def LandauPageLogDeriv : Prop :=
  ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ c₀ ≤ (1 : ℝ) / 8 ∧ 0 < C₀ ∧
    (∀ s : ℂ, 1 - c₀ / Real.log (|s.im| + 4) ≤ s.re → s.re ≤ 2 → s ≠ 1 →
      riemannZeta s ≠ 0 ∧
        ‖-deriv riemannZeta s / riemannZeta s - 1 / (s - 1)‖
          ≤ C₀ * (Real.log (|s.im| + 4)) ^ (3 : ℕ)) ∧
    (∀ M : ℕ, 4 ≤ M →
      (∀ (d : ℕ) [NeZero d], d ∈ Finset.Icc 2 M → ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        CleanLogDeriv c₀ C₀ M χ)
      ∨
      (∃ (d₁ : ℕ) (_ : NeZero d₁), d₁ ∈ Finset.Icc 2 M ∧
        ∃ χ₁ : DirichletCharacter ℂ d₁, ∃ β₁ : ℝ,
          χ₁.IsPrimitive ∧ χ₁ ^ 2 = 1 ∧
          1 - 2 * c₀ / Real.log ((M : ℝ) * 4) ≤ β₁ ∧ β₁ < 1 ∧
          DirichletCharacter.LFunction χ₁ (β₁ : ℂ) = 0 ∧
          (∀ s : ℂ,
            1 - c₀ / Real.log ((M : ℝ) * (|s.im| + 4)) ≤ s.re → s.re ≤ 2 →
            s ≠ (β₁ : ℂ) →
            DirichletCharacter.LFunction χ₁ s ≠ 0 ∧
              ‖-deriv (DirichletCharacter.LFunction χ₁) s /
                  DirichletCharacter.LFunction χ₁ s + 1 / (s - (β₁ : ℂ))‖
                ≤ C₀ * (Real.log ((M : ℝ) * (|s.im| + 4))) ^ (3 : ℕ)) ∧
          (∀ (d : ℕ) [NeZero d], d ∈ Finset.Icc 2 M →
            ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
            (¬ ∃ h : d = d₁, h ▸ χ = χ₁) →
            CleanLogDeriv c₀ C₀ M χ)))
private theorem landau_page_logderiv : LandauPageLogDeriv := by
  obtain ⟨A, hA1, _, hζ_le, hL_le⟩ := exists_zeta_pole_logDeriv_bound
  obtain ⟨c_ζ, hc_ζ, hc_ζ_hi, hzfr_ζ⟩ := zeta_zero_free
  obtain ⟨c_cx, hc_cx, _, hzfr_cx⟩ := dirichlet_complex_zero_free
  obtain ⟨c_re, hc_re, _, hzfr_re⟩ := dirichlet_real_at_most_one_zero
  obtain ⟨c_lp, hc_lp, _, hlp_uniq⟩ := landau_page_unique
  set c_all : ℝ := min (min c_ζ c_cx) (min c_re c_lp)
  have hc_all_pos : 0 < c_all := lt_min (lt_min hc_ζ hc_cx) (lt_min hc_re hc_lp)
  have hc_ζ' : c_all ≤ c_ζ := (min_le_left _ _).trans (min_le_left _ _)
  have hc_cx' : c_all ≤ c_cx := (min_le_left _ _).trans (min_le_right _ _)
  have hc_re' : c_all ≤ c_re := (min_le_right _ _).trans (min_le_left _ _)
  have hc_lp' : c_all ≤ c_lp := (min_le_right _ _).trans (min_le_right _ _)
  set c₀ : ℝ := c_all / 16
  have hc₀_pos : 0 < c₀ := div_pos hc_all_pos (by norm_num)
  have hc₀_2048 : c₀ ≤ 1 / 2048 := by dsimp only [c₀]; linarith only [hc_ζ'.trans hc_ζ_hi]
  have h16c₀ : 16 * c₀ = c_all := by dsimp only [c₀]; ring
  obtain ⟨C_z, hC_z, hzeta_main⟩ := zeta_logDeriv_on_zfr hc₀_pos hc₀_2048 hA1 hζ_le fun z hz =>
    hzfr_ζ z ((sub_le_sub_left (h16c₀ ▸ div_le_div_of_nonneg_right hc_ζ'
      (zero_lt_one.trans (one_lt_log_of_four_le (by linarith only [abs_nonneg z.im]))).le) 1).trans hz)
  obtain ⟨C_d, _, hdir_main⟩ := dirichlet_logDeriv_on_zfr hc₀_pos hc₀_2048 hA1 hL_le
  set C₀ : ℝ := max C_z (C_d + 1 / c₀)
  have hC_d_le : C_d ≤ C₀ := (le_add_of_nonneg_right (one_div_pos.mpr hc₀_pos).le).trans (le_max_right _ _)
  have hmono : ∀ {M d : ℕ}, d ∈ Finset.Icc 2 M → ∀ {c : ℝ}, c_all ≤ c → ∀ z : ℂ,
      1 - 16 * c₀ / Real.log ((M : ℝ) * (|z.im| + 4)) ≤ z.re →
      1 - c / Real.log ((d : ℝ) * (|z.im| + 4)) ≤ z.re := fun {M d} hd {c} hc z hz => by
    obtain ⟨hd2, hdM⟩ := Finset.mem_Icc.mp hd
    have hd2' : (2 : ℝ) ≤ d := by exact_mod_cast hd2
    have h4 : 4 ≤ |z.im| + 4 := by linarith only [abs_nonneg z.im]
    exact (sub_le_sub_left (h16c₀ ▸ div_le_div₀ (hc_all_pos.le.trans hc) hc
      (zero_lt_one.trans (one_lt_log_of_four_le (by nlinarith only [hd2', h4])))
      (Real.log_le_log (mul_pos (zero_lt_two.trans_le hd2') (by linarith only [h4]))
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdM) (by linarith only [h4])))) 1).trans hz
  have hLg_nn : ∀ {M : ℕ}, 4 ≤ M → ∀ t : ℝ, 0 ≤ (Real.log ((M : ℝ) * (|t| + 4))) ^ (3 : ℕ) :=
    fun {M} hM t => pow_nonneg (zero_lt_one.trans (one_lt_log_of_four_le (by
      have hm : (4 : ℝ) ≤ M := by exact_mod_cast hM
      nlinarith only [hm, abs_nonneg t]))).le 3
  have hLM_pos : ∀ {M : ℕ}, 4 ≤ M → 0 < Real.log ((M : ℝ) * 4) := fun {M} hM =>
    zero_lt_one.trans (one_lt_log_of_four_le (by
      have hm : (4 : ℝ) ≤ M := by exact_mod_cast hM
      linarith only [hm]))
  have hdir1 : ∀ {M d : ℕ} [NeZero d] {χ : DirichletCharacter ℂ d} {ρ s : ℂ},
      4 ≤ M → d ∈ Finset.Icc 2 M → χ ≠ 1 → χ ^ 2 = 1 →
      DirichletCharacter.LFunction χ ρ = 0 → ρ.re < 1 →
      1 - c_re / Real.log ((d : ℝ) * (|ρ.im| + 4)) ≤ ρ.re →
      1 - c₀ / Real.log ((M : ℝ) * (|s.im| + 4)) ≤ s.re → s.re ≤ 2 → s ≠ ρ →
      DirichletCharacter.LFunction χ s ≠ 0 ∧
        ‖-deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s +
          1 / (s - ρ)‖ ≤ C_d * (Real.log ((M : ℝ) * (|s.im| + 4))) ^ (3 : ℕ) :=
    fun {M d} _ {χ ρ s} hM hd hχ hq h0 hlt hρd hs1 hs2 hsne => by
      obtain ⟨h1, hu⟩ := hzfr_re d (Finset.mem_Icc.mp hd).1 χ hχ hq
      simpa using hdir_main M hM d hd χ hχ {ρ} (by simp)
        (fun u hu' => (Finset.mem_singleton.mp hu') ▸ ⟨h0, hlt, (h1 ρ hρd h0).2.2⟩)
        (fun z hz hz0 => Finset.mem_singleton.mpr (hu z ρ (hmono hd hc_re' z hz) hρd hz0 h0))
        s hs1 hs2 fun u hu' => (Finset.mem_singleton.mp hu') ▸ hsne
  have hdir0 : ∀ {M d : ℕ} [NeZero d] {χ : DirichletCharacter ℂ d} {s : ℂ},
      4 ≤ M → d ∈ Finset.Icc 2 M → χ ≠ 1 →
      (∀ z : ℂ, 1 - 16 * c₀ / Real.log ((M : ℝ) * (|z.im| + 4)) ≤ z.re →
        DirichletCharacter.LFunction χ z ≠ 0) →
      1 - c₀ / Real.log ((M : ℝ) * (|s.im| + 4)) ≤ s.re → s.re ≤ 2 →
      DirichletCharacter.LFunction χ s ≠ 0 ∧
        ‖-deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖ ≤
          C₀ * (Real.log ((M : ℝ) * (|s.im| + 4))) ^ (3 : ℕ) :=
    fun hM hd hχ hnz hs1 hs2 => by
      have h := hdir_main _ hM _ hd _ hχ ∅ (by simp) (by simp)
        (fun z hz hz0 => (hnz z hz hz0).elim) _ hs1 hs2 (by simp)
      rw [Finset.sum_empty, add_zero] at h
      exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right hC_d_le (hLg_nn hM _))⟩
  refine ⟨c₀, C₀, hc₀_pos, by linarith only [hc₀_2048], hC_z.trans_le (le_max_left _ _),
    fun s hs1 hs2 hsne => let ⟨hnz, hb⟩ := hzeta_main s hs1 hs2 hsne
      ⟨hnz, hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (pow_nonneg (zero_lt_one.trans (one_lt_log_of_four_le
          (by linarith only [abs_nonneg s.im]))).le 3))⟩, fun M hM => ?_⟩
  by_cases hex : ∃ (d₁ : ℕ) (_ : NeZero d₁), d₁ ∈ Finset.Icc 2 M ∧
      ∃ χ₁ : DirichletCharacter ℂ d₁, ∃ β₁ : ℝ, χ₁.IsPrimitive ∧ χ₁ ^ 2 = 1 ∧
        1 - 2 * c₀ / Real.log ((M : ℝ) * 4) ≤ β₁ ∧ β₁ < 1 ∧
        DirichletCharacter.LFunction χ₁ (β₁ : ℂ) = 0
  · obtain ⟨d₁, i₁, hd₁, χ₁, β₁, hp1, hq1, hβ₁, hβ₁1, h01⟩ := hex
    have hχ₁ne := isPrimitive_ne_one (Finset.mem_Icc.mp hd₁).1 hp1
    have hβd := hmono hd₁ hc_re' (β₁ : ℂ) (by
      simp only [ofReal_im, abs_zero, zero_add, ofReal_re]
      exact (sub_le_sub_left (div_le_div_of_nonneg_right
        (by linarith only [hc₀_pos]) (hLM_pos hM).le) 1).trans hβ₁)
    refine Or.inr ⟨d₁, i₁, hd₁, χ₁, β₁, hp1, hq1, hβ₁, hβ₁1, h01, fun s hs1 hs2 hsne =>
      let ⟨a, b⟩ := hdir1 hM hd₁ hχ₁ne hq1 h01 (by simpa using hβ₁1) hβd hs1 hs2 hsne
      ⟨a, b.trans (mul_le_mul_of_nonneg_right hC_d_le (hLg_nn hM s.im))⟩,
      fun d _ hd χ hp hne s hs1 hs2 => hdir0 hM hd (isPrimitive_ne_one (Finset.mem_Icc.mp hd).1 hp)
        (fun z hz hz0 => if hq : χ ^ 2 = 1 then by
          obtain ⟨hzim, hzlt, _⟩ := (hzfr_re d (Finset.mem_Icc.mp hd).1 χ
            (isPrimitive_ne_one (Finset.mem_Icc.mp hd).1 hp) hq).1 z (hmono hd hc_re' z hz) hz0
          rw [hzim, abs_zero, zero_add] at hz
          exact hlp_uniq M hM d hd d₁ hd₁ χ χ₁ hp hp1 hq hq1 hne z.re β₁
            ((sub_le_sub_left (h16c₀ ▸ div_le_div_of_nonneg_right hc_lp' (hLM_pos hM).le) 1).trans hz)
            hzlt ((sub_le_sub_left (div_le_div_of_nonneg_right
              (by linarith only [hc₀_pos, h16c₀, hc_lp']) (hLM_pos hM).le) 1).trans hβ₁) hβ₁1
            ((show (z.re : ℂ) = z by rw [Complex.ext_iff]; simp [hzim]) ▸ hz0) h01
        else hzfr_cx d (Finset.mem_Icc.mp hd).1 χ
          (isPrimitive_ne_one (Finset.mem_Icc.mp hd).1 hp) hq z (hmono hd hc_cx' z hz) hz0) hs1 hs2⟩
  · refine Or.inl fun d inst hd χ hp s hs1 hs2 => ?_
    have hχne := isPrimitive_ne_one (Finset.mem_Icc.mp hd).1 hp
    by_cases hz : ∃ ρ₀ : ℂ, 1 - 16 * c₀ / Real.log ((M : ℝ) * (|ρ₀.im| + 4)) ≤ ρ₀.re ∧
        DirichletCharacter.LFunction χ ρ₀ = 0
    · obtain ⟨ρ₀, hρre, hρ0⟩ := hz
      have hq : χ ^ 2 = 1 := by_contra fun hnq =>
        hzfr_cx d (Finset.mem_Icc.mp hd).1 χ hχne hnq ρ₀ (hmono hd hc_cx' ρ₀ hρre) hρ0
      have hρd := hmono hd hc_re' ρ₀ hρre
      obtain ⟨hρim, hρlt, _⟩ := (hzfr_re d (Finset.mem_Icc.mp hd).1 χ hχne hq).1 ρ₀ hρd hρ0
      have hβeq : (ρ₀.re : ℂ) = ρ₀ := by rw [Complex.ext_iff]; simp [hρim]
      have hfar : ρ₀.re < 1 - 2 * c₀ / Real.log ((M : ℝ) * 4) := lt_of_not_ge fun hge =>
        hex ⟨d, inst, hd, χ, ρ₀.re, hp, hq, hge, hρlt, hβeq ▸ hρ0⟩
      set Lg := Real.log ((M : ℝ) * (|s.im| + 4))
      have hM4 : (4 : ℝ) ≤ M := by exact_mod_cast hM
      have hL1 : 1 < Lg := one_lt_log_of_four_le (by nlinarith only [hM4, abs_nonneg s.im])
      have hgap : c₀ / Lg < s.re - ρ₀.re := by
        have hd1 := div_le_div_of_nonneg_left hc₀_pos.le (hLM_pos hM)
          (Real.log_le_log (mul_pos (by linarith only [hM4]) (by norm_num : (0 : ℝ) < 4))
            (mul_le_mul_of_nonneg_left (show (4 : ℝ) ≤ |s.im| + 4 by linarith only [abs_nonneg s.im])
              (by linarith only [hM4])))
        rw [mul_div_assoc] at hfar; linarith only [hs1, hfar, hd1]
      have hcL : 0 < c₀ / Lg := div_pos hc₀_pos (zero_lt_one.trans hL1)
      obtain ⟨hnz, hbd⟩ := hdir1 hM hd hχne hq hρ0 hρlt hρd hs1 hs2
        fun h => (hcL.trans hgap).ne' (by rw [h, sub_self])
      have hpole : ‖(1 : ℂ) / (s - ρ₀)‖ ≤ (1 / c₀) * Lg ^ (3 : ℕ) := by
        rw [one_div, norm_inv]
        exact ((inv_anti₀ hcL (hgap.le.trans ((sub_re s ρ₀).symm ▸ Complex.re_le_norm _))).trans_eq
          (by field_simp [hc₀_pos.ne'])).trans (mul_le_mul_of_nonneg_left
            (le_self_pow₀ hL1.le (by norm_num)) (one_div_pos.mpr hc₀_pos).le)
      have htr := norm_sub_le (-deriv (DirichletCharacter.LFunction χ) s /
        DirichletCharacter.LFunction χ s + 1 / (s - ρ₀)) (1 / (s - ρ₀))
      rw [add_sub_cancel_right] at htr
      exact ⟨hnz, (htr.trans (add_le_add hbd hpole)).trans
        ((add_mul C_d (1 / c₀) (Lg ^ 3)).symm.trans_le
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (hLg_nn hM s.im)))⟩
    · exact hdir0 hM hd hχne (fun z a b => hz ⟨z, a, b⟩) hs1 hs2
end
section
open scoped ComplexConjugate Topology
open Complex Filter MeasureTheory Set
private noncomputable def thetaDyadicAP (X : ℝ) (q a : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter (fun p => p.Prime ∧ p ≡ a [MOD q]),
    Real.log (p : ℝ)
private noncomputable def rectBoundary (f : ℂ → ℂ) (a b T : ℝ) : ℂ :=
  (∫ x : ℝ in a..b, f ((x : ℂ) + (-T : ℝ) * I)) - (∫ x : ℝ in a..b, f ((x : ℂ) + (T : ℝ) * I)) +
    I * (∫ y : ℝ in (-T)..T, f ((b : ℂ) + (y : ℂ) * I)) -
    I * (∫ y : ℝ in (-T)..T, f ((a : ℂ) + (y : ℂ) * I))
private def memRectBorder (a b T : ℝ) (z : ℂ) : Prop :=
  (z.re ∈ Icc a b ∧ (z.im = -T ∨ z.im = T)) ∨ (z.im ∈ Icc (-T) T ∧ (z.re = a ∨ z.re = b))
private lemma memRectBorder_subset {a b T : ℝ} (hab : a ≤ b) (hT : 0 ≤ T) {z : ℂ}
    (hz : memRectBorder a b T z) : z ∈ Icc a b ×ℂ Icc (-T) T := by
  rcases hz with ⟨hr, hi | hi⟩ | ⟨hi, hr | hr⟩ <;>
    exact ⟨by simp [hr, hab], by simp [hi, neg_le_self hT]⟩
private lemma memRectBorder_ne_real {a b T ρ : ℝ} (ha : a < ρ) (hb : ρ < b) (hT : 0 < T)
    {z : ℂ} (hz : memRectBorder a b T z) : z ≠ (ρ : ℂ) := by
  rintro rfl; rcases hz with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> simp at h <;> linarith only [ha, hb, hT, h]
private lemma rectBoundary_congr {f g : ℂ → ℂ} {a b T : ℝ} (hab : a ≤ b) (hT : 0 ≤ T)
    (hfg : ∀ z, memRectBorder a b T z → f z = g z) :
    rectBoundary f a b T = rectBoundary g a b T := by
  have hh : ∀ c, c = -T ∨ c = T → (∫ x : ℝ in a..b, f ((x : ℂ) + (c : ℂ) * I)) =
      ∫ x : ℝ in a..b, g ((x : ℂ) + (c : ℂ) * I) := fun c hc =>
    intervalIntegral.integral_congr fun x hx =>
      hfg _ (Or.inl ⟨by simpa [uIcc_of_le hab] using hx, by simpa using hc⟩)
  have hv : ∀ c, c = a ∨ c = b → (∫ y : ℝ in (-T)..T, f ((c : ℂ) + (y : ℂ) * I)) =
      ∫ y : ℝ in (-T)..T, g ((c : ℂ) + (y : ℂ) * I) := fun c hc =>
    intervalIntegral.integral_congr fun y hy =>
      hfg _ (Or.inr ⟨by simpa [uIcc_of_le (neg_le_self hT)] using hy, by simpa using hc⟩)
  simp only [rectBoundary, hh (-T) (.inl rfl), hh T (.inr rfl), hv b (.inr rfl), hv a (.inl rfl)]
private lemma rectBoundary_add {f g : ℂ → ℂ} {a b T : ℝ} (hab : a ≤ b) (hT : 0 ≤ T)
    (hf : ContinuousOn f {z | memRectBorder a b T z})
    (hg : ContinuousOn g {z | memRectBorder a b T z}) :
    rectBoundary (fun z => f z + g z) a b T = rectBoundary f a b T + rectBoundary g a b T := by
  have ih : ∀ {h : ℂ → ℂ}, ContinuousOn h {z | memRectBorder a b T z} → ∀ c, c = -T ∨ c = T →
      IntervalIntegrable (fun x : ℝ => h ((x : ℂ) + (c : ℂ) * I)) volume a b := fun hh c hc =>
    (hh.comp (continuous_ofReal.add continuous_const).continuousOn fun x hx =>
      Or.inl ⟨by simpa [uIcc_of_le hab] using hx, by simpa using hc⟩).intervalIntegrable
  have iv : ∀ {h : ℂ → ℂ}, ContinuousOn h {z | memRectBorder a b T z} → ∀ c, c = a ∨ c = b →
      IntervalIntegrable (fun y : ℝ => h ((c : ℂ) + (y : ℂ) * I)) volume (-T) T := fun hh c hc =>
    (hh.comp (continuous_const.add (continuous_ofReal.mul continuous_const)).continuousOn fun y hy =>
      Or.inr ⟨by simpa [uIcc_of_le (neg_le_self hT)] using hy, by simpa using hc⟩).intervalIntegrable
  simp only [rectBoundary, intervalIntegral.integral_add (ih hf (-T) (.inl rfl)) (ih hg (-T) (.inl rfl)),
    intervalIntegral.integral_add (ih hf T (.inr rfl)) (ih hg T (.inr rfl)),
    intervalIntegral.integral_add (iv hf b (.inr rfl)) (iv hg b (.inr rfl)),
    intervalIntegral.integral_add (iv hf a (.inl rfl)) (iv hg a (.inl rfl))]; ring
private lemma rectBoundary_const_mul (c : ℂ) (f : ℂ → ℂ) (a b T : ℝ) :
    rectBoundary (fun z => c * f z) a b T = c * rectBoundary f a b T := by
  simp only [rectBoundary, intervalIntegral.integral_const_mul]; ring
private lemma rectBoundary_eq_zero {f : ℂ → ℂ} {a b T : ℝ} (hab : a ≤ b) (hT : 0 ≤ T)
    {s : Set ℂ} (hs : s.Countable) (hc : ContinuousOn f (Icc a b ×ℂ Icc (-T) T))
    (hd : ∀ z ∈ (Ioo a b ×ℂ Ioo (-T) T) \ s, DifferentiableAt ℂ f z) :
    rectBoundary f a b T = 0 := by
  have hT' : -T ≤ T := neg_le_self hT
  simpa [rectBoundary, smul_eq_mul] using
    Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable f ⟨a, -T⟩ ⟨b, T⟩ s hs
      (by simpa [uIcc_of_le hab, uIcc_of_le hT'] using hc)
      (by simpa [min_eq_left hab, max_eq_right hab, min_eq_left hT', max_eq_right hT'] using hd)
private lemma integral_inv_add_sq_scale {u : ℝ} (hu : u ≠ 0) (p q : ℝ) :
    ∫ x : ℝ in p..q, u / (u ^ 2 + x ^ 2) = Real.arctan (q / u) - Real.arctan (p / u) := by
  have heq : ∀ x : ℝ, (1 / (1 + (x / u) ^ 2)) * u⁻¹ = u / (u ^ 2 + x ^ 2) := fun x => by
    have hd : u ^ 2 + x ^ 2 ≠ 0 := (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hu) (sq_nonneg x)).ne'
    field_simp [hu, hd]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => Real.arctan (x / u))
    (fun x _ => by
      have h := (Real.hasDerivAt_arctan (x / u)).comp x
        (by simpa [div_eq_mul_inv] using (hasDerivAt_id x).mul_const u⁻¹)
      rwa [heq x] at h)
    ((continuous_const.div (continuous_const.add (continuous_id.pow 2)) fun x =>
      (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hu) (sq_nonneg x)).ne').intervalIntegrable p q)
private lemma rectBoundary_inv_sub {a b T ρ : ℝ} (ha : a < ρ) (hb : ρ < b) (hT : 0 < T) :
    rectBoundary (fun z => (z - (ρ : ℂ))⁻¹) a b T = 2 * (Real.pi : ℂ) * I := by
  have hv : ∀ u : ℝ, u ≠ 0 → ∫ y : ℝ in (-T)..T, ((u : ℂ) + (y : ℂ) * I)⁻¹ =
      ((2 * Real.arctan (T / u) : ℝ) : ℂ) := fun u hu => by
    have hpt : ∀ y : ℝ, ((u : ℂ) + (y : ℂ) * I)⁻¹ =
        ((u / (u ^ 2 + y ^ 2) : ℝ) : ℂ) - I * ((y / (u ^ 2 + y ^ 2) : ℝ) : ℂ) := fun y => by
      have hd : (0 : ℝ) < u ^ 2 + y ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hu) (sq_nonneg y)
      have hnz : (u : ℂ) + (y : ℂ) * I ≠ 0 := fun h => hu (by simpa using congr_arg Complex.re h)
      apply (mul_left_inj' hnz).mp
      rw [inv_mul_cancel₀ hnz, sub_mul, show ((u / (u ^ 2 + y ^ 2) : ℝ) : ℂ) * ((u : ℂ) + (y : ℂ) * I) -
          I * ((y / (u ^ 2 + y ^ 2) : ℝ) : ℂ) * ((u : ℂ) + (y : ℂ) * I) =
          ((u : ℂ) ^ 2 - (y : ℂ) ^ 2 * I ^ 2) / ((u ^ 2 + y ^ 2 : ℝ) : ℂ) by push_cast; ring,
        I_sq, show (u : ℂ) ^ 2 - (y : ℂ) ^ 2 * (-1) = ((u ^ 2 + y ^ 2 : ℝ) : ℂ) by push_cast; ring,
        div_self (ofReal_ne_zero.mpr hd.ne')]
    have hcd : ∀ y : ℝ, u ^ 2 + y ^ 2 ≠ 0 := fun y =>
      (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hu) (sq_nonneg y)).ne'
    have hodd : ∫ y : ℝ in (-T)..T, y / (u ^ 2 + y ^ 2) = 0 := by
      have hc := intervalIntegral.integral_comp_neg (a := -T) (b := T) fun y => y / (u ^ 2 + y ^ 2)
      simp only [neg_neg, neg_sq, neg_div, intervalIntegral.integral_neg] at hc; linarith only [hc]
    simp_rw [hpt]
    have i1 : IntervalIntegrable (fun y : ℝ => ((u / (u ^ 2 + y ^ 2) : ℝ) : ℂ)) volume (-T) T :=
      (continuous_ofReal.comp (continuous_const.div (continuous_const.add (continuous_id.pow 2))
        hcd)).intervalIntegrable (-T) T
    have i2 : IntervalIntegrable (fun y : ℝ => I * ((y / (u ^ 2 + y ^ 2) : ℝ) : ℂ)) volume (-T) T :=
      (continuous_const.mul (continuous_ofReal.comp (continuous_id.div
        (continuous_const.add (continuous_id.pow 2)) hcd))).intervalIntegrable (-T) T
    rw [intervalIntegral.integral_sub i1 i2,
      intervalIntegral.integral_ofReal, integral_inv_add_sq_scale hu,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, hodd,
      neg_div, Real.arctan_neg, sub_neg_eq_add, ofReal_zero, mul_zero, sub_zero, two_mul]
  have hci : ∀ s : ℝ, s ≠ 0 →
      IntervalIntegrable (fun x : ℝ => ((x : ℂ) + (s : ℂ) * I - (ρ : ℂ))⁻¹) volume a b := fun s hs =>
    (Continuous.inv₀ ((continuous_ofReal.add continuous_const).sub continuous_const) fun _ h =>
      hs (by simpa using congr_arg Complex.im h)).intervalIntegrable a b
  have hhor : (∫ x : ℝ in a..b, ((x : ℂ) + (-T : ℝ) * I - (ρ : ℂ))⁻¹) -
      (∫ x : ℝ in a..b, ((x : ℂ) + (T : ℝ) * I - (ρ : ℂ))⁻¹) =
      2 * I * ((Real.arctan ((b - ρ) / T) - Real.arctan ((a - ρ) / T) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_sub (by simpa using hci (-T) (neg_ne_zero.mpr hT.ne')) (hci T hT.ne'),
      show (fun x : ℝ => ((x : ℂ) + (-T : ℝ) * I - (ρ : ℂ))⁻¹ - ((x : ℂ) + (T : ℝ) * I - (ρ : ℂ))⁻¹) =
        fun x => (2 * I) * ((T / (T ^ 2 + (x - ρ) ^ 2) : ℝ) : ℂ) from funext fun x => by
          have h1 : (x : ℂ) + (-T : ℝ) * I - (ρ : ℂ) ≠ 0 :=
            fun h => hT.ne' (neg_eq_zero.mp (by simpa using congr_arg Complex.im h))
          have h2 : (x : ℂ) + (T : ℝ) * I - (ρ : ℂ) ≠ 0 :=
            fun h => hT.ne' (by simpa using congr_arg Complex.im h)
          rw [inv_sub_inv h1 h2, show ((x : ℂ) + (-T : ℝ) * I - ρ) * ((x : ℂ) + (T : ℝ) * I - ρ) =
            ((T ^ 2 + (x - ρ) ^ 2 : ℝ) : ℂ) by push_cast; linear_combination -(T : ℂ) ^ 2 * I_sq]
          push_cast; ring,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_comp_sub_right (fun u => T / (T ^ 2 + u ^ 2)) ρ,
      integral_inv_add_sq_scale hT.ne']
  unfold rectBoundary
  have hvc : ∀ c : ℝ, c ≠ ρ → ∫ y : ℝ in (-T)..T, ((c : ℂ) + (y : ℂ) * I - (ρ : ℂ))⁻¹ =
      ((2 * Real.arctan (T / (c - ρ)) : ℝ) : ℂ) := fun c hc => by
    simpa only [show ∀ y : ℝ, (c : ℂ) + (y : ℂ) * I - ρ = ((c - ρ : ℝ) : ℂ) + (y : ℂ) * I
      from fun _ => by push_cast; ring] using hv (c - ρ) (sub_ne_zero.mpr hc)
  rw [hhor, hvc b hb.ne', hvc a ha.ne]
  have i1 : Real.arctan (T / (b - ρ)) = Real.pi / 2 - Real.arctan ((b - ρ) / T) := by
    simpa [inv_div] using Real.arctan_inv_of_pos (div_pos (sub_pos.mpr hb) hT)
  have i2 : Real.arctan (T / (a - ρ)) = -(Real.pi / 2 - Real.arctan ((ρ - a) / T)) := by
    rw [show T / (a - ρ) = -(T / (ρ - a)) by rw [← div_neg, neg_sub], Real.arctan_neg]
    exact congrArg Neg.neg (by simpa [inv_div] using Real.arctan_inv_of_pos (div_pos (sub_pos.mpr ha) hT))
  have i3 : Real.arctan ((a - ρ) / T) = -Real.arctan ((ρ - a) / T) := by
    rw [show (a - ρ) / T = -((ρ - a) / T) by rw [← neg_div, neg_sub], Real.arctan_neg]
  rw [i1, i2, i3]; push_cast; ring
private lemma rectBoundary_inv_sub_mul {h : ℂ → ℂ} {a b T ρ : ℝ}
    (ha : a < ρ) (hb : ρ < b) (hT : 0 < T) (hc : ContinuousOn h (Icc a b ×ℂ Icc (-T) T))
    (hd : DifferentiableOn ℂ h (Ioo a b ×ℂ Ioo (-T) T)) :
    rectBoundary (fun z => (z - (ρ : ℂ))⁻¹ * h z) a b T = 2 * (Real.pi : ℂ) * I * h (ρ : ℂ) := by
  have hab : a ≤ b := (ha.trans hb).le
  have hno := (isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds
    (show (ρ : ℂ) ∈ Ioo a b ×ℂ Ioo (-T) T from ⟨by simp [ha, hb], by simp [hT]⟩)
  have hcd : ContinuousOn (dslope h (ρ : ℂ)) (Icc a b ×ℂ Icc (-T) T) :=
    (continuousOn_dslope (mem_of_superset hno fun _ z =>
      (⟨Ioo_subset_Icc_self z.1, Ioo_subset_Icc_self z.2⟩ : _ ∈ Icc a b ×ℂ Icc (-T) T))).mpr
      ⟨hc, hd.differentiableAt hno⟩
  rw [(rectBoundary_congr hab hT.le fun z hz => by
        rw [dslope_of_ne h (memRectBorder_ne_real ha hb hT hz), slope_def_field]; ring :
      _ = rectBoundary (fun z => dslope h (ρ : ℂ) z + h (ρ : ℂ) * (z - (ρ : ℂ))⁻¹) a b T),
    rectBoundary_add (f := dslope h (ρ : ℂ)) (g := fun z => h (ρ : ℂ) * (z - (ρ : ℂ))⁻¹)
      hab hT.le (hcd.mono fun _ => memRectBorder_subset hab hT.le)
      (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀ fun _ hz =>
        sub_ne_zero.mpr (memRectBorder_ne_real ha hb hT hz))),
    rectBoundary_eq_zero hab hT.le (countable_singleton (ρ : ℂ)) hcd fun _ hz =>
      (differentiableAt_dslope_of_ne hz.2).mpr
        (hd.differentiableAt ((isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds hz.1)),
    zero_add, rectBoundary_const_mul, rectBoundary_inv_sub ha hb hT]; ring
private lemma rectBoundary_simple_pole_mul {F K : ℂ → ℂ} {a b T ρ B : ℝ} {r : ℂ}
    (ha : a < ρ) (hb : ρ < b) (hT : 0 < T) (hKc : ContinuousOn K (Icc a b ×ℂ Icc (-T) T))
    (hKd : DifferentiableOn ℂ K (Ioo a b ×ℂ Ioo (-T) T))
    (hFc : ContinuousOn F ((Icc a b ×ℂ Icc (-T) T) \ {(ρ : ℂ)}))
    (hFd : DifferentiableOn ℂ F ((Ioo a b ×ℂ Ioo (-T) T) \ {(ρ : ℂ)}))
    (hFb : ∀ z ∈ (Ioo a b ×ℂ Ioo (-T) T) \ {(ρ : ℂ)}, ‖F z - r / (z - (ρ : ℂ))‖ ≤ B) :
    rectBoundary (fun z => F z * K z) a b T = 2 * (Real.pi : ℂ) * I * r * K (ρ : ℂ) := by
  have hab : a ≤ b := (ha.trans hb).le
  have hUo : IsOpen (Ioo a b ×ℂ Ioo (-T) T) := isOpen_Ioo.reProdIm isOpen_Ioo
  have hρn := hUo.mem_nhds (show (ρ : ℂ) ∈ Ioo a b ×ℂ Ioo (-T) T from ⟨by simp [ha, hb], by simp [hT]⟩)
  let g : ℂ → ℂ := fun z => F z - r / (z - (ρ : ℂ))
  let G : ℂ → ℂ := Function.update g (ρ : ℂ) (limUnder (𝓝[≠] (ρ : ℂ)) g)
  have hGd : DifferentiableOn ℂ G (Ioo a b ×ℂ Ioo (-T) T) :=
    Complex.differentiableOn_update_limUnder_of_bddAbove hρn
      (hFd.sub ((differentiableOn_const r).div (differentiableOn_id.sub (differentiableOn_const _))
        fun _ hz => sub_ne_zero.mpr hz.2)) ⟨B, by rintro _ ⟨z, hz, rfl⟩; exact hFb z hz⟩
  have hGc : ContinuousOn G (Icc a b ×ℂ Icc (-T) T) := fun z hz =>
    if hne : z = (ρ : ℂ) then hne ▸ (hGd.differentiableAt hρn).continuousAt.continuousWithinAt
    else ((hFc.sub (continuousOn_const.div (continuousOn_id.sub continuousOn_const)
        fun _ hw => sub_ne_zero.mpr hw.2) z ⟨hz, hne⟩).congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall fun _ hw => Function.update_of_ne hw.2 _ _)
      (Function.update_of_ne hne _ _)).mono_of_mem_nhdsWithin
      (inter_mem_nhdsWithin _ (isOpen_ne.mem_nhds hne))
  have hsub : ∀ z, memRectBorder a b T z → z ∈ Icc a b ×ℂ Icc (-T) T :=
    fun _ => memRectBorder_subset hab hT.le
  rw [(rectBoundary_congr hab hT.le fun z hz => by
        simp only [G, Function.update_of_ne (memRectBorder_ne_real ha hb hT hz), g, div_eq_mul_inv]
        ring : _ = rectBoundary (fun z => G z * K z + r * ((z - (ρ : ℂ))⁻¹ * K z)) a b T),
    rectBoundary_add (f := fun z => G z * K z) (g := fun z => r * ((z - (ρ : ℂ))⁻¹ * K z))
      hab hT.le ((hGc.mul hKc).mono hsub) (continuousOn_const.mul
        (((continuousOn_id.sub continuousOn_const).inv₀ fun _ hz =>
          sub_ne_zero.mpr (memRectBorder_ne_real ha hb hT hz)).mul (hKc.mono hsub))),
    rectBoundary_eq_zero (f := fun z => G z * K z) hab hT.le countable_empty (hGc.mul hKc)
      fun _ hz => (hGd.mul hKd).differentiableAt (hUo.mem_nhds hz.1),
    zero_add, rectBoundary_const_mul, rectBoundary_inv_sub_mul ha hb hT hKc hKd]; ring
private noncomputable def perronKernel (y : ℝ) (s : ℂ) : ℂ := (y : ℂ) ^ s / (s * (s + 1))
private lemma differentiable_ofReal_cpow {y : ℝ} (hy : 0 < y) :
    Differentiable ℂ (fun s : ℂ => (y : ℂ) ^ s) :=
  (funext fun s => (cpow_def_of_ne_zero (ofReal_ne_zero.mpr hy.ne') s).symm) ▸
    Complex.differentiable_exp.comp (differentiable_id.const_mul _)
private lemma differentiableOn_perronKernel {y : ℝ} (hy : 0 < y) {S : Set ℂ}
    (hS : ∀ s ∈ S, 0 < s.re) : DifferentiableOn ℂ (perronKernel y) S :=
  (differentiable_ofReal_cpow hy).differentiableOn.div
    (differentiableOn_id.mul (differentiableOn_id.add (differentiableOn_const 1))) fun s hs =>
      mul_ne_zero (fun e => (hS s hs).ne' (by simp [e]))
        fun e => (add_pos (hS s hs) one_pos).ne' (by simpa using congrArg Complex.re e)
private lemma norm_perronKernel_le {y σ : ℝ} (hy : 0 < y) (hσ : 0 < σ) (t : ℝ) :
    ‖perronKernel y ((σ : ℂ) + (t : ℂ) * I)‖ ≤ y ^ σ / (σ ^ 2 + t ^ 2) := by
  rw [perronKernel, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy,
    show ((σ : ℂ) + (t : ℂ) * I).re = σ by simp]
  refine div_le_div_of_nonneg_left (Real.rpow_nonneg hy.le σ) (by positivity) ?_
  rw [norm_mul, ← Real.mul_self_sqrt (add_nonneg (sq_nonneg σ) (sq_nonneg t))]
  have h1 : Real.sqrt (σ ^ 2 + t ^ 2) = ‖(σ : ℂ) + (t : ℂ) * I‖ := by
    rw [Complex.norm_def, Complex.normSq_apply]; simp [sq]
  have h2 : ‖((σ : ℂ) + (t : ℂ) * I) + 1‖ = Real.sqrt ((σ + 1) ^ 2 + t ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]; simp [sq]
  exact mul_le_mul h1.le (h2 ▸ Real.sqrt_le_sqrt (by nlinarith only [hσ]))
    (Real.sqrt_nonneg _) (norm_nonneg _)
private lemma norm_perronKernel_horiz {y x u T : ℝ} (hy : 0 < y) (hT : 0 < T) (hu : |u| = T) :
    ‖perronKernel y ((x : ℂ) + (u : ℂ) * I)‖ ≤ y ^ x / T ^ 2 := by
  rw [perronKernel, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy,
    show ((x : ℂ) + (u : ℂ) * I).re = x by simp]
  refine div_le_div_of_nonneg_left (Real.rpow_nonneg hy.le x) (sq_pos_of_pos hT) ?_
  rw [norm_mul, sq]
  exact mul_le_mul (by simpa [hu] using abs_im_le_norm ((x : ℂ) + (u : ℂ) * I))
    (by simpa [hu] using abs_im_le_norm (((x : ℂ) + (u : ℂ) * I) + 1)) hT.le (norm_nonneg _)
private lemma integrable_perronKernel {y σ : ℝ} (hy : 0 < y) (hσ : 0 < σ) :
    Integrable (fun t : ℝ => perronKernel y ((σ : ℂ) + (t : ℂ) * I)) :=
  (integrable_inv_one_add_sq.const_mul (y ^ σ / min (σ ^ 2) 1)).mono'
    (((differentiableOn_perronKernel hy (S := {s : ℂ | 0 < s.re}) fun _ h => h).continuousOn.comp_continuous
      (f := fun t : ℝ => (σ : ℂ) + (t : ℂ) * I) (continuous_const.add (continuous_ofReal.mul continuous_const))
      fun _ => by simpa using hσ).aestronglyMeasurable)
    (Eventually.of_forall fun t => (norm_perronKernel_le hy hσ t).trans (by
      have hc : 0 < min (σ ^ 2) 1 := lt_min (sq_pos_of_pos hσ) one_pos
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc, ← mul_inv]
      exact mul_le_mul_of_nonneg_left
        (inv_anti₀ (mul_pos hc (add_pos_of_pos_of_nonneg one_pos (sq_nonneg t)))
          (by nlinarith only [min_le_left (σ ^ 2) 1, min_le_right (σ ^ 2) 1, sq_nonneg t]))
        (Real.rpow_nonneg hy.le σ)))
private lemma perron_cesaro_single {y σ : ℝ} (hy : 0 < y) (hσ : 0 < σ) :
    (1 / (2 * (Real.pi : ℂ))) * (∫ t : ℝ, perronKernel y ((σ : ℂ) + (t : ℂ) * I)) =
      if 1 ≤ y then ((1 - y⁻¹ : ℝ) : ℂ) else 0 := by
  have htend := (intervalIntegral_tendsto_integral (integrable_perronKernel hy hσ)
    tendsto_neg_atTop_atBot tendsto_id).const_mul I
  have hhor : ∀ {a b T : ℝ}, a ≤ b → 0 < T → (∀ x, a < x → x ≤ b → y ^ x ≤ y ^ σ) →
      ‖∫ x : ℝ in a..b, perronKernel y ((x : ℂ) + (-T : ℝ) * I)‖ +
        ‖∫ x : ℝ in a..b, perronKernel y ((x : ℂ) + (T : ℝ) * I)‖ ≤
      2 * ((b - a) * y ^ σ / T ^ 2) := fun {a b T} hab hTp hym => by
    have hs : ∀ u : ℝ, |u| = T → ‖∫ x : ℝ in a..b, perronKernel y ((x : ℂ) + (u : ℂ) * I)‖ ≤
        (b - a) * y ^ σ / T ^ 2 := fun u hu =>
      (intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => by
        rw [uIoc_of_le hab] at hx
        exact (norm_perronKernel_horiz hy hTp hu).trans
          (div_le_div_of_nonneg_right (hym x hx.1 hx.2) (sq_nonneg T))).trans_eq
        (by rw [abs_of_nonneg (sub_nonneg.mpr hab)]; ring)
    linarith only [hs (-T) ((abs_neg T).trans (abs_of_pos hTp)), hs T (abs_of_pos hTp)]
  have hcp := differentiable_ofReal_cpow hy
  split_ifs with hy1
  · set c : ℂ := 2 * (Real.pi : ℂ) * I * ((1 - y⁻¹ : ℝ) : ℂ)
    have hd0 : Tendsto (fun T : ℝ =>
        (I * ∫ t : ℝ in (-T)..T, perronKernel y ((σ : ℂ) + (t : ℂ) * I)) - c) atTop (𝓝 0) :=
      squeeze_zero_norm' (a := fun T : ℝ =>
        2 * ((σ * y ^ σ) * (T ^ 2)⁻¹ + y ^ σ * T⁻¹) + 2 * (T - 1)⁻¹) (by
        filter_upwards [eventually_ge_atTop (2 : ℝ)] with T hT
        have hTp : 0 < T := by linarith only [hT]
        have hab : -T ≤ σ := by linarith only [hT, hσ]
        have hca : ∀ ρ : ℝ, -T < ρ → ρ < σ →
            ContinuousOn (fun z : ℂ => (z - (ρ : ℂ))⁻¹ * (y : ℂ) ^ z) {z | memRectBorder (-T) σ T z} ∧
            rectBoundary (fun z : ℂ => (z - (ρ : ℂ))⁻¹ * (y : ℂ) ^ z) (-T) σ T =
              2 * (Real.pi : ℂ) * I * (y : ℂ) ^ (ρ : ℂ) := fun ρ h1 h2 =>
          ⟨((continuousOn_id.sub continuousOn_const).inv₀ fun _ hz =>
              sub_ne_zero.mpr (memRectBorder_ne_real h1 h2 hTp hz)).mul hcp.continuous.continuousOn,
            rectBoundary_inv_sub_mul h1 h2 hTp hcp.continuous.continuousOn hcp.differentiableOn⟩
        obtain ⟨hc0, hr0⟩ := hca 0 (by linarith only [hTp]) hσ
        obtain ⟨hc1, hr1⟩ := hca (-1) (by linarith only [hT]) (by linarith only [hσ])
        have hrect : rectBoundary (perronKernel y) (-T) σ T = c := by
          rw [rectBoundary_congr hab hTp.le (g := fun z : ℂ => (z - ((0 : ℝ) : ℂ))⁻¹ * (y : ℂ) ^ z +
              (-1 : ℂ) * ((z - ((-1 : ℝ) : ℂ))⁻¹ * (y : ℂ) ^ z)) fun z hz => by
                have z0 : z ≠ 0 := by simpa using memRectBorder_ne_real (by linarith only [hTp]) hσ hTp hz
                have z1 : z + 1 ≠ 0 := fun e => memRectBorder_ne_real (ρ := -1)
                  (by linarith only [hT]) (by linarith only [hσ]) hTp hz (by push_cast; linear_combination e)
                dsimp only [perronKernel]; push_cast
                rw [sub_zero, show z - (-1 : ℂ) = z + 1 by ring]; field_simp [z0, z1]; ring,
            rectBoundary_add (f := fun z => (z - ((0 : ℝ) : ℂ))⁻¹ * (y : ℂ) ^ z) (g := fun z => (-1 : ℂ) * ((z - ((-1 : ℝ) : ℂ))⁻¹ * (y : ℂ) ^ z)) hab hTp.le hc0 (continuousOn_const.mul hc1), rectBoundary_const_mul,
            hr0, hr1, ofReal_zero, cpow_zero, ofReal_neg, ofReal_one, cpow_neg_one]
          dsimp only [c]; push_cast; ring
        have hleft : ‖∫ t : ℝ in (-T)..T, perronKernel y (((-T : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
            2 * (T - 1)⁻¹ :=
          (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1 / (T * (T - 1))) fun t _ => by
            rw [perronKernel, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy,
              show (((-T : ℝ) : ℂ) + (t : ℂ) * I).re = -T by simp, norm_mul]
            exact (div_le_div_of_nonneg_right (Real.rpow_le_one_of_one_le_of_nonpos hy1 (neg_nonpos.mpr hTp.le))
              (by positivity)).trans (one_div_le_one_div_of_le (mul_pos hTp (by linarith only [hT]))
              (mul_le_mul ((by simp [abs_of_pos hTp] : T = _).trans_le (abs_re_le_norm _))
                ((by rw [show ((((-T : ℝ) : ℂ) + (t : ℂ) * I) + 1).re = -(T - 1) by simp; ring,
                  abs_neg, abs_of_pos (by linarith only [hT])] : T - 1 = _).trans_le (abs_re_le_norm _))
                (by linarith only [hT]) (norm_nonneg _)))).trans_eq
            (by rw [sub_neg_eq_add, abs_of_pos (by linarith only [hTp])]; field_simp [hTp.ne']; ring)
        have hh : ‖∫ x : ℝ in (-T)..σ, perronKernel y ((x : ℂ) + (-T : ℝ) * I)‖ +
            ‖∫ x : ℝ in (-T)..σ, perronKernel y ((x : ℂ) + (T : ℝ) * I)‖ ≤
            2 * ((σ * y ^ σ) * (T ^ 2)⁻¹ + y ^ σ * T⁻¹) :=
          (hhor hab hTp fun _ _ hx => Real.rpow_le_rpow_of_exponent_le hy1 hx).trans_eq
            (by field_simp [hTp.ne']; ring)
        rw [show (I * ∫ t : ℝ in (-T)..T, perronKernel y ((σ : ℂ) + (t : ℂ) * I)) - c =
          -(∫ x : ℝ in (-T)..σ, perronKernel y ((x : ℂ) + (-T : ℝ) * I)) +
            (∫ x : ℝ in (-T)..σ, perronKernel y ((x : ℂ) + (T : ℝ) * I)) +
            I * ∫ t : ℝ in (-T)..T, perronKernel y (((-T : ℝ) : ℂ) + (t : ℂ) * I) by
          rw [← hrect]; unfold rectBoundary; ring]
        exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (by rw [norm_neg]))
          (by rw [norm_mul, norm_I, one_mul]))).trans (add_le_add hh hleft))
        (by simpa [sub_eq_add_neg] using (((tendsto_inv_atTop_zero.comp
              (tendsto_pow_atTop (by norm_num : 2 ≠ 0))).const_mul (σ * y ^ σ)).add
              (tendsto_inv_atTop_zero.const_mul (y ^ σ))).const_mul 2 |>.add
              ((tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ (-1) tendsto_id)).const_mul 2))
    have htc := tendsto_nhds_unique htend (by simpa using hd0.add_const c)
    have heq : (∫ t : ℝ, perronKernel y ((σ : ℂ) + (t : ℂ) * I)) =
        2 * (Real.pi : ℂ) * ((1 - y⁻¹ : ℝ) : ℂ) :=
      mul_left_cancel₀ I_ne_zero (by dsimp only [c] at htc; linear_combination htc)
    rw [heq, one_div, inv_mul_cancel_left₀ (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero))]
  · have hyle : y ≤ 1 := le_of_not_ge hy1
    have htb : ∀ᶠ T : ℝ in atTop,
        ‖I * ∫ t : ℝ in (-T)..T, perronKernel y ((σ : ℂ) + (t : ℂ) * I)‖ ≤ (2 * y ^ σ + 2) * T⁻¹ := by
      filter_upwards [eventually_ge_atTop (σ + 1)] with T hT
      have hTp : 0 < T := by linarith only [hT, hσ]
      have hab : σ ≤ T := by linarith only [hT]
      have hdK : DifferentiableOn ℂ (perronKernel y) (Icc σ T ×ℂ Icc (-T) T) :=
        differentiableOn_perronKernel hy fun _ hs => lt_of_lt_of_le hσ hs.1.1
      have hrect : rectBoundary (perronKernel y) σ T T = 0 :=
        rectBoundary_eq_zero hab hTp.le countable_empty hdK.continuousOn fun _ hz =>
          (hdK.mono fun _ hw => ⟨Ioo_subset_Icc_self hw.1, Ioo_subset_Icc_self hw.2⟩)
            |>.differentiableAt ((isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds hz.1)
      have hh := (hhor hab hTp fun _ hx _ => Real.rpow_le_rpow_of_exponent_ge hy hyle hx.le).trans
        (mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (sub_le_self T hσ.le) (Real.rpow_nonneg hy.le σ))
          (sq_nonneg T)).trans_eq (by rw [sq, mul_comm (T : ℝ) (y ^ σ), mul_div_mul_right _ _ hTp.ne',
            div_eq_mul_inv])) zero_le_two)
      have hr : ‖∫ t : ℝ in (-T)..T, perronKernel y ((T : ℂ) + (t : ℂ) * I)‖ ≤ 2 * T⁻¹ :=
        (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1 / T ^ 2) fun t _ =>
          (norm_perronKernel_le hy hTp t).trans ((div_le_div_of_nonneg_right
            (Real.rpow_le_one hy.le hyle hTp.le) (by positivity)).trans
            (one_div_le_one_div_of_le (sq_pos_of_pos hTp) (by linarith only [sq_nonneg t]))))
          |>.trans_eq (by rw [sub_neg_eq_add, abs_of_pos (by linarith only [hTp]), sq,
            one_div, mul_inv, ← two_mul]; field_simp [hTp.ne'])
      rw [show I * ∫ t : ℝ in (-T)..T, perronKernel y ((σ : ℂ) + (t : ℂ) * I) =
        (∫ x : ℝ in σ..T, perronKernel y ((x : ℂ) + (-T : ℝ) * I)) -
          (∫ x : ℝ in σ..T, perronKernel y ((x : ℂ) + (T : ℝ) * I)) +
          I * ∫ t : ℝ in (-T)..T, perronKernel y ((T : ℂ) + (t : ℂ) * I) by
        unfold rectBoundary at hrect; linear_combination -hrect]
      exact ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _)
        (by rw [norm_mul, norm_I, one_mul]))).trans (by rw [add_mul, mul_assoc]; exact add_le_add hh hr)
    simp [(mul_eq_zero.mp (tendsto_nhds_unique htend (squeeze_zero_norm' htb
      (by simpa using tendsto_inv_atTop_zero.const_mul (2 * y ^ σ + 2))))).resolve_left I_ne_zero]
private lemma perron_cesaro_LSeries {a : ℕ → ℂ} {Y σ : ℝ} (hY : 1 ≤ Y) (hσ : 1 < σ)
    (ha : LSeriesSummable a (σ : ℂ)) :
    ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, a n * ((Y - (n : ℝ) : ℝ) : ℂ) =
      ((Y : ℂ) / (2 * (Real.pi : ℂ))) *
        ∫ t : ℝ, LSeries a ((σ : ℂ) + (t : ℂ) * I) * perronKernel Y ((σ : ℂ) + (t : ℂ) * I) := by
  have hYp : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  have hσp : 0 < σ := zero_lt_one.trans hσ
  let f : ℕ → ℝ → ℂ := fun n t =>
    LSeries.term a ((σ : ℂ) + (t : ℂ) * I) n * perronKernel Y ((σ : ℂ) + (t : ℂ) * I)
  have hfe : ∀ {n : ℕ}, n ≠ 0 → ∀ t : ℝ,
      f n t = a n * perronKernel (Y / n) ((σ : ℂ) + (t : ℂ) * I) := fun {n} hn t => by
    have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    simp only [f, LSeries.term_of_ne_zero hn, perronKernel,
      show ((Y / (n : ℝ) : ℝ) : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) =
        (Y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) / (n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) by
        rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (div_pos hYp hnp).ne'),
          cpow_def_of_ne_zero (ofReal_ne_zero.mpr hYp.ne'),
          cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn),
          ← ofReal_log (div_pos hYp hnp).le, ← ofReal_log hYp.le, ← ofReal_natCast,
          ← ofReal_log hnp.le, Real.log_div hYp.ne' hnp.ne', ofReal_sub, sub_mul, Complex.exp_sub]]; ring
  have hfm : ∀ n, AEStronglyMeasurable (f n) volume := fun n =>
    (eq_or_ne n 0).elim (fun h => by subst h; simpa [f] using aestronglyMeasurable_const) fun hn =>
      (funext (hfe hn)) ▸ ((integrable_perronKernel
        (div_pos hYp (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))) hσp).const_mul _).aestronglyMeasurable
  have hfb : ∑' n, ∫⁻ t, ‖f n t‖ₑ ≠ ⊤ := by
    have htf : (∑' n, ENNReal.ofReal (‖LSeries.term a (σ : ℂ) n‖ * Y ^ σ)) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (ha.norm.mul_right (Y ^ σ))]
      exact ENNReal.ofReal_ne_top
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top htf integrable_inv_one_add_sq.2.ne) ?_
    rw [← ENNReal.tsum_mul_right]; refine ENNReal.tsum_le_tsum fun n => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun t => ?_
    have ht : ‖LSeries.term a ((σ : ℂ) + (t : ℂ) * I) n‖ = ‖LSeries.term a (σ : ℂ) n‖ := by
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · simp [LSeries.term_of_ne_zero hn, ← ofReal_natCast,
          Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))]
    have hK : ‖perronKernel Y ((σ : ℂ) + (t : ℂ) * I)‖ ≤ Y ^ σ * (1 + t ^ 2)⁻¹ :=
      (norm_perronKernel_le hYp hσp t).trans (by
        rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left
          (inv_anti₀ (by positivity) (by nlinarith only [hσ])) (Real.rpow_nonneg hYp.le σ))
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by
      simp only [f, norm_mul, ht, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity : 0 ≤ 1 + t ^ 2)),
        mul_assoc]; exact mul_le_mul_of_nonneg_left hK (norm_nonneg _))
  simp_rw [show ∀ t : ℝ, LSeries a ((σ : ℂ) + (t : ℂ) * I) * perronKernel Y ((σ : ℂ) + (t : ℂ) * I) =
    ∑' n, f n t from fun _ => tsum_mul_right.symm]
  rw [integral_tsum hfm hfb, ← tsum_mul_left]
  have hev : ∀ n : ℕ, ((Y : ℂ) / (2 * (Real.pi : ℂ))) * (∫ t, f n t) =
      if n ∈ Finset.Icc 1 ⌊Y⌋₊ then a n * ((Y - (n : ℝ) : ℝ) : ℂ) else 0 := fun n => by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [f]
    · have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      simp_rw [hfe hn]
      rw [integral_const_mul, show ((Y : ℂ) / (2 * (Real.pi : ℂ))) * (a n * ∫ t, _) =
        (Y : ℂ) * (a n * ((1 / (2 * (Real.pi : ℂ))) * ∫ t, _)) by ring,
        perron_cesaro_single (div_pos hYp hnp) hσp]
      have hiff : 1 ≤ Y / (n : ℝ) ↔ n ∈ Finset.Icc 1 ⌊Y⌋₊ := by
        rw [one_le_div hnp, Finset.mem_Icc, Nat.le_floor_iff hYp.le]
        exact ⟨fun h => ⟨Nat.pos_of_ne_zero hn, h⟩, And.right⟩
      by_cases hm : n ∈ Finset.Icc 1 ⌊Y⌋₊
      · rw [if_pos (hiff.mpr hm), if_pos hm, inv_div]; push_cast
        rw [mul_left_comm, mul_sub, mul_one, mul_div_cancel₀ _ (ofReal_ne_zero.mpr hYp.ne')]
      · rw [if_neg (mt hiff.mp hm), if_neg hm, mul_zero, mul_zero]
  simp_rw [hev]; rw [tsum_eq_sum fun n hn => if_neg hn]
  exact (Finset.sum_congr rfl fun n hn => if_pos hn).symm
private lemma integral_tail_inv_sq {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹) (Icc (-T) T)ᶜ ∧
      ∫ t : ℝ in (Icc (-T) T)ᶜ, (t ^ 2)⁻¹ ≤ 2 * Real.pi / T := by
  have heq : (fun t : ℝ => 2 * (T ^ 2 + t ^ 2)⁻¹) = fun t => (2 / T ^ 2) * (1 + (t / T) ^ 2)⁻¹ := by
    ext t; field_simp [hT.ne']
  have hif : Integrable (fun t : ℝ => 2 * (T ^ 2 + t ^ 2)⁻¹) :=
    heq ▸ (integrable_inv_one_add_sq.comp_div hT.ne').const_mul _
  have hpt : ∀ t ∈ (Icc (-T) T)ᶜ, (t ^ 2)⁻¹ ≤ 2 * (T ^ 2 + t ^ 2)⁻¹ := fun t ht => by
    have ht2 : T ^ 2 ≤ t ^ 2 := by
      rw [sq_le_sq, abs_of_pos hT]; exact le_of_not_gt fun h => ht (abs_le.mp h.le)
    rw [← div_eq_mul_inv, inv_eq_one_div,
      div_le_div_iff₀ (lt_of_lt_of_le (sq_pos_of_pos hT) ht2) (by positivity)]
    linarith only [ht2]
  have hit : IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹) (Icc (-T) T)ᶜ :=
    hif.integrableOn.mono' (ContinuousOn.aestronglyMeasurable
      (continuousOn_inv₀.comp (continuous_pow 2).continuousOn fun t ht h0 =>
        ht (by rw [sq_eq_zero_iff.mp h0]; exact ⟨neg_nonpos.mpr hT.le, hT.le⟩))
      measurableSet_Icc.compl) (by
        filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with t ht
        simpa [Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg t))] using hpt t ht)
  refine ⟨hit, ((setIntegral_mono_on hit hif.integrableOn measurableSet_Icc.compl hpt).trans
    (setIntegral_le_integral hif (Eventually.of_forall fun _ => by positivity))).trans_eq ?_⟩
  rw [heq, integral_const_mul, Measure.integral_comp_div (fun u : ℝ => (1 + u ^ 2)⁻¹) T,
    smul_eq_mul, abs_of_pos hT, integral_univ_inv_one_add_sq]; field_simp [hT.ne']
private lemma cesaro_contour_shift {a : ℕ → ℂ} {F : ℂ → ℂ} {Y σ₀ T B A : ℝ} {r : ℂ} {ρ : ℝ}
    (hY : Real.exp 1 ≤ Y) (hσ₀_lo : (1 : ℝ) / 2 ≤ σ₀) (hσ₀_hi : σ₀ < 1)
    (hT : 2 ≤ T) (hB : 0 ≤ B) (hA : 0 ≤ A) (hρ : r = 0 ∨ (σ₀ < ρ ∧ ρ ≤ 1))
    (ha_sum : LSeriesSummable a (((1 + 1 / Real.log Y : ℝ) : ℂ)))
    (ha_eq : ∀ s : ℂ, 1 < s.re → LSeries a s = F s)
    (ha_vert : ∀ t : ℝ, ‖F (((1 + 1 / Real.log Y : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ A)
    (hF_cont : ContinuousOn F
      ((Icc σ₀ (1 + 1 / Real.log Y) ×ℂ Icc (-T) T) \ (if r = 0 then ∅ else {(ρ : ℂ)})))
    (hF_diff : DifferentiableOn ℂ F
      ((Ioo σ₀ (1 + 1 / Real.log Y) ×ℂ Ioo (-T) T) \ (if r = 0 then ∅ else {(ρ : ℂ)})))
    (hF_pole : r ≠ 0 → ∀ s ∈ (Ioo σ₀ (1 + 1 / Real.log Y) ×ℂ Ioo (-T) T) \ {(ρ : ℂ)},
      ‖F s - r / (s - (ρ : ℂ))‖ ≤ B)
    (hF_left : ∀ t ∈ Icc (-T) T, ‖F ((σ₀ : ℂ) + (t : ℂ) * I)‖ ≤ B)
    (hF_horiz : ∀ x ∈ Icc σ₀ (1 + 1 / Real.log Y),
      ‖F ((x : ℂ) + (T : ℝ) * I)‖ ≤ B ∧ ‖F ((x : ℂ) + (-T : ℝ) * I)‖ ≤ B) :
    ‖(∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, a n * ((Y - (n : ℝ) : ℝ) : ℂ)) -
        r * ((Y ^ (ρ + 1) / (ρ * (ρ + 1)) : ℝ) : ℂ)‖ ≤
      2 * B * Y ^ (σ₀ + 1) + 2 * B * Y ^ 2 / T ^ 2 + 3 * A * Y ^ 2 / T := by
  have hY1 : 1 ≤ Y := (Real.one_le_exp zero_le_one).trans hY
  have hYp : 0 < Y := lt_of_lt_of_le zero_lt_one hY1
  have hlY : 1 ≤ Real.log Y := (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) hY)
  set σ₁ : ℝ := 1 + 1 / Real.log Y
  have hσ₁ : 1 < σ₁ := lt_add_of_pos_right 1 (one_div_pos.mpr (lt_of_lt_of_le zero_lt_one hlY))
  have hσ₁2 : σ₁ ≤ 2 := by linarith only [div_le_one_of_le₀ hlY (zero_le_one.trans hlY)]
  have hYσ₁ : Y ^ σ₁ = Real.exp 1 * Y := by
    rw [show σ₁ = 1 / Real.log Y + 1 from add_comm _ _, Real.rpow_add hYp, Real.rpow_one, Real.rpow_def_of_pos hYp,
      one_div, mul_inv_cancel₀ (lt_of_lt_of_le zero_lt_one hlY).ne']
  have hTp : 0 < T := lt_of_lt_of_le zero_lt_two hT
  have hab : σ₀ ≤ σ₁ := (hσ₀_hi.trans hσ₁).le
  let g : ℝ → ℂ := fun t => F ((σ₁ : ℂ) + (t : ℂ) * I) * perronKernel Y ((σ₁ : ℂ) + (t : ℂ) * I)
  have hper : ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, a n * ((Y - (n : ℝ) : ℝ) : ℂ) =
      ((Y : ℂ) / (2 * (Real.pi : ℂ))) * ∫ t, g t :=
    (perron_cesaro_LSeries hY1 hσ₁ ha_sum).trans (congrArg _
      (integral_congr_ae (Eventually.of_forall fun t => by simp [g, ha_eq _ (show 1 < ((σ₁ : ℂ) + (t : ℂ) * I).re by simp [hσ₁])])))
  have hgi : Integrable g := by
    have hLc : Continuous (fun t : ℝ => LSeries a ((σ₁ : ℂ) + (t : ℂ) * I)) :=
      continuous_tsum (fun n => (eq_or_ne n 0).elim (fun h => by simp [h, continuous_const]) fun hn => by
        simp only [LSeries.term_of_ne_zero hn, ← ofReal_natCast]
        have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        exact continuous_const.div ((differentiable_ofReal_cpow hnp).continuous.comp
          (continuous_const.add (continuous_ofReal.mul continuous_const))) fun _ => by
          rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hnp.ne')]; exact Complex.exp_ne_zero _)
        ha_sum.norm fun n _ => (eq_or_ne n 0).elim (fun h => by simp [h]) fun hn => by
          simp [LSeries.term_of_ne_zero hn, ← ofReal_natCast,
            Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))]
    refine ((integrable_perronKernel hYp (zero_lt_one.trans hσ₁)).norm.const_mul A).mono'
      ((hLc.mul ((differentiableOn_perronKernel hYp (S := {s : ℂ | 0 < s.re}) fun _ h => h).continuousOn.comp_continuous
        (f := fun t : ℝ => (σ₁ : ℂ) + (t : ℂ) * I) (continuous_const.add (continuous_ofReal.mul continuous_const))
        fun _ => by simpa using zero_lt_one.trans hσ₁)).congr
        fun t => by simp [g, ha_eq _ (show 1 < ((σ₁ : ℂ) + (t : ℂ) * I).re by simp [hσ₁])]).aestronglyMeasurable
      (Eventually.of_forall fun t => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (ha_vert t) (norm_nonneg _))
  obtain ⟨hti, htb⟩ := integral_tail_inv_sq hTp
  have htail : ‖∫ t in (Icc (-T) T)ᶜ, g t‖ ≤ 2 * Real.pi * A * Real.exp 1 * Y / T :=
    ((norm_integral_le_integral_norm _).trans ((setIntegral_mono_on hgi.norm.integrableOn
      (hti.const_mul (A * (Real.exp 1 * Y))) measurableSet_Icc.compl fun t ht => by
        have ht0 : t ≠ 0 := fun h => ht (h ▸ ⟨neg_nonpos.mpr hTp.le, hTp.le⟩)
        rw [norm_mul, mul_assoc]
        exact mul_le_mul (ha_vert t) ((norm_perronKernel_le hYp (zero_lt_one.trans hσ₁) t).trans
          (by rw [hYσ₁, div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left
                (inv_anti₀ (sq_pos_of_ne_zero ht0) (by linarith only [sq_nonneg σ₁])) (by positivity)))
          (norm_nonneg _) hA).trans
      (by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left htb (by positivity) : ∫ t in (Icc (-T) T)ᶜ, A * (Real.exp 1 * Y) * (t ^ 2)⁻¹ ≤ A * (Real.exp 1 * Y) * (2 * Real.pi / T)))).trans_eq (by ring)
  have hdK : DifferentiableOn ℂ (perronKernel Y) (Icc σ₀ σ₁ ×ℂ Icc (-T) T) :=
    differentiableOn_perronKernel hYp fun _ hs => lt_of_lt_of_le (by norm_num) (hσ₀_lo.trans hs.1.1)
  have hdKo : DifferentiableOn ℂ (perronKernel Y) (Ioo σ₀ σ₁ ×ℂ Ioo (-T) T) :=
    hdK.mono fun _ hz => ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
  have hrect : rectBoundary (fun z => F z * perronKernel Y z) σ₀ σ₁ T =
      2 * (Real.pi : ℂ) * I * r * ((Y ^ ρ / (ρ * (ρ + 1)) : ℝ) : ℂ) := by
    by_cases hr : r = 0
    · subst hr; simp only [↓reduceIte, Set.sdiff_empty] at hF_cont hF_diff; simp only [mul_zero, zero_mul]
      exact rectBoundary_eq_zero hab hTp.le countable_empty (hF_cont.mul hdK.continuousOn) fun _ hz =>
        (hF_diff.mul hdKo).differentiableAt ((isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds hz.1)
    · obtain ⟨h1, h2⟩ := hρ.resolve_left hr; simp only [if_neg hr] at hF_cont hF_diff
      rw [rectBoundary_simple_pole_mul h1 (h2.trans_lt hσ₁) hTp hdK.continuousOn hdKo
        hF_cont hF_diff (hF_pole hr), perronKernel, ← ofReal_cpow hYp.le]; push_cast; rfl
  have hleft : ‖∫ t in (-T)..T, F ((σ₀ : ℂ) + (t : ℂ) * I) * perronKernel Y ((σ₀ : ℂ) + (t : ℂ) * I)‖ ≤
      4 * Real.pi * B * Y ^ σ₀ := by
    have hT' : -T ≤ T := neg_le_self hTp.le
    have hcl : ContinuousOn (fun t : ℝ => (σ₀ : ℂ) + (t : ℂ) * I) (Icc (-T) T) :=
      (continuous_const.add (continuous_ofReal.mul continuous_const)).continuousOn
    have hFc : ContinuousOn (fun t : ℝ =>
        F ((σ₀ : ℂ) + (t : ℂ) * I) * perronKernel Y ((σ₀ : ℂ) + (t : ℂ) * I)) (Icc (-T) T) :=
      (hF_cont.comp hcl fun _ ht => ⟨⟨by simp [hab], by simpa using ht⟩, by
        split_ifs with hr; exact notMem_empty _
        exact fun h => (hρ.resolve_left hr).1.ne (by simpa using congrArg Complex.re h)⟩).mul
        (hdK.continuousOn.comp hcl fun _ ht => ⟨by simp [hab], by simpa using ht⟩)
    refine ((intervalIntegral.norm_integral_le_integral_norm hT').trans
      (intervalIntegral.integral_mono_on hT' (hFc.norm.mono (by rw [uIcc_of_le hT'])).intervalIntegrable
        (integrable_inv_one_add_sq.const_mul (4 * B * Y ^ σ₀)).intervalIntegrable fun t ht => ?_)).trans ?_
    · rw [norm_mul, show 4 * B * Y ^ σ₀ * (1 + t ^ 2)⁻¹ = B * (Y ^ σ₀ * (4 * (1 + t ^ 2)⁻¹)) by ring]
      exact mul_le_mul (hF_left t ht) ((norm_perronKernel_le hYp (by linarith only [hσ₀_lo]) t).trans
        (by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left (by
              rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith only [hσ₀_lo, sq_nonneg t]) (Real.rpow_nonneg hYp.le σ₀))) (norm_nonneg _) hB
    · rw [intervalIntegral.integral_const_mul, integral_inv_one_add_sq, mul_right_comm _ Real.pi,
        mul_right_comm _ Real.pi]
      exact mul_le_mul_of_nonneg_left
        (by linarith only [Real.arctan_lt_pi_div_two T, Real.neg_pi_div_two_lt_arctan (-T)]) (by positivity)
  have hhor : ∀ {s : ℝ}, |s| = T → (∀ x ∈ Icc σ₀ σ₁, ‖F ((x : ℂ) + (s : ℝ) * I)‖ ≤ B) →
      ‖∫ x in σ₀..σ₁, F ((x : ℂ) + (s : ℝ) * I) * perronKernel Y ((x : ℂ) + (s : ℝ) * I)‖ ≤
      (3 / 2) * B * Real.exp 1 * Y / T ^ 2 := fun hs hFs =>
    ((intervalIntegral.norm_integral_le_of_norm_le_const (C := B * (Real.exp 1 * Y / T ^ 2)) fun x hx => by
      rw [uIoc_of_le hab] at hx; rw [norm_mul]
      exact mul_le_mul (hFs x ⟨hx.1.le, hx.2⟩) (hYσ₁ ▸ (norm_perronKernel_horiz hYp hTp hs).trans
        (div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hY1 hx.2) (sq_nonneg T)))
        (norm_nonneg _) hB).trans (by
      rw [abs_of_nonneg (sub_nonneg.mpr hab)]
      exact mul_le_mul_of_nonneg_left (show σ₁ - σ₀ ≤ 3 / 2 by linarith only [hσ₀_lo, hσ₁2])
        (by positivity) : _ ≤ B * (Real.exp 1 * Y / T ^ 2) * (3 / 2))).trans_eq (by ring)
  have hmid : ‖(∫ t in (-T)..T, g t) - 2 * (Real.pi : ℂ) * r * ((Y ^ ρ / (ρ * (ρ + 1)) : ℝ) : ℂ)‖ ≤
      4 * Real.pi * B * Y ^ σ₀ + 3 * B * Real.exp 1 * Y / T ^ 2 := by
    rw [show ‖(∫ t in (-T)..T, g t) - _‖ = ‖I * ((∫ t in (-T)..T, g t) - _)‖ by
        rw [norm_mul, norm_I, one_mul],
      show I * ((∫ t in (-T)..T, g t) - 2 * (Real.pi : ℂ) * r * ((Y ^ ρ / (ρ * (ρ + 1)) : ℝ) : ℂ)) =
        -(∫ x in σ₀..σ₁, F ((x : ℂ) + (-T : ℝ) * I) * perronKernel Y ((x : ℂ) + (-T : ℝ) * I)) +
          (∫ x in σ₀..σ₁, F ((x : ℂ) + (T : ℝ) * I) * perronKernel Y ((x : ℂ) + (T : ℝ) * I)) +
          I * ∫ t in (-T)..T, F ((σ₀ : ℂ) + (t : ℂ) * I) * perronKernel Y ((σ₀ : ℂ) + (t : ℂ) * I) by
        unfold rectBoundary at hrect; dsimp only [g]; linear_combination hrect]
    exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_neg _).trans_le (hhor ((abs_neg T).trans (abs_of_pos hTp)) fun x hx => (hF_horiz x hx).2))
      (hhor (abs_of_pos hTp) fun x hx => (hF_horiz x hx).1)))
      ((by rw [norm_mul, norm_I, one_mul] : ‖I * _‖ = ‖_‖).trans_le hleft))).trans_eq (by ring)
  have hpin : (0 : ℝ) < Real.pi := Real.pi_pos
  have hsp : (∫ t, g t) = (∫ t in (-T)..T, g t) + ∫ t in (Icc (-T) T)ᶜ, g t := by
    rw [← integral_add_compl measurableSet_Icc hgi, intervalIntegral.integral_of_le (neg_le_self hTp.le),
      MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [hper, show ((Y : ℂ) / (2 * (Real.pi : ℂ))) * (∫ t, g t) -
      r * ((Y ^ (ρ + 1) / (ρ * (ρ + 1)) : ℝ) : ℂ) = ((Y : ℂ) / (2 * (Real.pi : ℂ))) *
      (((∫ t in (-T)..T, g t) - 2 * (Real.pi : ℂ) * r * ((Y ^ ρ / (ρ * (ρ + 1)) : ℝ) : ℂ)) +
        ∫ t in (Icc (-T) T)ᶜ, g t) by
      rw [hsp, Real.rpow_add_one hYp.ne']; push_cast
      field_simp [ofReal_ne_zero.mpr hpin.ne']; ring,
    norm_mul, norm_div, norm_real, Real.norm_of_nonneg hYp.le, norm_mul, Complex.norm_two,
    norm_real, Real.norm_of_nonneg hpin.le]
  have he3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hm := mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hmid htail))
    (div_nonneg hYp.le (mul_nonneg zero_le_two hpin.le))
  refine hm.trans ?_
  rw [mul_add, mul_add, show Y / (2 * Real.pi) * (4 * Real.pi * B * Y ^ σ₀) = 2 * B * Y ^ (σ₀ + 1) by
    rw [Real.rpow_add_one hYp.ne']; field_simp [hpin.ne']; ring]
  refine add_le_add (add_le_add le_rfl ?_) ?_
  · exact ((by ring : _ = 3 * Real.exp 1 * (B * Y ^ 2 / (2 * Real.pi * T ^ 2))).trans_le
      (mul_le_mul_of_nonneg_right (by linarith only [he3, hpi3] : 3 * Real.exp 1 ≤ 4 * Real.pi)
        (by positivity))).trans_eq (by field_simp [hpin.ne']; ring)
  · exact ((show _ = Real.exp 1 * (A * Y ^ 2 / T) by field_simp [hpin.ne']).trans_le
      (mul_le_mul_of_nonneg_right he3.le (by positivity))).trans_eq (by ring)
private lemma cesaro_diff_eq {a : ℕ → ℂ} {Y h : ℝ} (hY : 0 ≤ Y) (hh : 0 < h) :
    ((∑ n ∈ Finset.Icc 1 ⌊Y + h⌋₊, a n * ((Y + h - (n : ℝ) : ℝ) : ℂ)) -
        (∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, a n * ((Y - (n : ℝ) : ℝ) : ℂ))) / (h : ℂ) -
      (∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, a n) =
    ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊Y + h⌋₊, a n * (((Y + h - (n : ℝ)) / h : ℝ) : ℂ) := by
  have _ := hY
  have hh0 : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh.ne'
  rw [show Finset.Icc 1 ⌊Y + h⌋₊ = Finset.Icc 1 ⌊Y⌋₊ ∪ Finset.Ioc ⌊Y⌋₊ ⌊Y + h⌋₊ by
      have := Nat.floor_mono (show Y ≤ Y + h by linarith only [hh])
      ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega,
    Finset.sum_union (Finset.disjoint_left.mpr fun _ a b =>
      not_lt_of_ge (Finset.mem_Icc.mp a).2 (Finset.mem_Ioc.mp b).1),
    add_sub_right_comm, add_div, ← Finset.sum_sub_distrib, Finset.sum_div, Finset.sum_div,
    Finset.sum_congr rfl fun n _ => show (a n * ((Y + h - n : ℝ) : ℂ) -
      a n * ((Y - n : ℝ) : ℂ)) / (h : ℂ) = a n by
        rw [← mul_sub, show ((Y + h - n : ℝ) : ℂ) - ((Y - n : ℝ) : ℂ) = h by push_cast; ring,
          mul_div_cancel_right₀ _ hh0], add_sub_cancel_left]
  exact Finset.sum_congr rfl fun _ _ => by push_cast; ring
private lemma weight_in_unit_interval {Y h : ℝ} (hY : 0 ≤ Y) (hh : 0 < h) {n : ℕ}
    (hn : n ∈ Finset.Ioc ⌊Y⌋₊ ⌊Y + h⌋₊) :
    0 ≤ (Y + h - (n : ℝ)) / h ∧ (Y + h - (n : ℝ)) / h ≤ 1 := by
  have hhi : (n : ℝ) ≤ Y + h := (Nat.le_floor_iff (add_nonneg hY hh.le)).mp (Finset.mem_Ioc.mp hn).2
  have hlo : Y < n := Nat.lt_of_floor_lt (Finset.mem_Ioc.mp hn).1
  exact ⟨div_nonneg (sub_nonneg.mpr hhi) hh.le, (div_le_one hh).mpr (by linarith only [hlo])⟩
private lemma unsmooth_vonMangoldt {Y ε : ℝ} (hY : 1 ≤ Y) (hε_pos : 0 < ε)
    (hε_hi : ε ≤ 1 / 16)
    (hbd : ∀ Z : ℝ, (3 / 4) * Y ≤ Z → Z ≤ (5 / 4) * Y →
      |(∑ n ∈ Finset.Icc 1 ⌊Z⌋₊, ArithmeticFunction.vonMangoldt n * (Z - (n : ℝ))) -
        Z ^ 2 / 2| ≤ ε * Z ^ 2) :
    |(∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, ArithmeticFunction.vonMangoldt n) - Y| ≤
      5 * Real.sqrt ε * Y := by
  set η : ℝ := Real.sqrt ε
  have hη_pos : 0 < η := Real.sqrt_pos.mpr hε_pos
  have hη_hi : η ≤ 1 / 4 := (Real.sqrt_le_sqrt hε_hi).trans_eq (by norm_num)
  have hη_sq : η ^ 2 = ε := Real.sq_sqrt hε_pos.le
  set h : ℝ := η * Y
  have hh_pos : 0 < h := mul_pos hη_pos (zero_lt_one.trans_le hY)
  have hh_hi : h ≤ (1 / 4) * Y := mul_le_mul_of_nonneg_right hη_hi (zero_le_one.trans hY)
  let S : ℝ → ℝ := fun Z => ∑ n ∈ Finset.Icc 1 ⌊Z⌋₊, ArithmeticFunction.vonMangoldt n * (Z - n)
  let ψ : ℝ → ℝ := fun Z => ∑ n ∈ Finset.Icc 1 ⌊Z⌋₊, ArithmeticFunction.vonMangoldt n
  have hdiff : ∀ U : ℝ, 0 ≤ U → (S (U + h) - S U) / h - ψ U =
      ∑ n ∈ Finset.Ioc ⌊U⌋₊ ⌊U + h⌋₊, ArithmeticFunction.vonMangoldt n * ((U + h - n) / h) :=
    fun U hU => by
      have hc := congr_arg Complex.re
        (cesaro_diff_eq (a := fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) hU hh_pos)
      have h1 : ∀ s : Finset ℕ, ∀ w : ℕ → ℝ,
          (∑ n ∈ s, (ArithmeticFunction.vonMangoldt n : ℂ) * ((w n : ℝ) : ℂ)) =
            ((∑ n ∈ s, ArithmeticFunction.vonMangoldt n * w n : ℝ) : ℂ) := fun _ _ => by
        push_cast; rfl
      rw [h1, h1, show (∑ n ∈ Finset.Icc 1 ⌊U⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ)) =
        ((ψ U : ℝ) : ℂ) by dsimp only [ψ]; push_cast; rfl, h1, ← ofReal_sub, ← ofReal_div,
        ← ofReal_sub, ofReal_re, ofReal_re] at hc
      exact hc
  have hY0 := abs_le.mp (hbd Y (by linarith only [hY]) (by linarith only [hY]))
  have hYp := abs_le.mp (hbd (Y + h) (by linarith only [hY, hh_pos]) (by linarith only [hY, hh_hi]))
  have hYm := abs_le.mp (hbd (Y - h) (by linarith only [hY, hh_hi]) (by linarith only [hY, hh_pos]))
  have hup : ψ Y - Y ≤ 5 * η * Y := by
    have hle : ψ Y ≤ (S (Y + h) - S Y) / h := by
      have hsn : 0 ≤ ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊Y + h⌋₊,
          ArithmeticFunction.vonMangoldt n * ((Y + h - n) / h) :=
        Finset.sum_nonneg fun n hn => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
          (weight_in_unit_interval (zero_le_one.trans hY) hh_pos hn).1
      linarith only [hdiff Y (zero_le_one.trans hY), hsn]
    have hn : S (Y + h) - S Y ≤ (Y + 5 * η * Y) * h := by
      have hq : ε * ((Y + h) ^ 2 + Y ^ 2) ≤ 3 * η ^ 2 * Y ^ 2 := by
        rw [← hη_sq]; exact (mul_le_mul_of_nonneg_left
          (show (Y + h) ^ 2 + Y ^ 2 ≤ 3 * Y ^ 2 by nlinarith only [hY, hh_pos, hh_hi])
          (sq_nonneg η)).trans_eq (by ring)
      have hd : S (Y + h) - S Y ≤ (Y + h) ^ 2 / 2 - Y ^ 2 / 2 + ε * ((Y + h) ^ 2 + Y ^ 2) := by
        linarith only [hYp.2, hY0.1]
      dsimp only [h] at hd hq ⊢; nlinarith only [hd, hq, hY, hη_pos, hη_hi]
    linarith only [hle, (div_le_iff₀ hh_pos).mpr hn]
  have hlo : -(5 * η * Y) ≤ ψ Y - Y := by
    have hsp : ψ Y = ψ (Y - h) + ∑ n ∈ Finset.Ioc ⌊Y - h⌋₊ ⌊Y⌋₊, ArithmeticFunction.vonMangoldt n := by
      have hun : Finset.Icc 1 ⌊Y⌋₊ = Finset.Icc 1 ⌊Y - h⌋₊ ∪ Finset.Ioc ⌊Y - h⌋₊ ⌊Y⌋₊ := by
        have := Nat.floor_mono (show Y - h ≤ Y by linarith only [hh_pos])
        ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
      dsimp only [ψ]; rw [hun, Finset.sum_union (Finset.disjoint_left.mpr fun _ a b =>
        not_lt_of_ge (Finset.mem_Icc.mp a).2 (Finset.mem_Ioc.mp b).1)]
    have hd := hdiff (Y - h) (by linarith only [hY, hh_hi])
    simp only [sub_add_cancel] at hd
    have hge : (S Y - S (Y - h)) / h ≤ ψ Y := by
      have hsl : ∑ n ∈ Finset.Ioc ⌊Y - h⌋₊ ⌊Y⌋₊,
          ArithmeticFunction.vonMangoldt n * ((Y - n) / h) ≤
          ∑ n ∈ Finset.Ioc ⌊Y - h⌋₊ ⌊Y⌋₊, ArithmeticFunction.vonMangoldt n :=
        Finset.sum_le_sum fun n hn => mul_le_of_le_one_right
          ArithmeticFunction.vonMangoldt_nonneg (by
            simpa only [sub_add_cancel] using (weight_in_unit_interval (Y := Y - h)
              (by linarith only [hY, hh_hi]) hh_pos (by simpa only [sub_add_cancel] using hn)).2)
      linarith only [hsp, hd, hsl]
    have hn : (Y - 5 * η * Y) * h ≤ S Y - S (Y - h) := by
      have hq : ε * (Y ^ 2 + (Y - h) ^ 2) ≤ 3 * η ^ 2 * Y ^ 2 := by
        rw [← hη_sq]; exact (mul_le_mul_of_nonneg_left
          (show Y ^ 2 + (Y - h) ^ 2 ≤ 3 * Y ^ 2 by nlinarith only [hY, hh_pos, hh_hi])
          (sq_nonneg η)).trans_eq (by ring)
      have hd' : Y ^ 2 / 2 - (Y - h) ^ 2 / 2 - ε * (Y ^ 2 + (Y - h) ^ 2) ≤ S Y - S (Y - h) := by
        linarith only [hY0.1, hYm.2]
      dsimp only [h] at hd' hq ⊢; nlinarith only [hd', hq, hY, hη_pos, hη_hi]
    linarith only [hge, (le_div_iff₀ hh_pos).mpr hn]
  exact abs_le.mpr ⟨hlo, hup⟩
private lemma unsmooth_twisted {a : ℕ → ℂ} {g : ℝ → ℂ} {m : ℂ} {Y ε : ℝ}
    (hY : 1 ≤ Y) (hε_pos : 0 < ε) (hε_hi : ε ≤ 1 / 16)
    (ha_le : ∀ n : ℕ, ‖a n‖ ≤ ArithmeticFunction.vonMangoldt n)
    (hψ_short : ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊Y + Real.sqrt ε * Y⌋₊,
      ArithmeticFunction.vonMangoldt n ≤ 13 * Real.sqrt ε * Y)
    (hbd1 : ‖(∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, a n * ((Y - (n : ℝ) : ℝ) : ℂ)) - g Y‖ ≤ ε * Y ^ 2)
    (hbd2 : ‖(∑ n ∈ Finset.Icc 1 ⌊Y + Real.sqrt ε * Y⌋₊,
        a n * ((Y + Real.sqrt ε * Y - (n : ℝ) : ℝ) : ℂ)) -
        g (Y + Real.sqrt ε * Y)‖ ≤ ε * (Y + Real.sqrt ε * Y) ^ 2)
    (hg_diff : ‖(g (Y + Real.sqrt ε * Y) - g Y) / ((Real.sqrt ε * Y : ℝ) : ℂ) - m‖ ≤
      Real.sqrt ε * Y) :
    ‖(∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, a n) - m‖ ≤ 18 * Real.sqrt ε * Y := by
  set η : ℝ := Real.sqrt ε
  have hη_pos : 0 < η := Real.sqrt_pos.mpr hε_pos
  have hη_hi : η ≤ 1 / 4 := by
    rw [show (1 / 4 : ℝ) = Real.sqrt (1 / 16) by
      rw [eq_comm, Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num]
    exact Real.sqrt_le_sqrt hε_hi
  have hη_sq : η ^ 2 = ε := Real.sq_sqrt hε_pos.le
  set h : ℝ := η * Y
  have hh_pos : 0 < h := mul_pos hη_pos (by linarith)
  set S₁ := ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, a n * ((Y - (n : ℝ) : ℝ) : ℂ)
  set S₂ := ∑ n ∈ Finset.Icc 1 ⌊Y + h⌋₊, a n * ((Y + h - (n : ℝ) : ℝ) : ℂ)
  set P := ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, a n
  set R := ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊Y + h⌋₊, a n * (((Y + h - (n : ℝ)) / h : ℝ) : ℂ)
  have hident : P - m =
      ((S₂ - g (Y + h)) - (S₁ - g Y)) / (h : ℂ) +
        ((g (Y + h) - g Y) / (h : ℂ) - m) - R := by
    have hd : (S₂ - S₁) / (h : ℂ) - P = R := cesaro_diff_eq (by linarith) hh_pos
    have hh0 : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh_pos.ne'
    have hP : P = (S₂ - S₁) / (h : ℂ) - R := by linear_combination -hd
    rw [hP]
    field_simp [hh0]
    ring
  have hR : ‖R‖ ≤ 13 * η * Y := by
    refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun n hn => ?_) hψ_short)
    have hw := weight_in_unit_interval (by linarith) hh_pos hn
    rw [norm_mul, norm_real, Real.norm_of_nonneg hw.1]
    exact (mul_le_mul_of_nonneg_right (ha_le n) hw.1).trans
      (mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg hw.2)
  have hE : ‖((S₂ - g (Y + h)) - (S₁ - g Y)) / (h : ℂ)‖ ≤ 4 * η * Y := by
    rw [norm_div, norm_real, Real.norm_of_nonneg hh_pos.le, div_le_iff₀ hh_pos]
    have h1 : ‖(S₂ - g (Y + h)) - (S₁ - g Y)‖ ≤ ε * (Y + h) ^ 2 + ε * Y ^ 2 :=
      (norm_sub_le _ _).trans (add_le_add hbd2 hbd1)
    have h2 : ε * (Y + h) ^ 2 + ε * Y ^ 2 ≤ 4 * η * Y * h := by
      have hh_hi : h ≤ (1 / 4) * Y := mul_le_mul_of_nonneg_right hη_hi (by linarith)
      have : (Y + h) ^ 2 + Y ^ 2 ≤ 4 * Y ^ 2 := by nlinarith
      rw [← hη_sq]
      dsimp only [h]
      nlinarith
    exact h1.trans h2
  rw [hident]
  calc ‖((S₂ - g (Y + h)) - (S₁ - g Y)) / (h : ℂ) +
          ((g (Y + h) - g Y) / (h : ℂ) - m) - R‖
      ≤ ‖((S₂ - g (Y + h)) - (S₁ - g Y)) / (h : ℂ)‖ +
          ‖(g (Y + h) - g Y) / (h : ℂ) - m‖ + ‖R‖ := by
        linarith [norm_sub_le
          (((S₂ - g (Y + h)) - (S₁ - g Y)) / (h : ℂ) + ((g (Y + h) - g Y) / (h : ℂ) - m)) R,
          norm_add_le (((S₂ - g (Y + h)) - (S₁ - g Y)) / (h : ℂ))
            ((g (Y + h) - g Y) / (h : ℂ) - m)]
    _ ≤ 18 * η * Y := by linarith
private lemma siegel_main_diff_bound {Y h β : ℝ} (hY : 1 ≤ Y) (hh : 0 < h)
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    |((-(Y + h) ^ (β + 1) / (β * (β + 1)) - (-Y ^ (β + 1) / (β * (β + 1)))) / h) -
      (-Y ^ β / β)| ≤ h := by
  have cont_pow : ∀ a b p : ℝ, 1 ≤ a → a ≤ b →
      IntervalIntegrable (fun t : ℝ => t ^ p) volume a b := fun a b p ha hab =>
    (ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl <| by
      rw [uIcc_of_le hab] at ht; dsimp only [id]; linarith [ht.1]).intervalIntegrable
  have hftc1 : ((Y + h) ^ (β + 1) - Y ^ (β + 1)) / (β * (β + 1)) =
      ∫ t : ℝ in Y..(Y + h), t ^ β / β := by
    have hd : ∀ t ∈ uIcc Y (Y + h),
        HasDerivAt (fun u : ℝ => u ^ (β + 1) / (β * (β + 1))) (t ^ β / β) t := by
      intro t ht
      rw [uIcc_of_le (by linarith)] at ht
      have htp : 0 < t := by linarith [ht.1]
      have h1 := (Real.hasDerivAt_rpow_const (x := t) (p := β + 1)
        (Or.inl htp.ne')).div_const (β * (β + 1))
      have heq : (β + 1) * t ^ (β + 1 - 1) / (β * (β + 1)) = t ^ β / β := by
        rw [add_sub_cancel_right]
        field_simp [hβ0.ne', (show β + 1 ≠ 0 by linarith)]
      exact heq ▸ h1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((cont_pow Y (Y + h) β hY (by linarith)).div_const β)]
    ring
  have hstep : ∀ t ∈ Icc Y (Y + h), 0 ≤ t ^ β / β - Y ^ β / β ∧ t ^ β / β - Y ^ β / β ≤ h := by
    intro t ht
    have hnn : 0 ≤ t ^ β / β - Y ^ β / β := by
      rw [sub_nonneg]
      exact div_le_div_of_nonneg_right (Real.rpow_le_rpow (by linarith) ht.1 hβ0.le) hβ0.le
    have hftc2 : t ^ β / β - Y ^ β / β = ∫ u : ℝ in Y..t, u ^ (β - 1) := by
      have hd : ∀ u ∈ uIcc Y t, HasDerivAt (fun v : ℝ => v ^ β / β) (u ^ (β - 1)) u := by
        intro u hu
        rw [uIcc_of_le ht.1] at hu
        have hup : 0 < u := by linarith [hu.1]
        have h1 := (Real.hasDerivAt_rpow_const (x := u) (p := β) (Or.inl hup.ne')).div_const β
        have heq : β * u ^ (β - 1) / β = u ^ (β - 1) := by field_simp [hβ0.ne']
        exact heq ▸ h1
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (cont_pow Y t (β - 1) hY ht.1)).symm
    have hup : ∫ u : ℝ in Y..t, u ^ (β - 1) ≤ h := by
      have hbd : ∀ u ∈ Icc Y t, u ^ (β - 1) ≤ 1 := fun u hu =>
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hu.1]) (by linarith)
      calc ∫ u : ℝ in Y..t, u ^ (β - 1)
          ≤ ∫ _ : ℝ in Y..t, (1 : ℝ) :=
            intervalIntegral.integral_mono_on ht.1 (cont_pow Y t (β - 1) hY ht.1)
              intervalIntegrable_const hbd
        _ = t - Y := by simp
        _ ≤ h := by linarith [ht.2]
    exact ⟨hnn, hftc2 ▸ hup⟩
  have hiβ : IntervalIntegrable (fun t : ℝ => t ^ β / β) volume Y (Y + h) :=
    (cont_pow Y (Y + h) β hY (by linarith)).div_const β
  have hrew : ((-(Y + h) ^ (β + 1) / (β * (β + 1)) - (-Y ^ (β + 1) / (β * (β + 1)))) / h) -
      (-Y ^ β / β) =
      -((∫ t : ℝ in Y..(Y + h), (t ^ β / β - Y ^ β / β)) / h) := by
    rw [intervalIntegral.integral_sub hiβ intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, ← hftc1]
    field_simp [hh.ne']
    ring
  rw [hrew, abs_neg, abs_div, abs_of_pos hh]
  have hint_nn : 0 ≤ ∫ t : ℝ in Y..(Y + h), (t ^ β / β - Y ^ β / β) :=
    intervalIntegral.integral_nonneg (by linarith) fun t ht => (hstep t ht).1
  have hint_le : ∫ t : ℝ in Y..(Y + h), (t ^ β / β - Y ^ β / β) ≤ h * h := by
    calc ∫ t : ℝ in Y..(Y + h), (t ^ β / β - Y ^ β / β)
        ≤ ∫ _ : ℝ in Y..(Y + h), h :=
          intervalIntegral.integral_mono_on (by linarith) (hiβ.sub intervalIntegrable_const)
            intervalIntegrable_const fun t ht => (hstep t ht).2
      _ = h * h := by simp
  rw [abs_of_nonneg hint_nn, div_le_iff₀ hh]
  exact hint_le
private lemma eventually_pow_mul_exp_neg_le (m : ℕ) {α K : ℝ} (hα : 0 < α) (hK : 0 < K) :
    ∃ U : ℝ, 1 ≤ U ∧ ∀ u : ℝ, U ≤ u → K * u ^ m * Real.exp (-α * u) ≤ 1 := by
  have ht : Tendsto (fun u : ℝ => (K / α ^ m) * ((α * u) ^ m * Real.exp (-(α * u))))
      atTop (𝓝 ((K / α ^ m) * 0)) :=
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp
      (Tendsto.const_mul_atTop hα tendsto_id)).const_mul (K / α ^ m)
  rw [mul_zero] at ht
  have hev := ht.eventually (ge_mem_nhds zero_lt_one)
  rw [eventually_atTop] at hev
  obtain ⟨U₀, hU₀⟩ := hev
  refine ⟨max 1 U₀, le_max_left _ _, fun u hu => ?_⟩
  have h1 := hU₀ u ((le_max_right 1 U₀).trans hu)
  have heq : (K / α ^ m) * ((α * u) ^ m * Real.exp (-(α * u))) =
      K * u ^ m * Real.exp (-α * u) := by
    rw [mul_pow, neg_mul]
    field_simp [hα.ne']
  rwa [heq] at h1
private lemma primitive_ne_one_of_two_le {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {χ : DirichletCharacter ℂ d} (hχ : χ.IsPrimitive) : χ ≠ 1 := by
  intro h1
  have hc : χ.conductor = d := hχ
  rw [h1, DirichletCharacter.conductor_one] at hc
  omega
private lemma norm_LSeries_le_zeta_logDeriv {a : ℕ → ℂ} {σ : ℝ} (hσ : 1 < σ)
    (ha : ∀ n : ℕ, ‖a n‖ ≤ ArithmeticFunction.vonMangoldt n) (t : ℝ) :
    ‖LSeries a ((σ : ℂ) + (t : ℂ) * I)‖ ≤
      ‖-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)‖ := by
  have hsumΛ : LSeriesSummable (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by simp [hσ])
  have hterm_le : ∀ n : ℕ,
      ‖LSeries.term a ((σ : ℂ) + (t : ℂ) * I) n‖ ≤
        (LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (σ : ℂ) n).re := by
    intro n
    by_cases hn : n = 0
    · simp [hn]
    · have hnp : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      simp only [LSeries.term_of_ne_zero hn, norm_div]
      rw [← ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hnp]
      have hre_s : ((σ : ℂ) + (t : ℂ) * I).re = σ := by simp
      rw [hre_s]
      have hrhs : ((ArithmeticFunction.vonMangoldt n : ℂ) / ((n : ℝ) : ℂ) ^ (σ : ℂ)).re =
          ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ := by
        rw [← ofReal_cpow hnp.le, ← ofReal_div, ofReal_re]
      rw [hrhs]
      exact div_le_div_of_nonneg_right (ha n) (Real.rpow_nonneg hnp.le σ)
  have hsum_re : Summable (fun n : ℕ =>
      (LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (σ : ℂ) n).re) :=
    Complex.reCLM.summable hsumΛ
  have hsum_norm : Summable (fun n : ℕ => ‖LSeries.term a ((σ : ℂ) + (t : ℂ) * I) n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hsum_re
  calc ‖LSeries a ((σ : ℂ) + (t : ℂ) * I)‖
      ≤ ∑' n : ℕ, ‖LSeries.term a ((σ : ℂ) + (t : ℂ) * I) n‖ :=
        norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' n : ℕ,
          (LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (σ : ℂ) n).re :=
        hsum_norm.tsum_le_tsum hterm_le hsum_re
    _ = (LSeries (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (σ : ℂ)).re :=
        (Complex.reCLM.map_tsum hsumΛ).symm
    _ ≤ ‖LSeries (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (σ : ℂ)‖ :=
        Complex.re_le_norm _
    _ = ‖-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)‖ := by
        rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div (by simp [hσ])]
private lemma differentiableOn_neg_logDeriv_zeta {S : Set ℂ}
    (hS : ∀ s ∈ S, s ≠ 1 → riemannZeta s ≠ 0) :
    DifferentiableOn ℂ (fun s => -deriv riemannZeta s / riemannZeta s) (S \ {1}) := by
  have hana : AnalyticOnNhd ℂ riemannZeta ({(1 : ℂ)}ᶜ) :=
    differentiableOn_riemannZeta.analyticOnNhd isOpen_compl_singleton
  intro s hs
  have hne : s ≠ 1 := hs.2
  have hd1 : DifferentiableAt ℂ riemannZeta s := differentiableAt_riemannZeta hne
  have hd2 : DifferentiableAt ℂ (deriv riemannZeta) s := (hana s hne).deriv.differentiableAt
  exact (hd2.neg.div hd1 (hS s hs.1 hne)).differentiableWithinAt
private lemma differentiableOn_neg_logDeriv_LFunction {d : ℕ} [NeZero d]
    {χ : DirichletCharacter ℂ d} (hχ : χ ≠ 1) {S : Set ℂ}
    (hS : ∀ s ∈ S, DirichletCharacter.LFunction χ s ≠ 0) :
    DifferentiableOn ℂ
      (fun s => -deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s)
      S := by
  have hdL : Differentiable ℂ (DirichletCharacter.LFunction χ) :=
    DirichletCharacter.differentiable_LFunction hχ
  intro s hs
  have hd2 : DifferentiableAt ℂ (deriv (DirichletCharacter.LFunction χ)) s :=
    (hdL.analyticAt s).deriv.differentiableAt
  exact (hd2.neg.div (hdL s) (hS s hs)).differentiableWithinAt
private lemma LSeries_twist_eq_LFunction_logDeriv {d : ℕ} [NeZero d]
    (χ : DirichletCharacter ℂ d) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (χ n : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ)) s =
      -deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s := by
  have h1 := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs
  rw [← DirichletCharacter.LFunction_eq_LSeries χ hs,
    ← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs] at h1
  exact h1
private lemma siegel_E_bounds {X β : ℝ} (hX : 1 ≤ X) (hβ0 : 0 < β) (hβ1 : β < 1) :
    0 ≤ ((2 * X) ^ β - X ^ β) / β ∧ ((2 * X) ^ β - X ^ β) / β ≤ X := by
  have hle : X ≤ 2 * X := by linarith
  have hd : ∀ t ∈ uIcc X (2 * X), HasDerivAt (fun u : ℝ => u ^ β / β) (t ^ (β - 1)) t := by
    intro t ht
    rw [uIcc_of_le hle] at ht
    have htp : 0 < t := by linarith [ht.1]
    have h1 := (Real.hasDerivAt_rpow_const (x := t) (p := β) (Or.inl htp.ne')).div_const β
    have heq : β * t ^ (β - 1) / β = t ^ (β - 1) := by field_simp [hβ0.ne']
    exact heq ▸ h1
  have hi : IntervalIntegrable (fun t : ℝ => t ^ (β - 1)) volume X (2 * X) :=
    (ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl <| by
      rw [uIcc_of_le hle] at ht; dsimp only [id]; linarith [ht.1]).intervalIntegrable
  have hftc : ((2 * X) ^ β - X ^ β) / β = ∫ t : ℝ in X..(2 * X), t ^ (β - 1) := by
    rw [sub_div, ← intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  rw [hftc]
  refine ⟨intervalIntegral.integral_nonneg hle fun t ht =>
    Real.rpow_nonneg (by linarith [ht.1]) _, ?_⟩
  calc ∫ t : ℝ in X..(2 * X), t ^ (β - 1)
      ≤ ∫ _ : ℝ in X..(2 * X), (1 : ℝ) :=
        intervalIntegral.integral_mono_on hle hi intervalIntegrable_const fun t ht =>
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith [ht.1]) (by linarith)
    _ = X := by simp; ring
private lemma exists_small_conductor_zero_free (D : ℕ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (d : ℕ) [NeZero d], d ∈ Finset.Icc 2 D →
      ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
      ∀ β : ℝ, 1 - δ₀ ≤ β → β ≤ 1 → DirichletCharacter.LFunction χ (β : ℂ) ≠ 0 := by
  classical
  have hsingle : ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d), χ ≠ 1 →
      ∃ δ : ℝ, 0 < δ ∧ ∀ β : ℝ, 1 - δ ≤ β → β ≤ 1 →
        DirichletCharacter.LFunction χ (β : ℂ) ≠ 0 := by
    intro d _ χ hχ
    have hcont : Continuous (fun β : ℝ => DirichletCharacter.LFunction χ (β : ℂ)) :=
      (DirichletCharacter.differentiable_LFunction hχ).continuous.comp continuous_ofReal
    have hne : DirichletCharacter.LFunction χ ((1 : ℝ) : ℂ) ≠ 0 := by
      simpa using DirichletCharacter.LFunction_apply_one_ne_zero hχ
    have hopen : IsOpen {β : ℝ | DirichletCharacter.LFunction χ (β : ℂ) ≠ 0} :=
      isOpen_ne.preimage hcont
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 1 hne
    refine ⟨ε / 2, half_pos hε, fun β hlo hhi => hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith)]
    linarith
  have hd_step : ∀ (d : ℕ), 2 ≤ d →
      ∃ δ : ℝ, 0 < δ ∧ ∀ [NeZero d] (χ : DirichletCharacter ℂ d), χ ≠ 1 →
        ∀ β : ℝ, 1 - δ ≤ β → β ≤ 1 → DirichletCharacter.LFunction χ (β : ℂ) ≠ 0 := by
    intro d hd
    have hdnz : NeZero d := ⟨by omega⟩
    let S : Finset (DirichletCharacter ℂ d) := Finset.univ.filter (fun χ => χ ≠ 1)
    suffices hS : ∀ T : Finset (DirichletCharacter ℂ d),
        (∀ χ ∈ T, χ ≠ 1) → ∃ δ : ℝ, 0 < δ ∧ ∀ χ ∈ T,
          ∀ β : ℝ, 1 - δ ≤ β → β ≤ 1 →
            @DirichletCharacter.LFunction d hdnz χ (β : ℂ) ≠ 0 by
      obtain ⟨δ, hδ, h⟩ := hS S (fun χ hχ => (Finset.mem_filter.mp hχ).2)
      refine ⟨δ, hδ, fun {inst} χ hχ β hlo hhi => ?_⟩
      convert h χ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hχ⟩) β hlo hhi
    intro T
    refine Finset.induction_on T ?_ ?_
    · intro _; exact ⟨1, one_pos, fun _ h => False.elim (Finset.notMem_empty _ h)⟩
    · intro χ₀ T' _ ih hT
      obtain ⟨δ₁, hδ₁, h₁⟩ := hsingle d χ₀ (hT χ₀ (Finset.mem_insert_self _ _))
      obtain ⟨δ₂, hδ₂, h₂⟩ := ih (fun χ hχ => hT χ (Finset.mem_insert_of_mem hχ))
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun χ hχ β hlo hhi => ?_⟩
      rcases Finset.mem_insert.mp hχ with rfl | hmem
      · exact h₁ β (by linarith [min_le_left δ₁ δ₂]) hhi
      · exact h₂ χ hmem β (by linarith [min_le_right δ₁ δ₂]) hhi
  suffices hfin : ∀ U : Finset ℕ, (∀ d ∈ U, 2 ≤ d) →
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (d : ℕ) [NeZero d], d ∈ U →
        ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
        ∀ β : ℝ, 1 - δ₀ ≤ β → β ≤ 1 → DirichletCharacter.LFunction χ (β : ℂ) ≠ 0 from
    hfin (Finset.Icc 2 D) (fun d hd => (Finset.mem_Icc.mp hd).1)
  intro U
  refine Finset.induction_on U ?_ ?_
  · intro _; exact ⟨1, one_pos, fun _ _ h => False.elim (Finset.notMem_empty _ h)⟩
  · intro d₀ U' _ ih hU
    obtain ⟨δ₁, hδ₁, h₁⟩ := hd_step d₀ (hU d₀ (Finset.mem_insert_self _ _))
    obtain ⟨δ₂, hδ₂, h₂⟩ := ih (fun d hd => hU d (Finset.mem_insert_of_mem hd))
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun d _ hd χ hχ β hlo hhi => ?_⟩
    rcases Finset.mem_insert.mp hd with rfl | hmem
    · exact h₁ χ hχ β (by linarith [min_le_left δ₁ δ₂]) hhi
    · exact h₂ d hmem χ hχ β (by linarith [min_le_right δ₁ δ₂]) hhi
private lemma dyadic_sub_Icc {α : Type*} [AddCommGroup α] (f : ℕ → α) {X : ℝ} (hX : 1 ≤ X) :
    ∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊, f n =
      (∑ n ∈ Finset.Icc 1 ⌊2 * X⌋₊, f n) - ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, f n := by
  have hle : ⌊X⌋₊ ≤ ⌊2 * X⌋₊ := Nat.floor_mono (by linarith)
  have h1 : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by exact_mod_cast hX)
  have hun : Finset.Icc 1 ⌊2 * X⌋₊ = Finset.Icc 1 ⌊X⌋₊ ∪ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊ := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdj : Disjoint (Finset.Icc 1 ⌊X⌋₊) (Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊) :=
    Finset.disjoint_left.mpr fun n a b => by
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at a b; omega
  rw [hun, Finset.sum_union hdj, add_sub_cancel_left]
private lemma zfr_lower_mono {c₀ L : ℝ} {M : ℕ} {s : ℂ} {σ₀ T : ℝ}
    (hc₀ : 0 < c₀) (hM : 1 ≤ M) (hL : L = Real.log ((M : ℝ) * (T + 4)))
    (hσ₀ : 1 - c₀ / L ≤ σ₀) (hsre : σ₀ ≤ s.re) (hsim : |s.im| ≤ T) :
    (1 - c₀ / Real.log ((M : ℝ) * (|s.im| + 4)) ≤ s.re ∧
      1 - c₀ / Real.log (|s.im| + 4) ≤ s.re) ∧
    (Real.log (|s.im| + 4) ≤ L ∧ Real.log ((M : ℝ) * (|s.im| + 4)) ≤ L) := by
  have him_pos : 0 < |s.im| + 4 := by linarith [abs_nonneg s.im]
  have hlog1 : 0 < Real.log (|s.im| + 4) := Real.log_pos (by linarith [abs_nonneg s.im])
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hM_pos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le zero_lt_one hM1
  have hle1 : Real.log (|s.im| + 4) ≤ Real.log ((M : ℝ) * (|s.im| + 4)) :=
    Real.log_le_log him_pos (le_mul_of_one_le_left him_pos.le hM1)
  have hle2 : Real.log ((M : ℝ) * (|s.im| + 4)) ≤ L := by
    rw [hL]
    exact Real.log_le_log (mul_pos hM_pos him_pos)
      (mul_le_mul_of_nonneg_left (by linarith) hM_pos.le)
  have hd1 : c₀ / L ≤ c₀ / Real.log ((M : ℝ) * (|s.im| + 4)) :=
    div_le_div_of_nonneg_left hc₀.le (hlog1.trans_le hle1) hle2
  have hd2 : c₀ / L ≤ c₀ / Real.log (|s.im| + 4) :=
    div_le_div_of_nonneg_left hc₀.le hlog1 (hle1.trans hle2)
  exact ⟨⟨by linarith, by linarith⟩, ⟨hle1.trans hle2, hle2⟩⟩
private lemma cesaro_shift_pole {c₀ C₀ T L Y A σ₀ ρ : ℝ} {r : ℂ} {a : ℕ → ℂ} {F : ℂ → ℂ}
    (hc₀_pos : 0 < c₀) (hC₀_pos : 0 < C₀) (hσ_half : (1 : ℝ) / 2 ≤ σ₀) (hσ_lt : σ₀ < 1)
    (hT : 2 ≤ T) (hL1 : 1 ≤ L) (hA_nn : 0 ≤ A) (hYe : Real.exp 1 ≤ Y)
    (hsum : LSeriesSummable a ((1 + 1 / Real.log Y : ℝ) : ℂ))
    (hF : ∀ {s : ℂ}, 1 < s.re → LSeries a s = F s)
    (hA : ∀ t : ℝ, ‖F (((1 + 1 / Real.log Y : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ A)
    (hr : r = 0 ∨ (‖r‖ = 1 ∧ σ₀ < ρ ∧ ρ ≤ 1 ∧ (1 / 8) * (c₀ / L) ≤ ρ - σ₀))
    (hdiff : DifferentiableOn ℂ F
      (if r = 0 then Icc σ₀ (1 + 1 / Real.log Y) ×ℂ Icc (-T) T
       else (Icc σ₀ (1 + 1 / Real.log Y) ×ℂ Icc (-T) T) \ {(ρ : ℂ)}))
    (hbd : ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ 2 → |s.im| ≤ T →
      (if r = 0 then ‖F s‖ ≤ (C₀ + 8 / c₀ + 1) * L ^ (3 : ℕ)
       else s ≠ (ρ : ℂ) → ‖F s - r / (s - (ρ : ℂ))‖ ≤ C₀ * L ^ (3 : ℕ))) :
    ‖(∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, a n * ((Y - (n : ℝ) : ℝ) : ℂ)) -
        r * ((Y ^ (ρ + 1) / (ρ * (ρ + 1)) : ℝ) : ℂ)‖ ≤
      2 * ((C₀ + 8 / c₀ + 1) * L ^ (3 : ℕ)) * Y ^ (σ₀ + 1) +
        2 * ((C₀ + 8 / c₀ + 1) * L ^ (3 : ℕ)) * Y ^ 2 / T ^ 2 + 3 * A * Y ^ 2 / T := by
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hlogY1 : 1 ≤ Real.log Y :=
    (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) hYe)
  have hσ2 : 1 + 1 / Real.log Y ≤ 2 := by
    linarith only [div_le_one_of_le₀ hlogY1 (zero_le_one.trans hlogY1)]
  set CB : ℝ := C₀ + 8 / c₀ + 1
  have h8c : 0 < 8 / c₀ := div_pos (by norm_num) hc₀_pos
  have hL3_pos : 0 < L ^ (3 : ℕ) := pow_pos hL_pos 3
  have hC_le : C₀ ≤ CB := by dsimp only [CB]; linarith only [h8c]
  have hCB_split : CB * L ^ (3 : ℕ) = C₀ * L ^ (3 : ℕ) + (8 / c₀) * L ^ (3 : ℕ) + L ^ (3 : ℕ) := by
    dsimp only [CB]; ring
  have hCB_nn : 0 ≤ CB * L ^ (3 : ℕ) := by dsimp only [CB]; positivity
  refine cesaro_contour_shift hYe hσ_half hσ_lt hT hCB_nn hA_nn
    (hr.imp id fun h => ⟨h.2.1, h.2.2.1⟩) hsum (fun _ hs => hF hs) hA
    (by rcases hr with rfl | h <;> [simpa [sdiff_empty] using hdiff.continuousOn;
      (have hr0 : r ≠ 0 := fun e => by simp [e] at h
       simpa [if_neg hr0] using hdiff.continuousOn)])
    (by by_cases hr0 : r = 0
        · simp only [hr0, ↓reduceIte, sdiff_empty] at hdiff ⊢
          exact hdiff.mono fun z hz => ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
        · simp only [if_neg hr0] at hdiff ⊢
          exact hdiff.mono fun z hz => ⟨⟨Ioo_subset_Icc_self hz.1.1, Ioo_subset_Icc_self hz.1.2⟩, hz.2⟩)
    (fun hr0 s hs => by
      have hb := hbd s hs.1.1.1.le (hs.1.1.2.le.trans hσ2) (abs_le.mpr (Ioo_subset_Icc_self hs.1.2))
      rw [if_neg hr0] at hb
      exact (hb hs.2).trans (mul_le_mul_of_nonneg_right hC_le hL3_pos.le))
    (fun t ht => by
      set s : ℂ := (σ₀ : ℂ) + (t : ℂ) * I
      have hb := hbd s (by simp [s]) (by simp [s]; exact hσ_lt.le.trans (by norm_num))
        (by simp [s, abs_le.mpr ht])
      rcases hr with rfl | ⟨hrn, hρ1, _, hgap⟩
      · simpa using hb
      · have hr0 : r ≠ 0 := fun e => by simp [e] at hrn
        rw [if_neg hr0] at hb
        have h1 := hb fun e => hρ1.ne (by simpa [s] using congr_arg Complex.re e)
        have hgap_pos : 0 < (1 / 8) * (c₀ / L) := mul_pos (by norm_num) (div_pos hc₀_pos hL_pos)
        have hge : (1 / 8) * (c₀ / L) ≤ ‖s - (ρ : ℂ)‖ :=
          hgap.trans ((show ρ - σ₀ = |(s - (ρ : ℂ)).re| by
            rw [show (s - (ρ : ℂ)).re = -(ρ - σ₀) by simp [s], abs_neg,
              abs_of_pos (sub_pos.mpr hρ1)]).trans_le (abs_re_le_norm _))
        have h2 : ‖r / (s - (ρ : ℂ))‖ ≤ (8 / c₀) * L ^ (3 : ℕ) := by
          rw [norm_div, hrn, one_div]
          exact ((inv_anti₀ hgap_pos hge).trans_eq (by field_simp [hc₀_pos.ne'])).trans
            (mul_le_mul_of_nonneg_left (le_self_pow₀ hL1 (by norm_num)) h8c.le)
        have htr : ‖F s‖ ≤ ‖F s - r / (s - (ρ : ℂ))‖ + ‖r / (s - (ρ : ℂ))‖ := by
          simpa using norm_add_le (F s - r / (s - (ρ : ℂ))) (r / (s - (ρ : ℂ)))
        linarith only [htr, h1, h2, hCB_split, hL3_pos])
    (fun x hx => by
      have aux : ∀ v : ℝ, |v| = T → ‖F ((x : ℂ) + (v : ℂ) * I)‖ ≤ CB * L ^ (3 : ℕ) := fun v hv => by
        set s : ℂ := (x : ℂ) + (v : ℂ) * I
        have hb := hbd s (by simp [s, hx.1]) (by simp [s]; exact hx.2.trans hσ2) (by simp [s, hv])
        rcases hr with rfl | ⟨hrn, _, _, _⟩
        · simpa using hb
        · have hr0 : r ≠ 0 := fun e => by simp [e] at hrn
          rw [if_neg hr0] at hb
          have h1 := hb fun e => by
            have : v = 0 := by simpa [s] using congr_arg Complex.im e
            rw [this, abs_zero] at hv; linarith only [hv, hT]
          have h2 : ‖r / (s - (ρ : ℂ))‖ ≤ L ^ (3 : ℕ) := by
            rw [norm_div, hrn, one_div]
            exact (inv_le_one_of_one_le₀ ((by norm_num : (1 : ℝ) ≤ 2).trans (hT.trans
              ((show T = |(s - (ρ : ℂ)).im| by simp [s, hv]).trans_le (abs_im_le_norm _))))).trans
              (one_le_pow₀ hL1)
          have htr : ‖F s‖ ≤ ‖F s - r / (s - (ρ : ℂ))‖ + ‖r / (s - (ρ : ℂ))‖ := by
            simpa using norm_add_le (F s - r / (s - (ρ : ℂ))) (r / (s - (ρ : ℂ)))
          linarith only [htr, h1, h2, hCB_split, mul_pos h8c hL3_pos]
      have hT0 : 0 < T := lt_of_lt_of_le zero_lt_two hT
      exact ⟨aux T (abs_of_pos hT0), aux (-T) ((abs_neg T).trans (abs_of_pos hT0))⟩)
private lemma cesaro_zeta_of_zfr {c₀ C₀ T L Y : ℝ} {M : ℕ}
    (hc₀_pos : 0 < c₀) (hc₀_hi : c₀ ≤ 1 / 8) (hC₀_pos : 0 < C₀)
    (hM : 1 ≤ M) (hT : 2 ≤ T) (hL_eq : L = Real.log ((M : ℝ) * (T + 4))) (hL1 : 1 ≤ L)
    (hYe : Real.exp 1 ≤ Y)
    (hzeta : ∀ s : ℂ, 1 - c₀ / Real.log (|s.im| + 4) ≤ s.re → s.re ≤ 2 → s ≠ 1 →
      riemannZeta s ≠ 0 ∧
        ‖-deriv riemannZeta s / riemannZeta s - 1 / (s - 1)‖
          ≤ C₀ * (Real.log (|s.im| + 4)) ^ (3 : ℕ)) :
    |(∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, ArithmeticFunction.vonMangoldt n * (Y - (n : ℝ))) -
        Y ^ 2 / 2| ≤
      2 * ((C₀ + 8 / c₀ + 1) * L ^ (3 : ℕ)) * Y ^ ((1 - c₀ / L) + 1) +
        2 * ((C₀ + 8 / c₀ + 1) * L ^ (3 : ℕ)) * Y ^ 2 / T ^ 2 +
        3 * (Real.log Y + C₀ * (Real.log 4) ^ (3 : ℕ)) * Y ^ 2 / T := by
  have hlogY1 : 1 ≤ Real.log Y :=
    (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) hYe)
  set σ₁ : ℝ := 1 + 1 / Real.log Y
  have hσ₁_gt : 1 < σ₁ := lt_add_of_pos_right 1 (div_pos one_pos (lt_of_lt_of_le zero_lt_one hlogY1))
  have hσ2 : σ₁ ≤ 2 :=   by linarith only [div_le_one_of_le₀ hlogY1 (zero_le_one.trans hlogY1)]
  have hcL : 0 < c₀ / L := div_pos hc₀_pos (lt_of_lt_of_le zero_lt_one hL1)
  have hcL_hi : c₀ / L ≤ 1 / 8 := (div_le_self hc₀_pos.le hL1).trans hc₀_hi
  have hcs := cesaro_shift_pole (r := 1) (ρ := 1)
    (a := fun n => (ArithmeticFunction.vonMangoldt n : ℂ))
    (F := fun s => -deriv riemannZeta s / riemannZeta s) hc₀_pos hC₀_pos
    (by linarith only [hcL_hi]) (sub_lt_self 1 hcL) hT hL1
    (add_nonneg (zero_le_one.trans hlogY1) (mul_nonneg hC₀_pos.le
      (pow_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)) 3))) hYe
    (ArithmeticFunction.LSeriesSummable_vonMangoldt (by exact_mod_cast hσ₁_gt))
    (fun hs => ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs)
    (fun t => by
      rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div (by simp [lt_of_lt_of_le zero_lt_one hlogY1])]
      refine (norm_LSeries_le_zeta_logDeriv hσ₁_gt (fun n => by
        rw [norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]) t).trans ?_
      have hnn0 : 0 ≤ c₀ / Real.log 4 :=
        div_nonneg hc₀_pos.le (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4))
      have hz := (hzeta (σ₁ : ℂ) (by simp; linarith only [hnn0, hσ₁_gt])
        (by simpa using hσ2) (by exact_mod_cast hσ₁_gt.ne')).2
      simp only [ofReal_im, abs_zero, zero_add] at hz
      have hp : ‖(1 : ℂ) / ((σ₁ : ℂ) - 1)‖ = Real.log Y := by
        rw [show (σ₁ : ℂ) - 1 = ((1 / Real.log Y : ℝ) : ℂ) by dsimp only [σ₁]; push_cast; ring,
          one_div, ← ofReal_inv, one_div, inv_inv, norm_real,
          Real.norm_of_nonneg (zero_le_one.trans hlogY1)]
      have htr : ‖-deriv riemannZeta (σ₁ : ℂ) / riemannZeta (σ₁ : ℂ)‖ ≤
          ‖-deriv riemannZeta (σ₁ : ℂ) / riemannZeta (σ₁ : ℂ) - 1 / ((σ₁ : ℂ) - 1)‖ +
            ‖(1 : ℂ) / ((σ₁ : ℂ) - 1)‖ := by
        simpa using norm_add_le (-deriv riemannZeta (σ₁ : ℂ) / riemannZeta (σ₁ : ℂ) -
          1 / ((σ₁ : ℂ) - 1)) (1 / ((σ₁ : ℂ) - 1))
      linarith only [htr, hz, hp])
    (Or.inr ⟨norm_one, sub_lt_self 1 hcL, le_rfl, by linarith only [hcL]⟩)
    (by rw [if_neg one_ne_zero]; exact differentiableOn_neg_logDeriv_zeta fun s hs hne =>
          (hzeta s (zfr_lower_mono hc₀_pos hM hL_eq le_rfl hs.1.1 (abs_le.mpr hs.2)).1.2
            (hs.1.2.trans hσ2) hne).1)
    (fun s h1 h2 h3 => by
      rw [if_neg one_ne_zero]; intro hne
      have hz := zfr_lower_mono hc₀_pos hM hL_eq le_rfl h1 h3
      exact (hzeta s hz.1.2 h2 hne).2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (Real.log_nonneg (by linarith only [abs_nonneg s.im])) hz.2.1 3) hC₀_pos.le))
  have hrp : Y ^ ((1 : ℝ) + 1) / ((1 : ℝ) * ((1 : ℝ) + 1)) = Y ^ 2 / 2 := by
    rw [show (1 : ℝ) + 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  rw [one_mul, hrp, show (∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
      (ArithmeticFunction.vonMangoldt n : ℂ) * ((Y - (n : ℝ) : ℝ) : ℂ)) - ((Y ^ 2 / 2 : ℝ) : ℂ) =
    (((∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, ArithmeticFunction.vonMangoldt n * (Y - (n : ℝ))) -
      Y ^ 2 / 2 : ℝ) : ℂ) by push_cast; rfl, norm_real, Real.norm_eq_abs] at hcs
  exact hcs
private lemma cesaro_clean_of_zfr {c₀ C₀ T L Y A : ℝ} {M d : ℕ} [NeZero d]
    {χ : DirichletCharacter ℂ d} (hχne : χ ≠ 1)
    (hc₀_pos : 0 < c₀) (hc₀_hi : c₀ ≤ 1 / 8) (hC₀_pos : 0 < C₀) (hA_nn : 0 ≤ A)
    (hM : 1 ≤ M) (hT : 2 ≤ T) (hL_eq : L = Real.log ((M : ℝ) * (T + 4))) (hL1 : 1 ≤ L)
    (hYe : Real.exp 1 ≤ Y) (hclean : CleanLogDeriv c₀ C₀ M χ)
    (hA : ∀ t : ℝ,
      ‖LSeries (fun n => (χ n : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ))
        (((1 + 1 / Real.log Y : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ A) :
    ‖∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
        ((χ n : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ)) * ((Y - (n : ℝ) : ℝ) : ℂ)‖ ≤
      2 * ((C₀ + 8 / c₀ + 1) * L ^ (3 : ℕ)) * Y ^ ((1 - c₀ / L) + 1) +
        2 * ((C₀ + 8 / c₀ + 1) * L ^ (3 : ℕ)) * Y ^ 2 / T ^ 2 + 3 * A * Y ^ 2 / T := by
  have hlogY1 : 1 ≤ Real.log Y :=
    (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) hYe)
  have hσ₁_gt : 1 < 1 + 1 / Real.log Y :=
    lt_add_of_pos_right 1 (div_pos one_pos (lt_of_lt_of_le zero_lt_one hlogY1))
  have hσ2 : 1 + 1 / Real.log Y ≤ 2 :=
      by linarith only [div_le_one_of_le₀ hlogY1 (zero_le_one.trans hlogY1)]
  have hcL : 0 < c₀ / L := div_pos hc₀_pos (lt_of_lt_of_le zero_lt_one hL1)
  have hcL_hi : c₀ / L ≤ 1 / 8 := (div_le_self hc₀_pos.le hL1).trans hc₀_hi
  simpa using cesaro_shift_pole (r := 0) (ρ := 1) hc₀_pos hC₀_pos (by linarith only [hcL_hi])
    (sub_lt_self 1 hcL) hT hL1 hA_nn hYe
    (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ (by exact_mod_cast hσ₁_gt))
    (fun hs => LSeries_twist_eq_LFunction_logDeriv χ hs)
    (fun t => by rw [← LSeries_twist_eq_LFunction_logDeriv χ (by simp [lt_of_lt_of_le zero_lt_one hlogY1])]; exact hA t)
    (Or.inl rfl)
    (by rw [if_pos rfl]; exact differentiableOn_neg_logDeriv_LFunction hχne fun s hs =>
          (hclean s (zfr_lower_mono hc₀_pos hM hL_eq le_rfl hs.1.1 (abs_le.mpr hs.2)).1.1
            (hs.1.2.trans hσ2)).1)
    (fun s h1 h2 h3 => by
      rw [if_pos rfl]; have hz := zfr_lower_mono hc₀_pos hM hL_eq le_rfl h1 h3
      have h8c : 0 < 8 / c₀ := div_pos (by norm_num) hc₀_pos
      exact ((hclean s hz.1.1 h2).2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hM)
          (by linarith only [abs_nonneg s.im]))) hz.2.2 3) hC₀_pos.le)).trans
        (mul_le_mul_of_nonneg_right (by linarith only [h8c])
          (pow_nonneg (zero_le_one.trans hL1) 3)))
private lemma cesaro_exc_of_zfr {c₀ C₀ T L Y A β₁ ε : ℝ} {M d₁ : ℕ} [NeZero d₁]
    {χ₁ : DirichletCharacter ℂ d₁} (hχ₁_ne : χ₁ ≠ 1)
    (hc₀_pos : 0 < c₀) (hc₀_hi : c₀ ≤ 1 / 8) (hC₀_pos : 0 < C₀) (hA_nn : 0 ≤ A)
    (hM : 1 ≤ M) (hT : 2 ≤ T) (hL_eq : L = Real.log ((M : ℝ) * (T + 4))) (hL1 : 1 ≤ L)
    (hYe : Real.exp 1 ≤ Y) (hβ_lo : (3 : ℝ) / 4 < β₁) (hβ_hi : β₁ < 1)
    (hχ₁_ld : ∀ s : ℂ, 1 - c₀ / Real.log ((M : ℝ) * (|s.im| + 4)) ≤ s.re → s.re ≤ 2 →
      s ≠ (β₁ : ℂ) → DirichletCharacter.LFunction χ₁ s ≠ 0 ∧
        ‖-deriv (DirichletCharacter.LFunction χ₁) s /
            DirichletCharacter.LFunction χ₁ s + 1 / (s - (β₁ : ℂ))‖
          ≤ C₀ * (Real.log ((M : ℝ) * (|s.im| + 4))) ^ (3 : ℕ))
    (hA : ∀ t : ℝ,
      ‖LSeries (fun n => (χ₁ n : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ))
        (((1 + 1 / Real.log Y : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ A)
    (herr : ∀ σ₀ : ℝ, 1 - c₀ / L ≤ σ₀ → σ₀ ≤ 1 - (3 / 4) * c₀ / L →
      2 * ((C₀ + 8 / c₀ + 1) * L ^ (3 : ℕ)) * Y ^ (σ₀ + 1) +
        2 * ((C₀ + 8 / c₀ + 1) * L ^ (3 : ℕ)) * Y ^ 2 / T ^ 2 +
        3 * A * Y ^ 2 / T ≤ (3 / 4) * (ε * Y ^ 2))
    (hε_pos : 0 < ε) :
    ‖(∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
        ((χ₁ n : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ)) * ((Y - (n : ℝ) : ℝ) : ℂ)) -
      ((-(Y ^ (β₁ + 1)) / (β₁ * (β₁ + 1)) : ℝ) : ℂ)‖ ≤ ε * Y ^ 2 := by
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hY1 : 1 ≤ Y := (Real.one_le_exp zero_le_one).trans hYe
  have hYpos : 0 < Y := lt_of_lt_of_le zero_lt_one hY1
  have hlogY1 : 1 ≤ Real.log Y :=
    (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) hYe)
  have hσ₁_gt : 1 < 1 + 1 / Real.log Y :=
    lt_add_of_pos_right 1 (div_pos one_pos (lt_of_lt_of_le zero_lt_one hlogY1))
  have hσ2 : 1 + 1 / Real.log Y ≤ 2 :=
      by linarith only [div_le_one_of_le₀ hlogY1 (zero_le_one.trans hlogY1)]
  have hcL : 0 < c₀ / L := div_pos hc₀_pos hL_pos
  have hσ_half : (1 : ℝ) / 2 ≤ 1 - c₀ / L := by
    linarith only [(div_le_self hc₀_pos.le hL1).trans hc₀_hi]
  have hbdF₁ : ∀ s : ℂ, 1 - c₀ / L ≤ s.re → s.re ≤ 2 → |s.im| ≤ T → s ≠ (β₁ : ℂ) →
      ‖-deriv (DirichletCharacter.LFunction χ₁) s / DirichletCharacter.LFunction χ₁ s +
        1 / (s - (β₁ : ℂ))‖ ≤ C₀ * L ^ (3 : ℕ) := fun s h1 h2 h3 hne => by
    have hz := zfr_lower_mono hc₀_pos hM hL_eq le_rfl h1 h3
    exact (hχ₁_ld s hz.1.1 h2 hne).2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hM)
        (by linarith only [abs_nonneg s.im]))) hz.2.2 3) hC₀_pos.le)
  have hσ_lo : 1 - c₀ / L ≤ 1 - (3 / 4) * c₀ / L := by
    rw [show (3 / 4) * c₀ / L = (3 / 4) * (c₀ / L) by ring]; linarith only [hcL]
  by_cases hβ_case : 1 - (7 / 8) * c₀ / L ≤ β₁
  · have hgap : (1 / 8) * (c₀ / L) ≤ β₁ - (1 - c₀ / L) := by
      rw [show (7 / 8) * c₀ / L = (7 / 8) * (c₀ / L) by ring] at hβ_case
      linarith only [hβ_case]
    have hcs := (cesaro_shift_pole (r := -1) (ρ := β₁) hc₀_pos hC₀_pos hσ_half (sub_lt_self 1 hcL)
      hT hL1 hA_nn hYe
      (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ₁ (by exact_mod_cast hσ₁_gt))
      (fun hs => LSeries_twist_eq_LFunction_logDeriv χ₁ hs)
      (fun t => by rw [← LSeries_twist_eq_LFunction_logDeriv χ₁ (by simp [lt_of_lt_of_le zero_lt_one hlogY1])]; exact hA t)
      (Or.inr ⟨by simp, by linarith only [hgap, hcL], hβ_hi.le, hgap⟩)
      (by rw [if_neg (by norm_num)]; exact differentiableOn_neg_logDeriv_LFunction hχ₁_ne
            fun s hs => (hχ₁_ld s (zfr_lower_mono hc₀_pos hM hL_eq le_rfl hs.1.1.1
              (abs_le.mpr hs.1.2)).1.1 (hs.1.1.2.trans hσ2) hs.2).1)
      (fun s h1 h2 h3 => by
        rw [if_neg (by norm_num)]; intro hne
        simpa [sub_eq_add_neg, neg_div] using hbdF₁ s h1 h2 h3 hne)).trans (herr _ le_rfl hσ_lo)
    rw [show (-1 : ℂ) * ((Y ^ (β₁ + 1) / (β₁ * (β₁ + 1)) : ℝ) : ℂ) =
      ((-(Y ^ (β₁ + 1)) / (β₁ * (β₁ + 1)) : ℝ) : ℂ) by push_cast; ring] at hcs
    exact hcs.trans (by linarith only [mul_pos hε_pos (sq_pos_of_pos hYpos)])
  · set σ₀ : ℝ := 1 - (3 / 4) * c₀ / L
    have hgap : ∀ s : ℂ, σ₀ ≤ s.re → (1 / 8) * (c₀ / L) ≤ s.re - β₁ := fun s hs => by
      have hb := lt_of_not_ge hβ_case
      rw [show (7 / 8) * c₀ / L = (7 / 8) * (c₀ / L) by ring] at hb
      have hs' : 1 - (3 / 4) * (c₀ / L) ≤ s.re := by
        simpa [σ₀, mul_div_assoc] using hs
      linarith only [hb, hs']
    have hgap_pos : 0 < (1 / 8) * (c₀ / L) := mul_pos (by norm_num) hcL
    have hne_all : ∀ s : ℂ, σ₀ ≤ s.re → s ≠ (β₁ : ℂ) := fun s hs e =>
      not_lt_of_ge (hgap s hs) (by rw [e, ofReal_re, sub_self]; exact hgap_pos)
    have hcs := (cesaro_shift_pole (r := 0) (ρ := 1) hc₀_pos hC₀_pos (hσ_half.trans hσ_lo)
      (sub_lt_self 1 (by positivity)) hT hL1 hA_nn hYe
      (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ₁ (by exact_mod_cast hσ₁_gt))
      (fun hs => LSeries_twist_eq_LFunction_logDeriv χ₁ hs)
      (fun t => by rw [← LSeries_twist_eq_LFunction_logDeriv χ₁ (by simp [lt_of_lt_of_le zero_lt_one hlogY1])]; exact hA t)
      (Or.inl rfl)
      (by rw [if_pos rfl]; exact differentiableOn_neg_logDeriv_LFunction hχ₁_ne fun s hs =>
            (hχ₁_ld s (zfr_lower_mono hc₀_pos hM hL_eq hσ_lo hs.1.1 (abs_le.mpr hs.2)).1.1
              (hs.1.2.trans hσ2) (hne_all s hs.1.1)).1)
      (fun s h1 h2 h3 => by
        rw [if_pos rfl]
        have h1' := hbdF₁ s (hσ_lo.trans h1) h2 h3 (hne_all s h1)
        have hge : (1 / 8) * (c₀ / L) ≤ ‖s - (β₁ : ℂ)‖ :=
          (hgap s h1).trans ((by simp [le_abs_self] : s.re - β₁ ≤ |(s - (β₁ : ℂ)).re|).trans
            (abs_re_le_norm _))
        have h8c : 0 < 8 / c₀ := div_pos (by norm_num) hc₀_pos
        have h2' : ‖(1 : ℂ) / (s - (β₁ : ℂ))‖ ≤ (8 / c₀) * L ^ (3 : ℕ) := by
          rw [one_div, norm_inv]
          exact ((inv_anti₀ hgap_pos hge).trans_eq (by field_simp [hc₀_pos.ne'])).trans
            (mul_le_mul_of_nonneg_left (le_self_pow₀ hL1 (by norm_num)) h8c.le)
        have htr := norm_sub_le (-deriv (DirichletCharacter.LFunction χ₁) s /
          DirichletCharacter.LFunction χ₁ s + 1 / (s - (β₁ : ℂ))) (1 / (s - (β₁ : ℂ)))
        rw [add_sub_cancel_right] at htr
        have hL3 : 0 < L ^ (3 : ℕ) := pow_pos hL_pos 3
        calc _ ≤ C₀ * L ^ (3 : ℕ) + (8 / c₀) * L ^ (3 : ℕ) := htr.trans (add_le_add h1' h2')
          _ ≤ (C₀ + 8 / c₀ + 1) * L ^ (3 : ℕ) := by rw [add_mul, add_mul]; linarith only [hL3]))
    simp only [zero_mul, sub_zero] at hcs
    have hsh := herr σ₀ hσ_lo le_rfl
    have hβσ : β₁ ≤ σ₀ := by have := hgap (σ₀ : ℂ) (by simp); simp at this; linarith only [this, hgap_pos]
    have hden : (1 : ℝ) ≤ β₁ * (β₁ + 1) :=
      (by norm_num : (1 : ℝ) ≤ (3 / 4) * (7 / 4)).trans
        (mul_le_mul hβ_lo.le (by linarith only [hβ_lo]) (by norm_num) (by linarith only [hβ_lo]))
    have hm1 : ‖((-(Y ^ (β₁ + 1)) / (β₁ * (β₁ + 1)) : ℝ) : ℂ)‖ ≤ Y ^ (σ₀ + 1) := by
      rw [norm_real, Real.norm_eq_abs, neg_div, abs_neg,
        abs_of_nonneg (div_nonneg (Real.rpow_nonneg hYpos.le _) (zero_le_one.trans hden))]
      exact (div_le_self (Real.rpow_nonneg hYpos.le _) hden).trans
        (Real.rpow_le_rpow_of_exponent_le hY1 (by linarith only [hβσ]))
    have hCB_ge : (3 : ℝ) ≤ 2 * ((C₀ + 8 / c₀ + 1) * L ^ (3 : ℕ)) := by
      have h8 : (8 : ℝ) ≤ 8 / c₀ := by rw [le_div_iff₀ hc₀_pos]; linarith only [hc₀_hi]
      exact (by norm_num : (3 : ℝ) ≤ 2 * (9 * 1)).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul (by linarith only [hC₀_pos, h8]) (one_le_pow₀ hL1) zero_le_one
          (by linarith only [hC₀_pos, h8])) zero_le_two)
    have h3Y : 3 * Y ^ (σ₀ + 1) ≤ (3 / 4) * (ε * Y ^ 2) :=
      (mul_le_mul_of_nonneg_right hCB_ge (Real.rpow_nonneg hYpos.le _)).trans
        (by linarith only [hsh, div_nonneg (mul_nonneg (zero_le_three.trans hCB_ge) (sq_nonneg Y))
              (sq_nonneg T), div_nonneg (mul_nonneg (mul_nonneg zero_le_three hA_nn) (sq_nonneg Y))
              (zero_le_two.trans hT)])
    have hcsh := hcs.trans hsh
    exact ((norm_sub_le _ _).trans (add_le_add hcsh
      (by linarith only [hm1, h3Y] : _ ≤ (1 / 4) * (ε * Y ^ 2)))).trans_eq (by ring)
private lemma shift_err_le_three_quarters {c₀ C₀ X u L Y σ₀ : ℝ}
    (hc₀_pos : 0 < c₀) (hc₀_hi : c₀ ≤ 1 / 8) (hC₀_pos : 0 < C₀)
    (hX16 : 16 ≤ X) (hu10 : 10 ≤ u) (hu_sq : u ^ 2 = Real.log X)
    (hL_pos : 0 < L) (hL_le : L ≤ 2 * u)
    (hB1 : 64 * (C₀ + 8 / c₀ + 1) * u ^ (3 : ℕ) * Real.exp (-(c₀ / 12) * u) ≤ 1)
    (hB2 : 64 * (C₀ + 8 / c₀ + 1) * u ^ (3 : ℕ) * Real.exp (-1 * u) ≤ 1)
    (hAe : 12 * (2 + C₀ * (Real.log 4) ^ (3 : ℕ)) * u ^ (2 : ℕ) * Real.exp (-(1 / 2) * u) ≤ 1)
    (hYlo : (1 / 2) * X ≤ Y) (hYhi : Y ≤ 3 * X) (hσhi : σ₀ ≤ 1 - (3 / 4) * c₀ / L) :
    2 * ((C₀ + 8 / c₀ + 1) * L ^ (3 : ℕ)) * Y ^ (σ₀ + 1) +
      2 * ((C₀ + 8 / c₀ + 1) * L ^ (3 : ℕ)) * Y ^ 2 / (Real.exp u) ^ 2 +
      3 * (Real.log Y + C₀ * (Real.log 4) ^ (3 : ℕ)) * Y ^ 2 / Real.exp u ≤
    (3 / 4) * (Real.exp (-(c₀ / 4) * u) * Y ^ 2) := by
  set CB : ℝ := C₀ + 8 / c₀ + 1; set ε : ℝ := Real.exp (-(c₀ / 4) * u)
  have hCBp : 0 < CB := add_pos (add_pos hC₀_pos (div_pos (by norm_num) hc₀_pos)) one_pos
  have hXp : 0 < X := by linarith only [hX16]
  have hup : 0 < u := by linarith only [hu10]
  have hYp : 0 < Y := by linarith only [hYlo, hXp]
  have hlY_lo : (8 / 9) * u ^ 2 ≤ Real.log Y := by
    have h1 := (Real.log_div hXp.ne' two_ne_zero).symm.trans_le
      (Real.log_le_log (by linarith only [hXp]) (by linarith only [hYlo] : X / 2 ≤ Y))
    have h2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos zero_lt_two).trans_eq (by norm_num)
    rw [← hu_sq] at h1; nlinarith only [h1, h2, hu10]
  have hlY_hi : Real.log Y ≤ 2 * u ^ 2 := by
    rw [hu_sq]; exact (Real.log_le_log hYp (by nlinarith only [hYhi, hX16] : Y ≤ X ^ 2)).trans_eq
      (by rw [Real.log_pow]; norm_num)
  have h1s : (3 / 4) * c₀ / (2 * u) ≤ 1 - σ₀ := by
    linarith only [hσhi, div_le_div_of_nonneg_left
      (mul_nonneg (by norm_num) hc₀_pos.le : 0 ≤ (3 / 4) * c₀) hL_pos hL_le]
  have hYp1 : Y ^ (σ₀ + 1) ≤ Y ^ 2 * (Real.exp (-(c₀ / 12) * u) * ε) := by
    have he := (show (c₀ / 3) * u = ((3 / 4) * c₀ / (2 * u)) * ((8 / 9) * u ^ 2) by
      field_simp [hup.ne']; ring).trans_le
      (mul_le_mul h1s hlY_lo (by positivity) (le_trans (by positivity) h1s))
    rw [← Real.exp_add, show -(c₀ / 12) * u + -(c₀ / 4) * u = -(c₀ / 3) * u by ring,
      show Y ^ (σ₀ + 1) = Y ^ 2 * Real.exp (-(1 - σ₀) * Real.log Y) by
        rw [← Real.rpow_two, Real.rpow_def_of_pos hYp, Real.rpow_def_of_pos hYp, ← Real.exp_add]
        congr 1; ring]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [he])) (sq_nonneg Y)
  have hCBL : 2 * (CB * L ^ 3) ≤ 16 * CB * u ^ 3 := by
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL_pos.le hL_le 3) hCBp.le
    linarith only [this]
  have ht1 : 2 * (CB * L ^ 3) * Y ^ (σ₀ + 1) ≤ (1 / 4) * (ε * Y ^ 2) :=
    ((mul_le_mul hCBL hYp1 (Real.rpow_nonneg hYp.le _) (by positivity)).trans_eq
      (by ring : _ = (64 * CB * u ^ 3 * Real.exp (-(c₀ / 12) * u)) * ((1 / 4) * (ε * Y ^ 2)))).trans
      (mul_le_of_le_one_left (by positivity) hB1)
  have ht2 : 2 * (CB * L ^ 3) * Y ^ 2 / (Real.exp u) ^ 2 ≤ (1 / 4) * (ε * Y ^ 2) := by
    rw [div_eq_mul_inv, sq (Real.exp u), mul_inv, ← Real.exp_neg, mul_assoc (2 * _)]
    exact ((mul_le_mul_of_nonneg_right hCBL (by positivity)).trans_eq
      (by ring : _ = (1 / 4) * ((64 * CB * u ^ 3 * Real.exp (-1 * u)) * Real.exp (-u)) * Y ^ 2)).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul hB2
        (Real.exp_le_exp.mpr (by nlinarith only [hc₀_hi, hup] : -u ≤ -(c₀ / 4) * u))
        (Real.exp_nonneg _) zero_le_one) (by norm_num : (0 : ℝ) ≤ 1 / 4))
        (sq_nonneg Y)).trans_eq (by ring))
  have ht3 : 3 * (Real.log Y + C₀ * (Real.log 4) ^ 3) * Y ^ 2 / Real.exp u ≤
      (1 / 4) * (ε * Y ^ 2) := by
    have hA : Real.log Y + C₀ * (Real.log 4) ^ 3 ≤ (2 + C₀ * (Real.log 4) ^ 3) * u ^ 2 := by
      have := le_mul_of_one_le_right (mul_nonneg hC₀_pos.le
        (pow_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)) 3))
        (one_le_pow₀ (show (1 : ℝ) ≤ u by linarith only [hu10]) (n := 2))
      linarith only [hlY_hi, this]
    rw [div_eq_mul_inv, ← Real.exp_neg, show -u = -(1 / 2) * u + -(1 / 2) * u by ring, Real.exp_add]
    exact ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA
      zero_le_three) (sq_nonneg Y)) (by positivity)).trans_eq (by ring : _ =
        (1 / 4) * ((12 * (2 + C₀ * (Real.log 4) ^ 3) * u ^ 2 * Real.exp (-(1 / 2) * u)) *
          Real.exp (-(1 / 2) * u)) * Y ^ 2)).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul hAe
        (Real.exp_le_exp.mpr (by nlinarith only [hc₀_hi, hup] : -(1 / 2) * u ≤ -(c₀ / 4) * u))
        (Real.exp_nonneg _) zero_le_one) (by norm_num : (0 : ℝ) ≤ 1 / 4))
        (sq_nonneg Y)).trans_eq (by ring))
  linarith only [ht1, ht2, ht3]
private lemma dyadic_twist_of_cesaro {X ε : ℝ} {d : ℕ} (χ : DirichletCharacter ℂ d)
    (g m : ℝ → ℂ) (hX16 : 16 ≤ X) (hε_pos : 0 < ε) (hε_hi : ε ≤ 1 / 16) (hη_hi : Real.sqrt ε ≤ 1 / 8)
    (hshort : ∀ Y : ℝ, Y = X ∨ Y = 2 * X →
      ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊Y + Real.sqrt ε * Y⌋₊, ArithmeticFunction.vonMangoldt n ≤
        13 * Real.sqrt ε * Y)
    (hces : ∀ Y : ℝ, (1 / 2) * X ≤ Y → Y ≤ 3 * X →
      ‖(∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
          ((χ n : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ)) * ((Y - (n : ℝ) : ℝ) : ℂ)) -
        g Y‖ ≤ ε * Y ^ 2)
    (hgd : ∀ Y : ℝ, 1 ≤ Y →
      ‖(g (Y + Real.sqrt ε * Y) - g Y) / ((Real.sqrt ε * Y : ℝ) : ℂ) - m Y‖ ≤ Real.sqrt ε * Y) :
    ‖(∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ n) -
        (m (2 * X) - m X)‖ ≤ 54 * Real.sqrt ε * X := by
  let a : ℕ → ℂ := fun n => (χ n : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ)
  have hη : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg ε
  have hψ : ∀ Y : ℝ, Y = X ∨ Y = 2 * X →
      ‖(∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, a n) - m Y‖ ≤ 18 * Real.sqrt ε * Y := fun Y hY => by
    have hY1 : 1 ≤ Y := by rcases hY with rfl | rfl <;> linarith only [hX16]
    have h0 := mul_nonneg hη (zero_le_one.trans hY1)
    have h8 := mul_le_mul_of_nonneg_right hη_hi (zero_le_one.trans hY1)
    exact unsmooth_twisted hY1 hε_pos hε_hi
      (fun n => by rw [norm_mul, norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
                   exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one n))
      (hshort Y hY)
      (hces Y (by rcases hY with rfl | rfl <;> linarith only [hX16])
        (by rcases hY with rfl | rfl <;> linarith only [hX16]))
      (hces (Y + Real.sqrt ε * Y) (by rcases hY with rfl | rfl <;> linarith only [hX16, h0])
        (by rcases hY with rfl | rfl <;> linarith only [hX16, h8])) (hgd Y hY1)
  rw [Finset.sum_congr rfl fun n _ => mul_comm (ArithmeticFunction.vonMangoldt n : ℂ) (χ n),
    dyadic_sub_Icc a (by linarith only [hX16]),
    show (∑ n ∈ Finset.Icc 1 ⌊2 * X⌋₊, a n) - (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, a n) - (m (2 * X) - m X) =
      ((∑ n ∈ Finset.Icc 1 ⌊2 * X⌋₊, a n) - m (2 * X)) -
        ((∑ n ∈ Finset.Icc 1 ⌊X⌋₊, a n) - m X) by ring]
  exact ((norm_sub_le _ _).trans (add_le_add (hψ (2 * X) (Or.inr rfl)) (hψ X (Or.inl rfl)))).trans_eq
    (by ring)
private def LandauPageThetaAP : Prop :=
  ∀ D₀ : ℕ, ∃ α X₂ : ℝ, 0 < α ∧ α ≤ 1 ∧ 16 ≤ X₂ ∧ ∀ X : ℝ, X₂ ≤ X →
    ∃ d₁ : ℕ, (d₁ = 0 ∨ D₀ < d₁) ∧
    ∃ f₁ : ℕ → ℝ, (∀ a : ℕ, |f₁ a| ≤ X) ∧
      (∀ a b : ℕ, a ≡ b [MOD d₁] → f₁ a = f₁ b) ∧
      ∀ q : ℕ, 1 ≤ q → q ≤ ⌊Real.exp (α * Real.sqrt (Real.log X))⌋₊ →
      ∀ a : ℕ, Nat.Coprime a q →
        |thetaDyadicAP X q a -
            (X - if d₁ ≠ 0 ∧ d₁ ∣ q then f₁ a else 0) / (Nat.totient q : ℝ)| ≤
          (X / (Nat.totient q : ℝ)) * Real.exp (-α * Real.sqrt (Real.log X))
private lemma dyadic_psi_from_landau_page_exp (hLP : LandauPageLogDeriv) (D₀ : ℕ) :
    ∃ α X₂ : ℝ, 0 < α ∧ α ≤ 1 / 256 ∧ 16 ≤ X₂ ∧ ∀ X : ℝ, X₂ ≤ X →
      (|(∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊, ArithmeticFunction.vonMangoldt n) - X| ≤
        X * Real.exp (-3 * α * Real.sqrt (Real.log X))) ∧
      ((∀ (d : ℕ) [NeZero d],
          d ∈ Finset.Icc 2 ⌊Real.exp (α * Real.sqrt (Real.log X))⌋₊ →
          ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
            ‖∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊,
              (ArithmeticFunction.vonMangoldt n : ℂ) * χ n‖ ≤
              X * Real.exp (-3 * α * Real.sqrt (Real.log X)))
        ∨
        (∃ (d₁ : ℕ) (_ : NeZero d₁),
          d₁ ∈ Finset.Icc (max D₀ 1 + 1)
            ⌊Real.exp (α * Real.sqrt (Real.log X))⌋₊ ∧
          ∃ χ₁ : DirichletCharacter ℂ d₁, ∃ E₁ : ℝ,
            χ₁.IsPrimitive ∧ χ₁ ^ 2 = 1 ∧ 0 ≤ E₁ ∧ E₁ ≤ X ∧
            ‖(∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊,
                (ArithmeticFunction.vonMangoldt n : ℂ) * χ₁ n) + (E₁ : ℂ)‖ ≤
              X * Real.exp (-3 * α * Real.sqrt (Real.log X)) ∧
            (∀ (d : ℕ) [NeZero d],
              d ∈ Finset.Icc 2 ⌊Real.exp (α * Real.sqrt (Real.log X))⌋₊ →
              ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
              (¬ ∃ h : d = d₁, h ▸ χ = χ₁) →
              ‖∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊,
                (ArithmeticFunction.vonMangoldt n : ℂ) * χ n‖ ≤
                X * Real.exp (-3 * α * Real.sqrt (Real.log X))))) := by
  obtain ⟨c₀, C₀, hc₀_pos, hc₀_hi, hC₀_pos, hzeta, hdir⟩ := hLP
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := exists_small_conductor_zero_free (max D₀ 1)
  set c₁ : ℝ := c₀ / 4
  have hc₁_pos : 0 < c₁ := by positivity
  set α : ℝ := c₀ / 32
  have hα_pos : 0 < α := by positivity
  have hα_hi : α ≤ 1 / 256 := by dsimp only [α]; linarith
  set CB : ℝ := C₀ + 8 / c₀ + 1
  have hCB_pos : 0 < CB := by positivity
  set CA : ℝ := 2 + C₀ * (Real.log 4) ^ (3 : ℕ)
  have hCA_pos : 0 < CA := by positivity
  obtain ⟨U₂, _, hB_err1⟩ := eventually_pow_mul_exp_neg_le 3
    (α := c₀ / 12) (K := 64 * CB) (by positivity) (by positivity)
  obtain ⟨U₃, _, hB_err2⟩ := eventually_pow_mul_exp_neg_le 3
    (α := 1) (K := 64 * CB) one_pos (by positivity)
  obtain ⟨U₄, _, hA_err⟩ := eventually_pow_mul_exp_neg_le 2
    (α := 1 / 2) (K := 12 * CA) (by norm_num) (by positivity)
  obtain ⟨U₀, hU₀_10, hU₂, hU₃, hU₄, hUδ, hU54, hUc₀⟩ : ∃ U₀ : ℝ,
      10 ≤ U₀ ∧ U₂ ≤ U₀ ∧ U₃ ≤ U₀ ∧ U₄ ≤ U₀ ∧ (3 * c₀ / δ₀ + 1) / α ≤ U₀ ∧
        Real.log 54 / α ≤ U₀ ∧ 12 / c₀ * Real.log 16 ≤ U₀ :=
    ⟨max (max (max 10 U₂) (max U₃ U₄))
      (max ((3 * c₀ / δ₀ + 1) / α) (max (Real.log 54 / α) (12 / c₀ * Real.log 16))),
      (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)),
      (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)),
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)),
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)),
      (le_max_left _ _).trans (le_max_right _ _),
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  refine ⟨α, max 16 (Real.exp (U₀ ^ 2)), hα_pos, hα_hi, le_max_left _ _, fun X hX => ?_⟩
  have hX16 : 16 ≤ X := (le_max_left _ _).trans hX
  have hXpos : 0 < X := by linarith only [hX16]
  have hlogX_ge : U₀ ^ 2 ≤ Real.log X :=
    (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hX))
  have hlogX_pos : 0 < Real.log X := lt_of_lt_of_le (by nlinarith only [hU₀_10]) hlogX_ge
  set u : ℝ := Real.sqrt (Real.log X)
  have hu_ge : U₀ ≤ u :=
    (Real.sqrt_sq (by linarith only [hU₀_10])).symm.trans_le (Real.sqrt_le_sqrt hlogX_ge)
  have hu10 : 10 ≤ u := hU₀_10.trans hu_ge
  have hu_pos : 0 < u := by linarith only [hu10]
  have hu_sq : u ^ 2 = Real.log X := Real.sq_sqrt hlogX_pos.le
  have huU₂ : U₂ ≤ u := hU₂.trans hu_ge
  have huU₃ : U₃ ≤ u := hU₃.trans hu_ge
  have huU₄ : U₄ ≤ u := hU₄.trans hu_ge
  have huc₀ : 12 / c₀ * Real.log 16 ≤ u := hUc₀.trans hu_ge
  have hαu_54 : Real.log 54 ≤ α * u := by
    linarith only [(div_le_iff₀ hα_pos).mp (hU54.trans hu_ge)]
  have hαu_δ : 3 * c₀ / δ₀ + 1 ≤ α * u := by
    linarith only [(div_le_iff₀ hα_pos).mp (hUδ.trans hu_ge)]
  set M : ℕ := ⌊Real.exp (α * u)⌋₊
  have hM4 : 4 ≤ M := Nat.le_floor ((by norm_num : (4 : ℝ) ≤ 54).trans
    ((Real.exp_log (by norm_num : (0 : ℝ) < 54)).symm.trans_le (Real.exp_le_exp.mpr hαu_54)))
  have hM1 : 1 ≤ M := by omega
  have hM_le : (M : ℝ) ≤ Real.exp ((1 / 2) * u) :=
    (Nat.floor_le (Real.exp_nonneg _)).trans (Real.exp_le_exp.mpr (by nlinarith))
  set T : ℝ := Real.exp u
  have hT_ge : 2 ≤ T := (show (2 : ℝ) ≤ u + 1 by linarith).trans (Real.add_one_le_exp u)
  have hTp4_le : T + 4 ≤ Real.exp ((3 / 2) * u) := by
    have h4 : (4 : ℝ) ≤ Real.exp u :=
      (show (4 : ℝ) ≤ u + 1 by linarith).trans (Real.add_one_le_exp u)
    have h2e : (2 : ℝ) ≤ Real.exp ((1 / 2) * u) :=
      (show (2 : ℝ) ≤ (1 / 2) * u + 1 by linarith).trans (Real.add_one_le_exp _)
    calc T + 4 ≤ 2 * Real.exp u := by dsimp only [T]; linarith
      _ ≤ Real.exp ((1 / 2) * u) * Real.exp u := mul_le_mul_of_nonneg_right h2e (Real.exp_nonneg _)
      _ = Real.exp ((3 / 2) * u) := by rw [← Real.exp_add]; ring_nf
  set L : ℝ := Real.log ((M : ℝ) * (T + 4))
  have hL_ge : u ≤ L := by
    calc u = Real.log (Real.exp u) := (Real.log_exp u).symm
      _ ≤ Real.log ((M : ℝ) * (T + 4)) := by
          refine Real.log_le_log (Real.exp_pos u) ?_
          have hM1r : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
          dsimp only [T]; nlinarith [Real.exp_pos u]
  have hL_pos : 0 < L := lt_of_lt_of_le hu_pos hL_ge
  have hL1 : 1 ≤ L := by linarith
  have hL_le : L ≤ 2 * u := by
    calc Real.log ((M : ℝ) * (T + 4))
        ≤ Real.log (Real.exp ((1 / 2) * u) * Real.exp ((3 / 2) * u)) :=
          Real.log_le_log (by positivity)
            (mul_le_mul hM_le hTp4_le (by positivity) (Real.exp_nonneg _))
      _ = 2 * u := by rw [← Real.exp_add, Real.log_exp]; ring
  set ε : ℝ := Real.exp (-c₁ * u)
  have hε_pos : 0 < ε := Real.exp_pos _
  have hε_hi : ε ≤ 1 / 16 := by
    have h16 : Real.log 16 ≤ c₁ * u := by
      have h16_nn : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
      have h1 := mul_le_mul_of_nonneg_left huc₀ hc₀_pos.le
      rw [show c₀ * (12 / c₀ * Real.log 16) = 12 * Real.log 16 by
        field_simp [hc₀_pos.ne']] at h1
      have hcu : c₁ * u = (c₀ * u) / 4 := by dsimp only [c₁]; ring
      linarith
    calc Real.exp (-c₁ * u) ≤ Real.exp (-Real.log 16) := Real.exp_le_exp.mpr (by linarith)
      _ = 1 / 16 := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  have hshift_err : ∀ {Y σ₀ : ℝ}, (1 / 2) * X ≤ Y → Y ≤ 3 * X →
      1 - c₀ / L ≤ σ₀ → σ₀ ≤ 1 - (3 / 4) * c₀ / L →
      2 * (CB * L ^ (3 : ℕ)) * Y ^ (σ₀ + 1) +
        2 * (CB * L ^ (3 : ℕ)) * Y ^ 2 / T ^ 2 +
        3 * (Real.log Y + C₀ * (Real.log 4) ^ (3 : ℕ)) * Y ^ 2 / T ≤
      (3 / 4) * (ε * Y ^ 2) := fun hYlo hYhi _ hσhi =>
    shift_err_le_three_quarters hc₀_pos hc₀_hi hC₀_pos hX16 hu10 hu_sq hL_pos hL_le
      (hB_err1 u huU₂) (hB_err2 u huU₃) (hA_err u huU₄) hYlo hYhi hσhi
  have hA_bound : ∀ {Y : ℝ}, Real.exp 1 ≤ Y → ∀ {a : ℕ → ℂ},
      (∀ n : ℕ, ‖a n‖ ≤ ArithmeticFunction.vonMangoldt n) → ∀ t : ℝ,
      ‖LSeries a (((1 + 1 / Real.log Y : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
        Real.log Y + C₀ * (Real.log 4) ^ (3 : ℕ) := by
    intro Y hYe a ha t
    have hlogY : 1 ≤ Real.log Y :=
      (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) hYe)
    set σ₁ : ℝ := 1 + 1 / Real.log Y
    have hσ₁ : 1 < σ₁ := by
      have : 0 < 1 / Real.log Y := by positivity
      linarith
    have hσ₁_2 : σ₁ ≤ 2 := by
      have : 1 / Real.log Y ≤ 1 := div_le_one_of_le₀ hlogY (by linarith); linarith
    refine (norm_LSeries_le_zeta_logDeriv hσ₁ ha t).trans ?_
    have hz := (hzeta (σ₁ : ℂ) (by
      simp only [ofReal_re, ofReal_im, abs_zero, zero_add]
      have : 0 ≤ c₀ / Real.log 4 := div_nonneg hc₀_pos.le (Real.log_nonneg (by norm_num))
      linarith) (by simpa using hσ₁_2) (by exact_mod_cast hσ₁.ne')).2
    simp only [ofReal_im, abs_zero, zero_add] at hz
    have hpole : ‖(1 : ℂ) / ((σ₁ : ℂ) - 1)‖ = Real.log Y := by
      have hsub : (σ₁ : ℂ) - 1 = ((1 / Real.log Y : ℝ) : ℂ) := by
        dsimp only [σ₁]; push_cast; ring
      rw [hsub, one_div, ← ofReal_inv, one_div, inv_inv, norm_real,
        Real.norm_of_nonneg (by linarith)]
    calc ‖-deriv riemannZeta (σ₁ : ℂ) / riemannZeta (σ₁ : ℂ)‖
        ≤ ‖-deriv riemannZeta (σ₁ : ℂ) / riemannZeta (σ₁ : ℂ) - 1 / ((σ₁ : ℂ) - 1)‖ +
            ‖(1 : ℂ) / ((σ₁ : ℂ) - 1)‖ := by
          simpa using norm_add_le
            (-deriv riemannZeta (σ₁ : ℂ) / riemannZeta (σ₁ : ℂ) - 1 / ((σ₁ : ℂ) - 1))
            (1 / ((σ₁ : ℂ) - 1))
      _ ≤ Real.log Y + C₀ * (Real.log 4) ^ (3 : ℕ) := by linarith
  have hY_ge_e : ∀ {Y : ℝ}, (1 / 2) * X ≤ Y → Real.exp 1 ≤ Y := fun hY =>
    (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 8)).trans (by linarith)
  have hA_nn : ∀ {Y : ℝ}, Real.exp 1 ≤ Y →
      0 ≤ Real.log Y + C₀ * (Real.log 4) ^ (3 : ℕ) := fun hYe => by
    have := Real.log_nonneg ((Real.one_le_exp zero_le_one).trans hYe)
    have := Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)
    positivity
  have hψ₁_zeta : ∀ Y : ℝ, (1 / 2) * X ≤ Y → Y ≤ 3 * X →
      |(∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, ArithmeticFunction.vonMangoldt n * (Y - (n : ℝ))) -
        Y ^ 2 / 2| ≤ ε * Y ^ 2 := fun Y hYlo hYhi => by
    have hsh := (cesaro_zeta_of_zfr hc₀_pos hc₀_hi hC₀_pos hM1 hT_ge rfl hL1
      (hY_ge_e hYlo) hzeta).trans (hshift_err hYlo hYhi le_rfl (by
        have := div_pos hc₀_pos hL_pos
        have : (3 / 4) * c₀ / L = (3 / 4) * (c₀ / L) := by ring
        linarith))
    linarith [mul_pos hε_pos (sq_pos_of_pos (show 0 < Y by linarith))]
  have hψ_zeta : ∀ Y : ℝ, (3 / 4) * X ≤ Y → Y ≤ (9 / 4) * X →
      |(∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, ArithmeticFunction.vonMangoldt n) - Y| ≤
        5 * Real.sqrt ε * Y := fun Y hY1 hY2 =>
    unsmooth_vonMangoldt (by linarith) hε_pos hε_hi fun Z hZ1 hZ2 =>
      hψ₁_zeta Z (by linarith) (by linarith)
  have hη_nn : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg ε
  have hη_hi : Real.sqrt ε ≤ 1 / 8 := by
    have h64 : Real.log 64 ≤ c₁ * u := by
      have h16_nn : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
      have hl : Real.log 64 ≤ 2 * Real.log 16 := by
        rw [show (2 : ℝ) * Real.log 16 = Real.log (16 ^ (2 : ℕ)) by
          rw [Real.log_pow]; push_cast; ring]
        exact Real.log_le_log (by norm_num) (by norm_num)
      have h2 := mul_le_mul_of_nonneg_left huc₀ hc₀_pos.le
      rw [show c₀ * (12 / c₀ * Real.log 16) = 12 * Real.log 16 by
        field_simp [hc₀_pos.ne']] at h2
      have hcu : c₁ * u = (c₀ * u) / 4 := by dsimp only [c₁]; ring
      linarith
    exact Real.sqrt_le_iff.mpr ⟨by norm_num,
      (Real.exp_le_exp.mpr (by linarith : -c₁ * u ≤ -Real.log 64)).trans
        (by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num)⟩
  have hψ_short : ∀ Y : ℝ, Y = X ∨ Y = 2 * X →
      ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊Y + Real.sqrt ε * Y⌋₊, ArithmeticFunction.vonMangoldt n ≤
        13 * Real.sqrt ε * Y := by
    intro Y hY
    have hY0 : 0 ≤ Y := by rcases hY with rfl | rfl <;> linarith
    have h0 : 0 ≤ Real.sqrt ε * Y := mul_nonneg hη_nn hY0
    have h8 : Real.sqrt ε * Y ≤ (1 / 8) * Y := mul_le_mul_of_nonneg_right hη_hi hY0
    have hb1 := (abs_le.mp (hψ_zeta Y (by rcases hY with rfl | rfl <;> linarith)
      (by rcases hY with rfl | rfl <;> linarith))).1
    have hb2 := (abs_le.mp (hψ_zeta (Y + Real.sqrt ε * Y)
      (by rcases hY with rfl | rfl <;> linarith)
      (by rcases hY with rfl | rfl <;> linarith))).2
    have hsub : ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊Y + Real.sqrt ε * Y⌋₊, ArithmeticFunction.vonMangoldt n =
        (∑ n ∈ Finset.Icc 1 ⌊Y + Real.sqrt ε * Y⌋₊, ArithmeticFunction.vonMangoldt n) -
          ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, ArithmeticFunction.vonMangoldt n := by
      have hle : ⌊Y⌋₊ ≤ ⌊Y + Real.sqrt ε * Y⌋₊ := Nat.floor_mono (by linarith)
      have hun : Finset.Icc 1 ⌊Y + Real.sqrt ε * Y⌋₊ =
          Finset.Icc 1 ⌊Y⌋₊ ∪ Finset.Ioc ⌊Y⌋₊ ⌊Y + Real.sqrt ε * Y⌋₊ := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
      have hdj : Disjoint (Finset.Icc 1 ⌊Y⌋₊) (Finset.Ioc ⌊Y⌋₊ ⌊Y + Real.sqrt ε * Y⌋₊) :=
        Finset.disjoint_left.mpr fun n a b => by
          simp only [Finset.mem_Icc, Finset.mem_Ioc] at a b; omega
      rw [hun, Finset.sum_union hdj, add_sub_cancel_left]
    have hprod : Real.sqrt ε * (Real.sqrt ε * Y) ≤ (1 / 8) * (Real.sqrt ε * Y) :=
      mul_le_mul_of_nonneg_right hη_hi h0
    rw [hsub]; linarith
  have h54_exp : 54 * Real.sqrt ε * X ≤ X * Real.exp (-3 * α * u) := by
    have hsqε : Real.sqrt ε = Real.exp (-4 * α * u) := by
      dsimp only [ε, c₁, α]; rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring
    have h54e : (54 : ℝ) ≤ Real.exp (α * u) :=
      (Real.exp_log (by norm_num : (0 : ℝ) < 54)).symm.trans_le (Real.exp_le_exp.mpr hαu_54)
    rw [hsqε]
    calc 54 * Real.exp (-4 * α * u) * X
        ≤ Real.exp (α * u) * Real.exp (-4 * α * u) * X :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h54e (Real.exp_nonneg _)) hXpos.le
      _ = X * Real.exp (-3 * α * u) := by rw [← Real.exp_add]; ring_nf
  have hdyad_zeta :
      |(∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊, ArithmeticFunction.vonMangoldt n) - X| ≤
        X * Real.exp (-3 * α * u) := by
    rw [dyadic_sub_Icc _ (by linarith)]
    have h1 := abs_le.mp (hψ_zeta X (by linarith) (by linarith))
    have h2 := abs_le.mp (hψ_zeta (2 * X) (by linarith) (by linarith))
    have h15 : |(∑ n ∈ Finset.Icc 1 ⌊2 * X⌋₊, ArithmeticFunction.vonMangoldt n) -
        (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ArithmeticFunction.vonMangoldt n) - X| ≤
        15 * Real.sqrt ε * X := abs_le.mpr ⟨by linarith, by linarith⟩
    exact h15.trans (by linarith [mul_nonneg hη_nn hXpos.le])
  have hhalf : (3 / 4) * c₀ / L ≤ c₀ / L := by
    have := div_pos hc₀_pos hL_pos
    have : (3 / 4) * c₀ / L = (3 / 4) * (c₀ / L) := by ring
    linarith
  have hdyad_clean : ∀ (d : ℕ) [NeZero d], d ∈ Finset.Icc 2 M →
      ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → CleanLogDeriv c₀ C₀ M χ →
      ‖∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ n‖ ≤
        X * Real.exp (-3 * α * u) := fun d _ hd χ hχp hcl => by
    have hχne := primitive_ne_one_of_two_le (Finset.mem_Icc.mp hd).1 hχp
    have haχ : ∀ n : ℕ, ‖(χ n : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ)‖ ≤
        ArithmeticFunction.vonMangoldt n := fun n => by
      rw [norm_mul, norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one n)
    have hdc := dyadic_twist_of_cesaro χ 0 0 hX16 hε_pos hε_hi hη_hi hψ_short
      (fun Y h1 h2 => by
        have hYe := hY_ge_e h1
        have hsh := (cesaro_clean_of_zfr hχne hc₀_pos hc₀_hi hC₀_pos (hA_nn hYe)
          hM1 hT_ge rfl hL1 hYe hcl (hA_bound hYe haχ)).trans
          (hshift_err h1 h2 le_rfl (by linarith only [hhalf]))
        simp only [Pi.zero_apply, sub_zero]
        linarith only [hsh, mul_pos hε_pos (sq_pos_of_pos (show 0 < Y by linarith only [h1, hX16]))])
      fun Y hY1 => by simpa using mul_nonneg hη_nn (zero_le_one.trans hY1)
    simp only [Pi.zero_apply, sub_zero] at hdc
    exact hdc.trans h54_exp
  refine ⟨hdyad_zeta, ?_⟩
  rcases hdir M hM4 with hall | ⟨d₁, hd₁_nz, hd₁_mem, χ₁, β₁, hχ₁_prim, hχ₁_sq,
    hβ₁_lo, hβ₁_hi, hLβ₁, hχ₁_ld, hrest⟩
  · exact Or.inl fun d _ hd χ hχ => hdyad_clean d hd χ hχ (hall d hd χ hχ)
  · have : NeZero d₁ := hd₁_nz
    have hd₁_gt : max D₀ 1 + 1 ≤ d₁ := by
      by_contra hle
      have hd₁_small : d₁ ∈ Finset.Icc 2 (max D₀ 1) :=
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hd₁_mem).1, by omega⟩
      have hM4_exp : Real.exp (α * u) ≤ (M : ℝ) * 4 := by
        have h1 : Real.exp (α * u) - 1 ≤ (M : ℝ) := (Nat.sub_one_lt_floor _).le
        have h2 : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM4
        linarith
      have hlogM4 : 2 * c₀ / δ₀ < Real.log ((M : ℝ) * 4) := by
        have hlog_ge : 3 * c₀ / δ₀ + 1 ≤ Real.log ((M : ℝ) * 4) :=
          hαu_δ.trans ((Real.log_exp (α * u)).symm.trans_le
            (Real.log_le_log (Real.exp_pos _) hM4_exp))
        have h32 : 2 * c₀ / δ₀ < 3 * c₀ / δ₀ :=
          div_lt_div_of_pos_right (by linarith) hδ₀_pos
        linarith
      have hβ_ge : 1 - δ₀ ≤ β₁ := by
        have : 2 * c₀ / Real.log ((M : ℝ) * 4) ≤ δ₀ := by
          rw [div_le_iff₀ (lt_trans (div_pos (by positivity) hδ₀_pos) hlogM4)]
          have := (div_lt_iff₀ hδ₀_pos).mp hlogM4
          linarith
        linarith
      exact hδ₀ d₁ hd₁_small χ₁
        (primitive_ne_one_of_two_le (Finset.mem_Icc.mp hd₁_mem).1 hχ₁_prim)
        β₁ hβ_ge hβ₁_hi.le hLβ₁
    have hβ₁_pos : (3 : ℝ) / 4 < β₁ := by
      have hM4r : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM4
      have hlog16 : Real.log 16 ≤ Real.log ((M : ℝ) * 4) :=
        Real.log_le_log (by norm_num) (by linarith)
      have h16_gt1 : (1 : ℝ) < Real.log 16 :=
        (Real.log_exp 1).symm.trans_lt
          (Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_d9.trans (by norm_num)))
      have : 2 * c₀ / Real.log ((M : ℝ) * 4) < 1 / 4 := by
        calc 2 * c₀ / Real.log ((M : ℝ) * 4) ≤ 2 * c₀ / Real.log 16 :=
              div_le_div_of_nonneg_left (by positivity) (by linarith) hlog16
          _ < 2 * c₀ / 1 := div_lt_div_of_pos_left (by positivity) one_pos h16_gt1
          _ ≤ 1 / 4 := by linarith only [hc₀_hi]
      linarith only [this, hβ₁_lo]
    have hχ₁_ne := primitive_ne_one_of_two_le (Finset.mem_Icc.mp hd₁_mem).1 hχ₁_prim
    have ha₁ : ∀ n : ℕ, ‖(χ₁ n : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ)‖ ≤
        ArithmeticFunction.vonMangoldt n := fun n => by
      rw [norm_mul, norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ₁.norm_le_one n)
    have hβ0 : 0 < β₁ := lt_trans (by norm_num : (0 : ℝ) < 3 / 4) hβ₁_pos
    have hX1' : 1 ≤ X := le_trans (by norm_num : (1 : ℝ) ≤ 16) hX16
    have hE₁ := siegel_E_bounds (X := X) hX1' hβ0 hβ₁_hi
    have hdyad_exc := (dyadic_twist_of_cesaro χ₁
      (fun Z => ((-(Z ^ (β₁ + 1)) / (β₁ * (β₁ + 1)) : ℝ) : ℂ))
      (fun Z => ((-Z ^ β₁ / β₁ : ℝ) : ℂ)) hX16 hε_pos hε_hi hη_hi hψ_short
      (fun Y h1 h2 => cesaro_exc_of_zfr hχ₁_ne hc₀_pos hc₀_hi hC₀_pos (hA_nn (hY_ge_e h1))
        hM1 hT_ge rfl hL1 (hY_ge_e h1) hβ₁_pos hβ₁_hi hχ₁_ld
        (hA_bound (hY_ge_e h1) ha₁) (fun _ a b => hshift_err h1 h2 a b) hε_pos)
      fun Y hY1 => by
        have hsd := siegel_main_diff_bound hY1
          (mul_pos (Real.sqrt_pos.mpr hε_pos) (zero_lt_one.trans_le hY1)) hβ0 hβ₁_hi
        rwa [show (((-(Y + Real.sqrt ε * Y) ^ (β₁ + 1) / (β₁ * (β₁ + 1)) : ℝ) : ℂ) -
            ((-(Y ^ (β₁ + 1)) / (β₁ * (β₁ + 1)) : ℝ) : ℂ)) / ((Real.sqrt ε * Y : ℝ) : ℂ) -
          ((-Y ^ β₁ / β₁ : ℝ) : ℂ) =
          ((((-(Y + Real.sqrt ε * Y) ^ (β₁ + 1) / (β₁ * (β₁ + 1)) -
            (-Y ^ (β₁ + 1) / (β₁ * (β₁ + 1)))) / (Real.sqrt ε * Y)) -
            (-Y ^ β₁ / β₁) : ℝ) : ℂ) by push_cast; rfl, norm_real, Real.norm_eq_abs]).trans h54_exp
    rw [sub_eq_add_neg, show -(((-(2 * X) ^ β₁ / β₁ : ℝ) : ℂ) - ((-X ^ β₁ / β₁ : ℝ) : ℂ)) =
      ((((2 * X) ^ β₁ - X ^ β₁) / β₁ : ℝ) : ℂ) by push_cast; ring] at hdyad_exc
    exact Or.inr ⟨d₁, hd₁_nz,
      Finset.mem_Icc.mpr ⟨hd₁_gt, (Finset.mem_Icc.mp hd₁_mem).2⟩,
      χ₁, ((2 * X) ^ β₁ - X ^ β₁) / β₁, hχ₁_prim, hχ₁_sq, hE₁.1, hE₁.2, hdyad_exc,
      fun d _ hd χ hχ hne => hdyad_clean d hd χ hχ (hrest d hd χ hχ hne)⟩
private lemma finset_sum_le_sum_of_injOn {α β : Type*}
    {s : Finset α} {t : Finset β} {f : α → ℝ} {g : β → ℝ} (ι : α → β)
    (hmaps : ∀ a ∈ s, ι a ∈ t)
    (hinj : ∀ a₁ ∈ s, ∀ a₂ ∈ s, ι a₁ = ι a₂ → a₁ = a₂)
    (hg : ∀ b ∈ t, 0 ≤ g b) (hfg : ∀ a ∈ s, f a ≤ g (ι a)) :
    ∑ a ∈ s, f a ≤ ∑ b ∈ t, g b := by
  classical
  refine (Finset.sum_le_sum hfg).trans ?_
  rw [← Finset.sum_image (f := g) (g := ι) (fun a₁ h₁ a₂ h₂ h => hinj a₁ h₁ a₂ h₂ h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hb => by obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb; exact hmaps a ha)
    (fun b hbt _ => hg b hbt)
private lemma norm_dyadic_sub_primitive_le {X : ℝ} (hX : 16 ≤ X) {q : ℕ} [NeZero q]
    (hq : q ≤ ⌊X ^ ((1 : ℝ) / 4)⌋₊) (χ : DirichletCharacter ℂ q) :
    ‖(∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ n) -
        (∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊,
          (ArithmeticFunction.vonMangoldt n : ℂ) * χ.primitiveCharacter n)‖ ≤
      4 * (Real.log X) ^ (2 : ℕ) := by
  classical
  have hq_pos : 0 < q := NeZero.pos q
  set K : ℕ := ⌊Real.log (2 * X) / Real.log 2⌋₊
  let S := (Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter (fun n => IsPrimePow n ∧ ¬ Nat.Coprime n q)
  have h1 : ‖(∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ n) -
      ∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊,
        (ArithmeticFunction.vonMangoldt n : ℂ) * χ.primitiveCharacter n‖ ≤
      ∑ n ∈ S, ArithmeticFunction.vonMangoldt n := by
    rw [← Finset.sum_sub_distrib, Finset.sum_filter]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    rw [← mul_sub, norm_mul, norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    split_ifs with hc
    · rw [MulChar.map_nonunit χ (mt (ZMod.isUnit_iff_coprime n q).mp hc.2), zero_sub, norm_neg]
      exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg
        (χ.primitiveCharacter.norm_le_one n)
    · by_cases hpp : IsPrimePow n
      · have he : χ.primitiveCharacter (n : ZMod χ.conductor) = χ (n : ZMod q) := by
          simpa using χ.primitiveCharacter_apply_of_isCoprime
            (Nat.isCoprime_iff_coprime.mpr (by_contra fun h => hc ⟨hpp, h⟩))
        simp [he]
      · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp, zero_mul]
  have hd : ∀ n ∈ S, n.minFac.Prime ∧ 1 ≤ n.factorization n.minFac ∧
      n.minFac ^ n.factorization n.minFac = n ∧ n.minFac ∈ q.primeFactors ∧
      n.factorization n.minFac ≤ K := fun n hn => by
    rcases Finset.mem_filter.mp hn with ⟨hI, ⟨p, k, hp, hk, hpk⟩, hnc⟩
    have hp' := hp.nat_prime
    rw [show n.minFac = p by rw [← hpk, hp'.pow_minFac hk.ne'],
      show n.factorization p = k by rw [← hpk, hp'.factorization_pow, Finsupp.single_eq_same]]
    refine ⟨hp', hk, hpk, Nat.mem_primeFactors.mpr ⟨hp', by_contra fun hnd =>
      hnc (hpk ▸ (hp'.coprime_iff_not_dvd.mpr hnd).pow_left k), hq_pos.ne'⟩,
      Nat.le_floor ((le_div_iff₀ (Real.log_pos one_lt_two)).mpr
        ((Real.log_pow 2 k).symm.trans_le (Real.log_le_log (pow_pos zero_lt_two k)
          ((show (2 : ℝ) ^ k ≤ n by exact_mod_cast (hpk ▸ Nat.pow_le_pow_left hp'.two_le k : 2 ^ k ≤ n)).trans
            ((Nat.le_floor_iff (by linarith only [hX])).mp (Finset.mem_Ioc.mp hI).2)))))⟩
  have h2 : ∑ n ∈ S, ArithmeticFunction.vonMangoldt n ≤
      (K : ℝ) * ∑ p ∈ q.primeFactors, Real.log (p : ℝ) :=
    ((Finset.sum_le_sum fun n hn => (by
      obtain ⟨hp', hk, hpk, _, _⟩ := hd n hn
      conv_lhs => rw [← hpk]
      rw [ArithmeticFunction.vonMangoldt_apply_pow (Nat.ne_of_gt hk),
        ArithmeticFunction.vonMangoldt_apply_prime hp'] :
      ArithmeticFunction.vonMangoldt n = Real.log (n.minFac : ℝ)).le).trans
      (finset_sum_le_sum_of_injOn (t := q.primeFactors ×ˢ Finset.Icc 1 K)
        (fun n => (n.minFac, n.factorization n.minFac))
        (fun n hn => let ⟨_, a, _, b, c⟩ := hd n hn; Finset.mem_product.mpr ⟨b, Finset.mem_Icc.mpr ⟨a, c⟩⟩)
        (fun a ha b hb e => by
          have e1 := (hd a ha).2.2.1; have e2 := (hd b hb).2.2.1
          rw [← e1, ← e2, (Prod.mk.inj e).2, (Prod.mk.inj e).1])
        (fun x hx => Real.log_nonneg (Nat.one_le_cast.mpr
          (Nat.prime_of_mem_primeFactors (Finset.mem_product.mp hx).1).one_le))
        fun _ _ => le_rfl)).trans_eq (by rw [Finset.sum_product]; simp [Finset.mul_sum, mul_comm])
  have hpf : ∑ p ∈ q.primeFactors, Real.log (p : ℝ) ≤ Real.log X :=
    ((Real.log_prod fun p hp => Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero).symm.trans_le
      (Real.log_le_log (Finset.prod_pos fun p hp => Nat.cast_pos.mpr
        (Nat.prime_of_mem_primeFactors hp).pos) (by
          have hdv := Nat.le_of_dvd hq_pos (Nat.prod_primeFactors_dvd q)
          rw [← Nat.cast_prod]; exact Nat.cast_le.mpr hdv))).trans
      (Real.log_le_log (Nat.cast_pos.mpr hq_pos) (((Nat.cast_le.mpr hq).trans
        (Nat.floor_le (by positivity))).trans ((Real.rpow_le_rpow_of_exponent_le
          (by linarith only [hX]) (by norm_num : (1 : ℝ) / 4 ≤ 1)).trans_eq (Real.rpow_one X))))
  have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := (by norm_num : (1 / 2 : ℝ) ≤ 0.6931471803).trans Real.log_two_gt_d9.le
  have hK : (K : ℝ) ≤ 4 * Real.log X := ((Nat.floor_le (div_nonneg
    (Real.log_nonneg (by linarith only [hX])) (Real.log_pos one_lt_two).le)).trans
    (div_le_div₀ (mul_nonneg zero_le_two (Real.log_nonneg (by linarith only [hX])))
      ((Real.log_le_log (by linarith only [hX]) (by nlinarith only [hX] : 2 * X ≤ X ^ 2)).trans_eq
        (by rw [Real.log_pow]; norm_num)) (by norm_num) hl2)).trans_eq (by ring)
  exact (h1.trans h2).trans ((mul_le_mul hK hpf (Finset.sum_nonneg fun p hp => Real.log_nonneg
    (Nat.one_le_cast.mpr (Nat.prime_of_mem_primeFactors hp).one_le))
    (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith only [hX])))).trans_eq (by ring))
private lemma abs_theta_sub_psi_dyadic_le {X : ℝ} (hX : 16 ≤ X) (q a : ℕ) :
    |thetaDyadicAP X q a -
        ∑ n ∈ (Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter (fun n => n ≡ a [MOD q]),
          ArithmeticFunction.vonMangoldt n| ≤
      16 * X ^ ((1 : ℝ) / 2) * (Real.log X) ^ (2 : ℕ) := by
  have hlogX1 : 1 ≤ Real.log X := (Real.log_exp 1).symm.trans_le
    (Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by linarith)))
  have hdiff : (∑ n ∈ (Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter (fun n => n ≡ a [MOD q]),
        ArithmeticFunction.vonMangoldt n) - thetaDyadicAP X q a =
      ∑ n ∈ ((Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter (fun n => n ≡ a [MOD q])).filter (fun n => ¬ n.Prime),
        ArithmeticFunction.vonMangoldt n := by
    have hsp := (Finset.sum_filter_add_sum_filter_not
      ((Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter (fun n => n ≡ a [MOD q])) Nat.Prime
      (fun n => ArithmeticFunction.vonMangoldt n)).symm
    have hth : thetaDyadicAP X q a =
        ∑ n ∈ ((Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter (fun n => n ≡ a [MOD q])).filter Nat.Prime,
          ArithmeticFunction.vonMangoldt n := by
      dsimp only [thetaDyadicAP]; rw [Finset.filter_filter]
      exact Finset.sum_congr (by ext n; simp [and_comm]) fun p hp =>
        (ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2.2).symm
    rw [hth]; linarith
  rw [abs_sub_comm, abs_of_nonneg (by rw [hdiff]; exact Finset.sum_nonneg fun _ _ =>
    ArithmeticFunction.vonMangoldt_nonneg), hdiff]
  refine ((by
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime (2 * X)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => by
      rcases Finset.mem_filter.mp hn with ⟨h1, hnp⟩
      rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp h1).1 with ⟨ha, hb⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hb⟩, hnp⟩)
      fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg :
      _ ≤ Chebyshev.psi (2 * X) - Chebyshev.theta (2 * X))).trans
    ((Chebyshev.psi_sub_theta_le (by linarith)).trans ?_)
  have hsq : Real.sqrt (2 * X) ≤ 2 * X ^ ((1 : ℝ) / 2) := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow X]
    have h2 : Real.sqrt 2 ≤ 2 := by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
    exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (by linarith) _)
  have hlg : Real.log (2 * X) ≤ 2 * (Real.log X) ^ (2 : ℕ) := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    have : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    nlinarith [sq_nonneg (Real.log X - 1)]
  have := mul_le_mul hsq hlg (Real.log_nonneg (by linarith)) (by positivity)
  have : 0 ≤ X ^ ((1 : ℝ) / 2) * (Real.log X) ^ (2 : ℕ) := by positivity
  nlinarith
private lemma eq_changeLevel_iff_primitive {q d : ℕ} [NeZero q] (hd : d ∣ q)
    {ψ : DirichletCharacter ℂ d} (hψ : ψ.IsPrimitive) (χ : DirichletCharacter ℂ q) :
    χ = DirichletCharacter.changeLevel hd ψ ↔
      ∃ h : χ.conductor = d, h ▸ χ.primitiveCharacter = ψ := by
  constructor
  · rintro rfl
    have hc : (DirichletCharacter.changeLevel hd ψ).conductor = d :=
      (ψ.conductor_changeLevel hd).trans hψ
    refine ⟨hc, ?_⟩
    apply DirichletCharacter.changeLevel_injective hd
    have hcast : ∀ (d' : ℕ) (hd' : d' ∣ q) (ψ' : DirichletCharacter ℂ d') (e : d' = d),
        DirichletCharacter.changeLevel hd (e ▸ ψ') = DirichletCharacter.changeLevel hd' ψ' := by
      rintro _ _ _ rfl; rfl
    rw [hcast _ (DirichletCharacter.conductor_dvd_level _) _ hc,
      DirichletCharacter.changeLevel_primitiveCharacter]
  · rintro ⟨hc, hprim⟩
    subst hc
    rw [← hprim, DirichletCharacter.changeLevel_primitiveCharacter]
private lemma quadratic_char_inv_eq_re {q d : ℕ} [NeZero q] [NeZero d] (hd : d ∣ q)
    {χ₁ : DirichletCharacter ℂ d} (hsq : χ₁ ^ 2 = 1) {a : ℕ} (ha : Nat.Coprime a q) :
    (DirichletCharacter.changeLevel hd χ₁ (a : ZMod q))⁻¹ = ((χ₁ (a : ZMod d)).re : ℂ) := by
  have hcop_q : IsCoprime (a : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr ha
  have heq : DirichletCharacter.changeLevel hd χ₁ (a : ZMod q) = χ₁ (a : ZMod d) := by
    simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' χ₁ hd hcop_q
  rw [heq]
  have ha_d : Nat.Coprime a d := ha.coprime_dvd_right hd
  have hu_d : IsUnit (a : ZMod d) := (ZMod.isUnit_iff_coprime a d).mpr ha_d
  have hz2 : (χ₁ (a : ZMod d)) ^ 2 = 1 := by
    rw [sq, ← MulChar.mul_apply, ← sq, hsq, MulChar.one_apply hu_d]
  rcases sq_eq_one_iff.mp hz2 with h | h <;> simp [h]
private lemma psi_dyadic_ap_orthogonality (X : ℝ) {q : ℕ} [NeZero q] {a : ℕ}
    (ha : Nat.Coprime a q) :
    ((∑ n ∈ (Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter (fun n => n ≡ a [MOD q]),
        ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) =
      (1 / (Nat.totient q : ℂ)) *
        ∑ χ : DirichletCharacter ℂ q,
          (χ (a : ZMod q))⁻¹ *
            ∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊,
              (ArithmeticFunction.vonMangoldt n : ℂ) * χ n := by
  have hu : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr ha
  have htot_ne : (Nat.totient q : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  have hinv_char : ∀ χ : DirichletCharacter ℂ q, (χ (a : ZMod q))⁻¹ = χ (a : ZMod q)⁻¹ :=
    fun χ => (eq_inv_of_mul_eq_one_left (by
      rw [← map_mul, (ZMod.inv_mul_eq_one_of_isUnit hu (a : ZMod q)).mpr rfl, map_one])).symm
  simp_rw [hinv_char, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ n : ℕ,
      ∑ χ : DirichletCharacter ℂ q,
        χ (a : ZMod q)⁻¹ * ((ArithmeticFunction.vonMangoldt n : ℂ) * χ n) =
      if n ≡ a [MOD q] then (Nat.totient q : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ)
      else 0 := by
    intro n
    have hmul : (∑ χ : DirichletCharacter ℂ q,
        χ (a : ZMod q)⁻¹ * ((ArithmeticFunction.vonMangoldt n : ℂ) * χ n)) =
        (∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q)⁻¹ * χ n) *
          (ArithmeticFunction.vonMangoldt n : ℂ) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hmul, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu (n : ZMod q)]
    have hiff : ((a : ZMod q) = (n : ZMod q)) ↔ n ≡ a [MOD q] := by
      rw [eq_comm, ZMod.natCast_eq_natCast_iff]
    by_cases hm : n ≡ a [MOD q]
    · rw [if_pos (hiff.mpr hm), if_pos hm]
    · rw [if_neg (fun h => hm (hiff.mp h)), if_neg hm, zero_mul]
  have hrhs :
      (1 / (Nat.totient q : ℂ)) *
        ∑ x ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊,
          (if x ≡ a [MOD q] then (Nat.totient q : ℂ) * (ArithmeticFunction.vonMangoldt x : ℂ)
           else 0) =
      ((∑ n ∈ (Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter (fun n => n ≡ a [MOD q]),
          ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) := by
    rw [Finset.sum_filter, ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hm : n ≡ a [MOD q]
    · rw [if_pos hm, if_pos hm, one_div, inv_mul_cancel_left₀ htot_ne]
    · rw [if_neg hm, if_neg hm, ofReal_zero, mul_zero]
  refine hrhs.symm.trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ => by rw [← hinner n, Finset.mul_sum]
private theorem landau_page_theta_ap (hLP : LandauPageLogDeriv) : LandauPageThetaAP := fun D₀ => by
  classical
  obtain ⟨α, X₂, hα_pos, hα_hi, hX₂_16, hLP_bd⟩ := dyadic_psi_from_landau_page_exp hLP D₀
  obtain ⟨W₁, _, hpp_le⟩ := eventually_pow_mul_exp_neg_le 4
    (α := 1 / 4) (K := 40) (by norm_num) (by norm_num)
  obtain ⟨W₀, hW₀_1, hW₀_10, hW₀_l⟩ : ∃ W₀ : ℝ, W₁ ≤ W₀ ∧ 10 ≤ W₀ ∧ Real.log 2 / α ≤ W₀ :=
    ⟨max (max W₁ 10) (Real.log 2 / α), (le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _), le_max_right _ _⟩
  obtain ⟨X₃, hX₃_2, hX₃_W⟩ : ∃ X₃ : ℝ, X₂ ≤ X₃ ∧ Real.exp (W₀ ^ 2) ≤ X₃ :=
    ⟨max X₂ (Real.exp (W₀ ^ 2)), le_max_left _ _, le_max_right _ _⟩
  refine ⟨α, X₃, hα_pos, by linarith, hX₂_16.trans hX₃_2, fun X hX => ?_⟩
  have hX₂ : X₂ ≤ X := hX₃_2.trans hX
  have hX16 : 16 ≤ X := hX₂_16.trans hX₂
  have hXpos : 0 < X := by linarith
  have hlogX_ge : W₀ ^ 2 ≤ Real.log X :=
    (Real.log_exp (W₀ ^ 2)).symm.trans_le (Real.log_le_log (Real.exp_pos _) (hX₃_W.trans hX))
  have hlogX_pos : 0 < Real.log X := by nlinarith
  set u : ℝ := Real.sqrt (Real.log X)
  have hu_ge : W₀ ≤ u :=
    (Real.sqrt_sq (by linarith : 0 ≤ W₀)).symm.trans_le (Real.sqrt_le_sqrt hlogX_ge)
  have hu10 : 10 ≤ u := hW₀_10.trans hu_ge
  have hu_sq : u ^ 2 = Real.log X := Real.sq_sqrt hlogX_pos.le
  have hαu_log2 : Real.log 2 ≤ α * u := by
    have := (div_le_iff₀ hα_pos).mp (hW₀_l.trans hu_ge); linarith
  set M : ℕ := ⌊Real.exp (α * u)⌋₊
  have hMX14 : M ≤ ⌊X ^ ((1 : ℝ) / 4)⌋₊ := Nat.floor_mono (by
    rw [Real.rpow_def_of_pos hXpos, ← hu_sq]
    exact Real.exp_le_exp.mpr (by nlinarith))
  let Sψ : ∀ {k : ℕ}, DirichletCharacter ℂ k → ℂ := fun χ =>
    ∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ n
  have hnorm_inv_eq : ∀ {k : ℕ} [NeZero k] (χ : DirichletCharacter ℂ k) {a : ℕ},
      Nat.Coprime a k → ‖(χ (a : ZMod k))⁻¹‖ = 1 := fun {k} _ χ {a} ha => by
    rw [norm_inv]
    have hu_a : IsUnit (a : ZMod k) := (ZMod.isUnit_iff_coprime a k).mpr ha
    obtain ⟨u0, hu0⟩ := hu_a
    have h1 : ‖χ (a : ZMod k)‖ ≤ 1 := χ.norm_le_one _
    have hmul : χ (u0 : ZMod k) * χ ((u0⁻¹ : (ZMod k)ˣ) : ZMod k) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have h2 : (1 : ℝ) ≤ ‖χ (a : ZMod k)‖ := by
      rw [← hu0]
      have hn := congr_arg norm hmul
      rw [norm_one, norm_mul] at hn
      nlinarith [χ.norm_le_one ((u0⁻¹ : (ZMod k)ˣ) : ZMod k), norm_nonneg (χ (u0 : ZMod k))]
    exact inv_eq_one.mpr (le_antisymm h1 h2)
  have hS1_prim : ∀ {k : ℕ} [NeZero k],
      Sψ (1 : DirichletCharacter ℂ k).primitiveCharacter =
        ((∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊, ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) := by
    intro k _
    have hval : ∀ n : ℕ, (1 : DirichletCharacter ℂ k).primitiveCharacter n = 1 := by
      intro n
      have : NeZero (1 : DirichletCharacter ℂ k).conductor :=
        ⟨DirichletCharacter.conductor_ne_zero _⟩
      rw [DirichletCharacter.primitiveCharacter_one]
      have hsub : Subsingleton (ZMod (1 : DirichletCharacter ℂ k).conductor) := by
        rw [DirichletCharacter.conductor_one]; infer_instance
      exact MulChar.one_apply (isUnit_of_subsingleton _)
    dsimp only [Sψ]; rw [ofReal_sum]
    exact Finset.sum_congr rfl fun n _ => by rw [hval n, mul_one]
  have hcard_char : ∀ (q : ℕ) [NeZero q],
      Fintype.card (DirichletCharacter ℂ q) = Nat.totient q := fun q _ => by
    rw [← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  have hfinish : ∀ {q : ℕ} {a : ℕ} {mt : ℝ}, 1 ≤ q → q ≤ M →
      |(∑ n ∈ (Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter (fun n => n ≡ a [MOD q]),
          ArithmeticFunction.vonMangoldt n) - mt| ≤
        X * Real.exp (-3 * α * u) + 4 * (Real.log X) ^ (2 : ℕ) →
      |thetaDyadicAP X q a - mt| ≤ (X / (Nat.totient q : ℝ)) * Real.exp (-α * u) := by
    intro q a mt hq1 hqM hψ_bd
    have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) :=
      Nat.cast_pos.mpr (Nat.totient_pos.mpr hq1)
    have hphi_le : (Nat.totient q : ℝ) ≤ Real.exp (α * u) :=
      (Nat.cast_le.mpr ((Nat.totient_le q).trans hqM)).trans (Nat.floor_le (Real.exp_nonneg _))
    have hp1 := abs_theta_sub_psi_dyadic_le hX16 q a
    have hx12 : (1 : ℝ) ≤ X ^ ((1 : ℝ) / 2) := Real.one_le_rpow (by linarith) (by norm_num)
    have htri : |thetaDyadicAP X q a - mt| ≤
        X * Real.exp (-3 * α * u) + 20 * X ^ ((1 : ℝ) / 2) * (Real.log X) ^ (2 : ℕ) := by
      have ha1 := abs_add_le
        (thetaDyadicAP X q a - ∑ n ∈ (Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter (fun n => n ≡ a [MOD q]),
          ArithmeticFunction.vonMangoldt n)
        ((∑ n ∈ (Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter (fun n => n ≡ a [MOD q]),
          ArithmeticFunction.vonMangoldt n) - mt)
      simp only [sub_add_sub_cancel] at ha1
      nlinarith [sq_nonneg (Real.log X)]
    have he2 : Real.exp (-2 * α * u) ≤ (1 / 2) * Real.exp (-α * u) := by
      have : (2 : ℝ) ≤ Real.exp (α * u) :=
        (Real.exp_log (by norm_num : (0 : ℝ) < 2)).symm.trans_le (Real.exp_le_exp.mpr hαu_log2)
      have hmul := mul_le_mul_of_nonneg_right this (Real.exp_nonneg (-2 * α * u))
      rw [← Real.exp_add, show α * u + -2 * α * u = -α * u by ring] at hmul
      linarith
    have h1 : (Nat.totient q : ℝ) * (X * Real.exp (-3 * α * u)) ≤
        (1 / 2) * (X * Real.exp (-α * u)) := by
      calc (Nat.totient q : ℝ) * (X * Real.exp (-3 * α * u))
          ≤ Real.exp (α * u) * (X * Real.exp (-3 * α * u)) :=
            mul_le_mul_of_nonneg_right hphi_le (by positivity)
        _ = X * Real.exp (-2 * α * u) := by
            rw [mul_left_comm, ← Real.exp_add]; ring_nf
        _ ≤ (1 / 2) * (X * Real.exp (-α * u)) := by
            have := mul_le_mul_of_nonneg_left he2 hXpos.le; linarith
    have hpp := hpp_le u (hW₀_1.trans hu_ge)
    have hlog2 : (Real.log X) ^ (2 : ℕ) = u ^ (4 : ℕ) := by rw [← hu_sq, ← pow_mul]
    have hx_half : Real.exp (2 * α * u) * X ^ ((1 : ℝ) / 2) ≤ X * Real.exp (-(1 / 4) * u) := by
      have hxr : X = Real.exp (u ^ 2) := by rw [hu_sq, Real.exp_log hXpos]
      have hx2 : X ^ ((1 : ℝ) / 2) = Real.exp ((1 / 2) * u ^ 2) := by
        rw [Real.rpow_def_of_pos hXpos, ← hu_sq]; congr 1; ring
      rw [hx2, hxr, ← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have h2 : (Nat.totient q : ℝ) * (20 * X ^ ((1 : ℝ) / 2) * (Real.log X) ^ (2 : ℕ)) ≤
        (1 / 2) * (X * Real.exp (-α * u)) := by
      have hmul : Real.exp (α * u) * (40 * X ^ ((1 : ℝ) / 2) * (Real.log X) ^ (2 : ℕ)) *
          Real.exp (α * u) ≤ X := by
        calc Real.exp (α * u) * (40 * X ^ ((1 : ℝ) / 2) * (Real.log X) ^ (2 : ℕ)) *
              Real.exp (α * u)
            = 40 * (Real.exp (2 * α * u) * X ^ ((1 : ℝ) / 2)) * u ^ (4 : ℕ) := by
              rw [hlog2, show Real.exp (2 * α * u) = Real.exp (α * u) * Real.exp (α * u) by
                rw [← Real.exp_add]; ring_nf]; ring
          _ ≤ 40 * (X * Real.exp (-(1 / 4) * u)) * u ^ (4 : ℕ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx_half (by norm_num))
                (by positivity)
          _ = (40 * u ^ (4 : ℕ) * Real.exp (-(1 / 4) * u)) * X := by ring
          _ ≤ 1 * X := mul_le_mul_of_nonneg_right hpp hXpos.le
          _ = X := one_mul X
      have hstep := mul_le_mul_of_nonneg_right hmul (Real.exp_nonneg (-α * u))
      rw [mul_assoc, ← Real.exp_add, show α * u + -α * u = 0 by ring, Real.exp_zero, mul_one] at hstep
      have hle := mul_le_mul_of_nonneg_right hphi_le
        (show 0 ≤ 20 * X ^ ((1 : ℝ) / 2) * (Real.log X) ^ (2 : ℕ) by positivity)
      linarith
    rw [show (X / (Nat.totient q : ℝ)) * Real.exp (-α * u) =
      (X * Real.exp (-α * u)) / (Nat.totient q : ℝ) by ring, le_div_iff₀ hphi_pos]
    have h3 := mul_le_mul_of_nonneg_left htri hphi_pos.le
    linarith
  have hap_master : ∀ (d₁ : ℕ) (f₁ : ℕ → ℝ)
      (hexc : ∀ {q : ℕ} [NeZero q] (a : ℕ), Nat.Coprime a q → q ≤ M →
        ‖(∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
            (χ (a : ZMod q))⁻¹ * Sψ χ.primitiveCharacter) +
          (if d₁ ≠ 0 ∧ d₁ ∣ q then ((f₁ a : ℝ) : ℂ) else 0)‖ ≤
        ((Nat.totient q : ℝ) - 1) * (X * Real.exp (-3 * α * u))),
      ∀ q : ℕ, 1 ≤ q → q ≤ M → ∀ a : ℕ, Nat.Coprime a q →
        |thetaDyadicAP X q a - (X - if d₁ ≠ 0 ∧ d₁ ∣ q then f₁ a else 0) / (Nat.totient q : ℝ)| ≤
          (X / (Nat.totient q : ℝ)) * Real.exp (-α * u) := by
    intro d₁ f₁ hexc q hq1 hqM a hcop
    refine hfinish hq1 hqM ?_
    have : NeZero q := ⟨by omega⟩
    have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq1)
    have hphi_c : (Nat.totient q : ℂ) ≠ 0 := ofReal_ne_zero.mpr hphi_pos.ne'
    have h1a : ((1 : DirichletCharacter ℂ q) (a : ZMod q))⁻¹ = 1 := by
      rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime a q).mpr hcop), inv_one]
    let excC : ℂ := if d₁ ≠ 0 ∧ d₁ ∣ q then ((f₁ a : ℝ) : ℂ) else 0
    have hdiff_c : (((∑ n ∈ (Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter (fun n => n ≡ a [MOD q]),
          ArithmeticFunction.vonMangoldt n) -
        (X - if d₁ ≠ 0 ∧ d₁ ∣ q then f₁ a else 0) / (Nat.totient q : ℝ) : ℝ) : ℂ) =
        (1 / (Nat.totient q : ℂ)) *
          ((∑ χ : DirichletCharacter ℂ q, (χ (a : ZMod q))⁻¹ * (Sψ χ - Sψ χ.primitiveCharacter)) +
            (Sψ (1 : DirichletCharacter ℂ q).primitiveCharacter - (X : ℂ)) +
            ((∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
              (χ (a : ZMod q))⁻¹ * Sψ χ.primitiveCharacter) + excC)) := by
      rw [ofReal_sub, psi_dyadic_ap_orthogonality X hcop,
        show (((X - if d₁ ≠ 0 ∧ d₁ ∣ q then f₁ a else 0) / (Nat.totient q : ℝ) : ℝ) : ℂ) =
          ((X : ℂ) - excC) / (Nat.totient q : ℂ) by dsimp only [excC]; split_ifs <;> (push_cast; ring)]
      have hpr : ∑ χ : DirichletCharacter ℂ q, (χ (a : ZMod q))⁻¹ * Sψ χ.primitiveCharacter =
          Sψ (1 : DirichletCharacter ℂ q).primitiveCharacter +
            ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
              (χ (a : ZMod q))⁻¹ * Sψ χ.primitiveCharacter := by
        conv_lhs => rw [show (Finset.univ : Finset (DirichletCharacter ℂ q)) =
          insert 1 (Finset.univ.filter (· ≠ 1)) by ext χ; simp [em]]
        rw [Finset.sum_insert (by simp), h1a, one_mul]
      have hdc : ∑ χ : DirichletCharacter ℂ q, (χ (a : ZMod q))⁻¹ * Sψ χ =
          (∑ χ : DirichletCharacter ℂ q, (χ (a : ZMod q))⁻¹ * (Sψ χ - Sψ χ.primitiveCharacter)) +
            ∑ χ : DirichletCharacter ℂ q, (χ (a : ZMod q))⁻¹ * Sψ χ.primitiveCharacter := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      change (1 / (Nat.totient q : ℂ)) * (∑ χ : DirichletCharacter ℂ q, (χ (a : ZMod q))⁻¹ * Sψ χ) - _ = _
      rw [hdc, hpr]; field_simp [hphi_c]; ring
    have hb_imp : ‖∑ χ : DirichletCharacter ℂ q,
        (χ (a : ZMod q))⁻¹ * (Sψ χ - Sψ χ.primitiveCharacter)‖ ≤
        (Nat.totient q : ℝ) * (4 * (Real.log X) ^ (2 : ℕ)) :=
      ((norm_sum_le _ _).trans (Finset.sum_le_sum (g := fun _ => 4 * (Real.log X) ^ (2 : ℕ)) fun χ _ => by
        rw [norm_mul, hnorm_inv_eq χ hcop, one_mul]
        exact norm_dyadic_sub_primitive_le hX16 (hqM.trans hMX14) χ)).trans (le_of_eq (by simp [hcard_char q]))
    have hb_1 : ‖Sψ (1 : DirichletCharacter ℂ q).primitiveCharacter - (X : ℂ)‖ ≤
        X * Real.exp (-3 * α * u) := by
      rw [hS1_prim, ← ofReal_sub, norm_real, Real.norm_eq_abs]; exact (hLP_bd X hX₂).1
    have hnorm := congr_arg norm hdiff_c
    rw [norm_real, Real.norm_eq_abs, norm_mul, norm_div, norm_one, Complex.norm_natCast] at hnorm
    rw [hnorm]
    have htot := (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add hb_imp hb_1)) (hexc a hcop hqM))
    calc (1 / (Nat.totient q : ℝ)) * _
        ≤ (1 / (Nat.totient q : ℝ)) * ((Nat.totient q : ℝ) * (4 * (Real.log X) ^ (2 : ℕ)) +
            (Nat.totient q : ℝ) * (X * Real.exp (-3 * α * u))) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = X * Real.exp (-3 * α * u) + 4 * (Real.log X) ^ (2 : ℕ) := by field_simp [hphi_pos.ne']; ring
  have hcard_ne1 : ∀ (q : ℕ) [NeZero q],
      (((Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1)).card : ℝ) =
        (Nat.totient q : ℝ) - 1 := fun q _ => by
    have hc : (Finset.univ : Finset (DirichletCharacter ℂ q)).card =
        (Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1)).card + 1 := by
      conv_lhs => rw [show (Finset.univ : Finset (DirichletCharacter ℂ q)) =
        insert 1 (Finset.univ.filter (· ≠ 1)) by ext χ; simp [em]]
      rw [Finset.card_insert_of_notMem (by simp)]
    have htot : (Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1)).card + 1 = Nat.totient q := hc.symm.trans (Finset.card_univ.trans (hcard_char q))
    have : ((Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1)).card : ℝ) + 1 = (Nat.totient q : ℝ) := by exact_mod_cast htot
    linarith
  have hcond_mem : ∀ {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}, χ ≠ 1 → q ≤ M →
      χ.conductor ∈ Finset.Icc 2 M := fun {q} _ {χ} hne hqM =>
    Finset.mem_Icc.mpr ⟨by
      have := χ.conductor_ne_zero
      have : χ.conductor ≠ 1 := fun hc => hne (by
        have hsub : ∀ (c : ℕ) (_ : c = 1) (ψ : DirichletCharacter ℂ c), ψ = 1 := by
          rintro _ rfl ψ; refine MulChar.ext fun x => ?_
          simp [Subsingleton.elim x 1]
        have hch := DirichletCharacter.changeLevel_primitiveCharacter χ
        rw [hsub _ hc χ.primitiveCharacter, map_one] at hch; exact hch.symm)
      omega, (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) χ.conductor_dvd_level).trans hqM⟩
  rcases (hLP_bd X hX₂).2 with hclean_all |
    ⟨d₁, hd₁_nz, hd₁_mem, χ₁, E₁, hχ₁_prim, hχ₁_sq, hE₁_0, hE₁_X, hχ₁_dyad, hrest_dyad⟩
  · exact ⟨0, Or.inl rfl, fun _ => 0, fun _ => by simp [hXpos.le], fun _ _ _ => rfl,
      hap_master 0 (fun _ => 0) fun {q} _ a hcop hqM => by
        simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, add_zero]
        refine ((norm_sum_le _ _).trans (Finset.sum_le_sum (g := fun _ => X * Real.exp (-3 * α * u))
          fun χ hχ => ?_)).trans (by simp [hcard_ne1 q])
        rw [norm_mul, hnorm_inv_eq χ hcop, one_mul]
        have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
        exact hclean_all χ.conductor (hcond_mem (Finset.mem_filter.mp hχ).2 hqM)
          χ.primitiveCharacter (χ.primitiveCharacter_isPrimitive)⟩
  · have : NeZero d₁ := hd₁_nz
    have hd₁_lo : max D₀ 1 + 1 ≤ d₁ := (Finset.mem_Icc.mp hd₁_mem).1
    have hd₁_gt : D₀ < d₁ := lt_of_le_of_lt (le_max_left D₀ 1) (Nat.lt_of_succ_le hd₁_lo)
    have hd₁_gt1 : 1 < d₁ := lt_of_le_of_lt (le_max_right D₀ 1) (Nat.lt_of_succ_le hd₁_lo)
    refine ⟨d₁, Or.inr hd₁_gt, fun a => (χ₁ (a : ZMod d₁)).re * E₁,
      fun a => by rw [abs_mul, abs_of_nonneg hE₁_0]; exact (mul_le_of_le_one_left hE₁_0
        ((Complex.abs_re_le_norm _).trans (χ₁.norm_le_one _))).trans hE₁_X,
      fun a b hab => by have he : (a : ZMod d₁) = (b : ZMod d₁) := (ZMod.natCast_eq_natCast_iff a b d₁).mpr hab; dsimp only; rw [he],
      hap_master d₁ (fun a => (χ₁ (a : ZMod d₁)).re * E₁) fun {q} _ a hcop hqM => by
        simp only [ne_eq, NeZero.ne d₁, not_false_eq_true, true_and]
        split_ifs with hdvd
        · set χs : DirichletCharacter ℂ q := DirichletCharacter.changeLevel hdvd χ₁
          have hχs_mem : χs ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h1 => hd₁_gt1.ne'
              (by have hc : χs.conductor = d₁ := (χ₁.conductor_changeLevel hdvd).trans hχ₁_prim
                  rw [h1, DirichletCharacter.conductor_one] at hc; exact hc.symm)⟩
          have hterm : (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
                (χ (a : ZMod q))⁻¹ * Sψ χ.primitiveCharacter) +
              (((χ₁ (a : ZMod d₁)).re * E₁ : ℝ) : ℂ) =
              ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
                ((χ (a : ZMod q))⁻¹ * Sψ χ.primitiveCharacter +
                  if χ = χs then ((χ₁ (a : ZMod d₁)).re : ℂ) * (E₁ : ℂ) else 0) := by
            rw [ofReal_mul]; simp [Finset.sum_add_distrib, hχs_mem]
          rw [hterm]
          refine ((norm_sum_le _ _).trans (Finset.sum_le_sum (g := fun _ => X * Real.exp (-3 * α * u))
            fun χ hχ => ?_)).trans (by simp [hcard_ne1 q])
          have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
          by_cases heq : χ = χs
          · subst heq
            obtain ⟨hc, hp⟩ := (eq_changeLevel_iff_primitive hdvd hχ₁_prim χs).mp rfl
            have hS : Sψ χs.primitiveCharacter = Sψ χ₁ := by
              have hcast : ∀ (d' : ℕ) (ψ' : DirichletCharacter ℂ d') (e : d' = d₁), Sψ (e ▸ ψ') = Sψ ψ' := by rintro _ _ rfl; rfl
              rw [← hp, hcast _ _ hc]
            rw [if_pos rfl, quadratic_char_inv_eq_re hdvd hχ₁_sq hcop, hS, ← mul_add, norm_mul]
            refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans hχ₁_dyad
            rw [norm_real, Real.norm_eq_abs]; exact (Complex.abs_re_le_norm _).trans (χ₁.norm_le_one _)
          · rw [if_neg heq, add_zero, norm_mul, hnorm_inv_eq χ hcop, one_mul]
            exact hrest_dyad χ.conductor (hcond_mem (Finset.mem_filter.mp hχ).2 hqM)
              χ.primitiveCharacter (χ.primitiveCharacter_isPrimitive)
              fun hex => heq ((eq_changeLevel_iff_primitive hdvd hχ₁_prim χ).mpr hex)
        · rw [add_zero]
          refine ((norm_sum_le _ _).trans (Finset.sum_le_sum (g := fun _ => X * Real.exp (-3 * α * u))
            fun χ hχ => ?_)).trans (by simp [hcard_ne1 q])
          have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
          rw [norm_mul, hnorm_inv_eq χ hcop, one_mul]
          exact hrest_dyad χ.conductor (hcond_mem (Finset.mem_filter.mp hχ).2 hqM)
            χ.primitiveCharacter (χ.primitiveCharacter_isPrimitive)
            fun ⟨hc, _⟩ => hdvd (hc ▸ χ.conductor_dvd_level)⟩
end
section
open scoped BigOperators
private def unitGroupSet (n : ℕ) : Set ℕ :=
  {m : ℕ | Nonempty ((ZMod m)ˣ ≃* Multiplicative (ZMod 2 × ZMod (2 * n)))}
private noncomputable def unitGroupMult (n : ℕ) : ℕ := Set.ncard (unitGroupSet n)
private lemma zmod_units_prime_mulEquiv {p : ℕ} (hp : p.Prime) :
    Nonempty ((ZMod p)ˣ ≃* Multiplicative (ZMod (p - 1))) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p - 1) := ⟨Nat.ne_of_gt (Nat.sub_pos_of_lt hp.one_lt)⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 :=
    (orderOf_eq_card_of_forall_mem_zpowers hg).trans
      (Nat.card_eq_fintype_card.trans (ZMod.card_units p))
  let φ : Multiplicative (ZMod (p - 1)) →* (ZMod p)ˣ :=
    { toFun := fun x => g ^ (Multiplicative.toAdd x).val
      map_one' := by change g ^ (0 : ZMod (p - 1)).val = 1; simp
      map_mul' := fun x y => by
        change g ^ (Multiplicative.toAdd x + Multiplicative.toAdd y).val = _
        have hp1 := pow_mod_orderOf g ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val)
        rw [hord] at hp1; rw [ZMod.val_add, hp1, pow_add] }
  refine ⟨(MulEquiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).2 ⟨fun x y h => ?_,
    by simp [ZMod.card_units p]⟩)).symm⟩
  have he := pow_eq_pow_iff_modEq.1 h
  rw [hord, Nat.ModEq, Nat.mod_eq_of_lt (ZMod.val_lt _), Nat.mod_eq_of_lt (ZMod.val_lt _)] at he
  exact Multiplicative.toAdd.injective (ZMod.val_injective (p - 1) he)
private def zmodProdAddEquiv {a b : ℕ} (hab : Nat.Coprime a b) :
    Multiplicative (ZMod (a * b)) ≃* Multiplicative (ZMod a × ZMod b) :=
  AddEquiv.toMultiplicative (ZMod.chineseRemainder hab).toAddEquiv
private lemma semiprime_mem_unitGroupSet {d₁ d₂ : ℕ} (hd₁ : Odd d₁)
    (hcop : Nat.Coprime d₁ d₂) (hne : d₁ ≠ d₂)
    (hp₁ : (2 * d₁ + 1).Prime) (hp₂ : (2 * d₂ + 1).Prime) :
    (2 * d₁ + 1) * (2 * d₂ + 1) ∈ unitGroupSet (d₁ * d₂) ∧
      2 * ((2 * d₁ + 1) * (2 * d₂ + 1)) ∈ unitGroupSet (d₁ * d₂) := by
  have hpcop := hp₁.coprime_iff_not_dvd.2 fun h =>
    (show 2 * d₁ + 1 ≠ 2 * d₂ + 1 by omega) ((Nat.prime_dvd_prime_iff_eq hp₁ hp₂).1 h)
  obtain ⟨e₁⟩ := zmod_units_prime_mulEquiv hp₁
  obtain ⟨e₂⟩ := zmod_units_prime_mulEquiv hp₂
  have h2d₁ : Nat.Coprime 2 d₁ := hd₁.coprime_two_left
  have e₁' : (ZMod (2 * d₁ + 1))ˣ ≃* Multiplicative (ZMod 2 × ZMod d₁) :=
    ((Nat.add_sub_cancel _ 1) ▸ e₁).trans (zmodProdAddEquiv h2d₁)
  have hs₂ : 2 * d₂ + 1 - 1 = 2 * d₂ := Nat.add_sub_cancel _ 1
  have e₂' : (ZMod (2 * d₂ + 1))ˣ ≃* Multiplicative (ZMod (2 * d₂)) := hs₂ ▸ e₂
  have e_mid : Multiplicative (ZMod d₁ × ZMod (2 * d₂)) ≃*
      Multiplicative (ZMod (2 * (d₁ * d₂))) :=
    (mul_left_comm d₁ 2 d₂) ▸ (zmodProdAddEquiv (h2d₁.symm.mul_right hcop)).symm
  have ep : (ZMod ((2 * d₁ + 1) * (2 * d₂ + 1)))ˣ ≃*
      Multiplicative (ZMod 2 × ZMod (2 * (d₁ * d₂))) :=
    (((Units.mapEquiv (ZMod.chineseRemainder hpcop).toMulEquiv).trans MulEquiv.prodUnits).trans
      (e₁'.prodCongr e₂')).trans
      (((((MulEquiv.prodMultiplicative _ _).prodCongr (MulEquiv.refl _)).trans MulEquiv.prodAssoc).trans
        ((MulEquiv.refl _).prodCongr ((MulEquiv.prodMultiplicative _ _).symm.trans e_mid))).trans
        (MulEquiv.prodMultiplicative _ _).symm)
  have h2o : Nat.Coprime 2 ((2 * d₁ + 1) * (2 * d₂ + 1)) :=
    (Nat.prime_two.coprime_iff_not_dvd.2 (by omega)).mul_right
      (Nat.prime_two.coprime_iff_not_dvd.2 (by omega))
  exact ⟨⟨ep⟩, ⟨(((Units.mapEquiv (ZMod.chineseRemainder h2o).toMulEquiv).trans
    MulEquiv.prodUnits).trans MulEquiv.uniqueProd).trans ep⟩⟩
private lemma odd_le_totient_sq : ∀ u : ℕ, 0 < u → Odd u → u ≤ (Nat.totient u) ^ 2 := fun u => by
  induction u using Nat.strong_induction_on with | h u ih =>
  intro hu hodd
  rcases eq_or_ne u 1 with rfl | hu1
  · simp
  · obtain ⟨q, hq, hqu⟩ := Nat.exists_prime_and_dvd hu1
    have hq3 : 3 ≤ q := lt_of_le_of_ne hq.two_le fun e => by rcases hodd with ⟨t, ht⟩; rw [← e] at hqu; omega
    set j := u.factorization q
    have hj : 1 ≤ j := hq.factorization_pos_of_dvd hu.ne' hqu
    set w := u / q ^ j
    have hue : u = q ^ j * w := (Nat.mul_div_cancel' (Nat.ordProj_dvd u q)).symm
    have hwp : 0 < w := Nat.pos_of_ne_zero fun h0 => hu.ne' (by rw [hue, h0, mul_zero])
    have hqj : q ^ j ≤ (Nat.totient (q ^ j)) ^ 2 := by
      conv_lhs => rw [← Nat.sub_add_cancel hj, pow_succ]
      rw [Nat.totient_prime_pow hq hj, mul_pow]
      exact Nat.mul_le_mul (by rw [sq]; exact Nat.le_mul_of_pos_right _ (pow_pos hq.pos _))
        (by have h1 : 2 ≤ q - 1 := by omega
            have h2 : q ≤ 2 * (q - 1) := by omega
            nlinarith only [h1, h2])
    rw [hue, Nat.totient_mul ((Nat.coprime_ordCompl hq hu.ne').pow_left j), mul_pow]
    exact Nat.mul_le_mul hqj (ih w (hue ▸ lt_mul_of_one_lt_left hwp
      (one_lt_pow₀ hq.one_lt (Nat.one_le_iff_ne_zero.mp hj))) hwp
      (hodd.of_dvd_nat ⟨q ^ j, by rw [hue, mul_comm]⟩))
private lemma unitGroupSet_finite {n : ℕ} (hn : 1 ≤ n) : (unitGroupSet n).Finite := by
  refine (Set.finite_Icc 1 (32 * n ^ 2)).subset fun m ⟨e⟩ => ?_
  have : NeZero (2 * n) := ⟨by omega⟩
  have hc : Nat.card (ZMod m)ˣ = 4 * n := by
    rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, Fintype.card_multiplicative,
      Fintype.card_prod, ZMod.card, ZMod.card]; ring
  have hmp : 0 < m := Nat.pos_of_ne_zero fun h0 => by
    subst h0; have : Nat.card (ZMod 0)ˣ = 2 := by change Nat.card ℤˣ = 2; simp
    omega
  have : NeZero m := ⟨hmp.ne'⟩
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient] at hc
  set k := m.factorization 2; set r := m / 2 ^ k
  have hme : m = 2 ^ k * r := (Nat.mul_div_cancel' (Nat.ordProj_dvd m 2)).symm
  have hcop : Nat.Coprime (2 ^ k) r := (Nat.coprime_ordCompl Nat.prime_two hmp.ne').pow_left k
  have hrp : 0 < r := Nat.pos_of_ne_zero fun h0 => hmp.ne' (by rw [hme, h0, mul_zero])
  have hro : Odd r := Nat.odd_iff.mpr (by_contra fun he => by
    rcases Nat.eq_zero_or_pos k with hk0 | hkp
    · have := Nat.prime_two.factorization_pos_of_dvd hmp.ne'
        (by rw [hme, hk0, pow_zero, one_mul]; omega : 2 ∣ m); omega
    · have := hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_pow_self 2 hkp.ne') (show 2 ∣ r by omega); omega)
  have h2k : 2 ^ k ≤ 2 * (Nat.totient (2 ^ k)) ^ 2 := by
    rcases k with _ | k'
    · simp
    · rw [Nat.totient_prime_pow Nat.prime_two (Nat.succ_pos k'), Nat.succ_sub_one,
        show 2 - 1 = 1 from rfl, mul_one,
        pow_succ', sq]
      exact Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right _ (pow_pos zero_lt_two k'))
  have hm2 : m ≤ 2 * m.totient ^ 2 := by
    rw [hme, Nat.totient_mul hcop, mul_pow, ← mul_assoc]
    exact Nat.mul_le_mul h2k (odd_le_totient_sq r hrp hro)
  exact ⟨hmp, by rw [hc] at hm2; linarith only [hm2]⟩
private lemma two_mul_card_le_unitGroupMult {n : ℕ} (hn : 1 ≤ n) (S : Finset (ℕ × ℕ))
    (hS : ∀ x ∈ S, x.1 < x.2 ∧ Odd x.1 ∧ Nat.Coprime x.1 x.2 ∧
      (2 * x.1 + 1).Prime ∧ (2 * x.2 + 1).Prime ∧ x.1 * x.2 = n) :
    2 * S.card ≤ unitGroupMult n := by
  let f₁ : ℕ × ℕ → ℕ := fun x => (2 * x.1 + 1) * (2 * x.2 + 1)
  let f₂ : ℕ × ℕ → ℕ := fun x => 2 * f₁ x
  have hi₁ : Set.InjOn f₁ S := fun x hx y hy hxy => by
    obtain ⟨xl, _, _, px₁, _, _⟩ := hS x hx; obtain ⟨yl, _, _, py₁, py₂, _⟩ := hS y hy
    have h1 : 2 * x.1 + 1 = 2 * y.1 + 1 := (px₁.dvd_mul.1 ⟨2 * x.2 + 1, hxy.symm⟩).elim
      (Nat.prime_dvd_prime_iff_eq px₁ py₁).1 fun h => absurd hxy.symm (ne_of_lt (by
        have e := (Nat.prime_dvd_prime_iff_eq px₁ py₂).1 h
        dsimp only [f₁]; rw [← e, mul_comm (2 * y.1 + 1)]
        exact Nat.mul_lt_mul_of_pos_left (by omega) px₁.pos))
    dsimp only [f₁] at hxy; rw [h1] at hxy
    exact Prod.ext (by omega) (by have := Nat.eq_of_mul_eq_mul_left py₁.pos hxy; omega)
  have hdj : Disjoint (S.image f₁) (S.image f₂) := Finset.disjoint_left.2 fun _ a b => by
    rcases Finset.mem_image.1 a with ⟨x, _, rfl⟩; rcases Finset.mem_image.1 b with ⟨y, _, e⟩
    have ho : f₁ x % 2 = 1 := by dsimp only [f₁]; rw [Nat.mul_mod]; norm_num
    dsimp only [f₂] at e; omega
  rw [show 2 * S.card = (S.image f₁ ∪ S.image f₂).card by
      rw [Finset.card_union_of_disjoint hdj, Finset.card_image_of_injOn hi₁,
        Finset.card_image_of_injOn fun _ a _ b e =>
          hi₁ a b (Nat.eq_of_mul_eq_mul_left zero_lt_two e), two_mul],
    ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard (fun m hm => ?_) (unitGroupSet_finite hn)
  rcases Finset.mem_union.1 hm with h | h <;>
    (rcases Finset.mem_image.1 h with ⟨x, hx, rfl⟩
     obtain ⟨a, b, c, d, e, rfl⟩ := hS x hx
     first | exact (semiprime_mem_unitGroupSet b c a.ne d e).1
           | exact (semiprime_mem_unitGroupSet b c a.ne d e).2)
private lemma brun_pure_sieve_bounds (F : Finset ℕ) (m : ℕ) :
    (∑ E ∈ F.powerset.filter (fun E => E.card ≤ 2 * m + 1), (-1 : ℝ) ^ E.card ≤
      if F = ∅ then 1 else 0) ∧
    ((if F = ∅ then 1 else 0) ≤
      ∑ E ∈ F.powerset.filter (fun E => E.card ≤ 2 * m), (-1 : ℝ) ^ E.card) := by
  have halt : ∀ u K : ℕ, ∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * (Nat.choose (u + 1) j : ℝ) =
      (-1 : ℝ) ^ K * (Nat.choose u K : ℝ) := fun u K => by
    induction K with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, Nat.cast_add, pow_succ]; ring
  have hse : ∀ K : ℕ, ∑ E ∈ F.powerset.filter (fun E => E.card ≤ K), (-1 : ℝ) ^ E.card =
      ∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * (Nat.choose F.card j : ℝ) := fun K => by
    rw [show F.powerset.filter (fun E => E.card ≤ K) =
        (Finset.range (K + 1)).biUnion F.powersetCard by
          ext E; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
            Finset.mem_range, Finset.mem_powersetCard, Nat.lt_succ_iff]
          exact ⟨fun ⟨a, b⟩ => ⟨E.card, b, a, rfl⟩, fun ⟨_, b, a, e⟩ => ⟨a, e ▸ b⟩⟩,
      Finset.sum_biUnion fun _ _ _ _ h => Finset.disjoint_left.2 fun _ a b =>
        h ((Finset.mem_powersetCard.1 a).2.symm.trans (Finset.mem_powersetCard.1 b).2)]
    exact Finset.sum_congr rfl fun j _ =>
      (Finset.sum_congr rfl fun _ h => by rw [(Finset.mem_powersetCard.1 h).2]).trans
        (by simp [Finset.card_powersetCard, mul_comm])
  by_cases hF : F = ∅
  · subst hF; simp [Finset.filter_singleton]
  · obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero
      (Finset.card_ne_zero.2 (Finset.nonempty_iff_ne_empty.2 hF))
    simp only [hF, ↓reduceIte, hse, hu, halt, Odd.neg_one_pow ⟨m, rfl⟩,
      Even.neg_one_pow ⟨m, two_mul m⟩, one_mul, neg_one_mul]
    exact ⟨neg_nonpos.mpr (Nat.cast_nonneg _), Nat.cast_nonneg _⟩
private lemma mul_sum_powersetCard_succ (S : Finset ℕ) (f : ℕ → ℝ) (j : ℕ) :
    ((j + 1 : ℕ) : ℝ) * ∑ E ∈ S.powersetCard (j + 1), (∏ p ∈ E, f p) =
      ∑ A ∈ S.powersetCard j, (∏ p ∈ A, f p) * ∑ q ∈ S \ A, f q := by
  have hl : ((j + 1 : ℕ) : ℝ) * ∑ E ∈ S.powersetCard (j + 1), (∏ p ∈ E, f p) =
      ∑ E ∈ S.powersetCard (j + 1), ∑ q ∈ E, (∏ p ∈ E.erase q, f p) * f q := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun E hE => ?_
    rw [Finset.sum_congr rfl fun q hq => by rw [mul_comm, Finset.mul_prod_erase _ _ hq],
      Finset.sum_const, (Finset.mem_powersetCard.1 hE).2, nsmul_eq_mul]
  rw [hl, Finset.sum_sigma', Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _, Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ => (⟨x.1.erase x.2, x.2⟩ : (_ : Finset ℕ) × ℕ))
    (fun x hx => let ⟨hE, hq⟩ := Finset.mem_sigma.1 hx
      let ⟨hs, hc⟩ := Finset.mem_powersetCard.1 hE
      Finset.mem_sigma.2 ⟨Finset.mem_powersetCard.2 ⟨(Finset.erase_subset _ _).trans hs,
        by rw [Finset.card_erase_of_mem hq, hc, Nat.add_sub_cancel]⟩,
        Finset.mem_sdiff.2 ⟨hs hq, Finset.notMem_erase _ _⟩⟩)
    (fun ⟨E₁, q₁⟩ h₁ ⟨E₂, q₂⟩ h₂ he => by
      have hq : q₁ = q₂ := eq_of_heq (Sigma.mk.inj he).2; subst hq
      exact Sigma.ext (by rw [← Finset.insert_erase (Finset.mem_sigma.1 h₁).2,
        ← Finset.insert_erase (Finset.mem_sigma.1 h₂).2, (Sigma.mk.inj he).1]) HEq.rfl)
    (fun ⟨A, q⟩ hy => let ⟨hA, hq⟩ := Finset.mem_sigma.1 hy
      let ⟨hs, hc⟩ := Finset.mem_powersetCard.1 hA; let ⟨hqS, hqA⟩ := Finset.mem_sdiff.1 hq
      ⟨⟨insert q A, q⟩, Finset.mem_sigma.2 ⟨Finset.mem_powersetCard.2
        ⟨Finset.insert_subset_iff.2 ⟨hqS, hs⟩, by rw [Finset.card_insert_of_notMem hqA, hc]⟩,
        Finset.mem_insert_self _ _⟩, by simp [Finset.erase_insert hqA]⟩) fun _ _ => rfl
private lemma sum_powersetCard_prod_le (S : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ p ∈ S, 0 ≤ f p) (k : ℕ) :
    ∑ E ∈ S.powersetCard k, (∏ p ∈ E, f p) ≤ (∑ p ∈ S, f p) ^ k / (k.factorial : ℝ) := by
  rw [le_div_iff₀ (Nat.cast_pos.2 (Nat.factorial_pos k))]
  induction k with
  | zero => simp
  | succ j ih =>
    have hs : ((j + 1 : ℕ) : ℝ) * ∑ E ∈ S.powersetCard (j + 1), (∏ p ∈ E, f p) ≤
        (∑ q ∈ S, f q) * ∑ A ∈ S.powersetCard j, (∏ p ∈ A, f p) := by
      rw [mul_sum_powersetCard_succ, Finset.mul_sum]; refine Finset.sum_le_sum fun A hA => ?_
      rw [mul_comm (∑ q ∈ S, f q)]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun q hq _ => hf q hq)
        (Finset.prod_nonneg fun p hp => hf p ((Finset.mem_powersetCard.1 hA).1 hp))
    rw [Nat.factorial_succ, Nat.cast_mul, ← mul_assoc, mul_comm _ ((j + 1 : ℕ) : ℝ), pow_succ']
    exact ((mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _)).trans_eq (mul_assoc _ _ _)).trans
      (mul_le_mul_of_nonneg_left ih (Finset.sum_nonneg hf))
private lemma sum_powersetCard_prod_ge (S : Finset ℕ) (f : ℕ → ℝ) (ε : ℝ)
    (hf : ∀ p ∈ S, 0 ≤ f p ∧ f p ≤ ε) (hε : 0 ≤ ε) (s : ℕ)
    (hs : (s : ℝ) * ε ≤ ∑ p ∈ S, f p) :
    (∑ p ∈ S, f p - (s : ℝ) * ε) ^ s / (s.factorial : ℝ) ≤
      ∑ E ∈ S.powersetCard s, (∏ p ∈ E, f p) := by
  rw [div_le_iff₀ (Nat.cast_pos.2 (Nat.factorial_pos s))]
  induction s with
  | zero => simp
  | succ j ih =>
    have hc : ((j + 1 : ℕ) : ℝ) * ε = (j : ℝ) * ε + ε := by push_cast; ring
    have hb : 0 ≤ ∑ p ∈ S, f p - ((j + 1 : ℕ) : ℝ) * ε := sub_nonneg.mpr hs
    rw [Nat.factorial_succ, Nat.cast_mul, ← mul_assoc, mul_comm _ ((j + 1 : ℕ) : ℝ),
      mul_sum_powersetCard_succ, pow_succ']
    refine ((mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hb (by linarith only [hc, hε]) j).trans
      (ih (by linarith only [hs, hc, hε]))) hb).trans_eq
      (by rw [← mul_assoc, mul_comm _ (∑ A ∈ _, _), Finset.sum_mul])).trans
      (mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun A hA =>
        mul_le_mul_of_nonneg_left ?_
          (Finset.prod_nonneg fun p hp => (hf p ((Finset.mem_powersetCard.1 hA).1 hp)).1))
        (Nat.cast_nonneg _))
    rcases Finset.mem_powersetCard.1 hA with ⟨hsub, hcard⟩
    have hsp := (Finset.sum_sdiff (f := f) hsub).symm
    have hAl : ∑ p ∈ A, f p ≤ (j : ℝ) * ε :=
      (Finset.sum_le_sum (g := fun _ => ε) fun p hp => (hf p (hsub hp)).2).trans_eq (by simp [hcard])
    linarith only [hsp, hAl, hc, hε]
private lemma brun_euler_product_approx (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ 3 ≤ p)
    (K : ℕ) (hH_bound : 2 * Real.exp 1 * (∑ p ∈ P, (1 : ℝ) / ((p - 1 : ℕ) : ℝ)) ≤ (K : ℝ) + 1) :
    |(∑ E ∈ P.powerset.filter (fun E => E.card ≤ K),
        (-1 : ℝ) ^ E.card / (Nat.totient (∏ p ∈ E, p) : ℝ)) -
      ∏ p ∈ P, (1 - (1 : ℝ) / ((p - 1 : ℕ) : ℝ))| ≤ 2 * ((1 : ℝ) / 2) ^ (K + 1) := by
  classical
  let f : ℕ → ℝ := fun p => (1 : ℝ) / ((p - 1 : ℕ) : ℝ)
  have hf_nn : ∀ p ∈ P, 0 ≤ f p := fun _ _ => one_div_nonneg.mpr (Nat.cast_nonneg _)
  have htot : ∀ {E : Finset ℕ}, E ⊆ P → (1 : ℝ) / (Nat.totient (∏ p ∈ E, p) : ℝ) = ∏ p ∈ E, f p :=
    fun {E} => E.cons_induction (by simp) fun q A hqA ih hE => by
      have hqp := (hP q (hE (Finset.mem_cons_self q A))).1
      have hAP : A ⊆ P := fun _ hx => hE (Finset.mem_cons.2 (Or.inr hx))
      rw [Finset.prod_cons, Finset.prod_cons, Nat.totient_mul (Nat.coprime_prod_right_iff.2
          fun p hp => hqp.coprime_iff_not_dvd.2 fun hd =>
            hqA ((Nat.prime_dvd_prime_iff_eq hqp (hP p (hAP hp)).1).1 hd ▸ hp)),
        Nat.totient_prime hqp, Nat.cast_mul, ← one_div_mul_one_div, ih hAP]
  have hfull : ∀ Q : Finset ℕ, ∏ p ∈ Q, (1 - f p) =
      ∑ E ∈ Q.powerset, (-1 : ℝ) ^ E.card * ∏ p ∈ E, f p := fun Q => by
    induction Q using Finset.induction_on with
    | empty => simp
    | @insert q A hqA ih =>
      have hn : ∀ {B}, B ∈ A.powerset → q ∉ B := fun hB h => hqA (Finset.mem_powerset.1 hB h)
      rw [Finset.prod_insert hqA, ih, Finset.powerset_insert,
        Finset.sum_union (Finset.disjoint_left.2 fun _ h1 h2 => by
          rcases Finset.mem_image.1 h2 with ⟨B, _, rfl⟩
          exact hqA (Finset.mem_powerset.1 h1 (Finset.mem_insert_self q B))),
        Finset.sum_image fun B₁ h1 B₂ h2 e => by
          simpa [Finset.erase_insert (hn h1), Finset.erase_insert (hn h2)] using
            congrArg (·.erase q) e,
        show (∑ B ∈ A.powerset, (-1 : ℝ) ^ (insert q B).card * ∏ p ∈ insert q B, f p) =
          (-f q) * ∑ B ∈ A.powerset, (-1 : ℝ) ^ B.card * ∏ p ∈ B, f p by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun B hB => by
            rw [Finset.card_insert_of_notMem (hn hB), Finset.prod_insert (hn hB), pow_succ]; ring]
      ring
  rw [Finset.sum_congr rfl fun E hE => by
        rw [div_eq_mul_one_div, htot (Finset.mem_powerset.1 (Finset.mem_filter.1 hE).1)],
    hfull P, ← Finset.sum_filter_add_sum_filter_not P.powerset (fun E => E.card ≤ K),
    sub_add_cancel_left, abs_neg]
  set H := ∑ p ∈ P, f p
  have hhalf : ∀ k : ℕ, K + 1 ≤ k → H ^ k / (k.factorial : ℝ) ≤ ((1 : ℝ) / 2) ^ k := fun k hk => by
    have hf1 := Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
    rw [show Real.exp (k : ℝ) = (Real.exp 1) ^ k by rw [← Real.exp_nat_mul, mul_one],
      div_le_iff₀ (Nat.cast_pos.2 (Nat.factorial_pos k))] at hf1
    have hHe : H ≤ (1 / 2) * ((k : ℝ) / Real.exp 1) := by
      rw [mul_div_assoc', le_div_iff₀ (Real.exp_pos 1)]
      have hkr : (K : ℝ) + 1 ≤ k := by exact_mod_cast hk
      linarith only [hH_bound, hkr]
    have hfk : ((k : ℝ) / Real.exp 1) ^ k / (k.factorial : ℝ) ≤ 1 :=
      (div_le_one (Nat.cast_pos.2 (Nat.factorial_pos k))).mpr
        (by rw [div_pow, div_le_iff₀ (pow_pos (Real.exp_pos 1) k), mul_comm]; exact hf1)
    exact ((div_le_div_of_nonneg_right (pow_le_pow_left₀ (Finset.sum_nonneg hf_nn) hHe k)
      (Nat.cast_nonneg _)).trans_eq (by rw [mul_pow, mul_div_assoc])).trans
      (mul_le_of_le_one_right (pow_nonneg (by norm_num) k) hfk)
  refine (((Finset.abs_sum_le_sum_abs _ _).trans_eq
    (show _ = ∑ k ∈ Finset.Icc (K + 1) P.card, ∑ E ∈ P.powersetCard k, ∏ p ∈ E, f p by
      rw [show P.powerset.filter (fun E => ¬ E.card ≤ K) =
        (Finset.Icc (K + 1) P.card).biUnion P.powersetCard by
          ext E; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
            Finset.mem_Icc, Finset.mem_powersetCard, not_le, Nat.lt_iff_add_one_le]
          exact ⟨fun ⟨a, b⟩ => ⟨E.card, ⟨b, Finset.card_le_card a⟩, a, rfl⟩,
            fun ⟨_, ⟨b, _⟩, a, e⟩ => ⟨a, e ▸ b⟩⟩,
        Finset.sum_biUnion fun _ _ _ _ h => Finset.disjoint_left.2 fun _ a b =>
          h ((Finset.mem_powersetCard.1 a).2.symm.trans (Finset.mem_powersetCard.1 b).2)]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun E hE => by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg
          (Finset.prod_nonneg fun p hp => hf_nn p ((Finset.mem_powersetCard.1 hE).1 hp))])).trans
    (Finset.sum_le_sum (s := Finset.Icc (K + 1) P.card) (g := fun k : ℕ => ((1 : ℝ) / 2) ^ k)
      fun k hk => (sum_powersetCard_prod_le P f hf_nn k).trans
        (hhalf k (Finset.mem_Icc.1 hk).1))).trans ?_
  by_cases hle : K + 1 ≤ P.card
  · rw [show (∑ k ∈ Finset.Icc (K + 1) P.card, ((1 : ℝ) / 2) ^ k) =
      ((1 : ℝ) / 2) ^ (K + 1) * ∑ j ∈ Finset.range (P.card - (K + 1) + 1), ((1 : ℝ) / 2) ^ j by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun k _ => k - (K + 1))
          (fun k hk => Finset.mem_range.2 (by have := (Finset.mem_Icc.1 hk).2; omega))
          (fun a ha b hb e => by
            have := (Finset.mem_Icc.1 ha).1; have := (Finset.mem_Icc.1 hb).1; omega)
          (fun j hj => ⟨K + 1 + j, Finset.mem_Icc.2
            ⟨by omega, by have := Finset.mem_range.1 hj; omega⟩, by omega⟩)
          fun k hk => by rw [← pow_add, Nat.add_sub_of_le (Finset.mem_Icc.1 hk).1],
      geom_sum_eq (by norm_num : (1 : ℝ) / 2 ≠ 1), mul_comm]
    exact mul_le_mul_of_nonneg_right (by
      have h0 : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ (P.card - (K + 1) + 1) := pow_nonneg (by norm_num) _
      norm_num; linarith only [h0]) (pow_nonneg (by norm_num) _)
  · rw [Finset.Icc_eq_empty hle, Finset.sum_empty]; positivity
private lemma sum_inv_sq_gt_le (S : Finset ℕ) {z : ℕ} (hz : 1 ≤ z) (hS : ∀ q ∈ S, z < q) :
    ∑ q ∈ S, (1 : ℝ) / ((q : ℝ) ^ 2) ≤ 1 / (z : ℝ) := by
  by_cases hemp : S = ∅
  · subst hemp; simp
  · let M : ℕ := S.max' (Finset.nonempty_iff_ne_empty.2 hemp)
    have hMS : ∀ q ∈ S, q ≤ M := fun q hq => Finset.le_max' S q hq
    have hzM : z < M := hS M (Finset.max'_mem S _)
    have hterm : ∀ n : ℕ, 2 ≤ n →
        (1 : ℝ) / ((n : ℝ) ^ 2) ≤ 1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ) := by
      intro n hn
      have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      rw [hn1, show 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) = 1 / (((n : ℝ) - 1) * (n : ℝ)) by
        field_simp; ring]
      exact one_div_le_one_div_of_le (mul_pos hn1_pos hn_pos) (by nlinarith)
    have htele : ∀ K : ℕ, z ≤ K →
        ∑ n ∈ Finset.Ioc z K, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) =
          1 / (z : ℝ) - 1 / (K : ℝ) := by
      intro K hK
      induction K with
      | zero => omega
      | succ j ih =>
        rcases eq_or_lt_of_le hK with heq | hgt
        · have : z = j + 1 := heq; subst this; simp
        · rw [Finset.sum_Ioc_succ_top (by omega : z ≤ j), ih (by omega), Nat.add_sub_cancel]
          ring
    calc ∑ q ∈ S, (1 : ℝ) / ((q : ℝ) ^ 2)
        ≤ ∑ n ∈ Finset.Ioc z M, (1 : ℝ) / ((n : ℝ) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun q hq => Finset.mem_Ioc.2 ⟨hS q hq, hMS q hq⟩) (fun _ _ _ => by positivity)
      _ ≤ ∑ n ∈ Finset.Ioc z M, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) :=
          Finset.sum_le_sum fun n hn => hterm n (by have := (Finset.mem_Ioc.1 hn).1; omega)
      _ = 1 / (z : ℝ) - 1 / (M : ℝ) := htele M hzM.le
      _ ≤ 1 / (z : ℝ) := by
          have : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
          linarith
private lemma sum_inv_pred_sq_le (F : Finset ℕ) (hF : ∀ x ∈ F, 20000 < x) :
    ∑ x ∈ F, (1 : ℝ) / (((x - 1 : ℕ) : ℝ) ^ 2) ≤ 1 / 19999 := by
  classical
  have hinj : Set.InjOn (fun x : ℕ => x - 1) (F : Set ℕ) := by
    intro a ha b hb hab
    have h1 := hF a (Finset.mem_coe.mp ha)
    have h2 := hF b (Finset.mem_coe.mp hb)
    dsimp only at hab; omega
  rw [← Finset.sum_image (f := fun m : ℕ => (1 : ℝ) / ((m : ℝ) ^ 2)) hinj]
  exact (sum_inv_sq_gt_le _ (z := 19999) (by norm_num) fun m hm => by rcases Finset.mem_image.mp hm with ⟨x, hx, rfl⟩; have := hF x hx; omega).trans (by norm_num)
private lemma prod_primes_properties (F : Finset ℕ) (hF : ∀ p ∈ F, p.Prime ∧ 3 ≤ p) :
    Odd (∏ p ∈ F, p) ∧ 0 < ∏ p ∈ F, p ∧
      (∀ q : ℕ, q.Prime → (q ∣ ∏ p ∈ F, p ↔ q ∈ F)) ∧
      Nat.totient (∏ p ∈ F, p) = ∏ p ∈ F, (p - 1) ∧
      Squarefree (∏ p ∈ F, p) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨odd_one, Nat.one_pos, fun q hq => ?_, by simp, squarefree_one⟩
    simp [hq.not_dvd_one]
  | @insert a A ha ih =>
    have haP := hF a (Finset.mem_insert_self a A)
    obtain ⟨hodd, hpos, hdvd, htot, hsqf⟩ := ih fun p hp => hF p (Finset.mem_insert_of_mem hp)
    have ha_odd : Odd a := haP.1.odd_of_ne_two (by omega)
    have hcop : Nat.Coprime a (∏ p ∈ A, p) :=
      haP.1.coprime_iff_not_dvd.mpr fun h => ha ((hdvd a haP.1).mp h)
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    refine ⟨ha_odd.mul hodd, Nat.mul_pos haP.1.pos hpos, fun q hq => ?_,
      by rw [Nat.totient_mul hcop, Nat.totient_prime haP.1, htot],
      (Nat.squarefree_mul hcop).mpr ⟨haP.1.squarefree, hsqf⟩⟩
    rw [hq.dvd_mul, hdvd q hq, Finset.mem_insert, Nat.prime_dvd_prime_iff_eq hq haP.1]
private lemma coprime_of_no_common_prime {a b : ℕ}
    (h : ∀ q : ℕ, q.Prime → q ∣ a → q ∣ b → False) : Nat.Coprime a b := by
  by_contra hnc
  obtain ⟨q, hq, h1⟩ := Nat.exists_prime_and_dvd (show Nat.gcd a b ≠ 1 from hnc)
  exact h q hq (h1.trans (Nat.gcd_dvd_left a b)) (h1.trans (Nat.gcd_dvd_right a b))
private lemma prod_dvd_of_primes {F : Finset ℕ} {m : ℕ}
    (hF : ∀ p ∈ F, p.Prime) (hm : ∀ p ∈ F, p ∣ m) : (∏ p ∈ F, p) ∣ m := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
    rw [Finset.prod_insert ha]
    have haP := hF a (Finset.mem_insert_self a A)
    have hcop : Nat.Coprime a (∏ p ∈ A, p) :=
      Nat.coprime_prod_right_iff.mpr fun b hb =>
        haP.coprime_iff_not_dvd.mpr fun h =>
          ha (((Nat.prime_dvd_prime_iff_eq haP (hF b (Finset.mem_insert_of_mem hb))).mp h) ▸ hb)
    exact hcop.mul_dvd_of_dvd_of_dvd (hm a (Finset.mem_insert_self a A))
      (ih (fun b hb => hF b (Finset.mem_insert_of_mem hb))
        (fun b hb => hm b (Finset.mem_insert_of_mem hb)))
private lemma exists_R0 :
    ∃ R : ℕ, Odd R ∧ 0 < R ∧ (∀ q : ℕ, q.Prime → (q ∣ R ↔ 3 ≤ q ∧ q ≤ 20000)) ∧ Squarefree R := by
  let S : Finset ℕ := (Finset.Icc 3 20000).filter Nat.Prime
  have h := prod_primes_properties S fun r hr => by
    rcases Finset.mem_filter.mp hr with ⟨hI, hp⟩
    exact ⟨hp, (Finset.mem_Icc.mp hI).1⟩
  refine ⟨∏ r ∈ S, r, h.1, h.2.1, fun q hq => (h.2.2.1 q hq).trans ?_, h.2.2.2.2⟩
  simp only [S, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun ⟨h1, _⟩ => h1, fun h1 => ⟨h1, hq⟩⟩
private noncomputable def R0 : ℕ := Classical.choose exists_R0
private lemma R0_props :
    Odd R0 ∧ 0 < R0 ∧ (∀ q : ℕ, q.Prime → (q ∣ R0 ↔ 3 ≤ q ∧ q ≤ 20000)) ∧ Squarefree R0 :=
  Classical.choose_spec exists_R0
private lemma exists_baseResidue :
    ∃ b : ℕ, b ≡ 3 [MOD 4] ∧ b ≡ 2 [MOD R0] ∧ Nat.Coprime b (4 * R0) := by
  have hcop : Nat.Coprime 4 R0 :=
    (show (4 : ℕ) = 2 ^ 2 by norm_num) ▸ Nat.Coprime.pow_left 2 R0_props.1.coprime_two_left
  let cr := Nat.chineseRemainder hcop 3 2; let b := cr.val; obtain ⟨hb4, hbR⟩ := cr.property
  refine ⟨b, hb4, hbR, ?_⟩
  have hc4 : Nat.Coprime b 4 := (by rw [Nat.Coprime, hb4.gcd_eq]; norm_num)
  have hcR : Nat.Coprime b R0 := (by rw [Nat.Coprime, hbR.gcd_eq]; exact R0_props.1.coprime_two_left)
  exact hc4.mul_right hcR
private noncomputable def baseResidue : ℕ := Classical.choose exists_baseResidue
private lemma baseResidue_spec :
    baseResidue ≡ 3 [MOD 4] ∧ baseResidue ≡ 2 [MOD R0] ∧ Nat.Coprime baseResidue (4 * R0) :=
  Classical.choose_spec exists_baseResidue
private lemma exists_crtMod {w : ℕ} (hcop : Nat.Coprime (4 * R0) w) :
    ∃ a : ℕ, Nat.Coprime a (4 * R0 * w) ∧
      ∀ n : ℕ, n ≡ a [MOD 4 * R0 * w] ↔ n ≡ baseResidue [MOD 4 * R0] ∧ n ≡ 1 [MOD w] := by
  let cr := Nat.chineseRemainder hcop baseResidue 1; let a := cr.val; obtain ⟨ha1, ha2⟩ := cr.property
  have hc1 : Nat.Coprime a (4 * R0) := (by rw [Nat.Coprime, ha1.gcd_eq]; exact baseResidue_spec.2.2)
  have hc2 : Nat.Coprime a w := (by rw [Nat.Coprime, ha2.gcd_eq]; exact Nat.coprime_one_left w)
  refine ⟨a, hc1.mul_right hc2, fun n => ?_⟩
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hcop]
  exact ⟨fun ⟨x, y⟩ => ⟨x.trans ha1, y.trans ha2⟩,
    fun ⟨x, y⟩ => ⟨x.trans ha1.symm, y.trans ha2.symm⟩⟩
private noncomputable def crtMod (w : ℕ) (hcop : Nat.Coprime (4 * R0) w) : ℕ :=
  Classical.choose (exists_crtMod hcop)
private lemma crtMod_spec {w : ℕ} (hcop : Nat.Coprime (4 * R0) w) :
    Nat.Coprime (crtMod w hcop) (4 * R0 * w) ∧
      (∀ n : ℕ, n ≡ crtMod w hcop [MOD 4 * R0 * w] ↔
        n ≡ baseResidue [MOD 4 * R0] ∧ n ≡ 1 [MOD w]) :=
  Classical.choose_spec (exists_crtMod hcop)
private lemma exceptional_dichotomy (d₁ : ℕ) (hd₁ : d₁ = 0 ∨ 4 * R0 < d₁) :
    ∃ p₁ p₂ : ℕ,
      (∀ w : ℕ, Odd w → Squarefree w → (∀ q : ℕ, q.Prime → q ∣ w → 20000 < q ∧ q ≠ p₁ ∧ q ≠ p₂) →
        ¬ (d₁ ≠ 0 ∧ d₁ ∣ 4 * R0 * w)) ∧
      (∀ r w : ℕ, r.Prime → 20000 < r → Odd w → Squarefree w → ¬ (r ∣ w) →
        (∀ q : ℕ, q.Prime → q ∣ w → 20000 < q ∧ q ≠ p₁ ∧ q ≠ p₂) →
        (¬ (d₁ ≠ 0 ∧ d₁ ∣ 4 * R0 * (r * w))) ∨ (d₁ ≠ 0 ∧ r = p₁ ∧ d₁ ∣ 4 * R0 * p₁)) := by
  classical
  have hval_good : ∀ u : ℕ, Odd u → Squarefree u → (∀ q : ℕ, q.Prime → q ∣ u → 20000 < q) →
      d₁ ≠ 0 → d₁ ∣ 4 * R0 * u →
      d₁.factorization 2 ≤ 2 ∧ ∀ p : ℕ, p.Prime → p ≠ 2 → d₁.factorization p ≤ 1 := by
    intro u hu_odd hu_sqf hu_gt hd₁0 hdvd
    have hR0 := R0_props
    have hu0 : u ≠ 0 := fun h => by subst h; simp at hu_odd
    have hR00 : R0 ≠ 0 := hR0.2.1.ne'
    have h4R0u_ne : 4 * R0 * u ≠ 0 := by positivity
    have hRu_odd : Odd (R0 * u) := hR0.1.mul hu_odd
    have hcopRu : Nat.Coprime R0 u := coprime_of_no_common_prime fun q hq h1 h2 =>
      by have := (hR0.2.2.1 q hq).mp h1; have := hu_gt q hq h2; omega
    have hRu_sqf : Squarefree (R0 * u) := (Nat.squarefree_mul hcopRu).mpr ⟨hR0.2.2.2, hu_sqf⟩
    have hle := (Nat.factorization_le_iff_dvd hd₁0 h4R0u_ne).mpr hdvd
    refine ⟨(hle 2).trans ?_, fun p hp hp2 => (hle p).trans ?_⟩
    · rw [mul_assoc, Nat.factorization_mul (by norm_num) (by positivity), Finsupp.add_apply,
        show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.factorization_pow, Finsupp.smul_apply,
        Nat.Prime.factorization_self Nat.prime_two, smul_eq_mul, mul_one,
        Nat.factorization_eq_zero_of_not_dvd (fun h => by obtain ⟨k, hk⟩ := hRu_odd; omega)]
    · rw [mul_assoc, Nat.factorization_mul (by norm_num) (by positivity), Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (fun h : p ∣ 4 => hp2 ((Nat.prime_dvd_prime_iff_eq hp
          Nat.prime_two).mp (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from h)))), zero_add]
      by_contra hgt
      have h2dvd : p ^ 2 ∣ R0 * u := (Nat.pow_le_pow_right hp.pos (show 2 ≤ (R0 * u).factorization p by omega) |> fun _ =>
        Nat.dvd_trans (Nat.pow_dvd_pow p (show 2 ≤ (R0 * u).factorization p by omega)) (Nat.ordProj_dvd (R0 * u) p))
      exact hp.not_isUnit (hRu_sqf p (by rwa [sq] at h2dvd))
  by_cases hgood : d₁ ≠ 0 ∧ d₁.factorization 2 ≤ 2 ∧
      ∀ p : ℕ, p.Prime → p ≠ 2 → d₁.factorization p ≤ 1
  · obtain ⟨hd₁0, hv2, hvodd⟩ := hgood
    have hd₁_gt : 4 * R0 < d₁ := hd₁.resolve_left hd₁0
    let G : Finset ℕ := d₁.primeFactors.filter (fun p => 20000 < p)
    have hG_ne : G.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hemp
      have hR0_pos : 0 < R0 := R0_props.2.1
      have hR0_ne : R0 ≠ 0 := hR0_pos.ne'
      have hdvd_4R0 : d₁ ∣ 4 * R0 := by
        rw [← Nat.factorization_le_iff_dvd hd₁0 (Nat.mul_ne_zero (by norm_num) hR0_ne)]
        intro p
        by_cases hp : p ∈ d₁.primeFactors
        · have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
          have hple : p ≤ 20000 := by
            by_contra hgt
            have : p ∈ G := Finset.mem_filter.mpr ⟨hp, by omega⟩
            rw [hemp] at this; exact Finset.notMem_empty p this
          rw [Nat.factorization_mul (by norm_num) hR0_ne, Finsupp.add_apply]
          by_cases hp2 : p = 2
          · subst hp2
            have h4f : (4 : ℕ).factorization 2 = 2 := by
              rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.factorization_pow, Finsupp.smul_apply,
                Nat.Prime.factorization_self Nat.prime_two, smul_eq_mul, mul_one]
            omega
          · have hp3 : 3 ≤ p := by have := hpp.two_le; omega
            have hpR : 1 ≤ R0.factorization p :=
              hpp.factorization_pos_of_dvd hR0_ne ((R0_props.2.2.1 p hpp).mpr ⟨hp3, hple⟩)
            have := hvodd p hpp hp2; omega
        · rw [Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])]; exact Nat.zero_le _
      exact absurd (Nat.le_of_dvd (Nat.mul_pos (by norm_num) hR0_pos) hdvd_4R0) (by omega)
    have hprime_dvd_4R0 : ∀ p : ℕ, p.Prime → 20000 < p → ¬ (p ∣ 4 * R0) := by
      intro p hp hpgt hd
      rcases hp.dvd_mul.mp hd with h4 | hR
      · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
          (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from h4)); omega
      · have := (R0_props.2.2.1 p hp).mp hR; omega
    by_cases hG2 : 2 ≤ G.card
    · obtain ⟨p₁, hp₁G, p₂, hp₂G, hp12⟩ := Finset.one_lt_card.mp (show 1 < G.card by omega)
      rcases Finset.mem_filter.mp hp₁G with ⟨hp₁f, hp₁gt⟩
      rcases Finset.mem_filter.mp hp₂G with ⟨hp₂f, hp₂gt⟩
      have hp₁p := Nat.prime_of_mem_primeFactors hp₁f
      have hp₂p := Nat.prime_of_mem_primeFactors hp₂f
      have hp₁d := Nat.dvd_of_mem_primeFactors hp₁f
      have hp₂d := Nat.dvd_of_mem_primeFactors hp₂f
      refine ⟨p₁, p₂, fun w _ _ hw ⟨_, hdvd⟩ =>
        (hw p₁ hp₁p ((hp₁p.dvd_mul.mp (hp₁d.trans hdvd)).resolve_left
          (hprime_dvd_4R0 p₁ hp₁p hp₁gt))).2.1 rfl,
        fun r w hr _ _ _ _ hw => Or.inl fun ⟨_, hdvd⟩ => ?_⟩
      by_cases hr1 : r = p₁
      · rcases hp₂p.dvd_mul.mp ((hp₂p.dvd_mul.mp (hp₂d.trans hdvd)).resolve_left
          (hprime_dvd_4R0 p₂ hp₂p hp₂gt)) with h2r | h2w
        · exact hp12 (hr1.symm.trans ((Nat.prime_dvd_prime_iff_eq hp₂p hr).mp h2r).symm)
        · exact (hw p₂ hp₂p h2w).2.2 rfl
      · rcases hp₁p.dvd_mul.mp ((hp₁p.dvd_mul.mp (hp₁d.trans hdvd)).resolve_left
          (hprime_dvd_4R0 p₁ hp₁p hp₁gt)) with h1r | h1w
        · exact hr1 ((Nat.prime_dvd_prime_iff_eq hp₁p hr).mp h1r).symm
        · exact (hw p₁ hp₁p h1w).2.1 rfl
    · obtain ⟨p₁, hGp₁⟩ := Finset.card_eq_one.mp (show G.card = 1 by have := hG_ne.card_pos; omega)
      have hp₁G : p₁ ∈ G := by rw [hGp₁]; exact Finset.mem_singleton_self p₁
      rcases Finset.mem_filter.mp hp₁G with ⟨hp₁f, hp₁gt⟩
      have hp₁p := Nat.prime_of_mem_primeFactors hp₁f
      have hp₁d := Nat.dvd_of_mem_primeFactors hp₁f
      have hd₁_dvd_base : d₁ ∣ 4 * R0 * p₁ := by
        have hbase_ne : 4 * R0 * p₁ ≠ 0 := by have := R0_props.2.1; have := hp₁p.pos; positivity
        rw [← Nat.factorization_le_iff_dvd hd₁0 hbase_ne]
        intro p
        by_cases hpf : p ∈ d₁.primeFactors
        · have hpp := Nat.prime_of_mem_primeFactors hpf
          by_cases hp2 : p = 2
          · subst hp2
            have h4 : 2 ≤ (4 * R0 * p₁).factorization 2 := by
              rw [mul_assoc, Nat.factorization_mul (by norm_num) (by
                have := R0_props.2.1; have := hp₁p.pos; positivity), Finsupp.add_apply,
                show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.factorization_pow, Finsupp.smul_apply,
                Nat.Prime.factorization_self Nat.prime_two, smul_eq_mul, mul_one]; omega
            omega
          · have hpdvd : p ∣ 4 * R0 * p₁ := by
              by_cases hgt : 20000 < p
              · have hpG : p ∈ G := Finset.mem_filter.mpr ⟨hpf, hgt⟩
                rw [hGp₁, Finset.mem_singleton] at hpG; subst hpG; exact dvd_mul_left p _
              · exact (dvd_mul_of_dvd_right ((R0_props.2.2.1 p hpp).mpr
                  ⟨by have := hpp.two_le; omega, by omega⟩) 4).trans (dvd_mul_right _ p₁)
            exact (hvodd p hpp hp2).trans (hpp.factorization_pos_of_dvd hbase_ne hpdvd)
        · rw [Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])]; exact Nat.zero_le _
      refine ⟨p₁, 0, fun w _ _ hw ⟨_, hdvd⟩ =>
        (hw p₁ hp₁p ((hp₁p.dvd_mul.mp (hp₁d.trans hdvd)).resolve_left
          (hprime_dvd_4R0 p₁ hp₁p hp₁gt))).2.1 rfl,
        fun r w hr _ _ _ _ hw => ?_⟩
      by_cases hr1 : r = p₁
      · exact Or.inr ⟨hd₁0, hr1, hd₁_dvd_base⟩
      · refine Or.inl fun ⟨_, hdvd⟩ => ?_
        rcases hp₁p.dvd_mul.mp ((hp₁p.dvd_mul.mp (hp₁d.trans hdvd)).resolve_left
          (hprime_dvd_4R0 p₁ hp₁p hp₁gt)) with h1r | h1w
        · exact hr1 ((Nat.prime_dvd_prime_iff_eq hp₁p hr).mp h1r).symm
        · exact (hw p₁ hp₁p h1w).2.1 rfl
  · refine ⟨0, 0, fun w hw1 hw2 hw3 ⟨hd0, hdvd⟩ =>
      hgood ⟨hd0, hval_good w hw1 hw2 (fun q hq h => (hw3 q hq h).1) hd0 hdvd⟩,
      fun r w hr hrgt hw1 hw2 hrw hw3 => Or.inl fun ⟨hd0, hdvd⟩ => ?_⟩
    have hcop : Nat.Coprime r w := hr.coprime_iff_not_dvd.mpr hrw
    exact hgood ⟨hd0, hval_good (r * w) ((hr.odd_of_ne_two (by omega)).mul hw1)
      ((Nat.squarefree_mul hcop).mpr ⟨hr.squarefree, hw2⟩)
      (fun q hq h => by
        rcases hq.dvd_mul.mp h with h1 | h2
        · have := (Nat.prime_dvd_prime_iff_eq hq hr).mp h1; omega
        · exact (hw3 q hq h2).1) hd0 hdvd⟩
private lemma euler_sieve_bounds {Q : Finset ℕ} {μ : ℝ} {s : ℕ}
    (hQ : ∀ ℓ ∈ Q, ℓ.Prime ∧ 20000 < ℓ) (hμ_nn : 0 ≤ μ)
    (hμ_hi : ∑ ℓ ∈ Q, (1 : ℝ) / ((ℓ - 1 : ℕ) : ℝ) ≤ μ)
    (hμ_lo : μ - 1 / 4 ≤ ∑ ℓ ∈ Q, (1 : ℝ) / ((ℓ - 1 : ℕ) : ℝ))
    (hs_lo : 3 * μ + 4 ≤ (s : ℝ)) :
    (∏ ℓ ∈ Q, (1 - (1 : ℝ) / ((ℓ - 1 : ℕ) : ℝ)) ≤ 2 * Real.exp (-μ)) ∧
    ((1 / 4) * Real.exp (-μ) ≤ ∏ ℓ ∈ Q, (1 - (1 : ℝ) / ((ℓ - 1 : ℕ) : ℝ))) ∧
    (∀ K : ℕ, 2 * s ≤ K → |(∑ T ∈ Q.powerset.filter (fun T => T.card ≤ K),
        (-1 : ℝ) ^ T.card / (Nat.totient (∏ ℓ ∈ T, ℓ) : ℝ)) -
      ∏ ℓ ∈ Q, (1 - (1 : ℝ) / ((ℓ - 1 : ℕ) : ℝ))| ≤ (1 / 16) * Real.exp (-μ)) ∧
    (∀ K : ℕ, ∑ T ∈ Q.powerset.filter (fun T => T.card ≤ K),
      (1 : ℝ) / (Nat.totient (∏ ℓ ∈ T, ℓ) : ℝ) ≤ Real.exp μ) := by
  have hQ3 : ∀ ℓ ∈ Q, ℓ.Prime ∧ 3 ≤ ℓ := fun ℓ hℓ =>
    ⟨(hQ ℓ hℓ).1, le_trans (by norm_num) (hQ ℓ hℓ).2.le⟩
  set H : ℝ := ∑ ℓ ∈ Q, (1 : ℝ) / ((ℓ - 1 : ℕ) : ℝ)
  have he12 : Real.exp (1 / 2) ≤ 2 := le_of_not_gt fun h => not_le_of_gt
    (by nlinarith only [h] : (4 : ℝ) < Real.exp (1 / 2) ^ 2)
    ((by rw [← Real.exp_nat_mul]; norm_num : Real.exp (1 / 2) ^ 2 = Real.exp 1).trans_le
      (Real.exp_one_lt_d9.le.trans (by norm_num)))
  have hub : ∏ ℓ ∈ Q, (1 - (1 : ℝ) / ((ℓ - 1 : ℕ) : ℝ)) ≤ 2 * Real.exp (-μ) :=
    (((Finset.prod_le_prod (fun ℓ hℓ => sub_nonneg.mpr (div_le_one_of_le₀
      (Nat.one_le_cast.mpr (by have := (hQ ℓ hℓ).2; omega)) (Nat.cast_nonneg _))) fun ℓ _ =>
        (by linarith only [Real.add_one_le_exp (-((1 : ℝ) / ((ℓ - 1 : ℕ) : ℝ)))] :
          _ ≤ Real.exp (-((1 : ℝ) / ((ℓ - 1 : ℕ) : ℝ))))).trans_eq
      (by rw [← Real.exp_sum, Finset.sum_neg_distrib])).trans
      (Real.exp_le_exp.mpr (show -H ≤ 1 / 2 + -μ by linarith only [hμ_lo]))).trans
      (by rw [Real.exp_add]; exact mul_le_mul_of_nonneg_right he12 (Real.exp_nonneg _))
  have h1m : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 / 2 → Real.exp (-t - t ^ 2) ≤ 1 - t := fun {t} ht0 ht1 => by
    have hs := Real.sum_le_exp_of_nonneg (add_nonneg ht0 (sq_nonneg t)) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hs; norm_num at hs
    have hp : 1 ≤ (1 - t) * Real.exp (t + t ^ 2) := (show (1 : ℝ) ≤
      (1 - t) * (1 + (t + t ^ 2) + (t + t ^ 2) ^ 2 / 2) by
        rw [show (1 - t) * (1 + (t + t ^ 2) + (t + t ^ 2) ^ 2 / 2) =
          1 + t ^ 2 * (1 - t - t ^ 2 - t ^ 3) / 2 by ring]
        exact le_add_of_nonneg_right (div_nonneg (mul_nonneg (sq_nonneg t)
          (by nlinarith only [ht0, ht1])) zero_le_two)).trans
      (mul_le_mul_of_nonneg_left (by linarith only [hs]) (by linarith only [ht1]))
    have hm := mul_le_mul_of_nonneg_right hp (Real.exp_nonneg (-t - t ^ 2))
    rwa [one_mul, mul_assoc, ← Real.exp_add, show t + t ^ 2 + (-t - t ^ 2) = 0 by ring,
      Real.exp_zero, mul_one] at hm
  have hsq : ∑ ℓ ∈ Q, ((1 : ℝ) / ((ℓ - 1 : ℕ) : ℝ)) ^ 2 ≤ 1 := by
    simpa only [one_div, inv_pow] using
      (sum_inv_pred_sq_le Q fun ℓ hℓ => (hQ ℓ hℓ).2).trans (by norm_num : (1 : ℝ) / 19999 ≤ 1)
  have hlb : (1 / 4) * Real.exp (-μ) ≤ ∏ ℓ ∈ Q, (1 - (1 : ℝ) / ((ℓ - 1 : ℕ) : ℝ)) := by
    have he4 : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
      have := mul_le_mul_of_nonneg_right (Real.exp_one_lt_d9.le.trans (by norm_num : _ ≤ (4 : ℝ)))
        (Real.exp_nonneg (-1))
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this; linarith only [this]
    calc (1 / 4) * Real.exp (-μ) ≤ Real.exp (-1) * Real.exp (-μ) :=
            mul_le_mul_of_nonneg_right he4 (Real.exp_nonneg _)
      _ ≤ Real.exp (-(H + ∑ ℓ ∈ Q, ((1 : ℝ) / ((ℓ - 1 : ℕ) : ℝ)) ^ 2)) := by
            rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hμ_hi, hsq])
      _ = ∏ ℓ ∈ Q, Real.exp (-((1 : ℝ) / ((ℓ - 1 : ℕ) : ℝ)) -
            ((1 : ℝ) / ((ℓ - 1 : ℕ) : ℝ)) ^ 2) := by
            rw [← Real.exp_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
            exact congr_arg Real.exp (Finset.sum_congr rfl fun _ _ => by ring)
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => Real.exp_nonneg _) fun ℓ hℓ =>
            h1m (one_div_nonneg.mpr (Nat.cast_nonneg _)) (one_div_le_one_div_of_le zero_lt_two
              (Nat.cast_le.mpr (show 2 ≤ ℓ - 1 by have := (hQ ℓ hℓ).2; omega)))
  refine ⟨hub, hlb, fun K hK => ?_, fun K => ?_⟩
  · have he3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    have h2K : 2 * (s : ℝ) ≤ K := by exact_mod_cast hK
    refine (brun_euler_product_approx Q hQ3 K
      (by nlinarith only [he3, h2K, hs_lo, hμ_hi, hμ_nn, Real.exp_pos 1])).trans ?_
    have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := (Real.le_log_iff_exp_le zero_lt_two).mpr he12
    have hK9 : 6 * μ + 9 ≤ ((K + 1 : ℕ) : ℝ) := by push_cast; linarith only [h2K, hs_lo]
    have h32 : 2 * Real.exp (-(9 / 2 : ℝ)) ≤ 1 / 16 := by
      have h4 : (32 : ℝ) ≤ Real.exp (9 / 2 : ℝ) := (by norm_num : (32 : ℝ) ≤ (5 / 2 : ℝ) ^ (4 : ℕ)).trans
        ((pow_le_pow_left₀ (by norm_num) (le_trans (by norm_num) Real.exp_one_gt_d9.le) 4).trans
          (by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by norm_num)))
      have hm := mul_le_mul_of_nonneg_right h4 (Real.exp_nonneg (-(9 / 2 : ℝ)))
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hm; linarith only [hm]
    have hkl := mul_le_mul hK9 hl2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by linarith only [hK9, hμ_nn])
    calc 2 * ((1 / 2 : ℝ) ^ (K + 1)) = 2 * Real.exp (-((K + 1 : ℕ) : ℝ) * Real.log 2) := by
            rw [one_div, inv_pow, ← Real.rpow_natCast, Real.rpow_def_of_pos zero_lt_two, ← Real.exp_neg]
            congr 2; ring
      _ ≤ 2 * Real.exp (-((6 * μ + 9) * (1 / 2))) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hkl])) zero_le_two
      _ = (2 * Real.exp (-(9 / 2 : ℝ))) * Real.exp (-3 * μ) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ (1 / 16) * Real.exp (-μ) := mul_le_mul h32
            (Real.exp_le_exp.mpr (by linarith only [hμ_nn])) (Real.exp_nonneg _) (by norm_num)
  · calc ∑ T ∈ Q.powerset.filter (fun T => T.card ≤ K), (1 : ℝ) / (Nat.totient (∏ ℓ ∈ T, ℓ) : ℝ)
        ≤ ∑ T ∈ Q.powerset, ∏ ℓ ∈ T, ((1 : ℝ) / ((ℓ - 1 : ℕ) : ℝ)) :=
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => one_div_nonneg.mpr (Nat.cast_nonneg _)).trans_eq
            (Finset.sum_congr rfl fun T hT => by
              rw [(prod_primes_properties T fun ℓ hℓ => hQ3 ℓ (Finset.mem_powerset.mp hT hℓ)).2.2.2.1,
                Nat.cast_prod]; simp only [one_div, Finset.prod_inv_distrib])
      _ = ∏ ℓ ∈ Q, (1 + (1 : ℝ) / ((ℓ - 1 : ℕ) : ℝ)) := (Finset.prod_one_add _).symm
      _ ≤ ∏ ℓ ∈ Q, Real.exp ((1 : ℝ) / ((ℓ - 1 : ℕ) : ℝ)) :=
          Finset.prod_le_prod (fun _ _ => by positivity) fun ℓ _ => by
            linarith only [Real.add_one_le_exp ((1 : ℝ) / ((ℓ - 1 : ℕ) : ℝ))]
      _ ≤ Real.exp μ := (Real.exp_sum _ _).symm.trans_le (Real.exp_le_exp.mpr hμ_hi)
private lemma sieved_prime_count_bounds {X α μ : ℝ} {d₁ : ℕ} {f₁ : ℕ → ℝ}
    {Q : Finset ℕ} {w₀ s : ℕ}
    (hX16 : 16 ≤ X) (hμ_nn : 0 ≤ μ) (hQ : ∀ ℓ ∈ Q, ℓ.Prime ∧ 20000 < ℓ)
    (hw₀_odd : Odd w₀) (hw₀_pos : 0 < w₀) (hw₀_gt : ∀ q : ℕ, q.Prime → q ∣ w₀ → 20000 < q)
    (hw₀_disj : ∀ ℓ ∈ Q, ¬ (ℓ ∣ w₀))
    (hμ_hi : ∑ ℓ ∈ Q, (1 : ℝ) / ((ℓ - 1 : ℕ) : ℝ) ≤ μ)
    (hμ_lo : μ - 1 / 4 ≤ ∑ ℓ ∈ Q, (1 : ℝ) / ((ℓ - 1 : ℕ) : ℝ))
    (hs_lo : 3 * μ + 4 ≤ (s : ℝ))
    (herr_small : Real.exp (-α * Real.sqrt (Real.log X)) * Real.exp (2 * μ) ≤ 1 / 16)
    (hmod_le : ∀ T : Finset ℕ, T ⊆ Q → T.card ≤ 2 * s + 1 →
      4 * R0 * (w₀ * ∏ ℓ ∈ T, ℓ) ≤ ⌊Real.exp (α * Real.sqrt (Real.log X))⌋₊)
    (hap : ∀ q : ℕ, 1 ≤ q → q ≤ ⌊Real.exp (α * Real.sqrt (Real.log X))⌋₊ →
      ∀ a : ℕ, Nat.Coprime a q →
        |thetaDyadicAP X q a -
            (X - if d₁ ≠ 0 ∧ d₁ ∣ q then f₁ a else 0) / (Nat.totient q : ℝ)| ≤
          (X / (Nat.totient q : ℝ)) * Real.exp (-α * Real.sqrt (Real.log X))) :
    let Aset : Finset ℕ := (Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter fun p =>
      p.Prime ∧ p ≡ baseResidue [MOD 4 * R0] ∧ w₀ ∣ p - 1 ∧ ∀ ℓ ∈ Q, ¬ (ℓ ∣ p - 1)
    ((∀ T : Finset ℕ, T ⊆ Q → T.card ≤ 2 * s + 1 →
        ¬ (d₁ ≠ 0 ∧ d₁ ∣ 4 * R0 * (w₀ * ∏ ℓ ∈ T, ℓ))) →
      (1 / 16) * (X * Real.exp (-μ) /
          (Real.log X * (Nat.totient (4 * R0) : ℝ) * (Nat.totient w₀ : ℝ))) ≤
        (Aset.card : ℝ)) ∧
    ((∀ a : ℕ, |f₁ a| ≤ X) → (∀ a b : ℕ, a ≡ b [MOD d₁] → f₁ a = f₁ b) →
      ((∀ T : Finset ℕ, T ⊆ Q → T.card ≤ 2 * s →
          ¬ (d₁ ≠ 0 ∧ d₁ ∣ 4 * R0 * (w₀ * ∏ ℓ ∈ T, ℓ))) ∨
        (d₁ ≠ 0 ∧ d₁ ∣ 4 * R0 * w₀)) →
      (Aset.card : ℝ) ≤ 5 * (X * Real.exp (-μ) /
          (Real.log X * (Nat.totient (4 * R0) : ℝ) * (Nat.totient w₀ : ℝ)))) := by
  classical
  intro Aset
  have hXp : 0 < X := by linarith only [hX16]
  have hlXp : 0 < Real.log X := Real.log_pos (by linarith only [hX16])
  have hQ3 : ∀ ℓ ∈ Q, ℓ.Prime ∧ 3 ≤ ℓ := fun ℓ hℓ =>
    ⟨(hQ ℓ hℓ).1, le_trans (by norm_num) (hQ ℓ hℓ).2.le⟩
  obtain ⟨hpub, hplb, hsieve, hsabs⟩ := euler_sieve_bounds hQ hμ_nn hμ_hi hμ_lo hs_lo
  have hcop : ∀ {T : Finset ℕ}, T ⊆ Q → Nat.Coprime (4 * R0) (w₀ * ∏ ℓ ∈ T, ℓ) ∧
      Nat.Coprime w₀ (∏ ℓ ∈ T, ℓ) ∧ Nat.totient (4 * R0 * (w₀ * ∏ ℓ ∈ T, ℓ)) =
        Nat.totient (4 * R0) * Nat.totient w₀ * Nat.totient (∏ ℓ ∈ T, ℓ) := fun {T} hT => by
    have hTp := prod_primes_properties T fun ℓ hℓ => hQ3 ℓ (hT hℓ)
    have h4R := (Nat.Coprime.pow_left 2 (hw₀_odd.mul hTp.1).coprime_two_left).mul_left
      (coprime_of_no_common_prime fun q hq h1 h2 => by
        have := (R0_props.2.2.1 q hq).mp h1
        rcases hq.dvd_mul.mp h2 with hw | ht
        · have := hw₀_gt q hq hw; omega
        · have := (hQ q (hT ((hTp.2.2.1 q hq).mp ht))).2; omega)
    have hcw := coprime_of_no_common_prime fun q hq h1 h2 =>
      hw₀_disj q (hT ((hTp.2.2.1 q hq).mp h2)) h1
    exact ⟨h4R, hcw, by rw [Nat.totient_mul h4R, Nat.totient_mul hcw, mul_assoc]⟩
  let aT : Finset ℕ → ℕ := fun T => if hT : T ⊆ Q then crtMod (w₀ * ∏ ℓ ∈ T, ℓ) (hcop hT).1 else 0
  let B := (Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter
    (fun p => p.Prime ∧ p ≡ baseResidue [MOD 4 * R0] ∧ w₀ ∣ p - 1)
  have hswap : ∀ K : ℕ, (∑ p ∈ B, Real.log (p : ℝ) *
      ∑ T ∈ (Q.filter (fun ℓ => ℓ ∣ p - 1)).powerset.filter (fun T => T.card ≤ K), (-1 : ℝ) ^ T.card) =
      ∑ T ∈ Q.powerset.filter (fun T => T.card ≤ K),
        (-1 : ℝ) ^ T.card * thetaDyadicAP X (4 * R0 * (w₀ * ∏ ℓ ∈ T, ℓ)) (aT T) := fun K => by
    trans ∑ p ∈ B, ∑ T ∈ Q.powerset.filter (fun T => T.card ≤ K),
        if ∀ ℓ ∈ T, ℓ ∣ p - 1 then (-1 : ℝ) ^ T.card * Real.log (p : ℝ) else 0
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [show (Q.filter (fun ℓ => ℓ ∣ p - 1)).powerset.filter (fun T => T.card ≤ K) =
        (Q.powerset.filter (fun T => T.card ≤ K)).filter (fun T => ∀ ℓ ∈ T, ℓ ∣ p - 1) by
          ext T; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff]
          exact ⟨fun ⟨h, c⟩ => ⟨⟨fun _ x => (h x).1, c⟩, fun _ x => (h x).2⟩,
            fun ⟨⟨h, c⟩, d⟩ => ⟨fun _ x => ⟨h x, d _ x⟩, c⟩⟩, Finset.sum_filter, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun T hTK => ?_
      have hTQ : T ⊆ Q := Finset.mem_powerset.mp (Finset.mem_filter.mp hTK).1
      obtain ⟨hc1, hc2, _⟩ := hcop hTQ
      rw [show (∑ x ∈ B, if ∀ ℓ ∈ T, ℓ ∣ x - 1 then (-1 : ℝ) ^ T.card * Real.log (x : ℝ) else 0) =
        (-1 : ℝ) ^ T.card * ∑ x ∈ B.filter (fun p => ∀ ℓ ∈ T, ℓ ∣ p - 1), Real.log (x : ℝ) by
          rw [Finset.sum_filter (s := B), Finset.mul_sum]
          exact Finset.sum_congr rfl fun p _ => by split_ifs <;> ring,
        show aT T = crtMod _ hc1 from dif_pos hTQ]
      congr 1; refine Finset.sum_congr ?_ fun _ _ => rfl
      ext p; simp only [B, Finset.mem_filter, (crtMod_spec hc1).2]
      exact ⟨fun ⟨⟨a, hp, b, hw⟩, hl⟩ => ⟨a, hp, b, ((Nat.modEq_iff_dvd' hp.one_lt.le).mpr
          (hc2.mul_dvd_of_dvd_of_dvd hw (prod_dvd_of_primes (fun r hr => (hQ3 r (hTQ hr)).1) hl))).symm⟩,
        fun ⟨a, hp, b, hm⟩ => let hd := (Nat.modEq_iff_dvd' hp.one_lt.le).mp hm.symm
          ⟨⟨a, hp, b, (dvd_mul_right w₀ _).trans hd⟩,
            fun ℓ hℓ => ((Finset.dvd_prod_of_mem _ hℓ).trans (dvd_mul_left _ w₀)).trans hd⟩⟩
  set D : ℝ := (Nat.totient (4 * R0) : ℝ) * (Nat.totient w₀ : ℝ)
  have hDp : 0 < D := mul_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr
    (Nat.mul_pos (by norm_num) R0_props.2.1))) (Nat.cast_pos.mpr (Nat.totient_pos.mpr hw₀_pos))
  have heval : ∀ (K : ℕ) (M0 : ℝ), K ≤ 2 * s + 1 →
      (∀ T : Finset ℕ, T ⊆ Q → T.card ≤ K →
        (X - if d₁ ≠ 0 ∧ d₁ ∣ 4 * R0 * (w₀ * ∏ ℓ ∈ T, ℓ) then f₁ (aT T) else 0) = M0) →
      |(∑ T ∈ Q.powerset.filter (fun T => T.card ≤ K),
          (-1 : ℝ) ^ T.card * thetaDyadicAP X (4 * R0 * (w₀ * ∏ ℓ ∈ T, ℓ)) (aT T)) -
        (M0 / D) * ∑ T ∈ Q.powerset.filter (fun T => T.card ≤ K),
          (-1 : ℝ) ^ T.card / (Nat.totient (∏ ℓ ∈ T, ℓ) : ℝ)| ≤
      (1 / 16) * (X * Real.exp (-μ) / D) := fun K M0 hKle hM0 => by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (g := fun T =>
      (X / D) * (Real.exp (-α * Real.sqrt (Real.log X)) *
        ((1 : ℝ) / (Nat.totient (∏ ℓ ∈ T, ℓ) : ℝ)))) fun T hTK => ?_)).trans_eq
      (by rw [← Finset.mul_sum, ← Finset.mul_sum])).trans ?_
    · rcases Finset.mem_filter.mp hTK with ⟨hTp, hTc⟩
      have hTQ := Finset.mem_powerset.mp hTp
      obtain ⟨hc1, _, hte⟩ := hcop hTQ
      have hbd := hap _ (Nat.succ_le_of_lt (Nat.mul_pos (Nat.mul_pos (by norm_num) R0_props.2.1)
        (Nat.mul_pos hw₀_pos (prod_primes_properties T fun ℓ hℓ => hQ3 ℓ (hTQ hℓ)).2.1)))
        (hmod_le T hTQ (hTc.trans hKle)) (aT T) (by dsimp only [aT]; rw [dif_pos hTQ]; exact (crtMod_spec hc1).1)
      have hqt : (Nat.totient (4 * R0 * (w₀ * ∏ ℓ ∈ T, ℓ)) : ℝ) =
          D * (Nat.totient (∏ ℓ ∈ T, ℓ) : ℝ) := by rw [hte]; dsimp only [D]; push_cast; rfl
      rw [hM0 T hTQ hTc, hqt] at hbd
      set tT : ℝ := (Nat.totient (∏ ℓ ∈ T, ℓ) : ℝ)
      rw [show (-1 : ℝ) ^ T.card * thetaDyadicAP X (4 * R0 * (w₀ * ∏ ℓ ∈ T, ℓ)) (aT T) -
          M0 / D * ((-1 : ℝ) ^ T.card / tT) =
        (-1 : ℝ) ^ T.card * (thetaDyadicAP X (4 * R0 * (w₀ * ∏ ℓ ∈ T, ℓ)) (aT T) -
          M0 / (D * tT)) by ring, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact hbd.trans_eq (by ring)
    · have he := mul_le_mul_of_nonneg_right herr_small (Real.exp_nonneg (-μ))
      rw [mul_assoc, ← Real.exp_add, show 2 * μ + -μ = μ by ring] at he
      exact (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (hsabs K)
        (Real.exp_nonneg _)).trans he) (div_nonneg hXp.le hDp.le)).trans_eq (by ring)
  have hA_eq : Aset = B.filter (fun p => Q.filter (fun ℓ => ℓ ∣ p - 1) = ∅) := by
    ext p; simp only [Aset, B, Finset.mem_filter, Finset.filter_eq_empty_iff, and_assoc]
  have hlp : ∀ p ∈ B, Real.log X ≤ Real.log (p : ℝ) ∧ Real.log (p : ℝ) ≤ 2 * Real.log X :=
    fun p hp => by
      rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1 with ⟨h1, h2⟩
      have hlo := Nat.lt_of_floor_lt h1
      have hhi := (Nat.cast_le.mpr h2).trans (Nat.floor_le (by linarith only [hXp]))
      exact ⟨Real.log_le_log hXp hlo.le, (Real.log_le_log (hXp.trans hlo)
        (by nlinarith only [hhi, hX16] : (p : ℝ) ≤ X ^ 2)).trans_eq (by rw [Real.log_pow]; norm_num)⟩
  have hDrw : Real.log X * (Nat.totient (4 * R0) : ℝ) * (Nat.totient w₀ : ℝ) = Real.log X * D :=
    mul_assoc _ _ _
  refine ⟨fun hno => ?_, fun hf_bd hf_mod hcase => ?_⟩
  · have hsg : ∑ T ∈ Q.powerset.filter (fun T => T.card ≤ 2 * s + 1),
        (-1 : ℝ) ^ T.card * thetaDyadicAP X (4 * R0 * (w₀ * ∏ ℓ ∈ T, ℓ)) (aT T) ≤
        ∑ p ∈ Aset, Real.log (p : ℝ) := by
      rw [← hswap, hA_eq, Finset.sum_filter (s := B)]; refine Finset.sum_le_sum fun p hp => ?_
      have hm := mul_le_mul_of_nonneg_left
        (brun_pure_sieve_bounds (Q.filter (fun ℓ => ℓ ∣ p - 1)) s).1 (hlXp.le.trans (hlp p hp).1)
      split_ifs at hm ⊢ <;> linarith only [hm]
    have hev := (abs_le.mp (heval (2 * s + 1) X le_rfl fun T a b => by rw [if_neg (hno T a b), sub_zero])).1
    have h1 : (X / D) * ((3 / 16) * Real.exp (-μ)) ≤
        (X / D) * ∑ T ∈ Q.powerset.filter (fun T => T.card ≤ 2 * s + 1),
          (-1 : ℝ) ^ T.card / (Nat.totient (∏ ℓ ∈ T, ℓ) : ℝ) :=
      mul_le_mul_of_nonneg_left (by linarith only [(abs_le.mp (hsieve (2 * s + 1) (by omega))).1, hplb])
        (div_nonneg hXp.le hDp.le)
    have hcu : ∑ p ∈ Aset, Real.log (p : ℝ) ≤ (Aset.card : ℝ) * (2 * Real.log X) :=
      (Finset.sum_le_sum (g := fun _ => 2 * Real.log X) fun p hp =>
        (hlp p (Finset.mem_filter.mp (hA_eq ▸ hp)).1).2).trans_eq (by simp)
    rw [hDrw, show (1 / 16) * (X * Real.exp (-μ) / (Real.log X * D)) =
      ((1 / 8) * (X * Real.exp (-μ) / D)) / (2 * Real.log X) by ring,
      div_le_iff₀ (mul_pos zero_lt_two hlXp)]
    have hr : (X / D) * ((3 / 16) * Real.exp (-μ)) = (3 / 16) * (X * Real.exp (-μ) / D) := by ring
    linarith only [hsg, hev, h1, hcu, hr]
  · have hsl : ∑ p ∈ Aset, Real.log (p : ℝ) ≤
        ∑ T ∈ Q.powerset.filter (fun T => T.card ≤ 2 * s),
          (-1 : ℝ) ^ T.card * thetaDyadicAP X (4 * R0 * (w₀ * ∏ ℓ ∈ T, ℓ)) (aT T) := by
      rw [← hswap, hA_eq, Finset.sum_filter (s := B)]; refine Finset.sum_le_sum fun p hp => ?_
      have hm := mul_le_mul_of_nonneg_left
        (brun_pure_sieve_bounds (Q.filter (fun ℓ => ℓ ∣ p - 1)) s).2 (hlXp.le.trans (hlp p hp).1)
      split_ifs at hm ⊢ <;> linarith only [hm]
    obtain ⟨M0, hM0n, hM0l, hM0e⟩ : ∃ M0 : ℝ, 0 ≤ M0 ∧ M0 ≤ 2 * X ∧
        ∀ T : Finset ℕ, T ⊆ Q → T.card ≤ 2 * s →
          (X - if d₁ ≠ 0 ∧ d₁ ∣ 4 * R0 * (w₀ * ∏ ℓ ∈ T, ℓ) then f₁ (aT T) else 0) = M0 := by
      rcases hcase with hno | ⟨hd0, hdv⟩
      · exact ⟨X, hXp.le, by linarith only [hXp], fun T a b => by rw [if_neg (hno T a b), sub_zero]⟩
      · obtain ⟨fa, fb⟩ := abs_le.mp (hf_bd (aT ∅))
        refine ⟨X - f₁ (aT ∅), by linarith only [fb], by linarith only [fa], fun T hTQ _ => ?_⟩
        rw [if_pos ⟨hd0, hdv.trans ⟨∏ ℓ ∈ T, ℓ, by ring⟩⟩]; congr 1
        refine hf_mod _ _ (Nat.ModEq.of_dvd hdv ?_)
        have hs' : ∀ {U : Finset ℕ} (hU : U ⊆ Q),
            aT U ≡ baseResidue [MOD 4 * R0] ∧ aT U ≡ 1 [MOD w₀] := fun {U} hU => by
          have h := ((crtMod_spec (hcop hU).1).2 (aT U)).mp
            (by dsimp only [aT]; rw [dif_pos hU])
          exact ⟨h.1, Nat.ModEq.of_dvd (dvd_mul_right w₀ _) h.2⟩
        rw [← Nat.modEq_and_modEq_iff_modEq_mul (by simpa using (hcop (Finset.empty_subset Q)).1)]
        exact ⟨(hs' hTQ).1.trans (hs' (Finset.empty_subset Q)).1.symm,
          (hs' hTQ).2.trans (hs' (Finset.empty_subset Q)).2.symm⟩
    have hev := (abs_le.mp (heval (2 * s) M0 (by omega) hM0e)).2
    have hts : ∑ T ∈ Q.powerset.filter (fun T => T.card ≤ 2 * s),
        (-1 : ℝ) ^ T.card / (Nat.totient (∏ ℓ ∈ T, ℓ) : ℝ) ≤ (33 / 16) * Real.exp (-μ) := by
      linarith only [(abs_le.mp (hsieve (2 * s) le_rfl)).2, hpub]
    have h1 := (mul_le_mul_of_nonneg_left hts (div_nonneg hM0n hDp.le)).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hM0l hDp.le) (by positivity))
    have hcl : (Aset.card : ℝ) * Real.log X ≤ ∑ p ∈ Aset, Real.log (p : ℝ) :=
      (by simp : (Aset.card : ℝ) * Real.log X = ∑ _ ∈ Aset, Real.log X).trans_le
        (Finset.sum_le_sum fun p hp => (hlp p (Finset.mem_filter.mp (hA_eq ▸ hp)).1).1)
    rw [hDrw, show 5 * (X * Real.exp (-μ) / (Real.log X * D)) =
      (5 * (X * Real.exp (-μ) / D)) / Real.log X by ring, le_div_iff₀ hlXp]
    have hr : (2 * X / D) * ((33 / 16) * Real.exp (-μ)) = (33 / 8) * (X * Real.exp (-μ) / D) := by ring
    linarith only [hcl, hsl, hev, h1, hr, div_nonneg (mul_nonneg hXp.le (Real.exp_nonneg (-μ))) hDp.le]
private lemma card_high_omega_le (P : Finset ℕ) (hP : ∀ ℓ ∈ P, ℓ.Prime ∧ 3 ≤ ℓ) (N m : ℕ) :
    (16 : ℝ) ^ m *
      (((Finset.Icc 1 N).filter (fun n => m ≤ (P.filter (· ∣ n)).card)).card : ℝ) ≤
    (N : ℝ) * Real.exp (15 * ∑ ℓ ∈ P, (1 : ℝ) / ((ℓ - 1 : ℕ) : ℝ)) := by
  classical
  set U := (Finset.Icc 1 N).filter (fun n => m ≤ (P.filter (· ∣ n)).card)
  have h16 : ∀ n ∈ U, (16 : ℝ) ^ m ≤
      ∑ A ∈ P.powerset, if (∀ ℓ ∈ A, ℓ ∣ n) then (15 : ℝ) ^ A.card else 0 := fun n hn => by
    calc (16 : ℝ) ^ m ≤ (16 : ℝ) ^ (P.filter (· ∣ n)).card :=
          pow_le_pow_right₀ (by norm_num) (Finset.mem_filter.mp hn).2
      _ = ∏ _ℓ ∈ P.filter (· ∣ n), (1 + (15 : ℝ)) := by rw [Finset.prod_const]; norm_num
      _ = ∑ A ∈ (P.filter (· ∣ n)).powerset, (15 : ℝ) ^ A.card := by
          rw [Finset.prod_one_add]
          exact Finset.sum_congr rfl fun A _ => by rw [Finset.prod_const]
      _ = _ := by
          have hfeq : (P.filter (· ∣ n)).powerset = P.powerset.filter (fun A => ∀ ℓ ∈ A, ℓ ∣ n) := by
            ext A; simp only [Finset.mem_powerset, Finset.mem_filter]
            exact ⟨fun h => ⟨fun _ hx => (Finset.mem_filter.mp (h hx)).1,
                fun _ hx => (Finset.mem_filter.mp (h hx)).2⟩,
              fun ⟨h1, h2⟩ _ hx => Finset.mem_filter.mpr ⟨h1 hx, h2 _ hx⟩⟩
          rw [hfeq, Finset.sum_filter]
  have hdvd_card : ∀ A : Finset ℕ, A ⊆ P →
      (((Finset.Icc 1 N).filter (fun n => ∀ ℓ ∈ A, ℓ ∣ n)).card : ℝ) ≤
        (N : ℝ) / (∏ ℓ ∈ A, (ℓ : ℝ)) := fun A hA => by
    set d := ∏ ℓ ∈ A, ℓ
    have hd_pos : 0 < d := (prod_primes_properties A fun ℓ hℓ => hP ℓ (hA hℓ)).2.1
    have hsub : (Finset.Icc 1 N).filter (fun n => ∀ ℓ ∈ A, ℓ ∣ n) ⊆
        (Finset.Icc 1 (N / d)).image (fun k => d * k) := fun n hn => by
      rcases Finset.mem_filter.mp hn with ⟨hI, hall⟩
      rcases Finset.mem_Icc.mp hI with ⟨hn1, hnN⟩
      rcases prod_dvd_of_primes (fun a ha => (hP a (hA ha)).1) hall
        with ⟨k, rfl⟩
      refine Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨?_,
        (Nat.le_div_iff_mul_le hd_pos).mpr (by rwa [mul_comm])⟩, rfl⟩
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp at hn1
      · exact hk
    have hc : (((Finset.Icc 1 N).filter (fun n => ∀ ℓ ∈ A, ℓ ∣ n)).card : ℝ) ≤
        ((N / d : ℕ) : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
    refine hc.trans ?_
    rw [← Nat.cast_prod, le_div_iff₀ (Nat.cast_pos.mpr hd_pos)]
    exact_mod_cast Nat.div_mul_le_self N d
  calc (16 : ℝ) ^ m * (U.card : ℝ) = ∑ _n ∈ U, (16 : ℝ) ^ m := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ n ∈ U, ∑ A ∈ P.powerset, if (∀ ℓ ∈ A, ℓ ∣ n) then (15 : ℝ) ^ A.card else 0 :=
        Finset.sum_le_sum h16
    _ ≤ ∑ n ∈ Finset.Icc 1 N,
          ∑ A ∈ P.powerset, if (∀ ℓ ∈ A, ℓ ∣ n) then (15 : ℝ) ^ A.card else 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
          Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    _ = ∑ A ∈ P.powerset, (15 : ℝ) ^ A.card *
          (((Finset.Icc 1 N).filter (fun n => ∀ ℓ ∈ A, ℓ ∣ n)).card : ℝ) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun A _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ A ∈ P.powerset, (N : ℝ) * ∏ ℓ ∈ A, ((15 : ℝ) / (ℓ : ℝ)) :=
        Finset.sum_le_sum fun A hA => by
          refine (mul_le_mul_of_nonneg_left (hdvd_card A (Finset.mem_powerset.mp hA))
            (by positivity)).trans (le_of_eq ?_)
          rw [Finset.prod_div_distrib, Finset.prod_const]; ring
    _ = (N : ℝ) * ∏ ℓ ∈ P, (1 + (15 : ℝ) / (ℓ : ℝ)) := by
        rw [← Finset.mul_sum, Finset.prod_one_add]
    _ ≤ (N : ℝ) * ∏ ℓ ∈ P, Real.exp ((15 : ℝ) / ((ℓ - 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun _ _ => by positivity) fun ℓ hℓ => by
          have h3 := (hP ℓ hℓ).2
          have hle : (15 : ℝ) / (ℓ : ℝ) ≤ (15 : ℝ) / ((ℓ - 1 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_left (by norm_num)
              (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr (by omega))
          linarith [Real.add_one_le_exp ((15 : ℝ) / ((ℓ - 1 : ℕ) : ℝ))]) (Nat.cast_nonneg N)
    _ = (N : ℝ) * Real.exp (15 * ∑ ℓ ∈ P, (1 : ℝ) / ((ℓ - 1 : ℕ) : ℝ)) := by
        rw [← Real.exp_sum, Finset.mul_sum]
        congr 2; exact Finset.sum_congr rfl fun _ _ => by ring
private lemma prime_pool_harmonic_of_theta {W₀ : ℝ} (hW₀ : 16 ≤ W₀)
    (hdyad : ∀ W : ℝ, W₀ ≤ W → |thetaDyadicAP W 1 0 - W| ≤ W / 200000)
    {z₀ : ℕ} {y : ℝ} (hz₀ : 20001 ≤ z₀) (hW_z : 1000000 * W₀ * Real.log (2 * W₀) ≤ (z₀ : ℝ))
    (hy : 4 * (z₀ : ℝ) ≤ y) (p₁ p₂ : ℕ) :
    let P := (Finset.Icc z₀ ⌊y⌋₊).filter (fun ℓ => ℓ.Prime ∧ ℓ ≠ p₁ ∧ ℓ ≠ p₂)
    (98 / 100) * (Real.log (Real.log y) - Real.log (Real.log (z₀ : ℝ))) - 5 ≤
        ∑ ℓ ∈ P, (1 : ℝ) / ((ℓ - 1 : ℕ) : ℝ) ∧
      ∑ ℓ ∈ P, (1 : ℝ) / ((ℓ - 1 : ℕ) : ℝ) ≤ (102 / 100) * Real.log (Real.log y) + 5 := by
  classical
  intro P
  let θ : ℝ → ℝ := fun x => ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ)
  set C₀ : ℝ := 2 * W₀ * Real.log (2 * W₀)
  have hlog2W : 1 ≤ Real.log (2 * W₀) := (Real.log_exp 1).symm.trans_le
    (Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by linarith only [hW₀])))
  have hIcc_split : ∀ a b : ℕ, a ≤ b →
      (Finset.Icc 1 b).filter Nat.Prime =
        (Finset.Icc 1 a).filter Nat.Prime ∪ (Finset.Ioc a b).filter Nat.Prime ∧
      Disjoint ((Finset.Icc 1 a).filter Nat.Prime) ((Finset.Ioc a b).filter Nat.Prime) :=
    fun a b hab => ⟨by ext p; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc,
      Finset.mem_Ioc]; exact ⟨fun ⟨h, hp⟩ => if hc : p ≤ a then Or.inl ⟨⟨h.1, hc⟩, hp⟩
        else Or.inr ⟨⟨lt_of_not_ge hc, h.2⟩, hp⟩,
        fun h => h.elim (fun ⟨h, hp⟩ => ⟨⟨h.1, h.2.trans hab⟩, hp⟩)
          fun ⟨h, hp⟩ => ⟨⟨hp.pos, h.2⟩, hp⟩⟩,
      Finset.disjoint_left.mpr fun p h1 h2 => not_lt_of_ge (Finset.mem_Icc.mp
        (Finset.mem_filter.mp h1).1).2 (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1⟩
  have hθ_approx : ∀ n : ℕ, ∀ x : ℝ, 0 ≤ x → ⌊x⌋₊ ≤ n → |θ x - x| ≤ C₀ + x / 100000 := by
    intro n; induction n using Nat.strong_induction_on with | h n ih =>
    intro x hx hxn
    by_cases hlt : x < 2 * W₀
    · have h0 : 0 ≤ θ x := Finset.sum_nonneg fun p hp =>
        Real.log_nonneg (Nat.one_le_cast.mpr (Finset.mem_filter.mp hp).2.pos)
      have hhi : θ x ≤ C₀ := ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun p hp _ => Real.log_nonneg (Nat.one_le_cast.mpr (Finset.mem_Icc.mp hp).1)).trans
        (Finset.sum_le_sum (g := fun _ => Real.log (2 * W₀)) fun p hp => Real.log_le_log
          (Nat.cast_pos.mpr (Finset.mem_Icc.mp hp).1) ((Nat.cast_le.mpr (Finset.mem_Icc.mp hp).2).trans
            ((Nat.floor_le hx).trans hlt.le)))).trans
        (by simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right ((Nat.floor_le hx).trans hlt.le) (zero_le_one.trans hlog2W))
      have hxC : x ≤ C₀ := hlt.le.trans (le_mul_of_one_le_right (by linarith only [hW₀]) hlog2W)
      exact abs_le.mpr ⟨by linarith only [h0, hxC, hx], by linarith only [hhi, hx]⟩
    · have hx2 : W₀ ≤ x / 2 := by linarith only [le_of_not_gt hlt]
      have hfl : ⌊x / 2⌋₊ + 1 ≤ ⌊x⌋₊ := Nat.le_floor (by
        have h1 : (1 : ℝ) ≤ ⌊x / 2⌋₊ := Nat.one_le_cast.mpr (Nat.le_floor (by linarith only [hW₀, hx2]))
        have h2 := Nat.floor_le (by linarith only [hW₀, hx2] : 0 ≤ x / 2)
        push_cast; linarith only [h1, h2])
      obtain ⟨h1a, h1b⟩ := abs_le.mp (ih ⌊x / 2⌋₊ (lt_of_lt_of_le hfl hxn) (x / 2)
        (by linarith only [hW₀, hx2]) le_rfl)
      obtain ⟨h2a, h2b⟩ := abs_le.mp (hdyad (x / 2) hx2)
      obtain ⟨hun, hdj⟩ := hIcc_split ⌊x / 2⌋₊ ⌊x⌋₊ (Nat.floor_mono (by linarith only [hx]))
      have hsp : θ x - θ (x / 2) = thetaDyadicAP (x / 2) 1 0 := by
        dsimp only [θ, thetaDyadicAP]
        simp only [show 2 * (x / 2) = x by ring, Nat.modEq_one, and_true, hun, Finset.sum_union hdj]; ring
      rw [← hsp] at h2a h2b
      exact abs_le.mpr ⟨by linarith only [h1a, h2a, hx], by linarith only [h1b, h2b, hx]⟩
  have hz2 : (20001 : ℝ) ≤ z₀ := by exact_mod_cast hz₀
  have hθ_rel : ∀ W : ℝ, (z₀ : ℝ) / 2 ≤ W → |θ W - W| ≤ W / 50000 := fun W hW =>
    (hθ_approx ⌊W⌋₊ W (by linarith only [hz2, hW]) le_rfl).trans
      (by dsimp only [C₀]; linarith only [hW, hW_z])
  set ρ : ℝ := 129 / 128
  have hρ1 : (1 : ℝ) ≤ ρ := by norm_num [ρ]
  have hlogρ_hi : Real.log ρ ≤ 1 / 128 :=
    (Real.log_le_sub_one_of_pos (by norm_num [ρ])).trans (by norm_num [ρ])
  have hlogρ_lo : 1 / 129 ≤ Real.log ρ := by
    have h := Real.log_le_sub_one_of_pos (by norm_num [ρ] : (0 : ℝ) < ρ⁻¹)
    rw [Real.log_inv] at h; norm_num [ρ] at h; linarith only [h]
  have hlogρ_pos : 0 < Real.log ρ := lt_of_lt_of_le (by norm_num) hlogρ_lo
  have hblock : ∀ j : ℕ, 1 ≤ j → (z₀ : ℝ) / 2 ≤ ρ ^ j →
      let B := (Finset.Ioc ⌊ρ ^ j⌋₊ ⌊ρ ^ (j + 1)⌋₊).filter Nat.Prime
      (98 / 100) / ((j + 1 : ℕ) : ℝ) ≤ ∑ ℓ ∈ B, (1 : ℝ) / (ℓ : ℝ) ∧
        ∑ ℓ ∈ B, (1 : ℝ) / (ℓ : ℝ) ≤ (102 / 100) / (j : ℝ) := by
    intro j hj hWj B
    have hρj : 0 < ρ ^ j := pow_pos (by norm_num [ρ]) j
    obtain ⟨h1a, h1b⟩ := abs_le.mp (hθ_rel (ρ ^ j) hWj)
    obtain ⟨h2a, h2b⟩ := abs_le.mp (hθ_rel (ρ ^ (j + 1))
      (hWj.trans (pow_le_pow_right₀ hρ1 (Nat.le_succ j))))
    obtain ⟨hun, hdj⟩ := hIcc_split ⌊ρ ^ j⌋₊ ⌊ρ ^ (j + 1)⌋₊
      (Nat.floor_mono (pow_le_pow_right₀ hρ1 (Nat.le_succ j)))
    have hBs : ∑ ℓ ∈ B, Real.log (ℓ : ℝ) = θ (ρ ^ (j + 1)) - θ (ρ ^ j) := by
      dsimp only [θ, B]; rw [hun, Finset.sum_union hdj]; ring
    rw [pow_succ] at h2a h2b
    have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
    have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos j)
    have hlo_s : (99 / 12800) * ρ ^ j ≤ ∑ ℓ ∈ B, Real.log (ℓ : ℝ) := by
      rw [hBs, pow_succ]; dsimp only [ρ] at h1b h2a ⊢; linarith only [h1b, h2a, hρj]
    have hhi_s : ∑ ℓ ∈ B, Real.log (ℓ : ℝ) ≤ (101 / 12800) * ρ ^ j := by
      rw [hBs, pow_succ]; dsimp only [ρ] at h1a h2b ⊢; linarith only [h1a, h2b, hρj]
    refine ⟨((by rw [pow_succ]; field_simp [hρj.ne', hj1_pos.ne']; norm_num [ρ] :
        (98 / 100) / ((j + 1 : ℕ) : ℝ) ≤
          ((99 / 12800) * ρ ^ j) / (ρ ^ (j + 1) * (((j + 1 : ℕ) : ℝ) * (1 / 128)))).trans
      (div_le_div_of_nonneg_right hlo_s (by positivity))).trans (by
        rw [Finset.sum_div]; refine Finset.sum_le_sum fun ℓ hℓ => ?_
        have hℓ_hi : (ℓ : ℝ) ≤ ρ ^ (j + 1) := (Nat.cast_le.mpr (Finset.mem_Ioc.mp
          (Finset.mem_filter.mp hℓ).1).2).trans (Nat.floor_le (by positivity))
        have hℓp := (Finset.mem_filter.mp hℓ).2
        have hm := mul_le_mul hℓ_hi ((Real.log_le_log (Nat.cast_pos.mpr hℓp.pos) hℓ_hi).trans
          ((Real.log_pow ρ (j + 1)).le.trans (mul_le_mul_of_nonneg_left hlogρ_hi hj1_pos.le)))
          (Real.log_nonneg (Nat.one_le_cast.mpr hℓp.pos)) (by positivity)
        rw [div_le_div_iff₀ (by positivity) (Nat.cast_pos.mpr hℓp.pos), one_mul]
        linarith only [hm]),
      ((show ∑ ℓ ∈ B, (1 : ℝ) / (ℓ : ℝ) ≤
          (∑ ℓ ∈ B, Real.log (ℓ : ℝ)) / (ρ ^ j * ((j : ℝ) * (1 / 129))) by
        rw [Finset.sum_div]; refine Finset.sum_le_sum fun ℓ hℓ => ?_
        have hℓ_lo : ρ ^ j < ℓ := Nat.lt_of_floor_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp hℓ).1).1
        have hm := mul_le_mul hℓ_lo.le ((mul_le_mul_of_nonneg_left hlogρ_lo hj_pos.le).trans
          ((Real.log_pow ρ j).symm.le.trans (Real.log_le_log hρj hℓ_lo.le)))
          (by positivity) (hρj.trans hℓ_lo).le
        rw [div_le_div_iff₀ (hρj.trans hℓ_lo) (by positivity), one_mul]
        linarith only [hm]).trans
        (div_le_div_of_nonneg_right hhi_s (by positivity))).trans
        (by field_simp [hρj.ne', hj_pos.ne']; norm_num)⟩
  have hharm_lo : ∀ a b : ℕ, a ≤ b →
      Real.log ((b + 1 : ℕ) : ℝ) - Real.log ((a + 1 : ℕ) : ℝ) ≤
        ∑ j ∈ Finset.Ico a b, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) := fun a b hab => by
    induction b with
    | zero => simp [Nat.eq_zero_of_le_zero hab]
    | succ m ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      · rw [Finset.sum_Ico_succ_top (Nat.lt_succ_iff.mp hlt)]
        have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
        have hs : Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) ≤
            (1 : ℝ) / ((m + 1 : ℕ) : ℝ) :=
          (Real.log_div (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)) hm1.ne').symm.trans_le
            ((Real.log_le_sub_one_of_pos (div_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) hm1)).trans_eq
              (by push_cast; field_simp [hm1.ne']; ring))
        have ihm := ih (Nat.lt_succ_iff.mp hlt)
        linarith only [ihm, hs]
  have hharm_hi : ∀ a b : ℕ, 2 ≤ a → a ≤ b →
      ∑ j ∈ Finset.Ico a b, (1 : ℝ) / (j : ℝ) ≤
        Real.log ((b - 1 : ℕ) : ℝ) - Real.log ((a - 1 : ℕ) : ℝ) := fun a b ha hab => by
    induction b with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      · have ham : a ≤ m := Nat.lt_succ_iff.mp hlt
        rw [Finset.sum_Ico_succ_top ham, Nat.add_sub_cancel]
        have hmp : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
        have hm1 : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have h := Real.log_le_sub_one_of_pos (div_pos hm1 hmp)
        have hcs : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
          rw [Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one]
        rw [Real.log_div hm1.ne' hmp.ne', show ((m - 1 : ℕ) : ℝ) / (m : ℝ) - 1 = -(1 / (m : ℝ)) by
          rw [hcs]; field_simp [hmp.ne']; ring] at h
        have ihm := ih ham
        linarith only [ihm, h]
  set Pfull := (Finset.Icc z₀ ⌊y⌋₊).filter Nat.Prime
  set j₁ : ℕ := ⌊Real.log (z₀ : ℝ) / Real.log ρ⌋₊ + 1
  set j₂ : ℕ := ⌊Real.log y / Real.log ρ⌋₊
  set j₀ : ℕ := ⌊Real.log ((z₀ : ℝ) - 1) / Real.log ρ⌋₊
  have hlogz1 : 8 ≤ Real.log ((z₀ : ℝ) - 1) := (Real.log_exp 8).symm.trans_le
    (Real.log_le_log (Real.exp_pos 8) (by
      rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      have h272 : (2.72 : ℝ) ^ (8 : ℕ) ≤ 20000 := by norm_num
      exact (pow_le_pow_left₀ (Real.exp_nonneg 1)
        (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 2.72)) 8).trans
        (by linarith only [hz2, h272])))
  have hlogz : 8 ≤ Real.log (z₀ : ℝ) := hlogz1.trans (Real.log_le_log (by linarith only [hz2])
    (sub_le_self _ zero_le_one))
  have hlogy : Real.log (z₀ : ℝ) + 1 ≤ Real.log y := by
    have h4 : (1 : ℝ) ≤ Real.log 4 :=
      (Real.le_log_iff_exp_le (by norm_num)).mpr (Real.exp_one_lt_d9.le.trans (by norm_num))
    have hm := Real.log_le_log (by linarith only [hz2]) hy
    rw [Real.log_mul (by norm_num) (by linarith only [hz2])] at hm; linarith only [h4, hm]
  have hy_pos : 0 < y := by linarith only [hy, hz2]
  have hlogy_pos : 0 < Real.log y := by linarith only [hlogz, hlogy]
  have hρ_pow_lt : ∀ {v : ℝ} {k : ℕ}, 0 < v → Real.log v / Real.log ρ < k → v < ρ ^ k :=
    fun hv hk => by rw [← Real.exp_log hv, ← Real.exp_log (pow_pos (by norm_num [ρ]) _),
      Real.log_pow, Real.exp_lt_exp]; exact (div_lt_iff₀ hlogρ_pos).mp hk
  have hρ_pow_le : ∀ {v : ℝ} {k : ℕ}, 0 < v → (k : ℝ) ≤ Real.log v / Real.log ρ → ρ ^ k ≤ v :=
    fun hv hk => by rw [← Real.exp_log (pow_pos (by norm_num [ρ]) _), ← Real.exp_log hv,
      Real.log_pow, Real.exp_le_exp]; exact (le_div_iff₀ hlogρ_pos).mp hk
  have hρ_j1 : (z₀ : ℝ) < ρ ^ j₁ := hρ_pow_lt (by linarith only [hz2])
    (by dsimp only [j₁]; push_cast; exact Nat.lt_floor_add_one _)
  have hρ_j2 : ρ ^ j₂ ≤ y := hρ_pow_le hy_pos (Nat.floor_le (div_nonneg hlogy_pos.le hlogρ_pos.le))
  have hj0_ge : 1000 ≤ j₀ := Nat.le_floor ((le_div_iff₀ hlogρ_pos).mpr
    (by push_cast; linarith only [hlogz1, hlogρ_hi]))
  have hj1_j2 : j₁ + 2 ≤ j₂ := Nat.le_floor (by
    have h1 : (j₁ : ℝ) ≤ Real.log (z₀ : ℝ) / Real.log ρ + 1 := by
      dsimp only [j₁]; push_cast
      linarith only [Nat.floor_le (div_nonneg (by linarith only [hlogz]) hlogρ_pos.le)]
    have h2 : 3 ≤ (Real.log y - Real.log (z₀ : ℝ)) / Real.log ρ :=
      (le_div_iff₀ hlogρ_pos).mpr (by linarith only [hlogy, hlogρ_hi])
    rw [sub_div] at h2; push_cast; linarith only [h1, h2])
  have hdjB : ∀ a : ℕ, a ∈ Set.univ → ∀ b : ℕ, b ∈ Set.univ → a ≠ b →
      Disjoint ((Finset.Ioc ⌊ρ ^ a⌋₊ ⌊ρ ^ (a + 1)⌋₊).filter Nat.Prime)
        ((Finset.Ioc ⌊ρ ^ b⌋₊ ⌊ρ ^ (b + 1)⌋₊).filter Nat.Prime) := by
    have hlt : ∀ i j : ℕ, i < j → Disjoint ((Finset.Ioc ⌊ρ ^ i⌋₊ ⌊ρ ^ (i + 1)⌋₊).filter Nat.Prime)
        ((Finset.Ioc ⌊ρ ^ j⌋₊ ⌊ρ ^ (j + 1)⌋₊).filter Nat.Prime) := fun i j hij =>
      Finset.disjoint_left.mpr fun p h1 h2 => not_lt_of_ge ((Finset.mem_Ioc.mp
        (Finset.mem_filter.mp h1).1).2.trans (Nat.floor_mono (pow_le_pow_right₀ hρ1 hij)))
        (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
    exact fun a _ b _ h => (lt_or_gt_of_ne h).elim (hlt a b) fun h' => (hlt b a h').symm
  have hfull_lo : (98 / 100) * (Real.log (Real.log y) - Real.log (Real.log (z₀ : ℝ))) - 3 ≤
      ∑ ℓ ∈ Pfull, (1 : ℝ) / (ℓ : ℝ) := by
    have hsub : (Finset.Ico j₁ (j₂ - 1)).biUnion
        (fun j => (Finset.Ioc ⌊ρ ^ j⌋₊ ⌊ρ ^ (j + 1)⌋₊).filter Nat.Prime) ⊆ Pfull := fun p hp => by
      rcases Finset.mem_biUnion.mp hp with ⟨j, hj, hpj⟩
      rcases Finset.mem_Ico.mp hj with ⟨hja, hjb⟩
      rcases Finset.mem_filter.mp hpj with ⟨hI, hpp⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by exact_mod_cast (hρ_j1.trans
        ((pow_le_pow_right₀ hρ1 hja).trans_lt (Nat.lt_of_floor_lt (Finset.mem_Ioc.mp hI).1))).le,
        (Finset.mem_Ioc.mp hI).2.trans (Nat.floor_mono
          ((pow_le_pow_right₀ hρ1 (by omega : j + 1 ≤ j₂)).trans hρ_j2))⟩, hpp⟩
    have hsum1 : (98 / 100) * (Real.log (j₂ : ℝ) - Real.log ((j₁ + 1 : ℕ) : ℝ)) ≤
        ∑ ℓ ∈ Pfull, (1 : ℝ) / (ℓ : ℝ) := by
      rw [show (j₂ : ℝ) = ((j₂ - 1 + 1 : ℕ) : ℝ) by rw [Nat.sub_add_cancel (by omega)]]
      refine ((mul_le_mul_of_nonneg_left (hharm_lo j₁ (j₂ - 1) (by omega)) (by norm_num)).trans ?_).trans
        ((Finset.sum_biUnion fun a _ b _ => hdjB a trivial b trivial).symm.trans_le
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity))
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj => ?_
      rw [← div_eq_mul_one_div]
      exact (hblock j (by have := (Finset.mem_Ico.mp hj).1; omega)
        ((by linarith only [hz2] : (z₀ : ℝ) / 2 ≤ z₀).trans
          (hρ_j1.le.trans (pow_le_pow_right₀ hρ1 (Finset.mem_Ico.mp hj).1)))).1
    have hln2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos zero_lt_two).trans_eq (by norm_num)
    have hdy : 2 ≤ Real.log y / Real.log ρ := (le_div_iff₀ hlogρ_pos).mpr (by linarith only [hlogy, hlogz, hlogρ_hi])
    have hlj2 := Real.log_le_log (by positivity) (show (1 / 2) * (Real.log y / Real.log ρ) ≤ j₂ by
      linarith only [hdy, Nat.lt_floor_add_one (Real.log y / Real.log ρ)])
    rw [Real.log_mul (by norm_num) (by positivity), one_div, Real.log_inv,
      Real.log_div hlogy_pos.ne' hlogρ_pos.ne'] at hlj2
    have hdz : 2 ≤ Real.log (z₀ : ℝ) / Real.log ρ :=
      (le_div_iff₀ hlogρ_pos).mpr (by linarith only [hlogz, hlogρ_hi])
    have hlj1 := Real.log_le_log (Nat.cast_pos.mpr (Nat.succ_pos j₁))
      (show ((j₁ + 1 : ℕ) : ℝ) ≤ 2 * (Real.log (z₀ : ℝ) / Real.log ρ) by
        dsimp only [j₁]; push_cast
        linarith only [hdz, Nat.floor_le (zero_le_two.trans hdz)])
    rw [Real.log_mul two_ne_zero (by positivity),
      Real.log_div (by linarith only [hlogz]) hlogρ_pos.ne'] at hlj1
    linarith only [hsum1, hlj2, hlj1, hln2]
  have hfull_hi : ∑ ℓ ∈ Pfull, (1 : ℝ) / (ℓ : ℝ) ≤ (102 / 100) * Real.log (Real.log y) + 3 := by
    have hj0_le : j₀ ≤ j₂ := Nat.floor_mono (div_le_div_of_nonneg_right
      ((Real.log_le_log (by linarith only [hz2]) (sub_le_self _ zero_le_one)).trans
        (by linarith only [hlogy])) hlogρ_pos.le)
    have hsub : Pfull ⊆ (Finset.Ico j₀ (j₂ + 1)).biUnion
        (fun j => (Finset.Ioc ⌊ρ ^ j⌋₊ ⌊ρ ^ (j + 1)⌋₊).filter Nat.Prime) := fun p hp => by
      rcases Finset.mem_filter.mp hp with ⟨hI, hpp⟩
      rcases Finset.mem_Icc.mp hI with ⟨hpa, hpb⟩
      have h0le : ⌊ρ ^ j₀⌋₊ < p := by
        have hle := (Nat.floor_le (pow_nonneg (by norm_num [ρ]) j₀)).trans
          (hρ_pow_le (by linarith only [hz2]) (Nat.floor_le (by positivity)))
        have : ⌊ρ ^ j₀⌋₊ ≤ z₀ - 1 := Nat.cast_le (α := ℝ).mp
          (by rwa [Nat.cast_sub (show 1 ≤ z₀ by omega), Nat.cast_one])
        omega
      have hple : p ≤ ⌊ρ ^ (j₂ + 1)⌋₊ := hpb.trans (Nat.floor_mono
        (hρ_pow_lt hy_pos (by push_cast; exact Nat.lt_floor_add_one _)).le)
      let S := (Finset.Ico j₀ (j₂ + 1)).filter (fun j => ⌊ρ ^ j⌋₊ < p)
      have hSne : S.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, h0le⟩⟩
      obtain ⟨hmI, hmp⟩ := Finset.mem_filter.mp (S.max'_mem hSne)
      refine Finset.mem_biUnion.mpr ⟨S.max' hSne, hmI, Finset.mem_filter.mpr
        ⟨Finset.mem_Ioc.mpr ⟨hmp, le_of_not_gt fun hgt => ?_⟩, hpp⟩⟩
      have hm2 := (Finset.mem_Ico.mp hmI).2
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm2) with he | hlt
      · exact not_lt_of_ge hple (he ▸ hgt)
      · exact not_lt_of_ge (S.le_max' _ (Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hmI).1.trans (Nat.le_succ _), hlt⟩, hgt⟩))
          (Nat.lt_succ_self _)
    have hlt0 : (z₀ : ℝ) - 1 < ρ ^ (j₀ + 1) :=
      hρ_pow_lt (by linarith only [hz2]) (by push_cast; exact Nat.lt_floor_add_one _)
    rw [pow_succ] at hlt0
    have hsum1 : ∑ ℓ ∈ Pfull, (1 : ℝ) / (ℓ : ℝ) ≤
        (102 / 100) * (Real.log (j₂ : ℝ) - Real.log ((j₀ - 1 : ℕ) : ℝ)) :=
      (((Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans_eq
        (Finset.sum_biUnion fun a _ b _ => hdjB a trivial b trivial)).trans
        (show _ ≤ (102 / 100) * ∑ j ∈ Finset.Ico j₀ (j₂ + 1), (1 : ℝ) / (j : ℝ) by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj => ?_
          rw [← div_eq_mul_one_div]
          exact (hblock j (by have := (Finset.mem_Ico.mp hj).1; omega)
            ((by dsimp only [ρ] at hlt0; linarith only [hz2, hlt0] : (z₀ : ℝ) / 2 ≤ ρ ^ j₀).trans
              (pow_le_pow_right₀ hρ1 (Finset.mem_Ico.mp hj).1))).2)).trans
        (by have hh := hharm_hi j₀ (j₂ + 1) (by omega) (by omega)
            rw [Nat.add_sub_cancel] at hh
            exact mul_le_mul_of_nonneg_left hh (by norm_num))
    have h1 := Real.log_le_log (Nat.cast_pos.mpr (show 0 < j₂ by omega))
      (Nat.floor_le (div_nonneg hlogy_pos.le hlogρ_pos.le))
    have h2 := Real.log_le_log (one_div_pos.mpr hlogρ_pos)
      (((div_le_iff₀ hlogρ_pos).mpr (by linarith only [hlogρ_lo]) : 1 / Real.log ρ ≤ 129).trans
        (Nat.cast_le.mpr (show 129 ≤ j₀ - 1 by omega)))
    rw [Real.log_div hlogy_pos.ne' hlogρ_pos.ne'] at h1
    rw [one_div, Real.log_inv] at h2
    linarith only [hsum1, h1, h2]
  have hP_sub : P ⊆ Pfull := fun ℓ hℓ =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hℓ).1, (Finset.mem_filter.mp hℓ).2.1⟩
  have hsd : Pfull \ P ⊆ {p₁, p₂} := fun ℓ hℓ => by
    rcases Finset.mem_sdiff.mp hℓ with ⟨hf, hn⟩
    rcases Finset.mem_filter.mp hf with ⟨hI, hp⟩
    simp only [P, Finset.mem_filter, hI, hp, true_and, not_and, not_not] at hn
    exact if h : ℓ = p₁ then Finset.mem_insert.mpr (Or.inl h)
      else Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (hn h)))
  have hrem : ∑ ℓ ∈ Pfull \ P, (1 : ℝ) / (ℓ : ℝ) ≤ 1 :=
    ((Finset.sum_le_sum (g := fun _ => (1 / 2 : ℝ)) fun ℓ hℓ => one_div_le_one_div_of_le zero_lt_two
      (Nat.cast_le.mpr (show 2 ≤ ℓ by
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hℓ).1).1).1
        omega))).trans_eq (by simp : _ = ((Pfull \ P).card : ℝ) * (1 / 2))).trans
      (by have hc : ((Pfull \ P).card : ℝ) ≤ 2 :=
            by exact_mod_cast (Finset.card_le_card hsd).trans Finset.card_le_two
          linarith only [hc])
  have hsp := (Finset.sum_sdiff (f := fun ℓ : ℕ => (1 : ℝ) / (ℓ : ℝ)) hP_sub).symm
  have hlo : ∑ ℓ ∈ P, (1 : ℝ) / (ℓ : ℝ) ≤ ∑ ℓ ∈ P, (1 : ℝ) / ((ℓ - 1 : ℕ) : ℝ) :=
    Finset.sum_le_sum fun ℓ hℓ => by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ).1).1
      exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr (Nat.sub_le ℓ 1))
  have hd : ∑ ℓ ∈ P, (1 : ℝ) / ((ℓ - 1 : ℕ) : ℝ) - ∑ ℓ ∈ P, (1 : ℝ) / (ℓ : ℝ) ≤ 1 / 19999 := by
    rw [← Finset.sum_sub_distrib]
    exact (Finset.sum_le_sum fun ℓ hℓ => by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ).1).1
      have h1 : (0 : ℝ) < ((ℓ - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [div_sub_div _ _ h1.ne' (Nat.cast_ne_zero.mpr (by omega)),
        show (1 : ℝ) * ℓ - ((ℓ - 1 : ℕ) : ℝ) * 1 = 1 by
          rw [Nat.cast_sub (show 1 ≤ ℓ by omega), Nat.cast_one]; ring, sq]
      exact one_div_le_one_div_of_le (mul_pos h1 h1)
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le ℓ 1)) h1.le)).trans
      (sum_inv_pred_sq_le P fun ℓ hℓ =>
        le_trans (by omega) (Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ).1).1)
  have hsub_s := Finset.sum_le_sum_of_subset_of_nonneg (f := fun ℓ : ℕ => (1 : ℝ) / (ℓ : ℝ))
    hP_sub fun _ _ _ => by positivity
  exact ⟨by linarith only [hfull_lo, hsp, hrem, hlo], by linarith only [hfull_hi, hd, hsub_s]⟩
private lemma card_large_prime_dvd_le {X : ℝ} (hX1 : 1 ≤ X) {w r : ℕ}
    (hw : 0 < w) (hr : 0 < r) :
    (((Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter (fun m => w * r ∣ m - 1)).card : ℝ) ≤
      2 * X / ((w : ℝ) * (r : ℝ)) := by
  classical
  set d := w * r
  have hd_pos : 0 < d := Nat.mul_pos hw hr
  set F := (Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter (fun m => d ∣ m - 1)
  have hsub : F ⊆ (Finset.Icc 1 (⌊2 * X⌋₊ / d)).image (fun k => d * k + 1) := fun m hm => by
    rcases Finset.mem_filter.mp hm with ⟨hI, k, hk⟩
    rcases Finset.mem_Ioc.mp hI with ⟨hm1, hm2⟩
    have : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by exact_mod_cast hX1 : ((1 : ℕ) : ℝ) ≤ X)
    refine Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨?_,
      (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm]; omega)⟩, by omega⟩
    rcases Nat.eq_zero_or_pos k with rfl | hkp
    · omega
    · exact hkp
  have hcard : (F.card : ℝ) ≤ ((⌊2 * X⌋₊ / d : ℕ) : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  refine hcard.trans ?_
  rw [show (w : ℝ) * (r : ℝ) = (d : ℝ) by dsimp only [d]; push_cast; rfl,
    le_div_iff₀ (Nat.cast_pos.mpr hd_pos)]
  exact (by exact_mod_cast Nat.div_mul_le_self ⌊2 * X⌋₊ d :
    ((⌊2 * X⌋₊ / d : ℕ) : ℝ) * (d : ℝ) ≤ (⌊2 * X⌋₊ : ℝ)).trans (Nat.floor_le (by linarith))
private lemma factorial_le_e_mul_pow (k : ℕ) (hk : 1 ≤ k) :
    (k.factorial : ℝ) ≤ (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k * Real.exp 1 := by
  induction k with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, one_mul, pow_one]; rw [div_mul_cancel₀ _ (Real.exp_pos 1).ne']
    · have ihn := ih hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hstep : Real.exp 1 ≤ (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ (n + 1) := by
        have h1 : (n : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ Real.exp (-1 / ((n + 1 : ℕ) : ℝ)) := by
          have := Real.add_one_le_exp (-1 / ((n + 1 : ℕ) : ℝ))
          have heq : -1 / ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) / ((n + 1 : ℕ) : ℝ) := by
            push_cast; field_simp [hn1_pos.ne']; ring
          rwa [heq] at this
        have hpow : ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ (n + 1) ≤ Real.exp (-1) :=
          (pow_le_pow_left₀ (by positivity) h1 (n + 1)).trans (by
            rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr
            have : ((n + 1 : ℕ) : ℝ) * (-1 / ((n + 1 : ℕ) : ℝ)) = -1 := by field_simp [hn1_pos.ne']
            linarith)
        have hmul := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg 1))
          (pow_nonneg (div_nonneg hn1_pos.le hn_pos.le) (n + 1))
        have hcancel : (((n + 1 : ℕ) : ℝ) / (n : ℝ)) * ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) = 1 := by field_simp [hn_pos.ne', hn1_pos.ne']
        rw [← mul_assoc, ← mul_pow, hcancel, one_pow, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
        exact hmul
      have hratio : ((n + 1 : ℕ) : ℝ) *
          ((n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n * Real.exp 1) ≤
          ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) / Real.exp 1) ^ (n + 1) * Real.exp 1 := by
        have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
        have hmul := mul_le_mul_of_nonneg_left hstep
          (show 0 ≤ ((n + 1 : ℕ) : ℝ) * (n : ℝ) * ((n : ℝ) ^ n / Real.exp 1 ^ n) by positivity)
        rw [div_pow, div_pow, pow_succ (Real.exp 1) n]
        have hlhs : ((n + 1 : ℕ) : ℝ) * (n : ℝ) * ((n : ℝ) ^ n / Real.exp 1 ^ n) * Real.exp 1 =
            ((n + 1 : ℕ) : ℝ) * ((n : ℝ) * ((n : ℝ) ^ n / Real.exp 1 ^ n) * Real.exp 1) := by ring
        have hrhs : ((n + 1 : ℕ) : ℝ) * (n : ℝ) * ((n : ℝ) ^ n / Real.exp 1 ^ n) *
            (((n + 1 : ℕ) : ℝ) ^ (n + 1) / (n : ℝ) ^ (n + 1)) =
            ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) ^ (n + 1) /
              (Real.exp 1 ^ n * Real.exp 1)) * Real.exp 1 := by
          rw [pow_succ (n : ℝ) n]; field_simp [hn_pos.ne', he_pos.ne']
        rw [div_pow (((n + 1 : ℕ) : ℝ)) (n : ℝ) (n + 1), hlhs, hrhs] at hmul; exact hmul
      rw [Nat.factorial_succ, Nat.cast_mul]
      exact (mul_le_mul_of_nonneg_left ihn hn1_pos.le).trans hratio
private lemma exp_ge_cubic {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
  have hs := Real.sum_le_exp_of_nonneg hx 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.succ_eq_add_one,
    zero_add, mul_one] at hs
  norm_num at hs
  linarith
private lemma log_le_small_linear (t : ℝ) (ht : 1 ≤ t) :
    Real.log t ≤ (1 / 200) * t + 10 := by
  refine (Real.log_le_iff_le_exp (by linarith)).mpr ?_
  have he1 : (2.71 : ℝ) ≤ Real.exp 1 :=
    le_trans (by norm_num) (le_of_lt Real.exp_one_gt_d9)
  have he10 : (20000 : ℝ) ≤ Real.exp 10 :=
    (by norm_num : (20000 : ℝ) ≤ (2.71 : ℝ) ^ (10 : ℕ)).trans
      ((pow_le_pow_left₀ (by norm_num) he1 10).trans (le_of_eq (by rw [← Real.exp_nat_mul]; exact congr_arg Real.exp (by norm_num))))
  by_cases hlt : t ≤ 20000
  · exact hlt.trans (he10.trans (Real.exp_le_exp.mpr (by linarith)))
  · set v := (1 / 200) * t
    have hv : 100 ≤ v := by dsimp only [v]; linarith
    have hsq : v ^ 2 / 2 ≤ Real.exp v := by
      have h2 := exp_ge_cubic (by linarith : 0 ≤ v); have h3 : 0 ≤ v ^ 3 := pow_nonneg (by linarith) 3; linarith
    have htv : t ≤ v ^ 2 / 2 * Real.exp 10 := by
      have : t = 200 * v := by dsimp only [v]; ring
      nlinarith
    exact htv.trans ((mul_le_mul_of_nonneg_right hsq (Real.exp_nonneg 10)).trans
      (by rw [← Real.exp_add]))
private lemma pigeonhole_exp_bound {L lam μ μ' c_const C_M φ : ℝ} {k B : ℕ}
    (hL_pos : 0 < L) (hL_exp : L = Real.exp lam) (hlam : 200000 ≤ lam) (hφ : 0 < φ)
    (hc_pos : 0 < c_const)
    (hc_def : c_const = (1 / (4096 * φ ^ 2)) * Real.exp (-15 * (C_M + 2)) * (1 / (25 * Real.exp 2)))
    (hL_B : ((B : ℝ) + 2) / c_const + 10 ≤ L)
    (hk_pos : 1 ≤ k) (hk_hi : (k : ℝ) ≤ 4 * lam) (hk_lo : 4 * lam - 1 ≤ (k : ℝ))
    (hμ'_lo : (47 / 100) * lam ≤ μ') (hμ_hi : μ ≤ (52 / 100) * lam + C_M + 1)
    (hCM : 100 * C_M ≤ lam) :
    ((B : ℝ) + 1) * Real.exp (15 * μ) * (2048 * φ ^ 2 * L ^ 2) ≤
      Real.exp (-2 * μ) * ((16 : ℝ) ^ (2 * k) * (μ' ^ k / (k.factorial : ℝ)) ^ 2) := by
  have hkr : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
  have hμ'p : 0 < μ' := by linarith only [hμ'_lo, hlam]
  have hbase : 5 * (k : ℝ) ≤ 16 * μ' * Real.exp 1 := by
    have he : (2.71 : ℝ) ≤ Real.exp 1 := le_trans (by norm_num) Real.exp_one_gt_d9.le
    nlinarith only [he, hk_hi, hμ'_lo, hμ'p, hlam]
  have h1 : (5 : ℝ) ^ k ≤ (16 : ℝ) ^ k * (μ' ^ k / (k.factorial : ℝ)) * ((k : ℝ) * Real.exp 1) := by
    have hf := factorial_le_e_mul_pow k hk_pos
    have hfp : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hpk := pow_le_pow_left₀ (mul_nonneg (by norm_num) hkr.le) hbase k
    rw [mul_pow, mul_pow, mul_pow] at hpk
    have hm := (le_div_iff₀ (pow_pos hkr k)).mpr hpk
    rw [show (16 : ℝ) ^ k * μ' ^ k * Real.exp 1 ^ k / (k : ℝ) ^ k =
      (16 : ℝ) ^ k * (μ' ^ k / ((k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k * Real.exp 1)) *
        ((k : ℝ) * Real.exp 1) by
      rw [div_pow]; field_simp [hkr.ne', (Real.exp_pos 1).ne']] at hm
    exact hm.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (pow_nonneg hμ'p.le k) hfp hf) (by positivity)) (by positivity))
  have hsq : (5 : ℝ) ^ (2 * k) ≤ (16 : ℝ) ^ (2 * k) * (μ' ^ k / (k.factorial : ℝ)) ^ 2 *
      ((k : ℝ) ^ 2 * Real.exp 2) := by
    have hs := pow_le_pow_left₀ (by positivity) h1 2
    rwa [← pow_mul, mul_comm k 2, mul_pow, mul_pow, ← pow_mul, mul_comm k 2, mul_pow,
      ← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * 1 = 2 by norm_num] at hs
  have hlog5 : (1.6 : ℝ) ≤ Real.log 5 := (Real.le_log_iff_exp_le (by norm_num)).mpr
    (le_of_not_gt fun h => not_le_of_gt (pow_lt_pow_left₀ h (by norm_num) (by norm_num : 5 ≠ 0))
      (by rw [← Real.exp_nat_mul, show ((5 : ℕ) : ℝ) * 1.6 = ((8 : ℕ) : ℝ) * 1 by norm_num,
              Real.exp_nat_mul]
          exact (pow_le_pow_left₀ (Real.exp_nonneg 1)
            (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 2.72)) 8).trans
            (by norm_num)))
  have h5g : Real.exp ((12.8 : ℝ) * lam) ≤ 25 * (5 : ℝ) ^ (2 * k) := by
    rw [show (25 : ℝ) * (5 : ℝ) ^ (2 * k) = (5 : ℝ) ^ (2 * k + 2) by rw [pow_add]; ring,
      ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
    refine Real.exp_le_exp.mpr ((show (12.8 : ℝ) * lam = (1.6 : ℝ) * (8 * lam) by ring).trans_le
      (mul_le_mul hlog5 (by push_cast; linarith only [hk_lo]) (by linarith only [hlam])
        (by linarith only [hlog5])))
  have hk2 : (k : ℝ) ^ 2 ≤ Real.exp ((0.2 : ℝ) * lam) := by
    have hs := exp_ge_cubic (show 0 ≤ (0.2 : ℝ) * lam by linarith only [hlam])
    nlinarith only [hs, hk_hi, hkr, hlam, sq_nonneg lam]
  have hexp : L ^ 3 * (k : ℝ) ^ 2 * Real.exp (15 * μ) ≤
      Real.exp (-2 * μ) * Real.exp (15 * (C_M + 2)) * Real.exp ((12.8 : ℝ) * lam) := by
    calc L ^ 3 * (k : ℝ) ^ 2 * Real.exp (15 * μ)
        ≤ Real.exp (3 * lam) * Real.exp ((0.2 : ℝ) * lam) * Real.exp (15 * μ) := by
          rw [hL_exp, ← Real.exp_nat_mul]; push_cast
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk2 (Real.exp_nonneg _))
            (Real.exp_nonneg _)
      _ = Real.exp ((3.2 : ℝ) * lam + 15 * μ) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-2 * μ + 15 * (C_M + 2) + (12.8 : ℝ) * lam) :=
          Real.exp_le_exp.mpr (by linarith only [hμ_hi, hCM, hlam])
      _ = _ := by rw [Real.exp_add, Real.exp_add]
  have hBcL : (B : ℝ) + 1 ≤ c_const * L := by
    linarith only [(div_le_iff₀ hc_pos).mp (show ((B : ℝ) + 2) / c_const ≤ L by linarith only [hL_B])]
  have hce : c_const * (2048 * φ ^ 2) * (25 * Real.exp 2) * Real.exp (15 * (C_M + 2)) = 1 / 2 := by
    rw [hc_def, show (1 / (4096 * φ ^ 2)) * Real.exp (-15 * (C_M + 2)) * (1 / (25 * Real.exp 2)) *
        (2048 * φ ^ 2) * (25 * Real.exp 2) * Real.exp (15 * (C_M + 2)) =
      (1 / 2) * ((4096 * φ ^ 2)⁻¹ * (4096 * φ ^ 2)) * ((25 * Real.exp 2)⁻¹ * (25 * Real.exp 2)) *
        (Real.exp (-15 * (C_M + 2)) * Real.exp (15 * (C_M + 2))) by ring,
      inv_mul_cancel₀ (mul_pos (by norm_num) (sq_pos_of_pos hφ)).ne',
      inv_mul_cancel₀ (mul_pos (by norm_num) (Real.exp_pos 2)).ne', ← Real.exp_add,
      show -15 * (C_M + 2) + 15 * (C_M + 2) = 0 by ring, Real.exp_zero]; ring
  have hke : 0 < (k : ℝ) ^ 2 * Real.exp 2 := mul_pos (sq_pos_of_pos hkr) (Real.exp_pos 2)
  refine (le_of_mul_le_mul_right ?_ (mul_pos (by norm_num : (0 : ℝ) < 25) hke))
  calc ((B : ℝ) + 1) * Real.exp (15 * μ) * (2048 * φ ^ 2 * L ^ 2) * (25 * ((k : ℝ) ^ 2 * Real.exp 2))
      ≤ (c_const * L) * Real.exp (15 * μ) * (2048 * φ ^ 2 * L ^ 2) *
          (25 * ((k : ℝ) ^ 2 * Real.exp 2)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hBcL (Real.exp_nonneg _)) (by positivity)) (by positivity)
    _ = (c_const * (2048 * φ ^ 2) * (25 * Real.exp 2)) *
          (L ^ 3 * (k : ℝ) ^ 2 * Real.exp (15 * μ)) := by ring
    _ ≤ (c_const * (2048 * φ ^ 2) * (25 * Real.exp 2)) *
          (Real.exp (-2 * μ) * Real.exp (15 * (C_M + 2)) * Real.exp ((12.8 : ℝ) * lam)) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = (1 / 2) * Real.exp (-2 * μ) * Real.exp ((12.8 : ℝ) * lam) := by
        rw [← hce]; ring
    _ ≤ Real.exp (-2 * μ) * Real.exp ((12.8 : ℝ) * lam) := by
        linarith only [mul_pos (Real.exp_pos (-2 * μ)) (Real.exp_pos ((12.8 : ℝ) * lam))]
    _ ≤ Real.exp (-2 * μ) * (25 * ((16 : ℝ) ^ (2 * k) * (μ' ^ k / (k.factorial : ℝ)) ^ 2 *
          ((k : ℝ) ^ 2 * Real.exp 2))) :=
        mul_le_mul_of_nonneg_left (h5g.trans (mul_le_mul_of_nonneg_left hsq (by norm_num)))
          (Real.exp_nonneg _)
    _ = _ := by ring
private lemma pigeonhole_from_prime_sets {X L lam μ c_const C_M : ℝ} {P : Finset ℕ} {k B : ℕ}
    (A : Finset ℕ → Finset ℕ)
    (hX16 : 16 ≤ X) (hL_pos : 0 < L) (hL_exp : L = Real.exp lam)
    (hlam_ge : 200000 ≤ lam) (hc_const_pos : 0 < c_const)
    (hc_const_def : c_const = (1 / (4096 * (Nat.totient (4 * R0) : ℝ) ^ 2)) *
      Real.exp (-15 * (C_M + 2)) * (1 / (25 * Real.exp 2)))
    (hL_ge_B : ((B : ℝ) + 2) / c_const + 10 ≤ L)
    (hk_pos : 1 ≤ k) (hk_hi : (k : ℝ) ≤ 4 * lam) (hk_lo : 4 * lam - 1 ≤ (k : ℝ))
    (hμ_lo : (48 / 100) * lam ≤ μ) (hμ_hi : μ ≤ (52 / 100) * lam + C_M + 1)
    (hCM_lam : 100 * C_M ≤ lam)
    (hP_spec : ∀ ℓ ∈ P, ℓ.Prime ∧ 20000 < ℓ ∧ 100 * k ≤ ℓ)
    (hμ_def : μ = ∑ ℓ ∈ P, (1 : ℝ) / ((ℓ - 1 : ℕ) : ℝ))
    (hA_mem : ∀ {S : Finset ℕ}, S ∈ P.powersetCard k → ∀ p ∈ A S,
      p ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊ ∧ p.Prime ∧ p ≡ baseResidue [MOD 4 * R0] ∧
        (∏ ℓ ∈ S, ℓ) ∣ p - 1 ∧ ∀ ℓ ∈ P \ S, ¬ (ℓ ∣ p - 1))
    (hA_lb : ∀ {S : Finset ℕ}, S ∈ P.powersetCard k →
      (1 / 16) * (X * Real.exp (-μ) /
        (L * (Nat.totient (4 * R0) : ℝ) * (Nat.totient (∏ ℓ ∈ S, ℓ) : ℝ))) ≤ ((A S).card : ℝ))
    (hcop_pairs : ∀ {S₁ S₂ : Finset ℕ}, S₁ ∈ P.powersetCard k → S₂ ∈ P.powersetCard k →
      Disjoint S₁ S₂ →
      (1 / 4) * (((A S₁).card : ℝ) * ((A S₂).card : ℝ)) ≤
        (((A S₁ ×ˢ A S₂).filter (fun pq =>
          Nat.Coprime ((pq.1 - 1) / 2) ((pq.2 - 1) / 2))).card : ℝ)) :
    ∃ n : ℕ, 1 ≤ n ∧ B < unitGroupMult n := by
  classical
  have hX_pos : 0 < X := by linarith only [hX16]
  set φ : ℝ := (Nat.totient (4 * R0) : ℝ)
  have hφ_pos : 0 < φ :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.mul_pos (by norm_num) R0_props.2.1))
  have hk_r : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
  have hinv_le : ∀ ℓ ∈ P, (1 : ℝ) / ((ℓ - 1 : ℕ) : ℝ) ≤ 1 / (50 * (k : ℝ)) := fun ℓ hℓ =>
    one_div_le_one_div_of_le (mul_pos (by norm_num) hk_r)
      (by have := (hP_spec ℓ hℓ).2.2; exact_mod_cast (show 50 * k ≤ ℓ - 1 by omega))
  have hA_disj : ∀ {S₁ S₂ : Finset ℕ}, S₁ ∈ P.powersetCard k → S₂ ∈ P.powersetCard k →
      S₁ ≠ S₂ → Disjoint (A S₁) (A S₂) := fun {S₁ S₂} h1 h2 hne =>
    Finset.disjoint_left.mpr fun p hp1 hp2 => hne <| Finset.ext fun ℓ =>
      ⟨fun a => by_contra fun b => (hA_mem h2 p hp2).2.2.2.2 ℓ
          (Finset.mem_sdiff.mpr ⟨(Finset.mem_powersetCard.mp h1).1 a, b⟩)
          ((Finset.dvd_prod_of_mem _ a).trans (hA_mem h1 p hp1).2.2.2.1),
       fun b => by_contra fun a => (hA_mem h1 p hp1).2.2.2.2 ℓ
          (Finset.mem_sdiff.mpr ⟨(Finset.mem_powersetCard.mp h2).1 b, a⟩)
          ((Finset.dvd_prod_of_mem _ b).trans (hA_mem h2 p hp2).2.2.2.1)⟩
  let G : Finset ℕ × Finset ℕ → Finset (ℕ × ℕ) := fun SS =>
    (A SS.1 ×ˢ A SS.2).filter (fun pq => Nat.Coprime ((pq.1 - 1) / 2) ((pq.2 - 1) / 2))
  let DP := (P.powersetCard k ×ˢ P.powersetCard k).filter (fun SS => Disjoint SS.1 SS.2)
  let Pairs := DP.biUnion G
  have hPdj : (DP : Set (Finset ℕ × Finset ℕ)).PairwiseDisjoint G :=
    fun ⟨S₁, S₂⟩ h1 ⟨T₁, T₂⟩ h2 hne => Finset.disjoint_left.mpr fun ⟨p, q⟩ a b => hne <| by
      rcases Finset.mem_product.mp (Finset.mem_filter.mp h1).1 with ⟨hS₁, hS₂⟩
      rcases Finset.mem_product.mp (Finset.mem_filter.mp h2).1 with ⟨hT₁, hT₂⟩
      rcases Finset.mem_product.mp (Finset.mem_filter.mp a).1 with ⟨hp1, hq1⟩
      rcases Finset.mem_product.mp (Finset.mem_filter.mp b).1 with ⟨hp2, hq2⟩
      exact Prod.ext (by_contra fun h => Finset.disjoint_left.mp (hA_disj hS₁ hT₁ h) hp1 hp2)
        (by_contra fun h => Finset.disjoint_left.mp (hA_disj hS₂ hT₂ h) hq1 hq2)
  set μ' : ℝ := μ - 1 / 25
  have hμ'_lo : (47 / 100) * lam ≤ μ' := by dsimp only [μ']; linarith only [hμ_lo, hlam_ge]
  have hμ'_pos : 0 < μ' := by linarith only [hμ'_lo, hlam_ge]
  have hsym : ∀ Q : Finset ℕ, Q ⊆ P → μ - 1 / 50 ≤ ∑ ℓ ∈ Q, (1 : ℝ) / ((ℓ - 1 : ℕ) : ℝ) →
      μ' ^ k / (k.factorial : ℝ) ≤
        ∑ S ∈ Q.powersetCard k, (1 : ℝ) / (Nat.totient (∏ ℓ ∈ S, ℓ) : ℝ) := fun Q hQ hQh => by
    have hkε : (k : ℝ) * (1 / (50 * (k : ℝ))) = 1 / 50 := by field_simp [hk_r.ne']
    refine ((div_le_div_of_nonneg_right (pow_le_pow_left₀ hμ'_pos.le
      (by dsimp only [μ']; linarith only [hQh, hkε]) k) (Nat.cast_nonneg _)).trans
      (sum_powersetCard_prod_ge Q _ (1 / (50 * (k : ℝ)))
        (fun ℓ hℓ => ⟨one_div_nonneg.mpr (Nat.cast_nonneg _), hinv_le ℓ (hQ hℓ)⟩)
        (by positivity) k (by dsimp only [μ'] at hμ'_pos; linarith only [hQh, hkε, hμ'_pos]))).trans_eq
      (Finset.sum_congr rfl fun S hS => by
        have hsub := (Finset.mem_powersetCard.mp hS).1.trans hQ
        rw [(prod_primes_properties S fun ℓ hℓ => ⟨(hP_spec ℓ (hsub hℓ)).1,
          le_trans (by norm_num) (hP_spec ℓ (hsub hℓ)).2.1.le⟩).2.2.2.1, Nat.cast_prod]
        simp only [one_div, Finset.prod_inv_distrib])
  set W : ℝ := μ' ^ k / (k.factorial : ℝ)
  have hW_pos : 0 < W := div_pos (pow_pos hμ'_pos k) (Nat.cast_pos.mpr (Nat.factorial_pos k))
  have hPairs_lb : (1 / (1024 * φ ^ 2)) * (X ^ 2 * Real.exp (-2 * μ) / L ^ 2) * W ^ 2 ≤
      (Pairs.card : ℝ) := by
    rw [show (Pairs.card : ℝ) = ∑ SS ∈ DP, ((G SS).card : ℝ) by
      exact_mod_cast Finset.card_biUnion hPdj]
    set C0 : ℝ := (1 / 16) * (X * Real.exp (-μ) / (L * φ))
    have hDP : DP = (P.powersetCard k).biUnion fun S₁ =>
        ((P \ S₁).powersetCard k).image (fun S₂ => (S₁, S₂)) := by
      ext ⟨S₁, S₂⟩
      simp only [DP, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image,
        Finset.mem_powersetCard, Prod.mk.injEq, Finset.subset_sdiff]
      exact ⟨fun ⟨⟨a, b, c⟩, d⟩ => ⟨S₁, a, S₂, ⟨⟨b, d.symm⟩, c⟩, rfl, rfl⟩,
        fun ⟨_, a, _, ⟨⟨b, d⟩, c⟩, e1, e2⟩ => e1 ▸ e2 ▸ ⟨⟨a, b, c⟩, d.symm⟩⟩
    have hsum2 : W ^ 2 ≤ ∑ S₁ ∈ P.powersetCard k, ((1 : ℝ) / (Nat.totient (∏ ℓ ∈ S₁, ℓ) : ℝ)) *
        ∑ S₂ ∈ (P \ S₁).powersetCard k, (1 : ℝ) / (Nat.totient (∏ ℓ ∈ S₂, ℓ) : ℝ) := by
      rw [sq]
      refine ((mul_le_mul_of_nonneg_right (hsym P Finset.Subset.rfl (by linarith only [hμ_def]))
        hW_pos.le).trans_eq (Finset.sum_mul _ _ _)).trans (Finset.sum_le_sum fun S₁ hS₁ =>
          mul_le_mul_of_nonneg_left (hsym (P \ S₁) Finset.sdiff_subset (by
            rcases Finset.mem_powersetCard.mp hS₁ with ⟨hsub, hcard⟩
            have hsh : ∑ ℓ ∈ S₁, (1 : ℝ) / ((ℓ - 1 : ℕ) : ℝ) ≤ 1 / 50 :=
              (Finset.sum_le_sum (g := fun _ => (1 : ℝ) / (50 * (k : ℝ))) fun ℓ hℓ =>
                hinv_le ℓ (hsub hℓ)).trans_eq (by
                  rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_one_div,
                    mul_comm (50 : ℝ), ← div_div, div_self hk_r.ne'])
            have hsp : μ = ∑ ℓ ∈ P \ S₁, (1 : ℝ) / ((ℓ - 1 : ℕ) : ℝ) +
                ∑ ℓ ∈ S₁, (1 : ℝ) / ((ℓ - 1 : ℕ) : ℝ) := by
              rw [hμ_def, ← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hsub]
            linarith only [hsp, hsh])) (one_div_nonneg.mpr (Nat.cast_nonneg _)))
    refine ((show (1 / (1024 * φ ^ 2)) * (X ^ 2 * Real.exp (-2 * μ) / L ^ 2) * W ^ 2 =
        (1 / 4) * C0 ^ 2 * W ^ 2 by
          dsimp only [C0]
          rw [show Real.exp (-2 * μ) = Real.exp (-μ) * Real.exp (-μ) by
            rw [← Real.exp_add]; congr 1; ring]; ring).trans_le
        (mul_le_mul_of_nonneg_left hsum2 (by positivity))).trans ?_
    rw [hDP, Finset.sum_biUnion fun S₁ _ T₁ _ hne => Finset.disjoint_left.mpr fun _ a b => by
      rcases Finset.mem_image.mp a with ⟨_, _, e1⟩; rcases Finset.mem_image.mp b with ⟨_, _, e2⟩
      exact hne (Prod.mk.inj (e1.trans e2.symm)).1, Finset.mul_sum]
    refine Finset.sum_le_sum fun S₁ hS₁ => ?_
    rw [Finset.sum_image fun _ _ _ _ e => (Prod.mk.inj e).2, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_le_sum fun S₂ hS₂d => ?_
    rcases Finset.mem_powersetCard.mp hS₂d with ⟨hsd, hc2⟩
    obtain ⟨hs2, hdj⟩ := Finset.subset_sdiff.mp hsd
    have hS₂ : S₂ ∈ P.powersetCard k := Finset.mem_powersetCard.mpr ⟨hs2, hc2⟩
    exact ((show (1 / 4) * C0 ^ 2 * ((1 : ℝ) / (Nat.totient (∏ ℓ ∈ S₁, ℓ) : ℝ)) *
        ((1 : ℝ) / (Nat.totient (∏ ℓ ∈ S₂, ℓ) : ℝ)) =
      (1 / 4) * ((C0 / (Nat.totient (∏ ℓ ∈ S₁, ℓ) : ℝ)) *
        (C0 / (Nat.totient (∏ ℓ ∈ S₂, ℓ) : ℝ))) by ring).trans_le
      (mul_le_mul_of_nonneg_left (mul_le_mul (by simpa only [C0, div_div, mul_div_assoc] using hA_lb hS₁)
        (by simpa only [C0, div_div, mul_div_assoc] using hA_lb hS₂)
        (by positivity) (Nat.cast_nonneg _)) (by norm_num))).trans (hcop_pairs hS₁ hS₂ hdj.symm)
  let Nset := (Finset.Icc 1 ⌊X ^ 2⌋₊).filter (fun n => 2 * k ≤ (P.filter (· ∣ n)).card)
  let PairsLt := Pairs.filter (fun pq => pq.1 < pq.2)
  have hPL_card : (Pairs.card : ℝ) ≤ 2 * (PairsLt.card : ℝ) := by
    have hsub : Pairs.filter (fun pq => ¬ pq.1 < pq.2) ⊆ PairsLt.image Prod.swap := by
      rintro ⟨p, q⟩ h
      rcases Finset.mem_filter.mp h with ⟨hP', hnlt⟩
      rcases Finset.mem_biUnion.mp hP' with ⟨⟨S₁, S₂⟩, hSS, hm⟩
      rcases Finset.mem_filter.mp hSS with ⟨hpr, hdj⟩
      rcases Finset.mem_product.mp hpr with ⟨hS₁, hS₂⟩
      rcases Finset.mem_filter.mp hm with ⟨hpq, hcop⟩
      rcases Finset.mem_product.mp hpq with ⟨hpA, hqA⟩
      have hne : p ≠ q := fun e => Finset.disjoint_left.mp (hA_disj hS₁ hS₂ fun es => by
        rw [← es, Finset.disjoint_self_iff_empty] at hdj
        have := (Finset.mem_powersetCard.mp hS₁).2; rw [hdj, Finset.card_empty] at this; omega)
        hpA (e ▸ hqA)
      exact Finset.mem_image.mpr ⟨(q, p), Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
        ⟨(S₂, S₁), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hS₂, hS₁⟩, hdj.symm⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hqA, hpA⟩, hcop.symm⟩⟩, by omega⟩, rfl⟩
    have hc := (Finset.card_le_card hsub).trans Finset.card_image_le
    have ht := Finset.card_filter_add_card_filter_not (s := Pairs) (fun pq => pq.1 < pq.2)
    exact_mod_cast (show Pairs.card ≤ 2 * PairsLt.card by change PairsLt.card + _ = _ at ht; omega)
  have hp_info : ∀ {S p}, S ∈ P.powersetCard k → p ∈ A S →
      2 * ((p - 1) / 2) + 1 = p ∧ 1 ≤ (p - 1) / 2 ∧ (((p - 1) / 2 : ℕ) : ℝ) ≤ X ∧
        Odd ((p - 1) / 2) ∧ (2 * ((p - 1) / 2) + 1).Prime ∧
        (∀ ℓ ∈ S, ℓ ∈ P ∧ ℓ ∣ (p - 1) / 2) := fun {S p} hS hp => by
    obtain ⟨hI, hpp, hpb, hpd, _⟩ := hA_mem hS p hp
    have hp5 : 5 ≤ p := by
      have := Nat.lt_of_floor_lt (Finset.mem_Ioc.mp hI).1
      exact_mod_cast (show (5 : ℝ) ≤ p by linarith only [this, hX16])
    have heq : 2 * ((p - 1) / 2) + 1 = p := by
      obtain ⟨m, rfl⟩ := hpp.odd_of_ne_two (by omega); omega
    have hp4 : p % 4 = 3 := ((Nat.ModEq.of_dvd (dvd_mul_right 4 R0) hpb).trans baseResidue_spec.1)
    have hhi : (p : ℝ) ≤ 2 * X :=
      (Nat.cast_le.mpr (Finset.mem_Ioc.mp hI).2).trans (Nat.floor_le (by linarith only [hX_pos]))
    have heqr : 2 * (((p - 1) / 2 : ℕ) : ℝ) + 1 = p := by exact_mod_cast heq
    refine ⟨heq, by omega, by linarith only [hhi, heqr], ⟨(p - 3) / 4, by omega⟩, heq.symm ▸ hpp,
      fun ℓ hℓ => ?_⟩
    have hℓP := (Finset.mem_powersetCard.mp hS).1 hℓ
    obtain ⟨hℓp, hℓgt, _⟩ := hP_spec ℓ hℓP
    exact ⟨hℓP, (hℓp.dvd_mul.mp (show ℓ ∣ 2 * ((p - 1) / 2) by
      rw [show 2 * ((p - 1) / 2) = p - 1 by omega]
      exact (Finset.dvd_prod_of_mem _ hℓ).trans hpd)).resolve_left fun h2 => by
      have := (Nat.prime_dvd_prime_iff_eq hℓp Nat.prime_two).mp h2; omega⟩
  have hprops : ∀ pq ∈ PairsLt,
      let d₁ := (pq.1 - 1) / 2; let d₂ := (pq.2 - 1) / 2
      2 * d₁ + 1 = pq.1 ∧ 2 * d₂ + 1 = pq.2 ∧ d₁ < d₂ ∧ Odd d₁ ∧ Nat.Coprime d₁ d₂ ∧
        (2 * d₁ + 1).Prime ∧ (2 * d₂ + 1).Prime ∧ d₁ * d₂ ∈ Nset := by
    rintro ⟨p, q⟩ hpq
    rcases Finset.mem_filter.mp hpq with ⟨hP', hlt⟩
    rcases Finset.mem_biUnion.mp hP' with ⟨⟨S₁, S₂⟩, hSS, hm⟩
    rcases Finset.mem_filter.mp hSS with ⟨hpr, hdj⟩
    rcases Finset.mem_product.mp hpr with ⟨hS₁, hS₂⟩
    rcases Finset.mem_filter.mp hm with ⟨hpqA, hcop⟩
    obtain ⟨e1, p1, x1, o1, pr1, dv1⟩ := hp_info hS₁ (Finset.mem_product.mp hpqA).1
    obtain ⟨e2, p2, x2, _, pr2, dv2⟩ := hp_info hS₂ (Finset.mem_product.mp hpqA).2
    have hsub : S₁ ∪ S₂ ⊆ P.filter (· ∣ ((p - 1) / 2) * ((q - 1) / 2)) := fun ℓ hℓ =>
      (Finset.mem_union.mp hℓ).elim
        (fun h => Finset.mem_filter.mpr ⟨(dv1 ℓ h).1, (dv1 ℓ h).2.trans (dvd_mul_right _ _)⟩)
        (fun h => Finset.mem_filter.mpr ⟨(dv2 ℓ h).1, (dv2 ℓ h).2.trans (dvd_mul_left _ _)⟩)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdj, (Finset.mem_powersetCard.mp hS₁).2,
      (Finset.mem_powersetCard.mp hS₂).2, ← two_mul] at hc
    exact ⟨e1, e2, by omega, o1, hcop, pr1, pr2, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos p1 p2, Nat.le_floor (by
        rw [Nat.cast_mul, sq]; exact mul_le_mul x1 x2 (Nat.cast_nonneg _) hX_pos.le)⟩, hc⟩⟩
  have hsum_m : (PairsLt.card : ℝ) ≤ ∑ n ∈ Nset, (unitGroupMult n : ℝ) := by
    rw [← Nat.cast_sum]
    refine Nat.cast_le.mpr ((Finset.card_eq_sum_card_fiberwise
      fun pq h => (hprops pq h).2.2.2.2.2.2.2).trans_le (Finset.sum_le_sum fun n hn => ?_))
    set Fn := PairsLt.filter (fun pq => ((pq.1 - 1) / 2) * ((pq.2 - 1) / 2) = n)
    let g : ℕ × ℕ → ℕ × ℕ := fun pq => ((pq.1 - 1) / 2, (pq.2 - 1) / 2)
    have hm := two_mul_card_le_unitGroupMult (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
      (Fn.image g) fun _ hx => by
        rcases Finset.mem_image.mp hx with ⟨pq, hF, rfl⟩
        obtain ⟨_, _, c1, c2, c3, c4, c5, _⟩ := hprops pq (Finset.mem_filter.mp hF).1
        exact ⟨c1, c2, c3, c4, c5, (Finset.mem_filter.mp hF).2⟩
    have hci : (Fn.image g).card = Fn.card :=
      Finset.card_image_of_injOn fun p1 h1 p2 h2 e => by
        have q1 : 2 * ((p1.1 - 1) / 2) + 1 = p1.1 := (hprops p1 (Finset.mem_filter.mp h1).1).1
        have q2 : 2 * ((p2.1 - 1) / 2) + 1 = p2.1 := (hprops p2 (Finset.mem_filter.mp h2).1).1
        have r1 : 2 * ((p1.2 - 1) / 2) + 1 = p1.2 := (hprops p1 (Finset.mem_filter.mp h1).1).2.1
        have r2 : 2 * ((p2.2 - 1) / 2) + 1 = p2.2 := (hprops p2 (Finset.mem_filter.mp h2).1).2.1
        have e1 : (p1.1 - 1) / 2 = (p2.1 - 1) / 2 := (Prod.mk.inj e).1
        have e2 : (p1.2 - 1) / 2 = (p2.2 - 1) / 2 := (Prod.mk.inj e).2
        exact Prod.ext (by omega) (by omega)
    rw [hci] at hm; omega
  have hN_ub : (16 : ℝ) ^ (2 * k) * (Nset.card : ℝ) ≤ X ^ 2 * Real.exp (15 * μ) := hμ_def ▸
    (card_high_omega_le P (fun ℓ hℓ => ⟨(hP_spec ℓ hℓ).1,
      le_trans (by norm_num) (hP_spec ℓ hℓ).2.1.le⟩) ⌊X ^ 2⌋₊ (2 * k)).trans
      (mul_le_mul_of_nonneg_right (Nat.floor_le (sq_nonneg X)) (Real.exp_nonneg _))
  have hden_pos : 0 < 2048 * φ ^ 2 * L ^ 2 := by positivity
  have hPL2 : X ^ 2 * Real.exp (-2 * μ) * W ^ 2 ≤ (PairsLt.card : ℝ) * (2048 * φ ^ 2 * L ^ 2) := by
    have hm := mul_le_mul_of_nonneg_right hPairs_lb hden_pos.le
    rw [show (1 / (1024 * φ ^ 2)) * (X ^ 2 * Real.exp (-2 * μ) / L ^ 2) * W ^ 2 *
        (2048 * φ ^ 2 * L ^ 2) = 2 * (X ^ 2 * Real.exp (-2 * μ) * W ^ 2) by
      field_simp [hφ_pos.ne', hL_pos.ne']; ring] at hm
    linarith only [hm, mul_le_mul_of_nonneg_right hPL_card hden_pos.le]
  have hB_lt : ((B : ℝ) + 1) * (Nset.card : ℝ) ≤ (PairsLt.card : ℝ) :=
    le_of_mul_le_mul_right (le_of_mul_le_mul_left (by
      have hg := pigeonhole_exp_bound hL_pos hL_exp hlam_ge hφ_pos hc_const_pos hc_const_def
        hL_ge_B hk_pos hk_hi hk_lo hμ'_lo hμ_hi hCM_lam
      calc (16 : ℝ) ^ (2 * k) * (((B : ℝ) + 1) * (Nset.card : ℝ) * (2048 * φ ^ 2 * L ^ 2))
          = ((B : ℝ) + 1) * (2048 * φ ^ 2 * L ^ 2) * ((16 : ℝ) ^ (2 * k) * (Nset.card : ℝ)) := by ring
        _ ≤ ((B : ℝ) + 1) * (2048 * φ ^ 2 * L ^ 2) * (X ^ 2 * Real.exp (15 * μ)) :=
            mul_le_mul_of_nonneg_left hN_ub (by positivity)
        _ = X ^ 2 * (((B : ℝ) + 1) * Real.exp (15 * μ) * (2048 * φ ^ 2 * L ^ 2)) := by ring
        _ ≤ X ^ 2 * (Real.exp (-2 * μ) * ((16 : ℝ) ^ (2 * k) * W ^ 2)) :=
            mul_le_mul_of_nonneg_left hg (sq_nonneg X)
        _ = (16 : ℝ) ^ (2 * k) * (X ^ 2 * Real.exp (-2 * μ) * W ^ 2) := by ring
        _ ≤ (16 : ℝ) ^ (2 * k) * ((PairsLt.card : ℝ) * (2048 * φ ^ 2 * L ^ 2)) :=
            mul_le_mul_of_nonneg_left hPL2 (by positivity)) (by positivity)) hden_pos
  have hPL_pos : 0 < (PairsLt.card : ℝ) := by
    have : 0 < (Pairs.card : ℝ) := lt_of_lt_of_le (by positivity) hPairs_lb
    linarith only [this, hPL_card]
  have hN_pos : (0 : ℝ) < Nset.card := Nat.cast_pos.mpr (Finset.card_pos.mpr
    (let ⟨pq, h⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hPL_pos); ⟨_, (hprops pq h).2.2.2.2.2.2.2⟩))
  by_contra hall
  have hub : ∑ n ∈ Nset, (unitGroupMult n : ℝ) ≤ (Nset.card : ℝ) * B :=
    (Finset.sum_le_sum (g := fun _ => (B : ℝ)) fun n hn => Nat.cast_le.mpr
      (le_of_not_gt fun h => hall ⟨n, (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1, h⟩))
      |>.trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
  linarith only [hB_lt, hsum_m, hub, hN_pos]
private lemma coprime_pairs_density {X L μ : ℝ} {P S₁ S₂ : Finset ℕ} {k Z : ℕ}
    (A : Finset ℕ → Finset ℕ) (hX16 : 16 ≤ X) (hL_pos : 0 < L) (hZ_ge : 20001 ≤ Z)
    (hP : ∀ ℓ ∈ P, ℓ.Prime ∧ 20000 < ℓ ∧ ℓ ≤ Z)
    (hS₁ : S₁ ∈ P.powersetCard k) (hS₂ : S₂ ∈ P.powersetCard k) (hdisj : Disjoint S₁ S₂)
    (hA_def : ∀ {S : Finset ℕ}, S ∈ P.powersetCard k → ∀ p ∈ A S,
      p ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊ ∧ p.Prime ∧ p ≡ baseResidue [MOD 4 * R0] ∧
        (∏ ℓ ∈ S, ℓ) ∣ p - 1 ∧ ∀ ℓ ∈ P \ S, ¬ (ℓ ∣ p - 1))
    (hA_lb : ∀ {S : Finset ℕ}, S ∈ P.powersetCard k →
      (1 / 16) * (X * Real.exp (-μ) /
        (L * (Nat.totient (4 * R0) : ℝ) * (Nat.totient (∏ ℓ ∈ S, ℓ) : ℝ))) ≤ ((A S).card : ℝ))
    (hA_r_ub : ∀ {S : Finset ℕ}, S ∈ P.powersetCard k → ∀ {r : ℕ},
      r.Prime → 20000 < r → r ≤ Z → r ∉ P →
      (((A S).filter (fun p => r ∣ p - 1)).card : ℝ) ≤ (80 / ((r - 1 : ℕ) : ℝ)) * ((A S).card : ℝ))
    (hratio_small : 4 * (16 * L * (Nat.totient (4 * R0) : ℝ) * Real.exp μ) ^ 2 / (Z : ℝ) ≤ 1 / 4) :
    (1 / 4) * (((A S₁).card : ℝ) * ((A S₂).card : ℝ)) ≤
      (((A S₁ ×ˢ A S₂).filter (fun pq =>
        Nat.Coprime ((pq.1 - 1) / 2) ((pq.2 - 1) / 2))).card : ℝ) := by
  classical
  have hXp : 0 < X := by linarith only [hX16]
  set φ : ℝ := (Nat.totient (4 * R0) : ℝ)
  have hφp : 0 < φ := Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.mul_pos (by norm_num) R0_props.2.1))
  let dS : Finset ℕ → ℕ := fun S => ∏ ℓ ∈ S, ℓ
  have hdS : ∀ {S : Finset ℕ}, S ∈ P.powersetCard k →
      0 < dS S ∧ (∀ q : ℕ, q.Prime → (q ∣ dS S ↔ q ∈ S)) := fun hS =>
    let hp := prod_primes_properties _ fun ℓ hℓ =>
      let h := hP ℓ ((Finset.mem_powersetCard.mp hS).1 hℓ); ⟨h.1, le_trans (by norm_num) h.2.1.le⟩
    ⟨hp.2.1, hp.2.2.1⟩
  let F : ℕ → Finset (ℕ × ℕ) := fun r => ((A S₁).filter (r ∣ · - 1)) ×ˢ ((A S₂).filter (r ∣ · - 1))
  let Rmid := ((Finset.Ioc 20000 Z).filter Nat.Prime) \ P
  let Rhi := (Finset.Ioc Z ⌊2 * X⌋₊).filter Nat.Prime
  have hdv1 : ∀ {p r : ℕ}, p ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊ → p.Prime → r ∣ (p - 1) / 2 → r ∣ p - 1 :=
    fun hI hp hr => hr.trans (Nat.div_dvd_of_dvd (even_iff_two_dvd.mp (by
      obtain ⟨m, rfl⟩ := hp.odd_of_ne_two fun e => not_lt_of_ge hX16
        ((Nat.lt_of_floor_lt (e ▸ (Finset.mem_Ioc.mp hI).1)).trans (by norm_num))
      exact ⟨m, by omega⟩)))
  have hsub : (A S₁ ×ˢ A S₂).filter (fun pq => ¬ Nat.Coprime ((pq.1 - 1) / 2) ((pq.2 - 1) / 2)) ⊆
      Rmid.biUnion F ∪ Rhi.biUnion F := fun ⟨p, q⟩ hpq => by
    rcases Finset.mem_filter.mp hpq with ⟨hpr, hnc⟩
    obtain ⟨hpI, hpp, hpb, _, hpn⟩ := hA_def hS₁ p (Finset.mem_product.mp hpr).1
    obtain ⟨hqI, hqp, _, _, hqn⟩ := hA_def hS₂ q (Finset.mem_product.mp hpr).2
    obtain ⟨r, hrp, hrd⟩ := Nat.exists_prime_and_dvd hnc
    have hrp1 := hdv1 hpI hpp (hrd.trans (Nat.gcd_dvd_left _ _))
    have hrq1 := hdv1 hqI hqp (hrd.trans (Nat.gcd_dvd_right _ _))
    have hgt : 20000 < r := lt_of_not_ge fun hle => by
      have hne2 : r ≠ 2 := fun e => by
        have h4 : p % 4 = 3 := (Nat.ModEq.of_dvd (dvd_mul_right 4 R0) hpb).trans baseResidue_spec.1
        have := e ▸ hrd.trans (Nat.gcd_dvd_left _ _); omega
      have hrR := (R0_props.2.2.1 r hrp).mpr ⟨lt_of_le_of_ne hrp.two_le hne2.symm, hle⟩
      exact hrp.not_dvd_one ((Nat.modEq_iff_dvd' (by norm_num)).mp
        (((Nat.modEq_iff_dvd' hpp.one_lt.le).mpr hrp1).trans
          ((Nat.ModEq.of_dvd (hrR.trans (dvd_mul_left R0 4)) hpb).trans
            (Nat.ModEq.of_dvd hrR baseResidue_spec.2.1))))
    have hnotP : r ∉ P := fun h => if h1 : r ∈ S₁
      then hqn r (Finset.mem_sdiff.mpr ⟨h, Finset.disjoint_left.mp hdisj h1⟩) hrq1
      else hpn r (Finset.mem_sdiff.mpr ⟨h, h1⟩) hrp1
    have hmem : (p, q) ∈ F r := Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hpr).1, hrp1⟩,
       Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hpr).2, hrq1⟩⟩
    exact Finset.mem_union.mpr (if hrZ : r ≤ Z then Or.inl (Finset.mem_biUnion.mpr
        ⟨r, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hgt, hrZ⟩, hrp⟩, hnotP⟩, hmem⟩)
      else Or.inr (Finset.mem_biUnion.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
        ⟨lt_of_not_ge hrZ, (Nat.le_of_dvd (Nat.sub_pos_of_lt hpp.one_lt) hrp1).trans
          ((Nat.sub_le p 1).trans (Finset.mem_Ioc.mp hpI).2)⟩, hrp⟩, hmem⟩))
  have hbi : ∀ R : Finset ℕ, ((R.biUnion F).card : ℝ) ≤
      ∑ r ∈ R, (((A S₁).filter (r ∣ · - 1)).card : ℝ) *
        (((A S₂).filter (r ∣ · - 1)).card : ℝ) := fun R => by
    simp only [← Nat.cast_mul, ← Nat.cast_sum]
    exact Nat.cast_le.mpr (Finset.card_biUnion_le.trans_eq
      (Finset.sum_congr rfl fun _ _ => Finset.card_product _ _))
  set C : ℝ := ((A S₁).card : ℝ) * ((A S₂).card : ℝ)
  have hCnn : 0 ≤ C := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hmid : ((Rmid.biUnion F).card : ℝ) ≤ (1 / 2) * C := ((hbi Rmid).trans
    ((Finset.sum_le_sum (g := fun r => (6400 * ((1 : ℝ) / ((r - 1 : ℕ) : ℝ) ^ 2)) * C) fun r hr => by
      rcases Finset.mem_sdiff.mp hr with ⟨hf, hn⟩
      rcases Finset.mem_filter.mp hf with ⟨hI, hrp⟩
      rcases Finset.mem_Ioc.mp hI with ⟨h1, h2⟩
      exact (mul_le_mul (hA_r_ub hS₁ hrp h1 h2 hn) (hA_r_ub hS₂ hrp h1 h2 hn)
        (Nat.cast_nonneg _) (mul_nonneg (div_nonneg (by norm_num) (Nat.cast_nonneg _))
          (Nat.cast_nonneg _))).trans_eq (by dsimp only [C]; ring)).trans_eq
      (by rw [← Finset.sum_mul, ← Finset.mul_sum]))).trans (mul_le_mul_of_nonneg_right
      (by linarith only [sum_inv_pred_sq_le Rmid fun r hr =>
            (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hr).1).1).1]) hCnn)
  set G : ℝ := 16 * L * φ * Real.exp μ
  have hGnn : 0 ≤ G := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hL_pos.le) hφp.le)
    (Real.exp_nonneg μ)
  have htr : ∀ {S : Finset ℕ}, S ∈ P.powersetCard k → ∀ r ∈ Rhi,
      (((A S).filter (r ∣ · - 1)).card : ℝ) ≤ 2 * (G * ((A S).card : ℝ)) / (r : ℝ) :=
    fun {S} hS r hr => by
      obtain ⟨hpos, hdvd⟩ := hdS hS
      rcases Finset.mem_filter.mp hr with ⟨hI, hrp⟩
      have hcop : Nat.Coprime (dS S) r := (hrp.coprime_iff_not_dvd.mpr fun h => not_lt_of_ge
        (hP r ((Finset.mem_powersetCard.mp hS).1 ((hdvd r hrp).mp h))).2.2 (Finset.mem_Ioc.mp hI).1).symm
      have hc : (((A S).filter (r ∣ · - 1)).card : ℝ) ≤ 2 * X / ((dS S : ℝ) * r) :=
        (Nat.cast_le.mpr (Finset.card_le_card fun p hp =>
          let ⟨hpA, hr1⟩ := Finset.mem_filter.mp hp; let ⟨pI, _, _, hd, _⟩ := hA_def hS p hpA
          Finset.mem_filter.mpr ⟨pI, hcop.mul_dvd_of_dvd_of_dvd hd hr1⟩)).trans
          (card_large_prime_dvd_le (by linarith only [hX16]) hpos hrp.pos)
      have htp : (0 : ℝ) < Nat.totient (dS S) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hpos)
      have hid : X / (Nat.totient (dS S) : ℝ) =
          G * ((1 / 16) * (X * Real.exp (-μ) / (L * φ * (Nat.totient (dS S) : ℝ)))) := by
        have h1 : L * φ ≠ 0 := mul_ne_zero hL_pos.ne' hφp.ne'
        have h2 : Real.exp μ * Real.exp (-μ) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        rw [show G * ((1 / 16) * (X * Real.exp (-μ) / (L * φ * (Nat.totient (dS S) : ℝ)))) =
          ((L * φ) * ((X / (Nat.totient (dS S) : ℝ)) * (Real.exp μ * Real.exp (-μ)))) / (L * φ) by
            dsimp only [G, div_eq_mul_inv]; ring, h2, mul_one, mul_div_cancel_left₀ _ h1]
      have hx : X / (dS S : ℝ) ≤ G * ((A S).card : ℝ) :=
        (div_le_div_of_nonneg_left hXp.le htp (Nat.cast_le.mpr (Nat.totient_le _))).trans
          (hid.trans_le (mul_le_mul_of_nonneg_left (hA_lb hS) hGnn))
      exact (hc.trans_eq (by rw [div_mul_eq_div_div, mul_div_assoc])).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx zero_le_two) (Nat.cast_nonneg r))
  have hGC : 0 ≤ 4 * G ^ 2 * C := mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg G)) hCnn
  have hhi : ((Rhi.biUnion F).card : ℝ) ≤ (1 / 4) * C := ((hbi Rhi).trans
    ((Finset.sum_le_sum (s := Rhi) (g := fun r : ℕ => (4 * G ^ 2 * C) * ((1 : ℝ) / (r : ℝ) ^ 2))
      fun r hr => (mul_le_mul (htr hS₁ r hr) (htr hS₂ r hr) (Nat.cast_nonneg _)
        (div_nonneg (mul_nonneg zero_le_two (mul_nonneg hGnn (Nat.cast_nonneg _)))
          (Nat.cast_nonneg r))).trans_eq
        (by dsimp only [C]; simp only [div_eq_mul_inv]; ring)).trans_eq
      (by rw [← Finset.mul_sum]))).trans
    (((mul_le_mul_of_nonneg_left (sum_inv_sq_gt_le Rhi (by omega) fun r hr =>
      (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1).1) hGC).trans_eq
      (by ring : (4 * G ^ 2 * C) * (1 / (Z : ℝ)) = (4 * G ^ 2 / (Z : ℝ)) * C)).trans
      (mul_le_mul_of_nonneg_right hratio_small hCnn))
  have hu : (((A S₁ ×ˢ A S₂).filter
      (fun pq => ¬ Nat.Coprime ((pq.1 - 1) / 2) ((pq.2 - 1) / 2))).card : ℝ) ≤
      ((Rmid.biUnion F).card : ℝ) + ((Rhi.biUnion F).card : ℝ) := by
    rw [← Nat.cast_add]
    exact Nat.cast_le.mpr ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _))
  have hsp : C =
      (((A S₁ ×ˢ A S₂).filter (fun pq => Nat.Coprime ((pq.1 - 1) / 2) ((pq.2 - 1) / 2))).card : ℝ) +
      (((A S₁ ×ˢ A S₂).filter
        (fun pq => ¬ Nat.Coprime ((pq.1 - 1) / 2) ((pq.2 - 1) / 2))).card : ℝ) := by
    dsimp only [C]; rw [← Nat.cast_mul, ← Nat.cast_add]
    exact congr_arg Nat.cast ((Finset.card_product (A S₁) (A S₂)).symm.trans
      (Finset.card_filter_add_card_filter_not _).symm)
  linarith only [hsp, hu, hmid, hhi]
private lemma exp_ge_two_pow {n : ℕ} {x : ℝ} (hx : (n : ℝ) ≤ x) : ((2 : ℝ) ^ n) ≤ Real.exp x :=
  ((pow_le_pow_left₀ zero_le_two (le_trans (by norm_num) Real.exp_one_gt_d9.le) n).trans_eq
    (by rw [← Real.exp_nat_mul, mul_one])).trans (Real.exp_le_exp.mpr hx)
private theorem unitGroupMult_unbounded_of_lp (hLP : LandauPageThetaAP) :
    ∀ B : ℕ, ∃ n : ℕ, 1 ≤ n ∧ B < unitGroupMult n := by
  classical
  have hR0_pos : 0 < R0 := R0_props.2.1
  obtain ⟨α, X₂, hα_pos, hα_hi, hX₂_16, hLP_ap⟩ := hLP (4 * R0)
  obtain ⟨W₀, hW₀_2, hW₀_e⟩ : ∃ W₀ : ℝ, X₂ ≤ W₀ ∧ Real.exp ((18 / α) ^ 2) ≤ W₀ :=
    ⟨max X₂ (Real.exp ((18 / α) ^ 2)), le_max_left _ _, le_max_right _ _⟩
  have hW₀_16 : 16 ≤ W₀ := hX₂_16.trans hW₀_2
  have hdyad1 : ∀ W : ℝ, W₀ ≤ W → |thetaDyadicAP W 1 0 - W| ≤ W / 200000 := fun W hW => by
    obtain ⟨dW, hdW, _, _, _, hapW⟩ := hLP_ap W (hW₀_2.trans hW)
    have hnd : ¬ (dW ∣ 1) := fun hd => by
      have h1 := Nat.eq_one_of_dvd_one hd
      rcases hdW with rfl | hgt
      · exact Nat.zero_ne_one h1
      · omega
    have huW : 18 ≤ α * Real.sqrt (Real.log W) := by
      have hs := Real.sqrt_le_sqrt ((Real.log_exp _).symm.trans_le
        (Real.log_le_log (Real.exp_pos _) (hW₀_e.trans hW)))
      rw [Real.sqrt_sq (by positivity), div_le_iff₀ hα_pos] at hs; linarith only [hs]
    have h := hapW 1 le_rfl (Nat.le_floor (by simpa using Real.one_le_exp (by linarith only [huW])))
      0 (Nat.coprime_one_right 0)
    simp only [hnd, and_false, ↓reduceIte, sub_zero, Nat.totient_one, Nat.cast_one, div_one] at h
    have hW0 : 0 ≤ W := by linarith only [hW₀_16, hW]
    exact h.trans (by simpa [div_eq_mul_inv, neg_mul, Real.exp_neg] using
      mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num)
        ((by norm_num : (200000 : ℝ) ≤ 2 ^ (18 : ℕ)).trans
          (exp_ge_two_pow (n := 18) (by push_cast; exact huW)))) hW0)
  intro B
  set φR : ℝ := (Nat.totient (4 * R0) : ℝ)
  have hφR_pos : 0 < φR := Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.mul_pos (by norm_num) hR0_pos))
  set c_const : ℝ := (1 / (4096 * φR ^ 2)) * Real.exp (-15 * ((5 : ℝ) + 2)) * (1 / (25 * Real.exp 2))
  have hc_pos : 0 < c_const := by positivity
  set M_R : ℝ := 1 + (Real.log (4 * (R0 : ℝ))) ^ 2 + (Real.log (4096 * φR ^ 2 + 10)) ^ 2
  set K_α : ℝ := 4096 * M_R / α ^ 2 + 1000
  obtain ⟨lam, hlam_ge, hlam_W, hlam_C, hlam_X2, hlam_B, hlam_K⟩ : ∃ lam : ℝ,
      200000 ≤ lam ∧ 1000000 * W₀ * Real.log (2 * W₀) ≤ lam ∧
      1000 * (40 + |Real.log (α / 16)|) ≤ lam ∧ Real.log (Real.log X₂ + 10) + 10 ≤ lam ∧
      Real.log (((B : ℝ) + 2) / c_const + 10) + 10 ≤ lam ∧ Real.log K_α + 10 ≤ lam :=
    ⟨max (max (max 200000 (1000000 * W₀ * Real.log (2 * W₀))) (1000 * (40 + |Real.log (α / 16)|)))
      (max (Real.log (Real.log X₂ + 10) + 10)
        (max (Real.log (((B : ℝ) + 2) / c_const + 10) + 10) (Real.log K_α + 10))),
      (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)),
      (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)),
      (le_max_right _ _).trans (le_max_left _ _),
      (le_max_left _ _).trans (le_max_right _ _),
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by norm_num) hlam_ge
  set L : ℝ := Real.exp lam
  have hL_pos : 0 < L := Real.exp_pos lam
  set X : ℝ := Real.exp L
  have hle_L : ∀ {v : ℝ}, Real.log v + 10 ≤ lam → 0 < v → v ≤ L := fun hv hvp =>
    (Real.exp_log hvp).symm.trans_le (Real.exp_le_exp.mpr (by linarith only [hv]))
  have hL_X2 : Real.log X₂ + 10 ≤ L := hle_L hlam_X2
    (add_pos (Real.log_pos (lt_of_lt_of_le one_lt_two (le_trans (by norm_num) hX₂_16))) (by norm_num))
  have hX_X2 : X₂ ≤ X := (Real.exp_log (lt_of_lt_of_le (by norm_num) hX₂_16)).symm.trans_le
    (Real.exp_le_exp.mpr (by linarith only [hL_X2]))
  have hX16 : 16 ≤ X := hX₂_16.trans hX_X2
  have hL_B : ((B : ℝ) + 2) / c_const + 10 ≤ L := hle_L hlam_B (by positivity)
  have hL_Kα : K_α ≤ L := hle_L hlam_K (by positivity)
  set u : ℝ := Real.sqrt L
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hL_pos
  have hαu_sq : 4096 * M_R ≤ (α * u) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hL_pos.le, mul_comm (α ^ 2), ← div_le_iff₀ (sq_pos_of_pos hα_pos)]
    dsimp only [K_α] at hL_Kα; linarith only [hL_Kα]
  have hle_sq : ∀ {a : ℝ}, a ^ 2 ≤ M_R → 64 * a ≤ α * u := fun {a} ha =>
    le_of_not_gt fun hgt => not_lt_of_ge hαu_sq (by
      have h1 : (α * u) ^ 2 < (64 * a) ^ 2 :=
        (sq_lt_sq₀ (mul_nonneg hα_pos.le hu_pos.le)
          ((mul_nonneg hα_pos.le hu_pos.le).trans hgt.le)).mpr hgt
      linarith only [h1, ha])
  have hlog4R0_le : Real.log (4 * (R0 : ℝ)) ≤ (1 / 64) * (α * u) := by
    have h := hle_sq (a := Real.log (4 * (R0 : ℝ)))
      (by dsimp only [M_R]; linarith only [sq_nonneg (Real.log (4096 * φR ^ 2 + 10))])
    linarith only [h]
  have hlogC_le : Real.log (4096 * φR ^ 2 + 10) ≤ (1 / 64) * (α * u) := by
    have h := hle_sq (a := Real.log (4096 * φR ^ 2 + 10))
      (by dsimp only [M_R]; linarith only [sq_nonneg (Real.log (4 * (R0 : ℝ)))])
    linarith only [h]
  have hαu_exp : 16 * Real.exp ((1 / 4) * lam) ≤ α * u := by
    have hα_lb : 16 * Real.exp (-(1 / 1000) * lam) ≤ α := by
      have h1 : -(1 / 1000) * lam ≤ Real.log (α / 16) :=
        by linarith only [hlam_C, neg_abs_le (Real.log (α / 16))]
      linarith only [(Real.exp_le_exp.mpr h1).trans_eq (Real.exp_log (div_pos hα_pos (by norm_num)))]
    have hu_e : u = Real.exp ((1 / 2) * lam) := by
      rw [← Real.exp_log hu_pos, Real.log_sqrt hL_pos.le, Real.log_exp]; ring_nf
    calc 16 * Real.exp ((1 / 4) * lam)
        ≤ (16 * Real.exp (-(1 / 1000) * lam)) * Real.exp ((1 / 2) * lam) := by
          rw [mul_assoc, ← Real.exp_add]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hlam_ge])) (by norm_num)
      _ ≤ α * u := hu_e ▸ mul_le_mul_of_nonneg_right hα_lb hu_pos.le
  have hαu_quad : 160 * lam ^ 2 ≤ α * u := by
    have hs := exp_ge_cubic (by linarith only [hlam_ge] : 0 ≤ (1 / 4) * lam)
    nlinarith only [hαu_exp, hs, hlam_ge, sq_nonneg lam]
  have hαu_lam : 512 * lam ≤ α * u := by nlinarith only [hαu_quad, hlam_ge]
  have hLPX := hLP_ap X hX_X2; rw [Real.log_exp] at hLPX
  obtain ⟨d₁, hd₁_cond, f₁, hf₁_bd, hf₁_mod, hap⟩ := hLPX
  obtain ⟨p₁, p₂, hno_base, hno_aux⟩ := exceptional_dichotomy d₁ hd₁_cond
  set k : ℕ := ⌊4 * lam⌋₊
  have hk_hi : (k : ℝ) ≤ 4 * lam := Nat.floor_le (by linarith only [hlam_ge])
  have hk_lo : 4 * lam - 1 ≤ (k : ℝ) := (Nat.sub_one_lt_floor _).le
  have hk_4e5 : 400000 ≤ k := Nat.le_floor (by norm_num; linarith only [hlam_ge])
  have hk_pos : 1 ≤ k := le_trans (by norm_num) hk_4e5
  set z₀ : ℕ := 100 * k
  have hz₀_ge : 20001 ≤ z₀ := by omega
  set y : ℝ := Real.exp ((α / 16) * u / lam)
  have hz₀_le_y : 4 * (z₀ : ℝ) ≤ y := by
    have hzr : 4 * (z₀ : ℝ) ≤ 1600 * lam := by dsimp only [z₀]; push_cast; linarith only [hk_hi]
    have hl := log_le_small_linear (1600 * lam) (by linarith only [hlam_ge])
    exact hzr.trans ((Real.exp_log (by linarith only [hlam_ge])).symm.trans_le (Real.exp_le_exp.mpr
      ((le_div_iff₀ hlam_pos).mpr (by nlinarith only [hl, hαu_quad, hlam_ge]))))
  set P : Finset ℕ := (Finset.Icc z₀ ⌊y⌋₊).filter (fun ℓ => ℓ.Prime ∧ ℓ ≠ p₁ ∧ ℓ ≠ p₂)
  have hP_spec : ∀ ℓ ∈ P, ℓ.Prime ∧ 20000 < ℓ ∧ z₀ ≤ ℓ ∧ ℓ ≤ ⌊y⌋₊ ∧ ℓ ≠ p₁ ∧ ℓ ≠ p₂ :=
    fun ℓ hℓ => by
      rcases Finset.mem_filter.mp hℓ with ⟨hI, hp, h1, h2⟩
      exact ⟨hp, lt_of_lt_of_le (by norm_num) (hz₀_ge.trans (Finset.mem_Icc.mp hI).1),
        (Finset.mem_Icc.mp hI).1, (Finset.mem_Icc.mp hI).2, h1, h2⟩
  set μ : ℝ := ∑ ℓ ∈ P, (1 : ℝ) / ((ℓ - 1 : ℕ) : ℝ)
  have hμ_bounds : (48 / 100) * lam ≤ μ ∧ μ ≤ (52 / 100) * lam + (5 : ℝ) + 1 := by
    have hpb := prime_pool_harmonic_of_theta hW₀_16 hdyad1 hz₀_ge
      (hlam_W.trans (by dsimp only [z₀]; push_cast; linarith only [hk_lo, hlam_ge])) hz₀_le_y p₁ p₂
    have hll : Real.log (Real.log y) = Real.log (α / 16) + (1 / 2) * lam - Real.log lam := by
      rw [Real.log_exp, Real.log_div (by positivity) hlam_pos.ne',
        Real.log_mul (by positivity) hu_pos.ne', Real.log_sqrt hL_pos.le, Real.log_exp]; ring
    have hll_hi : Real.log (Real.log y) ≤ (1 / 2) * lam := by
      have hl1 := Real.log_nonpos (div_pos hα_pos (by norm_num)).le (by linarith only [hα_hi] : α / 16 ≤ 1)
      have hl2 := Real.log_nonneg (by linarith only [hlam_ge] : (1 : ℝ) ≤ lam)
      linarith only [hll, hl1, hl2]
    have hllam := log_le_small_linear lam (by linarith only [hlam_ge])
    have hlz1 : 1 ≤ Real.log (z₀ : ℝ) := (Real.log_exp 1).symm.trans_le
      (Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans
        ((by norm_num : (2.7182818286 : ℝ) ≤ 20001).trans (by exact_mod_cast hz₀_ge))))
    have hlz : Real.log (z₀ : ℝ) ≤ 10 + Real.log lam := by
      have h400 : Real.log 400 ≤ 10 := (Real.log_le_iff_le_exp (by norm_num)).mpr
        ((by norm_num : (400 : ℝ) ≤ 2 ^ (10 : ℕ)).trans (exp_ge_two_pow (by norm_num)))
      have hm := Real.log_le_log (Nat.cast_pos.mpr (by omega))
        (show (z₀ : ℝ) ≤ 400 * lam by dsimp only [z₀]; push_cast; linarith only [hk_hi])
      rw [Real.log_mul (by norm_num) hlam_pos.ne'] at hm; linarith only [h400, hm]
    have hllz := log_le_small_linear (Real.log (z₀ : ℝ)) hlz1
    exact ⟨by have h1 := hpb.1; have hn1 := neg_abs_le (Real.log (α / 16))
              have hn2 := abs_nonneg (Real.log (α / 16))
              linarith only [h1, hll, hllam, hlz, hllz, hlam_C, hlam_ge, hn1, hn2],
      by have h2 := hpb.2; linarith only [h2, hll_hi, hlam_ge]⟩
  have hμ_nn : 0 ≤ μ := by linarith only [hμ_bounds.1, hlam_ge]
  have hμ_53 : μ ≤ (53 / 100) * lam := by linarith only [hμ_bounds.2, hlam_ge]
  set s : ℕ := ⌈3 * μ + 4⌉₊
  have hs_lo : 3 * μ + 4 ≤ (s : ℝ) := Nat.le_ceil _
  have hk2s1 : ((k + (2 * s + 1) : ℕ) : ℝ) ≤ 8 * lam := by
    have hs_hi := (Nat.ceil_lt_add_one (by linarith only [hμ_nn] : 0 ≤ 3 * μ + 4)).le
    push_cast; linarith only [hk_hi, hs_hi, hμ_53, hlam_ge]
  set Z : ℕ := ⌊Real.exp ((α / 16) * u)⌋₊
  have hZ_ge : 20001 ≤ Z := Nat.le_floor ((by norm_num : (20001 : ℝ) ≤ 2 ^ (16 : ℕ)).trans
    (exp_ge_two_pow (by push_cast; linarith only [hαu_lam, hlam_ge])))
  have hmod_master : ∀ (r : ℕ) (W : Finset ℕ), r ≤ Z → W ⊆ P → W.card ≤ k + (2 * s + 1) →
      4 * R0 * (r * ∏ ℓ ∈ W, ℓ) ≤ ⌊Real.exp (α * u)⌋₊ := fun r W hr hW hWc => by
    refine Nat.le_floor ?_
    have hp : (∏ ℓ ∈ W, (ℓ : ℝ)) ≤ Real.exp ((1 / 2) * (α * u)) :=
      ((Finset.prod_le_prod (fun ℓ _ => Nat.cast_nonneg ℓ) (g := fun _ => y) fun ℓ hℓ =>
        (Nat.cast_le.mpr (hP_spec ℓ (hW hℓ)).2.2.2.1).trans (Nat.floor_le (Real.exp_nonneg _))).trans_eq
        (by rw [Finset.prod_const, ← Real.exp_nat_mul])).trans (Real.exp_le_exp.mpr
          ((mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hWc).trans hk2s1) (by positivity)).trans_eq
            (by field_simp [hlam_pos.ne']; ring)))
    have hr' : (r : ℝ) ≤ Real.exp ((1 / 16) * (α * u)) :=
      ((Nat.cast_le.mpr hr).trans (Nat.floor_le (Real.exp_nonneg _))).trans_eq (by ring_nf)
    have h4R : 4 * (R0 : ℝ) ≤ Real.exp ((1 / 64) * (α * u)) :=
      (Real.exp_log (mul_pos (by norm_num) (Nat.cast_pos.mpr hR0_pos))).symm.trans_le
        (Real.exp_le_exp.mpr hlog4R0_le)
    rw [show ((4 * R0 * (r * ∏ ℓ ∈ W, ℓ) : ℕ) : ℝ) = (4 * (R0 : ℝ)) * ((r : ℝ) * ∏ ℓ ∈ W, (ℓ : ℝ))
      by push_cast; ring]
    exact ((mul_le_mul h4R (mul_le_mul hr' hp (Finset.prod_nonneg fun ℓ _ => Nat.cast_nonneg ℓ)
      (Real.exp_nonneg _)) (by positivity) (Real.exp_nonneg _)).trans_eq
      (by rw [← Real.exp_add, ← Real.exp_add])).trans
      (Real.exp_le_exp.mpr (by linarith only [hαu_lam, hlam_ge]))
  have herr_small : Real.exp (-α * u) * Real.exp (2 * μ) ≤ 1 / 16 := by
    rw [← Real.exp_add, one_div]
    exact (Real.exp_le_exp.mpr (by linarith only [hαu_lam, hμ_53, hlam_ge] : -α * u + 2 * μ ≤ -4)).trans
      (Real.exp_neg 4 ▸ inv_anti₀ (by norm_num)
        ((by norm_num : (16 : ℝ) ≤ 2 ^ (4 : ℕ)).trans (exp_ge_two_pow (by norm_num))))
  let dS : Finset ℕ → ℕ := fun S => ∏ ℓ ∈ S, ℓ
  let A : Finset ℕ → Finset ℕ := fun S => (Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter fun p =>
    p.Prime ∧ p ≡ baseResidue [MOD 4 * R0] ∧ dS S ∣ p - 1 ∧ ∀ ℓ ∈ P \ S, ¬ (ℓ ∣ p - 1)
  have hdS : ∀ {S : Finset ℕ}, S ∈ P.powersetCard k →
      Odd (dS S) ∧ 0 < dS S ∧ (∀ q : ℕ, q.Prime → (q ∣ dS S ↔ q ∈ S)) := fun {S} hS => by
    have hsub := (Finset.mem_powersetCard.mp hS).1
    have hp := prod_primes_properties S fun ℓ hℓ =>
      ⟨(hP_spec ℓ (hsub hℓ)).1, lt_trans (by norm_num : 2 < 20000) (hP_spec ℓ (hsub hℓ)).2.1⟩
    exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
  have hQ_bd : ∀ {S : Finset ℕ}, S ∈ P.powersetCard k →
      μ - 1 / 4 ≤ ∑ ℓ ∈ P \ S, (1 : ℝ) / ((ℓ - 1 : ℕ) : ℝ) ∧
        ∑ ℓ ∈ P \ S, (1 : ℝ) / ((ℓ - 1 : ℕ) : ℝ) ≤ μ := fun {S} hS => by
    rcases Finset.mem_powersetCard.mp hS with ⟨hsub, hcard⟩
    have hsp : μ = ∑ ℓ ∈ P \ S, (1 : ℝ) / ((ℓ - 1 : ℕ) : ℝ) + ∑ ℓ ∈ S, (1 : ℝ) / ((ℓ - 1 : ℕ) : ℝ) := by
      dsimp only [μ]; rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hsub]
    have hkr : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
    have hsh : ∑ ℓ ∈ S, (1 : ℝ) / ((ℓ - 1 : ℕ) : ℝ) ≤ 1 / 50 :=
      ((Finset.sum_le_sum (g := fun _ => 1 / (50 * (k : ℝ))) fun ℓ hℓ =>
        one_div_le_one_div_of_le (mul_pos (by norm_num) hkr) (by
          have := (hP_spec ℓ (hsub hℓ)).2.2.1
          exact_mod_cast (show 50 * k ≤ ℓ - 1 by omega))).trans_eq
          (by simp [hcard] : _ = (k : ℝ) * (1 / (50 * (k : ℝ))))).trans_eq
        (by field_simp [hkr.ne'])
    have hnn : 0 ≤ ∑ ℓ ∈ S, (1 : ℝ) / ((ℓ - 1 : ℕ) : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
    exact ⟨by linarith only [hsp, hsh], by linarith only [hsp, hnn]⟩
  have hST_info : ∀ {S T : Finset ℕ}, S ∈ P.powersetCard k → T ⊆ P \ S →
      Disjoint S T ∧ S ∪ T ⊆ P ∧ dS S * ∏ ℓ ∈ T, ℓ = ∏ ℓ ∈ S ∪ T, ℓ ∧
        Odd (∏ ℓ ∈ S ∪ T, ℓ) ∧ Squarefree (∏ ℓ ∈ S ∪ T, ℓ) ∧
        (∀ q : ℕ, q.Prime → (q ∣ ∏ ℓ ∈ S ∪ T, ℓ ↔ q ∈ S ∪ T)) := fun {S T} hS hT => by
    have hsub := (Finset.mem_powersetCard.mp hS).1
    have hdj : Disjoint S T := Finset.disjoint_left.mpr fun _ hxS hxT => (Finset.mem_sdiff.mp (hT hxT)).2 hxS
    have hST : S ∪ T ⊆ P := Finset.union_subset hsub (hT.trans Finset.sdiff_subset)
    have hp := prod_primes_properties (S ∪ T) fun ℓ hℓ =>
      ⟨(hP_spec ℓ (hST hℓ)).1, lt_trans (by norm_num : 2 < 20000) (hP_spec ℓ (hST hℓ)).2.1⟩
    exact ⟨hdj, hST, (Finset.prod_union hdj).symm, hp.1, hp.2.2.2.2, hp.2.2.1⟩
  have hPS_pr : ∀ {S : Finset ℕ} ℓ, ℓ ∈ P \ S → ℓ.Prime ∧ 20000 < ℓ := fun ℓ hℓ =>
    ⟨(hP_spec ℓ (Finset.mem_sdiff.mp hℓ).1).1, (hP_spec ℓ (Finset.mem_sdiff.mp hℓ).1).2.1⟩
  have hA_lb : ∀ {S : Finset ℕ}, S ∈ P.powersetCard k →
      (1 / 16) * (X * Real.exp (-μ) / (L * φR * (Nat.totient (dS S) : ℝ))) ≤ ((A S).card : ℝ) :=
    fun {S} hS => by
      rcases Finset.mem_powersetCard.mp hS with ⟨hsub, hcard⟩
      obtain ⟨hodd, hpos, hdvd⟩ := hdS hS
      have hsp := (sieved_prime_count_bounds (Q := P \ S) (w₀ := dS S) (s := s)
        hX16 hμ_nn hPS_pr hodd hpos
        (fun q hq h => (hP_spec q (hsub ((hdvd q hq).mp h))).2.1)
        (fun ℓ hℓ h => (Finset.mem_sdiff.mp hℓ).2 ((hdvd ℓ (hPS_pr ℓ hℓ).1).mp h))
        (hQ_bd hS).2 (hQ_bd hS).1 hs_lo (by rwa [Real.log_exp])
        (fun T hT hTc => by
          obtain ⟨hdj, hST, hpr, _⟩ := hST_info hS hT
          rw [Real.log_exp, hpr, ← one_mul (∏ ℓ ∈ S ∪ T, ℓ)]
          exact hmod_master 1 (S ∪ T) (by omega) hST
            (by rw [Finset.card_union_of_disjoint hdj, hcard]; omega))
        (by rwa [Real.log_exp])).1 fun T hT _ => by
          obtain ⟨_, hST, hpr, ho, hsq, hdv⟩ := hST_info hS hT
          rw [hpr]; exact hno_base _ ho hsq fun q hq h =>
            let hqP := hP_spec q (hST ((hdv q hq).mp h)); ⟨hqP.2.1, hqP.2.2.2.2.1, hqP.2.2.2.2.2⟩
      rw [Real.log_exp] at hsp; exact hsp
  have hA_r_ub : ∀ {S : Finset ℕ}, S ∈ P.powersetCard k → ∀ {r : ℕ},
      r.Prime → 20000 < r → r ≤ Z → r ∉ P →
      (((A S).filter (fun p => r ∣ p - 1)).card : ℝ) ≤ (80 / ((r - 1 : ℕ) : ℝ)) * ((A S).card : ℝ) :=
    fun {S} hS {r} hr hr_gt hr_Z hr_notP => by
      rcases Finset.mem_powersetCard.mp hS with ⟨hsub, hcard⟩
      obtain ⟨hodd, hpos, hdvd⟩ := hdS hS
      have hcop_r : Nat.Coprime r (dS S) :=
        hr.coprime_iff_not_dvd.mpr fun h => hr_notP (hsub ((hdvd r hr).mp h))
      have hub := (sieved_prime_count_bounds (Q := P \ S) (w₀ := r * dS S) (s := s)
        hX16 hμ_nn hPS_pr
        ((hr.odd_of_ne_two (by omega)).mul hodd) (Nat.mul_pos hr.pos hpos)
        (fun q hq h => (hq.dvd_mul.mp h).elim
          (fun h1 => ((Nat.prime_dvd_prime_iff_eq hq hr).mp h1).symm ▸ hr_gt)
          fun h2 => (hP_spec q (hsub ((hdvd q hq).mp h2))).2.1)
        (fun ℓ hℓ h => ((hPS_pr ℓ hℓ).1.dvd_mul.mp h).elim
          (fun h1 => hr_notP ((Nat.prime_dvd_prime_iff_eq (hPS_pr ℓ hℓ).1 hr).mp h1 ▸
            (Finset.mem_sdiff.mp hℓ).1))
          fun h2 => (Finset.mem_sdiff.mp hℓ).2 ((hdvd ℓ (hPS_pr ℓ hℓ).1).mp h2))
        (hQ_bd hS).2 (hQ_bd hS).1 hs_lo (by rwa [Real.log_exp])
        (fun T hT hTc => by
          obtain ⟨hdj, hST, hpr, _⟩ := hST_info hS hT
          rw [Real.log_exp, mul_assoc r (dS S), hpr]
          exact hmod_master r (S ∪ T) hr_Z hST (by rw [Finset.card_union_of_disjoint hdj, hcard]; omega))
        (by rwa [Real.log_exp])).2 hf₁_bd hf₁_mod (by
          by_cases hc : d₁ ≠ 0 ∧ r = p₁ ∧ d₁ ∣ 4 * R0 * p₁
          · obtain ⟨hc1, rfl, hc2⟩ := hc; exact Or.inr ⟨hc1, hc2.trans ⟨dS S, by ring⟩⟩
          · refine Or.inl fun T hT _ => ?_
            obtain ⟨_, hST, hpr, ho, hsq, hdv⟩ := hST_info hS hT
            rw [mul_assoc r (dS S), hpr]; exact (hno_aux r _ hr hr_gt ho hsq
              (fun h => hr_notP (hST ((hdv r hr).mp h))) fun q hq h =>
                let hqP := hP_spec q (hST ((hdv q hq).mp h))
                ⟨hqP.2.1, hqP.2.2.2.2.1, hqP.2.2.2.2.2⟩).resolve_right hc)
      rw [show (A S).filter (fun p => r ∣ p - 1) = (Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter fun p =>
        p.Prime ∧ p ≡ baseResidue [MOD 4 * R0] ∧ r * dS S ∣ p - 1 ∧ ∀ ℓ ∈ P \ S, ¬ (ℓ ∣ p - 1) by
          ext p; simp only [A, Finset.mem_filter]
          exact ⟨fun ⟨⟨a, b, c, d, e⟩, f⟩ => ⟨a, b, c, hcop_r.mul_dvd_of_dvd_of_dvd f d, e⟩,
            fun ⟨a, b, c, d, e⟩ => ⟨⟨a, b, c, (dvd_mul_left _ _).trans d, e⟩, (dvd_mul_right _ _).trans d⟩⟩]
      rw [Real.log_exp, Nat.totient_mul hcop_r, Nat.totient_prime hr, Nat.cast_mul] at hub
      exact hub.trans ((by ring : _ = (80 / ((r - 1 : ℕ) : ℝ)) *
        ((1 / 16) * (X * Real.exp (-μ) / (L * φR * (Nat.totient (dS S) : ℝ))))).trans_le
        (mul_le_mul_of_nonneg_left (hA_lb hS) (by positivity)))
  have hratio : 4 * (16 * L * φR * Real.exp μ) ^ 2 / (Z : ℝ) ≤ 1 / 4 := by
    have hZ_lo : (1 / 2) * Real.exp ((α / 16) * u) ≤ Z := by
      have h2 : (2 : ℝ) ≤ Z := by exact_mod_cast (show 2 ≤ Z by omega)
      linarith only [(Nat.sub_one_lt_floor (Real.exp ((α / 16) * u))).le, h2]
    rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega))]
    have hCe : 4096 * φR ^ 2 ≤ Real.exp ((1 / 64) * (α * u)) :=
      (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 10)).trans
        ((Real.exp_log (by positivity)).symm.trans_le (Real.exp_le_exp.mpr hlogC_le))
    have hLe : L ^ 2 * Real.exp (2 * μ) ≤ Real.exp (4 * lam) := by
      dsimp only [L]; rw [← Real.exp_nat_mul, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by push_cast; linarith only [hμ_53, hlam_ge])
    have h8 : (8 : ℝ) ≤ Real.exp ((1 / 64) * (α * u) - 4 * lam) :=
      (by norm_num : (8 : ℝ) ≤ 2 ^ (3 : ℕ)).trans
        (exp_ge_two_pow (by push_cast; linarith only [hαu_lam, hlam_ge]))
    have hpr : 8 * (4096 * φR ^ 2) * (L ^ 2 * Real.exp (2 * μ)) ≤ Real.exp ((α / 16) * u) :=
      (mul_le_mul (mul_le_mul h8 hCe (by positivity) (Real.exp_nonneg _)) hLe (by positivity)
        (by positivity)).trans (by
          rw [← Real.exp_add, ← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith only [hαu_lam, hlam_ge]))
    have he2 : Real.exp μ ^ 2 = Real.exp (2 * μ) := by
      rw [← Real.exp_nat_mul]; exact congr_arg Real.exp (by push_cast; ring)
    have hst : 4 * (16 * L * φR * Real.exp μ) ^ 2 =
        (1 / 32) * (8 * (4096 * φR ^ 2) * (L ^ 2 * Real.exp (2 * μ))) := by
      rw [← he2]; ring
    rw [hst]; linarith only [hpr, hZ_lo]
  have hyZ : ⌊y⌋₊ ≤ Z := Nat.floor_mono (Real.exp_le_exp.mpr
    (div_le_self (by positivity) (by linarith only [hlam_ge])))
  exact pigeonhole_from_prime_sets A hX16 hL_pos rfl hlam_ge hc_pos rfl hL_B hk_pos hk_hi hk_lo
    hμ_bounds.1 hμ_bounds.2 (by linarith only [hlam_C, abs_nonneg (Real.log (α / 16))])
    (fun ℓ hℓ => ⟨(hP_spec ℓ hℓ).1, (hP_spec ℓ hℓ).2.1, (hP_spec ℓ hℓ).2.2.1⟩) rfl
    (fun {_} _ _ hp => let ⟨a, b, c, d, e⟩ := Finset.mem_filter.mp hp; ⟨a, b, c, d, e⟩) hA_lb
    fun hS₁ hS₂ hdj => coprime_pairs_density A hX16 hL_pos hZ_ge
      (fun ℓ hℓ => ⟨(hP_spec ℓ hℓ).1, (hP_spec ℓ hℓ).2.1, (hP_spec ℓ hℓ).2.2.2.1.trans hyZ⟩)
      hS₁ hS₂ hdj (fun {_} _ _ hp => let ⟨a, b, c, d, e⟩ := Finset.mem_filter.mp hp; ⟨a, b, c, d, e⟩)
      hA_lb hA_r_ub hratio
-- ===== End of the copied block =====
end
end OeisA328417

-- ===== New part =====

/-- A328412 is unbounded: the statement of A328418. Its `c n` unfolds to the copied
`unitGroupMult n` (the same `Set.ncard` of the same set). -/
theorem OMA.solution : type_of% @OMA.S_oeis_a328418.main :=
  OeisA328417.unitGroupMult_unbounded_of_lp
    (OeisA328417.landau_page_theta_ap OeisA328417.landau_page_logderiv)
