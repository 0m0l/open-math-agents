import OMAStatements.S_mo_373731
import Mathlib

open Real Filter Topology OMA.S_mo_373731

namespace OMA_Helpers

noncomputable def G (n : ℕ) (q : ℝ) : ℝ → ℝ := fun s => s ^ n * (1 + s ^ 2) ^ q

noncomputable def S : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ {g | ∃ (n : ℕ) (q : ℝ), (n : ℝ) + 2 * q < 0 ∧ g = G n q}

lemma G_deriv (n : ℕ) (q s : ℝ) :
    HasDerivAt (G n q) (n * G (n - 1) q s + 2 * q * G (n + 1) (q - 1) s) s := by
  have hp : (0:ℝ) < 1 + s ^ 2 := by positivity
  have h1 : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (2 * s) s := by
    simpa using (hasDerivAt_pow 2 s).const_add 1
  have h2 := (hasDerivAt_pow n s).mul (h1.rpow_const (p := q) (Or.inl hp.ne'))
  refine h2.congr_deriv ?_
  simp only [G]
  ring

lemma tend_q : Tendsto (fun s : ℝ => 1 + s ^ 2) (cocompact ℝ) atTop := by
  apply tendsto_atTop_add_const_left
  have := (tendsto_pow_atTop (α := ℝ) (two_ne_zero)).comp (tendsto_norm_cocompact_atTop (E := ℝ))
  refine this.congr ?_
  intro x
  simp

lemma G_tend (n : ℕ) (q : ℝ) (h : (n : ℝ) + 2 * q < 0) :
    Tendsto (G n q) (cocompact ℝ) (𝓝 0) := by
  have h1 : Tendsto (fun s : ℝ => (1 + s ^ 2) ^ (-(-(n / 2 + q)))) (cocompact ℝ) (𝓝 0) :=
    (tendsto_rpow_neg_atTop (y := -((n:ℝ) / 2 + q)) (by linarith)).comp tend_q
  refine squeeze_zero_norm (fun s => ?_) h1
  have hp : (0:ℝ) < 1 + s ^ 2 := by positivity
  have h2 : |s| ≤ (1 + s ^ 2) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.abs_le_sqrt (by linarith)
  have h3 : |s| ^ n ≤ (1 + s ^ 2) ^ ((n : ℝ) / 2) := by
    calc |s| ^ n ≤ ((1 + s ^ 2) ^ (1 / 2 : ℝ)) ^ n := pow_le_pow_left₀ (abs_nonneg _) h2 n
      _ = _ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]
        congr 1; ring
  rw [neg_neg, Real.rpow_add hp, G, Real.norm_eq_abs, abs_mul, abs_pow,
    abs_of_pos (Real.rpow_pos_of_pos hp q)]
  exact mul_le_mul_of_nonneg_right h3 (Real.rpow_pos_of_pos hp q).le

lemma S_prop (f : ℝ → ℝ) (hf : f ∈ S) :
    Differentiable ℝ f ∧ Tendsto f (cocompact ℝ) (𝓝 0) ∧ deriv f ∈ S := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨n, q, h, rfl⟩ := hg
    refine ⟨fun s => (G_deriv n q s).differentiableAt, G_tend n q h, ?_⟩
    have : deriv (G n q) = (n : ℝ) • G (n - 1) q + (2 * q) • G (n + 1) (q - 1) := by
      funext s
      rw [(G_deriv n q s).deriv]
      simp
    rw [this]
    refine S.add_mem ?_ (S.smul_mem _ (Submodule.subset_span ⟨_, _, ?_, rfl⟩))
    · rcases n with _ | n
      · simp
      · refine S.smul_mem _ (Submodule.subset_span ⟨_, _, ?_, rfl⟩)
        push_cast at h
        simp only [Nat.add_sub_cancel]
        linarith
    · push_cast; linarith
  | zero =>
    refine ⟨differentiable_const 0, tendsto_const_nhds, ?_⟩
    have : deriv (0 : ℝ → ℝ) = 0 := by funext s; exact deriv_const s 0
    rw [this]; exact S.zero_mem
  | add f g _ _ hf hg =>
    have ht := hf.2.1.add hg.2.1
    rw [add_zero] at ht
    refine ⟨hf.1.add hg.1, ht, ?_⟩
    have : deriv (f + g) = deriv f + deriv g := by
      funext s; exact deriv_add (hf.1 s) (hg.1 s)
    rw [this]; exact S.add_mem hf.2.2 hg.2.2
  | smul c f _ hf =>
    have ht := hf.2.1.const_smul c
    rw [smul_zero] at ht
    refine ⟨hf.1.const_smul c, ht, ?_⟩
    have : deriv (c • f) = c • deriv f := by
      funext s; exact deriv_const_smul c (hf.1 s)
    rw [this]; exact S.smul_mem _ hf.2.2

lemma S_bdd (f : ℝ → ℝ) (hf : f ∈ S) : ∃ C, ∀ s, |f s| ≤ C := by
  obtain ⟨h1, h2, -⟩ := S_prop f hf
  let g : ZeroAtInftyContinuousMap ℝ ℝ := ⟨⟨f, h1.continuous⟩, h2⟩
  exact ⟨‖g.toBCF‖, fun s => g.toBCF.norm_coe_le_norm s⟩

lemma S_iter (f : ℝ → ℝ) (hf : f ∈ S) (j : ℕ) : iteratedDeriv j f ∈ S := by
  induction j with
  | zero => simpa using hf
  | succ j ih => rw [iteratedDeriv_succ]; exact (S_prop _ ih).2.2

lemma S_smooth (f : ℝ → ℝ) (hf : f ∈ S) : smoothDecay f := by
  intro j
  have hj := S_iter f hf j
  obtain ⟨h1, h2, h3⟩ := S_prop _ hj
  obtain ⟨B, hB⟩ := S_bdd _ hj
  obtain ⟨L, hL⟩ := S_bdd _ h3
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL 0)
  refine ⟨h1, h2, 2 * B + L, fun s t => ⟨by linarith [hB s], fun a ha0 ha1 => ?_⟩⟩
  have hlip : |iteratedDeriv j f s - iteratedDeriv j f t| ≤ L * |s - t| :=
    Convex.norm_image_sub_le_of_norm_deriv_le (fun x _ => h1 x) (fun x _ => hL x)
      convex_univ (Set.mem_univ t) (Set.mem_univ s)
  rcases le_total |s - t| 1 with h | h
  · have : |s - t| ≤ |s - t| ^ a := by
      rcases (abs_nonneg (s - t)).eq_or_lt with h0 | h0
      · rw [← h0]; exact Real.rpow_nonneg le_rfl _
      · simpa using Real.rpow_le_rpow_of_exponent_ge h0 h ha1
    nlinarith [abs_nonneg (s - t)]
  · have : 1 ≤ |s - t| ^ a := Real.one_le_rpow h ha0
    have h4 := abs_sub (iteratedDeriv j f s) (iteratedDeriv j f t)
    nlinarith [hB s, hB t]

lemma prof_deriv (i : ℕ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => (1 + s^2) ^ (1 / ((i : ℝ) + 3))) (profile i s) s := by
  have := G_deriv 0 (1 / ((i : ℝ) + 3)) s
  have h2 : G 0 (1 / ((i : ℝ) + 3)) = (fun s : ℝ => (1 + s^2) ^ (1 / ((i : ℝ) + 3))) := by
    funext s; simp [G]
  rw [h2] at this
  exact this.differentiableAt.hasDerivAt

lemma prof_S (i : ℕ) : profile i ∈ S := by
  have h2 : G 0 (1 / ((i : ℝ) + 3)) = (fun s : ℝ => (1 + s^2) ^ (1 / ((i : ℝ) + 3))) := by
    funext s; simp [G]
  have : profile i = (2 * (1 / ((i : ℝ) + 3))) • G 1 (1 / ((i : ℝ) + 3) - 1) := by
    funext s
    unfold profile
    rw [← h2, (G_deriv 0 _ s).deriv]
    simp
  rw [this]
  refine S.smul_mem _ (Submodule.subset_span ⟨_, _, ?_, rfl⟩)
  have : 1 / ((i : ℝ) + 3) ≤ 1 / 3 := by
    apply one_div_le_one_div_of_le <;> linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)]
  push_cast; linarith

lemma growth (s : Finset ℕ) (c : ℕ → ℝ) (B : ℝ)
    (h : ∀ x : ℝ, |∑ j ∈ s, c j * (1 + x ^ 2) ^ (1 / ((j : ℝ) + 3))| ≤ B) :
    ∀ i, i ∈ s → c i = 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hi
  have hpos : ∀ j : ℕ, (0:ℝ) < 1 / ((j : ℝ) + 3) := fun j => by positivity
  have t0 : Tendsto (fun y : ℝ => y ^ (-(1 / ((i : ℝ) + 3)))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (hpos i)
  have h1 : Tendsto (fun y : ℝ => ∑ j ∈ s, c j * (y ^ (1 / ((j : ℝ) + 3)) *
      y ^ (-(1 / ((i : ℝ) + 3))))) atTop (𝓝 (∑ j ∈ s, if j = i then c i else 0)) := by
    refine tendsto_finset_sum _ (fun j hj => ?_)
    rcases lt_trichotomy j i with hl | rfl | hl
    · simp [ih j hl hj, hl.ne]
    · simp only [if_true]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with y hy
      rw [← Real.rpow_add hy]; simp
    · rw [if_neg hl.ne']
      have hlt : 1 / ((j : ℝ) + 3) < 1 / ((i : ℝ) + 3) := by
        apply one_div_lt_one_div_of_lt (by positivity)
        have : (i : ℝ) < j := by exact_mod_cast hl
        linarith
      have := (tendsto_rpow_neg_atTop (sub_pos.2 hlt)).const_mul (c j)
      rw [mul_zero] at this
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with y hy
      rw [← Real.rpow_add hy]; congr 2; ring
  have h2 : Tendsto (fun y : ℝ => ∑ j ∈ s, c j * (y ^ (1 / ((j : ℝ) + 3)) *
      y ^ (-(1 / ((i : ℝ) + 3))))) atTop (𝓝 0) := by
    have t1 := t0.const_mul B
    rw [mul_zero] at t1
    refine squeeze_zero_norm' ?_ t1
    filter_upwards [eventually_ge_atTop 1] with y hy
    have hy' := h (Real.sqrt (y - 1))
    rw [Real.sq_sqrt (by linarith)] at hy'
    have e : (1 + (y - 1)) = y := by ring
    rw [e] at hy'
    have hp : 0 < y ^ (-(1 / ((i : ℝ) + 3))) := Real.rpow_pos_of_pos (by linarith) _
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hp]
    exact mul_le_mul_of_nonneg_right hy' hp.le
  have := tendsto_nhds_unique h1 h2
  simpa [hi] using this

lemma avg (v : Field4) (hv : Input v) (l m : V →L[ℝ] ℝ)
    (h : ∀ s t, l (D v s t) = l (ds v s t) - m (dt v s t)) :
    ∃ φ : ℝ → ℝ, (∃ B, ∀ s, |φ s| ≤ B) ∧
      ∀ s, HasDerivAt φ (∫ t in (0:ℝ)..1, l (D v s t)) s := by
  obtain ⟨C, hC⟩ := hv.bounded
  have cv : ∀ s, Continuous (v s) := fun s =>
    continuous_iff_continuousAt.2 fun t => (hv.diffT s t).continuousAt
  refine ⟨fun s => ∫ t in (0:ℝ)..1, l (v s t), ⟨‖l‖ * C, fun s => ?_⟩, fun s => ?_⟩
  · have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
      (f := fun t => l (v s t)) (C := ‖l‖ * C) (fun t _ =>
        (l.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC s t).1 (norm_nonneg _)))
    simpa using this
  · have e : (∫ t in (0:ℝ)..1, l (D v s t)) = ∫ t in (0:ℝ)..1, l (ds v s t) := by
      simp_rw [h]
      have c1 : Continuous fun t => l (ds v s t) := l.continuous.comp (hv.contS s)
      have c2 : Continuous fun t => m (dt v s t) := m.continuous.comp (hv.contT s)
      rw [intervalIntegral.integral_sub (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)]
      have : (∫ t in (0:ℝ)..1, m (dt v s t)) = m (v s 1) - m (v s 0) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => m (v s t))
          (fun t _ => m.hasFDerivAt.comp_hasDerivAt t (hv.diffT s t))
          (c2.intervalIntegrable _ _)
      rw [this]
      have p := hv.periodic s 0
      rw [zero_add] at p
      rw [p]; ring
    rw [e]
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s t => l (v s t)) (F' := fun s t => l (ds v s t))
      (bound := fun _ => ‖l‖ * C) (s := Set.univ) univ_mem ?_ ?_ ?_ ?_ ?_ ?_).2
    · exact Eventually.of_forall fun x => (l.continuous.comp (cv x)).aestronglyMeasurable
    · exact (l.continuous.comp (cv s)).intervalIntegrable _ _
    · exact (l.continuous.comp (hv.contS s)).aestronglyMeasurable
    · exact Eventually.of_forall fun t _ x _ =>
        (l.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC x t).2 (norm_nonneg _))
    · exact intervalIntegrable_const
    · exact Eventually.of_forall fun t _ x _ =>
        l.hasFDerivAt.comp_hasDerivAt x (hv.diffS x t)

lemma functionals (normal : Bool) : ∃ l m : V →L[ℝ] ℝ,
    (∀ (v : Field4) (s t : ℝ), l (D v s t) = l (ds v s t) - m (dt v s t)) ∧
    ∀ i s t, l (mode normal i s t) = profile i s := by
  cases normal
  · refine ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ×ℝ) (ℝ×ℝ)),
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ×ℝ) (ℝ×ℝ)), ?_, ?_⟩
    · intro v s t; simp [D, J, u, alpha, sub_eq_add_neg]
    · intro i s t; simp [mode]
  · refine ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (ℝ×ℝ) (ℝ×ℝ)),
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (ℝ×ℝ) (ℝ×ℝ)), ?_, ?_⟩
    · intro v s t; simp [D, J, u, alpha, sub_eq_add_neg]
    · intro i s t; simp [mode]

lemma part4 (normal : Bool) (W : Submodule ℝ Field4) (hW : FiniteDimensional ℝ W) :
    ∃ i : ℕ, ∀ v : Field4, Input v → mode normal i - D v ∉ W := by
  by_contra! hcon
  choose v hv hm using hcon
  obtain ⟨l, m, hl, hmode⟩ := functionals normal
  choose φ hφ hd using fun i => avg (v i) (hv i) l m (hl (v i))
  choose B hB using hφ
  have li : LinearIndependent ℝ (fun i : ℕ => (⟨_, hm i⟩ : W)) := by
    rw [linearIndependent_iff']
    intro s c hc
    have hc' : ∀ x t, ∑ i ∈ s, c i * (profile i x - l (D (v i) x t)) = 0 := by
      intro x t
      have h1 := congrArg (fun w : W => l ((w : Field4) x t)) hc
      simpa [Finset.sum_apply, map_sum, hmode] using h1
    have hint : ∀ x, ∑ i ∈ s, c i * (profile i x - ∫ t in (0:ℝ)..1, l (D (v i) x t)) = 0 := by
      intro x
      have ci : ∀ i, Continuous fun t => l (D (v i) x t) := by
        intro i
        simp_rw [hl]
        exact (l.continuous.comp ((hv i).contS x)).sub (m.continuous.comp ((hv i).contT x))
      have ci' : ∀ i, Continuous fun t => c i * (profile i x - l (D (v i) x t)) :=
        fun i => continuous_const.mul (continuous_const.sub (ci i))
      have h1 : (∫ t in (0:ℝ)..1, ∑ i ∈ s, c i * (profile i x - l (D (v i) x t))) = 0 := by
        simp_rw [hc']; simp
      rw [intervalIntegral.integral_finset_sum
        (fun i _ => (ci' i).intervalIntegrable _ _)] at h1
      refine Eq.trans ?_ h1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
        (continuous_const.intervalIntegrable _ _) ((ci i).intervalIntegrable _ _)]
      simp
    let F : ℝ → ℝ := fun x => ∑ i ∈ s, c i * ((1 + x^2) ^ (1 / ((i : ℝ) + 3)) - φ i x)
    have hF : ∀ x, HasDerivAt F 0 x := by
      intro x
      rw [← hint x]
      exact HasDerivAt.fun_sum fun i _ => ((prof_deriv i x).sub (hd i x)).const_mul (c i)
    have hconst : ∀ x, F x = F 0 := fun x =>
      is_const_of_deriv_eq_zero (fun x => (hF x).differentiableAt) (fun x => (hF x).deriv) x 0
    refine growth s c (|F 0| + ∑ i ∈ s, |c i| * B i) fun x => ?_
    have : ∑ j ∈ s, c j * (1 + x ^ 2) ^ (1 / ((j : ℝ) + 3)) = F 0 + ∑ i ∈ s, c i * φ i x := by
      rw [← hconst x, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans ?_))
    refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hB i x) (abs_nonneg _)
  have := li.finite
  exact not_finite ℕ

lemma hV {f : ℝ → V} {b : V} (c : V) (h : ∀ r, f r = f 0 + r • b + r ^ 2 • c) :
    HasDerivAt f b 0 := by
  have h1 : HasDerivAt (fun r : ℝ => f 0 + r • b + r ^ 2 • c) b 0 := by
    have := (((hasDerivAt_id (0:ℝ)).smul_const b).const_add (f 0)).fun_add
      ((hasDerivAt_pow 2 (0:ℝ)).smul_const c)
    simpa using this
  rwa [show f = _ from funext h]

lemma hq {f : ℝ → ℝ} {b : ℝ} (h : ∀ r, f r = f 0 + b * r) : HasDerivAt f b 0 := by
  have h1 : HasDerivAt (fun r : ℝ => f 0 + b * r) b 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).const_mul b).const_add (f 0)
  rwa [show f = _ from funext h]

lemma line (p v : V) (r : ℝ) : HasDerivAt (fun t : ℝ => p + t • v) v r := by
  simpa using ((hasDerivAt_id r).smul_const v).const_add p

lemma part2 (v : Field4) (s t : ℝ) :
      HasDerivAt (fun r : ℝ => CR (u s t + r • v s t)
        (T + r • ds v s t) (R + r • dt v s t)) (D v s t) 0 := by
  refine hV ((-((v s t).2.1 * (dt v s t).2.2), -((v s t).2.1 * (dt v s t).2.1)), (0, 0)) ?_
  intro r
  ext <;> simp [CR, D, J, u, T, R, alpha] <;> ring

lemma geo : geometry := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g h
    refine ⟨(g.1 + h.1, g.2.1 + h.2.1, g.2.2 + h.2.2 - g.1 * h.2.1), fun p => ?_⟩
    ext <;> simp [deck] <;> ring
  · intro g
    refine ⟨(-g.1, -g.2.1, -g.2.2 - g.1 * g.2.1), fun p => ?_⟩
    ext <;> simp [deck]; ring
  · rintro ⟨a, b, c⟩ p
    constructor
    · intro h
      simp only [deck, Prod.ext_iff] at h
      obtain ⟨⟨-, h1⟩, h2, h3⟩ := h
      have ha : (a:ℝ) = 0 := by simpa using h2
      have hb : (b:ℝ) = 0 := by simpa using h3
      have hc : (c:ℝ) = 0 := by simp only [ha] at h1; linarith
      norm_cast at ha hb hc
      subst ha hb hc; rfl
    · intro h
      simp only [Prod.ext_iff] at h
      obtain ⟨h1, h2, h3⟩ := h
      simp at h1 h2 h3
      subst h1 h2 h3
      ext <;> simp [deck]
  · intro p
    refine ⟨(-⌊p.2.1⌋, -⌊p.2.2⌋, -⌊p.1.2 + ⌊p.2.1⌋ * p.2.2⌋), ?_⟩
    have a1 := Int.floor_le p.2.1
    have a2 := Int.lt_floor_add_one p.2.1
    have b1 := Int.floor_le p.2.2
    have b2 := Int.lt_floor_add_one p.2.2
    have c1 := Int.floor_le (p.1.2 + ⌊p.2.1⌋ * p.2.2)
    have c2 := Int.lt_floor_add_one (p.1.2 + ⌊p.2.1⌋ * p.2.2)
    simp only [deck, Set.mem_Ico]
    push_cast
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · intro C hC
    refine ⟨2 * C + 2 * C * C, fun p g hp hg => ?_⟩
    simp only [Prod.norm_def, deck, sup_le_iff, Real.norm_eq_abs] at hp hg
    obtain ⟨⟨-, p1⟩, p2, p3⟩ := hp
    obtain ⟨⟨-, q1⟩, q2, q3⟩ := hg
    have h1 : |(g.1:ℝ)| ≤ 2 * C := by
      rw [abs_le] at *; constructor <;> linarith
    have h2 : |(g.2.1:ℝ)| ≤ 2 * C := by
      rw [abs_le] at *; constructor <;> linarith
    have h3 : |(g.1:ℝ) * p.2.2| ≤ 2 * C * C := by
      rw [abs_mul]; exact mul_le_mul h1 p3 (abs_nonneg _) (by linarith)
    have hCC : 0 ≤ C * C := by positivity
    refine ⟨by linarith, by linarith, ?_⟩
    rw [abs_le] at *; constructor <;> linarith
  · intro g p v
    refine ⟨hV 0 ?_, ?_, ?_, ?_, ?_⟩
    · intro r; ext <;> simp [deck, push] <;> ring
    · simp [alpha, deck, push]; ring
    · ext <;> simp [push, R]
    · intro w; simp [dalpha, push]
    · ext <;> simp [J, alpha, deck, push] <;> ring
  · intro p v w
    refine hq ?_
    intro r; simp [alpha, dalpha]; ring
  · intro p v
    refine ⟨by simp [alpha, R], by simp [dalpha, R], by simp [J, T, R, alpha], ?_, ?_⟩
    · ext <;> simp [J, alpha]
    · intro hv
      have e : v.1.1 * alpha p (J p v) - (J p v).1.1 * alpha p v + dalpha v (J p v)
          = v.1.1 ^ 2 + (alpha p v) ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 := by
        simp [J, alpha, dalpha]; ring
      rw [e]
      by_contra hn
      apply hv
      have h1 : v.1.1 = 0 := by
        nlinarith [sq_nonneg v.1.1, sq_nonneg (alpha p v), sq_nonneg v.2.1, sq_nonneg v.2.2]
      have h2 : alpha p v = 0 := by
        nlinarith [sq_nonneg v.1.1, sq_nonneg (alpha p v), sq_nonneg v.2.1, sq_nonneg v.2.2]
      have h3 : v.2.1 = 0 := by
        nlinarith [sq_nonneg v.1.1, sq_nonneg (alpha p v), sq_nonneg v.2.1, sq_nonneg v.2.2]
      have h4 : v.2.2 = 0 := by
        nlinarith [sq_nonneg v.1.1, sq_nonneg (alpha p v), sq_nonneg v.2.1, sq_nonneg v.2.2]
      have h5 : v.1.2 = 0 := by simpa [alpha, h4] using h2
      ext <;> simp [h1, h3, h4, h5]
  · intro p v h1 h2 h
    have a := h ((0, -p.2.1), (0, 1)) rfl (by simp [alpha])
    have b := h ((0, 0), (1, 0)) rfl (by simp [alpha])
    simp [dalpha] at a b
    have h5 : v.1.2 = 0 := by simpa [alpha, b] using h2
    ext <;> simp [h1, a, b, h5]
  · intro p v r; simp [J, T, alpha]
  · intro p r
    constructor
    · rintro ⟨g, h⟩
      simp only [flow, deck, R, Prod.ext_iff] at h
      obtain ⟨⟨-, h1⟩, h2, h3⟩ := h
      simp at h1 h2 h3
      refine ⟨g.2.2, ?_⟩
      simp [h2] at h1
      linarith
    · rintro ⟨m, rfl⟩
      refine ⟨(0, 0, m), ?_⟩
      ext <;> simp [flow, deck, R]
  · intro p v r
    refine ⟨line p R r, ?_⟩
    refine hV 0 ?_
    intro r; ext <;> simp [flow, R] <;> ring
  · intro s t
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · ext <;> simp [u, deck]
    · intro v; ext <;> simp [push]
    · have := line (u 0 t) T s
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
      ext <;> simp [u, T]
    · have := line (u s 0) R t
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
      ext <;> simp [u, R]
    · ext <;> simp [CR, J, T, R, u, alpha]

def lift (normal : Bool) (f : ℝ → ℝ) : Field4 := fun s _ =>
  if normal then ((0,0),(f s,0)) else ((f s,0),(0,0))

lemma lift_norm (normal : Bool) (f : ℝ → ℝ) (s t : ℝ) : ‖lift normal f s t‖ = |f s| := by
  cases normal <;> simp [lift, Prod.norm_def]

lemma lift_sub (normal : Bool) (f : ℝ → ℝ) (s t r w : ℝ) :
    ‖lift normal f s t - lift normal f r w‖ = |f s - f r| := by
  cases normal <;> simp [lift, Prod.norm_def]

lemma lift_deriv (normal : Bool) (f : ℝ → ℝ) (hf : Differentiable ℝ f) (s t : ℝ) :
    HasDerivAt (fun x => lift normal f x t) (lift normal (deriv f) s t) s := by
  have h := (hf s).hasDerivAt
  have c := hasDerivAt_const s (0:ℝ)
  cases normal
  · exact (h.prodMk c).prodMk (c.prodMk c)
  · exact (c.prodMk c).prodMk (h.prodMk c)

lemma lift_bh (normal : Bool) (f : ℝ → ℝ) (hf : smoothDecay f) (j : ℕ) (a : ℝ)
    (h0 : 0 ≤ a) (h1 : a ≤ 1) : boundedHolder a (lift normal (iteratedDeriv j f)) := by
  obtain ⟨hd, -, C, hC⟩ := hf j
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 0).1
  refine ⟨?_, C, hC0, fun s t r w => ⟨?_, ?_⟩⟩
  · have h : Continuous fun x : ℝ × ℝ => iteratedDeriv j f x.1 :=
      hd.continuous.comp continuous_fst
    have c : Continuous fun _ : ℝ × ℝ => (0:ℝ) := continuous_const
    cases normal
    · exact (h.prodMk c).prodMk (c.prodMk c)
    · exact (c.prodMk c).prodMk (h.prodMk c)
  · rw [lift_norm]; exact (hC s 0).1
  · rw [lift_sub]
    refine ((hC s r).2 a h0 h1).trans (mul_le_mul_of_nonneg_left ?_ hC0)
    exact Real.rpow_le_rpow (abs_nonneg _) (le_max_left _ _) h0

lemma reg_zero (a : ℝ) (k : ℕ) : regular a k 0 := by
  have b : boundedHolder a 0 := by
    refine ⟨continuous_const, 0, le_rfl, fun s t r w => ?_⟩
    simp
  have e1 : ds 0 = 0 := by funext s t; exact deriv_const s (0:V)
  have e2 : dt 0 = 0 := by funext s t; exact deriv_const t (0:V)
  induction k with
  | zero => exact b
  | succ k ih =>
    refine ⟨b, fun s t => ?_, fun s t => ?_, by rwa [e1], by rwa [e2]⟩
    · rw [e1]; exact hasDerivAt_const s (0:V)
    · rw [e2]; exact hasDerivAt_const t (0:V)

lemma lift_reg (normal : Bool) (f : ℝ → ℝ) (hf : smoothDecay f) (a : ℝ)
    (h0 : 0 ≤ a) (h1 : a ≤ 1) (k : ℕ) :
    ∀ j, regular a k (lift normal (iteratedDeriv j f)) := by
  induction k with
  | zero => exact fun j => lift_bh normal f hf j a h0 h1
  | succ k ih =>
    intro j
    have hd := (hf j).1
    have e1 : ds (lift normal (iteratedDeriv j f)) = lift normal (iteratedDeriv (j+1) f) := by
      funext s t
      rw [iteratedDeriv_succ]
      exact (lift_deriv normal _ hd s t).deriv
    have e2 : dt (lift normal (iteratedDeriv j f)) = 0 := by
      funext s t; exact deriv_const t _
    refine ⟨lift_bh normal f hf j a h0 h1, fun s t => ?_, fun s t => ?_, ?_, ?_⟩
    · rw [e1, iteratedDeriv_succ]; exact lift_deriv normal _ hd s t
    · rw [e2]; exact hasDerivAt_const t _
    · rw [e1]; exact ih _
    · rw [e2]; exact reg_zero a k

lemma reg_bh (a : ℝ) (k : ℕ) (v : Field4) (h : regular a k v) : boundedHolder a v := by
  cases k with
  | zero => exact h
  | succ k => exact h.1

lemma holder_input (a : ℝ) (k : ℕ) (v : Field4) (h : holder (k+1) a v) : Input v := by
  obtain ⟨hp, hb, hs, ht, h1, h2⟩ := h
  have b1 := reg_bh _ _ _ h1
  have b2 := reg_bh _ _ _ h2
  refine ⟨hp, hs, ht, fun s => ?_, fun s => ?_, ?_⟩
  · exact b1.1.comp (Continuous.prodMk_right s)
  · exact b2.1.comp (Continuous.prodMk_right s)
  · obtain ⟨-, C, -, hC⟩ := hb
    obtain ⟨-, C', -, hC'⟩ := b1
    exact ⟨max C C', fun s t => ⟨(hC s t 0 0).1.trans (le_max_left _ _),
      (hC' s t 0 0).1.trans (le_max_right _ _)⟩⟩

lemma part5 (k : ℕ) (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) (normal : Bool) (W : Submodule ℝ Field4)
    (hW : FiniteDimensional ℝ W) : ∃ w : Field4, holder k a w ∧ oneBlock normal w ∧
          ∀ v, holder (k+1) a v → w - D v ∉ W := by
  obtain ⟨i, hi⟩ := part4 normal W hW
  refine ⟨mode normal i, ⟨fun s t => rfl, ?_⟩, ?_, fun v hv => hi v (holder_input a k v hv)⟩
  · have := lift_reg normal (profile i) (S_smooth _ (prof_S i)) a h0 h1 k 0
    rw [iteratedDeriv_zero] at this
    exact this
  · intro s t
    cases normal <;> simp [mode]

lemma part6 (k : ℕ) (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1)
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F]
      (normal : Bool) (A : E →L[ℝ] F) (out : F →ₗ[ℝ] Field4)
      (W : Submodule ℝ Field4) (hW : FiniteDimensional ℝ W)
      (hA : ∀ x : E, ∃ v : Field4, holder (k+1) a v ∧ out (A x) - D v ∈ W)
      (hF : ∀ w : Field4, holder k a w → oneBlock normal w → ∃ y : F, w - out y ∈ W) :
      ¬ A.IsFredholm := by
  intro hA'
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl A.range
  have hc : FiniteDimensional ℝ (F ⧸ A.range) := hA'.finite_coker
  have hQf : FiniteDimensional ℝ Q :=
    LinearEquiv.finiteDimensional (Submodule.quotientEquivOfIsCompl _ _ hQ)
  obtain ⟨w, hw, hb, hn⟩ := part5 k a h0 h1 normal (W ⊔ Q.map out) inferInstance
  obtain ⟨y, hy⟩ := hF w hw hb
  have hyt : y ∈ A.range ⊔ Q := by rw [hQ.sup_eq_top]; trivial
  obtain ⟨_, ⟨x, rfl⟩, q, hq, rfl⟩ := Submodule.mem_sup.1 hyt
  obtain ⟨v, hv, hvW⟩ := hA x
  apply hn v hv
  have e : w - D v = ((w - out (A x + q)) + (out (A x) - D v)) + out q := by
    rw [map_add]; abel
  rw [e]
  exact Submodule.add_mem_sup (W.add_mem hy hvW) (Submodule.mem_map_of_mem hq)

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_373731.main := by
  refine ⟨OMA_Helpers.geo, fun v _ s t => OMA_Helpers.part2 v s t,
    fun i => OMA_Helpers.S_smooth _ (OMA_Helpers.prof_S i), OMA_Helpers.part4,
    OMA_Helpers.part5, ?_⟩
  intro k a h0 h1 E F _ _ _ _ normal A out W hW hA hF
  exact OMA_Helpers.part6 k a h0 h1 normal A out W hW hA hF
