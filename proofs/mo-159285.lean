import OMAStatements.S_mo_159285

open OMA.S_mo_159285 Set Filter MeasureTheory BigOperators
open scoped Interval

noncomputable section

namespace OMA.P_mo_159285

variable {n : ℕ}

private theorem left_le_right (i : Fin n) : left i ≤ right i := by
  unfold right
  linarith

private theorem left_mem (i : Fin n) : left i ∈ cell i := ⟨le_rfl, left_le_right i⟩

private theorem right_mem (i : Fin n) : right i ∈ cell i := ⟨left_le_right i, le_rfl⟩

private theorem right_le_left {i j : Fin n} (h : i < j) : right i ≤ left j := by
  have hij : i.val + 1 ≤ j.val := h
  change (i.val : ℝ) + 1 ≤ (j.val : ℝ)
  exact_mod_cast hij

private theorem cell_subset (i : Fin n) : cell i ⊆ Icc (0 : ℝ) n := by
  intro t ht
  have hl : (0 : ℝ) ≤ left i := Nat.cast_nonneg _
  have hr : right i ≤ (n : ℝ) := by
    change (i.val : ℝ) + 1 ≤ (n : ℝ)
    exact_mod_cast i.isLt
  exact ⟨hl.trans ht.1, ht.2.trans hr⟩

private theorem mem_some_cell (hn : 0 < n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) n) :
    ∃ i : Fin n, t ∈ cell i := by
  rcases lt_or_eq_of_le ht.2 with hlt | heq
  · exact ⟨⟨⌊t⌋₊, (Nat.floor_lt ht.1).2 hlt⟩,
      Nat.floor_le ht.1, (Nat.lt_floor_add_one t).le⟩
  · let i : Fin n := ⟨n - 1, by omega⟩
    have hi : i.val + 1 = n := by dsimp [i]; omega
    have hr : right i = (n : ℝ) := by
      change (i.val : ℝ) + 1 = (n : ℝ)
      exact_mod_cast hi
    exact ⟨i, heq ▸ (hr ▸ right_mem i)⟩

private def weight (F : Factors n) (f : ℝ → ℝ) (i : Fin n) (s : ℝ) : ℝ :=
  F.a i s * f s

private def momentP (F : Factors n) (f : ℝ → ℝ) (i : Fin n) (t : ℝ) : ℝ :=
  ∫ s in left i..t, s * weight F f i s

private def momentQ (F : Factors n) (f : ℝ → ℝ) (i : Fin n) (t : ℝ) : ℝ :=
  ∫ s in t..right i, weight F f i s

variable {F : Factors n} {K : ℝ → ℝ → ℝ} {f : ℝ → ℝ}

private theorem weight_continuous (hf : ContinuousOn f (Icc (0 : ℝ) n)) (i : Fin n) :
    ContinuousOn (weight F f i) (cell i) :=
  (F.continuousA i).continuousOn.mul (hf.mono (cell_subset i))

private theorem integrate_subcell {g : ℝ → ℝ} {i : Fin n} {a b : ℝ}
    (hg : ContinuousOn g (cell i)) (ha : a ∈ cell i) (hb : b ∈ cell i) :
    IntervalIntegrable g volume a b :=
  (hg.mono (uIcc_subset_Icc ha hb)).intervalIntegrable

private theorem momentP_deriv (hf : ContinuousOn f (Icc (0 : ℝ) n)) {i : Fin n}
    {t : ℝ} (ht : t ∈ cell i) :
    HasDerivWithinAt (momentP F f i) (t * weight F f i t) (cell i) t := by
  change t ∈ Icc (left i) (right i) at ht
  change HasDerivWithinAt _ _ (Icc (left i) (right i)) t
  have : Fact (t ∈ Icc (left i) (right i)) := ⟨ht⟩
  have hc : ContinuousOn (fun s => s * weight F f i s) (Icc (left i) (right i)) :=
    continuous_id.continuousOn.mul (weight_continuous hf i)
  exact intervalIntegral.integral_hasDerivWithinAt_right
    (integrate_subcell hc (left_mem i) ht)
    (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hc t ht)

private theorem momentQ_deriv (hf : ContinuousOn f (Icc (0 : ℝ) n)) {i : Fin n}
    {t : ℝ} (ht : t ∈ cell i) :
    HasDerivWithinAt (momentQ F f i) (-(weight F f i t)) (cell i) t := by
  change t ∈ Icc (left i) (right i) at ht
  change HasDerivWithinAt _ _ (Icc (left i) (right i)) t
  have : Fact (t ∈ Icc (left i) (right i)) := ⟨ht⟩
  have hc : ContinuousOn (weight F f i) (Icc (left i) (right i)) := weight_continuous hf i
  exact intervalIntegral.integral_hasDerivWithinAt_left
    (integrate_subcell hc ht (right_mem i))
    (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hc t ht)

private theorem integral_on_cell (hK : KernelOnBlocks F K)
    (i j : Fin n) (hf : ContinuousOn f (cell i)) {t : ℝ} (ht : t ∈ cell j) :
    (∫ s in left i..right i, K s t * f s) =
      blockValue (momentP F f) (momentQ F f) i j t * F.b i j t := by
  have hkont (a b : ℝ) (ha : a ∈ cell i) (hb : b ∈ cell i) :
      (∫ s in a..b, K s t * f s) =
      (∫ s in a..b, min s t * weight F f i s * F.b i j t) := by
    apply intervalIntegral.integral_congr
    intro s hs
    dsimp only
    rw [hK i j s (uIcc_subset_Icc ha hb hs) t ht]
    unfold weight
    ring
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [blockValue, if_pos hij, hkont _ _ (left_mem i) (right_mem i),
      intervalIntegral.integral_mul_const]
    apply congrArg (fun z : ℝ => z * F.b i j t)
    apply intervalIntegral.integral_congr
    intro s hs
    exact congrArg (fun x : ℝ => x * weight F f i s)
      (min_eq_left ((uIcc_subset_Icc (left_mem i) (right_mem i) hs).2.trans
        ((right_le_left hij).trans ht.1)))
  · have hc : ContinuousOn (fun s => min s t * weight F f i s) (cell i) :=
      (continuous_id.min continuous_const).continuousOn.mul ((F.continuousA i).continuousOn.mul hf)
    rw [hkont _ _ (left_mem i) (right_mem i), intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_add_adjacent_intervals
        (integrate_subcell hc (left_mem i) ht) (integrate_subcell hc ht (right_mem i))]
    simp only [blockValue, lt_self_iff_false, if_false]
    apply congrArg (fun z : ℝ => z * F.b i i t)
    apply congrArg₂ (· + ·)
    · apply intervalIntegral.integral_congr
      intro s hs
      dsimp only
      rw [uIcc_of_le ht.1] at hs
      rw [min_eq_left hs.2]
    · unfold momentQ
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro s hs
      dsimp only
      rw [uIcc_of_le ht.2] at hs
      rw [min_eq_right hs.1]
  · rw [blockValue, if_neg (not_lt_of_gt hji), if_pos hji,
      hkont _ _ (left_mem i) (right_mem i), intervalIntegral.integral_mul_const]
    apply congrArg (fun z : ℝ => z * F.b i j t)
    unfold momentQ
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s hs
    exact congrArg (fun x : ℝ => x * weight F f i s)
      (min_eq_right (ht.2.trans ((right_le_left hji).trans
        (uIcc_subset_Icc (left_mem i) (right_mem i) hs).1)))

private theorem integral_as_sum (hK : KernelOnBlocks F K)
    (hf : ContinuousOn f (Icc (0 : ℝ) n)) {j : Fin n} {t : ℝ} (ht : t ∈ cell j) :
    (∫ s in (0 : ℝ)..(n : ℝ), K s t * f s) =
      ∑ i, blockValue (momentP F f) (momentQ F f) i j t * F.b i j t := by
  have hint (k : ℕ) (hk : k < n) :
      IntervalIntegrable (fun s => K s t * f s) volume (k : ℝ) (↑(k + 1) : ℝ) := by
    let i : Fin n := ⟨k, hk⟩
    have hc : ContinuousOn (fun s => min s t * weight F f i s * F.b i j t) (cell i) :=
      ((continuous_id.min continuous_const).continuousOn.mul (weight_continuous hf i)).mul
        continuousOn_const
    have hki : IntervalIntegrable (fun s => K s t * f s) volume (left i) (right i) := by
      apply (integrate_subcell hc (left_mem i) (right_mem i)).congr
      intro s hs
      have hs' : s ∈ cell i := by
        rw [uIoc_of_le (left_le_right i)] at hs
        exact ⟨hs.1.le, hs.2⟩
      dsimp only
      rw [hK i j s hs' t ht]
      unfold weight
      ring
    simpa [left, right, i, Nat.cast_add] using hki
  have hs := intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => (k : ℝ)) hint
  rw [Nat.cast_zero, ← Fin.sum_univ_eq_sum_range] at hs
  rw [← hs]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [Nat.cast_add, Nat.cast_one, left, right] using integral_on_cell hK i j (hf.mono (cell_subset i)) ht

private theorem integral_of_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g g' : ℝ → E} {i : Fin n} {a b : ℝ}
    (hg' : ContinuousOn g' (cell i))
    (hg : ∀ x ∈ cell i, HasDerivWithinAt g (g' x) (cell i) x)
    (ha : a ∈ cell i) (hb : b ∈ cell i) (hab : a ≤ b) :
    (∫ s in a..b, g' s) = g b - g a := by
  have hs : Icc a b ⊆ cell i := Icc_subset_Icc ha.1 hb.2
  have hcont : ContinuousOn g (cell i) := fun x hx => (hg x hx).continuousWithinAt
  apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab
    (hcont.mono hs) _ ((hg'.mono (uIcc_subset_Icc ha hb)).intervalIntegrable)
  intro x hx
  apply (hg x (hs (Ioo_subset_Icc_self hx))).mono_of_mem_nhdsWithin
  have hxc : x ∈ Ioo (left i) (right i) := ⟨ha.1.trans_lt hx.1, hx.2.trans_le hb.2⟩
  exact mem_nhdsWithin_of_mem_nhds (mem_of_superset (Ioo_mem_nhds hxc.1 hxc.2) Ioo_subset_Icc_self)

private theorem fredholm_iff_differential (hn : 0 < n) (lam : ℝ)
    (hK : KernelOnBlocks F K) (hf : ContinuousOn f (Icc (0 : ℝ) n)) :
    Fredholm n K lam f ↔ DifferentialSystem F lam f := by
  constructor
  · intro heq
    refine ⟨momentP F f, momentQ F f, fun i => ⟨?_, ?_⟩, ?_⟩
    · simp [momentP]
    · simp [momentQ]
    · intro j t ht
      exact ⟨momentP_deriv hf ht, momentQ_deriv hf ht,
        (integral_as_sum hK hf ht).symm.trans (heq t (cell_subset j ht))⟩
  · rintro ⟨p, q, hb, hsys⟩ t ht
    obtain ⟨j, hj⟩ := mem_some_cell hn ht
    have hp (i : Fin n) (x : ℝ) (hx : x ∈ cell i) : momentP F f i x = p i x := by
      have h := integral_of_deriv (i := i)
        (continuous_id.continuousOn.mul (weight_continuous (F := F) hf i))
        (fun y hy => (hsys i y hy).1) (left_mem i) hx hx.1
      simpa [momentP, (hb i).1] using h
    have hq (i : Fin n) (x : ℝ) (hx : x ∈ cell i) : momentQ F f i x = q i x := by
      have h := integral_of_deriv (i := i) (weight_continuous (F := F) hf i).neg
        (fun y hy => (hsys i y hy).2.1) hx (right_mem i) hx.2
      change (∫ s in x..right i, -weight F f i s) = q i (right i) - q i x at h
      rw [intervalIntegral.integral_neg, (hb i).2, zero_sub, neg_inj] at h
      exact h
    rw [integral_as_sum hK hf hj, ← (hsys j t hj).2.2]
    apply Finset.sum_congr rfl
    intro i _
    unfold blockValue
    split_ifs with hij hji
    · rw [hp i _ (right_mem i)]
    · rw [hq i _ (left_mem i)]
    · have e : i = j := le_antisymm (le_of_not_gt hji) (le_of_not_gt hij)
      subst i
      rw [hp j t hj, hq j t hj]

private theorem response_eq (lam : ℝ) (p q : Fin n → ℝ → ℝ) (j : Fin n) (t : ℝ) :
    response F lam (fun i => p i (right i)) (fun i => q i (left i)) j t (p j t) (q j t) =
      (∑ i, blockValue p q i j t * F.b i j t) / lam := by
  unfold response
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold blockValue
  split_ifs with hij hji
  · rfl
  · rfl
  · obtain rfl : i = j := le_antisymm (le_of_not_gt hji) (le_of_not_gt hij)
    rfl

private theorem differential_iff_matching {lam : ℝ} (hlam : lam ≠ 0) :
    DifferentialSystem F lam f ↔ InitialValueMatching F lam f := by
  constructor
  · rintro ⟨p, q, hend, hsys⟩
    refine ⟨fun i => p i (right i), fun i => q i (left i), p, q,
      fun j => ⟨(hend j).1, rfl, rfl, (hend j).2⟩, ?_⟩
    intro j t ht
    obtain ⟨hp, hq, hs⟩ := hsys j t ht
    have hphi := response_eq (F := F) lam p q j t
    rw [hs, mul_comm lam (f t), mul_div_cancel_right₀ _ hlam] at hphi
    dsimp only
    rw [hphi]
    exact ⟨hp, hq, rfl⟩
  · rintro ⟨u, v, p, q, hend, hsys⟩
    have hu : u = fun i => p i (right i) := funext fun i => (hend i).2.2.1.symm
    have hv : v = fun i => q i (left i) := funext fun i => (hend i).2.1.symm
    subst u
    subst v
    refine ⟨p, q, fun j => ⟨(hend j).1, (hend j).2.2.2⟩, ?_⟩
    intro j t ht
    obtain ⟨hp, hq, hphi⟩ := hsys j t ht
    rw [← hphi] at hp hq
    rw [response_eq] at hphi
    refine ⟨hp, hq, ?_⟩
    rw [mul_comm lam (f t)]
    exact ((eq_div_iff hlam).1 hphi).symm


section Volterra

/- The supremum norm gives a summable majorant on the whole cell.
The pointwise estimate retains the time elapsed from the left endpoint. -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {a b : ℝ} (hab : a ≤ b) {M : ℝ → E →L[ℝ] E} (hM : Continuous M)

private def integrand (g : C(Icc a b, E)) (s : ℝ) : E :=
  M s (g (projIcc a b hab s))

include hM

private theorem integrand_continuous (g : C(Icc a b, E)) :
    Continuous (integrand (M := M) hab g) :=
  hM.clm_apply (g.continuous.comp continuous_projIcc)

variable [CompleteSpace E]

private def volterra : C(Icc a b, E) →L[ℝ] C(Icc a b, E) := by
  let V (g : C(Icc a b, E)) : C(Icc a b, E) :=
    ⟨fun t => ∫ s in a..(t : ℝ), integrand (M := M) hab g s,
      (intervalIntegral.continuous_primitive
        (fun c d => (integrand_continuous hab hM g).intervalIntegrable c d) a).comp
          continuous_subtype_val⟩
  let L : C(Icc a b, E) →ₗ[ℝ] C(Icc a b, E) :=
    { toFun := V
      map_add' := by
        intro g k
        ext t
        change (∫ s in a..(t : ℝ), M s (g (projIcc a b hab s) + k (projIcc a b hab s))) = _
        simp_rw [map_add]
        exact intervalIntegral.integral_add
          ((integrand_continuous hab hM g).intervalIntegrable _ _)
          ((integrand_continuous hab hM k).intervalIntegrable _ _)
      map_smul' := by
        intro c g
        ext t
        change (∫ s in a..(t : ℝ), M s (c • g (projIcc a b hab s))) = _
        simp_rw [map_smul]
        exact intervalIntegral.integral_smul c _ }
  have hbounded : ∃ C : ℝ, ∀ t ∈ Icc a b, ‖M t‖ ≤ C :=
    isCompact_Icc.exists_bound_of_continuousOn hM.continuousOn
  let C := hbounded.choose
  have hC := hbounded.choose_spec
  have hC0 : 0 ≤ C := (norm_nonneg (M a)).trans (hC a ⟨le_rfl, hab⟩)
  refine L.mkContinuous ((b - a) * C) ?_
  intro g
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro t
  change ‖∫ s in a..(t : ℝ), integrand (M := M) hab g s‖ ≤ (b - a) * C * ‖g‖
  calc
    _ ≤ ∫ s in a..(t : ℝ), ‖integrand (M := M) hab g s‖ :=
      intervalIntegral.norm_integral_le_integral_norm t.2.1
    _ ≤ ∫ _ in a..(t : ℝ), C * ‖g‖ := by
      apply intervalIntegral.integral_mono_on t.2.1
        ((integrand_continuous hab hM g).norm.intervalIntegrable _ _)
        (intervalIntegrable_const (c := C * ‖g‖))
      intro s hs
      exact ((M s).le_opNorm _).trans
        (mul_le_mul (hC s ⟨hs.1, hs.2.trans t.2.2⟩) (ContinuousMap.norm_coe_le_norm _ _)
          (norm_nonneg _) hC0)
    _ ≤ _ := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right (sub_le_sub_right t.2.2 a) (by positivity)

omit [CompleteSpace E] in
private theorem volterra_apply (g : C(Icc a b, E)) (t : Icc a b) :
    volterra hab hM g t = ∫ s in a..(t : ℝ), integrand (M := M) hab g s := rfl

private theorem volterra_iter_estimate {C : ℝ} (hC : ∀ t ∈ Icc a b, ‖M t‖ ≤ C)
    (hC0 : 0 ≤ C) (g : C(Icc a b, E)) (m : ℕ) (t : Icc a b) :
    ‖(volterra hab hM)^[m] g t‖ ≤ ‖g‖ * (C * ((t : ℝ) - a)) ^ m / (m.factorial : ℝ) := by
  induction m generalizing t with
  | zero => simpa using ContinuousMap.norm_coe_le_norm g t
  | succ m ih =>
    rw [Function.iterate_succ_apply', volterra_apply]
    let G := (volterra hab hM)^[m] g
    let D : ℝ := C * (‖g‖ * C ^ m / (m.factorial : ℝ))
    have hcont : Continuous (fun s : ℝ => D * (s - a) ^ m) := by fun_prop
    calc
      _ ≤ ∫ s in a..(t : ℝ), ‖integrand (M := M) hab G s‖ :=
        intervalIntegral.norm_integral_le_integral_norm t.2.1
      _ ≤ ∫ s in a..(t : ℝ), D * (s - a) ^ m := by
        apply intervalIntegral.integral_mono_on t.2.1
          ((integrand_continuous hab hM G).norm.intervalIntegrable _ _)
          (hcont.intervalIntegrable _ _)
        intro s hs
        have hs' : s ∈ Icc a b := ⟨hs.1, hs.2.trans t.2.2⟩
        unfold integrand
        rw [projIcc_of_mem hab hs']
        refine ((M s).le_opNorm _).trans ((mul_le_mul (hC s hs') (ih ⟨s, hs'⟩)
          (norm_nonneg _) hC0).trans_eq ?_)
        simp only [D, mul_pow]
        ring
      _ = _ := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right
          (f := fun s : ℝ => s ^ m), integral_pow, sub_self, zero_pow (by omega : m + 1 ≠ 0),
          sub_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow,
          pow_succ, pow_succ]
        unfold D
        have hm : (m.factorial : ℝ) ≠ 0 := by positivity
        have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
        field_simp

private theorem volterra_iter_term (x : E) (m : ℕ) (t : Icc a b) :
    (volterra hab hM)^[m] (ContinuousMap.const _ x) t = term M a x m t := by
  induction m generalizing t with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', volterra_apply, term]
    apply intervalIntegral.integral_congr
    intro s hs
    have hs' : s ∈ Icc a b := uIcc_subset_Icc ⟨le_rfl, hab⟩ t.2 hs
    unfold integrand
    rw [projIcc_of_mem hab hs', ih]

private theorem iter_summable (g : C(Icc a b, E)) :
    Summable (fun m => (volterra hab hM)^[m] g) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hM.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg (M a)).trans (hC a ⟨le_rfl, hab⟩)
  apply ((Real.summable_pow_div_factorial (C * (b - a))).mul_left ‖g‖).of_norm_bounded
  intro m
  have hnonneg : 0 ≤ ‖g‖ * ((C * (b - a)) ^ m / (m.factorial : ℝ)) := by positivity
  apply (ContinuousMap.norm_le _ hnonneg).2
  intro t
  refine (volterra_iter_estimate hab hM hC hC0 g m t).trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg hC0 (sub_nonneg.mpr t.2.1))
        (mul_le_mul_of_nonneg_left (sub_le_sub_right t.2.2 a) hC0) _)
      (by positivity)) (norm_nonneg _)

private theorem volterra_hasSum (x : E) (t : Icc a b) :
    HasSum (fun m => term M a x m t)
      ((∑' m, (volterra hab hM)^[m] (ContinuousMap.const _ x)) t) := by
  have h := (iter_summable hab hM (ContinuousMap.const _ x)).hasSum.mapL
    (ContinuousMap.evalCLM ℝ t)
  simpa only [ContinuousMap.evalCLM_apply, volterra_iter_term] using h

private theorem volterra_sum_fixed (x : E) :
    let z := ∑' m, (volterra hab hM)^[m] (ContinuousMap.const _ x)
    z = ContinuousMap.const _ x + volterra hab hM z := by
  dsimp only
  rw [(volterra hab hM).map_tsum (iter_summable hab hM _)]
  simp_rw [← Function.iterate_succ_apply']
  exact (iter_summable hab hM _).tsum_eq_zero_add

private theorem volterra_fixed_unique {g k : C(Icc a b, E)} (x : E)
    (hg : g = ContinuousMap.const _ x + volterra hab hM g)
    (hk : k = ContinuousMap.const _ x + volterra hab hM k) : g = k := by
  let d := g - k
  have hd : volterra hab hM d = d := by
    change volterra hab hM (g - k) = g - k
    rw [map_sub]
    calc
      _ = (ContinuousMap.const _ x + volterra hab hM g) -
          (ContinuousMap.const _ x + volterra hab hM k) := by abel
      _ = _ := congrArg₂ (· - ·) hg.symm hk.symm
  have hi (m : ℕ) : (volterra hab hM)^[m] d = d := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih, hd]
  have hlim := (iter_summable hab hM d).tendsto_atTop_zero
  simpa only [hi, tendsto_const_nhds_iff, sub_eq_zero, d] using hlim

end Volterra

open ContinuousLinearMap in
private theorem field_continuous (F : Factors n) (lam : ℝ) (j : Fin n) :
    Continuous (field F lam j) := by
  have hm (i : Fin n) : Continuous (momentCoeff i j) := by
    unfold momentCoeff
    split_ifs
    · exact continuous_const
    · exact continuous_id.smul continuous_const
    · have h : Continuous (fun t : ℝ =>
          (fst ℝ ℝ ℝ + t • snd ℝ ℝ ℝ)) := continuous_const.add
          (continuous_id.smul continuous_const)
      exact ((compL ℝ (State n) (ℝ × ℝ) ℝ).flip (fst ℝ (ℝ × ℝ) (Endpoints n))).continuous.comp h
  have hw : Continuous (weightCoeff F lam j) := by
    unfold weightCoeff
    exact ((F.continuousA j).div_const lam).smul
      (continuous_finsetSum _ fun i _ => (F.continuousB i j).smul (hm i))
  exact (prodL (𝕜 := ℝ) (E := State n) (F := ℝ × ℝ) (G := Endpoints n) ℝ).continuous.comp
    (((prodL (𝕜 := ℝ) (E := State n) (F := ℝ) (G := ℝ) ℝ).continuous.comp
      ((continuous_id.smul hw).prodMk hw.neg)).prodMk continuous_const)

private theorem field_eval (lam : ℝ) (j : Fin n) (t : ℝ) (z : State n) :
    field F lam j t z =
      ((t * (F.a j t * response F lam (fun i => z.2 (.inl i))
        (fun i => z.2 (.inr i)) j t z.1.1 z.1.2),
       -(F.a j t * response F lam (fun i => z.2 (.inl i))
        (fun i => z.2 (.inr i)) j t z.1.1 z.1.2)), 0) := by
  have hw : weightCoeff F lam j t z =
      F.a j t * response F lam (fun i => z.2 (.inl i)) (fun i => z.2 (.inr i))
        j t z.1.1 z.1.2 := by
    simp only [weightCoeff, smul_apply, sum_apply,
      smul_eq_mul, response]
    have hs : (∑ i, F.b i j t * momentCoeff i j t z) =
        ∑ i, (if i < j then z.2 (.inl i) else if j < i then t * z.2 (.inr i)
          else z.1.1 + t * z.1.2) * F.b i j t := by
      apply Finset.sum_congr rfl
      intro i _
      unfold momentCoeff
      split_ifs <;> simp [mul_comm, mul_left_comm]
    rw [hs]
    ring
  simp [field, hw, smul_eq_mul]

private theorem flow_spec (F : Factors n) (lam : ℝ) (j : Fin n) (x : Endpoints n) :
    flow F lam j x (left j) = initial j x ∧
    (∀ t ∈ cell j, HasDerivWithinAt (flow F lam j x)
      (field F lam j t (flow F lam j x t)) (cell j) t) ∧
    ∀ z : ℝ → State n, z (left j) = initial j x →
      (∀ t ∈ cell j, HasDerivWithinAt z (field F lam j t (z t)) (cell j) t) →
      EqOn z (flow F lam j x) (cell j) := by
  let M := field F lam j
  let a := left j
  let b := right j
  let u := initial j x
  have hab : a ≤ b := left_le_right j
  have hM : Continuous M := field_continuous F lam j
  let G := ∑' m, (volterra hab hM)^[m] (ContinuousMap.const _ u)
  have hG : G = ContinuousMap.const _ u + volterra hab hM G := volterra_sum_fixed hab hM u
  have heq (t : ℝ) (ht : t ∈ cell j) : flow F lam j x t = G ⟨t, ht⟩ :=
    (volterra_hasSum hab hM u ⟨t, ht⟩).tsum_eq
  have hint (t : ℝ) (ht : t ∈ cell j) :
      flow F lam j x t = u + ∫ s in a..t, integrand (M := M) hab G s := by
    rw [heq t ht]
    exact (congrArg (fun g : C(Icc a b, State n) => g ⟨t, ht⟩) hG).trans
      (congrArg (u + ·) (volterra_apply hab hM G ⟨t, ht⟩))
  refine ⟨by simpa [a] using hint a (left_mem j), ?_, ?_⟩
  · intro t ht
    have hc := integrand_continuous hab hM G
    have hd := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a t)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).hasDerivWithinAt
      (s := cell j)
    have hv : integrand (M := M) hab G t = field F lam j t (flow F lam j x t) := by
      unfold integrand
      rw [projIcc_of_mem hab ht, heq t ht]
    rw [hv] at hd
    exact (hd.const_add u).congr (fun y hy => hint y hy) (hint t ht)
  · intro z hz hdz
    have hcz : ContinuousOn z (cell j) := fun t ht => (hdz t ht).continuousWithinAt
    let Z : C(Icc a b, State n) := ⟨fun t => z t, continuousOn_iff_continuous_domRestrict.mp hcz⟩
    have hZ : Z = ContinuousMap.const _ u + volterra hab hM Z := by
      apply ContinuousMap.ext
      intro t
      rw [show (ContinuousMap.const (Icc a b) u + volterra hab hM Z) t =
        u + volterra hab hM Z t from rfl, volterra_apply]
      have hc : ContinuousOn (integrand (M := M) hab Z) (cell j) :=
        (integrand_continuous hab hM Z).continuousOn
      have hder : ∀ s ∈ cell j, HasDerivWithinAt z (integrand (M := M) hab Z s) (cell j) s := by
        intro s hs
        unfold integrand
        rw [projIcc_of_mem hab hs]
        exact hdz s hs
      have hh := integral_of_deriv (i := j) hc hder (left_mem j) t.2 t.2.1
      change z t = _
      rw [hh, hz]
      abel
    have h := volterra_fixed_unique hab hM u hZ hG
    intro t ht
    rw [heq t ht, ← h]
    rfl

private theorem flow_endpoints (F : Factors n) (lam : ℝ) (j : Fin n) (x : Endpoints n)
    {t : ℝ} (ht : t ∈ cell j) : (flow F lam j x t).2 = x := by
  have h := flow_spec F lam j x
  have hd (s : ℝ) (hs : s ∈ cell j) :
      HasDerivWithinAt (fun r => (flow F lam j x r).2) 0 (cell j) s := by
    have hds := (h.2.1 s hs).snd
    rwa [field_eval] at hds
  have he := integral_of_deriv (i := j) (continuousOn_const (c := (0 : Endpoints n)))
    hd (left_mem j) ht ht.1
  rw [h.1] at he
  exact sub_eq_zero.mp (by simpa [initial] using he.symm)

private theorem trial_continuous (F : Factors n) (lam : ℝ) (x : Endpoints n) (j : Fin n) :
    ContinuousOn (trial F lam x j) (cell j) := by
  have hc : ContinuousOn (flow F lam j x) (cell j) :=
    fun t ht => ((flow_spec F lam j x).2.1 t ht).continuousWithinAt
  unfold trial response
  apply ContinuousOn.div_const
  apply continuousOn_finsetSum _
  intro i _
  apply ContinuousOn.mul _ (F.continuousB i j).continuousOn
  split_ifs
  · exact continuousOn_const
  · exact continuous_id.continuousOn.mul continuousOn_const
  · exact hc.fst.fst.add (continuous_id.continuousOn.mul hc.fst.snd)

private theorem trial_derivs (F : Factors n) (lam : ℝ) (x : Endpoints n) (j : Fin n)
    (t : ℝ) (ht : t ∈ cell j) :
    HasDerivWithinAt (fun s => (flow F lam j x s).1.1)
      (t * (F.a j t * trial F lam x j t)) (cell j) t ∧
    HasDerivWithinAt (fun s => (flow F lam j x s).1.2)
      (-(F.a j t * trial F lam x j t)) (cell j) t := by
  have h := (flow_spec F lam j x).2.1 t ht
  rw [field_eval, flow_endpoints F lam j x ht] at h
  exact ⟨h.fst.fst, h.fst.snd⟩

private theorem flow_add (F : Factors n) (lam : ℝ) (j : Fin n) (x y : Endpoints n)
    {t : ℝ} (ht : t ∈ cell j) :
    flow F lam j (x + y) t = flow F lam j x t + flow F lam j y t := by
  apply ((flow_spec F lam j (x + y)).2.2
    (fun s => flow F lam j x s + flow F lam j y s) ?_ ?_ ht).symm
  · rw [(flow_spec F lam j x).1, (flow_spec F lam j y).1]
    simp [initial]
  · intro s hs
    rw [map_add]
    exact ((flow_spec F lam j x).2.1 s hs).add ((flow_spec F lam j y).2.1 s hs)

private theorem flow_smul (F : Factors n) (lam : ℝ) (j : Fin n) (c : ℝ) (x : Endpoints n)
    {t : ℝ} (ht : t ∈ cell j) :
    flow F lam j (c • x) t = c • flow F lam j x t := by
  apply ((flow_spec F lam j (c • x)).2.2
    (fun s => c • flow F lam j x s) ?_ ?_ ht).symm
  · rw [(flow_spec F lam j x).1]
    simp [initial]
  · intro s hs
    rw [map_smul]
    exact ((flow_spec F lam j x).2.1 s hs).const_smul c

private def residualLinear (F : Factors n) (lam : ℝ) : Endpoints n →ₗ[ℝ] Endpoints n where
  toFun := endpointResidual F lam
  map_add' x y := by
    funext k
    cases k with
    | inl j =>
      simp [endpointResidual, flow_add F lam j x y (right_mem j), add_sub_add_comm]
    | inr j =>
      simp [endpointResidual, flow_add F lam j x y (right_mem j)]
  map_smul' c x := by
    funext k
    cases k with
    | inl j =>
      simp [endpointResidual, flow_smul F lam j c x (right_mem j), mul_sub]
    | inr j =>
      simp [endpointResidual, flow_smul F lam j c x (right_mem j)]

private theorem matchingMatrix_apply (F : Factors n) (lam : ℝ) (x : Endpoints n) :
    (matchingMatrix F lam).mulVec x = endpointResidual F lam x := by
  have h : matchingMatrix F lam = LinearMap.toMatrix' (residualLinear F lam) := by
    ext i k
    rw [LinearMap.toMatrix'_apply]
    rfl
  rw [h, ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  rfl

private def endpointMoments (F : Factors n) (f : ℝ → ℝ) : Endpoints n
  | .inl j => momentP F f j (right j)
  | .inr j => momentQ F f j (left j)

private theorem recover_moments {j : Fin n} {g p q : ℝ → ℝ}
    (hg : ContinuousOn g (cell j)) (hp0 : p (left j) = 0) (hq0 : q (right j) = 0)
    (hd : ∀ t ∈ cell j,
      HasDerivWithinAt p (t * (F.a j t * g t)) (cell j) t ∧
      HasDerivWithinAt q (-(F.a j t * g t)) (cell j) t) {t : ℝ} (ht : t ∈ cell j) :
    momentP F g j t = p t ∧ momentQ F g j t = q t := by
  have hw : ContinuousOn (weight F g j) (cell j) := (F.continuousA j).continuousOn.mul hg
  refine ⟨?_, ?_⟩
  · have h := integral_of_deriv (i := j) (continuous_id.continuousOn.mul hw)
      (fun s hs => (hd s hs).1) (left_mem j) ht ht.1
    simpa [momentP, hp0] using h
  · have h := integral_of_deriv (i := j) hw.neg (fun s hs => (hd s hs).2) ht (right_mem j) ht.2
    change (∫ s in t..right j, -weight F g j s) = q (right j) - q t at h
    rwa [intervalIntegral.integral_neg, hq0, zero_sub, neg_inj] at h

private theorem matched_moments {lam : ℝ} {x : Endpoints n}
    (hx : endpointResidual F lam x = 0) (j : Fin n) {t : ℝ} (ht : t ∈ cell j) :
    momentP F (trial F lam x j) j t = (flow F lam j x t).1.1 ∧
    momentQ F (trial F lam x j) j t = (flow F lam j x t).1.2 := by
  have hq : (flow F lam j x (right j)).1.2 = 0 := congrFun hx (.inr j)
  exact recover_moments (trial_continuous F lam x j)
    (congrArg (fun y : State n => y.1.1) (flow_spec F lam j x).1) hq
    (trial_derivs F lam x j) ht

/- Every matched trial produces the same integral value at a shared endpoint.
This identity supplies the compatibility needed to glue the cell functions. -/
private theorem matched_trial_integral {lam : ℝ} (hlam : lam ≠ 0)
    (hK : KernelOnBlocks F K) {x : Endpoints n} (hx : endpointResidual F lam x = 0)
    {j : Fin n} {t : ℝ} (ht : t ∈ cell j) :
    (∑ i, ∫ s in left i..right i, K s t * trial F lam x i s) =
      lam * trial F lam x j t := by
  rw [trial, response, mul_comm lam, div_mul_cancel₀ _ hlam]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_on_cell hK i j (trial_continuous F lam x i) ht]
  unfold blockValue
  split_ifs with hij hji
  · rw [(matched_moments hx i (right_mem i)).1]
    exact congrArg (· * F.b i j t) (sub_eq_zero.mp (congrFun hx (.inl i)))
  · rw [(matched_moments hx i (left_mem i)).2, (flow_spec F lam i x).1]
    rfl
  · have hij' : i = j := le_antisymm (le_of_not_gt hji) (le_of_not_gt hij)
    subst i
    rw [(matched_moments hx j ht).1, (matched_moments hx j ht).2]

private theorem matched_fredholm (hn : 0 < n) {lam : ℝ} (hlam : lam ≠ 0)
    (hK : KernelOnBlocks F K) {x : Endpoints n} (hx : endpointResidual F lam x = 0)
    (hf : ∀ j t, t ∈ cell j → f t = trial F lam x j t) :
    ContinuousOn f (Icc (0 : ℝ) n) ∧ Fredholm n K lam f := by
  have hc : ContinuousOn f (Icc (0 : ℝ) n) := by
    have hs : Icc (0 : ℝ) n = ⋃ j : Fin n, cell j := by
      ext t
      simp only [mem_iUnion]
      exact ⟨mem_some_cell hn, fun ⟨j, hj⟩ => cell_subset j hj⟩
    rw [hs]
    exact (locallyFinite_of_finite (fun j : Fin n => cell j)).continuousOn_iUnion
      (fun _ => isClosed_Icc) (fun j => (trial_continuous F lam x j).congr (hf j))
  refine ⟨hc, (fredholm_iff_differential hn lam hK hc).2 ?_⟩
  let p (j : Fin n) (t : ℝ) := (flow F lam j x t).1.1
  let q (j : Fin n) (t : ℝ) := (flow F lam j x t).1.2
  refine (differential_iff_matching hlam).2
    ⟨fun j => x (.inl j), fun j => x (.inr j), p, q, ?_, ?_⟩
  · intro j
    refine ⟨?_, ?_, ?_, congrFun hx (.inr j)⟩
    · simp [p, (flow_spec F lam j x).1, initial]
    · simp [q, (flow_spec F lam j x).1, initial]
    · exact sub_eq_zero.mp (congrFun hx (.inl j))
  · intro j t ht
    exact ⟨(trial_derivs F lam x j t ht).1, (trial_derivs F lam x j t ht).2, hf j t ht⟩

private theorem matched_endpoint_eq {lam : ℝ} {x : Endpoints n}
    (hx : endpointResidual F lam x = 0) (hf : ∀ j t, t ∈ cell j → f t = trial F lam x j t) :
    x = endpointMoments F f := by
  funext k
  have heP (j : Fin n) : momentP F f j (right j) =
      momentP F (trial F lam x j) j (right j) := by
    apply intervalIntegral.integral_congr
    intro s hs
    dsimp only [weight]
    rw [hf j s (uIcc_subset_Icc (left_mem j) (right_mem j) hs)]
  have heQ (j : Fin n) : momentQ F f j (left j) =
      momentQ F (trial F lam x j) j (left j) := by
    apply intervalIntegral.integral_congr
    intro s hs
    dsimp only [weight]
    rw [hf j s (uIcc_subset_Icc (left_mem j) (right_mem j) hs)]
  cases k with
  | inl j =>
    change _ = momentP F f j (right j)
    rw [heP, (matched_moments hx j (right_mem j)).1]
    exact (sub_eq_zero.mp (congrFun hx (.inl j))).symm
  | inr j =>
    change _ = momentQ F f j (left j)
    rw [heQ, (matched_moments hx j (left_mem j)).2, (flow_spec F lam j x).1]
    rfl

private theorem fredholm_matches {lam : ℝ} (hlam : lam ≠ 0)
    (hK : KernelOnBlocks F K) (hf : ContinuousOn f (Icc (0 : ℝ) n)) (he : Fredholm n K lam f) :
    endpointResidual F lam (endpointMoments F f) = 0 ∧
      ∀ j t, t ∈ cell j → f t = trial F lam (endpointMoments F f) j t := by
  let x := endpointMoments F f
  let z (j : Fin n) (t : ℝ) : State n := ((momentP F f j t, momentQ F f j t), x)
  have hphi (j : Fin n) (t : ℝ) (ht : t ∈ cell j) :
      response F lam (fun i => x (.inl i)) (fun i => x (.inr i))
        j t (momentP F f j t) (momentQ F f j t) = f t := by
    change response F lam (fun i => momentP F f i (right i)) (fun i => momentQ F f i (left i))
      j t (momentP F f j t) (momentQ F f j t) = f t
    rw [response_eq, ← integral_as_sum hK hf ht, he t (cell_subset j ht),
      mul_comm lam, mul_div_cancel_right₀ _ hlam]
  have hz (j : Fin n) : EqOn (z j) (flow F lam j x) (cell j) := by
    apply (flow_spec F lam j x).2.2
    · simp [z, initial, x, endpointMoments, momentP]
    · intro t ht
      rw [field_eval]
      rw [show (z j t).2 = x from rfl, show (z j t).1.1 = momentP F f j t from rfl,
        show (z j t).1.2 = momentQ F f j t from rfl, hphi j t ht]
      exact ((momentP_deriv hf ht).prodMk (momentQ_deriv hf ht)).prodMk (hasDerivWithinAt_const ..)
  refine ⟨?_, ?_⟩
  · funext k
    cases k with
    | inl j => simp [endpointResidual, ← hz j (right_mem j), z, x, endpointMoments]
    | inr j =>
      change (flow F lam j x (right j)).1.2 = 0
      rw [← hz j (right_mem j)]
      simp [z, momentQ]
  · intro j t ht
    rw [trial, ← hz j ht]
    exact (hphi j t ht).symm

private theorem matching_reconstruct (hn : 0 < n) {lam : ℝ} (hlam : lam ≠ 0)
    (hK : KernelOnBlocks F K) {x : Endpoints n} (hx : endpointResidual F lam x = 0) :
    ∃ g : ℝ → ℝ, ContinuousOn g (Icc (0 : ℝ) n) ∧ Fredholm n K lam g ∧
      (∀ j t, t ∈ cell j → g t = trial F lam x j t) ∧
      (x ≠ 0 ↔ ∃ t ∈ Icc (0 : ℝ) n, g t ≠ 0) := by
  let g (t : ℝ) := (∑ i, ∫ s in left i..right i, K s t * trial F lam x i s) / lam
  have htrial (j : Fin n) (t : ℝ) (ht : t ∈ cell j) : g t = trial F lam x j t := by
    dsimp [g]
    rw [matched_trial_integral hlam hK hx ht, mul_comm lam, mul_div_cancel_right₀ _ hlam]
  obtain ⟨hc, he⟩ := matched_fredholm hn hlam hK hx htrial
  refine ⟨g, hc, he, htrial, ?_⟩
  constructor
  · intro hx0
    by_contra hg
    push Not at hg
    apply hx0
    rw [matched_endpoint_eq hx htrial]
    funext k
    cases k with
    | inl j =>
      change momentP F g j (right j) = 0
      rw [momentP, ← intervalIntegral.integral_zero]
      apply intervalIntegral.integral_congr
      intro s hs
      dsimp only [weight]
      rw [hg s (cell_subset j (uIcc_subset_Icc (left_mem j) (right_mem j) hs)),
        mul_zero, mul_zero]
    | inr j =>
      change momentQ F g j (left j) = 0
      rw [momentQ, ← intervalIntegral.integral_zero]
      apply intervalIntegral.integral_congr
      intro s hs
      dsimp only [weight]
      rw [hg s (cell_subset j (uIcc_subset_Icc (left_mem j) (right_mem j) hs)), mul_zero]
  · rintro ⟨t, ht, ht0⟩ rfl
    obtain ⟨j, hj⟩ := mem_some_cell hn ht
    apply ht0
    rw [htrial j t hj]
    have hz := flow_add F lam j (0 : Endpoints n) 0 hj
    rw [zero_add] at hz
    have hf0 : flow F lam j 0 t = 0 := by
      exact (add_left_cancel ((add_zero (flow F lam j 0 t)).trans hz)).symm
    simp [trial, response, hf0]


private theorem affine_product : AffineProductForm n := by
  intro a b c d i j t
  dsimp [affineFactors]
  ring

private theorem geometric_product : GeometricProductForm n := by
  intro a b c d hb hd i j t
  dsimp [geometricFactors]
  rw [Real.rpow_def_of_pos (hb j), Real.rpow_def_of_pos (hd i j)]
  have hz : Real.log (b j) * (t - left j) + Real.log (d i j) * (t - left i - left j) =
      -(Real.log (b j) * left j + Real.log (d i j) * (left i + left j)) +
        (Real.log (b j) + Real.log (d i j)) * t := by ring
  calc
    _ = a j * c i j * Real.exp
        (Real.log (b j) * (t - left j) + Real.log (d i j) * (t - left i - left j)) := by
      rw [Real.exp_add]
      ring
    _ = _ := by rw [hz, Real.exp_add]; ring

private theorem normalize {lam : ℝ} (hn : 0 < n)
    (he : Eigenfunction (n := n) K lam f) :
    ∃ g, Eigenfunction (n := n) K lam g ∧ (∫ t in (0 : ℝ)..(n : ℝ), (g t) ^ 2) = 1 := by
  obtain ⟨hc, he, t, ht, ht0⟩ := he
  let m : ℝ := ∫ s in (0 : ℝ)..(n : ℝ), (f s) ^ 2
  have hm : 0 < m := intervalIntegral.integral_pos (by exact_mod_cast hn) (hc.pow 2)
    (fun _ _ => sq_nonneg _) ⟨t, ht, sq_pos_of_ne_zero ht0⟩
  let c := (Real.sqrt m)⁻¹
  have hc₀ : c ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.2 hm)
  refine ⟨fun s => c * f s, ⟨continuousOn_const.mul hc, ?_, t, ht, mul_ne_zero hc₀ ht0⟩, ?_⟩
  · intro s hs
    calc
      _ = ∫ y in (0 : ℝ)..(n : ℝ), c * (K y s * f y) := by
        apply intervalIntegral.integral_congr
        intro y _
        ring
      _ = _ := by rw [intervalIntegral.integral_const_mul, he s hs]; ring
  · simp only [mul_pow, intervalIntegral.integral_const_mul]
    change c ^ 2 * m = 1
    have hc2 : c ^ 2 = m⁻¹ := by simp [c, inv_pow, Real.sq_sqrt hm.le]
    rw [hc2]
    exact inv_mul_cancel₀ hm.ne'

end OMA.P_mo_159285

open OMA.P_mo_159285

theorem OMA.solution : type_of% @OMA.S_mo_159285.main := by
  intro n hn F K hK lam
  refine ⟨affine_product, geometric_product, fun f hf => fredholm_iff_differential hn lam hK hf, fun hlam => ?_⟩
  refine ⟨?_, ?_, flow_spec F lam, matchingMatrix_apply F lam, ?_, ?_, ?_⟩
  · intro j
    have hc := field_continuous F lam j
    have hj := left_le_right j
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC _ (left_mem j))
    refine ⟨C, hC0, fun x m t ht => ?_⟩
    rw [← volterra_iter_term hj hc (initial j x) m ⟨t, ht⟩]
    have hnorm : ‖ContinuousMap.const (Icc (left j) (right j)) (initial j x)‖ ≤ ‖initial j x‖ :=
      (ContinuousMap.norm_le _ (norm_nonneg _)).2 (fun _ => le_rfl)
    exact (volterra_iter_estimate hj hc hC hC0
      (ContinuousMap.const (Icc (left j) (right j)) (initial j x)) m ⟨t, ht⟩).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hnorm
          (pow_nonneg (mul_nonneg hC0 (sub_nonneg.mpr ht.1)) _)) (by positivity))
  · intro j x t ht
    exact (volterra_hasSum (left_le_right j) (field_continuous F lam j)
      (initial j x) ⟨t, ht⟩).summable.hasSum
  · intro f hf
    simp only [matchingMatrix_apply]
    constructor
    · intro he
      exact ⟨endpointMoments F f, fredholm_matches hlam hK hf he,
        fun _ h => matched_endpoint_eq h.1 h.2⟩
    · rintro ⟨x, ⟨hx, htrial⟩, _⟩
      exact (matched_fredholm hn hlam hK hx htrial).2
  · intro x hx
    exact matching_reconstruct hn hlam hK ((matchingMatrix_apply F lam x).symm.trans hx)
  · have hspec : (matchingMatrix F lam).det = 0 ↔ ∃ f, Eigenfunction (n := n) K lam f := by
      rw [← Matrix.exists_mulVec_eq_zero_iff]
      simp only [matchingMatrix_apply]
      constructor
      · rintro ⟨x, hx0, hx⟩
        obtain ⟨f, hc, he, _, h⟩ := matching_reconstruct hn hlam hK hx
        exact ⟨f, hc, he, h.mp hx0⟩
      · rintro ⟨f, hc, he, t, ht, ht0⟩
        obtain ⟨hm, hf⟩ := fredholm_matches hlam hK hc he
        refine ⟨endpointMoments F f, ?_, hm⟩
        intro hx
        obtain ⟨g, _, _, hg, hg0⟩ := matching_reconstruct hn hlam hK hm
        have hgt : g t = 0 := by
          by_contra hne
          exact (hg0.mpr ⟨t, ht, hne⟩) hx
        obtain ⟨j, hj⟩ := mem_some_cell hn ht
        exact ht0 ((hf j t hj).trans ((hg j t hj).symm.trans hgt))
    refine ⟨hspec, ?_⟩
    rw [hspec]
    exact ⟨fun ⟨_, hf⟩ => normalize hn hf, fun ⟨f, hf, _⟩ => ⟨f, hf⟩⟩
