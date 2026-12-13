import OMAStatements.S_mo_449250
import Mathlib

namespace OMA.P449250

open OMA.S_mo_449250 MeasureTheory Finset

/-! ### The game -/

theorem play_none {m : ℕ} {x : ℝ} {v : Fin (m+1) → ℝ × ℝ}
    (h : pick x (v 0).1 (v 0).2 = none) : play (m+1) x v = 0 := by
  simp only [play, h]

theorem play_some {m : ℕ} {x c : ℝ} {v : Fin (m+1) → ℝ × ℝ}
    (h : pick x (v 0).1 (v 0).2 = some c) :
    play (m+1) x v = play m (x + c) (fun i => v i.succ) := by
  simp only [play, h]

theorem pick_none {x a b : ℝ} (h : pick x a b = none) : x < a ∧ x < b := by
  unfold pick at h
  split_ifs at h with h1 h2 h3 <;> (try simp at h)
  exact ⟨lt_of_not_ge h1, lt_of_not_ge h3⟩

theorem pick_some {x a b c : ℝ} (h : pick x a b = some c) :
    c ≤ x ∧ (a ≤ x → a ≤ c) ∧ (b ≤ x → b ≤ c) ∧ (c = a ∨ c = b) := by
  unfold pick at h
  split_ifs at h with h1 h2 h3
  · simp only [Option.some.injEq] at h
    subst h
    refine ⟨max_le h1 h2, fun _ => le_max_left _ _, fun _ => le_max_right _ _, ?_⟩
    rcases le_total a b with hab | hab
    · right; exact max_eq_right hab
    · left; exact max_eq_left hab
  · simp only [Option.some.injEq] at h
    subst h
    exact ⟨h1, fun _ => le_refl _, fun hb => absurd hb h2, Or.inl rfl⟩
  · simp only [Option.some.injEq] at h
    subst h
    exact ⟨h3, fun ha => absurd ha h1, fun _ => le_refl _, Or.inr rfl⟩

theorem play_nonneg : ∀ (m : ℕ) (x : ℝ) (u : Fin m → ℝ × ℝ), 0 ≤ x →
    (∀ i, 0 ≤ (u i).1 ∧ 0 ≤ (u i).2) → 0 ≤ play m x u := by
  intro m
  induction m with
  | zero => intro x u hx _; simpa [play] using hx
  | succ m ih =>
    intro x u hx hu
    rcases hp : pick x (u 0).1 (u 0).2 with _ | c
    · rw [play_none hp]
    · rw [play_some hp]
      obtain ⟨_, _, _, hc⟩ := pick_some hp
      have hc0 : 0 ≤ c := by
        rcases hc with rfl | rfl
        · exact (hu 0).1
        · exact (hu 0).2
      exact ih _ _ (by linarith) (fun i => hu i.succ)

theorem play_le : ∀ (m : ℕ) (x : ℝ) (u : Fin m → ℝ × ℝ), 0 ≤ x →
    (∀ i, 0 ≤ (u i).1 ∧ 0 ≤ (u i).2) → play m x u ≤ x * 2 ^ m := by
  intro m
  induction m with
  | zero => intro x u _ _; simp [play]
  | succ m ih =>
    intro x u hx hu
    rcases hp : pick x (u 0).1 (u 0).2 with _ | c
    · rw [play_none hp]; positivity
    · rw [play_some hp]
      obtain ⟨hcx, _, _, hc⟩ := pick_some hp
      have hc0 : 0 ≤ c := by
        rcases hc with rfl | rfl
        · exact (hu 0).1
        · exact (hu 0).2
      have := ih (x + c) (fun i => u i.succ) (by linarith) (fun i => hu i.succ)
      have h2 : (x + c) * 2 ^ m ≤ (2 * x) * 2 ^ m :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      calc _ ≤ (x + c) * 2 ^ m := this
        _ ≤ (2 * x) * 2 ^ m := h2
        _ = x * 2 ^ (m+1) := by ring

/-- the rounded road number -/
noncomputable def rd (n : ℕ) (a : ℝ) : ℕ := denom n (roundLevel n a)

theorem rd_eq (n : ℕ) (a : ℝ) : rd n a = min (⌈a⌉₊ - 1) (2^n - 1) + 1 := rfl

theorem rd_le_iff (n : ℕ) (a : ℝ) (X : ℕ) (h1 : 1 ≤ X) (h2 : X + 1 ≤ 2^n) :
    ((rd n a : ℕ) : ℝ) ≤ (X : ℝ) ↔ a ≤ (X : ℝ) := by
  rw [Nat.cast_le, rd_eq, ← Nat.ceil_le]
  omega

theorem le_rd (n : ℕ) (a : ℝ) (X : ℕ) (h1 : 1 ≤ X) (h2 : X + 1 ≤ 2^n) (ha : a ≤ (X : ℝ)) :
    a ≤ ((rd n a : ℕ) : ℝ) := by
  have hc : ⌈a⌉₊ ≤ X := Nat.ceil_le.2 ha
  have : ⌈a⌉₊ ≤ rd n a := by rw [rd_eq]; omega
  exact (Nat.le_ceil a).trans (by exact_mod_cast this)

theorem mono (n : ℕ) : ∀ (m : ℕ) (x : ℝ) (X : ℕ) (u : Fin m → ℝ × ℝ), x ≤ X → 1 ≤ X →
    X * 2^m ≤ 2^n →
    play m x u ≤ play m (X : ℝ) (fun i => (((rd n (u i).1 : ℕ) : ℝ), ((rd n (u i).2 : ℕ) : ℝ))) := by
  intro m
  induction m with
  | zero => intro x X u hx _ _; simpa [play] using hx
  | succ m ih =>
    intro x X u hx hX1 hXn
    have hX2 : X + 1 ≤ 2^n := by
      have : X * 2 ≤ X * 2^(m+1) := Nat.mul_le_mul_left _ (by
        have := Nat.one_le_two_pow (n := m); rw [pow_succ]; omega)
      omega
    have hA := rd_le_iff n (u 0).1 X hX1 hX2
    have hB := rd_le_iff n (u 0).2 X hX1 hX2
    have hR0 : ∀ i, 0 ≤ (((rd n (u i).1 : ℕ) : ℝ), ((rd n (u i).2 : ℕ) : ℝ)).1 ∧
        0 ≤ (((rd n (u i).1 : ℕ) : ℝ), ((rd n (u i).2 : ℕ) : ℝ)).2 :=
      fun i => ⟨Nat.cast_nonneg _, Nat.cast_nonneg _⟩
    rcases hp : pick x (u 0).1 (u 0).2 with _ | c
    · rw [play_none hp]
      exact play_nonneg _ _ _ (Nat.cast_nonneg _) hR0
    · rw [play_some hp]
      obtain ⟨hcx, ha, hb, hc⟩ := pick_some hp
      rcases hP : pick (X : ℝ) ((rd n (u 0).1 : ℕ) : ℝ) ((rd n (u 0).2 : ℕ) : ℝ) with _ | C
      · exfalso
        obtain ⟨h1, h2⟩ := pick_none hP
        rcases hc with rfl | rfl
        · have := hA.2 (hcx.trans hx); linarith
        · have := hB.2 (hcx.trans hx); linarith
      · have hP' : pick (X : ℝ) ((fun i => (((rd n (u i).1 : ℕ) : ℝ),
            ((rd n (u i).2 : ℕ) : ℝ))) 0).1 ((fun i => (((rd n (u i).1 : ℕ) : ℝ),
            ((rd n (u i).2 : ℕ) : ℝ))) 0).2 = some C := hP
        rw [play_some hP']
        obtain ⟨hCX, hA', hB', hC⟩ := pick_some hP
        obtain ⟨k, hk, hkX⟩ : ∃ k : ℕ, C = (k : ℝ) ∧ k ≤ X := by
          rcases hC with h | h
          · exact ⟨_, h, by exact_mod_cast (h ▸ hCX)⟩
          · exact ⟨_, h, by exact_mod_cast (h ▸ hCX)⟩
        have hcC : c ≤ C := by
          rcases hc with rfl | rfl
          · have h1 := hcx.trans hx
            exact (le_rd n _ X hX1 hX2 h1).trans (hA' (hA.2 h1))
          · have h1 := hcx.trans hx
            exact (le_rd n _ X hX1 hX2 h1).trans (hB' (hB.2 h1))
        have := ih (x + c) (X + k) (fun i => u i.succ) (by push_cast; linarith)
          (by omega) (by
            have : (X + k) * 2^m ≤ (X + X) * 2^m := Nat.mul_le_mul_right _ (by omega)
            rw [pow_succ] at hXn
            nlinarith)
        rw [hk]
        push_cast at this
        exact this

theorem score_le (two : Bool) (n : ℕ) (v : Fin (2*n) → ℝ) :
    score two n v ≤ discreteScore two n (fun i => roundLevel n (v i)) := by
  unfold discreteScore score
  have h := mono n n 1 1 (layers two n v) (by norm_num) le_rfl (by simp)
  have e : layers two n (fun i => ((denom n (roundLevel n (v i)) : ℕ) : ℝ)) =
      fun i => (((rd n (layers two n v i).1 : ℕ) : ℝ), ((rd n (layers two n v i).2 : ℕ) : ℝ)) := by
    funext i
    cases two <;> rfl
  rw [e]
  simpa using h

theorem dscore_bounds (two : Bool) (n : ℕ) (w : Fin (2*n) → Level n) :
    0 ≤ discreteScore two n w ∧ discreteScore two n w ≤ 2^n := by
  unfold discreteScore score
  have hu : ∀ i, 0 ≤ (layers two n (fun i => ((denom n (w i) : ℕ) : ℝ)) i).1 ∧
      0 ≤ (layers two n (fun i => ((denom n (w i) : ℕ) : ℝ)) i).2 := by
    intro i; cases two <;> exact ⟨Nat.cast_nonneg _, Nat.cast_nonneg _⟩
  refine ⟨play_nonneg _ _ _ (by norm_num) hu, ?_⟩
  have := play_le n 1 _ (by norm_num) hu
  simpa using this

/-! ### Measure theory -/

theorem measurable_roundLevel (n : ℕ) : Measurable (roundLevel n) := by
  have : roundLevel n = (fun k : ℕ => (⟨min (k-1) (2^n-1), by
      have h : 0 < 2^n := by positivity
      exact (min_le_right _ _).trans_lt (by omega)⟩ : Level n)) ∘ (Nat.ceil : ℝ → ℕ) := by
    funext x; rfl
  rw [this]
  exact measurable_from_nat.comp Nat.measurable_ceil

noncomputable def pL (n : ℕ) (P : Measure ℝ) : Level n → ℝ :=
  fun i => (P.map (roundLevel n)).real {i}

theorem measurable_round_vec (n m : ℕ) :
    Measurable (fun v : Fin m → ℝ => fun i => roundLevel n (v i)) :=
  measurable_pi_lambda _ (fun i => (measurable_roundLevel n).comp (measurable_pi_apply i))

theorem integral_round (n m : ℕ) (P : Measure ℝ) [IsProbabilityMeasure P]
    (G : (Fin m → Level n) → ℝ) :
    ∫ v, G (fun i => roundLevel n (v i)) ∂(Measure.pi fun _ : Fin m => P) =
      iidYield m (pL n P) G := by
  rw [← integral_map (measurable_round_vec n m).aemeasurable
    (measurable_of_countable G).aestronglyMeasurable]
  rw [Measure.pi_map_pi (fun i => (measurable_roundLevel n).aemeasurable)]
  rw [integral_fintype (Integrable.of_finite)]
  unfold iidYield
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [smul_eq_mul]
  congr 1
  rw [Measure.real, ← Set.univ_pi_singleton, Measure.pi_pi, ENNReal.toReal_prod]
  rfl

theorem pL_simplex (n : ℕ) (P : Measure ℝ) [IsProbabilityMeasure P] : simplex (pL n P) := by
  refine ⟨fun i => measureReal_nonneg, ?_⟩
  haveI : IsProbabilityMeasure (P.map (roundLevel n)) :=
    Measure.isProbabilityMeasure_map (measurable_roundLevel n).aemeasurable
  unfold pL
  simp only [Measure.real]
  rw [← ENNReal.toReal_sum (fun i _ => measure_ne_top _ _)]
  rw [sum_measure_singleton, Finset.coe_univ, measure_univ]
  simp

theorem expected_le (two : Bool) (n : ℕ) (P : Measure ℝ) [IsProbabilityMeasure P] :
    expectedScore two n P ≤ objective two n (pL n P) := by
  unfold expectedScore objective
  rw [← integral_round]
  have hG : Integrable (fun v : Fin (2*n) → ℝ => discreteScore two n (fun i => roundLevel n (v i)))
      (Measure.pi fun _ : Fin (2*n) => P) := by
    refine Integrable.of_bound
      ((measurable_of_countable (discreteScore two n)).comp
        (measurable_round_vec n (2*n))).aestronglyMeasurable
      (2^n) (Filter.Eventually.of_forall fun v => ?_)
    have := dscore_bounds two n (fun i => roundLevel n (v i))
    rw [Real.norm_eq_abs, abs_of_nonneg this.1]
    exact this.2
  by_cases hint : Integrable (score two n) (Measure.pi fun _ : Fin (2*n) => P)
  · exact integral_mono hint hG (fun v => score_le two n v)
  · rw [integral_undef hint]
    exact integral_nonneg (fun v => (dscore_bounds two n _).1)

theorem roundLevel_denom (n : ℕ) (j : Level n) : roundLevel n ((denom n j : ℕ) : ℝ) = j := by
  apply Fin.ext
  simp only [roundLevel, denom, Nat.ceil_natCast]
  have := j.2
  omega

theorem rl_prob (n : ℕ) (p : Level n → ℝ) (hp : simplex p) :
    IsProbabilityMeasure (roadLaw n p) := by
  constructor
  unfold roadLaw
  rw [Measure.coe_finset_sum, Finset.sum_apply]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hp.1 i), hp.2, ENNReal.ofReal_one]

theorem roadLaw_apply (n : ℕ) (p : Level n → ℝ) (s : Set ℝ) (hs : MeasurableSet s) :
    roadLaw n p s = ∑ j, ENNReal.ofReal (p j) * s.indicator 1 ((denom n j : ℕ) : ℝ) := by
  unfold roadLaw
  rw [Measure.coe_finset_sum, Finset.sum_apply]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]

theorem pL_roadLaw (n : ℕ) (p : Level n → ℝ) (hp : simplex p) : pL n (roadLaw n p) = p := by
  funext i
  unfold pL
  rw [Measure.real, Measure.map_apply (measurable_roundLevel n) (measurableSet_singleton i),
    roadLaw_apply n p _ ((measurable_roundLevel n) (measurableSet_singleton i))]
  rw [Finset.sum_eq_single i]
  · rw [Set.indicator_of_mem (by simp [roundLevel_denom])]
    simp [ENNReal.toReal_ofReal (hp.1 i)]
  · intro j _ hji
    rw [Set.indicator_of_notMem (by simp [roundLevel_denom, hji])]
    simp
  · intro h; exact absurd (Finset.mem_univ i) h

theorem expected_roadLaw (two : Bool) (n : ℕ) (p : Level n → ℝ) (hp : simplex p) :
    expectedScore two n (roadLaw n p) = objective two n p := by
  haveI := rl_prob n p hp
  let D : Set ℝ := Set.range (fun j : Level n => ((denom n j : ℕ) : ℝ))
  have hDm : MeasurableSet D := (Set.finite_range _).measurableSet
  have hDc : roadLaw n p Dᶜ = 0 := by
    rw [roadLaw_apply n p _ hDm.compl]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Set.indicator_of_notMem (by simp [D])]
    simp
  have hae : ∀ᵐ v ∂(Measure.pi fun _ : Fin (2*n) => roadLaw n p), ∀ i, v i ∈ D := by
    rw [ae_all_iff]
    intro i
    rw [ae_iff]
    exact Measure.pi_eval_preimage_null (fun _ : Fin (2*n) => roadLaw n p) (i := i) (s := Dᶜ) hDc
  unfold expectedScore objective
  rw [← pL_roadLaw n p hp, ← integral_round, pL_roadLaw n p hp]
  refine integral_congr_ae (hae.mono fun v hv => ?_)
  unfold discreteScore
  congr 1
  funext i
  obtain ⟨j, hj⟩ := hv i
  simp only at hj
  dsimp only
  rw [← hj, roundLevel_denom]

/-! ### Lipschitz bound and grid -/

theorem sum_prod_one {α : Type*} [Fintype α] [DecidableEq α] (m : ℕ) (p : α → ℝ)
    (hp : simplex p) : ∑ w : Fin m → α, ∏ i, p (w i) = 1 := by
  have := Finset.prod_univ_sum (fun _ : Fin m => (Finset.univ : Finset α)) (fun _ a => p a)
  rw [Fintype.piFinset_univ] at this
  rw [← this, hp.2]
  simp

theorem prod_diff {α : Type*} [Fintype α] [DecidableEq α] (p q : α → ℝ) (hp : simplex p)
    (hq : simplex q) : ∀ m : ℕ,
    ∑ w : Fin m → α, |∏ i, p (w i) - ∏ i, q (w i)| ≤ m * ∑ a, |p a - q a| := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← (Fin.consEquiv fun _ : Fin (m+1) => α).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have hP : ∀ w : Fin m → α, 0 ≤ ∏ i, p (w i) := fun w => Finset.prod_nonneg fun i _ => hp.1 _
    have hQ : ∀ w : Fin m → α, 0 ≤ ∏ i, q (w i) := fun w => Finset.prod_nonneg fun i _ => hq.1 _
    have step : ∀ a (w : Fin m → α), |p a * ∏ i, p (w i) - q a * ∏ i, q (w i)| ≤
        |p a - q a| * ∏ i, p (w i) + q a * |∏ i, p (w i) - ∏ i, q (w i)| := by
      intro a w
      have e : p a * ∏ i, p (w i) - q a * ∏ i, q (w i) =
          (p a - q a) * ∏ i, p (w i) + q a * (∏ i, p (w i) - ∏ i, q (w i)) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (hP w), abs_of_nonneg (hq.1 a)]
    calc ∑ a, ∑ w : Fin m → α, |p a * ∏ i, p (w i) - q a * ∏ i, q (w i)|
        ≤ ∑ a, ∑ w : Fin m → α, (|p a - q a| * ∏ i, p (w i) +
            q a * |∏ i, p (w i) - ∏ i, q (w i)|) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun w _ => step a w
      _ = ∑ a, (|p a - q a| * ∑ w : Fin m → α, ∏ i, p (w i) +
            q a * ∑ w : Fin m → α, |∏ i, p (w i) - ∏ i, q (w i)|) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ = ∑ a, |p a - q a| + (∑ a, q a) *
            ∑ w : Fin m → α, |∏ i, p (w i) - ∏ i, q (w i)| := by
          rw [sum_prod_one m p hp, Finset.sum_add_distrib, Finset.sum_mul]
          simp
      _ ≤ ((m + 1 : ℕ) : ℝ) * ∑ a, |p a - q a| := by
          rw [hq.2, one_mul]
          push_cast
          linarith

theorem objective_lip (two : Bool) (n : ℕ) (p q : Level n → ℝ) (hp : simplex p)
    (hq : simplex q) :
    objective two n p - objective two n q ≤ 2^n * ((2 * n : ℕ) * ∑ a, |p a - q a|) := by
  unfold objective iidYield
  rw [← Finset.sum_sub_distrib]
  calc ∑ w, ((∏ i, p (w i)) * discreteScore two n w - (∏ i, q (w i)) * discreteScore two n w)
      ≤ ∑ w : Fin (2*n) → Level n, 2^n * |∏ i, p (w i) - ∏ i, q (w i)| := by
        refine Finset.sum_le_sum fun w _ => ?_
        have hb := dscore_bounds two n w
        rw [← sub_mul]
        calc (∏ i, p (w i) - ∏ i, q (w i)) * discreteScore two n w
            ≤ |∏ i, p (w i) - ∏ i, q (w i)| * discreteScore two n w :=
              mul_le_mul_of_nonneg_right (le_abs_self _) hb.1
          _ ≤ |∏ i, p (w i) - ∏ i, q (w i)| * 2^n :=
              mul_le_mul_of_nonneg_left hb.2 (abs_nonneg _)
          _ = 2^n * |∏ i, p (w i) - ∏ i, q (w i)| := by ring
    _ = 2^n * ∑ w : Fin (2*n) → Level n, |∏ i, p (w i) - ∏ i, q (w i)| := by
        rw [Finset.mul_sum]
    _ ≤ 2^n * ((2 * n : ℕ) * ∑ a, |p a - q a|) :=
        mul_le_mul_of_nonneg_left (prod_diff p q hp hq (2*n)) (by positivity)

theorem grid_simplex (n K : ℕ) (hK : 0 < K) (c : countGrid (Level n) K) :
    simplex (gridLaw K (fun i => (c.val i).val)) := by
  refine ⟨fun i => by unfold gridLaw; positivity, ?_⟩
  unfold gridLaw
  rw [← Finset.sum_div]
  have : (∑ i, ((c.val i).val : ℝ)) = K := by exact_mod_cast c.2
  rw [this]
  field_simp

theorem grid_round (n K : ℕ) (hK : 0 < K) (p : Level n → ℝ) (hp : simplex p) :
    ∃ d : countGrid (Level n) K,
      ∑ i, |gridLaw K (fun i => (d.val i).val) i - p i| ≤ 2^n / K := by
  classical
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  let f : Level n → ℕ := fun i => ⌊(K : ℝ) * p i⌋₊
  have hf1 : ∀ i, ((f i : ℕ) : ℝ) ≤ K * p i := fun i =>
    Nat.floor_le (mul_nonneg hKr.le (hp.1 i))
  have hf2 : ∀ i, (K : ℝ) * p i < (f i : ℝ) + 1 := fun i => Nat.lt_floor_add_one _
  have hsumR : (∑ i, (f i : ℝ)) ≤ K := by
    calc (∑ i, (f i : ℝ)) ≤ ∑ i, (K : ℝ) * p i := Finset.sum_le_sum fun i _ => hf1 i
      _ = K := by rw [← Finset.mul_sum, hp.2, mul_one]
  have hsum : (∑ i, f i) ≤ K := by exact_mod_cast hsumR
  have hgapR : (K : ℝ) - ∑ i, (f i : ℝ) < (Finset.univ : Finset (Level n)).card := by
    have : (K : ℝ) - ∑ i, (f i : ℝ) = ∑ i, ((K : ℝ) * p i - f i) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hp.2, mul_one]
    rw [this]
    have hne : (Finset.univ : Finset (Level n)).Nonempty := Finset.univ_nonempty
    calc ∑ i, ((K : ℝ) * p i - f i) < ∑ _i : Level n, (1 : ℝ) :=
          Finset.sum_lt_sum_of_nonempty hne fun i _ => by linarith [hf2 i]
      _ = _ := by simp
  have hgap : K - ∑ i, f i ≤ (Finset.univ : Finset (Level n)).card := by
    have : ((K - ∑ i, f i : ℕ) : ℝ) = (K : ℝ) - ∑ i, (f i : ℝ) := by
      rw [Nat.cast_sub hsum]; push_cast; rfl
    have h2 : ((K - ∑ i, f i : ℕ) : ℝ) < ((Finset.univ : Finset (Level n)).card : ℝ) := by
      rw [this]; exact hgapR
    exact_mod_cast h2.le
  obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq hgap
  let d : Level n → ℕ := fun i => f i + if i ∈ s then 1 else 0
  have hdsum : ∑ i, d i = K := by
    simp only [d, Finset.sum_add_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter,
      Finset.univ_inter, hs]
    simp only [Nat.cast_id]
    omega
  have hdle : ∀ i, d i ≤ K := fun i => by
    rw [← hdsum]
    exact Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  refine ⟨⟨fun i => ⟨d i, Nat.lt_succ_of_le (hdle i)⟩, hdsum⟩, ?_⟩
  have hterm : ∀ i, |gridLaw K (fun i => d i) i - p i| ≤ 1 / K := by
    intro i
    unfold gridLaw
    have h1 : (f i : ℝ) ≤ (d i : ℝ) := by simp only [d]; push_cast; split_ifs <;> linarith
    have h2 : (d i : ℝ) ≤ (f i : ℝ) + 1 := by simp only [d]; push_cast; split_ifs <;> linarith
    show |((d i : ℕ) : ℝ) / K - p i| ≤ 1 / K
    rw [show ((d i : ℕ) : ℝ) / K - p i = (((d i : ℕ) : ℝ) - K * p i) / K by field_simp,
      abs_div, abs_of_pos hKr, div_le_div_iff_of_pos_right hKr, abs_le]
    constructor <;> linarith [hf1 i, hf2 i]
  calc ∑ i, |gridLaw K (fun i => d i) i - p i| ≤ ∑ _i : Level n, 1 / (K : ℝ) :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = 2^n / K := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring


theorem grid_nonempty (n K : ℕ) : Nonempty (countGrid (Level n) K) := by
  classical
  have h0 : 0 < 2^n := by positivity
  let i0 : Level n := ⟨0, h0⟩
  refine ⟨⟨fun i => if i = i0 then ⟨K, Nat.lt_succ_self K⟩ else ⟨0, Nat.succ_pos K⟩, ?_⟩⟩
  rw [Finset.sum_eq_single i0]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ i0) h

end OMA.P449250

open OMA.S_mo_449250 OMA.P449250 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_449250.main := by
  intro two n
  have hcpt := isCompact_stdSimplex ℝ (Level n)
  have hne : (stdSimplex ℝ (Level n)).Nonempty := by
    have h0 : 0 < 2^n := by positivity
    exact ⟨_, single_mem_stdSimplex ℝ (⟨0, h0⟩ : Level n)⟩
  have hcont : Continuous (fun p : Level n → ℝ => objective two n p) := by
    unfold objective iidYield
    refine continuous_finset_sum _ fun w _ => ?_
    apply Continuous.mul _ continuous_const
    exact continuous_finset_prod _ fun i _ => continuous_apply (w i)
  obtain ⟨ps, hps, hmax⟩ := hcpt.exists_isMaxOn hne hcont.continuousOn
  have hps' : simplex ps := hps
  have hmax' : ∀ q, simplex q → objective two n q ≤ objective two n ps :=
    fun q hq => hmax (show q ∈ stdSimplex ℝ (Level n) from hq)
  have hbest : ∀ (P : Measure ℝ), IsProbabilityMeasure P →
      expectedScore two n P ≤ objective two n ps := by
    intro P hP
    exact (expected_le two n P).trans (hmax' _ (pL_simplex n P))
  refine ⟨⟨ps, hps', rl_prob n ps hps', expected_roadLaw two n ps hps', fun P hP => ?_⟩, ?_, ?_⟩
  · rw [expected_roadLaw two n ps hps']
    exact hbest P hP
  · intro p hp
    constructor
    · intro hpm P hP
      rw [expected_roadLaw two n p hp]
      exact (expected_le two n P).trans (hpm _ (pL_simplex n P))
    · intro hpm q hq
      haveI := rl_prob n q hq
      have := hpm (roadLaw n q) inferInstance
      rwa [expected_roadLaw two n p hp, expected_roadLaw two n q hq] at this
  · intro K hK
    haveI := grid_nonempty n K
    haveI : Finite (countGrid (Level n) K) := by unfold countGrid; infer_instance
    obtain ⟨c, hc⟩ := Finite.exists_max
      (fun d : countGrid (Level n) K => objective two n (gridLaw K (fun i => (d.val i).val)))
    refine ⟨c, hc, fun P hP => ?_⟩
    obtain ⟨d, hd⟩ := grid_round n K hK ps hps'
    have hl := objective_lip two n ps _ hps' (grid_simplex n K hK d)
    have hdc := hc d
    have hb := hbest P hP
    have hsum : (∑ a, |ps a - gridLaw K (fun i => (d.val i).val) a|) ≤ 2^n / K := by
      calc (∑ a, |ps a - gridLaw K (fun i => (d.val i).val) a|)
          = ∑ a, |gridLaw K (fun i => (d.val i).val) a - ps a| := by
            refine Finset.sum_congr rfl fun a _ => abs_sub_comm _ _
        _ ≤ _ := hd
    have hK' : (0 : ℝ) < K := by exact_mod_cast hK
    have e : (2:ℝ)^n * (((2 * n : ℕ) : ℝ) * (2^n / K)) = (2*(n:ℝ))*(2:ℝ)^n*(2:ℝ)^n/K := by
      push_cast; ring
    have h2 : (2:ℝ)^n * (((2 * n : ℕ) : ℝ) * ∑ a, |ps a - gridLaw K (fun i => (d.val i).val) a|)
        ≤ (2:ℝ)^n * (((2 * n : ℕ) : ℝ) * (2^n / K)) := by
      gcongr
    linarith
