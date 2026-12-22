import OMAStatements.S_mo_342446
open OMA.S_mo_342446
open MeasureTheory Set

lemma mo342_pow (a k : ℝ) (n : ℕ) :
    (∫ x in (0 : ℝ)..a, k * x ^ n) = k * (a ^ (n + 1) / (↑n + 1)) := by
  rw [intervalIntegral.integral_const_mul, integral_pow]
  simp

noncomputable def mo342_inner (u t : ℝ) : ℝ :=
  u ^ 2 * (t ^ 7 * (u * (t + u)) ^ 2 / 420 +
    t ^ 9 * (u * (t + u)) / 1260 + t ^ 11 / 13860)

set_option maxHeartbeats 2000000 in
lemma mo342_eval_inner (u t : ℝ) :
    (∫ v in (0 : ℝ)..t / 2,
      ((t - 2 * v) * (t - v) * (t + u - v) * v * (u + v) * u) ^ 2) =
      mo342_inner u t := by
  have he : (fun v : ℝ =>
      ((t - 2 * v) * (t - v) * (t + u - v) * v * (u + v) * u) ^ 2) =
      (fun v : ℝ =>
          (u ^ 2 * ((1 : ℝ) * t ^ 4 * (u * (t + u)) ^ 2)) * v ^ 2 +
          (u ^ 2 * ((-6 : ℝ) * t ^ 3 * (u * (t + u)) ^ 2 + (2 : ℝ) * t ^ 5 * (u * (t + u)) ^ 1)) * v ^ 3 +
          (u ^ 2 * ((13 : ℝ) * t ^ 2 * (u * (t + u)) ^ 2 + (-14 : ℝ) * t ^ 4 * (u * (t + u)) ^ 1 + (1 : ℝ) * t ^ 6 * (u * (t + u)) ^ 0)) * v ^ 4 +
          (u ^ 2 * ((-12 : ℝ) * t ^ 1 * (u * (t + u)) ^ 2 + (38 : ℝ) * t ^ 3 * (u * (t + u)) ^ 1 + (-8 : ℝ) * t ^ 5 * (u * (t + u)) ^ 0)) * v ^ 5 +
          (u ^ 2 * ((4 : ℝ) * t ^ 0 * (u * (t + u)) ^ 2 + (-50 : ℝ) * t ^ 2 * (u * (t + u)) ^ 1 + (26 : ℝ) * t ^ 4 * (u * (t + u)) ^ 0)) * v ^ 6 +
          (u ^ 2 * ((32 : ℝ) * t ^ 1 * (u * (t + u)) ^ 1 + (-44 : ℝ) * t ^ 3 * (u * (t + u)) ^ 0)) * v ^ 7 +
          (u ^ 2 * ((-8 : ℝ) * t ^ 0 * (u * (t + u)) ^ 1 + (41 : ℝ) * t ^ 2 * (u * (t + u)) ^ 0)) * v ^ 8 +
          (u ^ 2 * ((-20 : ℝ) * t ^ 1 * (u * (t + u)) ^ 0)) * v ^ 9 +
          (u ^ 2 * ((4 : ℝ) * t ^ 0 * (u * (t + u)) ^ 0)) * v ^ 10) := by
    funext v
    ring
  rw [he]
  simp (discharger := apply Continuous.intervalIntegrable; fun_prop) only
    [intervalIntegral.integral_add, mo342_pow]
  unfold mo342_inner
  push_cast
  ring

set_option maxHeartbeats 2000000 in
lemma mo342_eval_middle (s : ℝ) :
    (∫ u in (0 : ℝ)..s / 3, mo342_inner u (s - 3 * u)) = s ^ 14 / 151351200 := by
  have he : (fun u : ℝ => mo342_inner u (s - 3 * u)) =
      (fun u : ℝ =>
          (1 / 13860 : ℝ) * s ^ 11 * u ^ 2 +
          (-1 / 630 : ℝ) * s ^ 10 * u ^ 3 +
          (19 / 1260 : ℝ) * s ^ 9 * u ^ 4 +
          (-17 / 210 : ℝ) * s ^ 8 * u ^ 5 +
          (23 / 84 : ℝ) * s ^ 7 * u ^ 6 +
          (-13 / 20 : ℝ) * s ^ 6 * u ^ 7 +
          (27 / 20 : ℝ) * s ^ 5 * u ^ 8 +
          (-423 / 140 : ℝ) * s ^ 4 * u ^ 9 +
          (216 / 35 : ℝ) * s ^ 3 * u ^ 10 +
          (-243 / 28 : ℝ) * s ^ 2 * u ^ 11 +
          (243 / 35 : ℝ) * s ^ 1 * u ^ 12 +
          (-729 / 308 : ℝ) * s ^ 0 * u ^ 13) := by
    funext u
    unfold mo342_inner
    ring
  rw [he]
  simp (discharger := apply Continuous.intervalIntegrable; fun_prop) only
    [intervalIntegral.integral_add, mo342_pow]
  push_cast
  ring

lemma mo342_eval_outer :
    (∫ a in (0 : ℝ)..1 / 4, (1 - 4 * a) ^ 14 / 151351200) = 1 / 9081072000 := by
  have he : (fun a : ℝ => (1 - 4 * a) ^ 14 / 151351200) =
      (fun a : ℝ => (1 / 151351200) * (4 * (1 / 4 - a)) ^ 14) := by
    funext a
    ring
  rw [he, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun x : ℝ => (4 * x) ^ 14) (1 / 4)]
  norm_num only [sub_self, sub_zero]
  rw [intervalIntegral.integral_comp_mul_left (fun x : ℝ => x ^ 14) (by norm_num : (4 : ℝ) ≠ 0),
    integral_pow]
  norm_num

lemma mo342_fubini {Y : Type*} [MeasureSpace Y] [SFinite (volume : Measure Y)]
    {S : Set (ℝ × Y)} {f : ℝ × Y → ℝ} (hS : MeasurableSet S) (hf : IntegrableOn f S) :
    (∫ p in S, f p) = ∫ a : ℝ, ∫ q in {q : Y | (a, q) ∈ S}, f (a, q) := by
  classical
  rw [← integral_indicator hS]
  have hi := (integrable_indicator_iff hS).2 hf
  rw [Measure.volume_eq_prod ℝ Y] at hi ⊢
  rw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [] with a
  have ha : MeasurableSet {q : Y | (a, q) ∈ S} :=
    hS.preimage (measurable_const.prodMk measurable_id)
  rw [← integral_indicator ha]
  congr 1

lemma mo342_restrict {S : Set ℝ} {f g : ℝ → ℝ} (hS : MeasurableSet S)
    (hin : ∀ a ∈ S, f a = g a) (hout : ∀ a ∉ S, f a = 0) :
    (∫ a, f a) = ∫ a in S, g a := by
  classical
  rw [← integral_indicator hS]
  congr 1
  funext a
  by_cases ha : a ∈ S
  · simpa only [indicator_of_mem ha] using hin a ha
  · simpa only [indicator_of_notMem ha] using hout a ha

lemma mo342_closed : IsClosed orderedRegion := by
  have h₀ : IsClosed {p : ℝ × ℝ × ℝ | 0 ≤ p.1} :=
    isClosed_le continuous_const continuous_fst
  have h₁ : IsClosed {p : ℝ × ℝ × ℝ | p.1 ≤ p.2.1} :=
    isClosed_le continuous_fst (continuous_fst.comp continuous_snd)
  have h₂ : IsClosed {p : ℝ × ℝ × ℝ | p.2.1 ≤ p.2.2} :=
    isClosed_le (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd)
  have h₃ : IsClosed {p : ℝ × ℝ × ℝ | p.2.2 ≤ 1 - p.2.2 - p.2.1 - p.1} :=
    isClosed_le (continuous_snd.comp continuous_snd)
      (by
        change Continuous (fun p : ℝ × ℝ × ℝ => 1 - p.2.2 - p.2.1 - p.1)
        fun_prop)
  exact h₀.inter (h₁.inter (h₂.inter h₃))

lemma mo342_box {a b c : ℝ} (h : (a, b, c) ∈ orderedRegion) :
    (a, b, c) ∈ Icc ((0, 0, 0) : ℝ × ℝ × ℝ) (1, 1, 1) := by
  change 0 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ c ≤ 1 - c - b - a at h
  obtain ⟨h0, h1, h2, h3⟩ := h
  change (0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c) ∧ (a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1)
  exact ⟨⟨h0, by linarith, by linarith⟩, by linarith, by linarith, by linarith⟩

lemma mo342_slice_int (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ (1 - a) / 3) :
    (∫ c in {c : ℝ | (a, b, c) ∈ orderedRegion},
      hsMeasure (1 - c - b - a) c b a) = mo342_inner (b - a) (1 - a - 3 * b) := by
  have hset : {c : ℝ | (a, b, c) ∈ orderedRegion} = Icc b ((1 - a - b) / 2) := by
    ext c
    change (0 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ c ≤ 1 - c - b - a) ↔
      b ≤ c ∧ c ≤ (1 - a - b) / 2
    simp only [ha, hab, true_and]
    exact ⟨fun ⟨h₁, h₂⟩ => ⟨h₁, by linarith⟩, fun ⟨h₁, h₂⟩ => ⟨h₁, by linarith⟩⟩
  rw [hset, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : b ≤ (1 - a - b) / 2)]
  let u := b - a
  let t := 1 - a - 3 * b
  let f : ℝ → ℝ := fun v =>
    ((t - 2 * v) * (t - v) * (t + u - v) * v * (u + v) * u) ^ 2
  have he : (fun c : ℝ => hsMeasure (1 - c - b - a) c b a) = fun c => f (c - b) := by
    funext c
    dsimp [f, u, t, hsMeasure]
    ring
  rw [he, intervalIntegral.integral_comp_sub_right f b, sub_self,
    show (1 - a - b) / 2 - b = t / 2 by dsimp [t]; ring]
  exact mo342_eval_inner u t

lemma mo342_middle (a : ℝ) (ha : a ∈ Icc (0 : ℝ) (1 / 4)) :
    (∫ q in {q : ℝ × ℝ | (a, q) ∈ orderedRegion},
      hsMeasure (1 - q.2 - q.1 - a) q.2 q.1 a) = (1 - 4 * a) ^ 14 / 151351200 := by
  have hc : IsClosed {q : ℝ × ℝ | (a, q) ∈ orderedRegion} :=
    mo342_closed.preimage (by fun_prop : Continuous (fun q : ℝ × ℝ => (a, q)))
  have hk : IsCompact {q : ℝ × ℝ | (a, q) ∈ orderedRegion} :=
    isCompact_Icc.of_isClosed_subset hc (by
      rintro ⟨b, c⟩ h
      exact (mo342_box h).1.2 |> fun h₁ => ⟨h₁, (mo342_box h).2.2⟩)
  have hi : IntegrableOn (fun q : ℝ × ℝ => hsMeasure (1 - q.2 - q.1 - a) q.2 q.1 a)
      {q : ℝ × ℝ | (a, q) ∈ orderedRegion} := by
    apply ContinuousOn.integrableOn_compact hk
    unfold hsMeasure
    fun_prop
  rw [mo342_fubini hc.measurableSet hi]
  have hne : a ≤ (1 - a) / 3 := by linarith [ha.2]
  calc
    _ = ∫ b in Icc a ((1 - a) / 3), mo342_inner (b - a) (1 - a - 3 * b) := by
      apply mo342_restrict measurableSet_Icc
      · intro b hb
        exact mo342_slice_int a b ha.1 hb.1 hb.2
      · intro b hb
        have h : {c : ℝ | (a, b, c) ∈ orderedRegion} = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro c hc
          apply hb
          change 0 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ c ≤ 1 - c - b - a at hc
          exact ⟨hc.2.1, by linarith [hc.2.2.1, hc.2.2.2]⟩
        change (∫ c in {c : ℝ | (a, b, c) ∈ orderedRegion},
          hsMeasure (1 - c - b - a) c b a) = 0
        rw [h, setIntegral_empty]
    _ = _ := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hne]
      let s := 1 - 4 * a
      let f : ℝ → ℝ := fun u => mo342_inner u (s - 3 * u)
      have he : (fun b : ℝ => mo342_inner (b - a) (1 - a - 3 * b)) =
          fun b => f (b - a) := by
        funext b
        dsimp only [f, s]
        congr 1
        ring
      rw [he, intervalIntegral.integral_comp_sub_right f a, sub_self,
        show (1 - a) / 3 - a = s / 3 by dsimp [s]; ring]
      exact mo342_eval_middle s

theorem OMA.solution : type_of% @OMA.S_mo_342446.main := by
  have hk : IsCompact orderedRegion :=
    isCompact_Icc.of_isClosed_subset mo342_closed (by rintro ⟨a, b, c⟩ h; exact mo342_box h)
  have hi : IntegrableOn (fun p : ℝ × ℝ × ℝ =>
      hsMeasure (1 - p.2.2 - p.2.1 - p.1) p.2.2 p.2.1 p.1) orderedRegion := by
    apply ContinuousOn.integrableOn_compact hk
    unfold hsMeasure
    fun_prop
  rw [mo342_fubini mo342_closed.measurableSet hi]
  calc
    _ = ∫ a in Icc (0 : ℝ) (1 / 4), (1 - 4 * a) ^ 14 / 151351200 := by
      apply mo342_restrict measurableSet_Icc
      · exact mo342_middle
      · intro a ha
        have h : {q : ℝ × ℝ | (a, q) ∈ orderedRegion} = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          rintro ⟨b, c⟩ hc
          apply ha
          change 0 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ c ≤ 1 - c - b - a at hc
          exact ⟨hc.1, by linarith [hc.2.1, hc.2.2.1, hc.2.2.2]⟩
        rw [h, setIntegral_empty]
    _ = _ := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      exact mo342_eval_outer
