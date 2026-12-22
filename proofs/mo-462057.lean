import OMAStatements.S_mo_462057

namespace OMA.S_mo_462057
open Filter MeasureTheory ProbabilityTheory
open scoped unitInterval NNReal
variable {n : ℕ}

lemma endpoint_x_bound (w : List Letter) :
    ∃ s : ℤ, ((endpoint w : Point n).x = s) ∧ |s| ≤ w.length := by
  induction w with
  | nil => exact ⟨0, by simp [endpoint], by simp⟩
  | cons l w ih =>
    obtain ⟨s, hs, hb⟩ := ih
    cases l with
    | x u =>
      refine ⟨(if u then 1 else -1) + s, ?_, ?_⟩
      · cases u <;> simp [endpoint, step, sign, hs]
      · cases u <;> simp <;> rw [abs_le] at * <;> constructor <;> omega
    | y v => exact ⟨s, by simp [endpoint, step, hs], by simp; omega⟩

lemma endpoint_rep_x (k : ℕ) (u : Bool) (w : List Letter) :
    (endpoint (List.replicate k (Letter.x u) ++ w) : Point n) =
      ⟨(k : ZMod n) * sign u + (endpoint w : Point n).x, (endpoint w : Point n).y,
        (k : ZMod n) * sign u * (endpoint w : Point n).y + (endpoint w : Point n).z⟩ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, endpoint, ih]
    simp only [step]; push_cast; congr 1 <;> ring

lemma endpoint_rep_y (k : ℕ) (u : Bool) (w : List Letter) :
    (endpoint (List.replicate k (Letter.y u) ++ w) : Point n) =
      ⟨(endpoint w : Point n).x, (k : ZMod n) * sign u + (endpoint w : Point n).y,
        (endpoint w : Point n).z⟩ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, endpoint, ih]
    simp only [step]; push_cast; congr 1; ring

lemma exists_word (a b c : ℕ) : ∃ w : List Letter,
    (endpoint w : Point n) = ⟨a, b, c⟩ ∧ w.length = a + b + 2 * c + 2 := by
  refine ⟨List.replicate b (Letter.y true) ++ (List.replicate a (Letter.x true) ++
    (List.replicate c (Letter.x false) ++ (List.replicate 1 (Letter.y false) ++
    (List.replicate c (Letter.x true) ++ (List.replicate 1 (Letter.y true) ++ []))))), ?_, ?_⟩
  · simp only [endpoint_rep_x, endpoint_rep_y, endpoint, sign]
    simp only [if_true, Bool.false_eq_true, if_false]
    congr 1 <;> push_cast <;> ring
  · simp; ring


lemma distance_le (a b c : ℕ) : distance (⟨a, b, c⟩ : Point n) ≤ a + b + 2 * c + 2 := by
  obtain ⟨w, hw, hl⟩ := exists_word (n := n) a b c
  exact Nat.sInf_le ⟨w, hw, hl⟩

lemma distance_ge (hn : 0 < n) (p : Point n) (v : ℕ) (hp : p.x = v) (hv1 : n ≤ 4 * v + 4)
    (hv2 : 4 * v ≤ 3 * n) : n ≤ 4 * distance p + 4 := by
  have : NeZero n := ⟨hn.ne'⟩
  have hne : {k | ∃ w : List Letter, endpoint w = p ∧ w.length = k}.Nonempty := by
    obtain ⟨w, hw, hl⟩ := exists_word (n := n) p.x.val p.y.val p.z.val
    refine ⟨_, w, ?_, rfl⟩
    rw [hw]; simp
  obtain ⟨w, hw, hl⟩ := Nat.sInf_mem hne
  obtain ⟨s, hs, hb⟩ := endpoint_x_bound (n := n) w
  rw [hw, hp] at hs
  have hs' : ((v : ℤ) : ZMod n) = ((s : ℤ) : ZMod n) := by simpa using hs
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hs'
  obtain ⟨t, ht⟩ := hs'
  unfold distance
  rw [← hl]
  by_contra hcon
  push Not at hcon
  rw [abs_le] at hb
  have : (w.length : ℤ) * 4 + 4 < n := by exact_mod_cast (by omega : w.length * 4 + 4 < n)
  rcases lt_trichotomy t 0 with h | h | h
  · have : (n : ℤ) * t ≤ -n := by nlinarith
    omega
  · subst h; omega
  · have : (n : ℤ) ≤ (n : ℤ) * t := by nlinarith
    omega

lemma residue_eq (u : ℝ) : residue n u = ((⌊(n : ℝ) * u⌋₊ : ℕ) : ZMod n) := rfl

lemma sd_nonneg (s : Cube) : 0 ≤ sampleDistance n s := by
  unfold sampleDistance; positivity

lemma sd_le_aux (hn : 0 < n) (s : Cube) :
    sampleDistance n s ≤ ((⌊(n : ℝ) * s.1⌋₊ : ℝ) + ⌊(n : ℝ) * s.2.1⌋₊ + 2 * ⌊(n : ℝ) * s.2.2⌋₊ + 2) / n := by
  unfold sampleDistance
  apply div_le_div_of_nonneg_right _ (by positivity)
  have := distance_le (n := n) ⌊(n : ℝ) * s.1⌋₊ ⌊(n : ℝ) * s.2.1⌋₊ ⌊(n : ℝ) * s.2.2⌋₊
  exact_mod_cast this

lemma floor_le' (u : I) : (⌊(n : ℝ) * u⌋₊ : ℝ) ≤ n * u :=
  Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) u.2.1)

lemma sd_le (hn : 2 ≤ n) (s : Cube) : sampleDistance n s ≤ 5 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  refine (sd_le_aux (by omega) s).trans ?_
  rw [div_le_iff₀ (by linarith)]
  have h1 := floor_le' (n := n) s.1
  have h2 := floor_le' (n := n) s.2.1
  have h3 := floor_le' (n := n) s.2.2
  have := s.1.2.2; have := s.2.1.2.2; have := s.2.2.2.2
  nlinarith

lemma sd_A (hn : 200 ≤ n) (s : Cube) (h1 : (s.1 : ℝ) < 1/100) (h2 : (s.2.1 : ℝ) < 1/100)
    (h3 : (s.2.2 : ℝ) < 1/100) : sampleDistance n s ≤ 1/20 := by
  have hn' : (200 : ℝ) ≤ n := by exact_mod_cast hn
  refine (sd_le_aux (by omega) s).trans ?_
  rw [div_le_iff₀ (by linarith)]
  have h1' := floor_le' (n := n) s.1
  have h2' := floor_le' (n := n) s.2.1
  have h3' := floor_le' (n := n) s.2.2
  nlinarith

lemma sd_B (hn : 20 ≤ n) (s : Cube) (h1 : 1/4 ≤ (s.1 : ℝ)) (h2 : (s.1 : ℝ) ≤ 3/4) :
    1/5 ≤ sampleDistance n s := by
  have hn' : (20 : ℝ) ≤ n := by exact_mod_cast hn
  set v := ⌊(n : ℝ) * s.1⌋₊ with hv
  have a1 : (v : ℝ) ≤ n * s.1 := floor_le' s.1
  have a2 : (n : ℝ) * s.1 < v + 1 := Nat.lt_floor_add_one _
  have b1 : n ≤ 4 * v + 4 := by
    have : (n : ℝ) ≤ 4 * v + 4 := by nlinarith
    exact_mod_cast this
  have b2 : 4 * v ≤ 3 * n := by
    have : (4 * v : ℝ) ≤ 3 * n := by nlinarith
    exact_mod_cast this
  have := distance_ge (n := n) (by omega) (⟨residue n s.1, residue n s.2.1, residue n s.2.2⟩ : Point n) v rfl b1 b2
  unfold sampleDistance
  rw [le_div_iff₀ (by linarith)]
  have : (n : ℝ) ≤ 4 * (distance (⟨residue n s.1, residue n s.2.1, residue n s.2.2⟩ : Point n) : ℝ) + 4 := by
    exact_mod_cast this
  linarith

lemma sd_measurable (n : ℕ) : Measurable (sampleDistance n) := by
  have hf : Measurable (fun s : Cube => (⌊(n : ℝ) * s.1⌋₊, ⌊(n : ℝ) * s.2.1⌋₊, ⌊(n : ℝ) * s.2.2⌋₊)) := by
    refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_) <;>
    · apply Measurable.nat_floor
      fun_prop
  have := (measurable_of_countable (fun t : ℕ × ℕ × ℕ =>
    (distance (⟨(t.1 : ZMod n), (t.2.1 : ZMod n), (t.2.2 : ZMod n)⟩ : Point n) : ℝ) / n)).comp hf
  exact this


lemma sd_integrable (hn : 2 ≤ n) : Integrable (sampleDistance n) (volume : Measure Cube) := by
  refine Integrable.of_bound (sd_measurable n).aestronglyMeasurable 5 (Eventually.of_forall ?_)
  intro s
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [sd_nonneg (n := n) s], sd_le hn s⟩

lemma mean_bounds (hn : 2 ≤ n) :
    0 ≤ ∫ x, sampleDistance n x ∧ ∫ x, sampleDistance n x ≤ 5 := by
  refine ⟨integral_nonneg (fun s => sd_nonneg s), ?_⟩
  have := integral_mono (sd_integrable hn) (integrable_const (5 : ℝ)) (fun s => sd_le hn s)
  simpa using this

noncomputable def a0 : I := ⟨1/100, by constructor <;> norm_num⟩
noncomputable def b0 : I := ⟨1/4, by constructor <;> norm_num⟩
noncomputable def c0 : I := ⟨3/4, by constructor <;> norm_num⟩

def SA : Set Cube := Set.Iio a0 ×ˢ Set.Iio a0 ×ˢ Set.Iio a0
def SB : Set Cube := Set.Icc b0 c0 ×ˢ Set.univ ×ˢ Set.univ

lemma SA_meas : MeasurableSet SA :=
  measurableSet_Iio.prod (measurableSet_Iio.prod measurableSet_Iio)
lemma SB_meas : MeasurableSet SB :=
  measurableSet_Icc.prod (MeasurableSet.univ.prod MeasurableSet.univ)

lemma SA_pos : 0 < (volume : Measure Cube).real SA := by
  unfold SA
  rw [Measure.volume_eq_prod, measureReal_prod_prod, Measure.volume_eq_prod, measureReal_prod_prod]
  simp only [Measure.real, unitInterval.volume_Iio, a0]
  norm_num

lemma SB_pos : 0 < (volume : Measure Cube).real SB := by
  unfold SB
  rw [Measure.volume_eq_prod, measureReal_prod_prod, Measure.volume_eq_prod, measureReal_prod_prod]
  simp only [Measure.real, unitInterval.volume_Icc, b0, c0]
  norm_num

lemma var_lower (hn : 200 ≤ n) :
    (3/40)^2 * min ((volume : Measure Cube).real SA) ((volume : Measure Cube).real SB)
      ≤ variance (sampleDistance n) volume := by
  rw [variance_eq_integral (sd_measurable n).aemeasurable]
  set m := ∫ x, sampleDistance n x with hm
  obtain ⟨hm0, hm5⟩ := mean_bounds (n := n) (by omega)
  have hint : Integrable (fun ω => (sampleDistance n ω - m) ^ 2) (volume : Measure Cube) := by
    refine Integrable.of_bound (((sd_measurable n).sub measurable_const).pow_const 2).aestronglyMeasurable
      25 (Eventually.of_forall ?_)
    intro s
    have := sd_nonneg (n := n) s
    have := sd_le (n := n) (by omega) s
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith
  have hnn : 0 ≤ᵐ[volume] (fun ω => (sampleDistance n ω - m) ^ 2) :=
    Eventually.of_forall (fun s => sq_nonneg _)
  rcases le_or_gt (1/8 : ℝ) m with h | h
  · have h1 := setIntegral_ge_of_const_le_real (c := (3/40)^2) SA_meas (measure_ne_top _ _)
      (fun s hs => by
        obtain ⟨ha, hb, hc⟩ := hs
        have := sd_A (n := n) hn s ha hb hc
        have := sd_nonneg (n := n) s
        nlinarith) hint.integrableOn
    have h2 := setIntegral_le_integral (s := SA) hint hnn
    have h3 := min_le_left ((volume : Measure Cube).real SA) ((volume : Measure Cube).real SB)
    nlinarith
  · have h1 := setIntegral_ge_of_const_le_real (c := (3/40)^2) SB_meas (measure_ne_top _ _)
      (fun s hs => by
        obtain ⟨⟨ha, hb⟩, _⟩ := hs
        have := sd_B (n := n) (by omega) s ha hb
        nlinarith) hint.integrableOn
    have h2 := setIntegral_le_integral (s := SB) hint hnn
    have h3 := min_le_right ((volume : Measure Cube).real SA) ((volume : Measure Cube).real SB)
    nlinarith

lemma std_bound (δ : ℝ) (hδ : 0 < δ) (hn : 200 ≤ n) (hv : δ ≤ variance (sampleDistance n) volume)
    (s : Cube) : |standardized n s| ≤ 5 / Real.sqrt δ := by
  unfold standardized
  obtain ⟨hm0, hm5⟩ := mean_bounds (n := n) (by omega)
  have := sd_nonneg (n := n) s
  have := sd_le (n := n) (by omega) s
  have hsd : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  have hsv : Real.sqrt δ ≤ Real.sqrt (variance (sampleDistance n) volume) := Real.sqrt_le_sqrt hv
  rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  have : |sampleDistance n s - ∫ x, sampleDistance n x| ≤ 5 := by
    rw [abs_le]; constructor <;> linarith
  calc |sampleDistance n s - ∫ x, sampleDistance n x| / Real.sqrt (variance (sampleDistance n) volume)
      ≤ 5 / Real.sqrt (variance (sampleDistance n) volume) := by gcongr
    _ ≤ 5 / Real.sqrt δ := by gcongr

theorem not_main : ¬ (TendstoInDistribution standardized atTop (fun x : ℝ => x)
    (fun _ => (volume : Measure Cube)) (gaussianReal 0 1)) := by
  intro h
  have hδ : 0 < (3/40 : ℝ)^2 * min ((volume : Measure Cube).real SA) ((volume : Measure Cube).real SB) :=
    mul_pos (by norm_num) (lt_min SA_pos SB_pos)
  set δ := (3/40 : ℝ)^2 * min ((volume : Measure Cube).real SA) ((volume : Measure Cube).real SB)
  have key : ∀ n, 200 ≤ n → ∀ s, |standardized n s| ≤ 5 / Real.sqrt δ :=
    fun n hn s => std_bound δ hδ hn (var_lower hn) s
  set C := 5 / Real.sqrt δ
  have hU : IsOpen {x : ℝ | C < |x|} := isOpen_lt continuous_const continuous_abs
  have hlim := MeasureTheory.ProbabilityMeasure.le_liminf_measure_open_of_tendsto h.tendsto hU
  have hzero : ∀ n, 200 ≤ n →
      (MeasureTheory.Measure.map (standardized n) volume) {x : ℝ | C < |x|} = 0 := by
    intro n hn
    rw [Measure.map_apply_of_aemeasurable (h.forall_aemeasurable n) hU.measurableSet]
    have : standardized n ⁻¹' {x : ℝ | C < |x|} = ∅ := by
      ext s
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact key n hn s
    rw [this, measure_empty]
  have hli : Filter.liminf (fun n => (MeasureTheory.Measure.map (standardized n) volume) {x : ℝ | C < |x|}) atTop = 0 := by
    rw [Filter.liminf_congr (v := fun _ => (0 : ENNReal))]
    · exact liminf_const 0
    · exact eventually_atTop.mpr ⟨200, hzero⟩
  simp only [MeasureTheory.ProbabilityMeasure.coe_mk] at hlim
  rw [hli, Measure.map_id'] at hlim
  have hg : (gaussianReal 0 1) {x : ℝ | C < |x|} = 0 := le_antisymm hlim zero_le
  have hv : (volume : Measure ℝ) {x : ℝ | C < |x|} = 0 :=
    gaussianReal_absolutelyContinuous' 0 one_ne_zero hg
  have hsub : Set.Ioi C ⊆ {x : ℝ | C < |x|} := fun x hx => lt_of_lt_of_le hx (le_abs_self x)
  have := measure_mono_null hsub hv
  simp at this

end OMA.S_mo_462057


theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_462057.main) := OMA.S_mo_462057.not_main
