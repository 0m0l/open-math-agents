import OMAReductions.R_mo_359854_R1

/-!
# All translates of a positive kernel detect local integrability

Source: https://mathoverflow.net/questions/359854 (nickkatz2018).
Statement contributed by @StanislavHronek94; reduction by @bigdegenenergy.
This proves H3 at just one scale and does not use integrability or normalization of K.

Choose a set E of measure greater than 1/2 in [0,1] where the absolute
convolution is bounded. On any bounded interval J, strict positivity makes
the measure of {K < d} in J less than 1/4 for some d > 0. For t in the
interval of interest, translation invariance gives a uniform lower bound
d/4 for the integral of K(x-t) over E. Tonelli now bounds the integral of
the absolute value of f on that interval.
-/
open MeasureTheory Filter Set
open scoped ENNReal Topology

private theorem local_integrable (K f : ℝ → ℝ) (hK : Measurable K)
    (hpos : ∀ x, 0 < K x) (hf : Measurable f)
    (hc : ∀ x, Integrable (fun t => K (x - t) * f t)) (r : ℕ) :
    IntegrableOn f (Icc (-(r : ℝ)) (r : ℝ)) := by
  let U := fun x : ℝ => ∫⁻ t : ℝ, ‖K (x-t)‖ₑ * ‖f t‖ₑ
  have hUm : Measurable U := by
    apply Measurable.lintegral_prod_right'
      (f := fun p : ℝ × ℝ => ‖K (p.1-p.2)‖ₑ * ‖f p.2‖ₑ)
    fun_prop
  have hu (x : ℝ) : U x < ∞ := by
    simpa only [U, enorm_mul] using (hasFiniteIntegral_iff_enorm.mp (hc x).hasFiniteIntegral)
  let E := fun n : ℕ => Icc (0 : ℝ) 1 ∩ {x | U x ≤ (n : ℝ≥0∞)}
  have heM (n : ℕ) : MeasurableSet (E n) :=
    measurableSet_Icc.inter (measurableSet_le hUm measurable_const)
  have heInc : Monotone E := fun i j hij x hx => ⟨hx.1,le_trans hx.2 (Nat.cast_le.mpr hij : (i : ℝ≥0∞) ≤ (j : ℝ≥0∞))⟩
  have heU : (⋃ n, E n) = Icc 0 1 := by
    ext x
    constructor
    · intro hx; exact (mem_iUnion.mp hx).elim fun n hn => hn.1
    · intro hx
      obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt (hu x).ne
      exact mem_iUnion.mpr ⟨n,hx,hn.le⟩
  have hevol : volume (⋃ n, E n) = 1 := by rw [heU, Real.volume_Icc]; norm_num
  obtain ⟨B,hB⟩ : ∃ n, (1/2 : ℝ≥0∞) < volume (E n) := by
    by_contra! hh
    have hle := iSup_le hh
    rw [← heInc.measure_iUnion, hevol] at hle
    norm_num at hle
  let I := Icc (-(r : ℝ)) (r : ℝ)
  let J := Icc (-(r : ℝ)) (1+(r : ℝ))
  let d := fun n : ℕ => 1 / ((n : ℝ) + 1)
  let D := fun n : ℕ => J ∩ {x | K x < d n}
  have hdM (n : ℕ) : MeasurableSet (D n) :=
    measurableSet_Icc.inter (measurableSet_lt hK measurable_const)
  have hdDec : Antitone D := by
    intro i j hij x hx
    have hijK : K x < d j := hx.2
    refine ⟨hx.1, show K x < d i from hijK.trans_le ?_⟩
    dsimp [d]
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.add_le_add_right hij 1
  have hdI : (⋂ n, D n) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (hpos x)
    exact ((mem_iInter.mp hx n).2).not_ge hn.le
  have hdFin : volume (D 0) < ∞ := by
    apply lt_of_le_of_lt (measure_mono (inter_subset_left : D 0 ⊆ J))
    rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  have hdLim := tendsto_measure_iInter_atTop (fun n => (hdM n).nullMeasurableSet)
    hdDec ⟨0,hdFin.ne⟩
  rw [hdI,measure_empty] at hdLim
  obtain ⟨m,hm⟩ := (hdLim.eventually_lt_const (show (0 : ℝ≥0∞) < 1/4 by norm_num)).exists
  change volume (D m) < 1/4 at hm
  let e := ENNReal.ofReal (d m)
  have he : 0 < e := ENNReal.ofReal_pos.mpr (by dsimp [d]; positivity)
  have lower (t : ℝ) (ht : t ∈ I) :
      e * (1/4) ≤ ∫⁻ x in E B, ‖K (x-t)‖ₑ := by
    let G := E B ∩ {x : ℝ | d m ≤ K (x-t)}
    have hgM : MeasurableSet G := (heM B).inter
      (measurableSet_le measurable_const (hK.comp (measurable_id.sub measurable_const)))
    have hsub : E B ⊆ G ∪ (fun x : ℝ => x-t) ⁻¹' (D m) := by
      intro x hx
      by_cases ha : d m ≤ K (x-t)
      · exact Or.inl ⟨hx,ha⟩
      · refine Or.inr ⟨⟨?_,?_⟩,lt_of_not_ge ha⟩
        · linarith [hx.1.1, ht.2]
        · linarith [hx.1.2, ht.1]
    have htr : volume ((fun x : ℝ => x-t) ⁻¹' (D m)) = volume (D m) := by
      simpa only [sub_eq_add_neg] using measure_preimage_add_right volume (-t) (D m)
    have hun : volume (E B) ≤ volume G + volume ((fun x : ℝ => x-t) ⁻¹' (D m)) := (measure_mono hsub).trans (measure_union_le _ _)
    rw [htr] at hun
    have hG : (1/4 : ℝ≥0∞) ≤ volume G := by
      by_contra! h
      have hh := (hB.trans_le hun).trans_le (add_le_add h.le hm.le)
      have hq : (1 / 4 : ℝ≥0∞) ≠ ∞ := by simp
      have hr := (ENNReal.toReal_lt_toReal hh.ne_top (ENNReal.add_ne_top.mpr ⟨hq,hq⟩)).mpr hh
      rw [ENNReal.toReal_add hq hq] at hr
      norm_num at hr
    calc
      e * (1/4) ≤ e * volume G := by gcongr
      _ = ∫⁻ _ in G, e := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ x in G, ‖K (x-t)‖ₑ := by
        apply setLIntegral_mono' hgM
        intro x hx
        rw [Real.enorm_eq_ofReal_abs, abs_of_pos (hpos _)]
        exact ENNReal.ofReal_le_ofReal hx.2
      _ ≤ _ := lintegral_mono_set inter_subset_left
  let W := fun t x : ℝ => ‖K (x-t)‖ₑ * ‖f t‖ₑ
  have hW : Measurable (Function.uncurry W) := by
    change Measurable (fun p : ℝ × ℝ => ‖K (p.2-p.1)‖ₑ * ‖f p.1‖ₑ)
    fun_prop
  have upper : (∫⁻ t, ∫⁻ x in E B, W t x) ≤ (B : ℝ≥0∞) * volume (E B) := by
    rw [lintegral_lintegral_swap hW.aemeasurable, ← setLIntegral_const]
    exact setLIntegral_mono' (heM B) (fun x hx => hx.2)
  have hEb : volume (E B) < ∞ := by
    apply lt_of_le_of_lt (measure_mono (inter_subset_left : E B ⊆ Icc 0 1))
    rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  have hfinite : (e*(1/4)) * (∫⁻ t in I, ‖f t‖ₑ) < ∞ := by
    calc
      _ = ∫⁻ t in I, (e*(1/4)) * ‖f t‖ₑ := (lintegral_const_mul _ hf.enorm).symm
      _ ≤ ∫⁻ t in I, ∫⁻ x in E B, W t x := by
        apply setLIntegral_mono' measurableSet_Icc
        intro t ht
        dsimp only [W]
        rw [lintegral_mul_const' _ _ (enorm_ne_top)]
        gcongr
        exact lower t ht
      _ ≤ ∫⁻ t, ∫⁻ x in E B, W t x := setLIntegral_le_lintegral _ _
      _ < ∞ := upper.trans_lt (ENNReal.mul_lt_top (by simp) hEb)
  refine ⟨hf.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr ?_⟩
  change (∫⁻ t in I, ‖f t‖ₑ) < ∞
  by_contra! hh
  rw [top_le_iff.mp hh, ENNReal.mul_top (mul_ne_zero he.ne' (by norm_num))] at hfinite
  exact hfinite.false

theorem OMA.solution : OMA.R_mo_359854_R1.H3 :=
  fun K f hK hpos _ hf hc r => local_integrable K f hK hpos hf hc r
