import OMAStatements.S_mo_310646

open OMA.S_mo_310646
open MeasureTheory Set

namespace OMA.P_mo_310646

lemma angleFrom_nonneg (o : ℂ) (β : ℝ) (z : ℂ) : 0 ≤ angleFrom o β z := by
  unfold angleFrom
  dsimp only
  split_ifs with h
  · exact h
  · have := Complex.neg_pi_lt_arg ((z-o) * Complex.exp (-((β : ℂ) * Complex.I)))
    linarith

lemma angleFrom_lt (o : ℂ) (β : ℝ) (z : ℂ) : angleFrom o β z < 2 * Real.pi := by
  unfold angleFrom
  dsimp only
  split_ifs with h
  · have := Complex.arg_le_pi ((z-o) * Complex.exp (-((β : ℂ) * Complex.I)))
    linarith [Real.pi_pos]
  · push_neg at h
    linarith

lemma angleFrom_meas (o : ℂ) (β : ℝ) : Measurable (angleFrom o β) := by
  set g : ℂ → ℝ := fun z => Complex.arg ((z-o) * Complex.exp (-((β : ℂ) * Complex.I))) with hg
  have hgm : Measurable g :=
    Complex.measurable_arg.comp ((by fun_prop : Continuous
      (fun z : ℂ => (z-o) * Complex.exp (-((β : ℂ) * Complex.I)))).measurable)
  have : angleFrom o β = fun z => if 0 ≤ g z then g z else g z + 2 * Real.pi := rfl
  rw [this]
  exact Measurable.ite (measurableSet_le measurable_const hgm) hgm (hgm.add_const _)

lemma W_eq (K : Set ℂ) (hK : IsCompact K) (o : ℂ) (β a b : ℝ) (hab : a ≤ b) :
    sectorArea K o β a b = swept K o β b - swept K o β a := by
  have hm := angleFrom_meas o β
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hfin : ∀ s ⊆ K, volume s ≠ ⊤ := fun s hs =>
    ((measure_mono hs).trans_lt hK.measure_lt_top).ne
  have hU : K ∩ angleFrom o β ⁻¹' Iio b =
      (K ∩ angleFrom o β ⁻¹' Iio a) ∪ (K ∩ angleFrom o β ⁻¹' Ico a b) := by
    ext z
    simp only [mem_inter_iff, mem_union, mem_preimage, mem_Iio, mem_Ico]
    constructor
    · rintro ⟨hz, h⟩
      by_cases h' : angleFrom o β z < a
      · exact Or.inl ⟨hz, h'⟩
      · exact Or.inr ⟨hz, not_lt.mp h', h⟩
    · rintro (⟨hz, h⟩ | ⟨hz, _, h2⟩)
      · exact ⟨hz, lt_of_lt_of_le h hab⟩
      · exact ⟨hz, h2⟩
  have hd : Disjoint (K ∩ angleFrom o β ⁻¹' Iio a) (K ∩ angleFrom o β ⁻¹' Ico a b) := by
    rw [Set.disjoint_left]
    rintro z ⟨_, h1⟩ ⟨_, h2, _⟩
    simp only [mem_preimage, mem_Iio] at h1 h2
    linarith
  unfold sectorArea swept
  rw [hU, measureReal_union hd (hKm.inter (hm measurableSet_Ico))
    (hfin _ inter_subset_left) (hfin _ inter_subset_left)]
  ring

lemma F_zero (K : Set ℂ) (o : ℂ) (β : ℝ) : swept K o β 0 = 0 := by
  unfold swept
  have : K ∩ angleFrom o β ⁻¹' Iio 0 = ∅ := by
    ext z
    simp only [mem_inter_iff, mem_preimage, mem_Iio, mem_empty_iff_false, iff_false, not_and,
      not_lt]
    intro _
    exact angleFrom_nonneg o β z
  rw [this]
  simp

lemma F_two_pi (K : Set ℂ) (o : ℂ) (β : ℝ) : swept K o β (2 * Real.pi) = volume.real K := by
  unfold swept
  have : K ∩ angleFrom o β ⁻¹' Iio (2 * Real.pi) = K := by
    ext z
    simp only [mem_inter_iff, mem_preimage, mem_Iio, and_iff_left_iff_imp]
    intro _
    exact angleFrom_lt o β z
  rw [this]

lemma A_pos (K : Set ℂ) (hK : IsCompact K) (o : ℂ) (ho : o ∈ interior K) :
    0 < volume.real K := by
  have h : 0 < volume K := Measure.measure_pos_of_nonempty_interior _ ⟨o, ho⟩
  exact ENNReal.toReal_pos h.ne' hK.measure_lt_top.ne

lemma W_pos (K : Set ℂ) (hK : IsCompact K) (o : ℂ) (ho : o ∈ interior K) (β a b : ℝ)
    (h0 : 0 ≤ a) (hab : a < b) (hb : b ≤ Real.pi) : 0 < sectorArea K o β a b := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ho)
  set w : ℂ → ℂ := fun z => (z - o) * Complex.exp (-((β : ℂ) * Complex.I)) with hw
  have hwc : Continuous w := by fun_prop
  set U := Metric.ball o ε ∩ ({z | 0 < (w z).im} ∩ (fun z => Complex.arg (w z)) ⁻¹' Ioo a b)
    with hUdef
  have hopen : IsOpen U := by
    refine Metric.isOpen_ball.inter (ContinuousOn.isOpen_inter_preimage ?_ ?_ isOpen_Ioo)
    · intro z hz
      exact ((Complex.continuousAt_arg (Complex.mem_slitPlane_iff.mpr (Or.inr
        (ne_of_gt hz)))).comp hwc.continuousAt).continuousWithinAt
    · exact isOpen_lt continuous_const (Complex.continuous_im.comp hwc)
  have hsub : U ⊆ K ∩ angleFrom o β ⁻¹' Ico a b := by
    rintro z ⟨hzb, _, hz⟩
    refine ⟨hball hzb, ?_⟩
    simp only [mem_preimage, mem_Ioo] at hz
    have hnn : 0 ≤ Complex.arg (w z) := by linarith
    have : angleFrom o β z = Complex.arg (w z) := by
      unfold angleFrom
      dsimp only
      rw [if_pos hnn]
    simp only [mem_preimage, mem_Ico, this]
    exact ⟨hz.1.le, hz.2⟩
  set θ := (a + b) / 2 with hθ
  have hθ0 : 0 < θ := by rw [hθ]; linarith
  have hθπ : θ < Real.pi := by rw [hθ]; linarith
  set w0 : ℂ := ((ε / 2 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) with hw0
  set z0 : ℂ := o + w0 * Complex.exp ((β : ℂ) * Complex.I) with hz0
  have hwz0 : w z0 = w0 := by
    simp only [hw, hz0, add_sub_cancel_left, mul_assoc]
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  have harg : Complex.arg w0 = θ := by
    rw [hw0, Complex.arg_real_mul _ (by linarith), Complex.exp_mul_I,
      Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], hθπ.le⟩]
  have him : 0 < w0.im := by
    rw [hw0, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    exact mul_pos (by linarith) (Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ)
  have hz0U : z0 ∈ U := by
    refine ⟨?_, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, hz0, add_sub_cancel_left, norm_mul,
        Complex.norm_exp_ofReal_mul_I, mul_one, hw0, norm_mul, Complex.norm_exp_ofReal_mul_I,
        mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    · show 0 < (w z0).im
      rw [hwz0]; exact him
    · show Complex.arg (w z0) ∈ Ioo a b
      rw [hwz0, harg, hθ]
      constructor <;> linarith
  have hpos : 0 < volume (K ∩ angleFrom o β ⁻¹' Ico a b) :=
    lt_of_lt_of_le (hopen.measure_pos volume ⟨z0, hz0U⟩) (measure_mono hsub)
  have hfin : volume (K ∩ angleFrom o β ⁻¹' Ico a b) ≠ ⊤ :=
    ((measure_mono inter_subset_left).trans_lt hK.measure_lt_top).ne
  exact ENNReal.toReal_pos hpos.ne' hfin

end OMA.P_mo_310646

open OMA.P_mo_310646 in
theorem OMA.solution : type_of% @OMA.S_mo_310646.main := by
  intro K hK _ o ho β
  dsimp only
  simp only [Eight]
  have hW := fun a b hab => W_eq K hK o β a b hab
  have hF0 := F_zero K o β
  have hF2 := F_two_pi K o β
  have hA := A_pos K hK o ho
  have hmono : ∀ a b, a ≤ b → swept K o β a ≤ swept K o β b := fun a b hab => by
    have h1 := hW a b hab
    have h2 : 0 ≤ sectorArea K o β a b := measureReal_nonneg
    linarith
  have hstrict : ∀ a b, 0 ≤ a → a < b → b ≤ Real.pi → swept K o β a < swept K o β b :=
    fun a b h0 hab hb => by
      have h1 := hW a b hab.le
      have h2 := W_pos K hK o ho β a b h0 hab hb
      linarith
  set F := swept K o β with hFdef
  set A := volume.real K with hAdef
  have hpi := Real.pi_pos
  have hF2' : F (Real.pi + Real.pi) = A := by rw [← two_mul]; exact hF2
  have hcut : ∀ t ∈ Icc 0 Real.pi, cutAtArea F (F t) = t := by
    intro t ht
    unfold cutAtArea
    have : {s : ℝ | s ∈ Icc 0 Real.pi ∧ F s = F t} = {t} := by
      ext s
      simp only [Set.mem_ofPred_eq, mem_singleton_iff]
      constructor
      · rintro ⟨hs, hst⟩
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · have := hstrict s t hs.1 h ht.2; linarith
        · have := hstrict t s ht.1 h hs.2; linarith
      · rintro rfl; exact ⟨ht, rfl⟩
    rw [this, csInf_singleton]
  have key : ∀ t ∈ Ioo 0 Real.pi, ∀ v, F t = v → F (Real.pi + t) = v + 4 * (A / 8) →
      (cutAtArea F v ∈ Ioo 0 Real.pi ∧ F (cutAtArea F v) = v ∧
        sectorArea K o β (cutAtArea F v) (Real.pi + cutAtArea F v) = 4 * (A / 8)) := by
    intro t ht v hv hv'
    have e : cutAtArea F v = t := by rw [← hv]; exact hcut t (Ioo_subset_Icc_self ht)
    rw [e, hW t (Real.pi + t) (by linarith [ht.1])]
    exact ⟨ht, hv, by linarith⟩
  have fromEight : (∃ u : Fin 5 → ℝ, u 0 = 0 ∧ u 4 = Real.pi ∧ StrictMono u ∧ ∀ i : Fin 4,
      sectorArea K o β (u i.castSucc) (u i.succ) = A / 8 ∧
      sectorArea K o β (Real.pi + u i.castSucc) (Real.pi + u i.succ) = A / 8) →
      ∃ u1 u2 u3 : ℝ, 0 < u1 ∧ u1 < u2 ∧ u2 < u3 ∧ u3 < Real.pi ∧ F u1 = A / 8 ∧
        F u2 = 2 * (A / 8) ∧ F u3 = 3 * (A / 8) ∧ F Real.pi = 4 * (A / 8) ∧
        F (Real.pi + u1) = 5 * (A / 8) ∧ F (Real.pi + u2) = 6 * (A / 8) ∧
        F (Real.pi + u3) = 7 * (A / 8) := by
    rintro ⟨u, hu0, hu4, hmu, hu⟩
    have h01 : u 0 < u 1 := hmu (by decide)
    have h12 : u 1 < u 2 := hmu (by decide)
    have h23 : u 2 < u 3 := hmu (by decide)
    have h34 : u 3 < u 4 := hmu (by decide)
    obtain ⟨a0, b0⟩ : sectorArea K o β (u 0) (u 1) = A / 8 ∧
      sectorArea K o β (Real.pi + u 0) (Real.pi + u 1) = A / 8 := hu 0
    obtain ⟨a1, b1⟩ : sectorArea K o β (u 1) (u 2) = A / 8 ∧
      sectorArea K o β (Real.pi + u 1) (Real.pi + u 2) = A / 8 := hu 1
    obtain ⟨a2, b2⟩ : sectorArea K o β (u 2) (u 3) = A / 8 ∧
      sectorArea K o β (Real.pi + u 2) (Real.pi + u 3) = A / 8 := hu 2
    obtain ⟨a3, b3⟩ : sectorArea K o β (u 3) (u 4) = A / 8 ∧
      sectorArea K o β (Real.pi + u 3) (Real.pi + u 4) = A / 8 := hu 3
    have e0 := hW _ _ h01.le
    have e1 := hW _ _ h12.le
    have e2 := hW _ _ h23.le
    have e3 := hW _ _ h34.le
    have f0 := hW (Real.pi + u 0) (Real.pi + u 1) (by linarith)
    have f1 := hW (Real.pi + u 1) (Real.pi + u 2) (by linarith)
    have f2 := hW (Real.pi + u 2) (Real.pi + u 3) (by linarith)
    have f3 := hW (Real.pi + u 3) (Real.pi + u 4) (by linarith)
    have g0 : F (u 0) = 0 := by rw [hu0, hF0]
    have g4 : F (u 4) = F Real.pi := by rw [hu4]
    have g0' : F (Real.pi + u 0) = F Real.pi := by rw [hu0, add_zero]
    have g4' : F (Real.pi + u 4) = A := by rw [hu4, hF2']
    refine ⟨u 1, u 2, u 3, by linarith, h12, h23, by linarith, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      linarith
  refine ⟨⟨fun hE => ?_, fun ⟨hπ, hv⟩ => ?_⟩, fun hE t ht => ?_⟩
  · obtain ⟨u1, u2, u3, h1, h12, h23, h3, f1, f2, f3, fπ, g1, g2, g3⟩ := fromEight hE
    refine ⟨fπ, ?_⟩
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact key u1 ⟨h1, by linarith⟩ _ f1 (by linarith)
    · exact key u2 ⟨by linarith, by linarith⟩ _ f2 (by linarith)
    · exact key u3 ⟨by linarith, h3⟩ _ f3 (by linarith)
  · have k1 := hv (A / 8) (by simp)
    have k2 := hv (2 * (A / 8)) (by simp)
    have k3 := hv (3 * (A / 8)) (by simp)
    obtain ⟨⟨p1, q1⟩, r1, s1⟩ := k1
    obtain ⟨⟨p2, q2⟩, r2, s2⟩ := k2
    obtain ⟨⟨p3, q3⟩, r3, s3⟩ := k3
    set t1 := cutAtArea F (A / 8)
    set t2 := cutAtArea F (2 * (A / 8))
    set t3 := cutAtArea F (3 * (A / 8))
    have l12 : t1 < t2 := by
      by_contra h
      have := hmono t2 t1 (not_lt.mp h)
      linarith
    have l23 : t2 < t3 := by
      by_contra h
      have := hmono t3 t2 (not_lt.mp h)
      linarith
    have s1' := hW t1 (Real.pi + t1) (by linarith)
    have s2' := hW t2 (Real.pi + t2) (by linarith)
    have s3' := hW t3 (Real.pi + t3) (by linarith)
    refine ⟨![0, t1, t2, t3, Real.pi], rfl, rfl, ?_, ?_⟩
    · rw [Fin.strictMono_iff_lt_succ]
      intro i
      fin_cases i <;> simp <;> linarith
    · intro i
      fin_cases i <;> simp <;> refine ⟨?_, ?_⟩ <;> rw [hW] <;> linarith
  · obtain ⟨u1, u2, u3, h1, h12, h23, h3, f1, f2, f3, fπ, g1, g2, g3⟩ := fromEight hE
    rw [hW t (Real.pi + t) (by linarith [ht.1])]
    have m := hmono
    rcases le_total t u1 with c1 | c1
    · have := m 0 t ht.1; have := m t u1 c1
      have := m Real.pi (Real.pi + t) (by linarith [ht.1])
      have := m (Real.pi + t) (Real.pi + u1) (by linarith)
      constructor <;> linarith
    rcases le_total t u2 with c2 | c2
    · have := m u1 t c1; have := m t u2 c2
      have := m (Real.pi + u1) (Real.pi + t) (by linarith)
      have := m (Real.pi + t) (Real.pi + u2) (by linarith)
      constructor <;> linarith
    rcases le_total t u3 with c3 | c3
    · have := m u2 t c2; have := m t u3 c3
      have := m (Real.pi + u2) (Real.pi + t) (by linarith)
      have := m (Real.pi + t) (Real.pi + u3) (by linarith)
      constructor <;> linarith
    · have := m u3 t c3; have := m t Real.pi ht.2
      have := m (Real.pi + u3) (Real.pi + t) (by linarith)
      have := m (Real.pi + t) (Real.pi + Real.pi) (by linarith [ht.2])
      constructor <;> linarith
