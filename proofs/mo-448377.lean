import OMAStatements.S_mo_448377

open OMA.S_mo_448377 MeasureTheory

namespace OMA.P448377

abbrev E2 := EuclideanSpace ℝ (Fin 2)

def Mset : Set E2 := {!₂[(-1 : ℝ), 0], !₂[(1 : ℝ), 0], !₂[(0 : ℝ), 1 / 2]}

lemma Mset_nonempty : Mset.Nonempty := ⟨!₂[(-1 : ℝ), 0], Or.inl rfl⟩

lemma mem_tube_iff {r : ℝ} {x : E2} : x ∈ tube Mset r ↔ ∃ p ∈ Mset, dist x p < r := by
  unfold tube
  exact Metric.infDist_lt_iff Mset_nonempty

def crd (x : E2) : ℝ × ℝ := (x 0, x 1)

lemma crd_mp : MeasurePreserving crd volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

def Tset (r : ℝ) : Set (ℝ × ℝ) :=
  {z | (z.1 + 1) ^ 2 + z.2 ^ 2 < r ^ 2 ∨ (z.1 - 1) ^ 2 + z.2 ^ 2 < r ^ 2 ∨
    z.1 ^ 2 + (z.2 - 1 / 2) ^ 2 < r ^ 2}

lemma tube_eq {r : ℝ} (hr : 0 < r) : tube Mset r = crd ⁻¹' Tset r := by
  ext x
  rw [mem_tube_iff]
  constructor
  · rintro ⟨p, hp, hd⟩
    rcases hp with rfl | rfl | rfl <;>
    · simp only [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sqrt_lt' hr, Real.dist_eq,
        sq_abs] at hd
      change _ ∨ _ ∨ _
      simp at hd ⊢
      first | exact Or.inl hd | exact Or.inr (Or.inl hd) | exact Or.inr (Or.inr hd)
  · intro hx
    change _ ∨ _ ∨ _ at hx
    rcases hx with h | h | h
    · refine ⟨!₂[(-1 : ℝ), 0], Or.inl rfl, ?_⟩
      simp only [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sqrt_lt' hr, Real.dist_eq, sq_abs]
      simpa [crd] using h
    · refine ⟨!₂[(1 : ℝ), 0], Or.inr (Or.inl rfl), ?_⟩
      simp only [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sqrt_lt' hr, Real.dist_eq, sq_abs]
      simpa [crd] using h
    · refine ⟨!₂[(0 : ℝ), 1 / 2], Or.inr (Or.inr rfl), ?_⟩
      simp only [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sqrt_lt' hr, Real.dist_eq, sq_abs]
      simpa [crd] using h

lemma Tset_open (r : ℝ) : IsOpen (Tset r) := by
  have h1 : IsOpen {z : ℝ × ℝ | (z.1 + 1) ^ 2 + z.2 ^ 2 < r ^ 2} :=
    isOpen_lt (by fun_prop) continuous_const
  have h2 : IsOpen {z : ℝ × ℝ | (z.1 - 1) ^ 2 + z.2 ^ 2 < r ^ 2} :=
    isOpen_lt (by fun_prop) continuous_const
  have h3 : IsOpen {z : ℝ × ℝ | z.1 ^ 2 + (z.2 - 1 / 2) ^ 2 < r ^ 2} :=
    isOpen_lt (by fun_prop) continuous_const
  exact h1.union (h2.union h3)

lemma vol_tube {r : ℝ} (hr : 0 < r) : volume (tube Mset r) = volume (Tset r) := by
  rw [tube_eq hr]
  exact crd_mp.measure_preimage (Tset_open r).measurableSet.nullMeasurableSet


noncomputable def sP (r x : ℝ) : ℝ := Real.sqrt (r ^ 2 - (x - 1) ^ 2)
noncomputable def sT (r x : ℝ) : ℝ := Real.sqrt (r ^ 2 - x ^ 2)

lemma sP_cont (r : ℝ) : Continuous (sP r) := by unfold sP; fun_prop
lemma sT_cont (r : ℝ) : Continuous (sT r) := by unfold sT; fun_prop
lemma sP_nonneg (r x : ℝ) : 0 ≤ sP r x := Real.sqrt_nonneg _
lemma sT_nonneg (r x : ℝ) : 0 ≤ sT r x := Real.sqrt_nonneg _

def Hp : Set (ℝ × ℝ) := {z | 0 < z.1}
def Dp (r : ℝ) : Set (ℝ × ℝ) := {z | (z.1 - 1) ^ 2 + z.2 ^ 2 < r ^ 2}
def Dt (r : ℝ) : Set (ℝ × ℝ) := {z | z.1 ^ 2 + (z.2 - 1 / 2) ^ 2 < r ^ 2}

lemma ioo_sqrt_iff (y a : ℝ) : y ∈ Set.Ioo (-Real.sqrt a) (Real.sqrt a) ↔ y ^ 2 < a := by
  rw [Set.mem_Ioo, ← abs_lt, Real.lt_sqrt (abs_nonneg y), sq_abs]

lemma ioo_sqrt_iff' (y a : ℝ) : y ∈ Set.Ioo (1 / 2 - Real.sqrt a) (1 / 2 + Real.sqrt a) ↔
    (y - 1 / 2) ^ 2 < a := by
  rw [← ioo_sqrt_iff, Set.mem_Ioo, Set.mem_Ioo]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma region_Dp {r : ℝ} (hr : 0 < r) :
    Dp r ∩ Hp = regionBetween (fun x => - sP r x) (sP r) (Set.Ioo 0 (1 + r)) := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : (x - 1) ^ 2 + y ^ 2 < r ^ 2 := h1
    have h2' : 0 < x := h2
    have hx : (x - 1) ^ 2 < r ^ 2 := by nlinarith [sq_nonneg y]
    have := abs_lt_of_sq_lt_sq hx hr.le
    rw [abs_lt] at this
    refine ⟨⟨h2', by linarith [this.2]⟩, ?_⟩
    exact (ioo_sqrt_iff y (r ^ 2 - (x - 1) ^ 2)).2 (by linarith)
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have h3' := (ioo_sqrt_iff y (r ^ 2 - (x - 1) ^ 2)).1 h3
    exact ⟨show (x - 1) ^ 2 + y ^ 2 < r ^ 2 by linarith, show 0 < x from h1⟩

lemma region_Dt {r : ℝ} (hr : 0 < r) :
    Dt r ∩ Hp = regionBetween (fun x => 1 / 2 - sT r x) (fun x => 1 / 2 + sT r x) (Set.Ioo 0 r) := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : x ^ 2 + (y - 1 / 2) ^ 2 < r ^ 2 := h1
    have h2' : 0 < x := h2
    have hx : x ^ 2 < r ^ 2 := by nlinarith [sq_nonneg (y - 1 / 2)]
    have := abs_lt_of_sq_lt_sq hx hr.le
    rw [abs_lt] at this
    refine ⟨⟨h2', this.2⟩, ?_⟩
    exact (ioo_sqrt_iff' y (r ^ 2 - x ^ 2)).2 (by linarith)
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have h3' := (ioo_sqrt_iff' y (r ^ 2 - x ^ 2)).1 h3
    exact ⟨show x ^ 2 + (y - 1 / 2) ^ 2 < r ^ 2 by linarith, show 0 < x from h1⟩

lemma region_inter {r : ℝ} (hr : 0 < r) :
    (Dp r ∩ Hp) ∩ (Dt r ∩ Hp) =
      regionBetween (fun x => max (- sP r x) (1 / 2 - sT r x))
        (fun x => min (sP r x) (1 / 2 + sT r x)) (Set.Ioo 0 r) := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨h1, h2⟩
    have a1 : (x, y) ∈ regionBetween (fun x => - sP r x) (sP r) (Set.Ioo 0 (1 + r)) :=
      (region_Dp hr) ▸ h1
    have a2 : (x, y) ∈ regionBetween (fun x => 1 / 2 - sT r x) (fun x => 1 / 2 + sT r x)
        (Set.Ioo 0 r) := (region_Dt hr) ▸ h2
    obtain ⟨_, b1⟩ := a1
    obtain ⟨hx, b2⟩ := a2
    refine ⟨hx, ?_⟩
    simp only [Set.mem_Ioo, max_lt_iff, lt_min_iff] at b1 b2 ⊢
    exact ⟨⟨b1.1, b2.1⟩, b1.2, b2.2⟩
  · rintro ⟨hx, h⟩
    simp only [Set.mem_Ioo, max_lt_iff, lt_min_iff] at h
    have hx' : x ∈ Set.Ioo 0 (1 + r) := ⟨hx.1, by linarith [hx.2]⟩
    refine ⟨?_, ?_⟩
    · rw [region_Dp hr]; exact ⟨hx', by simp only [Set.mem_Ioo]; exact ⟨h.1.1, h.2.1⟩⟩
    · rw [region_Dt hr]; exact ⟨hx, by simp only [Set.mem_Ioo]; exact ⟨h.1.2, h.2.2⟩⟩


lemma vol_region {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {a b : ℝ} (hab : a ≤ b)
    (hfg : ∀ x ∈ Set.Ioo a b, f x ≤ g x) :
    volume (regionBetween f g (Set.Ioo a b)) = ENNReal.ofReal (∫ x in a..b, (g x - f x)) := by
  have h := volume_regionBetween_eq_integral (μ := (volume : Measure ℝ))
    (hf.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
    (hg.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self) measurableSet_Ioo hfg
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  exact h

noncomputable def sig (z : ℝ × ℝ) : ℝ × ℝ := (-z.1, z.2)

lemma sig_mp : MeasurePreserving sig volume volume :=
  (Measure.measurePreserving_neg (volume : Measure ℝ)).prod (MeasurePreserving.id volume)

lemma measurableSet_Hp : MeasurableSet Hp := measurableSet_lt measurable_const measurable_fst

lemma Tset_symm (r : ℝ) : sig ⁻¹' Tset r = Tset r := by
  ext ⟨x, y⟩
  change ((-x + 1) ^ 2 + y ^ 2 < r ^ 2 ∨ (-x - 1) ^ 2 + y ^ 2 < r ^ 2 ∨
      (-x) ^ 2 + (y - 1 / 2) ^ 2 < r ^ 2) ↔
    ((x + 1) ^ 2 + y ^ 2 < r ^ 2 ∨ (x - 1) ^ 2 + y ^ 2 < r ^ 2 ∨ x ^ 2 + (y - 1 / 2) ^ 2 < r ^ 2)
  rw [show (-x + 1) ^ 2 = (x - 1) ^ 2 by ring, show (-x - 1) ^ 2 = (x + 1) ^ 2 by ring, neg_sq]
  tauto

lemma vol_double (r : ℝ) : volume (Tset r) = 2 * volume (Tset r ∩ Hp) := by
  have h1 : volume (Tset r ∩ Hp) + volume (Tset r \ Hp) = volume (Tset r) :=
    measure_inter_add_sdiff _ measurableSet_Hp
  have hneg : volume (Tset r ∩ {z : ℝ × ℝ | z.1 < 0}) = volume (Tset r ∩ Hp) := by
    have : sig ⁻¹' (Tset r ∩ Hp) = Tset r ∩ {z : ℝ × ℝ | z.1 < 0} := by
      ext ⟨x, y⟩
      rw [Set.preimage_inter, Tset_symm]
      change _ ∧ 0 < -x ↔ _ ∧ x < 0
      rw [neg_pos]
    rw [← this]
    exact sig_mp.measure_preimage
      ((Tset_open r).measurableSet.inter measurableSet_Hp).nullMeasurableSet
  have hline : volume {z : ℝ × ℝ | z.1 = 0} = 0 := by
    have : {z : ℝ × ℝ | z.1 = 0} = ({0} : Set ℝ) ×ˢ (Set.univ : Set ℝ) := by
      ext ⟨x, y⟩; simp
    rw [this, Measure.volume_eq_prod, Measure.prod_prod]
    simp
  have hdiff : volume (Tset r \ Hp) = volume (Tset r ∩ Hp) := by
    apply le_antisymm
    · calc volume (Tset r \ Hp)
          ≤ volume ((Tset r ∩ {z : ℝ × ℝ | z.1 < 0}) ∪ {z : ℝ × ℝ | z.1 = 0}) := by
            apply measure_mono
            intro z hz
            have : z.1 ≤ 0 := not_lt.1 hz.2
            rcases this.lt_or_eq with h | h
            · exact Or.inl ⟨hz.1, h⟩
            · exact Or.inr h
        _ ≤ volume (Tset r ∩ {z : ℝ × ℝ | z.1 < 0}) + volume {z : ℝ × ℝ | z.1 = 0} :=
            measure_union_le _ _
        _ = volume (Tset r ∩ Hp) := by rw [hline, add_zero, hneg]
    · rw [← hneg]
      apply measure_mono
      intro z hz
      exact ⟨hz.1, fun h => lt_asymm (show z.1 < 0 from hz.2) (show 0 < z.1 from h)⟩
  rw [← h1, hdiff, two_mul]

lemma Tset_inter_Hp {r : ℝ} : Tset r ∩ Hp = (Dp r ∩ Hp) ∪ (Dt r ∩ Hp) := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨h | h | h, hx⟩
    · have hx' : 0 < x := hx
      have h' : (x + 1) ^ 2 + y ^ 2 < r ^ 2 := h
      exact Or.inl ⟨show (x - 1) ^ 2 + y ^ 2 < r ^ 2 by nlinarith, hx⟩
    · exact Or.inl ⟨h, hx⟩
    · exact Or.inr ⟨h, hx⟩
  · rintro (⟨h, hx⟩ | ⟨h, hx⟩)
    · exact ⟨Or.inr (Or.inl h), hx⟩
    · exact ⟨Or.inr (Or.inr h), hx⟩


lemma sP_ge_half {r x : ℝ} (hr : 6 / 5 ≤ r) (hx0 : 0 ≤ x) (hx1 : x ≤ 2) : 1 / 2 ≤ sP r x := by
  unfold sP
  apply Real.le_sqrt_of_sq_le
  nlinarith

lemma lohi_nonneg {r x : ℝ} (hr : 6 / 5 ≤ r) (hx0 : 0 ≤ x) (hx1 : x ≤ 2) :
    max (-sP r x) (1 / 2 - sT r x) ≤ min (sP r x) (1 / 2 + sT r x) := by
  have h1 := sP_ge_half hr hx0 hx1
  have h2 := sP_nonneg r x
  have h3 := sT_nonneg r x
  exact max_le (le_min (by linarith) (by linarith)) (le_min (by linarith) (by linarith))

lemma vol_T_real {r : ℝ} (h1 : 6 / 5 ≤ r) (h2 : r ≤ 13 / 10) :
    (volume (Tset r)).toReal = 2 * ((∫ x in (0 : ℝ)..(1 + r), (sP r x - -sP r x)) +
      (∫ x in (0 : ℝ)..r, ((1 / 2 + sT r x) - (1 / 2 - sT r x))) -
      ∫ x in (0 : ℝ)..r, (min (sP r x) (1 / 2 + sT r x) - max (-sP r x) (1 / 2 - sT r x))) := by
  have hr : 0 < r := by linarith
  have hA : volume (Dp r ∩ Hp) = ENNReal.ofReal (∫ x in (0 : ℝ)..(1 + r), (sP r x - -sP r x)) := by
    rw [region_Dp hr]
    exact vol_region (by have := sP_cont r; fun_prop) (sP_cont r) (by linarith)
      (fun x _ => by linarith [sP_nonneg r x])
  have hB : volume (Dt r ∩ Hp) =
      ENNReal.ofReal (∫ x in (0 : ℝ)..r, ((1 / 2 + sT r x) - (1 / 2 - sT r x))) := by
    rw [region_Dt hr]
    exact vol_region (by have := sT_cont r; fun_prop) (by have := sT_cont r; fun_prop) hr.le
      (fun x _ => by linarith [sT_nonneg r x])
  have hAB : volume ((Dp r ∩ Hp) ∩ (Dt r ∩ Hp)) =
      ENNReal.ofReal (∫ x in (0 : ℝ)..r,
        (min (sP r x) (1 / 2 + sT r x) - max (-sP r x) (1 / 2 - sT r x))) := by
    rw [region_inter hr]
    exact vol_region (by have := sP_cont r; have := sT_cont r; fun_prop)
      (by have := sP_cont r; have := sT_cont r; fun_prop) hr.le
      (fun x hx => lohi_nonneg h1 hx.1.le (by linarith [hx.2]))
  have hBm : MeasurableSet (Dt r ∩ Hp) := by
    have : IsOpen (Dt r) := isOpen_lt (by fun_prop) continuous_const
    exact this.measurableSet.inter measurableSet_Hp
  have key := measure_union_add_inter (μ := volume) (Dp r ∩ Hp) hBm
  rw [hA, hB, hAB] at key
  have n2 : 0 ≤ ∫ x in (0 : ℝ)..(1 + r), (sP r x - -sP r x) :=
    intervalIntegral.integral_nonneg (by linarith) (fun x _ => by linarith [sP_nonneg r x])
  have n3 : 0 ≤ ∫ x in (0 : ℝ)..r, ((1 / 2 + sT r x) - (1 / 2 - sT r x)) :=
    intervalIntegral.integral_nonneg hr.le (fun x _ => by linarith [sT_nonneg r x])
  have n23 : 0 ≤ ∫ x in (0 : ℝ)..r,
      (min (sP r x) (1 / 2 + sT r x) - max (-sP r x) (1 / 2 - sT r x)) :=
    intervalIntegral.integral_nonneg hr.le
      (fun x hx => sub_nonneg.2 (lohi_nonneg h1 hx.1 (by linarith [hx.2])))
  have fA : volume (Dp r ∩ Hp) ≠ ⊤ := by rw [hA]; exact ENNReal.ofReal_ne_top
  have fB : volume (Dt r ∩ Hp) ≠ ⊤ := by rw [hB]; exact ENNReal.ofReal_ne_top
  have fU : volume ((Dp r ∩ Hp) ∪ (Dt r ∩ Hp)) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨fA, fB⟩) (measure_union_le _ _)
  have kr := congrArg ENNReal.toReal key
  rw [ENNReal.toReal_add fU ENNReal.ofReal_ne_top, ENNReal.toReal_add (by rw [← hA]; exact fA)
    (by rw [← hB]; exact fB), ENNReal.toReal_ofReal n2, ENNReal.toReal_ofReal n3,
    ENNReal.toReal_ofReal n23] at kr
  have hT : (volume (Tset r)).toReal = 2 * (volume ((Dp r ∩ Hp) ∪ (Dt r ∩ Hp))).toReal := by
    rw [vol_double, Tset_inter_Hp, ENNReal.toReal_mul]
    norm_num
  rw [hT]
  linarith


noncomputable def T0 (r : ℝ) : ℝ := ∫ x in (0 : ℝ)..(1 + r), (sP r x - -sP r x)
noncomputable def T1 (r : ℝ) : ℝ := ∫ x in (0 : ℝ)..r, max (1 / 2 + sT r x - sP r x) 0
noncomputable def T2 (r : ℝ) : ℝ := ∫ x in (0 : ℝ)..r, max (sT r x - 1 / 2 - sP r x) 0

lemma T1_int (r : ℝ) : IntervalIntegrable (fun x => max (1 / 2 + sT r x - sP r x) 0) volume 0 r := by
  have := sT_cont r; have := sP_cont r
  exact (by fun_prop : Continuous fun x => max (1 / 2 + sT r x - sP r x) 0).intervalIntegrable _ _

lemma T2_int (r : ℝ) : IntervalIntegrable (fun x => max (sT r x - 1 / 2 - sP r x) 0) volume 0 r := by
  have := sT_cont r; have := sP_cont r
  exact (by fun_prop : Continuous fun x => max (sT r x - 1 / 2 - sP r x) 0).intervalIntegrable _ _

lemma pointwise_id (a b : ℝ) :
    (1 / 2 + b) - (1 / 2 - b) - (min a (1 / 2 + b) - max (-a) (1 / 2 - b)) =
      max (1 / 2 + b - a) 0 + max (b - 1 / 2 - a) 0 := by
  simp only [min_def, max_def]
  split_ifs <;> linarith

lemma A_eq {r : ℝ} (h1 : 6 / 5 ≤ r) (h2 : r ≤ 13 / 10) :
    (volume (Tset r)).toReal = 2 * (T0 r + T1 r + T2 r) := by
  rw [vol_T_real h1 h2]
  have hI3 : IntervalIntegrable (fun x => ((1 / 2 + sT r x) - (1 / 2 - sT r x))) volume 0 r := by
    have := sT_cont r
    exact (by fun_prop : Continuous fun x => ((1 / 2 + sT r x) - (1 / 2 - sT r x))).intervalIntegrable _ _
  have hI23 : IntervalIntegrable
      (fun x => (min (sP r x) (1 / 2 + sT r x) - max (-sP r x) (1 / 2 - sT r x))) volume 0 r := by
    have := sT_cont r; have := sP_cont r
    exact (by fun_prop : Continuous fun x => (min (sP r x) (1 / 2 + sT r x) -
      max (-sP r x) (1 / 2 - sT r x))).intervalIntegrable _ _
  have e : (∫ x in (0 : ℝ)..r, ((1 / 2 + sT r x) - (1 / 2 - sT r x))) -
      (∫ x in (0 : ℝ)..r, (min (sP r x) (1 / 2 + sT r x) - max (-sP r x) (1 / 2 - sT r x))) =
      T1 r + T2 r := by
    rw [← intervalIntegral.integral_sub hI3 hI23]
    unfold T1 T2
    rw [← intervalIntegral.integral_add (T1_int r) (T2_int r)]
    apply intervalIntegral.integral_congr
    intro x _
    exact pointwise_id _ _
  unfold T0
  linarith


lemma g_le_zero {r x : ℝ} (hr1 : 5 / 4 ≤ r) (hx0 : 0 ≤ x) (hxr : x ≤ r) :
    sT r x - 1 / 2 - sP r x ≤ 0 := by
  have hsq : 0 ≤ r ^ 2 - (x - 1) ^ 2 := by nlinarith
  have ha : (sP r x) ^ 2 = r ^ 2 - (x - 1) ^ 2 := Real.sq_sqrt hsq
  have ha0 := sP_nonneg r x
  have hlow : 3 / 4 - 2 * x ≤ sP r x := by
    by_cases hx : 3 / 4 - 2 * x ≤ 0
    · linarith
    · push Not at hx
      apply Real.le_sqrt_of_sq_le
      nlinarith
  have hle : sT r x ≤ 1 / 2 + sP r x := by
    unfold sT
    rw [Real.sqrt_le_iff]
    refine ⟨by linarith, ?_⟩
    nlinarith
  linarith

lemma T2_zero {r : ℝ} (hr1 : 5 / 4 ≤ r) : T2 r = 0 := by
  unfold T2
  have : ∀ x ∈ Set.uIcc (0 : ℝ) r, max (sT r x - 1 / 2 - sP r x) 0 = 0 := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    exact max_eq_right (g_le_zero hr1 hx.1 hx.2)
  rw [intervalIntegral.integral_congr this]
  simp

lemma a0_ge {r : ℝ} (hr : 6 / 5 ≤ r) : 3 / 5 ≤ Real.sqrt (r ^ 2 - 1) := by
  apply Real.le_sqrt_of_sq_le
  nlinarith

lemma sT_ge {r x : ℝ} (hx0 : 0 ≤ x) (hxr : x ≤ r) : r - x ≤ sT r x := by
  unfold sT
  apply Real.le_sqrt_of_sq_le
  nlinarith [mul_nonneg hx0 (sub_nonneg.2 hxr)]

lemma sP_le {r x : ℝ} (hr : 6 / 5 ≤ r) (hx0 : 0 ≤ x) : sP r x ≤ Real.sqrt (r ^ 2 - 1) + 5 / 3 * x := by
  have h0 := a0_ge hr
  have hsq : (Real.sqrt (r ^ 2 - 1)) ^ 2 = r ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  unfold sP
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  nlinarith [mul_nonneg hx0 (sub_nonneg.2 h0), sq_nonneg x]

lemma G_ge {r : ℝ} (hr1 : 6 / 5 ≤ r) (hr2 : r ≤ 5 / 4) :
    (5 / 4 - r) / 4 ≤ r - Real.sqrt (r ^ 2 - 1) - 1 / 2 := by
  have hsq : (Real.sqrt (r ^ 2 - 1)) ^ 2 = r ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have h0 := Real.sqrt_nonneg (r ^ 2 - 1)
  have hle : Real.sqrt (r ^ 2 - 1) ≤ 5 * r / 4 - 13 / 16 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by linarith, ?_⟩
    nlinarith [mul_nonneg (sub_nonneg.2 hr2) (by linarith : (0 : ℝ) ≤ 59 / 25 - r)]
  linarith

lemma T2_cont (r : ℝ) : Continuous (fun x => max (sT r x - 1 / 2 - sP r x) 0) := by
  have := sT_cont r; have := sP_cont r
  fun_prop

lemma T2_lower {r : ℝ} (hr1 : 6 / 5 ≤ r) (hr2 : r ≤ 5 / 4) : (5 / 4 - r) ^ 2 / 96 ≤ T2 r := by
  set G := r - Real.sqrt (r ^ 2 - 1) - 1 / 2 with hG
  have hG1 := G_ge hr1 hr2
  have hG2 : G ≤ r := by linarith [Real.sqrt_nonneg (r ^ 2 - 1)]
  have hG0 : 0 ≤ G := by linarith
  have hg : ∀ x ∈ Set.Icc (0 : ℝ) r, G - 3 * x ≤ max (sT r x - 1 / 2 - sP r x) 0 := by
    intro x hx
    refine le_trans ?_ (le_max_left _ _)
    have h1 := sT_ge hx.1 hx.2
    have h2 := sP_le hr1 hx.1
    linarith [hG, hx.1]
  have hc : G / 3 ≤ r := by linarith
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((T2_cont r).intervalIntegrable 0 (G / 3)) ((T2_cont r).intervalIntegrable (G / 3) r)
  have h2 : 0 ≤ ∫ x in (G / 3)..r, max (sT r x - 1 / 2 - sP r x) 0 :=
    intervalIntegral.integral_nonneg hc (fun x _ => le_max_right _ _)
  have h1 : ∫ x in (0 : ℝ)..(G / 3), (G - 3 * x) ≤
      ∫ x in (0 : ℝ)..(G / 3), max (sT r x - 1 / 2 - sP r x) 0 :=
    intervalIntegral.integral_mono_on (by linarith) ((by fun_prop : Continuous fun x : ℝ => G - 3 * x).intervalIntegrable 0 (G / 3))
      ((T2_cont r).intervalIntegrable 0 (G / 3)) (fun x hx => hg x ⟨hx.1, by linarith [hx.2]⟩)
  have h3 : ∫ x in (0 : ℝ)..(G / 3), (G - 3 * x) = G ^ 2 / 6 := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => G * x - 3 / 2 * x ^ 2) (f' := fun x => G - 3 * x) (a := 0) (b := G / 3)
      (fun x _ => by
        have h := ((hasDerivAt_id x).const_mul G).sub (((hasDerivAt_id x).pow 2).const_mul (3 / 2))
        exact h.congr_deriv (by simp only [id]; push_cast; ring))
      ((by fun_prop : Continuous fun x : ℝ => G - 3 * x).intervalIntegrable _ _)
    rw [this]
    ring
  have h4 : ((5 / 4 - r) / 4) ^ 2 ≤ G ^ 2 := by
    apply pow_le_pow_left₀ (by linarith) hG1
  unfold T2
  nlinarith


noncomputable def Psi (r u : ℝ) : ℝ :=
  (u * Real.sqrt (r ^ 2 - u ^ 2) + r ^ 2 * Real.arcsin (u / r)) / 2

lemma hasDerivAt_Psi {r u : ℝ} (hr : 0 < r) (hu : |u| < r) :
    HasDerivAt (Psi r) (Real.sqrt (r ^ 2 - u ^ 2)) u := by
  have hpos : 0 < r ^ 2 - u ^ 2 := by nlinarith [abs_nonneg u, sq_abs u]
  set s := Real.sqrt (r ^ 2 - u ^ 2) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hpos
  have hs2 : s ^ 2 = r ^ 2 - u ^ 2 := Real.sq_sqrt hpos.le
  have h1 : HasDerivAt (fun x : ℝ => r ^ 2 - x ^ 2) (-(2 * u)) u := by
    have := (hasDerivAt_pow 2 u).const_sub (r ^ 2)
    simpa using this
  have h2 := h1.sqrt hpos.ne'
  have h3 := (hasDerivAt_id u).mul h2
  have hur : |u / r| < 1 := by
    rw [abs_div, abs_of_pos hr, div_lt_one hr]; exact hu
  have hne1 : u / r ≠ -1 := by
    intro h; rw [h] at hur; simp at hur
  have hne2 : u / r ≠ 1 := by
    intro h; rw [h] at hur; simp at hur
  have h4 := (Real.hasDerivAt_arcsin hne1 hne2).comp u ((hasDerivAt_id u).div_const r)
  have h5 := ((h3.add (h4.const_mul (r ^ 2))).div_const 2)
  have hsq : Real.sqrt (1 - (u / r) ^ 2) = s / r := by
    rw [show 1 - (u / r) ^ 2 = (s / r) ^ 2 by field_simp; linarith, Real.sqrt_sq (by positivity)]
  unfold Psi
  refine h5.congr_deriv ?_
  simp only [id, hsq]
  field_simp
  nlinarith [hs2]


lemma Psi_zero (r : ℝ) : Psi r 0 = 0 := by simp [Psi]

lemma Psi_self {r : ℝ} (hr : 0 < r) : Psi r r = Real.pi * r ^ 2 / 4 := by
  unfold Psi
  rw [div_self hr.ne', Real.arcsin_one]
  simp
  ring

lemma int_sT {r X : ℝ} (hr : 0 < r) (hX0 : 0 ≤ X) (hXr : X < r) :
    ∫ x in (0 : ℝ)..X, sT r x = Psi r X := by
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Psi r) (f' := sT r) (a := 0) (b := X)
    (fun x hx => by
      rw [Set.uIcc_of_le hX0] at hx
      exact hasDerivAt_Psi hr (abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩))
    ((sT_cont r).intervalIntegrable _ _)
  rw [this, Psi_zero, sub_zero]

lemma int_sP {r X : ℝ} (hr : 1 < r) (hX0 : 0 ≤ X) (hXr : X < 1 + r) :
    ∫ x in (0 : ℝ)..X, sP r x = Psi r (X - 1) - Psi r (-1) := by
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => Psi r (x - 1))
    (f' := sP r) (a := 0) (b := X)
    (fun x hx => by
      rw [Set.uIcc_of_le hX0] at hx
      exact (hasDerivAt_Psi (by linarith) (abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)).comp_sub_const x 1)
    ((sP_cont r).intervalIntegrable _ _)
  rw [this]
  norm_num

lemma Psi_cont (r : ℝ) : Continuous (Psi r) := by
  unfold Psi
  fun_prop

lemma T0_eq {r : ℝ} (hr : 1 < r) : T0 r = Real.pi * r ^ 2 / 2 - 2 * Psi r (-1) := by
  unfold T0
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun x => Psi r (x - 1))
    (f' := sP r) (a := 0) (b := 1 + r) (by linarith)
    ((Psi_cont r).comp (continuous_id.sub continuous_const)).continuousOn
    (fun x hx => (hasDerivAt_Psi (by linarith) (abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)).comp_sub_const x 1)
    ((sP_cont r).intervalIntegrable _ _)
  have e : ∫ x in (0 : ℝ)..(1 + r), (sP r x - -sP r x) = 2 * ∫ x in (0 : ℝ)..(1 + r), sP r x := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    simp only
    ring
  rw [e, h]
  simp only [add_sub_cancel_left, zero_sub]
  rw [Psi_self (by linarith)]
  ring


noncomputable def Del (r : ℝ) : ℝ := Real.sqrt (4 * r ^ 2 / 5 - 1 / 4)
noncomputable def Xu (r : ℝ) : ℝ := (1 + Del r) / 2

lemma Del_sq {r : ℝ} (hr : 6 / 5 ≤ r) : (Del r) ^ 2 = 4 * r ^ 2 / 5 - 1 / 4 :=
  Real.sq_sqrt (by nlinarith)

lemma Del_ge {r : ℝ} (hr : 6 / 5 ≤ r) : 94 / 100 ≤ Del r := by
  apply Real.le_sqrt_of_sq_le
  nlinarith

lemma Del_le {r : ℝ} (hr : 6 / 5 ≤ r) (hr2 : r ≤ 13 / 10) : Del r ≤ 105 / 100 := by
  unfold Del
  rw [Real.sqrt_le_iff]
  refine ⟨by norm_num, ?_⟩
  nlinarith

lemma f_nonneg {r x : ℝ} (hr : 6 / 5 ≤ r) (hr2 : r ≤ 13 / 10) (hx0 : 0 ≤ x) (hxr : x ≤ r)
    (hxu : x ≤ Xu r) : 0 ≤ 1 / 2 + sT r x - sP r x := by
  have hD2 := Del_sq hr
  have hD1 := Del_ge hr
  have hD3 := Del_le hr hr2
  unfold Xu at hxu
  have hsq1 : 0 ≤ r ^ 2 - (x - 1) ^ 2 := by nlinarith
  have hsq2 : 0 ≤ r ^ 2 - x ^ 2 := by nlinarith
  have ha : (sP r x) ^ 2 = r ^ 2 - (x - 1) ^ 2 := Real.sq_sqrt hsq1
  have hb : (sT r x) ^ 2 = r ^ 2 - x ^ 2 := Real.sq_sqrt hsq2
  have ha0 := sP_nonneg r x
  have hb0 := sT_nonneg r x
  by_contra hcon
  push Not at hcon
  have hlt : 1 / 2 + sT r x < sP r x := by linarith
  have h1 := pow_lt_pow_left₀ hlt (by positivity) two_ne_zero
  have key : (sP r x) ^ 2 - (1 / 2 + sT r x) ^ 2 = 2 * x - 5 / 4 - sT r x := by
    linear_combination ha - hb
  have h2 : sT r x < 2 * x - 5 / 4 := by linarith
  have h3 := pow_lt_pow_left₀ h2 hb0 two_ne_zero
  have e1 : (2 * x - 5 / 4) ^ 2 = 4 * x ^ 2 - 5 * x + 25 / 16 := by ring
  have hP : 5 * x ^ 2 - 5 * x + 25 / 16 - r ^ 2 = 5 * ((x - (1 - Del r) / 2) * (x - (1 + Del r) / 2)) := by
    linear_combination (5 / 4) * hD2
  have h4 : 0 < (x - (1 - Del r) / 2) := by linarith
  have h5 : (x - (1 - Del r) / 2) * (x - (1 + Del r) / 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos h4.le (by linarith)
  linarith

lemma f_nonpos {r x : ℝ} (hr : 6 / 5 ≤ r) (hr2 : r ≤ 13 / 10) (hxr : x ≤ r)
    (hxu : Xu r ≤ x) : 1 / 2 + sT r x - sP r x ≤ 0 := by
  have hD2 := Del_sq hr
  have hD1 := Del_ge hr
  have hD3 := Del_le hr hr2
  unfold Xu at hxu
  have hx0 : 0 ≤ x := by linarith
  have hsq1 : 0 ≤ r ^ 2 - (x - 1) ^ 2 := by nlinarith
  have hsq2 : 0 ≤ r ^ 2 - x ^ 2 := by nlinarith
  have ha : (sP r x) ^ 2 = r ^ 2 - (x - 1) ^ 2 := Real.sq_sqrt hsq1
  have hb : (sT r x) ^ 2 = r ^ 2 - x ^ 2 := Real.sq_sqrt hsq2
  have ha0 := sP_nonneg r x
  have hb0 := sT_nonneg r x
  by_contra hcon
  push Not at hcon
  have hlt : sP r x < 1 / 2 + sT r x := by linarith
  have h1 := pow_lt_pow_left₀ hlt ha0 two_ne_zero
  have key : (sP r x) ^ 2 - (1 / 2 + sT r x) ^ 2 = 2 * x - 5 / 4 - sT r x := by
    linear_combination ha - hb
  have h2 : 2 * x - 5 / 4 < sT r x := by linarith
  have h3 := pow_lt_pow_left₀ h2 (by linarith) two_ne_zero
  have e1 : (2 * x - 5 / 4) ^ 2 = 4 * x ^ 2 - 5 * x + 25 / 16 := by ring
  have hP : 5 * x ^ 2 - 5 * x + 25 / 16 - r ^ 2 = 5 * ((x - (1 - Del r) / 2) * (x - (1 + Del r) / 2)) := by
    linear_combination (5 / 4) * hD2
  have h4 : 0 < (x - (1 - Del r) / 2) := by linarith
  have h5 : 0 ≤ (x - (1 - Del r) / 2) * (x - (1 + Del r) / 2) :=
    mul_nonneg h4.le (by linarith)
  linarith


lemma Xu_bounds {r : ℝ} (hr : 6 / 5 ≤ r) (hr2 : r ≤ 13 / 10) : 0 ≤ Xu r ∧ Xu r < r := by
  have hD1 := Del_ge hr
  have hD3 := Del_le hr hr2
  unfold Xu
  constructor <;> linarith [Real.sqrt_nonneg (4 * r ^ 2 / 5 - 1 / 4)]

lemma T1_eq {r : ℝ} (hr : 6 / 5 ≤ r) (hr2 : r ≤ 13 / 10) :
    T1 r = Xu r / 2 + Psi r (Xu r) - (Psi r (Xu r - 1) - Psi r (-1)) := by
  obtain ⟨hX0, hXr⟩ := Xu_bounds hr hr2
  have hr0 : 0 < r := by linarith
  have hcont : Continuous fun x => max (1 / 2 + sT r x - sP r x) 0 := by
    have := sT_cont r; have := sP_cont r; fun_prop
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont.intervalIntegrable 0 (Xu r)) (hcont.intervalIntegrable (Xu r) r)
  have e1 : ∫ x in (0 : ℝ)..(Xu r), max (1 / 2 + sT r x - sP r x) 0 =
      ∫ x in (0 : ℝ)..(Xu r), (1 / 2 + sT r x - sP r x) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hX0] at hx
    exact max_eq_left (f_nonneg hr hr2 hx.1 (by linarith [hx.2]) hx.2)
  have e2 : ∫ x in (Xu r)..r, max (1 / 2 + sT r x - sP r x) 0 = 0 := by
    have : ∀ x ∈ Set.uIcc (Xu r) r, max (1 / 2 + sT r x - sP r x) 0 = 0 := by
      intro x hx
      rw [Set.uIcc_of_le hXr.le] at hx
      exact max_eq_right (f_nonpos hr hr2 hx.2 hx.1)
    rw [intervalIntegral.integral_congr this]
    simp
  have e3 : ∫ x in (0 : ℝ)..(Xu r), (1 / 2 + sT r x - sP r x) =
      Xu r / 2 + (∫ x in (0 : ℝ)..(Xu r), sT r x) - ∫ x in (0 : ℝ)..(Xu r), sP r x := by
    have hi1 : IntervalIntegrable (fun x : ℝ => (1 / 2 : ℝ)) volume 0 (Xu r) :=
      intervalIntegrable_const
    have hi2 := (sT_cont r).intervalIntegrable (μ := volume) 0 (Xu r)
    have hi3 := (sP_cont r).intervalIntegrable (μ := volume) 0 (Xu r)
    rw [intervalIntegral.integral_sub (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2]
    simp
    ring
  have e4 := int_sT hr0 hX0 hXr
  have e5 := int_sP (by linarith : 1 < r) hX0 (by linarith : Xu r < 1 + r)
  unfold T1
  rw [← hsplit, e1, e2, e3, e4, e5]
  ring

noncomputable def FF (r : ℝ) : ℝ :=
  Real.pi * r ^ 2 / 2 - Psi r (-1) + Xu r / 2 + Psi r (Xu r) - Psi r (Xu r - 1)

lemma A_FF {r : ℝ} (hr : 6 / 5 ≤ r) (hr2 : r ≤ 13 / 10) :
    (volume (Tset r)).toReal = 2 * (FF r + T2 r) := by
  rw [A_eq hr hr2, T0_eq (by linarith), T1_eq hr hr2]
  unfold FF
  ring


lemma no_C2 {φ : ℝ → ℝ} {R η c : ℝ} (hφ : ContDiffAt ℝ 2 φ R) (hη : 0 < η) (hc : 0 < c)
    (h0 : ∀ r, R ≤ r → r < R + η → φ r = 0)
    (hpos : ∀ r, R - η < r → r ≤ R → c * (R - r) ^ 2 ≤ φ r) : False := by
  -- the derivative `ψ = deriv φ` is `C¹` at `R`
  have hg : ContDiffAt ℝ 1 (fderiv ℝ φ) R := hφ.fderiv_right (m := 1) (by norm_num)
  have hψ : ContDiffAt ℝ 1 (deriv φ) R :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp R hg
  have hψd : DifferentiableAt ℝ (deriv φ) R := hψ.differentiableAt (by norm_num)
  have hψc : ContinuousAt (deriv φ) R := hψ.continuousAt
  -- `deriv φ = 0` to the right of `R`
  have hright : ∀ y, R < y → y < R + η → deriv φ y = 0 := by
    intro y hy1 hy2
    have : φ =ᶠ[nhds y] fun _ => (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds hy1 hy2) (fun z hz => h0 z hz.1.le hz.2)
    rw [this.deriv_eq]
    simp
  have hψR : deriv φ R = 0 := by
    have h1 : Filter.Tendsto (deriv φ) (nhdsWithin R (Set.Ioi R)) (nhds (deriv φ R)) :=
      hψc.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Filter.Tendsto (deriv φ) (nhdsWithin R (Set.Ioi R)) (nhds 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [Ioo_mem_nhdsGT (by linarith : R < R + η)] with y hy
      exact (hright y hy.1 hy.2).symm
    exact tendsto_nhds_unique h1 h2
  have hψ'R : deriv (deriv φ) R = 0 := by
    have h1 : HasDerivWithinAt (deriv φ) (deriv (deriv φ) R) (Set.Ici R) R :=
      hψd.hasDerivAt.hasDerivWithinAt
    have h2 : HasDerivWithinAt (deriv φ) 0 (Set.Ici R) R := by
      have : HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) 0 (Set.Ici R) R := hasDerivWithinAt_const _ _ _
      refine this.congr_of_eventuallyEq ?_ hψR
      filter_upwards [Ico_mem_nhdsGE (by linarith : R < R + η)] with y hy
      rcases hy.1.lt_or_eq with h | h
      · exact hright y h hy.2
      · rw [← h]; exact hψR
    exact UniqueDiffWithinAt.eq_deriv (Set.Ici R) (uniqueDiffWithinAt_Ici R) h1 h2
  have hψ0 : HasDerivAt (deriv φ) 0 R := by
    have := hψd.hasDerivAt
    rwa [hψ'R] at this
  -- small derivative bound
  have hsmall := (hasDerivAt_iff_isLittleO.1 hψ0).def (by linarith : 0 < c / 2)
  have hdiff : ∀ᶠ y in nhds R, DifferentiableAt ℝ φ y := by
    filter_upwards [hφ.eventually (by simp)] with y hy
    exact hy.differentiableAt (by norm_num)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 (hsmall.and hdiff)
  set t := min (δ / 2) (η / 2) with ht
  have ht0 : 0 < t := lt_min (by linarith) (by linarith)
  have htδ : t < δ := by have := min_le_left (δ / 2) (η / 2); linarith
  have htη : t < η := by have := min_le_right (δ / 2) (η / 2); linarith
  have mvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := φ) (f' := deriv φ)
    (s := Set.Icc (R - t) R) (C := c / 2 * t) (x := R - t) (y := R)
    (fun y hy => by
      have : dist y R < δ := by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2]
      exact ((hδ' this).2.hasDerivAt).hasDerivWithinAt)
    (fun y hy => by
      have : dist y R < δ := by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2]
      have h := (hδ' this).1
      simp only [Real.norm_eq_abs, hψR, sub_zero, smul_zero] at h ⊢
      calc |deriv φ y| ≤ c / 2 * |y - R| := by simpa using h
        _ ≤ c / 2 * t := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          rw [abs_le]; constructor <;> linarith [hy.1, hy.2])
    (convex_Icc _ _) (⟨le_refl _, by linarith⟩) (⟨by linarith, le_refl _⟩)
  have hR0 : φ R = 0 := h0 R le_rfl (by linarith)
  have hlow := hpos (R - t) (by linarith) (by linarith)
  have e1 : R - (R - t) = t := by ring
  rw [e1] at hlow
  have hpt : 0 < c * t ^ 2 := by positivity
  have mvt' : |φ R - φ (R - t)| ≤ c / 2 * t * |R - (R - t)| := by
    simpa [Real.norm_eq_abs] using mvt
  rw [hR0, zero_sub, abs_neg, e1, abs_of_pos ht0, abs_of_pos (lt_of_lt_of_le hpt hlow)] at mvt'
  nlinarith [mul_pos hc (mul_pos ht0 ht0)]


lemma contDiffAt_Psi {n : WithTop ℕ∞} {u : ℝ → ℝ} {R : ℝ} (hu : ContDiffAt ℝ n u R) (hR : 0 < R)
    (habs : |u R| < R) : ContDiffAt ℝ n (fun r => Psi r (u r)) R := by
  have hpos : 0 < R ^ 2 - (u R) ^ 2 := by nlinarith [abs_nonneg (u R), sq_abs (u R)]
  have h1 : ContDiffAt ℝ n (fun r => r ^ 2 - (u r) ^ 2) R :=
    (contDiffAt_id.pow 2).sub (hu.pow 2)
  have h2 := h1.sqrt hpos.ne'
  have h3 : ContDiffAt ℝ n (fun r => u r / r) R := hu.div contDiffAt_id hR.ne'
  have hur : |u R / R| < 1 := by
    rw [abs_div, abs_of_pos hR, div_lt_one hR]; exact habs
  have hne1 : u R / R ≠ -1 := by
    intro h; rw [h] at hur; simp at hur
  have hne2 : u R / R ≠ 1 := by
    intro h; rw [h] at hur; simp at hur
  have harc : ContDiffAt ℝ n Real.arcsin ((fun r => u r / r) R) :=
    Real.contDiffAt_arcsin (n := n) hne1 hne2
  have h4 := ContDiffAt.comp (g := Real.arcsin) (f := fun r => u r / r) R harc h3
  have hsq : ContDiffAt ℝ n (fun r : ℝ => r ^ 2) R := contDiffAt_id.pow 2
  unfold Psi
  exact ((hu.mul h2).add (hsq.mul h4)).div_const 2

lemma Del_five_fourths : Del (5 / 4) = 1 := by
  unfold Del
  rw [show 4 * (5 / 4 : ℝ) ^ 2 / 5 - 1 / 4 = 1 by norm_num]
  exact Real.sqrt_one

lemma contDiffAt_FF {n : WithTop ℕ∞} : ContDiffAt ℝ n FF (5 / 4) := by
  have hDel : ContDiffAt ℝ n Del (5 / 4) := by
    unfold Del
    have hsq : ContDiffAt ℝ n (fun r : ℝ => r ^ 2) (5 / 4) := contDiffAt_id.pow 2
    have h : ContDiffAt ℝ n (fun r : ℝ => 4 * r ^ 2 / 5 - 1 / 4) (5 / 4) :=
      ((contDiffAt_const.mul hsq).div_const 5).sub contDiffAt_const
    exact h.sqrt (by norm_num)
  have hXu : ContDiffAt ℝ n Xu (5 / 4) := (contDiffAt_const.add hDel).div_const 2
  have hXu1 : Xu (5 / 4) = 1 := by unfold Xu; rw [Del_five_fourths]; norm_num
  have p1 : ContDiffAt ℝ n (fun r => Psi r (-1)) (5 / 4) :=
    contDiffAt_Psi (u := fun _ => -1) contDiffAt_const (by norm_num) (by norm_num)
  have p2 : ContDiffAt ℝ n (fun r => Psi r (Xu r)) (5 / 4) :=
    contDiffAt_Psi hXu (by norm_num) (by rw [hXu1]; norm_num)
  have p3 : ContDiffAt ℝ n (fun r => Psi r (Xu r - 1)) (5 / 4) :=
    contDiffAt_Psi (u := fun r => Xu r - 1) (hXu.sub contDiffAt_const) (by norm_num)
      (by simp only [hXu1]; norm_num)
  have hsq : ContDiffAt ℝ n (fun r : ℝ => r ^ 2) (5 / 4) := contDiffAt_id.pow 2
  unfold FF
  exact (((((contDiffAt_const.mul hsq).div_const 2).sub p1).add
    (hXu.div_const 2)).add p2).sub p3

lemma norm_le_one_of_mem {p : E2} (hp : p ∈ Mset) : ‖p‖ ≤ 1 := by
  rcases hp with rfl | rfl | rfl
  · simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  · simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  · simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    norm_num

lemma zero_mem_tube {r : ℝ} (hr : 1 < r) : (0 : E2) ∈ tube Mset r := by
  rw [mem_tube_iff]
  refine ⟨!₂[(-1 : ℝ), 0], Or.inl rfl, ?_⟩
  rw [dist_zero_left]
  exact lt_of_le_of_lt (norm_le_one_of_mem (Or.inl rfl)) hr

lemma starConvex_tube {r : ℝ} (hr : 1 < r) : StarConvex ℝ (0 : E2) (tube Mset r) := by
  intro y hy a b ha hb hab
  obtain ⟨p, hp, hdp⟩ := mem_tube_iff.1 hy
  rw [mem_tube_iff]
  refine ⟨p, hp, ?_⟩
  have h0 : (0 : E2) ∈ Metric.ball p r := by
    rw [Metric.mem_ball, dist_zero_left]
    exact lt_of_le_of_lt (norm_le_one_of_mem hp) hr
  have hy' : y ∈ Metric.ball p r := by
    rw [Metric.mem_ball]; exact hdp
  exact Metric.mem_ball.1 ((convex_ball p r) h0 hy' ha hb hab)

lemma tube_mono {r s : ℝ} (h : r ≤ s) : tube Mset r ⊆ tube Mset s := by
  intro x hx
  exact lt_of_lt_of_le hx h

lemma null_star {A : Set E2} (h : StarConvex ℝ (0 : E2) A) (h0 : (0 : E2) ∈ A) :
    (ContinuousMap.id A).Homotopic (ContinuousMap.const A ⟨0, h0⟩) := by
  refine ⟨⟨⟨fun p ↦ ⟨(1 - p.1.1) • (p.2 : E2), ?_⟩, ?_⟩, fun x ↦ by simp, fun x ↦ by simp⟩⟩
  · have := h p.2.2 p.1.2.1 (sub_nonneg.2 p.1.2.2) (by ring)
    simpa using this
  · fun_prop

lemma hom_equiv {A B : Set E2} (hAB : A ⊆ B) (hA : StarConvex ℝ (0 : E2) A)
    (hB : StarConvex ℝ (0 : E2) B) (h0A : (0 : E2) ∈ A) :
    ∃ e : ContinuousMap.HomotopyEquiv A B, ∀ x : A, ((e x : B) : E2) = x := by
  refine ⟨{ toFun := ⟨Set.inclusion hAB, continuous_inclusion hAB⟩
            invFun := ContinuousMap.const B ⟨0, h0A⟩
            left_inv := (null_star hA h0A).symm
            right_inv := (null_star hB (hAB h0A)).symm }, fun x => rfl⟩

lemma part_two : ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      ∃ e : ContinuousMap.HomotopyEquiv (tube Mset (5 / 4)) (tube Mset (5 / 4 + ε)),
        ∀ x : tube Mset (5 / 4), ((e x : tube Mset (5 / 4 + ε)) : E2) = x := by
  refine ⟨1, one_pos, fun ε hε _ => ?_⟩
  exact hom_equiv (tube_mono (by linarith)) (starConvex_tube (by norm_num))
    (starConvex_tube (by linarith)) (zero_mem_tube (by norm_num))


lemma V_eq {r : ℝ} (h1 : 6 / 5 ≤ r) (h2 : r ≤ 13 / 10) :
    (MeasureTheory.volume (tube Mset r)).toReal = 2 * (FF r + T2 r) := by
  rw [vol_tube (by linarith)]
  exact A_FF h1 h2

lemma main_nonsmooth :
    ¬ ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun r : ℝ => (MeasureTheory.volume (tube Mset r)).toReal) (5 / 4) := by
  intro h
  have h2 : ContDiffAt ℝ 2 (fun r : ℝ => (MeasureTheory.volume (tube Mset r)).toReal) (5 / 4) :=
    h.of_le (WithTop.coe_le_coe.2 le_top)
  have hφ : ContDiffAt ℝ 2 (fun r => (MeasureTheory.volume (tube Mset r)).toReal / 2 - FF r)
      (5 / 4) := (h2.div_const 2).sub contDiffAt_FF
  have hT2 : ContDiffAt ℝ 2 T2 (5 / 4) := by
    refine hφ.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (by norm_num : (6 / 5 : ℝ) < 5 / 4)
      (by norm_num : (5 / 4 : ℝ) < 13 / 10)] with r hr
    rw [V_eq hr.1.le hr.2.le]
    ring
  refine no_C2 (φ := T2) (R := 5 / 4) (η := 1 / 20) (c := 1 / 96) hT2 (by norm_num) (by norm_num)
    (fun r h1 _ => T2_zero h1) (fun r h1 h2 => ?_)
  have := T2_lower (r := r) (by linarith) h2
  linarith

end OMA.P448377

theorem OMA.solution : type_of% @OMA.S_mo_448377.main := by
  intro M hM
  subst hM
  exact ⟨OMA.P448377.main_nonsmooth, OMA.P448377.part_two⟩
