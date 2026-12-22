import OMAStatements.S_mo_272639
import Mathlib

namespace OMA.S_mo_272639

open MeasureTheory

private abbrev J0 : Type := Set.Icc (0 : ℝ) 1
private noncomputable abbrev m0 : Measure J0 :=
  Measure.comap (fun x : J0 => (x : ℝ)) (volume : Measure ℝ)
private noncomputable abbrev μ0 : Measure (J0 × J0) := m0.prod m0

private lemma m0_apply {s : Set J0} (hs : MeasurableSet s) :
    m0 s = volume ((Subtype.val : J0 → ℝ) '' s) := by
  have hemb : MeasurableEmbedding (Subtype.val : J0 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  exact Measure.comap_apply Subtype.val hemb.injective (fun t ht => hemb.measurableSet_image.mpr ht)
    volume hs

private lemma m0_isProbability : IsProbabilityMeasure m0 := by
  constructor
  rw [m0_apply MeasurableSet.univ, Set.image_univ, Subtype.range_coe, Real.volume_Icc]
  norm_num

private noncomputable def rotReal (c x : ℝ) : ℝ :=
  if x < 1 then Int.fract (x + c) else x

private lemma rotReal_mem_J0 (c : ℝ) (x : J0) : rotReal c (x : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  unfold rotReal
  split_ifs with h
  · exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  · exact x.2

private noncomputable def rotJ (c : ℝ) (x : J0) : J0 :=
  ⟨rotReal c (x : ℝ), rotReal_mem_J0 c x⟩

private lemma fract_add_fract_cancel (a x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Int.fract (Int.fract (x + a) + (-a)) = x := by
  have h1 : Int.fract (x + a) + (-a) = x - (⌊x + a⌋ : ℝ) := by
    rw [Int.fract]; ring
  rw [h1, Int.fract_sub_intCast, Int.fract_eq_self.mpr ⟨hx0, hx1⟩]

private lemma rotJ_comp (c : ℝ) (x : J0) : rotJ (-c) (rotJ c x) = x := by
  apply Subtype.ext
  change rotReal (-c) (rotReal c (x : ℝ)) = (x : ℝ)
  unfold rotReal
  by_cases h : (x : ℝ) < 1
  · have hlt : Int.fract ((x : ℝ) + c) < 1 := Int.fract_lt_one _
    simp only [h, hlt, ↓reduceIte]
    exact fract_add_fract_cancel c (x : ℝ) x.2.1 h
  · simp only [h, ↓reduceIte]

private lemma rotJ_bijective (c : ℝ) : Function.Bijective (rotJ c) :=
  Function.bijective_iff_has_inverse.mpr ⟨rotJ (-c), rotJ_comp c, fun x => by
    simpa using rotJ_comp (-c) x⟩

private lemma measurable_rotJ (c : ℝ) : Measurable (rotJ c) := by
  apply Measurable.subtype_mk
  unfold rotReal
  refine Measurable.ite (measurableSet_lt measurable_subtype_coe measurable_const) ?_ measurable_subtype_coe
  exact Measurable.fract (measurable_subtype_coe.add measurable_const)

private lemma rotJ_measurePreserving (c : ℝ) : MeasurePreserving (rotJ c) m0 m0 := by
  refine ⟨measurable_rotJ c, ?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_rotJ c) hs, m0_apply (measurable_rotJ c hs), m0_apply hs]
  set A : Set ℝ := Subtype.val '' s
  have hA_meas : MeasurableSet A :=
    (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr hs
  have hA_sub : A ⊆ Set.Icc (0 : ℝ) 1 := by
    rintro _ ⟨y, _, rfl⟩; exact y.2
  have hpre_eq : (Subtype.val : J0 → ℝ) '' (rotJ c ⁻¹' s) =
      ((rotReal c ⁻¹' A) ∩ Set.Ico (0 : ℝ) 1) ∪ (A ∩ {(1 : ℝ)}) := by
    ext x
    constructor
    · rintro ⟨⟨y, hy⟩, hys, rfl⟩
      by_cases hlt : y < 1
      · left
        refine ⟨?_, hy.1, hlt⟩
        exact ⟨rotJ c ⟨y, hy⟩, hys, rfl⟩
      · right
        have hy1 : y = 1 := le_antisymm hy.2 (not_lt.mp hlt)
        subst hy1
        have hfix : rotJ c ⟨1, hy⟩ = ⟨1, hy⟩ := by
          apply Subtype.ext; simp [rotJ, rotReal]
        rw [Set.mem_preimage, hfix] at hys
        exact ⟨⟨⟨1, hy⟩, hys, rfl⟩, rfl⟩
    · rintro (⟨hxA, hx0, hx1⟩ | ⟨hxA, rfl⟩)
      · rcases hxA with ⟨y, hys, hy_eq⟩
        refine ⟨⟨x, hx0, hx1.le⟩, ?_, rfl⟩
        rw [Set.mem_preimage]
        have : rotJ c ⟨x, hx0, hx1.le⟩ = y := Subtype.ext hy_eq.symm
        rwa [this]
      · rcases hxA with ⟨y, hys, hy_eq⟩
        have hy1 : y = ⟨1, by norm_num⟩ := Subtype.ext hy_eq
        subst hy1
        refine ⟨⟨1, by norm_num⟩, ?_, rfl⟩
        have hfix : rotJ c ⟨1, by norm_num⟩ = ⟨1, by norm_num⟩ := by
          apply Subtype.ext; simp [rotJ, rotReal]
        rwa [Set.mem_preimage, hfix]
  have hA_eq : A = (A ∩ Set.Ico (0 : ℝ) 1) ∪ (A ∩ {(1 : ℝ)}) := by
    ext x
    constructor
    · intro hx
      have hxIcc := hA_sub hx
      by_cases hlt : x < 1
      · exact Or.inl ⟨hx, hxIcc.1, hlt⟩
      · exact Or.inr ⟨hx, le_antisymm hxIcc.2 (not_lt.mp hlt)⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hnull : volume (A ∩ {(1 : ℝ)}) = 0 :=
    measure_mono_null Set.inter_subset_right (by simp)
  rw [hpre_eq]
  have hdisj1 : Disjoint ((rotReal c ⁻¹' A) ∩ Set.Ico (0 : ℝ) 1) (A ∩ {(1 : ℝ)}) := by
    rw [Set.disjoint_left]
    rintro x ⟨_, _, hx1⟩ ⟨_, rfl⟩
    exact lt_irrefl 1 hx1
  have hdisj2 : Disjoint (A ∩ Set.Ico (0 : ℝ) 1) (A ∩ {(1 : ℝ)}) := by
    rw [Set.disjoint_left]
    rintro x ⟨_, _, hx1⟩ ⟨_, rfl⟩
    exact lt_irrefl 1 hx1
  rw [measure_union hdisj1 (hA_meas.inter (measurableSet_singleton 1)), hnull, add_zero]
  conv_rhs => rw [hA_eq, measure_union hdisj2 (hA_meas.inter (measurableSet_singleton 1)), hnull, add_zero]
  -- Split [0, 1) at 1 - a where a = Int.fract c
  set a : ℝ := Int.fract c
  have ha0 : 0 ≤ a := Int.fract_nonneg c
  have ha1 : a < 1 := Int.fract_lt_one c
  have hfract_c : ∀ x : ℝ, Int.fract (x + c) = Int.fract (x + a) := fun x => by
    have : x + c = (x + a) + (⌊c⌋ : ℝ) := by simp only [a, Int.fract]; ring
    rw [this, Int.fract_add_intCast]
  have hsplit_lhs : (rotReal c ⁻¹' A) ∩ Set.Ico (0 : ℝ) 1 =
      (((fun x : ℝ => x + a) ⁻¹' (A ∩ Set.Ico a 1)) ∩ Set.Ico 0 (1 - a)) ∪
      (((fun x : ℝ => x + (a - 1)) ⁻¹' (A ∩ Set.Ico 0 a)) ∩ Set.Ico (1 - a) 1) := by
    ext x
    constructor
    · rintro ⟨hxA, hx0, hx1⟩
      simp only [Set.mem_preimage, rotReal, hx1, ↓reduceIte, hfract_c] at hxA
      by_cases hxa : x < 1 - a
      · left
        have hf : Int.fract (x + a) = x + a := Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
        rw [hf] at hxA
        exact ⟨⟨hxA, by linarith, by linarith⟩, hx0, hxa⟩
      · right
        have hxa' : 1 - a ≤ x := not_lt.mp hxa
        have hf : Int.fract (x + a) = x + (a - 1) := by
          have : x + a = (x + (a - 1)) + (1 : ℤ) := by push_cast; ring
          rw [this, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
        rw [hf] at hxA
        exact ⟨⟨hxA, by linarith, by linarith⟩, hxa', hx1⟩
    · rintro (⟨⟨hxA, _, _⟩, hx0, hxa⟩ | ⟨⟨hxA, _, _⟩, hxa', hx1⟩)
      · refine ⟨?_, hx0, by linarith⟩
        simp only [Set.mem_preimage, rotReal, show x < 1 by linarith, ↓reduceIte, hfract_c]
        rwa [Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
      · refine ⟨?_, by linarith, hx1⟩
        simp only [Set.mem_preimage, rotReal, hx1, ↓reduceIte, hfract_c]
        have : x + a = (x + (a - 1)) + (1 : ℤ) := by push_cast; ring
        rwa [this, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
  have hpiece1 : ((fun x : ℝ => x + a) ⁻¹' (A ∩ Set.Ico a 1)) ∩ Set.Ico 0 (1 - a) =
      (fun x : ℝ => x + a) ⁻¹' (A ∩ Set.Ico a 1) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico, and_iff_left_iff_imp]
    rintro ⟨_, h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  have hpiece2 : ((fun x : ℝ => x + (a - 1)) ⁻¹' (A ∩ Set.Ico 0 a)) ∩ Set.Ico (1 - a) 1 =
      (fun x : ℝ => x + (a - 1)) ⁻¹' (A ∩ Set.Ico 0 a) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico, and_iff_left_iff_imp]
    rintro ⟨_, h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  have hdisj_p : Disjoint (((fun x : ℝ => x + a) ⁻¹' (A ∩ Set.Ico a 1)) ∩ Set.Ico 0 (1 - a))
      (((fun x : ℝ => x + (a - 1)) ⁻¹' (A ∩ Set.Ico 0 a)) ∩ Set.Ico (1 - a) 1) := by
    rw [Set.disjoint_left]
    rintro x ⟨_, _, h1⟩ ⟨_, h2, _⟩
    linarith
  have hsplit_rhs : A ∩ Set.Ico (0 : ℝ) 1 = (A ∩ Set.Ico a 1) ∪ (A ∩ Set.Ico 0 a) := by
    ext x
    constructor
    · rintro ⟨hxA, hx0, hx1⟩
      by_cases hxa : a ≤ x
      · exact Or.inl ⟨hxA, hxa, hx1⟩
      · exact Or.inr ⟨hxA, hx0, not_le.mp hxa⟩
    · rintro (⟨hxA, h1, h2⟩ | ⟨hxA, h1, h2⟩)
      · exact ⟨hxA, by linarith, h2⟩
      · exact ⟨hxA, h1, by linarith⟩
  have hdisj_r : Disjoint (A ∩ Set.Ico a 1) (A ∩ Set.Ico 0 a) := by
    rw [Set.disjoint_left]
    rintro x ⟨_, h1, _⟩ ⟨_, _, h2⟩
    linarith
  rw [hsplit_lhs, measure_union hdisj_p
    (((measurable_id.add_const _ (hA_meas.inter measurableSet_Ico))).inter measurableSet_Ico),
    hpiece1, hpiece2, measure_preimage_add_right, measure_preimage_add_right,
    hsplit_rhs, measure_union hdisj_r (hA_meas.inter measurableSet_Ico)]

private noncomputable def shearJ (k : ℕ) (p : J0 × J0) : J0 × J0 :=
  if (p.1 : ℝ) < 1 then (p.1, rotJ ((k : ℝ) * (p.1 : ℝ)) p.2) else p

private noncomputable def shearJInv (k : ℕ) (p : J0 × J0) : J0 × J0 :=
  if (p.1 : ℝ) < 1 then (p.1, rotJ (-((k : ℝ) * (p.1 : ℝ))) p.2) else p

private lemma shearJ_bijective (k : ℕ) : Function.Bijective (shearJ k) := by
  rw [Function.bijective_iff_has_inverse]
  refine ⟨shearJInv k, ?_, ?_⟩
  · intro p
    unfold shearJ shearJInv
    by_cases h : (p.1 : ℝ) < 1
    · simp only [h, ↓reduceIte, rotJ_comp]
    · simp only [h, ↓reduceIte]
  · intro p
    unfold shearJ shearJInv
    by_cases h : (p.1 : ℝ) < 1
    · simp only [h, ↓reduceIte]
      have := rotJ_comp (-((k : ℝ) * (p.1 : ℝ))) p.2
      exact Prod.ext rfl (by simpa using this)
    · simp only [h, ↓reduceIte]

private lemma measurable_shearJ (k : ℕ) : Measurable (shearJ k) := by
  unfold shearJ
  refine Measurable.ite (measurableSet_lt (measurable_subtype_coe.comp measurable_fst) measurable_const)
    ?_ measurable_id
  refine measurable_fst.prodMk ?_
  apply Measurable.subtype_mk
  unfold rotReal
  refine Measurable.ite (measurableSet_lt (measurable_subtype_coe.comp measurable_snd) measurable_const)
    ?_ (measurable_subtype_coe.comp measurable_snd)
  exact Measurable.fract
    ((measurable_subtype_coe.comp measurable_snd).add
      (measurable_const.mul (measurable_subtype_coe.comp measurable_fst)))

private lemma shearJ_measurePreserving (k : ℕ) : MeasurePreserving (shearJ k) μ0 μ0 := by
  have : IsProbabilityMeasure m0 := m0_isProbability
  refine ⟨measurable_shearJ k, ?_⟩
  ext A hA
  rw [Measure.map_apply (measurable_shearJ k) hA,
    Measure.prod_apply (measurable_shearJ k hA), Measure.prod_apply hA]
  refine lintegral_congr fun x => ?_
  by_cases h : (x : ℝ) < 1
  · have hsec : Prod.mk x ⁻¹' (shearJ k ⁻¹' A) = rotJ ((k : ℝ) * (x : ℝ)) ⁻¹' (Prod.mk x ⁻¹' A) := by
      ext y
      simp only [Set.mem_preimage, shearJ, h, ↓reduceIte]
    rw [hsec]
    exact (rotJ_measurePreserving ((k : ℝ) * (x : ℝ))).measure_preimage
      (measurable_prodMk_left hA).nullMeasurableSet
  · have hsec : Prod.mk x ⁻¹' (shearJ k ⁻¹' A) = Prod.mk x ⁻¹' A := by
      ext y
      simp only [Set.mem_preimage, shearJ, h, ↓reduceIte]
    rw [hsec]

private noncomputable def mapF (k : ℕ) (p : J0 × J0) : J0 × J0 :=
  shearJ k (Prod.swap p)

private lemma mapF_bijective (k : ℕ) : Function.Bijective (mapF k) :=
  (shearJ_bijective k).comp (Equiv.prodComm J0 J0).bijective

private lemma mapF_measurePreserving (k : ℕ) : MeasurePreserving (mapF k) μ0 μ0 := by
  have : IsProbabilityMeasure m0 := m0_isProbability
  exact (shearJ_measurePreserving k).comp Measure.measurePreserving_swap

private lemma mapF_inv_eq {k : ℕ} {x y : J0} (hx : (x : ℝ) < 1) :
    mapF k (rotJ (-((k : ℝ) * (x : ℝ))) y, x) = (x, y) := by
  unfold mapF shearJ
  simp only [Prod.swap_prod_mk, hx, ↓reduceIte]
  ext
  · rfl
  · have := rotJ_comp (-((k : ℝ) * (x : ℝ))) y
    simpa using congrArg Subtype.val this

private lemma exists_good_nat (P : Finset (ℚ × ℚ)) :
    ∃ k : ℕ, ∀ p₁ ∈ insert (0, 0) P, ∀ p₂ ∈ insert (0, 0) P,
      p₁.2 - (k : ℚ) * p₁.1 = p₂.2 - (k : ℚ) * p₂.1 → p₁ = p₂ := by
  classical
  let Q := insert ((0 : ℚ), (0 : ℚ)) P
  let bad : Finset ℚ := (Q ×ˢ Q).image (fun pq => (pq.1.2 - pq.2.2) / (pq.1.1 - pq.2.1))
  have hinf : (Set.range (Nat.cast : ℕ → ℚ)).Infinite :=
    Set.infinite_range_of_injective Nat.cast_injective
  obtain ⟨q, ⟨k, rfl⟩, hk_not⟩ := (hinf.sdiff (bad.finite_toSet)).nonempty
  refine ⟨k, fun p₁ hp₁ p₂ hp₂ heq => ?_⟩
  by_cases h1 : p₁.1 = p₂.1
  · ext
    · exact h1
    · rw [h1] at heq; linarith
  · exfalso
    have hdiff : p₁.1 - p₂.1 ≠ 0 := sub_ne_zero.mpr h1
    have hk_eq : (k : ℚ) = (p₁.2 - p₂.2) / (p₁.1 - p₂.1) := by
      rw [eq_div_iff hdiff]
      linarith
    apply hk_not
    rw [Finset.mem_coe, Finset.mem_image]
    exact ⟨(p₁, p₂), Finset.mem_product.mpr ⟨hp₁, hp₂⟩, hk_eq.symm⟩

lemma solution_aux :
    let J := Set.Icc (0 : ℝ) 1
    let m : Measure J := Measure.comap (fun x : J => (x : ℝ)) (volume : Measure ℝ)
    let μ := m.prod m
    ¬ (∀ (K : ℕ → J → J) (f : ℕ → (J × J) → J × J),
        (∀ n, Function.Bijective (f n) ∧ MeasurePreserving (f n) μ μ) →
        ∀ S : Set (J × J), NullMeasurableSet S μ →
          S ⊆ (⋃ n : ℕ, (f n) '' (Set.range (fun x : J => (x, K n x)))) →
          μ S = 0) := by
  intro J m μ hall
  classical
  have : IsProbabilityMeasure m0 := m0_isProbability
  let B := Module.Basis.ofVectorSpace ℚ ℝ
  let Pof : ℝ → ℝ → Finset (ℚ × ℚ) := fun x y =>
    ((B.repr x).support ∪ (B.repr y).support).image (fun b => (B.repr x b, B.repr y b))
  let Idx := { t : Finset (ℚ × ℚ) × ℕ × ℤ //
    ∀ p₁ ∈ insert ((0 : ℚ), (0 : ℚ)) t.1, ∀ p₂ ∈ insert ((0 : ℚ), (0 : ℚ)) t.1,
      p₁.2 - (t.2.1 : ℚ) * p₁.1 = p₂.2 - (t.2.1 : ℚ) * p₂.1 → p₁ = p₂ }
  have hIdx_ne : Nonempty Idx :=
    ⟨⟨(∅, 0, 0), fun p₁ hp₁ p₂ hp₂ _ => by
      simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hp₁ hp₂
      rw [hp₁, hp₂]⟩⟩
  obtain ⟨e, he_surj⟩ := exists_surjective_nat Idx
  let f : ℕ → (J0 × J0) → J0 × J0 := fun n => mapF (e n).1.2.1
  let Cell : ℕ → Set (J0 × J0) := fun n =>
    { p : J0 × J0 | (p.1 : ℝ) < 1 ∧ (p.2 : ℝ) < 1 ∧
      Pof (p.1 : ℝ) (p.2 : ℝ) = (e n).1.1 ∧
      ⌊(p.2 : ℝ) - ((e n).1.2.1 : ℝ) * (p.1 : ℝ)⌋ = (e n).1.2.2 }
  have huniq : ∀ (n : ℕ) (p₁ p₂ : J0 × J0), p₁ ∈ Cell n → p₂ ∈ Cell n →
      rotJ (-(((e n).1.2.1 : ℝ) * (p₁.1 : ℝ))) p₁.2 =
      rotJ (-(((e n).1.2.1 : ℝ) * (p₂.1 : ℝ))) p₂.2 → p₁ = p₂ := by
    intro n p₁ p₂ hp₁ hp₂ hrot
    rcases hp₁ with ⟨hx1, hy1, hP1, hm1⟩
    rcases hp₂ with ⟨hx2, hy2, hP2, hm2⟩
    set k : ℕ := (e n).1.2.1
    have hfr_eq : Int.fract ((p₁.2 : ℝ) - (k : ℝ) * (p₁.1 : ℝ)) =
        Int.fract ((p₂.2 : ℝ) - (k : ℝ) * (p₂.1 : ℝ)) := by
      have hval := congrArg Subtype.val hrot
      simp only [rotJ, rotReal, hy1, hy2, ↓reduceIte] at hval
      simpa [sub_eq_add_neg] using hval
    have hlin_eq : (p₁.2 : ℝ) - (k : ℝ) * (p₁.1 : ℝ) = (p₂.2 : ℝ) - (k : ℝ) * (p₂.1 : ℝ) := by
      have h1 : (p₁.2 : ℝ) - (k : ℝ) * (p₁.1 : ℝ) =
          (⌊(p₁.2 : ℝ) - (k : ℝ) * (p₁.1 : ℝ)⌋ : ℝ) + Int.fract ((p₁.2 : ℝ) - (k : ℝ) * (p₁.1 : ℝ)) :=
        (Int.floor_add_fract _).symm
      have h2 : (p₂.2 : ℝ) - (k : ℝ) * (p₂.1 : ℝ) =
          (⌊(p₂.2 : ℝ) - (k : ℝ) * (p₂.1 : ℝ)⌋ : ℝ) + Int.fract ((p₂.2 : ℝ) - (k : ℝ) * (p₂.1 : ℝ)) :=
        (Int.floor_add_fract _).symm
      rw [h1, h2, hm1, hm2, hfr_eq]
    have hsmul : ∀ r : ℝ, (k : ℝ) * r = (k : ℚ) • r := fun r => by
      rw [Rat.smul_def]; push_cast; rfl
    have hrepr_eq : ∀ b,
        B.repr (p₁.2 : ℝ) b - (k : ℚ) * B.repr (p₁.1 : ℝ) b =
        B.repr (p₂.2 : ℝ) b - (k : ℚ) * B.repr (p₂.1 : ℝ) b := by
      intro b
      have hlin' : (p₁.2 : ℝ) - (k : ℚ) • (p₁.1 : ℝ) = (p₂.2 : ℝ) - (k : ℚ) • (p₂.1 : ℝ) := by
        simpa only [hsmul] using hlin_eq
      have h := congrArg (fun r => B.repr r b) hlin'
      simpa only [map_sub, map_smul, Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul] using h
    have hmem_P : ∀ (x y : ℝ) b, (B.repr x b, B.repr y b) ∈ insert ((0 : ℚ), (0 : ℚ)) (Pof x y) := by
      intro x y b
      by_cases hb : b ∈ (B.repr x).support ∪ (B.repr y).support
      · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨b, hb, rfl⟩)
      · rw [Finset.mem_union, not_or, Finsupp.mem_support_iff, Finsupp.mem_support_iff,
          not_not, not_not] at hb
        rw [hb.1, hb.2]
        exact Finset.mem_insert_self _ _
    have hcoord : ∀ b, B.repr (p₁.1 : ℝ) b = B.repr (p₂.1 : ℝ) b ∧
        B.repr (p₁.2 : ℝ) b = B.repr (p₂.2 : ℝ) b := by
      intro b
      have h1 := hmem_P (p₁.1 : ℝ) (p₁.2 : ℝ) b
      have h2 := hmem_P (p₂.1 : ℝ) (p₂.2 : ℝ) b
      rw [hP1] at h1
      rw [hP2] at h2
      have hpair := (e n).2 _ h1 _ h2 (hrepr_eq b)
      exact ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩
    have hx_eq : (p₁.1 : ℝ) = (p₂.1 : ℝ) :=
      B.repr.injective (Finsupp.ext fun b => (hcoord b).1)
    have hy_eq : (p₁.2 : ℝ) = (p₂.2 : ℝ) :=
      B.repr.injective (Finsupp.ext fun b => (hcoord b).2)
    exact Prod.ext (Subtype.ext hx_eq) (Subtype.ext hy_eq)
  let zeroJ : J0 := ⟨0, by norm_num⟩
  let K : ℕ → J0 → J0 := fun n u =>
    if h : ∃ p ∈ Cell n, rotJ (-(((e n).1.2.1 : ℝ) * (p.1 : ℝ))) p.2 = u
    then (Classical.choose h).1
    else zeroJ
  let S : Set (J0 × J0) := { x : J0 | (x : ℝ) < 1 } ×ˢ { x : J0 | (x : ℝ) < 1 }
  have hS_meas : MeasurableSet S :=
    (measurableSet_lt measurable_subtype_coe measurable_const).prod
      (measurableSet_lt measurable_subtype_coe measurable_const)
  have hS_sub : S ⊆ ⋃ n : ℕ, (f n) '' Set.range (fun x : J0 => (x, K n x)) := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    obtain ⟨k, hk⟩ := exists_good_nat (Pof (x : ℝ) (y : ℝ))
    let idx : Idx := ⟨(Pof (x : ℝ) (y : ℝ), k, ⌊(y : ℝ) - (k : ℝ) * (x : ℝ)⌋), hk⟩
    obtain ⟨n, hn⟩ := he_surj idx
    rw [Set.mem_iUnion]
    refine ⟨n, ?_⟩
    have hcell : (x, y) ∈ Cell n := by
      refine ⟨hx, hy, ?_, ?_⟩
      · simp only [hn, idx]
      · simp only [hn, idx]
    let u : J0 := rotJ (-(((e n).1.2.1 : ℝ) * (x : ℝ))) y
    have hex : ∃ p ∈ Cell n, rotJ (-(((e n).1.2.1 : ℝ) * (p.1 : ℝ))) p.2 = u :=
      ⟨(x, y), hcell, rfl⟩
    have hch : Classical.choose hex = (x, y) :=
      huniq n (Classical.choose hex) (x, y) (Classical.choose_spec hex).1 hcell
        (Classical.choose_spec hex).2
    have hKu : K n u = x := by
      simp only [K, dif_pos hex, hch]
    refine ⟨(u, K n u), ⟨u, rfl⟩, ?_⟩
    rw [hKu]
    exact mapF_inv_eq hx
  have hμS_zero : μ0 S = 0 :=
    hall K f (fun n => ⟨mapF_bijective _, mapF_measurePreserving _⟩) S hS_meas.nullMeasurableSet hS_sub
  have hμS_one : μ0 S = 1 := by
    rw [Measure.prod_prod]
    have hm_lt : m0 { x : J0 | (x : ℝ) < 1 } = 1 := by
      rw [m0_apply (measurableSet_lt measurable_subtype_coe measurable_const)]
      have him : (Subtype.val : J0 → ℝ) '' { x : J0 | (x : ℝ) < 1 } = Set.Ico (0 : ℝ) 1 := by
        ext r
        simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_Ico, Subtype.exists]
        constructor
        · rintro ⟨a, ha, hlt, rfl⟩; exact ⟨ha.1, hlt⟩
        · rintro ⟨h0, h1⟩; exact ⟨r, ⟨h0, h1.le⟩, h1, rfl⟩
      rw [him, Real.volume_Ico]
      norm_num
    rw [hm_lt, mul_one]
  rw [hμS_one] at hμS_zero
  exact one_ne_zero hμS_zero

end OMA.S_mo_272639

theorem OMA.solution : type_of% @OMA.S_mo_272639.main := OMA.S_mo_272639.solution_aux
