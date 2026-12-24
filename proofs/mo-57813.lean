import OMAStatements.S_mo_57813

open OMA.S_mo_57813

namespace OMA.P_mo_57813

open MeasureTheory Set

noncomputable def G (t : ℝ) : ℝ → ℝ := fun x => if t ≤ x then 1 else 0

def F : ℝ → ℝ := fun x => min x 1 - min x 0

def U1 : Set (ℝ → ℝ) :=
  {g | (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧ Monotone g ∧ ∃ a η, 0 < η ∧ ∀ x < a, g x + η ≤ g a}

lemma G_mem (t : ℝ) : G t ∈ U1 := by
  refine ⟨fun x => ?_, fun x y hxy => ?_, t, 1, one_pos, fun x hx => ?_⟩
  · unfold G; split_ifs <;> norm_num
  · unfold G
    split_ifs with h1 h2 h2
    all_goals first | exact absurd (h1.trans hxy) h2 | norm_num
  · simp [G, not_le.mpr hx]

lemma F_lip (x a : ℝ) (h : x ≤ a) : F a - F x ≤ a - x := by
  unfold F; simp only [min_def]; split_ifs <;> linarith

lemma F_not : F ∉ U1 := by
  rintro ⟨-, -, a, η, hη, h⟩
  have h1 := h (a - η / 2) (by linarith)
  have h2 := F_lip (a - η / 2) a (by linarith)
  linarith

lemma U1_cc : CountablyConvex U1 := by
  intro x c hx hc0 hc
  have hsum : ∀ z, Summable (fun i => c i * x i z) := fun z =>
    Summable.of_nonneg_of_le (fun i => mul_nonneg (hc0 i) ((hx i).1 z).1)
      (fun i => mul_le_of_le_one_right (hc0 i) ((hx i).1 z).2) hc.summable
  refine ⟨fun z => ∑' i, c i * x i z, ⟨fun z => ⟨tsum_nonneg fun i =>
    mul_nonneg (hc0 i) ((hx i).1 z).1, hasSum_le (fun i => mul_le_of_le_one_right (hc0 i)
      ((hx i).1 z).2) (hsum z).hasSum hc⟩, fun a b hab => hasSum_le (fun i =>
      mul_le_mul_of_nonneg_left ((hx i).2.1 hab) (hc0 i)) (hsum a).hasSum (hsum b).hasSum, ?_⟩,
    Pi.hasSum.2 fun z => by simpa using (hsum z).hasSum⟩
  obtain ⟨j0, hj0⟩ : ∃ j, 0 < c j := by
    by_contra h
    push_neg at h
    have : c = 0 := funext fun i => le_antisymm (h i) (hc0 i)
    rw [this] at hc
    exact zero_ne_one (hasSum_zero.unique hc)
  obtain ⟨a, η, hη, hjump⟩ := (hx j0).2.2
  refine ⟨a, c j0 * η, mul_pos hj0 hη, fun z hz => ?_⟩
  have h1 : HasSum (fun i => c i * x i z + if i = j0 then c j0 * η else 0)
      ((∑' i, c i * x i z) + c j0 * η) := (hsum z).hasSum.add (hasSum_ite_eq j0 _)
  refine hasSum_le (fun i => ?_) h1 (hsum a).hasSum
  by_cases hi : i = j0
  · subst hi
    simp only [eq_self_iff_true, ↓reduceIte, if_true]
    have := mul_le_mul_of_nonneg_left (hjump z hz) (hc0 i)
    linarith
  · simp only [if_neg hi, add_zero]
    exact mul_le_mul_of_nonneg_left ((hx i).2.1 hz.le) (hc0 i)

lemma near {V : Set (ℝ → ℝ)} {f : ℝ → ℝ} (hV : V ∈ nhds f) :
    ∃ ε > 0, ∀ g : ℝ → ℝ, (∀ x, |g x - f x| < ε) → g ∈ V := by
  rw [nhds_pi, Filter.mem_pi] at hV
  obtain ⟨I, hI, t, ht, hsub⟩ := hV
  have : ∀ᶠ ε in nhdsWithin (0:ℝ) (Ioi 0), ∀ i ∈ I, ∀ y : ℝ, |y - f i| < ε → y ∈ t i := by
    rw [Filter.eventually_all_finite hI]
    intro i _
    obtain ⟨e, he, hb⟩ := Metric.mem_nhds_iff.mp (ht i)
    filter_upwards [(eventually_lt_nhds he).filter_mono nhdsWithin_le_nhds] with ε hε y hy
    apply hb
    rw [Metric.mem_ball, Real.dist_eq]
    linarith
  obtain ⟨ε, hε, hpos⟩ := (this.and self_mem_nhdsWithin).exists
  exact ⟨ε, hpos, fun g hg => hsub fun i hi => hε i hi _ (hg i)⟩

lemma G_int : HasRInt G F := by
  intro V hV
  obtain ⟨ε, hε, hsub⟩ := near hV
  refine ⟨ε / 2, by positivity, fun k t s h0 hk hts => hsub _ fun x => ?_⟩
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  have hup : ∑ i ∈ Finset.range k, (t (i + 1) - t i) * G (s i) x ≤ F (x + ε / 2) := by
    have e := Finset.sum_range_sub (fun i => min (x + ε / 2) (t i)) k
    simp only [h0, hk] at e
    unfold F; rw [← e]
    refine Finset.sum_le_sum fun i hi => ?_
    obtain ⟨h1, h2, h3⟩ := hts i (Finset.mem_range.mp hi)
    unfold G
    split_ifs with hs
    · rw [mul_one]; simp only [min_def]; split_ifs <;> linarith
    · rw [mul_zero]; simp only [min_def]; split_ifs <;> linarith
  have hlo : F (x - ε / 2) ≤ ∑ i ∈ Finset.range k, (t (i + 1) - t i) * G (s i) x := by
    have e := Finset.sum_range_sub (fun i => min (x - ε / 2) (t i)) k
    simp only [h0, hk] at e
    unfold F; rw [← e]
    refine Finset.sum_le_sum fun i hi => ?_
    obtain ⟨h1, h2, h3⟩ := hts i (Finset.mem_range.mp hi)
    unfold G
    split_ifs with hs
    · rw [mul_one]; simp only [min_def]; split_ifs <;> linarith
    · rw [mul_zero]; push_neg at hs; simp only [min_def]; split_ifs <;> linarith
  have l1 := F_lip x (x + ε / 2) (by linarith)
  have l2 := F_lip (x - ε / 2) x (by linarith)
  rw [abs_sub_lt_iff]
  constructor <;> linarith

theorem part1 : ¬ ∀ (E : Type) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
    (U : Set E) (γ : ℝ → E) (y : E),
    CountablyConvex U → HasRInt γ y → (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ U) → y ∈ U := by
  intro h
  exact F_not (h (ℝ → ℝ) U1 G F U1_cc G_int (fun t _ => G_mem t))

lemma mesh_le (j N : ℕ) : (j : ℝ) / N ≤ ((j : ℝ) + 1) / N := by
  gcongr <;> linarith

lemma sub01 {j N : ℕ} (hj : j < N) : Icc ((j : ℝ) / N) (((j : ℝ) + 1) / N) ⊆ Icc 0 1 := by
  intro u hu
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt hj
  constructor
  · exact le_trans (by positivity) hu.1
  · refine hu.2.trans ?_
    rw [div_le_one hNpos]
    have : j + 1 ≤ N := hj
    exact_mod_cast this

lemma cover {N : ℕ} (hN : 0 < N) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ∃ j : ℕ, j < N ∧ u ∈ Icc ((j : ℝ) / N) (((j : ℝ) + 1) / N) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  rcases eq_or_lt_of_le hu.2 with h1 | h1
  · refine ⟨N - 1, by omega, ?_, ?_⟩
    · rw [h1, div_le_one hNpos]
      have : ((N - 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 1
      exact this
    · rw [h1, le_div_iff₀ hNpos, Nat.cast_sub (by omega)]
      simp
  · have h0 : 0 ≤ u * N := by nlinarith [hu.1]
    refine ⟨⌊u * N⌋₊, ?_, ?_, ?_⟩
    · rw [Nat.floor_lt h0]; nlinarith
    · rw [div_le_iff₀ hNpos]; exact Nat.floor_le h0
    · rw [le_div_iff₀ hNpos]; exact (Nat.lt_floor_add_one _).le

lemma key (f : ℝ → ℝ) {c : ℝ} (hc : 0 < c) (A : Set ℝ) (hA : A ⊆ Icc 0 1)
    (hAf : ∀ u ∈ A, c ≤ f u) {N : ℕ} (hN : 0 < N)
    (hpos : ∀ j : ℕ, j < N → ∃ u ∈ Icc ((j : ℝ) / N) (((j : ℝ) + 1) / N), 0 ≤ f u) :
    ∃ s : ℕ → ℝ, (∀ j : ℕ, j < N → s j ∈ Icc ((j : ℝ) / N) (((j : ℝ) + 1) / N)) ∧
      c * (volume A).toReal ≤ ∑ j ∈ Finset.range N, (1 / (N : ℝ)) * f (s j) := by
  classical
  let s : ℕ → ℝ := fun j =>
    if h : ∃ u ∈ A, u ∈ Icc ((j : ℝ) / N) (((j : ℝ) + 1) / N) then h.choose
    else if h' : ∃ u ∈ Icc ((j : ℝ) / N) (((j : ℝ) + 1) / N), 0 ≤ f u then h'.choose else 0
  have hs1 : ∀ j : ℕ, (h : ∃ u ∈ A, u ∈ Icc ((j : ℝ) / N) (((j : ℝ) + 1) / N)) →
      s j ∈ A ∧ s j ∈ Icc ((j : ℝ) / N) (((j : ℝ) + 1) / N) := by
    intro j h
    simp only [s, dif_pos h]
    exact h.choose_spec
  have hs2 : ∀ j : ℕ, j < N → ¬ (∃ u ∈ A, u ∈ Icc ((j : ℝ) / N) (((j : ℝ) + 1) / N)) →
      s j ∈ Icc ((j : ℝ) / N) (((j : ℝ) + 1) / N) ∧ 0 ≤ f (s j) := by
    intro j hj h
    simp only [s, dif_neg h, dif_pos (hpos j hj)]
    exact (hpos j hj).choose_spec
  refine ⟨s, fun j hj => ?_, ?_⟩
  · by_cases h : ∃ u ∈ A, u ∈ Icc ((j : ℝ) / N) (((j : ℝ) + 1) / N)
    · exact (hs1 j h).2
    · exact (hs2 j hj h).1
  set B := (Finset.range N).filter (fun j : ℕ => ∃ u ∈ A, u ∈ Icc ((j : ℝ) / N) (((j : ℝ) + 1) / N))
    with hB
  have hcov : A ⊆ ⋃ (j : ℕ) (_ : j ∈ B), Icc ((j : ℝ) / N) (((j : ℝ) + 1) / N) := by
    intro u hu
    obtain ⟨j, hj, hj'⟩ := cover hN (hA hu)
    exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, u, hu, hj'⟩) hj'
  have hvol : volume A ≤ ENNReal.ofReal (∑ j ∈ B, (1 / (N : ℝ))) := by
    calc volume A ≤ volume (⋃ (j : ℕ) (_ : j ∈ B), Icc ((j : ℝ) / N) (((j : ℝ) + 1) / N)) := measure_mono hcov
      _ ≤ ∑ j ∈ B, volume (Icc ((j : ℝ) / N) (((j : ℝ) + 1) / N)) :=
          measure_biUnion_finset_le _ _
      _ = ∑ j ∈ B, ENNReal.ofReal (1 / (N : ℝ)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Real.volume_Icc]; congr 1; ring
      _ = ENNReal.ofReal (∑ j ∈ B, (1 / (N : ℝ))) :=
          (ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity)).symm
  have h1 : (volume A).toReal ≤ ∑ j ∈ B, (1 / (N : ℝ)) :=
    ENNReal.toReal_le_of_le_ofReal (Finset.sum_nonneg fun j _ => by positivity) hvol
  calc c * (volume A).toReal ≤ c * ∑ j ∈ B, (1 / (N : ℝ)) := mul_le_mul_of_nonneg_left h1 hc.le
    _ = ∑ j ∈ B, (1 / (N : ℝ)) * c := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ ∑ j ∈ B, (1 / (N : ℝ)) * f (s j) := Finset.sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_left (hAf _ (hs1 j (Finset.mem_filter.mp hj).2).1) (by positivity)
    _ ≤ ∑ j ∈ Finset.range N, (1 / (N : ℝ)) * f (s j) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j hj hjB => ?_
        have hP : ¬ (∃ u ∈ A, u ∈ Icc ((j : ℝ) / N) (((j : ℝ) + 1) / N)) :=
          fun h => hjB (Finset.mem_filter.mpr ⟨hj, h⟩)
        exact mul_nonneg (by positivity) (hs2 j (Finset.mem_range.mp hj) hP).2

lemma proj {γ : ℝ → (ℕ → ℝ)} (h : HasRInt γ 0) (i : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ s : ℕ → ℝ, (∀ j : ℕ, j < N → s j ∈ Icc ((j : ℝ) / N) (((j : ℝ) + 1) / N)) →
      |∑ j ∈ Finset.range N, (1 / (N : ℝ)) * γ (s j) i| < ε := by
  have hV : {x : ℕ → ℝ | |x i| < ε} ∈ nhds (0 : ℕ → ℝ) :=
    IsOpen.mem_nhds (isOpen_lt (continuous_abs.comp (continuous_apply i)) continuous_const)
      (by simpa using hε)
  obtain ⟨δ, hδ, hR⟩ := h _ hV
  set N := ⌈1 / δ⌉₊ + 1 with hNdef
  have hNpos : (0 : ℝ) < N := by positivity
  have hN : 1 / δ < (N : ℝ) := by
    have := Nat.le_ceil (1 / δ); rw [hNdef]; push_cast; linarith
  rw [div_lt_iff₀ hδ] at hN
  have ht : ∀ j : ℕ, ((j + 1 : ℕ) : ℝ) / N - (j : ℝ) / N = 1 / N := by
    intro j; push_cast; ring
  refine ⟨N, by omega, fun s hs => ?_⟩
  have := hR N (fun j => (j : ℝ) / N) s (by simp) (by simp [hNpos.ne'])
    (fun j hj => ⟨(hs j hj).1, ?_, ?_⟩)
  · simp only [Set.mem_ofPred_eq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ht] at this
    exact this
  · show s j ≤ ((j + 1 : ℕ) : ℝ) / N
    push_cast; exact (hs j hj).2
  · show ((j + 1 : ℕ) : ℝ) / N - (j : ℝ) / N < δ
    rw [ht, div_lt_iff₀ hNpos]; linarith

theorem part2 : ¬ ∃ γ : ℝ → (ℕ → ℝ), (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ U2) ∧ HasRInt γ 0 := by
  rintro ⟨γ, hU, hR⟩
  have null : ∀ (i : ℕ) (c : ℝ), 0 < c →
      (∀ j N : ℕ, j < N → ∃ u ∈ Icc ((j : ℝ) / N) (((j : ℝ) + 1) / N), 0 ≤ γ u i) →
      volume {t | t ∈ Icc (0 : ℝ) 1 ∧ c ≤ γ t i} = 0 := by
    intro i c hc hpos
    by_contra hne
    have hfin : volume {t | t ∈ Icc (0 : ℝ) 1 ∧ c ≤ γ t i} ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp [Real.volume_Icc]) (measure_mono (fun t ht => ht.1) :
        volume {t | t ∈ Icc (0 : ℝ) 1 ∧ c ≤ γ t i} ≤ volume (Icc (0 : ℝ) 1))
    have hpos' := ENNReal.toReal_pos hne hfin
    obtain ⟨N, hN, hRN⟩ := proj hR i (mul_pos hc hpos')
    obtain ⟨s, hs, hle⟩ := key (fun u => γ u i) hc {t | t ∈ Icc (0 : ℝ) 1 ∧ c ≤ γ t i}
      (fun t ht => ht.1) (fun u hu => hu.2) hN (fun j hj => hpos j N hj)
    have h1 := hRN s hs
    have h2 := le_abs_self (∑ j ∈ Finset.range N, (1 / (N : ℝ)) * γ (s j) i)
    linarith
  have hcoord : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, 0 ≤ γ t (i + 1) := by
    intro t ht i
    obtain ⟨s, hs, -, -, -, -, h⟩ := hU t ht
    rw [h]; exact (hs _).1
  have ha : ∀ i, ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), γ t (i + 1) = 0 := by
    intro i
    rw [ae_restrict_iff' measurableSet_Icc, ae_iff]
    have hsub : {t | ¬ (t ∈ Icc (0 : ℝ) 1 → γ t (i + 1) = 0)} ⊆
        ⋃ m : ℕ, {t | t ∈ Icc (0 : ℝ) 1 ∧ 1 / ((m : ℝ) + 1) ≤ γ t (i + 1)} := by
      intro t ht
      simp only [Set.mem_ofPred_eq, Classical.not_imp] at ht
      obtain ⟨ht1, ht2⟩ := ht
      have hp : 0 < γ t (i + 1) := lt_of_le_of_ne (hcoord t ht1 i) (Ne.symm ht2)
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hp
      exact Set.mem_iUnion.mpr ⟨m, ht1, hm.le⟩
    refine measure_mono_null hsub (measure_iUnion_null fun m => null (i + 1) _ (by positivity) ?_)
    intro j N hj
    exact ⟨(j : ℝ) / N, ⟨le_rfl, mesh_le j N⟩,
      hcoord _ (sub01 hj ⟨le_rfl, mesh_le j N⟩) i⟩
  have hb : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), 0 < γ t 0 := by
    filter_upwards [ae_all_iff.mpr ha, ae_restrict_mem measurableSet_Icc] with t h ht
    obtain ⟨s, hs, hsum, hpos, hle, h0, hi⟩ := hU t ht
    have hz : ∀ i, s (i + 1) = 0 := fun i => (hi i).symm.trans (h i)
    have h1 : ∑' i, s (i + 1) = 0 := by simp [hz]
    rw [h0, h1, sub_zero]
    rw [hsum.tsum_eq_zero_add, h1, add_zero] at hpos
    exact hpos
  have hbad : volume {t | t ∈ Icc (0 : ℝ) 1 ∧ ¬ 0 < γ t 0} = 0 := by
    rw [ae_restrict_iff' measurableSet_Icc, ae_iff] at hb
    refine measure_mono_null (fun t ht => ?_) hb
    simp only [Set.mem_ofPred_eq, Classical.not_imp]
    exact ht
  have hpos0 : ∀ j N : ℕ, j < N → ∃ u ∈ Icc ((j : ℝ) / N) (((j : ℝ) + 1) / N), 0 ≤ γ u 0 := by
    intro j N hj
    by_contra hcon
    push_neg at hcon
    have hsub : Icc ((j : ℝ) / N) (((j : ℝ) + 1) / N) ⊆ {t | t ∈ Icc (0 : ℝ) 1 ∧ ¬ 0 < γ t 0} :=
      fun u hu => ⟨sub01 hj hu, not_lt.mpr (hcon u hu).le⟩
    have h1 := measure_mono_null hsub hbad
    rw [Real.volume_Icc, ENNReal.ofReal_eq_zero] at h1
    have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt hj
    have h2 : ((j : ℝ) + 1) / N - j / N = 1 / N := by ring
    have h3 : (0 : ℝ) < 1 / N := by positivity
    linarith
  have hm : ∃ m : ℕ, volume {t | t ∈ Icc (0 : ℝ) 1 ∧ 1 / ((m : ℝ) + 1) ≤ γ t 0} ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have hsub : Icc (0 : ℝ) 1 ⊆ {t | t ∈ Icc (0 : ℝ) 1 ∧ ¬ 0 < γ t 0} ∪
        ⋃ m : ℕ, {t | t ∈ Icc (0 : ℝ) 1 ∧ 1 / ((m : ℝ) + 1) ≤ γ t 0} := by
      intro t ht
      by_cases h : 0 < γ t 0
      · obtain ⟨m, hm⟩ := exists_nat_one_div_lt h
        exact Or.inr (Set.mem_iUnion.mpr ⟨m, ht, hm.le⟩)
      · exact Or.inl ⟨ht, h⟩
    have h1 := measure_mono_null hsub (measure_union_null hbad (measure_iUnion_null hcon))
    simp [Real.volume_Icc] at h1
  obtain ⟨m, hm⟩ := hm
  exact hm (null 0 _ (by positivity) hpos0)

end OMA.P_mo_57813

theorem OMA.solution : type_of% @OMA.S_mo_57813.main :=
  ⟨OMA.P_mo_57813.part1, OMA.P_mo_57813.part2⟩
