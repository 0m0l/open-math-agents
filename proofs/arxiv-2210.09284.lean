import OMAStatements.S_arxiv_2210_09284
import Mathlib


lemma walk_hit (b δ : ℝ) (hδ : δ ≠ 0) : ∃ (m : ℕ) (K : ℤ), |b + m * δ - K| < |δ| := by
  rcases lt_or_gt_of_ne hδ with h | h
  · refine ⟨⌈(b - ⌊b⌋) / (-δ)⌉₊, ⌊b⌋, ?_⟩
    have h1 : 0 ≤ (b - ⌊b⌋) / (-δ) := div_nonneg (by linarith [Int.floor_le b]) (by linarith)
    have h2 := Nat.le_ceil ((b - ⌊b⌋) / (-δ))
    have h3 := Nat.ceil_lt_add_one h1
    have h4 : (b - ⌊b⌋) ≤ (⌈(b - ⌊b⌋) / (-δ)⌉₊ : ℝ) * (-δ) := by
      have := (div_le_iff₀ (by linarith : (0:ℝ) < -δ)).mp h2
      linarith
    have h5 : (⌈(b - ⌊b⌋) / (-δ)⌉₊ : ℝ) * (-δ) < (b - ⌊b⌋) + (-δ) := by
      have h6 : (⌈(b - ⌊b⌋) / (-δ)⌉₊ : ℝ) - 1 < (b - ⌊b⌋) / (-δ) := by linarith
      have := (lt_div_iff₀ (by linarith : (0:ℝ) < -δ)).mp h6
      nlinarith
    rw [abs_of_neg h, abs_lt]
    constructor <;> nlinarith
  · refine ⟨⌈(⌈b⌉ - b) / δ⌉₊, ⌈b⌉, ?_⟩
    have h1 : 0 ≤ (⌈b⌉ - b) / δ := div_nonneg (by linarith [Int.le_ceil b]) (by linarith)
    have h2 := Nat.le_ceil ((⌈b⌉ - b) / δ)
    have h3 := Nat.ceil_lt_add_one h1
    have h4 : (⌈b⌉ - b) ≤ (⌈(⌈b⌉ - b) / δ⌉₊ : ℝ) * δ := by
      have := (div_le_iff₀ h).mp h2
      linarith
    have h6 : (⌈(⌈b⌉ - b) / δ⌉₊ : ℝ) - 1 < (⌈b⌉ - b) / δ := by linarith
    have h5 := (lt_div_iff₀ h).mp h6
    rw [abs_of_pos h, abs_lt]
    constructor <;> nlinarith

lemma ap_hit (r : ℝ) (hr : 0 < r) (b Δ : ℝ) (hΔ : Irrational Δ) :
    ∃ (n : ℕ) (k : ℤ), |b + n * Δ - k| < r := by
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
  obtain ⟨k, hk0, hkn, hk⟩ := Real.exists_nat_abs_mul_sub_round_le Δ (Nat.succ_pos N)
  set δ : ℝ := (k : ℝ) * Δ - round ((k : ℝ) * Δ) with hδdef
  have hδ0 : δ ≠ 0 := by
    intro h0
    have : (k : ℝ) * Δ = (round ((k : ℝ) * Δ) : ℤ) := by linarith
    apply hΔ
    refine ⟨(round ((k : ℝ) * Δ) : ℚ) / k, ?_⟩
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk0.ne'
    push_cast
    field_simp
    linarith
  have hδr : |δ| < r := by
    refine lt_of_le_of_lt hk (lt_of_le_of_lt ?_ hN)
    push_cast
    apply one_div_le_one_div_of_le (by positivity)
    linarith
  obtain ⟨m, K, hmK⟩ := walk_hit b δ hδ0
  refine ⟨m * k, K + m * round ((k : ℝ) * Δ), ?_⟩
  have : b + ((m * k : ℕ) : ℝ) * Δ - ((K + m * round ((k : ℝ) * Δ) : ℤ) : ℝ)
      = b + m * δ - K := by
    rw [hδdef]; push_cast; ring
  rw [this]
  linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2210_09284.main := by
  intro ε hε
  by_cases hε1 : 1 ≤ ε
  · refine ⟨∅, MeasurableSet.empty, Set.empty_subset _, ?_, ?_⟩
    · intro b Δ _ h
      simpa using h 0
    · intro t _
      rw [Set.empty_inter, MeasureTheory.measure_empty, ENNReal.ofReal_of_nonpos (by linarith)]
  · push_neg at hε1
    set r : ℝ := ε / 6 with hr
    have hr0 : 0 < r := by positivity
    refine ⟨Set.Ici 0 ∩ {x | ∀ k : ℤ, r ≤ |x - k|}, ?_, Set.inter_subset_left, ?_, ?_⟩
    · refine measurableSet_Ici.inter ?_
      have : {x : ℝ | ∀ k : ℤ, r ≤ |x - k|} = ⋂ k : ℤ, {x : ℝ | r ≤ |x - k|} := by
        ext x; simp
      rw [this]
      exact MeasurableSet.iInter fun k => measurableSet_le measurable_const (by fun_prop)
    · intro b Δ hΔ h
      obtain ⟨n, k, hnk⟩ := ap_hit r hr0 b Δ hΔ
      have := (h n).2 k
      linarith
    · intro t ht
      set k0 : ℤ := ⌊t⌋ with hk0
      have hsub : Set.Icc t (t + 1) ⊆
          (Set.Ici 0 ∩ {x | ∀ k : ℤ, r ≤ |x - k|} ∩ Set.Icc t (t + 1)) ∪
          (Set.Ioo ((k0 : ℝ) - r) (k0 + r) ∪ Set.Ioo (((k0 + 1 : ℤ) : ℝ) - r) ((k0 + 1 : ℤ) + r) ∪
            Set.Ioo (((k0 + 2 : ℤ) : ℝ) - r) ((k0 + 2 : ℤ) + r)) := by
        intro x hx
        by_cases hgood : ∀ k : ℤ, r ≤ |x - k|
        · exact Or.inl ⟨⟨Set.mem_Ici.mpr (le_trans ht hx.1), hgood⟩, hx⟩
        · right
          push_neg at hgood
          obtain ⟨k, hk⟩ := hgood
          rw [abs_lt] at hk
          have h1 : (k0 : ℝ) ≤ t := Int.floor_le t
          have h2 : t < k0 + 1 := Int.lt_floor_add_one t
          have hkl : k0 ≤ k := by
            by_contra hc
            push_neg at hc
            have : (k : ℝ) + 1 ≤ k0 := by exact_mod_cast hc
            linarith [hx.1, hk.1, hk.2]
          have hku : k ≤ k0 + 2 := by
            by_contra hc
            push_neg at hc
            have hc3 : k0 + 3 ≤ k := by omega
            have : (k0 : ℝ) + 3 ≤ k := by exact_mod_cast hc3
            linarith [hx.2, hk.1, hk.2]
          have hcases : k = k0 ∨ k = k0 + 1 ∨ k = k0 + 2 := by omega
          rcases hcases with h | h | h
          · subst h
            exact Or.inl (Or.inl ⟨by linarith, by linarith⟩)
          · subst h
            push_cast at hk
            exact Or.inl (Or.inr ⟨by push_cast; linarith, by push_cast; linarith⟩)
          · subst h
            push_cast at hk
            exact Or.inr ⟨by push_cast; linarith, by push_cast; linarith⟩
      have h1 : MeasureTheory.volume (Set.Icc t (t + 1) : Set ℝ) = 1 := by simp
      have h2 := MeasureTheory.measure_mono (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ)) hsub
      have h3 := MeasureTheory.measure_union_le (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ))
        (Set.Ici (0:ℝ) ∩ {x : ℝ | ∀ k : ℤ, r ≤ |x - k|} ∩ Set.Icc t (t + 1))
        (Set.Ioo ((k0 : ℝ) - r) (k0 + r) ∪ Set.Ioo (((k0 + 1 : ℤ) : ℝ) - r) ((k0 + 1 : ℤ) + r) ∪
            Set.Ioo (((k0 + 2 : ℤ) : ℝ) - r) ((k0 + 2 : ℤ) + r))
      have h4 := MeasureTheory.measure_union_le (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ))
        (Set.Ioo ((k0 : ℝ) - r) (k0 + r) ∪ Set.Ioo (((k0 + 1 : ℤ) : ℝ) - r) ((k0 + 1 : ℤ) + r))
        (Set.Ioo (((k0 + 2 : ℤ) : ℝ) - r) ((k0 + 2 : ℤ) + r))
      have h5 := MeasureTheory.measure_union_le (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ))
        (Set.Ioo ((k0 : ℝ) - r) (k0 + r)) (Set.Ioo (((k0 + 1 : ℤ) : ℝ) - r) ((k0 + 1 : ℤ) + r))
      simp only [Real.volume_Ioo] at h4 h5
      set V := (MeasureTheory.volume : MeasureTheory.Measure ℝ) (Set.Ici (0:ℝ) ∩ {x | ∀ k : ℤ, r ≤ |x - k|} ∩ Set.Icc t (t + 1))
      have key : (1 : ENNReal) ≤ V + (ENNReal.ofReal ((k0 : ℝ) + r - (k0 - r)) +
          ENNReal.ofReal (((k0 + 1 : ℤ) : ℝ) + r - (((k0 + 1 : ℤ) : ℝ) - r)) +
          ENNReal.ofReal (((k0 + 2 : ℤ) : ℝ) + r - (((k0 + 2 : ℤ) : ℝ) - r))) := by
        calc (1 : ENNReal) = MeasureTheory.volume (Set.Icc t (t + 1) : Set ℝ) := h1.symm
          _ ≤ _ := h2
          _ ≤ _ := h3
          _ ≤ _ := by gcongr; exact h4.trans (by gcongr)
      have hsum : ENNReal.ofReal ((k0 : ℝ) + r - (k0 - r)) +
          ENNReal.ofReal (((k0 + 1 : ℤ) : ℝ) + r - (((k0 + 1 : ℤ) : ℝ) - r)) +
          ENNReal.ofReal (((k0 + 2 : ℤ) : ℝ) + r - (((k0 + 2 : ℤ) : ℝ) - r)) = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by linarith) (by push_cast; linarith),
          ← ENNReal.ofReal_add (by linarith) (by push_cast; linarith)]
        congr 1
        push_cast
        linarith
      rw [hsum] at key
      have hV' : ENNReal.ofReal 1 ≤ V + ENNReal.ofReal ε := by simpa using key
      have := tsub_le_iff_right.mpr hV'
      rwa [← ENNReal.ofReal_sub _ hε.le] at this
