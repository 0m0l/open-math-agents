import OMAReductions.R_mo_508456_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_508456_R1_H2_R1_H1_R1_H1_R1_H1

open MeasureTheory Set Filter Topology

/-- Multipliers whose dilate by `x` lands in the first `δ` of the circle. -/
def B (x δ : ℝ) : Set ℝ := {t | Int.fract (t * x) < δ}

theorem B_meas (x δ : ℝ) : MeasurableSet (B x δ) :=
  measurableSet_lt ((measurable_id.mul_const _).fract) measurable_const

theorem B_cover (x δ a b : ℝ) (hx : 0 < x) :
    Ico a b ∩ B x δ ⊆ ⋃ m ∈ Finset.Icc ⌊a * x⌋ ⌊b * x⌋, Ico ((m : ℝ) / x) (((m : ℝ) + δ) / x) := by
  rintro t ⟨⟨h1, h2⟩, h3⟩
  have h3' : Int.fract (t * x) < δ := h3
  simp only [mem_iUnion]
  refine ⟨⌊t * x⌋, Finset.mem_Icc.2 ⟨Int.floor_le_floor (mul_le_mul_of_nonneg_right h1 hx.le),
    Int.floor_le_floor (mul_le_mul_of_nonneg_right h2.le hx.le)⟩, ?_, ?_⟩
  · rw [div_le_iff₀ hx]; exact Int.floor_le _
  · rw [lt_div_iff₀ hx]
    have := Int.self_sub_floor (t * x)
    linarith

theorem B_of_mem (x δ t : ℝ) (m : ℤ) (hx : 0 < x) (hδ : δ ≤ 1)
    (h : t ∈ Ico ((m : ℝ) / x) (((m : ℝ) + δ) / x)) : t ∈ B x δ := by
  have h1 := (div_le_iff₀ hx).1 h.1
  have h2 := (lt_div_iff₀ hx).1 h.2
  have hf : ⌊t * x⌋ = m := Int.floor_eq_iff.2 ⟨h1, by linarith⟩
  change Int.fract (t * x) < δ
  rw [Int.fract, hf]; linarith

theorem card_bound (x a b : ℝ) (hx : 0 < x) (hab : a ≤ b) :
    ((Finset.Icc ⌊a * x⌋ ⌊b * x⌋).card : ℝ) ≤ (b - a) * x + 2 := by
  have h0 : ⌊a * x⌋ ≤ ⌊b * x⌋ := Int.floor_le_floor (mul_le_mul_of_nonneg_right hab hx.le)
  rw [Int.card_Icc]
  have e : (((⌊b * x⌋ + 1 - ⌊a * x⌋).toNat : ℕ) : ℤ) = ⌊b * x⌋ + 1 - ⌊a * x⌋ :=
    Int.toNat_of_nonneg (by omega)
  have e' : (((⌊b * x⌋ + 1 - ⌊a * x⌋).toNat : ℕ) : ℝ) = (⌊b * x⌋ : ℝ) + 1 - (⌊a * x⌋ : ℝ) := by
    exact_mod_cast e
  rw [e']
  have h1 := Int.floor_le (b * x)
  have h2 := Int.lt_floor_add_one (a * x)
  linarith

theorem interval_bound (x δ a b : ℝ) (hx : 0 < x) (hδ : 0 < δ) (hab : a ≤ b) :
    volume.real (Ico a b ∩ B x δ) ≤ δ * ((b - a) + 2 / x) := by
  have hfin : volume (⋃ m ∈ Finset.Icc ⌊a * x⌋ ⌊b * x⌋,
      Ico ((m : ℝ) / x) (((m : ℝ) + δ) / x)) ≠ ⊤ :=
    (measure_biUnion_lt_top (Finset.finite_toSet _) (fun _ _ ↦ measure_Ico_lt_top)).ne
  have h1 := measureReal_mono (B_cover x δ a b hx) hfin
  have h2 := measureReal_biUnion_finset_le (μ := (volume : Measure ℝ))
    (Finset.Icc ⌊a * x⌋ ⌊b * x⌋) (fun m : ℤ ↦ Ico ((m : ℝ) / x) (((m : ℝ) + δ) / x))
  have h3 : ∀ m : ℤ, volume.real (Ico ((m : ℝ) / x) (((m : ℝ) + δ) / x)) = δ / x := by
    intro m
    rw [Real.volume_real_Ico_of_le (by gcongr; linarith)]
    ring
  simp only [h3, Finset.sum_const, nsmul_eq_mul] at h2
  have h4 := mul_le_mul_of_nonneg_right (card_bound x a b hx hab) (div_pos hδ hx).le
  have h5 : ((b - a) * x + 2) * (δ / x) = δ * ((b - a) + 2 / x) := by
    field_simp
  linarith

/-- Disjoint unions of `N` half-open intervals. -/
inductive Pieces : ℕ → Set ℝ → Prop
  | empty : Pieces 0 ∅
  | add {N : ℕ} {U : Set ℝ} {a b : ℝ} : Pieces N U → a ≤ b → Disjoint U (Ico a b) →
      Pieces (N + 1) (U ∪ Ico a b)

theorem Pieces.fin {N : ℕ} {U : Set ℝ} (h : Pieces N U) : volume U ≠ ⊤ := by
  induction h with
  | empty => simp
  | add _ _ _ ih => exact (measure_union_lt_top (lt_top_iff_ne_top.2 ih) measure_Ico_lt_top).ne

theorem Pieces.bound {N : ℕ} {U : Set ℝ} (h : Pieces N U) (x δ : ℝ) (hx : 0 < x) (hδ : 0 < δ) :
    volume.real (U ∩ B x δ) ≤ δ * (volume.real U + N * (2 / x)) := by
  induction h with
  | empty => simp
  | @add N U a b hU hab hd ih =>
    have h1 := interval_bound x δ a b hx hδ hab
    have h2 : volume.real (U ∪ Ico a b) = volume.real U + (b - a) := by
      rw [measureReal_union hd measurableSet_Ico hU.fin measure_Ico_lt_top.ne,
        Real.volume_real_Ico_of_le hab]
    have h3 := measureReal_union_le (μ := (volume : Measure ℝ)) (U ∩ B x δ) (Ico a b ∩ B x δ)
    rw [union_inter_distrib_right, h2]
    push_cast
    have h4 : δ * (volume.real U + (b - a) + ((N : ℝ) + 1) * (2 / x)) =
      δ * (volume.real U + N * (2 / x)) + δ * ((b - a) + 2 / x) := by ring
    rw [h4]; linarith

theorem Pieces.remove {N : ℕ} {U : Set ℝ} (h : Pieces N U) (p q : ℝ) (hpq : p < q) :
    ∃ N' ≤ N + 1, Pieces N' (U \ Ico p q) := by
  induction h with
  | empty => exact ⟨0, by omega, by simpa using Pieces.empty⟩
  | @add N U a b hU hab hd ih =>
    by_cases hin : a < p ∧ q < b
    · refine ⟨N + 1 + 1, le_rfl, ?_⟩
      have key : (U ∪ Ico a b) \ Ico p q = (U ∪ Ico a p) ∪ Ico q b := by
        ext t
        have hdt : t ∈ U → t ∈ Ico a b → False := fun h1 h2 ↦ disjoint_left.1 hd h1 h2
        simp only [mem_Ico, mem_union, mem_diff] at hdt ⊢
        obtain ⟨h1, h2⟩ := hin
        constructor
        · rintro ⟨h3 | h3, h4⟩
          · exact Or.inl (Or.inl h3)
          · by_cases h5 : t < p
            · exact Or.inl (Or.inr ⟨h3.1, h5⟩)
            · right
              refine ⟨?_, h3.2⟩
              by_contra h6
              exact h4 ⟨not_lt.1 h5, not_le.1 h6⟩
        · rintro ((h3 | h3) | h3)
          · exact ⟨Or.inl h3, fun h4 ↦ hdt h3 ⟨by linarith [h4.1], by linarith [h4.2]⟩⟩
          · exact ⟨Or.inr ⟨h3.1, by linarith [h3.2]⟩, fun h4 ↦ by linarith [h4.1, h3.2]⟩
          · exact ⟨Or.inr ⟨by linarith [h3.1], h3.2⟩, fun h4 ↦ by linarith [h4.2, h3.1]⟩
      rw [key]
      refine Pieces.add (Pieces.add hU hin.1.le ?_) hin.2.le ?_
      · exact hd.mono_right (Ico_subset_Ico_right (by linarith [hin.2]))
      · rw [disjoint_union_left]
        refine ⟨hd.mono_right (Ico_subset_Ico_left (by linarith [hin.1])), ?_⟩
        rw [disjoint_left]
        intro t h1 h2
        linarith [h1.2, h2.1]
    · obtain ⟨N', hN', hP⟩ := ih
      have single : ∃ a' b' : ℝ, a' ≤ b' ∧ Ico a b \ Ico p q = Ico a' b' := by
        by_cases hpa : p ≤ a
        · refine ⟨max a (min q b), b, max_le hab (min_le_right _ _), ?_⟩
          ext t
          simp only [mem_Ico, mem_diff, max_le_iff, min_le_iff]
          constructor
          · rintro ⟨h1, h2⟩
            refine ⟨⟨h1.1, Or.inl ?_⟩, h1.2⟩
            by_contra h3
            exact h2 ⟨hpa.trans h1.1, not_le.1 h3⟩
          · rintro ⟨⟨h1, h2 | h2⟩, h3⟩
            · exact ⟨⟨h1, h3⟩, fun h4 ↦ by linarith [h4.2]⟩
            · linarith
        · have hpa' := not_le.1 hpa
          have hbq : b ≤ q := by
            by_contra h3
            exact hin ⟨hpa', not_le.1 h3⟩
          refine ⟨a, min b p, le_min hab hpa'.le, ?_⟩
          ext t
          simp only [mem_Ico, mem_diff, lt_min_iff]
          constructor
          · rintro ⟨h1, h2⟩
            refine ⟨h1.1, h1.2, ?_⟩
            by_contra h3
            exact h2 ⟨not_lt.1 h3, by linarith [h1.2]⟩
          · rintro ⟨h1, h2, h3⟩
            exact ⟨⟨h1, h2⟩, fun h4 ↦ by linarith [h4.1]⟩
      obtain ⟨a', b', hab', he⟩ := single
      refine ⟨N' + 1, by omega, ?_⟩
      rw [union_diff_distrib, he]
      refine Pieces.add hP hab' ?_
      rw [← he]
      exact hd.mono diff_subset diff_subset

theorem Pieces.removeMany {N : ℕ} {U : Set ℝ} (h : Pieces N U) (F : Finset ℤ) (f g : ℤ → ℝ)
    (hfg : ∀ m, f m < g m) :
    ∃ N' ≤ N + F.card, Pieces N' (U \ ⋃ m ∈ F, Ico (f m) (g m)) := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨N, by simp, by simpa using h⟩
  | insert m F hm ih =>
    obtain ⟨N1, h1, hP⟩ := ih
    obtain ⟨N2, h2, hQ⟩ := hP.remove (f m) (g m) (hfg m)
    refine ⟨N2, by rw [Finset.card_insert_of_notMem hm]; omega, ?_⟩
    rw [Finset.set_biUnion_insert, union_comm, ← diff_diff]
    exact hQ

theorem Pieces.removeB {N : ℕ} {U : Set ℝ} (h : Pieces N U) (x δ a b : ℝ) (hx : 0 < x)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hab : a ≤ b) (hU : U ⊆ Ico a b) :
    ∃ N' : ℕ, (N' : ℝ) ≤ N + ((b - a) * x + 2) ∧ Pieces N' (U \ B x δ) := by
  obtain ⟨N', hN', hP⟩ := h.removeMany (Finset.Icc ⌊a * x⌋ ⌊b * x⌋)
    (fun m ↦ (m : ℝ) / x) (fun m ↦ ((m : ℝ) + δ) / x)
    (fun m ↦ by gcongr; linarith)
  refine ⟨N', ?_, ?_⟩
  · have h1 : (N' : ℝ) ≤ N + ((Finset.Icc ⌊a * x⌋ ⌊b * x⌋).card : ℝ) := by exact_mod_cast hN'
    linarith [card_bound x a b hx hab]
  · convert hP using 1
    ext t
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun h3 ↦ h2 ?_⟩
      simp only [mem_iUnion] at h3
      obtain ⟨m, _, h4⟩ := h3
      exact B_of_mem x δ t m hx hδ1 h4
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun h3 ↦ h2 (B_cover x δ a b hx ⟨hU h1, h3⟩)⟩

/-- Survivors after the first `s` dilates. -/
def V (x : ℕ → ℕ) (δ a b : ℝ) (s : ℕ) : Set ℝ :=
  {t | t ∈ Ico a b ∧ ∀ i < s, δ ≤ Int.fract (t * (x i : ℝ))}

theorem V_succ (x : ℕ → ℕ) (δ a b : ℝ) (s : ℕ) :
    V x δ a b (s + 1) = V x δ a b s \ B (x s) δ := by
  ext t
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, fun i hi ↦ h2 i (by omega)⟩, fun h3 ↦ absurd h3 (not_lt.2 (h2 s (by omega)))⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, fun i hi ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
    · exact h2 i h
    · exact not_lt.1 h3

theorem V_zero (x : ℕ → ℕ) (δ a b : ℝ) : V x δ a b 0 = Ico a b := by
  ext t; simp [V]

theorem V_meas (x : ℕ → ℕ) (δ a b : ℝ) (s : ℕ) : MeasurableSet (V x δ a b s) := by
  induction s with
  | zero => rw [V_zero]; exact measurableSet_Ico
  | succ s ih => rw [V_succ]; exact ih.diff (B_meas _ _)

theorem V_pieces (x : ℕ → ℕ) (hp : ∀ i, 0 < x i) (δ a b : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hab : a ≤ b) (hab1 : b - a ≤ 1) (s : ℕ) :
    ∃ N : ℕ, (N : ℝ) ≤ 1 + 2 * (s : ℝ) + ∑ i ∈ Finset.range s, (x i : ℝ) ∧
      Pieces N (V x δ a b s) := by
  induction s with
  | zero =>
    refine ⟨1, by simp, ?_⟩
    have := Pieces.add Pieces.empty hab (disjoint_bot_left)
    rw [V_zero]
    simpa using this
  | succ s ih =>
    obtain ⟨N, hN, hP⟩ := ih
    have hx : (0 : ℝ) < x s := by exact_mod_cast hp s
    obtain ⟨N', hN', hP'⟩ := hP.removeB (x s) δ a b hx hδ hδ1 hab (fun t ht ↦ ht.1)
    refine ⟨N', ?_, by rw [V_succ]; exact hP'⟩
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith

theorem sum_head (x : ℕ → ℕ) (q : ℝ) (hq : 1 < q)
    (hl : ∀ i, q * (x i : ℝ) ≤ (x (i + 1) : ℝ)) (s : ℕ) :
    (q - 1) * ∑ i ∈ Finset.range s, (x i : ℝ) ≤ x s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ, mul_add]
    linarith [hl s]

theorem sum_tail (x : ℕ → ℕ) (hp : ∀ i, 0 < x i) (q : ℝ) (hq : 1 < q)
    (hl : ∀ i, q * (x i : ℝ) ≤ (x (i + 1) : ℝ)) (s l : ℕ) :
    (q - 1) * ∑ i ∈ Finset.range l, 1 / (x (s + i) : ℝ) ≤
      q * (1 / (x s : ℝ) - 1 / (x (s + l) : ℝ)) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Finset.sum_range_succ, mul_add]
    have h1 : (0 : ℝ) < x (s + l) := by exact_mod_cast hp _
    have h2 : (0 : ℝ) < x (s + (l + 1)) := by exact_mod_cast hp _
    have h3 : q * (1 / (x (s + (l + 1)) : ℝ)) ≤ 1 / (x (s + l) : ℝ) := by
      rw [mul_one_div, div_le_div_iff₀ h2 h1]
      have := hl (s + l)
      rw [← add_assoc]; linarith
    linarith

theorem block (x : ℕ → ℕ) (hm : StrictMono x) (hp : ∀ i, 0 < x i) (q : ℝ) (hq : 1 < q)
    (hl : ∀ i, q * (x i : ℝ) ≤ (x (i + 1) : ℝ)) (δ a b : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hab : a ≤ b) (hab1 : b - a ≤ 1) (s l : ℕ) :
    volume.real (V x δ a b s) ≤ volume.real (V x δ a b (s + l)) +
      δ * (l * volume.real (V x δ a b s)) +
      δ * (2 * (2 + 1 / (q - 1)) * (q / (q - 1))) := by
  obtain ⟨N, hN, hP⟩ := V_pieces x hp δ a b hδ hδ1 hab hab1 s
  have hq0 : 0 < q - 1 := by linarith
  have hxs : (0 : ℝ) < x s := by exact_mod_cast hp s
  have fin (r : ℕ) : volume (V x δ a b r) ≠ ⊤ :=
    ((measure_mono (fun t ht ↦ ht.1)).trans_lt (measure_Ico_lt_top (a := a) (b := b))).ne
  have cover : V x δ a b s ⊆ V x δ a b (s + l) ∪
      ⋃ i ∈ Finset.range l, (V x δ a b s ∩ B (x (s + i)) δ) := by
    intro t ht
    by_cases h : ∀ i < l, δ ≤ Int.fract (t * (x (s + i) : ℝ))
    · left
      refine ⟨ht.1, fun i hi ↦ ?_⟩
      by_cases his : i < s
      · exact ht.2 i his
      · have := h (i - s) (by omega)
        rwa [show s + (i - s) = i by omega] at this
    · right
      push_neg at h
      obtain ⟨i, hi, h1⟩ := h
      simp only [mem_iUnion]
      exact ⟨i, Finset.mem_range.2 hi, ht, h1⟩
  have hfin2 : volume (⋃ i ∈ Finset.range l, (V x δ a b s ∩ B (x (s + i)) δ)) ≠ ⊤ :=
    (measure_biUnion_lt_top (Finset.finite_toSet _)
      (fun _ _ ↦ (measure_mono inter_subset_left).trans_lt (lt_top_iff_ne_top.2 (fin s)))).ne
  have h1 := measureReal_mono (μ := (volume : Measure ℝ)) cover (measure_union_ne_top (fin _) hfin2)
  have h2 := measureReal_union_le (μ := (volume : Measure ℝ)) (V x δ a b (s + l))
    (⋃ i ∈ Finset.range l, (V x δ a b s ∩ B (x (s + i)) δ))
  have h3 := measureReal_biUnion_finset_le (μ := (volume : Measure ℝ)) (Finset.range l)
    (fun i ↦ V x δ a b s ∩ B (x (s + i)) δ)
  have h4 : ∑ i ∈ Finset.range l, volume.real (V x δ a b s ∩ B (x (s + i)) δ) ≤
      ∑ i ∈ Finset.range l, (δ * volume.real (V x δ a b s) +
        2 * δ * N * (1 / (x (s + i) : ℝ))) := by
    apply Finset.sum_le_sum
    intro i _
    have := hP.bound (x (s + i)) δ (by exact_mod_cast hp _) hδ
    calc _ ≤ _ := this
      _ = _ := by ring
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.mul_sum] at h4
  have hid : s + 1 ≤ x s := by
    have h5 : ∀ r, r + 1 ≤ x r := by
      intro r
      induction r with
      | zero => exact hp 0
      | succ r ih => have h6 : x r < x (r + 1) := hm (Nat.lt_succ_self r); omega
    exact h5 s
  have hidR : (s : ℝ) + 1 ≤ x s := by exact_mod_cast hid
  have hNb : (N : ℝ) ≤ (2 + 1 / (q - 1)) * x s := by
    have h5 := sum_head x q hq hl s
    have h6 : ∑ i ∈ Finset.range s, (x i : ℝ) ≤ 1 / (q - 1) * x s := by
      rw [one_div_mul_eq_div, le_div_iff₀ hq0]; linarith
    linarith
  have hT : ∑ i ∈ Finset.range l, 1 / (x (s + i) : ℝ) ≤ q / (q - 1) * (1 / (x s : ℝ)) := by
    have h5 := sum_tail x hp q hq hl s l
    have h6 : 0 ≤ q * (1 / (x (s + l) : ℝ)) := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ hq0]
    linarith
  have hT0 : 0 ≤ ∑ i ∈ Finset.range l, 1 / (x (s + i) : ℝ) :=
    Finset.sum_nonneg (fun _ _ ↦ by positivity)
  have hprod : (N : ℝ) * ∑ i ∈ Finset.range l, 1 / (x (s + i) : ℝ) ≤
      (2 + 1 / (q - 1)) * (q / (q - 1)) := by
    calc _ ≤ ((2 + 1 / (q - 1)) * x s) * (q / (q - 1) * (1 / (x s : ℝ))) :=
          mul_le_mul hNb hT hT0 (by positivity)
      _ = _ := by field_simp
  have h7 := mul_le_mul_of_nonneg_left hprod (show (0 : ℝ) ≤ 2 * δ by linarith)
  nlinarith

/-- A fixed proportion of every interval survives when the block length is large. -/
theorem survive (x : ℕ → ℕ) (hm : StrictMono x) (hp : ∀ i, 0 < x i) (q : ℝ) (hq : 1 < q)
    (hl : ∀ i, q * (x i : ℝ) ≤ (x (i + 1) : ℝ)) (a b : ℝ)
    (hab : a ≤ b) (hab1 : b - a ≤ 1) (l : ℕ) (hl0 : 0 < l) (j : ℕ) :
    (1 / 2 : ℝ) ^ j * (b - a) - 2 * (2 + 1 / (q - 1)) * (q / (q - 1)) / l ≤
      volume.real (V x (1 / (2 * (l : ℝ))) a b (j * l)) := by
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl0
  have hq0 : 0 < q - 1 := by linarith
  have hD : 0 < 2 * (2 + 1 / (q - 1)) * (q / (q - 1)) := by positivity
  induction j with
  | zero =>
    rw [zero_mul, V_zero, Real.volume_real_Ico_of_le hab]
    have : 0 ≤ 2 * (2 + 1 / (q - 1)) * (q / (q - 1)) / l := by positivity
    linarith
  | succ j ih =>
    have h := block x hm hp q hq hl (1 / (2 * (l : ℝ))) a b (by positivity)
      (by rw [div_le_one (by positivity)]; linarith) hab hab1 (j * l) l
    rw [Nat.succ_mul]
    generalize 2 * (2 + 1 / (q - 1)) * (q / (q - 1)) = D at *
    have e1 : 1 / (2 * (l : ℝ)) * (l * volume.real (V x (1 / (2 * (l : ℝ))) a b (j * l))) =
        volume.real (V x (1 / (2 * (l : ℝ))) a b (j * l)) / 2 := by field_simp
    have e2 : 1 / (2 * (l : ℝ)) * D = D / l / 2 := by field_simp
    rw [e1, e2] at h
    rw [pow_succ]
    linarith

/-- Lebesgue density: a uniform proportion in each interval forces full measure. -/
theorem density (G : Set ℝ) (c : ℝ) (hc : 0 < c)
    (h : ∀ a b : ℝ, 0 < a → a < b → b < 1 → ∃ W : Set ℝ, MeasurableSet W ∧ W ⊆ G ∩ Ico a b ∧
      c * (b - a) ≤ volume.real W) : volume (Ioo (0 : ℝ) 1 \ G) = 0 := by
  set S := Ioo (0 : ℝ) 1 \ G with hS
  have hd := Besicovitch.ae_tendsto_measure_inter_div (volume : Measure ℝ) S
  by_contra hne
  have hbot : (ae (volume.restrict S)).NeBot := by
    rw [ae_neBot]
    intro h0
    exact hne (Measure.restrict_eq_zero.1 h0)
  have hmem : ∀ᵐ t ∂(volume.restrict S), t ∈ Ioo (0 : ℝ) 1 := by
    have h1 : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), t ∈ Ioo (0 : ℝ) 1 :=
      ae_restrict_mem measurableSet_Ioo
    exact ae_mono (Measure.restrict_mono diff_subset le_rfl) h1
  obtain ⟨t, ht, ht01⟩ := (hd.and hmem).exists
  have hlt : ENNReal.ofReal (1 - c) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (by linarith)
  have ev1 := ht.eventually (lt_mem_nhds hlt)
  have ev2 : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioo (0 : ℝ) (min t (1 - t)) :=
    Ioo_mem_nhdsGT (lt_min ht01.1 (by linarith [ht01.2]))
  obtain ⟨r, hr1, hr0, hr2⟩ := (ev1.and ev2).exists
  have hr3 := lt_min_iff.1 hr2
  obtain ⟨W, hWm, hWs, hWv⟩ := h (t - r) (t + r) (by linarith) (by linarith) (by linarith)
  rw [Real.closedBall_eq_Icc] at hr1
  have hWI : W ⊆ Icc (t - r) (t + r) := fun u hu ↦ Ico_subset_Icc_self (hWs hu).2
  have hWf : volume W ≠ ⊤ := ((measure_mono hWI).trans_lt measure_Icc_lt_top).ne
  have hsub : S ∩ Icc (t - r) (t + r) ⊆ Icc (t - r) (t + r) \ W :=
    fun u hu ↦ ⟨hu.2, fun hw ↦ hu.1.2 (hWs hw).1⟩
  have hup : volume (S ∩ Icc (t - r) (t + r)) ≤ ENNReal.ofReal ((1 - c) * (2 * r)) := by
    refine (measure_mono hsub).trans ?_
    rw [← ofReal_measureReal (((measure_mono diff_subset).trans_lt measure_Icc_lt_top).ne)]
    apply ENNReal.ofReal_le_ofReal
    rw [measureReal_diff hWI hWm (h₁ := measure_Icc_lt_top.ne), Real.volume_real_Icc_of_le (by linarith)]
    linarith
  have hball : volume (Icc (t - r) (t + r)) = ENNReal.ofReal (2 * r) := by
    rw [Real.volume_Icc]; congr 1; ring
  have h2r : 0 < 2 * r := by linarith
  rw [hball] at hr1
  have hle : volume (S ∩ Icc (t - r) (t + r)) / ENNReal.ofReal (2 * r) ≤
      ENNReal.ofReal (1 - c) := by
    apply ENNReal.div_le_of_le_mul
    rwa [← ENNReal.ofReal_mul' h2r.le]
  exact absurd hr1 (not_lt.2 hle)

end OMA.P_mo_508456_R1_H2_R1_H1_R1_H1_R1_H1

open MeasureTheory Set OMA.P_mo_508456_R1_H2_R1_H1_R1_H1_R1_H1 in
theorem OMA.solution : OMA.R_mo_508456_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro x hm hp q hq hl
  refine ⟨1, one_pos, fun k ↦ ?_⟩
  set G : Set ℝ := {a : ℝ | a ∈ Ioo (0 : ℝ) 1 ∧
      ∃ n : ℕ, k ≤ n ∧ ∃ l r : ℝ, 0 ≤ l ∧ l ≤ r ∧ r ≤ 1 ∧
        (∀ i < n, Int.fract (a * (x i : ℝ)) ∉ Ioo l r) ∧
        2 * (k : ℝ) + 1 < (n : ℝ) * (r - l)} with hG
  have hz : volume (Ioo (0 : ℝ) 1 \ G) = 0 := by
    refine density G ((1 / 2 : ℝ) ^ (4 * k + 4) / 2) (by positivity) ?_
    intro a b ha hab hb
    set D : ℝ := 2 * (2 + 1 / (q - 1)) * (q / (q - 1)) with hD
    have hq0 : 0 < q - 1 := by linarith
    have hD0 : 0 < D := by positivity
    have hba : 0 < b - a := by linarith
    have hpos : 0 < (1 / 2 : ℝ) ^ (4 * k + 4) / 2 * (b - a) := by positivity
    obtain ⟨l, hlarge⟩ := exists_nat_gt (D / ((1 / 2 : ℝ) ^ (4 * k + 4) / 2 * (b - a)))
    have hlR : (0 : ℝ) < l := lt_of_le_of_lt (by positivity) hlarge
    have hl0 : 0 < l := by exact_mod_cast hlR
    have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl0
    have hsv := survive x hm hp q hq hl a b hab.le (by linarith) l hl0 (4 * k + 4)
    refine ⟨V x (1 / (2 * (l : ℝ))) a b ((4 * k + 4) * l), V_meas _ _ _ _ _, ?_, ?_⟩
    · intro t ht
      refine ⟨⟨⟨by linarith [ht.1.1], by linarith [ht.1.2]⟩, (4 * k + 4) * l, ?_, 0,
        1 / (2 * (l : ℝ)), le_rfl, by positivity, ?_, ?_, ?_⟩, ht.1⟩
      · nlinarith
      · rw [div_le_one (by positivity)]; linarith
      · intro i hi hmem
        exact absurd hmem.2 (not_lt.2 (ht.2 i hi))
      · have : (((4 * k + 4) * l : ℕ) : ℝ) * (1 / (2 * (l : ℝ)) - 0) = 2 * (k : ℝ) + 2 := by
          push_cast
          field_simp
          ring
        rw [this]; linarith
    · have h1 : D / l ≤ (1 / 2 : ℝ) ^ (4 * k + 4) / 2 * (b - a) := by
        rw [div_lt_iff₀ hpos] at hlarge
        rw [div_le_iff₀ hlR]; linarith
      rw [← hD] at hsv
      linarith
  have hsub : Ioo (0 : ℝ) 1 ⊆ G ∪ (Ioo (0 : ℝ) 1 \ G) := fun u hu ↦ by
    by_cases h : u ∈ G
    · exact Or.inl h
    · exact Or.inr ⟨hu, h⟩
  have h1 := (measure_mono (μ := volume) hsub).trans (measure_union_le _ _)
  rw [hz, add_zero, Real.volume_Ioo, sub_zero] at h1
  exact h1
