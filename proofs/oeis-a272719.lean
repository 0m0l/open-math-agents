import OMAStatements.S_oeis_a272719
/- References:
Giovanni Resta, OEIS A272719 (2016). Bill McEachen, ratio conjecture (2026). https://oeis.org/A272719
Charles R. Greathouse IV and Giovanni Resta, OEIS A226595 (2013). https://oeis.org/A226595
Repository proof arxiv-2009.03418.R1.H2.R2.H2.lean, determinant identities for segment parameters.
-/

-- Problem: A272719: Maximal number of steps in a nontouching path on an n X n grid such that each step has a different length.
-- Upstream: formal-conjectures statements/oeis-a272719.lean:0 (declaration OMA.S_oeis_a272719.main)

namespace GridCertificate

abbrev IPoint := ℤ × ℤ
abbrev RPoint := ℝ × ℝ

def toReal (a : IPoint) : RPoint := (a.1, a.2)

def detI (u v : IPoint) : ℤ := u.1 * v.2 - u.2 * v.1

def detR (u v : RPoint) : ℝ := u.1 * v.2 - u.2 * v.1

def mix (a b : RPoint) (t : ℝ) : RPoint :=
  ((1 - t) * a.1 + t * b.1, (1 - t) * a.2 + t * b.2)

theorem mem_seg {a b z : RPoint} :
    z ∈ segment ℝ a b ↔ ∃ t ∈ Set.Icc (0 : ℝ) 1, mix a b t = z := by
  rw [segment_eq_image]
  rfl

theorem seg_meet_of_mix {a b c d : RPoint} {t s : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hm : mix a b t = mix c d s) :
    ¬ Disjoint (segment ℝ a b) (segment ℝ c d) := by
  intro hd
  exact Set.disjoint_left.mp hd
    (mem_seg.mpr ⟨t, ht, rfl⟩) (mem_seg.mpr ⟨s, hs, hm.symm⟩)

theorem cast_det_sub (a b c d : IPoint) :
    (detI (b-a) (d-c) : ℝ) = detR (toReal b - toReal a) (toReal d - toReal c) := by
  simp [detI, detR, toReal]

theorem between_div {D z : ℝ} (hD : D ≠ 0) :
    z / D ∈ Set.Icc (0 : ℝ) 1 ↔ min 0 D ≤ z ∧ z ≤ max 0 D := by
  change (0 ≤ z / D ∧ z / D ≤ 1) ↔ _
  rcases lt_or_gt_of_ne hD with h | h
  · rw [min_eq_right h.le, max_eq_left h.le, le_div_iff_of_neg h, div_le_iff_of_neg h]
    simp only [zero_mul, one_mul, and_comm]
  · rw [min_eq_left h.le, max_eq_right h.le, le_div_iff₀ h, div_le_iff₀ h]
    simp

theorem cast_between {D z : ℤ} :
    (min 0 D ≤ z ∧ z ≤ max 0 D) ↔
      (min 0 (D : ℝ) ≤ (z : ℝ) ∧ (z : ℝ) ≤ max 0 (D : ℝ)) := by
  by_cases h : 0 ≤ D
  · have hr : 0 ≤ (D : ℝ) := by exact_mod_cast h
    rw [min_eq_left h, max_eq_right h, min_eq_left hr, max_eq_right hr]
    exact_mod_cast (Iff.rfl : (0 ≤ z ∧ z ≤ D) ↔ (0 ≤ z ∧ z ≤ D))
  · have h' : D ≤ 0 := le_of_not_ge h
    have hr : (D : ℝ) ≤ 0 := by exact_mod_cast h'
    rw [min_eq_right h', max_eq_left h', min_eq_right hr, max_eq_left hr]
    exact_mod_cast (Iff.rfl : (D ≤ z ∧ z ≤ 0) ↔ (D ≤ z ∧ z ≤ 0))

theorem mem_projection {x y : ℝ} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1-t)*x+t*y ∈ Set.Icc (min x y) (max x y) := by
  obtain ⟨ht₀, ht₁⟩ := ht
  rcases le_total x y with h | h
  · rw [min_eq_left h, max_eq_right h]
    exact ⟨by nlinarith [mul_nonneg ht₀ (sub_nonneg.mpr h)],
      by nlinarith [mul_nonneg (sub_nonneg.mpr ht₁) (sub_nonneg.mpr h)]⟩
  · rw [min_eq_right h, max_eq_left h]
    exact ⟨by nlinarith [mul_nonneg (sub_nonneg.mpr ht₁) (sub_nonneg.mpr h)],
      by nlinarith [mul_nonneg ht₀ (sub_nonneg.mpr h)]⟩

theorem transverse_point (a b c d : RPoint)
    (hD : detR (b-a) (d-c) ≠ 0) :
    mix a b (detR (c-a) (d-c) / detR (b-a) (d-c)) =
      mix c d (detR (c-a) (b-a) / detR (b-a) (d-c)) := by
  apply Prod.ext
  · dsimp [mix]
    field_simp
    simp only [detR, Prod.fst_sub, Prod.snd_sub]
    ring
  · dsimp [mix]
    field_simp
    simp only [detR, Prod.fst_sub, Prod.snd_sub]
    ring

theorem transverse_dets {a b c d : RPoint} {t s : ℝ}
    (h : mix a b t = mix c d s) :
    t * detR (b-a) (d-c) = detR (c-a) (d-c) ∧
      s * detR (b-a) (d-c) = detR (c-a) (b-a) := by
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  dsimp [mix] at hx hy
  constructor <;> dsimp [detR]
  · linear_combination (d.2-c.2)*hx - (d.1-c.1)*hy
  · linear_combination (b.2-a.2)*hx - (b.1-a.1)*hy

def overlap (a b c d : ℤ) : Prop :=
  max (min a b) (min c d) ≤ min (max a b) (max c d)

instance (a b c d : ℤ) : Decidable (overlap a b c d) :=
  inferInstanceAs (Decidable (_ ≤ _))

theorem cast_overlap {a b c d : ℤ} :
    overlap a b c d ↔ max (min (a : ℝ) b) (min c d) ≤ min (max (a : ℝ) b) (max c d) := by
  unfold overlap
  simp only [max_le_iff, le_min_iff, min_le_iff, le_max_iff]
  norm_cast

/-- Intersection test for segments with nonparallel directions. -/
def hits (a b c d : IPoint) : Bool :=
  let D := detI (b-a) (d-c)
  if D = 0 then false else
    let T := detI (c-a) (d-c)
    let S := detI (c-a) (b-a)
    decide (min 0 D ≤ T ∧ T ≤ max 0 D ∧ min 0 D ≤ S ∧ S ≤ max 0 D)

theorem hits_sound {a b c d : IPoint} (h : hits a b c d = true) :
    ¬ Disjoint (segment ℝ (toReal a) (toReal b)) (segment ℝ (toReal c) (toReal d)) := by
  by_cases hD : detI (b-a) (d-c) = 0
  · simp [hits, hD] at h
  · simp only [hits, if_neg hD] at h
    have hD' : detR (toReal b-toReal a) (toReal d-toReal c) ≠ 0 := by
      rw [← cast_det_sub]
      exact_mod_cast hD
    obtain ⟨ht₀, ht₁, hs₀, hs₁⟩ := of_decide_eq_true h
    refine seg_meet_of_mix ((between_div hD').mpr ?_) ((between_div hD').mpr ?_)
      (transverse_point _ _ _ _ hD')
    · rw [← cast_det_sub, ← cast_det_sub]
      exact cast_between.mp ⟨ht₀, ht₁⟩
    · rw [← cast_det_sub, ← cast_det_sub]
      exact cast_between.mp ⟨hs₀, hs₁⟩

def apart (a b c d : IPoint) : Prop :=
  ¬ overlap a.1 b.1 c.1 d.1 ∨ ¬ overlap a.2 b.2 c.2 d.2 ∨
    if detI (b-a) (d-c) = 0 then detI (b-a) (c-a) ≠ 0 else hits a b c d = false

instance (a b c d : IPoint) : Decidable (apart a b c d) :=
  inferInstanceAs (Decidable
    (¬ overlap a.1 b.1 c.1 d.1 ∨ ¬ overlap a.2 b.2 c.2 d.2 ∨
      if detI (b-a) (d-c) = 0 then detI (b-a) (c-a) ≠ 0 else hits a b c d = false))

theorem overlaps_of_mix {a b c d : IPoint} {t s : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (he : mix (toReal a) (toReal b) t = mix (toReal c) (toReal d) s) :
    overlap a.1 b.1 c.1 d.1 ∧ overlap a.2 b.2 c.2 d.2 := by
  constructor
  · apply cast_overlap.mpr
    have hh := congrArg Prod.fst he
    dsimp [mix, toReal] at hh
    have h₁ := mem_projection (x := ((a.1) : ℝ)) (y := ((b.1) : ℝ)) ht
    have h₂ := mem_projection (x := ((c.1) : ℝ)) (y := ((d.1) : ℝ)) hs
    rw [← hh] at h₂
    exact (max_le h₁.1 h₂.1).trans (le_min h₁.2 h₂.2)
  · apply cast_overlap.mpr
    have hh := congrArg Prod.snd he
    dsimp [mix, toReal] at hh
    have h₁ := mem_projection (x := ((a.2) : ℝ)) (y := ((b.2) : ℝ)) ht
    have h₂ := mem_projection (x := ((c.2) : ℝ)) (y := ((d.2) : ℝ)) hs
    rw [← hh] at h₂
    exact (max_le h₁.1 h₂.1).trans (le_min h₁.2 h₂.2)

theorem apart_sound {a b c d : IPoint} (h : apart a b c d) :
    Disjoint (segment ℝ (toReal a) (toReal b)) (segment ℝ (toReal c) (toReal d)) := by
  apply Set.disjoint_left.mpr
  intro z ha hc
  obtain ⟨t, ht, hta⟩ := mem_seg.mp ha
  obtain ⟨s, hs, hsc⟩ := mem_seg.mp hc
  have he := hta.trans hsc.symm
  obtain ⟨htD, hsD⟩ := transverse_dets he
  rcases h with h | h | h
  · exact h (overlaps_of_mix ht hs he).1
  · exact h (overlaps_of_mix ht hs he).2
  · by_cases hD : detI (b-a) (d-c) = 0
    · simp only [if_pos hD] at h
      have hD' : detR (toReal b-toReal a) (toReal d-toReal c) = 0 := by
        rw [← cast_det_sub]
        exact_mod_cast hD
      apply h
      have hh : detR (toReal b-toReal a) (toReal c-toReal a) = 0 := by
        rw [hD', mul_zero] at hsD
        dsimp [detR] at hsD ⊢
        linear_combination hsD
      rw [← cast_det_sub] at hh
      exact_mod_cast hh
    · simp only [if_neg hD, hits] at h
      have hD' : detR (toReal b-toReal a) (toReal d-toReal c) ≠ 0 := by
        rw [← cast_det_sub]
        exact_mod_cast hD
      have ht' : detR (toReal c-toReal a) (toReal d-toReal c) /
          detR (toReal b-toReal a) (toReal d-toReal c) ∈ Set.Icc (0 : ℝ) 1 := by
        rwa [← htD, mul_div_cancel_right₀ _ hD']
      have hs' : detR (toReal c-toReal a) (toReal b-toReal a) /
          detR (toReal b-toReal a) (toReal d-toReal c) ∈ Set.Icc (0 : ℝ) 1 := by
        rwa [← hsD, mul_div_cancel_right₀ _ hD']
      have a' := (between_div hD').mp ht'
      have b' := (between_div hD').mp hs'
      rw [← cast_det_sub, ← cast_det_sub] at a' b'
      exact (of_decide_eq_false h)
        ⟨(cast_between.mpr a').1, (cast_between.mpr a').2,
          (cast_between.mpr b').1, (cast_between.mpr b').2⟩

open OMA.S_oeis_a272719

abbrev Point := GridPoint 8

def pointCode (p : Point) : ℕ := p.1.val * 8 + p.2.val

def pointUncode (i : ℕ) : Point :=
  (⟨i / 8 % 8, Nat.mod_lt _ (by decide)⟩, ⟨i % 8, Nat.mod_lt _ (by decide)⟩)

def intPoint (p : Point) : IPoint := (p.1.val, p.2.val)

def absDelta (a b : Fin 8) : Fin 8 :=
  ⟨max a.val b.val - min a.val b.val,
    lt_of_le_of_lt (Nat.sub_le ..) (max_lt_iff.mpr ⟨a.isLt, b.isLt⟩)⟩

/-- The increasing list of squared lengths between points of the grid. -/
def lens : List ℤ := [0, 1, 2, 4, 5, 8, 9, 10, 13, 16, 17, 18, 20, 25, 26, 29, 32, 34, 36, 37, 40, 41, 45, 49, 50, 52, 53, 58, 61, 65, 72, 74, 85, 98]

def rankTable : Array (Array ℕ) := #[
  #[0, 1, 3, 6, 9, 13, 18, 23],
  #[1, 2, 4, 7, 10, 14, 19, 24],
  #[3, 4, 5, 8, 12, 15, 20, 26],
  #[6, 7, 8, 11, 13, 17, 22, 27],
  #[9, 10, 12, 13, 16, 21, 25, 29],
  #[13, 14, 15, 17, 21, 24, 28, 31],
  #[18, 19, 20, 22, 25, 28, 30, 32],
  #[23, 24, 26, 27, 29, 31, 32, 33]]

def stepRank (a b : Point) : ℕ :=
  (rankTable[(absDelta a.1 b.1).val]!)[(absDelta a.2 b.2).val]!

/-- For each starting point and length rank, the destination point codes. -/
def choiceTable : Array (Array (List ℕ)) := #[
  #[[0], [1, 8], [9], [2, 16], [10, 17], [18], [3, 24], [11, 25], [19, 26], [4, 32], [12, 33], [27], [20, 34], [5, 28, 35, 40], [13, 41], [21, 42], [36], [29, 43], [6, 48], [14, 49], [22, 50], [37, 44], [30, 51], [7, 56], [15, 45, 57], [38, 52], [23, 58], [31, 59], [46, 53], [39, 60], [54], [47, 61], [55, 62], [63]],
  #[[1], [0, 2, 9], [8, 10], [3, 17], [11, 16, 18], [19], [4, 25], [12, 24, 26], [20, 27], [5, 33], [13, 32, 34], [28], [21, 35], [6, 29, 36, 41], [14, 40, 42], [22, 43], [37], [30, 44], [7, 49], [15, 48, 50], [23, 51], [38, 45], [31, 52], [57], [46, 56, 58], [39, 53], [59], [60], [47, 54], [61], [55], [62], [63], []],
  #[[2], [1, 3, 10], [9, 11], [0, 4, 18], [8, 12, 17, 19], [16, 20], [5, 26], [13, 25, 27], [21, 24, 28], [6, 34], [14, 33, 35], [29], [22, 32, 36], [7, 30, 37, 42], [15, 41, 43], [23, 40, 44], [38], [31, 45], [50], [49, 51], [48, 52], [39, 46], [53], [58], [47, 57, 59], [54], [56, 60], [61], [55], [62], [], [63], [], []],
  #[[3], [2, 4, 11], [10, 12], [1, 5, 19], [9, 13, 18, 20], [17, 21], [0, 6, 27], [8, 14, 26, 28], [16, 22, 25, 29], [7, 35], [15, 34, 36], [24, 30], [23, 33, 37], [31, 32, 38, 43], [42, 44], [41, 45], [39], [40, 46], [51], [50, 52], [49, 53], [47], [48, 54], [59], [58, 60], [55], [57, 61], [56, 62], [], [63], [], [], [], []],
  #[[4], [3, 5, 12], [11, 13], [2, 6, 20], [10, 14, 19, 21], [18, 22], [1, 7, 28], [9, 15, 27, 29], [17, 23, 26, 30], [0, 36], [8, 35, 37], [25, 31], [16, 34, 38], [24, 33, 39, 44], [43, 45], [42, 46], [32], [41, 47], [52], [51, 53], [50, 54], [40], [49, 55], [60], [59, 61], [48], [58, 62], [57, 63], [], [56], [], [], [], []],
  #[[5], [4, 6, 13], [12, 14], [3, 7, 21], [11, 15, 20, 22], [19, 23], [2, 29], [10, 28, 30], [18, 27, 31], [1, 37], [9, 36, 38], [26], [17, 35, 39], [0, 25, 34, 45], [8, 44, 46], [16, 43, 47], [33], [24, 42], [53], [52, 54], [51, 55], [32, 41], [50], [61], [40, 60, 62], [49], [59, 63], [58], [48], [57], [], [56], [], []],
  #[[6], [5, 7, 14], [13, 15], [4, 22], [12, 21, 23], [20], [3, 30], [11, 29, 31], [19, 28], [2, 38], [10, 37, 39], [27], [18, 36], [1, 26, 35, 46], [9, 45, 47], [17, 44], [34], [25, 43], [0, 54], [8, 53, 55], [16, 52], [33, 42], [24, 51], [62], [41, 61, 63], [32, 50], [60], [59], [40, 49], [58], [48], [57], [56], []],
  #[[7], [6, 15], [14], [5, 23], [13, 22], [21], [4, 31], [12, 30], [20, 29], [3, 39], [11, 38], [28], [19, 37], [2, 27, 36, 47], [10, 46], [18, 45], [35], [26, 44], [1, 55], [9, 54], [17, 53], [34, 43], [25, 52], [0, 63], [8, 42, 62], [33, 51], [16, 61], [24, 60], [41, 50], [32, 59], [49], [40, 58], [48, 57], [56]],
  #[[8], [0, 9, 16], [1, 17], [10, 24], [2, 18, 25], [26], [11, 32], [3, 19, 33], [27, 34], [12, 40], [4, 20, 41], [35], [28, 42], [13, 36, 43, 48], [5, 21, 49], [29, 50], [44], [37, 51], [14, 56], [6, 22, 57], [30, 58], [45, 52], [38, 59], [15], [7, 23, 53], [46, 60], [31], [39], [54, 61], [47], [62], [55], [63], []],
  #[[9], [1, 8, 10, 17], [0, 2, 16, 18], [11, 25], [3, 19, 24, 26], [27], [12, 33], [4, 20, 32, 34], [28, 35], [13, 41], [5, 21, 40, 42], [36], [29, 43], [14, 37, 44, 49], [6, 22, 48, 50], [30, 51], [45], [38, 52], [15, 57], [7, 23, 56, 58], [31, 59], [46, 53], [39, 60], [], [54], [47, 61], [], [], [55, 62], [], [63], [], [], []],
  #[[10], [2, 9, 11, 18], [1, 3, 17, 19], [8, 12, 26], [0, 4, 16, 20, 25, 27], [24, 28], [13, 34], [5, 21, 33, 35], [29, 32, 36], [14, 42], [6, 22, 41, 43], [37], [30, 40, 44], [15, 38, 45, 50], [7, 23, 49, 51], [31, 48, 52], [46], [39, 53], [58], [57, 59], [56, 60], [47, 54], [61], [], [55], [62], [], [], [63], [], [], [], [], []],
  #[[11], [3, 10, 12, 19], [2, 4, 18, 20], [9, 13, 27], [1, 5, 17, 21, 26, 28], [25, 29], [8, 14, 35], [0, 6, 16, 22, 34, 36], [24, 30, 33, 37], [15, 43], [7, 23, 42, 44], [32, 38], [31, 41, 45], [39, 40, 46, 51], [50, 52], [49, 53], [47], [48, 54], [59], [58, 60], [57, 61], [55], [56, 62], [], [], [63], [], [], [], [], [], [], [], []],
  #[[12], [4, 11, 13, 20], [3, 5, 19, 21], [10, 14, 28], [2, 6, 18, 22, 27, 29], [26, 30], [9, 15, 36], [1, 7, 17, 23, 35, 37], [25, 31, 34, 38], [8, 44], [0, 16, 43, 45], [33, 39], [24, 42, 46], [32, 41, 47, 52], [51, 53], [50, 54], [40], [49, 55], [60], [59, 61], [58, 62], [48], [57, 63], [], [], [56], [], [], [], [], [], [], [], []],
  #[[13], [5, 12, 14, 21], [4, 6, 20, 22], [11, 15, 29], [3, 7, 19, 23, 28, 30], [27, 31], [10, 37], [2, 18, 36, 38], [26, 35, 39], [9, 45], [1, 17, 44, 46], [34], [25, 43, 47], [8, 33, 42, 53], [0, 16, 52, 54], [24, 51, 55], [41], [32, 50], [61], [60, 62], [59, 63], [40, 49], [58], [], [48], [57], [], [], [56], [], [], [], [], []],
  #[[14], [6, 13, 15, 22], [5, 7, 21, 23], [12, 30], [4, 20, 29, 31], [28], [11, 38], [3, 19, 37, 39], [27, 36], [10, 46], [2, 18, 45, 47], [35], [26, 44], [9, 34, 43, 54], [1, 17, 53, 55], [25, 52], [42], [33, 51], [8, 62], [0, 16, 61, 63], [24, 60], [41, 50], [32, 59], [], [49], [40, 58], [], [], [48, 57], [], [56], [], [], []],
  #[[15], [7, 14, 23], [6, 22], [13, 31], [5, 21, 30], [29], [12, 39], [4, 20, 38], [28, 37], [11, 47], [3, 19, 46], [36], [27, 45], [10, 35, 44, 55], [2, 18, 54], [26, 53], [43], [34, 52], [9, 63], [1, 17, 62], [25, 61], [42, 51], [33, 60], [8], [0, 16, 50], [41, 59], [24], [32], [49, 58], [40], [57], [48], [56], []],
  #[[16], [8, 17, 24], [9, 25], [0, 18, 32], [1, 10, 26, 33], [2, 34], [19, 40], [11, 27, 41], [3, 35, 42], [20, 48], [12, 28, 49], [43], [4, 36, 50], [21, 44, 51, 56], [13, 29, 57], [5, 37, 58], [52], [45, 59], [22], [14, 30], [6, 38], [53, 60], [46], [23], [15, 31, 61], [54], [7, 39], [47], [62], [55], [], [63], [], []],
  #[[17], [9, 16, 18, 25], [8, 10, 24, 26], [1, 19, 33], [0, 2, 11, 27, 32, 34], [3, 35], [20, 41], [12, 28, 40, 42], [4, 36, 43], [21, 49], [13, 29, 48, 50], [44], [5, 37, 51], [22, 45, 52, 57], [14, 30, 56, 58], [6, 38, 59], [53], [46, 60], [23], [15, 31], [7, 39], [54, 61], [47], [], [62], [55], [], [], [63], [], [], [], [], []],
  #[[18], [10, 17, 19, 26], [9, 11, 25, 27], [2, 16, 20, 34], [1, 3, 8, 12, 24, 28, 33, 35], [0, 4, 32, 36], [21, 42], [13, 29, 41, 43], [5, 37, 40, 44], [22, 50], [14, 30, 49, 51], [45], [6, 38, 48, 52], [23, 46, 53, 58], [15, 31, 57, 59], [7, 39, 56, 60], [54], [47, 61], [], [], [], [55, 62], [], [], [63], [], [], [], [], [], [], [], [], []],
  #[[19], [11, 18, 20, 27], [10, 12, 26, 28], [3, 17, 21, 35], [2, 4, 9, 13, 25, 29, 34, 36], [1, 5, 33, 37], [16, 22, 43], [8, 14, 24, 30, 42, 44], [0, 6, 32, 38, 41, 45], [23, 51], [15, 31, 50, 52], [40, 46], [7, 39, 49, 53], [47, 48, 54, 59], [58, 60], [57, 61], [55], [56, 62], [], [], [], [63], [], [], [], [], [], [], [], [], [], [], [], []],
  #[[20], [12, 19, 21, 28], [11, 13, 27, 29], [4, 18, 22, 36], [3, 5, 10, 14, 26, 30, 35, 37], [2, 6, 34, 38], [17, 23, 44], [9, 15, 25, 31, 43, 45], [1, 7, 33, 39, 42, 46], [16, 52], [8, 24, 51, 53], [41, 47], [0, 32, 50, 54], [40, 49, 55, 60], [59, 61], [58, 62], [48], [57, 63], [], [], [], [56], [], [], [], [], [], [], [], [], [], [], [], []],
  #[[21], [13, 20, 22, 29], [12, 14, 28, 30], [5, 19, 23, 37], [4, 6, 11, 15, 27, 31, 36, 38], [3, 7, 35, 39], [18, 45], [10, 26, 44, 46], [2, 34, 43, 47], [17, 53], [9, 25, 52, 54], [42], [1, 33, 51, 55], [16, 41, 50, 61], [8, 24, 60, 62], [0, 32, 59, 63], [49], [40, 58], [], [], [], [48, 57], [], [], [56], [], [], [], [], [], [], [], [], []],
  #[[22], [14, 21, 23, 30], [13, 15, 29, 31], [6, 20, 38], [5, 7, 12, 28, 37, 39], [4, 36], [19, 46], [11, 27, 45, 47], [3, 35, 44], [18, 54], [10, 26, 53, 55], [43], [2, 34, 52], [17, 42, 51, 62], [9, 25, 61, 63], [1, 33, 60], [50], [41, 59], [16], [8, 24], [0, 32], [49, 58], [40], [], [57], [48], [], [], [56], [], [], [], [], []],
  #[[23], [15, 22, 31], [14, 30], [7, 21, 39], [6, 13, 29, 38], [5, 37], [20, 47], [12, 28, 46], [4, 36, 45], [19, 55], [11, 27, 54], [44], [3, 35, 53], [18, 43, 52, 63], [10, 26, 62], [2, 34, 61], [51], [42, 60], [17], [9, 25], [1, 33], [50, 59], [41], [16], [8, 24, 58], [49], [0, 32], [40], [57], [48], [], [56], [], []],
  #[[24], [16, 25, 32], [17, 33], [8, 26, 40], [9, 18, 34, 41], [10, 42], [0, 27, 48], [1, 19, 35, 49], [2, 11, 43, 50], [28, 56], [20, 36, 57], [3, 51], [12, 44, 58], [4, 29, 52, 59], [21, 37], [13, 45], [60], [5, 53], [30], [22, 38], [14, 46], [61], [6, 54], [31], [23, 39], [62], [15, 47], [7, 55], [], [63], [], [], [], []],
  #[[25], [17, 24, 26, 33], [16, 18, 32, 34], [9, 27, 41], [8, 10, 19, 35, 40, 42], [11, 43], [1, 28, 49], [0, 2, 20, 36, 48, 50], [3, 12, 44, 51], [29, 57], [21, 37, 56, 58], [4, 52], [13, 45, 59], [5, 30, 53, 60], [22, 38], [14, 46], [61], [6, 54], [31], [23, 39], [15, 47], [62], [7, 55], [], [], [63], [], [], [], [], [], [], [], []],
  #[[26], [18, 25, 27, 34], [17, 19, 33, 35], [10, 24, 28, 42], [9, 11, 16, 20, 32, 36, 41, 43], [8, 12, 40, 44], [2, 29, 50], [1, 3, 21, 37, 49, 51], [0, 4, 13, 45, 48, 52], [30, 58], [22, 38, 57, 59], [5, 53], [14, 46, 56, 60], [6, 31, 54, 61], [23, 39], [15, 47], [62], [7, 55], [], [], [], [63], [], [], [], [], [], [], [], [], [], [], [], []],
  #[[27], [19, 26, 28, 35], [18, 20, 34, 36], [11, 25, 29, 43], [10, 12, 17, 21, 33, 37, 42, 44], [9, 13, 41, 45], [3, 24, 30, 51], [2, 4, 16, 22, 32, 38, 50, 52], [1, 5, 8, 14, 40, 46, 49, 53], [31, 59], [23, 39, 58, 60], [0, 6, 48, 54], [15, 47, 57, 61], [7, 55, 56, 62], [], [], [63], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
  #[[28], [20, 27, 29, 36], [19, 21, 35, 37], [12, 26, 30, 44], [11, 13, 18, 22, 34, 38, 43, 45], [10, 14, 42, 46], [4, 25, 31, 52], [3, 5, 17, 23, 33, 39, 51, 53], [2, 6, 9, 15, 41, 47, 50, 54], [24, 60], [16, 32, 59, 61], [1, 7, 49, 55], [8, 40, 58, 62], [0, 48, 57, 63], [], [], [56], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
  #[[29], [21, 28, 30, 37], [20, 22, 36, 38], [13, 27, 31, 45], [12, 14, 19, 23, 35, 39, 44, 46], [11, 15, 43, 47], [5, 26, 53], [4, 6, 18, 34, 52, 54], [3, 7, 10, 42, 51, 55], [25, 61], [17, 33, 60, 62], [2, 50], [9, 41, 59, 63], [1, 24, 49, 58], [16, 32], [8, 40], [57], [0, 48], [], [], [], [56], [], [], [], [], [], [], [], [], [], [], [], []],
  #[[30], [22, 29, 31, 38], [21, 23, 37, 39], [14, 28, 46], [13, 15, 20, 36, 45, 47], [12, 44], [6, 27, 54], [5, 7, 19, 35, 53, 55], [4, 11, 43, 52], [26, 62], [18, 34, 61, 63], [3, 51], [10, 42, 60], [2, 25, 50, 59], [17, 33], [9, 41], [58], [1, 49], [24], [16, 32], [8, 40], [57], [0, 48], [], [], [56], [], [], [], [], [], [], [], []],
  #[[31], [23, 30, 39], [22, 38], [15, 29, 47], [14, 21, 37, 46], [13, 45], [7, 28, 55], [6, 20, 36, 54], [5, 12, 44, 53], [27, 63], [19, 35, 62], [4, 52], [11, 43, 61], [3, 26, 51, 60], [18, 34], [10, 42], [59], [2, 50], [25], [17, 33], [9, 41], [58], [1, 49], [24], [16, 32], [57], [8, 40], [0, 48], [], [56], [], [], [], []],
  #[[32], [24, 33, 40], [25, 41], [16, 34, 48], [17, 26, 42, 49], [18, 50], [8, 35, 56], [9, 27, 43, 57], [10, 19, 51, 58], [0, 36], [1, 28, 44], [11, 59], [2, 20, 52], [3, 12, 37, 60], [29, 45], [21, 53], [4], [13, 61], [38], [30, 46], [22, 54], [5], [14, 62], [39], [31, 47], [6], [23, 55], [15, 63], [], [7], [], [], [], []],
  #[[33], [25, 32, 34, 41], [24, 26, 40, 42], [17, 35, 49], [16, 18, 27, 43, 48, 50], [19, 51], [9, 36, 57], [8, 10, 28, 44, 56, 58], [11, 20, 52, 59], [1, 37], [0, 2, 29, 45], [12, 60], [3, 21, 53], [4, 13, 38, 61], [30, 46], [22, 54], [5], [14, 62], [39], [31, 47], [23, 55], [6], [15, 63], [], [], [7], [], [], [], [], [], [], [], []],
  #[[34], [26, 33, 35, 42], [25, 27, 41, 43], [18, 32, 36, 50], [17, 19, 24, 28, 40, 44, 49, 51], [16, 20, 48, 52], [10, 37, 58], [9, 11, 29, 45, 57, 59], [8, 12, 21, 53, 56, 60], [2, 38], [1, 3, 30, 46], [13, 61], [0, 4, 22, 54], [5, 14, 39, 62], [31, 47], [23, 55], [6], [15, 63], [], [], [], [7], [], [], [], [], [], [], [], [], [], [], [], []],
  #[[35], [27, 34, 36, 43], [26, 28, 42, 44], [19, 33, 37, 51], [18, 20, 25, 29, 41, 45, 50, 52], [17, 21, 49, 53], [11, 32, 38, 59], [10, 12, 24, 30, 40, 46, 58, 60], [9, 13, 16, 22, 48, 54, 57, 61], [3, 39], [2, 4, 31, 47], [8, 14, 56, 62], [1, 5, 23, 55], [0, 6, 15, 63], [], [], [7], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
  #[[36], [28, 35, 37, 44], [27, 29, 43, 45], [20, 34, 38, 52], [19, 21, 26, 30, 42, 46, 51, 53], [18, 22, 50, 54], [12, 33, 39, 60], [11, 13, 25, 31, 41, 47, 59, 61], [10, 14, 17, 23, 49, 55, 58, 62], [4, 32], [3, 5, 24, 40], [9, 15, 57, 63], [2, 6, 16, 48], [1, 7, 8, 56], [], [], [0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
  #[[37], [29, 36, 38, 45], [28, 30, 44, 46], [21, 35, 39, 53], [20, 22, 27, 31, 43, 47, 52, 54], [19, 23, 51, 55], [13, 34, 61], [12, 14, 26, 42, 60, 62], [11, 15, 18, 50, 59, 63], [5, 33], [4, 6, 25, 41], [10, 58], [3, 7, 17, 49], [2, 9, 32, 57], [24, 40], [16, 48], [1], [8, 56], [], [], [], [0], [], [], [], [], [], [], [], [], [], [], [], []],
  #[[38], [30, 37, 39, 46], [29, 31, 45, 47], [22, 36, 54], [21, 23, 28, 44, 53, 55], [20, 52], [14, 35, 62], [13, 15, 27, 43, 61, 63], [12, 19, 51, 60], [6, 34], [5, 7, 26, 42], [11, 59], [4, 18, 50], [3, 10, 33, 58], [25, 41], [17, 49], [2], [9, 57], [32], [24, 40], [16, 48], [1], [8, 56], [], [], [0], [], [], [], [], [], [], [], []],
  #[[39], [31, 38, 47], [30, 46], [23, 37, 55], [22, 29, 45, 54], [21, 53], [15, 36, 63], [14, 28, 44, 62], [13, 20, 52, 61], [7, 35], [6, 27, 43], [12, 60], [5, 19, 51], [4, 11, 34, 59], [26, 42], [18, 50], [3], [10, 58], [33], [25, 41], [17, 49], [2], [9, 57], [32], [24, 40], [1], [16, 48], [8, 56], [], [0], [], [], [], []],
  #[[40], [32, 41, 48], [33, 49], [24, 42, 56], [25, 34, 50, 57], [26, 58], [16, 43], [17, 35, 51], [18, 27, 59], [8, 44], [9, 36, 52], [19], [10, 28, 60], [0, 11, 20, 45], [1, 37, 53], [2, 29, 61], [12], [3, 21], [46], [38, 54], [30, 62], [4, 13], [22], [47], [5, 39, 55], [14], [31, 63], [23], [6], [15], [], [7], [], []],
  #[[41], [33, 40, 42, 49], [32, 34, 48, 50], [25, 43, 57], [24, 26, 35, 51, 56, 58], [27, 59], [17, 44], [16, 18, 36, 52], [19, 28, 60], [9, 45], [8, 10, 37, 53], [20], [11, 29, 61], [1, 12, 21, 46], [0, 2, 38, 54], [3, 30, 62], [13], [4, 22], [47], [39, 55], [31, 63], [5, 14], [23], [], [6], [15], [], [], [7], [], [], [], [], []],
  #[[42], [34, 41, 43, 50], [33, 35, 49, 51], [26, 40, 44, 58], [25, 27, 32, 36, 48, 52, 57, 59], [24, 28, 56, 60], [18, 45], [17, 19, 37, 53], [16, 20, 29, 61], [10, 46], [9, 11, 38, 54], [21], [8, 12, 30, 62], [2, 13, 22, 47], [1, 3, 39, 55], [0, 4, 31, 63], [14], [5, 23], [], [], [], [6, 15], [], [], [7], [], [], [], [], [], [], [], [], []],
  #[[43], [35, 42, 44, 51], [34, 36, 50, 52], [27, 41, 45, 59], [26, 28, 33, 37, 49, 53, 58, 60], [25, 29, 57, 61], [19, 40, 46], [18, 20, 32, 38, 48, 54], [17, 21, 24, 30, 56, 62], [11, 47], [10, 12, 39, 55], [16, 22], [9, 13, 31, 63], [3, 8, 14, 23], [2, 4], [1, 5], [15], [0, 6], [], [], [], [7], [], [], [], [], [], [], [], [], [], [], [], []],
  #[[44], [36, 43, 45, 52], [35, 37, 51, 53], [28, 42, 46, 60], [27, 29, 34, 38, 50, 54, 59, 61], [26, 30, 58, 62], [20, 41, 47], [19, 21, 33, 39, 49, 55], [18, 22, 25, 31, 57, 63], [12, 40], [11, 13, 32, 48], [17, 23], [10, 14, 24, 56], [4, 9, 15, 16], [3, 5], [2, 6], [8], [1, 7], [], [], [], [0], [], [], [], [], [], [], [], [], [], [], [], []],
  #[[45], [37, 44, 46, 53], [36, 38, 52, 54], [29, 43, 47, 61], [28, 30, 35, 39, 51, 55, 60, 62], [27, 31, 59, 63], [21, 42], [20, 22, 34, 50], [19, 23, 26, 58], [13, 41], [12, 14, 33, 49], [18], [11, 15, 25, 57], [5, 10, 17, 40], [4, 6, 32, 48], [3, 7, 24, 56], [9], [2, 16], [], [], [], [1, 8], [], [], [0], [], [], [], [], [], [], [], [], []],
  #[[46], [38, 45, 47, 54], [37, 39, 53, 55], [30, 44, 62], [29, 31, 36, 52, 61, 63], [28, 60], [22, 43], [21, 23, 35, 51], [20, 27, 59], [14, 42], [13, 15, 34, 50], [19], [12, 26, 58], [6, 11, 18, 41], [5, 7, 33, 49], [4, 25, 57], [10], [3, 17], [40], [32, 48], [24, 56], [2, 9], [16], [], [1], [8], [], [], [0], [], [], [], [], []],
  #[[47], [39, 46, 55], [38, 54], [31, 45, 63], [30, 37, 53, 62], [29, 61], [23, 44], [22, 36, 52], [21, 28, 60], [15, 43], [14, 35, 51], [20], [13, 27, 59], [7, 12, 19, 42], [6, 34, 50], [5, 26, 58], [11], [4, 18], [41], [33, 49], [25, 57], [3, 10], [17], [40], [2, 32, 48], [9], [24, 56], [16], [1], [8], [], [0], [], []],
  #[[48], [40, 49, 56], [41, 57], [32, 50], [33, 42, 58], [34], [24, 51], [25, 43, 59], [26, 35], [16, 52], [17, 44, 60], [27], [18, 36], [8, 19, 28, 53], [9, 45, 61], [10, 37], [20], [11, 29], [0, 54], [1, 46, 62], [2, 38], [12, 21], [3, 30], [55], [13, 47, 63], [4, 22], [39], [31], [5, 14], [23], [6], [15], [7], []],
  #[[49], [41, 48, 50, 57], [40, 42, 56, 58], [33, 51], [32, 34, 43, 59], [35], [25, 52], [24, 26, 44, 60], [27, 36], [17, 53], [16, 18, 45, 61], [28], [19, 37], [9, 20, 29, 54], [8, 10, 46, 62], [11, 38], [21], [12, 30], [1, 55], [0, 2, 47, 63], [3, 39], [13, 22], [4, 31], [], [14], [5, 23], [], [], [6, 15], [], [7], [], [], []],
  #[[50], [42, 49, 51, 58], [41, 43, 57, 59], [34, 48, 52], [33, 35, 40, 44, 56, 60], [32, 36], [26, 53], [25, 27, 45, 61], [24, 28, 37], [18, 54], [17, 19, 46, 62], [29], [16, 20, 38], [10, 21, 30, 55], [9, 11, 47, 63], [8, 12, 39], [22], [13, 31], [2], [1, 3], [0, 4], [14, 23], [5], [], [15], [6], [], [], [7], [], [], [], [], []],
  #[[51], [43, 50, 52, 59], [42, 44, 58, 60], [35, 49, 53], [34, 36, 41, 45, 57, 61], [33, 37], [27, 48, 54], [26, 28, 40, 46, 56, 62], [25, 29, 32, 38], [19, 55], [18, 20, 47, 63], [24, 30], [17, 21, 39], [11, 16, 22, 31], [10, 12], [9, 13], [23], [8, 14], [3], [2, 4], [1, 5], [15], [0, 6], [], [], [7], [], [], [], [], [], [], [], []],
  #[[52], [44, 51, 53, 60], [43, 45, 59, 61], [36, 50, 54], [35, 37, 42, 46, 58, 62], [34, 38], [28, 49, 55], [27, 29, 41, 47, 57, 63], [26, 30, 33, 39], [20, 48], [19, 21, 40, 56], [25, 31], [18, 22, 32], [12, 17, 23, 24], [11, 13], [10, 14], [16], [9, 15], [4], [3, 5], [2, 6], [8], [1, 7], [], [], [0], [], [], [], [], [], [], [], []],
  #[[53], [45, 52, 54, 61], [44, 46, 60, 62], [37, 51, 55], [36, 38, 43, 47, 59, 63], [35, 39], [29, 50], [28, 30, 42, 58], [27, 31, 34], [21, 49], [20, 22, 41, 57], [26], [19, 23, 33], [13, 18, 25, 48], [12, 14, 40, 56], [11, 15, 32], [17], [10, 24], [5], [4, 6], [3, 7], [9, 16], [2], [], [8], [1], [], [], [0], [], [], [], [], []],
  #[[54], [46, 53, 55, 62], [45, 47, 61, 63], [38, 52], [37, 39, 44, 60], [36], [30, 51], [29, 31, 43, 59], [28, 35], [22, 50], [21, 23, 42, 58], [27], [20, 34], [14, 19, 26, 49], [13, 15, 41, 57], [12, 33], [18], [11, 25], [6, 48], [5, 7, 40, 56], [4, 32], [10, 17], [3, 24], [], [9], [2, 16], [], [], [1, 8], [], [0], [], [], []],
  #[[55], [47, 54, 63], [46, 62], [39, 53], [38, 45, 61], [37], [31, 52], [30, 44, 60], [29, 36], [23, 51], [22, 43, 59], [28], [21, 35], [15, 20, 27, 50], [14, 42, 58], [13, 34], [19], [12, 26], [7, 49], [6, 41, 57], [5, 33], [11, 18], [4, 25], [48], [10, 40, 56], [3, 17], [32], [24], [2, 9], [16], [1], [8], [0], []],
  #[[56], [48, 57], [49], [40, 58], [41, 50], [42], [32, 59], [33, 51], [34, 43], [24, 60], [25, 52], [35], [26, 44], [16, 27, 36, 61], [17, 53], [18, 45], [28], [19, 37], [8, 62], [9, 54], [10, 46], [20, 29], [11, 38], [0, 63], [1, 21, 55], [12, 30], [2, 47], [3, 39], [13, 22], [4, 31], [14], [5, 23], [6, 15], [7]],
  #[[57], [49, 56, 58], [48, 50], [41, 59], [40, 42, 51], [43], [33, 60], [32, 34, 52], [35, 44], [25, 61], [24, 26, 53], [36], [27, 45], [17, 28, 37, 62], [16, 18, 54], [19, 46], [29], [20, 38], [9, 63], [8, 10, 55], [11, 47], [21, 30], [12, 39], [1], [0, 2, 22], [13, 31], [3], [4], [14, 23], [5], [15], [6], [7], []],
  #[[58], [50, 57, 59], [49, 51], [42, 56, 60], [41, 43, 48, 52], [40, 44], [34, 61], [33, 35, 53], [32, 36, 45], [26, 62], [25, 27, 54], [37], [24, 28, 46], [18, 29, 38, 63], [17, 19, 55], [16, 20, 47], [30], [21, 39], [10], [9, 11], [8, 12], [22, 31], [13], [2], [1, 3, 23], [14], [0, 4], [5], [15], [6], [], [7], [], []],
  #[[59], [51, 58, 60], [50, 52], [43, 57, 61], [42, 44, 49, 53], [41, 45], [35, 56, 62], [34, 36, 48, 54], [33, 37, 40, 46], [27, 63], [26, 28, 55], [32, 38], [25, 29, 47], [19, 24, 30, 39], [18, 20], [17, 21], [31], [16, 22], [11], [10, 12], [9, 13], [23], [8, 14], [3], [2, 4], [15], [1, 5], [0, 6], [], [7], [], [], [], []],
  #[[60], [52, 59, 61], [51, 53], [44, 58, 62], [43, 45, 50, 54], [42, 46], [36, 57, 63], [35, 37, 49, 55], [34, 38, 41, 47], [28, 56], [27, 29, 48], [33, 39], [26, 30, 40], [20, 25, 31, 32], [19, 21], [18, 22], [24], [17, 23], [12], [11, 13], [10, 14], [16], [9, 15], [4], [3, 5], [8], [2, 6], [1, 7], [], [0], [], [], [], []],
  #[[61], [53, 60, 62], [52, 54], [45, 59, 63], [44, 46, 51, 55], [43, 47], [37, 58], [36, 38, 50], [35, 39, 42], [29, 57], [28, 30, 49], [34], [27, 31, 41], [21, 26, 33, 56], [20, 22, 48], [19, 23, 40], [25], [18, 32], [13], [12, 14], [11, 15], [17, 24], [10], [5], [4, 6, 16], [9], [3, 7], [2], [8], [1], [], [0], [], []],
  #[[62], [54, 61, 63], [53, 55], [46, 60], [45, 47, 52], [44], [38, 59], [37, 39, 51], [36, 43], [30, 58], [29, 31, 50], [35], [28, 42], [22, 27, 34, 57], [21, 23, 49], [20, 41], [26], [19, 33], [14, 56], [13, 15, 48], [12, 40], [18, 25], [11, 32], [6], [5, 7, 17], [10, 24], [4], [3], [9, 16], [2], [8], [1], [0], []],
  #[[63], [55, 62], [54], [47, 61], [46, 53], [45], [39, 60], [38, 52], [37, 44], [31, 59], [30, 51], [36], [29, 43], [23, 28, 35, 58], [22, 50], [21, 42], [27], [20, 34], [15, 57], [14, 49], [13, 41], [19, 26], [12, 33], [7, 56], [6, 18, 48], [11, 25], [5, 40], [4, 32], [10, 17], [3, 24], [9], [2, 16], [1, 8], [0]]]

def choices (a : ℕ) (r : ℕ) : List ℕ :=
  (choiceTable[a]!)[r]!

def coordCode (code : ℕ) : IPoint := intPoint (pointUncode code)

def boxedHits (a b c d : IPoint) : Bool :=
  decide (overlap a.1 b.1 c.1 d.1) && decide (overlap a.2 b.2 c.2 d.2) && hits a b c d

def clearOf (a b : IPoint) : List ℕ → Bool
  | c :: d :: rest => !boxedHits a b (coordCode c) (coordCode d) && clearOf a b (d :: rest)
  | _ => true

def next (a : ℕ) (previous : List ℕ) (bound need : ℕ) : List (ℕ × ℕ) :=
  (List.range' need (bound - need)).flatMap fun r =>
    ((choices a r).filter (fun c => clearOf (coordCode a) (coordCode c) previous)).map
      (fun c => (c,r))

/-- Explore decreasing ranks, requiring disjointness for the tested pairs of nonconsecutive segments. -/
def search (a : ℕ) (previous : List ℕ) (bound : ℕ) : ℕ → Bool
  | 0 => true
  | need + 1 => (next a previous bound (need+1)).any fun x =>
      search x.1 (a :: previous) x.2 need

theorem pointUncode_code (a : Point) : pointUncode (pointCode a) = a := by
  apply Prod.ext <;> apply Fin.ext
  · change (a.1.val * 8 + a.2.val) / 8 % 8 = a.1.val
    omega
  · change (a.1.val * 8 + a.2.val) % 8 = a.2.val
    omega

theorem coordCode_code (a : Point) : coordCode (pointCode a) = intPoint a := by
  simp only [coordCode, pointUncode_code]

private theorem choice_row_0 : ∀ y u v : Fin 8, pointCode (u,v) ∈ choices (pointCode (0,y)) (stepRank (0,y) (u,v)) := by decide
private theorem choice_row_1 : ∀ y u v : Fin 8, pointCode (u,v) ∈ choices (pointCode (1,y)) (stepRank (1,y) (u,v)) := by decide
private theorem choice_row_2 : ∀ y u v : Fin 8, pointCode (u,v) ∈ choices (pointCode (2,y)) (stepRank (2,y) (u,v)) := by decide
private theorem choice_row_3 : ∀ y u v : Fin 8, pointCode (u,v) ∈ choices (pointCode (3,y)) (stepRank (3,y) (u,v)) := by decide
private theorem choice_row_4 : ∀ y u v : Fin 8, pointCode (u,v) ∈ choices (pointCode (4,y)) (stepRank (4,y) (u,v)) := by decide
private theorem choice_row_5 : ∀ y u v : Fin 8, pointCode (u,v) ∈ choices (pointCode (5,y)) (stepRank (5,y) (u,v)) := by decide
private theorem choice_row_6 : ∀ y u v : Fin 8, pointCode (u,v) ∈ choices (pointCode (6,y)) (stepRank (6,y) (u,v)) := by decide
private theorem choice_row_7 : ∀ y u v : Fin 8, pointCode (u,v) ∈ choices (pointCode (7,y)) (stepRank (7,y) (u,v)) := by decide
theorem choices_complete (a b : Point) : pointCode b ∈ choices (pointCode a) (stepRank a b) := by
  rcases a with ⟨x,y⟩
  rcases b with ⟨u,v⟩
  fin_cases x
  · exact choice_row_0 y u v
  · exact choice_row_1 y u v
  · exact choice_row_2 y u v
  · exact choice_row_3 y u v
  · exact choice_row_4 y u v
  · exact choice_row_5 y u v
  · exact choice_row_6 y u v
  · exact choice_row_7 y u v

theorem absDelta_sq (a b : Fin 8) :
    ((absDelta a b).val : ℤ)^2 = ((a.val : ℤ) - b.val)^2 := by
  rcases le_total a.val b.val with h | h
  · have hh : ((absDelta a b).val : ℤ) = (b.val : ℤ) - a.val := by
      simp only [absDelta, max_eq_right h, min_eq_left h]
      omega
    rw [hh]
    ring
  · have hh : ((absDelta a b).val : ℤ) = (a.val : ℤ) - b.val := by
      simp only [absDelta, max_eq_left h, min_eq_right h]
      omega
    rw [hh]

def lengthSet : Finset ℤ := lens.toFinset

def score (ℓ : ℤ) : ℕ := (lengthSet.filter (· < ℓ)).card

theorem sq_sum_mem : ∀ dx dy : Fin 8, (dx.val : ℤ)^2 + (dy.val : ℤ)^2 ∈ lengthSet := by
  decide

theorem rank_table_spec : ∀ dx dy : Fin 8,
    (rankTable[dx.val]!)[dy.val]! = score ((dx.val : ℤ)^2 + (dy.val : ℤ)^2) := by
  decide

theorem stepRank_eq_score (a b : Point) : stepRank a b = score (lengthSq a b) := by
  unfold stepRank lengthSq
  rw [rank_table_spec, absDelta_sq, absDelta_sq]

theorem length_mem (a b : Point) : lengthSq a b ∈ lengthSet := by
  have h := sq_sum_mem (absDelta a.1 b.1) (absDelta a.2 b.2)
  rwa [absDelta_sq, absDelta_sq] at h

theorem score_lt_of_lt {x y : ℤ} (hx : x ∈ lengthSet) (hxy : x < y) :
    score x < score y := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro z hz
    rcases Finset.mem_filter.mp hz with ⟨hz, hz'⟩
    exact Finset.mem_filter.mpr ⟨hz, hz'.trans hxy⟩
  · intro h
    have hx₂ : x ∈ lengthSet.filter (· < y) := Finset.mem_filter.mpr ⟨hx, hxy⟩
    rw [← h] at hx₂
    exact (lt_irrefl _ (Finset.mem_filter.mp hx₂).2)

theorem stepRank_lt {a b c d : Point} (h : lengthSq a b < lengthSq c d) :
    stepRank a b < stepRank c d := by
  rw [stepRank_eq_score, stepRank_eq_score]
  exact score_lt_of_lt (length_mem a b) h

theorem stepRank_lt_top (a b : Point) : stepRank a b < 34 := by
  have hc : lengthSet.card = 34 := by decide
  have hc' : (lengthSet.filter (· < lengthSq a b)).card < lengthSet.card := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
    intro h
    have hm := length_mem a b
    rw [← h] at hm
    exact lt_irrefl _ (Finset.mem_filter.mp hm).2
  rw [stepRank_eq_score, ← hc]
  exact hc'

theorem stepRank_pos {a b : Point} (hab : a ≠ b) : 0 < stepRank a b := by
  have h : 0 < lengthSq a b := by
    unfold lengthSq
    by_cases h₁ : a.1.val = b.1.val
    · have h₂ : a.2.val ≠ b.2.val :=
        fun h₂ => hab (Prod.ext (Fin.ext h₁) (Fin.ext h₂))
      have h₂' : (a.2.val : ℤ) - b.2.val ≠ 0 := by omega
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h₂')
    · have h₁' : (a.1.val : ℤ) - b.1.val ≠ 0 := by omega
      exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h₁') (sq_nonneg _)
  rw [stepRank_eq_score]
  exact Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨by decide, h⟩⟩

theorem coordinates_intPoint (p : Point) : toReal (intPoint p) = coordinates p := by
  simp [toReal, intPoint, coordinates]

def past (p : ℕ → Point) : ℕ → List ℕ
  | 0 => []
  | m+1 => pointCode (p m) :: past p m

theorem clearOf_past {p : ℕ → Point} {a b : IPoint} (m : ℕ)
    (h : ∀ i, i+1 < m → hits a b (intPoint (p (i+1))) (intPoint (p i)) = false) :
    clearOf a b (past p m) = true := by
  induction m with
  | zero => rfl
  | succ m ih =>
      cases m with
      | zero => rfl
      | succ j =>
          have hj := h j (by omega)
          have htail := ih (fun i hi => h i (by omega))
          change (!boxedHits a b (coordCode (pointCode (p (j+1)))) (coordCode (pointCode (p j))) &&
            clearOf a b (past p (j+1))) = true
          simp [coordCode_code, boxedHits, hj, htail]

def descending (p : ℕ → Point) : Prop :=
  (∀ i, i < 19 → 0 < stepRank (p i) (p (i+1))) ∧
  (∀ i, i+1 < 19 → stepRank (p (i+1)) (p (i+2)) < stepRank (p i) (p (i+1))) ∧
  ∀ i j, i+1 < j → j < 19 →
    hits (intPoint (p j)) (intPoint (p (j+1))) (intPoint (p (i+1))) (intPoint (p i)) = false

theorem rank_needed {p : ℕ → Point} (hp : descending p) :
    ∀ (t m : ℕ), m+t ≤ 19 → 0 < t → t ≤ stepRank (p m) (p (m+1)) := by
  intro t
  induction t with
  | zero => intro m hm h; omega
  | succ t ih =>
      intro m hm _
      by_cases ht : t = 0
      · have h := hp.1 m (by omega)
        omega
      · have h₁ := hp.2.1 m (by omega)
        have h₂ := ih (m+1) (by omega) (by omega)
        rw [show m+1+1 = m+2 by omega] at h₂
        omega

theorem search_of_descending {p : ℕ → Point} (hp : descending p) :
    ∀ (need m bound : ℕ), m+need = 19 →
      (0 < need → stepRank (p m) (p (m+1)) < bound) →
      search (pointCode (p m)) (past p m) bound need = true := by
  intro need
  induction need with
  | zero => intros; rfl
  | succ need ih =>
      intro m bound hm hbound
      let r := stepRank (p m) (p (m+1))
      have hr₁ : need+1 ≤ r := rank_needed hp _ _ (by omega) (by omega)
      have hr₂ : r < bound := hbound (by omega)
      have hk : clearOf (intPoint (p m)) (intPoint (p (m+1))) (past p m) = true :=
        clearOf_past m (fun i hi => hp.2.2 i m hi (by omega))
      simp only [search]
      apply List.any_eq_true.mpr
      refine ⟨(pointCode (p (m+1)), r), ?_, ?_⟩
      · unfold next
        apply List.mem_flatMap.mpr
        refine ⟨r, List.mem_range'_1.mpr ⟨hr₁, by omega⟩, ?_⟩
        apply List.mem_map.mpr
        refine ⟨pointCode (p (m+1)), List.mem_filter.mpr ⟨choices_complete (p m) (p (m+1)), ?_⟩, rfl⟩
        simpa only [coordCode_code] using hk
      · change search (pointCode (p (m+1))) (past p (m+1)) r need = true
        apply ih (m+1) r (by omega)
        intro hn
        simpa only [show m+1+1 = m+2 by omega] using hp.2.1 m (by omega)

def flipCoord (f : Bool) (i : Fin 8) : Fin 8 :=
  if f then ⟨7-i.val, by omega⟩ else i

def orient (fx fy sw : Bool) (p : Point) : Point :=
  let x := flipCoord fx p.1
  let y := flipCoord fy p.2
  if sw then (y,x) else (x,y)

def flipReal (f : Bool) (x : ℝ) : ℝ := if f then 7-x else x

def orientReal (fx fy sw : Bool) (p : RPoint) : RPoint :=
  let x := flipReal fx p.1
  let y := flipReal fy p.2
  if sw then (y,x) else (x,y)

theorem flipCoord_real (f : Bool) (x : Fin 8) :
    ((flipCoord f x).val : ℝ) = flipReal f x.val := by
  cases f with
  | false => rfl
  | true =>
      change ((7 - x.val : ℕ) : ℝ) = 7 - x.val
      rw [Nat.cast_sub (show x.val ≤ 7 by omega)]
      norm_num

theorem orient_coordinates (fx fy sw : Bool) (p : Point) :
    coordinates (orient fx fy sw p) = orientReal fx fy sw (coordinates p) := by
  cases sw <;> apply Prod.ext <;> apply flipCoord_real

theorem orientReal_inj (fx fy sw : Bool) : Function.Injective (orientReal fx fy sw) := by
  intro p q h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  apply Prod.ext
  all_goals
    cases sw <;> cases fx <;> cases fy <;>
      simp [orientReal, flipReal] at h₁ h₂ <;> first | assumption | linarith

theorem orientReal_mix (fx fy sw : Bool) (a b : RPoint) (t : ℝ) :
    mix (orientReal fx fy sw a) (orientReal fx fy sw b) t =
      orientReal fx fy sw (mix a b t) := by
  cases sw <;> cases fx <;> cases fy <;> apply Prod.ext <;>
    simp [orientReal, flipReal, mix] <;> ring

theorem orient_segment_disjoint (fx fy sw : Bool) {a b c d : Point}
    (h : Disjoint (segment ℝ (coordinates a) (coordinates b))
      (segment ℝ (coordinates c) (coordinates d))) :
    Disjoint (segment ℝ (coordinates (orient fx fy sw a)) (coordinates (orient fx fy sw b)))
      (segment ℝ (coordinates (orient fx fy sw c)) (coordinates (orient fx fy sw d))) := by
  apply Set.disjoint_left.mpr
  intro z hz hw
  rw [orient_coordinates, orient_coordinates] at hz hw
  obtain ⟨t, ht, he₁⟩ := mem_seg.mp hz
  obtain ⟨s, hs, he₂⟩ := mem_seg.mp hw
  rw [orientReal_mix] at he₁ he₂
  exact seg_meet_of_mix ht hs (orientReal_inj fx fy sw (he₁.trans he₂.symm)) h

theorem flipCoord_sq (f : Bool) (x y : Fin 8) :
    (((flipCoord f x).val : ℤ) - (flipCoord f y).val)^2 = ((x.val : ℤ)-y.val)^2 := by
  cases f with
  | false => rfl
  | true =>
      change (((7-x.val : ℕ) : ℤ)-((7-y.val : ℕ) : ℤ))^2 = _
      rw [Nat.cast_sub (show x.val ≤ 7 by omega), Nat.cast_sub (show y.val ≤ 7 by omega)]
      ring

theorem orient_rank (fx fy sw : Bool) (a b : Point) :
    stepRank (orient fx fy sw a) (orient fx fy sw b) = stepRank a b := by
  rw [stepRank_eq_score, stepRank_eq_score]
  congr 1
  cases sw
  · change (((flipCoord fx a.1).val : ℤ)-(flipCoord fx b.1).val)^2 +
        (((flipCoord fy a.2).val : ℤ)-(flipCoord fy b.2).val)^2 = _
    rw [flipCoord_sq, flipCoord_sq]
    rfl
  · change (((flipCoord fy a.2).val : ℤ)-(flipCoord fy b.2).val)^2 +
        (((flipCoord fx a.1).val : ℤ)-(flipCoord fx b.1).val)^2 = _
    rw [flipCoord_sq, flipCoord_sq]
    exact add_comm _ _

theorem flipCoord_small (x : Fin 8) : (flipCoord (decide (4 ≤ x.val)) x).val ≤ 3 := by
  unfold flipCoord
  by_cases h : 4 ≤ x.val
  · simp [h] <;> omega
  · simp [h] <;> omega

theorem orient_canonical (p : Point) :
    ∃ fx fy sw : Bool,
      (orient fx fy sw p).1.val ≤ (orient fx fy sw p).2.val ∧
      (orient fx fy sw p).2.val ≤ 3 := by
  let fx := decide (4 ≤ p.1.val)
  let fy := decide (4 ≤ p.2.val)
  rcases le_total (flipCoord fx p.1).val (flipCoord fy p.2).val with h | h
  · exact ⟨fx, fy, false, h, flipCoord_small p.2⟩
  · exact ⟨fx, fy, true, h, flipCoord_small p.1⟩

theorem length_comm {n : ℕ} (a b : GridPoint n) : lengthSq a b = lengthSq b a := by
  unfold lengthSq
  ring

noncomputable def reversed {k : ℕ} (path : Fin (k+1) → Point) (i : ℕ) : Point :=
  if h : 19-i ≤ k then path ⟨19-i, by omega⟩ else (0,0)

theorem reversed_at {k : ℕ} (path : Fin (k+1) → Point) (hk : 19 ≤ k) (i : ℕ) :
    reversed path i = path ⟨19-i, by omega⟩ := by
  unfold reversed
  rw [dif_pos (by omega)]

theorem reversed_descending {k : ℕ} {path : Fin (k+1) → Point}
    (hk : 19 ≤ k) (hp : Nontouching path)
    (hm : StrictMono (fun i : Fin k => lengthSq (path i.castSucc) (path i.succ)))
    (fx fy sw : Bool) :
    descending (fun i => orient fx fy sw (reversed path i)) := by
  have rv (i : ℕ) (hi : i < 19) :
      reversed path i = path (⟨18-i, by omega⟩ : Fin k).succ ∧
      reversed path (i+1) = path (⟨18-i, by omega⟩ : Fin k).castSucc := by
    rw [reversed_at path hk, reversed_at path hk]
    constructor <;> congr 1 <;> apply Fin.ext <;>
      simp only [Fin.val_succ, Fin.val_castSucc] <;> omega
  have len (i : ℕ) (hi : i < 19) :
      lengthSq (reversed path i) (reversed path (i+1)) =
        lengthSq (path (⟨18-i, by omega⟩ : Fin k).castSucc)
          (path (⟨18-i, by omega⟩ : Fin k).succ) := by
    rw [(rv i hi).1, (rv i hi).2, length_comm]
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    rw [orient_rank, (rv i hi).1, (rv i hi).2]
    apply stepRank_pos
    intro he
    have hval := congrArg Fin.val (hp.1 he)
    simp only [Fin.val_succ, Fin.val_castSucc] at hval
    omega
  · intro i hi
    simp only [orient_rank]
    apply stepRank_lt
    rw [len (i+1) hi, len i (by omega)]
    apply hm
    change 18-(i+1) < 18-i
    omega
  · intro i j hij hj
    by_contra hn
    have hno := hits_sound (Bool.eq_true_of_not_eq_false hn)
    simp only [coordinates_intPoint, (rv j hj).1, (rv j hj).2,
      (rv i (by omega : i < 19)).1, (rv i (by omega : i < 19)).2] at hno
    let u : Fin k := ⟨18-j, by omega⟩
    let v : Fin k := ⟨18-i, by omega⟩
    have huv : u < v := by change 18-j < 18-i; omega
    have hnuv : u.val+1 ≠ v.val := by change 18-j+1 ≠ 18-i; omega
    have hd := hp.2 u v huv
    rw [if_neg hnuv] at hd
    unfold edge at hd
    rw [segment_symm ℝ (coordinates (path u.castSucc)) (coordinates (path u.succ))] at hd
    exact hno (orient_segment_disjoint fx fy sw hd)

theorem adjacent_sound {a b c : IPoint} (h : detI (a-b) (c-b) ≠ 0) :
    segment ℝ (toReal a) (toReal b) ∩ segment ℝ (toReal b) (toReal c) = {toReal b} := by
  apply Set.Subset.antisymm
  · rintro z ⟨hz, hz'⟩
    rw [segment_symm ℝ (toReal a) (toReal b)] at hz
    obtain ⟨t, ht, ht'⟩ := mem_seg.mp hz
    obtain ⟨s, hs, hs'⟩ := mem_seg.mp hz'
    have he := ht'.trans hs'.symm
    have hr : detR (toReal a-toReal b) (toReal c-toReal b) ≠ 0 := by
      rw [← cast_det_sub]
      exact_mod_cast h
    have hd' : t * detR (toReal a-toReal b) (toReal c-toReal b) = 0 := calc
      _ = detR (toReal b-toReal b) (toReal c-toReal b) := (transverse_dets he).1
      _ = 0 := by simp [detR]
    have ht₀ : t = 0 := (mul_eq_zero.mp hd').resolve_right hr
    rw [ht₀] at ht'
    simpa [mix, eq_comm] using ht'
  · rintro z hz
    have hz' : z = toReal b := Set.mem_singleton_iff.mp hz
    subst z
    exact ⟨right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩

def witnessPoints : Array Point := #[
  (0,7),(0,1),(1,7),(4,7),(1,6),(2,6),(1,4),(3,6),(1,3),(4,6),(1,2),(5,7),(0,0),
  (6,7),(1,1),(5,5),(2,0),(6,6),(3,0),(4,1),(6,5),(4,0),(7,7),(5,0),(7,6),(6,2),
  (6,0),(7,5),(7,1)]

def witness (i : Fin 29) : Point := witnessPoints[i.val]!

theorem witness_inj : Function.Injective witness := by
  change ∀ i j : Fin 29, witness i = witness j → i = j
  decide

theorem witness_lengths :
    Function.Injective (fun i : Fin 28 => lengthSq (witness i.castSucc) (witness i.succ)) := by
  change ∀ i j : Fin 28,
    lengthSq (witness i.castSucc) (witness i.succ) =
      lengthSq (witness j.castSucc) (witness j.succ) → i = j
  decide

theorem witness_geometry :
    ∀ i j : Fin 28, i < j →
      if i.val+1 = j.val then
        detI (intPoint (witness i.castSucc) - intPoint (witness i.succ))
          (intPoint (witness j.succ) - intPoint (witness i.succ)) ≠ 0
      else
        apart (intPoint (witness i.castSucc)) (intPoint (witness i.succ))
          (intPoint (witness j.castSucc)) (intPoint (witness j.succ)) := by
  decide

theorem witness_nontouching : Nontouching witness := by
  refine ⟨witness_inj, ?_⟩
  intro i j hij
  have hc := witness_geometry i j hij
  by_cases he : i.val+1 = j.val
  · rw [if_pos he] at hc ⊢
    have e : i.succ = j.castSucc := Fin.ext he
    have h := adjacent_sound hc
    simp only [coordinates_intPoint] at h
    simpa only [edge, e] using h
  · rw [if_neg he] at hc ⊢
    have h := apart_sound hc
    simpa only [edge, coordinates_intPoint] using h

theorem distinct_ge : 28 ≤ maxSteps 8 (fun _ => Function.Injective) := by
  unfold maxSteps
  apply le_csSup
  · use 64
    rintro k ⟨p, hp, _⟩
    have h : k+1 ≤ 64 := by
      simpa only [Fintype.card_fin, Fintype.card_prod] using
        Fintype.card_le_of_injective p hp.1
    omega
  · exact ⟨witness, witness_nontouching, witness_lengths⟩

/- The closed search is split at concrete prefixes to keep each computation small. -/
private theorem certificate0 :
    search 14 [0] 19 18 = false := by
  rfl

private theorem certificate1 :
    search 49 [0] 19 18 = false := by
  rfl

private theorem certificate2 :
    search 22 [0] 20 18 = false := by
  rfl

private theorem certificate3 :
    search 50 [0] 20 18 = false := by
  rfl

private theorem certificate4 :
    search 37 [0] 21 18 = false := by
  rfl

private theorem certificate5 :
    search 44 [0] 21 18 = false := by
  rfl

private theorem certificate6 :
    search 30 [0] 22 18 = false := by
  rfl

private theorem certificate7 :
    search 51 [0] 22 18 = false := by
  rfl

private theorem certificate8 :
    search 1 [7, 0] 18 17 = false := by
  rfl

private theorem certificate9 :
    search 55 [7, 0] 18 17 = false := by
  rfl

private theorem certificate10 :
    search 9 [7, 0] 19 17 = false := by
  rfl

private theorem certificate11 :
    search 54 [7, 0] 19 17 = false := by
  rfl

private theorem certificate12 :
    search 17 [7, 0] 20 17 = false := by
  rfl

private theorem certificate13 :
    search 53 [7, 0] 20 17 = false := by
  rfl

private theorem certificate14 :
    search 34 [7, 0] 21 17 = false := by
  rfl

private theorem certificate15 :
    search 43 [7, 0] 21 17 = false := by
  rfl

private theorem certificate16 :
    search 25 [7, 0] 22 17 = false := by
  rfl

private theorem certificate17 :
    search 52 [7, 0] 22 17 = false := by
  rfl

private theorem certificate18 :
    search 7 [0] 23 18 = false := by
  have h : next 7 [0] 23 18 = [(1, 18), (55, 18), (9, 19), (54, 19), (17, 20), (53, 20), (34, 21), (43, 21), (25, 22), (52, 22)] := by rfl
  rewrite [search, h]
  simp only [List.any_cons, List.any_nil, certificate8, certificate9, certificate10, certificate11, certificate12, certificate13, certificate14, certificate15, certificate16, certificate17, Bool.or_self]

private theorem certificate19 :
    search 8 [56, 0] 18 17 = false := by
  rfl

private theorem certificate20 :
    search 62 [56, 0] 18 17 = false := by
  rfl

private theorem certificate21 :
    search 9 [56, 0] 19 17 = false := by
  rfl

private theorem certificate22 :
    search 54 [56, 0] 19 17 = false := by
  rfl

private theorem certificate23 :
    search 10 [56, 0] 20 17 = false := by
  rfl

private theorem certificate24 :
    search 46 [56, 0] 20 17 = false := by
  rfl

private theorem certificate25 :
    search 20 [56, 0] 21 17 = false := by
  rfl

private theorem certificate26 :
    search 29 [56, 0] 21 17 = false := by
  rfl

private theorem certificate27 :
    search 11 [56, 0] 22 17 = false := by
  rfl

private theorem certificate28 :
    search 38 [56, 0] 22 17 = false := by
  rfl

private theorem certificate29 :
    search 56 [0] 23 18 = false := by
  have h : next 56 [0] 23 18 = [(8, 18), (62, 18), (9, 19), (54, 19), (10, 20), (46, 20), (20, 21), (29, 21), (11, 22), (38, 22)] := by rfl
  rewrite [search, h]
  simp only [List.any_cons, List.any_nil, certificate19, certificate20, certificate21, certificate22, certificate23, certificate24, certificate25, certificate26, certificate27, certificate28, Bool.or_self]

private theorem certificate30 :
    search 9 [15, 0] 18 17 = false := by
  rfl

private theorem certificate31 :
    search 63 [15, 0] 18 17 = false := by
  rfl

private theorem certificate32 :
    search 1 [15, 0] 19 17 = false := by
  rfl

private theorem certificate33 :
    search 17 [15, 0] 19 17 = false := by
  rfl

private theorem certificate34 :
    search 62 [15, 0] 19 17 = false := by
  rfl

private theorem certificate35 :
    search 25 [15, 0] 20 17 = false := by
  rfl

private theorem certificate36 :
    search 61 [15, 0] 20 17 = false := by
  rfl

private theorem certificate37 :
    search 42 [15, 0] 21 17 = false := by
  rfl

private theorem certificate38 :
    search 51 [15, 0] 21 17 = false := by
  rfl

private theorem certificate39 :
    search 33 [15, 0] 22 17 = false := by
  rfl

private theorem certificate40 :
    search 60 [15, 0] 22 17 = false := by
  rfl

private theorem certificate41 :
    search 37 [8, 15, 0] 17 16 = false := by
  rfl

private theorem certificate42 :
    search 51 [8, 15, 0] 17 16 = false := by
  rfl

private theorem certificate43 :
    search 14 [8, 15, 0] 18 16 = false := by
  rfl

private theorem certificate44 :
    search 56 [8, 15, 0] 18 16 = false := by
  rfl

private theorem certificate45 :
    search 22 [8, 15, 0] 19 16 = false := by
  rfl

private theorem certificate46 :
    search 57 [8, 15, 0] 19 16 = false := by
  rfl

private theorem certificate47 :
    search 30 [8, 15, 0] 20 16 = false := by
  rfl

private theorem certificate48 :
    search 58 [8, 15, 0] 20 16 = false := by
  rfl

private theorem certificate49 :
    search 45 [8, 15, 0] 21 16 = false := by
  rfl

private theorem certificate50 :
    search 52 [8, 15, 0] 21 16 = false := by
  rfl

private theorem certificate51 :
    search 38 [8, 15, 0] 22 16 = false := by
  rfl

private theorem certificate52 :
    search 59 [8, 15, 0] 22 16 = false := by
  rfl

private theorem certificate53 :
    search 8 [15, 0] 23 17 = false := by
  have h : next 8 [15, 0] 23 17 = [(37, 17), (51, 17), (14, 18), (56, 18), (22, 19), (57, 19), (30, 20), (58, 20), (45, 21), (52, 21), (38, 22), (59, 22)] := by rfl
  rewrite [search, h]
  simp only [List.any_cons, List.any_nil, certificate41, certificate42, certificate43, certificate44, certificate45, certificate46, certificate47, certificate48, certificate49, certificate50, certificate51, certificate52, Bool.or_self]

private theorem certificate54 :
    search 15 [0] 24 18 = false := by
  have h : next 15 [0] 24 18 = [(9, 18), (63, 18), (1, 19), (17, 19), (62, 19), (25, 20), (61, 20), (42, 21), (51, 21), (33, 22), (60, 22), (8, 23)] := by rfl
  rewrite [search, h]
  simp only [List.any_cons, List.any_nil, certificate30, certificate31, certificate32, certificate33, certificate34, certificate35, certificate36, certificate37, certificate38, certificate39, certificate40, certificate53, Bool.or_self]

private theorem certificate55 :
    search 45 [0] 24 18 = false := by
  rfl

private theorem certificate56 :
    search 9 [57, 0] 18 17 = false := by
  rfl

private theorem certificate57 :
    search 63 [57, 0] 18 17 = false := by
  rfl

private theorem certificate58 :
    search 8 [57, 0] 19 17 = false := by
  rfl

private theorem certificate59 :
    search 10 [57, 0] 19 17 = false := by
  rfl

private theorem certificate60 :
    search 55 [57, 0] 19 17 = false := by
  rfl

private theorem certificate61 :
    search 11 [57, 0] 20 17 = false := by
  rfl

private theorem certificate62 :
    search 47 [57, 0] 20 17 = false := by
  rfl

private theorem certificate63 :
    search 21 [57, 0] 21 17 = false := by
  rfl

private theorem certificate64 :
    search 30 [57, 0] 21 17 = false := by
  rfl

private theorem certificate65 :
    search 12 [57, 0] 22 17 = false := by
  rfl

private theorem certificate66 :
    search 39 [57, 0] 22 17 = false := by
  rfl

private theorem certificate67 :
    search 30 [1, 57, 0] 17 16 = false := by
  rfl

private theorem certificate68 :
    search 44 [1, 57, 0] 17 16 = false := by
  rfl

private theorem certificate69 :
    search 7 [1, 57, 0] 18 16 = false := by
  rfl

private theorem certificate70 :
    search 49 [1, 57, 0] 18 16 = false := by
  rfl

private theorem certificate71 :
    search 15 [1, 57, 0] 19 16 = false := by
  rfl

private theorem certificate72 :
    search 50 [1, 57, 0] 19 16 = false := by
  rfl

private theorem certificate73 :
    search 23 [1, 57, 0] 20 16 = false := by
  rfl

private theorem certificate74 :
    search 51 [1, 57, 0] 20 16 = false := by
  rfl

private theorem certificate75 :
    search 38 [1, 57, 0] 21 16 = false := by
  rfl

private theorem certificate76 :
    search 45 [1, 57, 0] 21 16 = false := by
  rfl

private theorem certificate77 :
    search 31 [1, 57, 0] 22 16 = false := by
  rfl

private theorem certificate78 :
    search 52 [1, 57, 0] 22 16 = false := by
  rfl

private theorem certificate79 :
    search 1 [57, 0] 23 17 = false := by
  have h : next 1 [57, 0] 23 17 = [(30, 17), (44, 17), (7, 18), (49, 18), (15, 19), (50, 19), (23, 20), (51, 20), (38, 21), (45, 21), (31, 22), (52, 22)] := by rfl
  rewrite [search, h]
  simp only [List.any_cons, List.any_nil, certificate67, certificate68, certificate69, certificate70, certificate71, certificate72, certificate73, certificate74, certificate75, certificate76, certificate77, certificate78, Bool.or_self]

private theorem certificate80 :
    search 57 [0] 24 18 = false := by
  have h : next 57 [0] 24 18 = [(9, 18), (63, 18), (8, 19), (10, 19), (55, 19), (11, 20), (47, 20), (21, 21), (30, 21), (12, 22), (39, 22), (1, 23)] := by rfl
  rewrite [search, h]
  simp only [List.any_cons, List.any_nil, certificate56, certificate57, certificate58, certificate59, certificate60, certificate61, certificate62, certificate63, certificate64, certificate65, certificate66, certificate79, Bool.or_self]

private theorem certificate81 :
    search 38 [0] 25 18 = false := by
  rfl

private theorem certificate82 :
    search 52 [0] 25 18 = false := by
  rfl

private theorem certificate83 :
    search 17 [23, 0] 18 17 = false := by
  rfl

private theorem certificate84 :
    search 9 [23, 0] 19 17 = false := by
  rfl

private theorem certificate85 :
    search 25 [23, 0] 19 17 = false := by
  rfl

private theorem certificate86 :
    search 1 [23, 0] 20 17 = false := by
  rfl

private theorem certificate87 :
    search 33 [23, 0] 20 17 = false := by
  rfl

private theorem certificate88 :
    search 50 [23, 0] 21 17 = false := by
  rfl

private theorem certificate89 :
    search 59 [23, 0] 21 17 = false := by
  rfl

private theorem certificate90 :
    search 41 [23, 0] 22 17 = false := by
  rfl

private theorem certificate91 :
    search 16 [23, 0] 23 17 = false := by
  rfl

private theorem certificate92 :
    search 37 [8, 23, 0] 17 16 = false := by
  rfl

private theorem certificate93 :
    search 51 [8, 23, 0] 17 16 = false := by
  rfl

private theorem certificate94 :
    search 56 [8, 23, 0] 18 16 = false := by
  rfl

private theorem certificate95 :
    search 22 [8, 23, 0] 19 16 = false := by
  rfl

private theorem certificate96 :
    search 57 [8, 23, 0] 19 16 = false := by
  rfl

private theorem certificate97 :
    search 30 [8, 23, 0] 20 16 = false := by
  rfl

private theorem certificate98 :
    search 58 [8, 23, 0] 20 16 = false := by
  rfl

private theorem certificate99 :
    search 45 [8, 23, 0] 21 16 = false := by
  rfl

private theorem certificate100 :
    search 52 [8, 23, 0] 21 16 = false := by
  rfl

private theorem certificate101 :
    search 38 [8, 23, 0] 22 16 = false := by
  rfl

private theorem certificate102 :
    search 59 [8, 23, 0] 22 16 = false := by
  rfl

private theorem certificate103 :
    search 8 [23, 0] 24 17 = false := by
  have h : next 8 [23, 0] 24 17 = [(37, 17), (51, 17), (56, 18), (22, 19), (57, 19), (30, 20), (58, 20), (45, 21), (52, 21), (38, 22), (59, 22)] := by rfl
  rewrite [search, h]
  simp only [List.any_cons, List.any_nil, certificate92, certificate93, certificate94, certificate95, certificate96, certificate97, certificate98, certificate99, certificate100, certificate101, certificate102, Bool.or_self]

private theorem certificate104 :
    search 24 [23, 0] 24 17 = false := by
  rfl

private theorem certificate105 :
    search 58 [23, 0] 24 17 = false := by
  rfl

private theorem certificate106 :
    search 49 [23, 0] 25 17 = false := by
  rfl

private theorem certificate107 :
    search 23 [0] 26 18 = false := by
  have h : next 23 [0] 26 18 = [(17, 18), (9, 19), (25, 19), (1, 20), (33, 20), (50, 21), (59, 21), (41, 22), (16, 23), (8, 24), (24, 24), (58, 24), (49, 25)] := by rfl
  rewrite [search, h]
  simp only [List.any_cons, List.any_nil, certificate83, certificate84, certificate85, certificate86, certificate87, certificate88, certificate89, certificate90, certificate91, certificate103, certificate104, certificate105, certificate106, Bool.or_self]

private theorem certificate108 :
    search 10 [58, 0] 18 17 = false := by
  rfl

private theorem certificate109 :
    search 9 [58, 0] 19 17 = false := by
  rfl

private theorem certificate110 :
    search 11 [58, 0] 19 17 = false := by
  rfl

private theorem certificate111 :
    search 8 [58, 0] 20 17 = false := by
  rfl

private theorem certificate112 :
    search 12 [58, 0] 20 17 = false := by
  rfl

private theorem certificate113 :
    search 22 [58, 0] 21 17 = false := by
  rfl

private theorem certificate114 :
    search 31 [58, 0] 21 17 = false := by
  rfl

private theorem certificate115 :
    search 13 [58, 0] 22 17 = false := by
  rfl

private theorem certificate116 :
    search 2 [58, 0] 23 17 = false := by
  rfl

private theorem certificate117 :
    search 30 [1, 58, 0] 17 16 = false := by
  rfl

private theorem certificate118 :
    search 44 [1, 58, 0] 17 16 = false := by
  rfl

private theorem certificate119 :
    search 7 [1, 58, 0] 18 16 = false := by
  rfl

private theorem certificate120 :
    search 15 [1, 58, 0] 19 16 = false := by
  rfl

private theorem certificate121 :
    search 50 [1, 58, 0] 19 16 = false := by
  rfl

private theorem certificate122 :
    search 23 [1, 58, 0] 20 16 = false := by
  rfl

private theorem certificate123 :
    search 51 [1, 58, 0] 20 16 = false := by
  rfl

private theorem certificate124 :
    search 38 [1, 58, 0] 21 16 = false := by
  rfl

private theorem certificate125 :
    search 45 [1, 58, 0] 21 16 = false := by
  rfl

private theorem certificate126 :
    search 31 [1, 58, 0] 22 16 = false := by
  rfl

private theorem certificate127 :
    search 52 [1, 58, 0] 22 16 = false := by
  rfl

private theorem certificate128 :
    search 1 [58, 0] 24 17 = false := by
  have h : next 1 [58, 0] 24 17 = [(30, 17), (44, 17), (7, 18), (15, 19), (50, 19), (23, 20), (51, 20), (38, 21), (45, 21), (31, 22), (52, 22)] := by rfl
  rewrite [search, h]
  simp only [List.any_cons, List.any_nil, certificate117, certificate118, certificate119, certificate120, certificate121, certificate122, certificate123, certificate124, certificate125, certificate126, certificate127, Bool.or_self]

private theorem certificate129 :
    search 3 [58, 0] 24 17 = false := by
  rfl

private theorem certificate130 :
    search 23 [58, 0] 24 17 = false := by
  rfl

private theorem certificate131 :
    search 14 [58, 0] 25 17 = false := by
  rfl

private theorem certificate132 :
    search 58 [0] 26 18 = false := by
  have h : next 58 [0] 26 18 = [(10, 18), (9, 19), (11, 19), (8, 20), (12, 20), (22, 21), (31, 21), (13, 22), (2, 23), (1, 24), (3, 24), (23, 24), (14, 25)] := by rfl
  rewrite [search, h]
  simp only [List.any_cons, List.any_nil, certificate108, certificate109, certificate110, certificate111, certificate112, certificate113, certificate114, certificate115, certificate116, certificate128, certificate129, certificate130, certificate131, Bool.or_self]

private theorem certificate133 :
    search 25 [31, 0] 18 17 = false := by
  rfl

private theorem certificate134 :
    search 17 [31, 0] 19 17 = false := by
  rfl

private theorem certificate135 :
    search 33 [31, 0] 19 17 = false := by
  rfl

private theorem certificate136 :
    search 9 [31, 0] 20 17 = false := by
  rfl

private theorem certificate137 :
    search 41 [31, 0] 20 17 = false := by
  rfl

private theorem certificate138 :
    search 58 [31, 0] 21 17 = false := by
  rfl

private theorem certificate139 :
    search 1 [31, 0] 22 17 = false := by
  rfl

private theorem certificate140 :
    search 49 [31, 0] 22 17 = false := by
  rfl

private theorem certificate141 :
    search 24 [31, 0] 23 17 = false := by
  rfl

private theorem certificate142 :
    search 16 [31, 0] 24 17 = false := by
  rfl

private theorem certificate143 :
    search 32 [31, 0] 24 17 = false := by
  rfl

private theorem certificate144 :
    search 57 [31, 0] 25 17 = false := by
  rfl

private theorem certificate145 :
    search 37 [8, 31, 0] 17 16 = false := by
  rfl

private theorem certificate146 :
    search 51 [8, 31, 0] 17 16 = false := by
  rfl

private theorem certificate147 :
    search 56 [8, 31, 0] 18 16 = false := by
  rfl

private theorem certificate148 :
    search 57 [8, 31, 0] 19 16 = false := by
  rfl

private theorem certificate149 :
    search 30 [8, 31, 0] 20 16 = false := by
  rfl

private theorem certificate150 :
    search 58 [8, 31, 0] 20 16 = false := by
  rfl

private theorem certificate151 :
    search 45 [8, 31, 0] 21 16 = false := by
  rfl

private theorem certificate152 :
    search 52 [8, 31, 0] 21 16 = false := by
  rfl

private theorem certificate153 :
    search 38 [8, 31, 0] 22 16 = false := by
  rfl

private theorem certificate154 :
    search 59 [8, 31, 0] 22 16 = false := by
  rfl

private theorem certificate155 :
    search 53 [8, 31, 0] 24 16 = false := by
  rfl

private theorem certificate156 :
    search 46 [8, 31, 0] 25 16 = false := by
  rfl

private theorem certificate157 :
    search 60 [8, 31, 0] 25 16 = false := by
  rfl

private theorem certificate158 :
    search 8 [31, 0] 26 17 = false := by
  have h : next 8 [31, 0] 26 17 = [(37, 17), (51, 17), (56, 18), (57, 19), (30, 20), (58, 20), (45, 21), (52, 21), (38, 22), (59, 22), (53, 24), (46, 25), (60, 25)] := by rfl
  rewrite [search, h]
  simp only [List.any_cons, List.any_nil, certificate145, certificate146, certificate147, certificate148, certificate149, certificate150, certificate151, certificate152, certificate153, certificate154, certificate155, certificate156, certificate157, Bool.or_self]

private theorem certificate159 :
    search 40 [31, 0] 26 17 = false := by
  rfl

private theorem certificate160 :
    search 31 [0] 27 18 = false := by
  have h : next 31 [0] 27 18 = [(25, 18), (17, 19), (33, 19), (9, 20), (41, 20), (58, 21), (1, 22), (49, 22), (24, 23), (16, 24), (32, 24), (57, 25), (8, 26), (40, 26)] := by rfl
  rewrite [search, h]
  simp only [List.any_cons, List.any_nil, certificate133, certificate134, certificate135, certificate136, certificate137, certificate138, certificate139, certificate140, certificate141, certificate142, certificate143, certificate144, certificate158, certificate159, Bool.or_self]

private theorem certificate161 :
    search 11 [59, 0] 18 17 = false := by
  rfl

private theorem certificate162 :
    search 10 [59, 0] 19 17 = false := by
  rfl

private theorem certificate163 :
    search 12 [59, 0] 19 17 = false := by
  rfl

private theorem certificate164 :
    search 9 [59, 0] 20 17 = false := by
  rfl

private theorem certificate165 :
    search 13 [59, 0] 20 17 = false := by
  rfl

private theorem certificate166 :
    search 23 [59, 0] 21 17 = false := by
  rfl

private theorem certificate167 :
    search 8 [59, 0] 22 17 = false := by
  rfl

private theorem certificate168 :
    search 14 [59, 0] 22 17 = false := by
  rfl

private theorem certificate169 :
    search 3 [59, 0] 23 17 = false := by
  rfl

private theorem certificate170 :
    search 2 [59, 0] 24 17 = false := by
  rfl

private theorem certificate171 :
    search 4 [59, 0] 24 17 = false := by
  rfl

private theorem certificate172 :
    search 15 [59, 0] 25 17 = false := by
  rfl

private theorem certificate173 :
    search 30 [1, 59, 0] 17 16 = false := by
  rfl

private theorem certificate174 :
    search 44 [1, 59, 0] 17 16 = false := by
  rfl

private theorem certificate175 :
    search 7 [1, 59, 0] 18 16 = false := by
  rfl

private theorem certificate176 :
    search 15 [1, 59, 0] 19 16 = false := by
  rfl

private theorem certificate177 :
    search 23 [1, 59, 0] 20 16 = false := by
  rfl

private theorem certificate178 :
    search 51 [1, 59, 0] 20 16 = false := by
  rfl

private theorem certificate179 :
    search 38 [1, 59, 0] 21 16 = false := by
  rfl

private theorem certificate180 :
    search 45 [1, 59, 0] 21 16 = false := by
  rfl

private theorem certificate181 :
    search 31 [1, 59, 0] 22 16 = false := by
  rfl

private theorem certificate182 :
    search 52 [1, 59, 0] 22 16 = false := by
  rfl

private theorem certificate183 :
    search 46 [1, 59, 0] 24 16 = false := by
  rfl

private theorem certificate184 :
    search 39 [1, 59, 0] 25 16 = false := by
  rfl

private theorem certificate185 :
    search 53 [1, 59, 0] 25 16 = false := by
  rfl

private theorem certificate186 :
    search 1 [59, 0] 26 17 = false := by
  have h : next 1 [59, 0] 26 17 = [(30, 17), (44, 17), (7, 18), (15, 19), (23, 20), (51, 20), (38, 21), (45, 21), (31, 22), (52, 22), (46, 24), (39, 25), (53, 25)] := by rfl
  rewrite [search, h]
  simp only [List.any_cons, List.any_nil, certificate173, certificate174, certificate175, certificate176, certificate177, certificate178, certificate179, certificate180, certificate181, certificate182, certificate183, certificate184, certificate185, Bool.or_self]

private theorem certificate187 :
    search 5 [59, 0] 26 17 = false := by
  rfl

private theorem certificate188 :
    search 59 [0] 27 18 = false := by
  have h : next 59 [0] 27 18 = [(11, 18), (10, 19), (12, 19), (9, 20), (13, 20), (23, 21), (8, 22), (14, 22), (3, 23), (2, 24), (4, 24), (15, 25), (1, 26), (5, 26)] := by rfl
  rewrite [search, h]
  simp only [List.any_cons, List.any_nil, certificate161, certificate162, certificate163, certificate164, certificate165, certificate166, certificate167, certificate168, certificate169, certificate170, certificate171, certificate172, certificate186, certificate187, Bool.or_self]

private theorem certificate189 :
    search 46 [0] 28 18 = false := by
  rfl

private theorem certificate190 :
    search 53 [0] 28 18 = false := by
  rfl

private theorem certificate191 :
    search 33 [39, 0] 18 17 = false := by
  rfl

private theorem certificate192 :
    search 25 [39, 0] 19 17 = false := by
  rfl

private theorem certificate193 :
    search 41 [39, 0] 19 17 = false := by
  rfl

private theorem certificate194 :
    search 17 [39, 0] 20 17 = false := by
  rfl

private theorem certificate195 :
    search 49 [39, 0] 20 17 = false := by
  rfl

private theorem certificate196 :
    search 2 [39, 0] 21 17 = false := by
  rfl

private theorem certificate197 :
    search 9 [39, 0] 22 17 = false := by
  rfl

private theorem certificate198 :
    search 57 [39, 0] 22 17 = false := by
  rfl

private theorem certificate199 :
    search 32 [39, 0] 23 17 = false := by
  rfl

private theorem certificate200 :
    search 24 [39, 0] 24 17 = false := by
  rfl

private theorem certificate201 :
    search 40 [39, 0] 24 17 = false := by
  rfl

private theorem certificate202 :
    search 1 [39, 0] 25 17 = false := by
  rfl

private theorem certificate203 :
    search 16 [39, 0] 26 17 = false := by
  rfl

private theorem certificate204 :
    search 48 [39, 0] 26 17 = false := by
  rfl

private theorem certificate205 :
    search 8 [39, 0] 27 17 = false := by
  rfl

private theorem certificate206 :
    search 56 [39, 0] 27 17 = false := by
  rfl

private theorem certificate207 :
    search 39 [0] 29 18 = false := by
  have h : next 39 [0] 29 18 = [(33, 18), (25, 19), (41, 19), (17, 20), (49, 20), (2, 21), (9, 22), (57, 22), (32, 23), (24, 24), (40, 24), (1, 25), (16, 26), (48, 26), (8, 27), (56, 27)] := by rfl
  rewrite [search, h]
  simp only [List.any_cons, List.any_nil, certificate191, certificate192, certificate193, certificate194, certificate195, certificate196, certificate197, certificate198, certificate199, certificate200, certificate201, certificate202, certificate203, certificate204, certificate205, certificate206, Bool.or_self]

private theorem certificate208 :
    search 12 [60, 0] 18 17 = false := by
  rfl

private theorem certificate209 :
    search 11 [60, 0] 19 17 = false := by
  rfl

private theorem certificate210 :
    search 13 [60, 0] 19 17 = false := by
  rfl

private theorem certificate211 :
    search 10 [60, 0] 20 17 = false := by
  rfl

private theorem certificate212 :
    search 14 [60, 0] 20 17 = false := by
  rfl

private theorem certificate213 :
    search 16 [60, 0] 21 17 = false := by
  rfl

private theorem certificate214 :
    search 9 [60, 0] 22 17 = false := by
  rfl

private theorem certificate215 :
    search 15 [60, 0] 22 17 = false := by
  rfl

private theorem certificate216 :
    search 4 [60, 0] 23 17 = false := by
  rfl

private theorem certificate217 :
    search 3 [60, 0] 24 17 = false := by
  rfl

private theorem certificate218 :
    search 5 [60, 0] 24 17 = false := by
  rfl

private theorem certificate219 :
    search 8 [60, 0] 25 17 = false := by
  rfl

private theorem certificate220 :
    search 2 [60, 0] 26 17 = false := by
  rfl

private theorem certificate221 :
    search 6 [60, 0] 26 17 = false := by
  rfl

private theorem certificate222 :
    search 1 [60, 0] 27 17 = false := by
  rfl

private theorem certificate223 :
    search 7 [60, 0] 27 17 = false := by
  rfl

private theorem certificate224 :
    search 60 [0] 29 18 = false := by
  have h : next 60 [0] 29 18 = [(12, 18), (11, 19), (13, 19), (10, 20), (14, 20), (16, 21), (9, 22), (15, 22), (4, 23), (3, 24), (5, 24), (8, 25), (2, 26), (6, 26), (1, 27), (7, 27)] := by rfl
  rewrite [search, h]
  simp only [List.any_cons, List.any_nil, certificate208, certificate209, certificate210, certificate211, certificate212, certificate213, certificate214, certificate215, certificate216, certificate217, certificate218, certificate219, certificate220, certificate221, certificate222, certificate223, Bool.or_self]

private theorem certificate225 :
    search 54 [0] 30 18 = false := by
  rfl

private theorem certificate226 :
    search 41 [47, 0] 18 17 = false := by
  rfl

private theorem certificate227 :
    search 33 [47, 0] 19 17 = false := by
  rfl

private theorem certificate228 :
    search 49 [47, 0] 19 17 = false := by
  rfl

private theorem certificate229 :
    search 25 [47, 0] 20 17 = false := by
  rfl

private theorem certificate230 :
    search 57 [47, 0] 20 17 = false := by
  rfl

private theorem certificate231 :
    search 3 [47, 0] 21 17 = false := by
  rfl

private theorem certificate232 :
    search 10 [47, 0] 21 17 = false := by
  rfl

private theorem certificate233 :
    search 17 [47, 0] 22 17 = false := by
  rfl

private theorem certificate234 :
    search 40 [47, 0] 23 17 = false := by
  rfl

private theorem certificate235 :
    search 2 [47, 0] 24 17 = false := by
  rfl

private theorem certificate236 :
    search 32 [47, 0] 24 17 = false := by
  rfl

private theorem certificate237 :
    search 48 [47, 0] 24 17 = false := by
  rfl

private theorem certificate238 :
    search 9 [47, 0] 25 17 = false := by
  rfl

private theorem certificate239 :
    search 24 [47, 0] 26 17 = false := by
  rfl

private theorem certificate240 :
    search 56 [47, 0] 26 17 = false := by
  rfl

private theorem certificate241 :
    search 16 [47, 0] 27 17 = false := by
  rfl

private theorem certificate242 :
    search 1 [47, 0] 28 17 = false := by
  rfl

private theorem certificate243 :
    search 8 [47, 0] 29 17 = false := by
  rfl

private theorem certificate244 :
    search 47 [0] 31 18 = false := by
  have h : next 47 [0] 31 18 = [(41, 18), (33, 19), (49, 19), (25, 20), (57, 20), (3, 21), (10, 21), (17, 22), (40, 23), (2, 24), (32, 24), (48, 24), (9, 25), (24, 26), (56, 26), (16, 27), (1, 28), (8, 29)] := by rfl
  rewrite [search, h]
  simp only [List.any_cons, List.any_nil, certificate226, certificate227, certificate228, certificate229, certificate230, certificate231, certificate232, certificate233, certificate234, certificate235, certificate236, certificate237, certificate238, certificate239, certificate240, certificate241, certificate242, certificate243, Bool.or_self]

private theorem certificate245 :
    search 13 [61, 0] 18 17 = false := by
  rfl

private theorem certificate246 :
    search 12 [61, 0] 19 17 = false := by
  rfl

private theorem certificate247 :
    search 14 [61, 0] 19 17 = false := by
  rfl

private theorem certificate248 :
    search 11 [61, 0] 20 17 = false := by
  rfl

private theorem certificate249 :
    search 15 [61, 0] 20 17 = false := by
  rfl

private theorem certificate250 :
    search 17 [61, 0] 21 17 = false := by
  rfl

private theorem certificate251 :
    search 24 [61, 0] 21 17 = false := by
  rfl

private theorem certificate252 :
    search 10 [61, 0] 22 17 = false := by
  rfl

private theorem certificate253 :
    search 5 [61, 0] 23 17 = false := by
  rfl

private theorem certificate254 :
    search 4 [61, 0] 24 17 = false := by
  rfl

private theorem certificate255 :
    search 6 [61, 0] 24 17 = false := by
  rfl

private theorem certificate256 :
    search 16 [61, 0] 24 17 = false := by
  rfl

private theorem certificate257 :
    search 9 [61, 0] 25 17 = false := by
  rfl

private theorem certificate258 :
    search 3 [61, 0] 26 17 = false := by
  rfl

private theorem certificate259 :
    search 7 [61, 0] 26 17 = false := by
  rfl

private theorem certificate260 :
    search 2 [61, 0] 27 17 = false := by
  rfl

private theorem certificate261 :
    search 8 [61, 0] 28 17 = false := by
  rfl

private theorem certificate262 :
    search 1 [61, 0] 29 17 = false := by
  rfl

private theorem certificate263 :
    search 61 [0] 31 18 = false := by
  have h : next 61 [0] 31 18 = [(13, 18), (12, 19), (14, 19), (11, 20), (15, 20), (17, 21), (24, 21), (10, 22), (5, 23), (4, 24), (6, 24), (16, 24), (9, 25), (3, 26), (7, 26), (2, 27), (8, 28), (1, 29)] := by rfl
  rewrite [search, h]
  simp only [List.any_cons, List.any_nil, certificate245, certificate246, certificate247, certificate248, certificate249, certificate250, certificate251, certificate252, certificate253, certificate254, certificate255, certificate256, certificate257, certificate258, certificate259, certificate260, certificate261, certificate262, Bool.or_self]

private theorem certificate264 :
    search 7 [55, 0] 18 17 = false := by
  rfl

private theorem certificate265 :
    search 49 [55, 0] 18 17 = false := by
  rfl

private theorem certificate266 :
    search 6 [55, 0] 19 17 = false := by
  rfl

private theorem certificate267 :
    search 41 [55, 0] 19 17 = false := by
  rfl

private theorem certificate268 :
    search 57 [55, 0] 19 17 = false := by
  rfl

private theorem certificate269 :
    search 5 [55, 0] 20 17 = false := by
  rfl

private theorem certificate270 :
    search 33 [55, 0] 20 17 = false := by
  rfl

private theorem certificate271 :
    search 11 [55, 0] 21 17 = false := by
  rfl

private theorem certificate272 :
    search 18 [55, 0] 21 17 = false := by
  rfl

private theorem certificate273 :
    search 4 [55, 0] 22 17 = false := by
  rfl

private theorem certificate274 :
    search 25 [55, 0] 22 17 = false := by
  rfl

private theorem certificate275 :
    search 48 [55, 0] 23 17 = false := by
  rfl

private theorem certificate276 :
    search 10 [55, 0] 24 17 = false := by
  rfl

private theorem certificate277 :
    search 40 [55, 0] 24 17 = false := by
  rfl

private theorem certificate278 :
    search 56 [55, 0] 24 17 = false := by
  rfl

private theorem certificate279 :
    search 3 [55, 0] 25 17 = false := by
  rfl

private theorem certificate280 :
    search 17 [55, 0] 25 17 = false := by
  rfl

private theorem certificate281 :
    search 32 [55, 0] 26 17 = false := by
  rfl

private theorem certificate282 :
    search 24 [55, 0] 27 17 = false := by
  rfl

private theorem certificate283 :
    search 2 [55, 0] 28 17 = false := by
  rfl

private theorem certificate284 :
    search 9 [55, 0] 28 17 = false := by
  rfl

private theorem certificate285 :
    search 16 [55, 0] 29 17 = false := by
  rfl

private theorem certificate286 :
    search 1 [55, 0] 30 17 = false := by
  rfl

private theorem certificate287 :
    search 8 [55, 0] 31 17 = false := by
  rfl

private theorem certificate288 :
    search 55 [0] 32 18 = false := by
  have h : next 55 [0] 32 18 = [(7, 18), (49, 18), (6, 19), (41, 19), (57, 19), (5, 20), (33, 20), (11, 21), (18, 21), (4, 22), (25, 22), (48, 23), (10, 24), (40, 24), (56, 24), (3, 25), (17, 25), (32, 26), (24, 27), (2, 28), (9, 28), (16, 29), (1, 30), (8, 31)] := by rfl
  rewrite [search, h]
  simp only [List.any_cons, List.any_nil, certificate264, certificate265, certificate266, certificate267, certificate268, certificate269, certificate270, certificate271, certificate272, certificate273, certificate274, certificate275, certificate276, certificate277, certificate278, certificate279, certificate280, certificate281, certificate282, certificate283, certificate284, certificate285, certificate286, certificate287, Bool.or_self]

private theorem certificate289 :
    search 14 [62, 0] 18 17 = false := by
  rfl

private theorem certificate290 :
    search 56 [62, 0] 18 17 = false := by
  rfl

private theorem certificate291 :
    search 13 [62, 0] 19 17 = false := by
  rfl

private theorem certificate292 :
    search 15 [62, 0] 19 17 = false := by
  rfl

private theorem certificate293 :
    search 48 [62, 0] 19 17 = false := by
  rfl

private theorem certificate294 :
    search 12 [62, 0] 20 17 = false := by
  rfl

private theorem certificate295 :
    search 40 [62, 0] 20 17 = false := by
  rfl

private theorem certificate296 :
    search 18 [62, 0] 21 17 = false := by
  rfl

private theorem certificate297 :
    search 25 [62, 0] 21 17 = false := by
  rfl

private theorem certificate298 :
    search 11 [62, 0] 22 17 = false := by
  rfl

private theorem certificate299 :
    search 32 [62, 0] 22 17 = false := by
  rfl

private theorem certificate300 :
    search 6 [62, 0] 23 17 = false := by
  rfl

private theorem certificate301 :
    search 5 [62, 0] 24 17 = false := by
  rfl

private theorem certificate302 :
    search 7 [62, 0] 24 17 = false := by
  rfl

private theorem certificate303 :
    search 17 [62, 0] 24 17 = false := by
  rfl

private theorem certificate304 :
    search 10 [62, 0] 25 17 = false := by
  rfl

private theorem certificate305 :
    search 24 [62, 0] 25 17 = false := by
  rfl

private theorem certificate306 :
    search 4 [62, 0] 26 17 = false := by
  rfl

private theorem certificate307 :
    search 3 [62, 0] 27 17 = false := by
  rfl

private theorem certificate308 :
    search 9 [62, 0] 28 17 = false := by
  rfl

private theorem certificate309 :
    search 16 [62, 0] 28 17 = false := by
  rfl

private theorem certificate310 :
    search 2 [62, 0] 29 17 = false := by
  rfl

private theorem certificate311 :
    search 8 [62, 0] 30 17 = false := by
  rfl

private theorem certificate312 :
    search 1 [62, 0] 31 17 = false := by
  rfl

private theorem certificate313 :
    search 62 [0] 32 18 = false := by
  have h : next 62 [0] 32 18 = [(14, 18), (56, 18), (13, 19), (15, 19), (48, 19), (12, 20), (40, 20), (18, 21), (25, 21), (11, 22), (32, 22), (6, 23), (5, 24), (7, 24), (17, 24), (10, 25), (24, 25), (4, 26), (3, 27), (9, 28), (16, 28), (2, 29), (8, 30), (1, 31)] := by rfl
  rewrite [search, h]
  simp only [List.any_cons, List.any_nil, certificate289, certificate290, certificate291, certificate292, certificate293, certificate294, certificate295, certificate296, certificate297, certificate298, certificate299, certificate300, certificate301, certificate302, certificate303, certificate304, certificate305, certificate306, certificate307, certificate308, certificate309, certificate310, certificate311, certificate312, Bool.or_self]

private theorem certificate314 :
    search 15 [63, 0] 18 17 = false := by
  rfl

private theorem certificate315 :
    search 57 [63, 0] 18 17 = false := by
  rfl

private theorem certificate316 :
    search 14 [63, 0] 19 17 = false := by
  rfl

private theorem certificate317 :
    search 49 [63, 0] 19 17 = false := by
  rfl

private theorem certificate318 :
    search 13 [63, 0] 20 17 = false := by
  rfl

private theorem certificate319 :
    search 41 [63, 0] 20 17 = false := by
  rfl

private theorem certificate320 :
    search 19 [63, 0] 21 17 = false := by
  rfl

private theorem certificate321 :
    search 26 [63, 0] 21 17 = false := by
  rfl

private theorem certificate322 :
    search 12 [63, 0] 22 17 = false := by
  rfl

private theorem certificate323 :
    search 33 [63, 0] 22 17 = false := by
  rfl

private theorem certificate324 :
    search 7 [63, 0] 23 17 = false := by
  rfl

private theorem certificate325 :
    search 56 [63, 0] 23 17 = false := by
  rfl

private theorem certificate326 :
    search 6 [63, 0] 24 17 = false := by
  rfl

private theorem certificate327 :
    search 18 [63, 0] 24 17 = false := by
  rfl

private theorem certificate328 :
    search 48 [63, 0] 24 17 = false := by
  rfl

private theorem certificate329 :
    search 11 [63, 0] 25 17 = false := by
  rfl

private theorem certificate330 :
    search 25 [63, 0] 25 17 = false := by
  rfl

private theorem certificate331 :
    search 5 [63, 0] 26 17 = false := by
  rfl

private theorem certificate332 :
    search 40 [63, 0] 26 17 = false := by
  rfl

private theorem certificate333 :
    search 4 [63, 0] 27 17 = false := by
  rfl

private theorem certificate334 :
    search 32 [63, 0] 27 17 = false := by
  rfl

private theorem certificate335 :
    search 10 [63, 0] 28 17 = false := by
  rfl

private theorem certificate336 :
    search 17 [63, 0] 28 17 = false := by
  rfl

private theorem certificate337 :
    search 3 [63, 0] 29 17 = false := by
  rfl

private theorem certificate338 :
    search 24 [63, 0] 29 17 = false := by
  rfl

private theorem certificate339 :
    search 9 [63, 0] 30 17 = false := by
  rfl

private theorem certificate340 :
    search 2 [63, 0] 31 17 = false := by
  rfl

private theorem certificate341 :
    search 16 [63, 0] 31 17 = false := by
  rfl

private theorem certificate342 :
    search 1 [63, 0] 32 17 = false := by
  rfl

private theorem certificate343 :
    search 8 [63, 0] 32 17 = false := by
  rfl

private theorem certificate344 :
    search 63 [0] 33 18 = false := by
  have h : next 63 [0] 33 18 = [(15, 18), (57, 18), (14, 19), (49, 19), (13, 20), (41, 20), (19, 21), (26, 21), (12, 22), (33, 22), (7, 23), (56, 23), (6, 24), (18, 24), (48, 24), (11, 25), (25, 25), (5, 26), (40, 26), (4, 27), (32, 27), (10, 28), (17, 28), (3, 29), (24, 29), (9, 30), (2, 31), (16, 31), (1, 32), (8, 32)] := by rfl
  rewrite [search, h]
  simp only [List.any_cons, List.any_nil, certificate314, certificate315, certificate316, certificate317, certificate318, certificate319, certificate320, certificate321, certificate322, certificate323, certificate324, certificate325, certificate326, certificate327, certificate328, certificate329, certificate330, certificate331, certificate332, certificate333, certificate334, certificate335, certificate336, certificate337, certificate338, certificate339, certificate340, certificate341, certificate342, certificate343, Bool.or_self]

private theorem certificate345 :
    search 0 [] 34 19 = false := by
  have h : next 0 [] 34 19 = [(14, 19), (49, 19), (22, 20), (50, 20), (37, 21), (44, 21), (30, 22), (51, 22), (7, 23), (56, 23), (15, 24), (45, 24), (57, 24), (38, 25), (52, 25), (23, 26), (58, 26), (31, 27), (59, 27), (46, 28), (53, 28), (39, 29), (60, 29), (54, 30), (47, 31), (61, 31), (55, 32), (62, 32), (63, 33)] := by rfl
  rewrite [search, h]
  simp only [List.any_cons, List.any_nil, certificate0, certificate1, certificate2, certificate3, certificate4, certificate5, certificate6, certificate7, certificate18, certificate29, certificate54, certificate55, certificate80, certificate81, certificate82, certificate107, certificate132, certificate160, certificate188, certificate189, certificate190, certificate207, certificate224, certificate225, certificate244, certificate263, certificate288, certificate313, certificate344, Bool.or_self]

private theorem certificate346 :
    search 15 [1] 19 18 = false := by
  rfl

private theorem certificate347 :
    search 48 [1] 19 18 = false := by
  rfl

private theorem certificate348 :
    search 50 [1] 19 18 = false := by
  rfl

private theorem certificate349 :
    search 23 [1] 20 18 = false := by
  rfl

private theorem certificate350 :
    search 51 [1] 20 18 = false := by
  rfl

private theorem certificate351 :
    search 38 [1] 21 18 = false := by
  rfl

private theorem certificate352 :
    search 45 [1] 21 18 = false := by
  rfl

private theorem certificate353 :
    search 31 [1] 22 18 = false := by
  rfl

private theorem certificate354 :
    search 52 [1] 22 18 = false := by
  rfl

private theorem certificate355 :
    search 57 [1] 23 18 = false := by
  rfl

private theorem certificate356 :
    search 46 [1] 24 18 = false := by
  rfl

private theorem certificate357 :
    search 8 [56, 1] 18 17 = false := by
  rfl

private theorem certificate358 :
    search 62 [56, 1] 18 17 = false := by
  rfl

private theorem certificate359 :
    search 9 [56, 1] 19 17 = false := by
  rfl

private theorem certificate360 :
    search 54 [56, 1] 19 17 = false := by
  rfl

private theorem certificate361 :
    search 10 [56, 1] 20 17 = false := by
  rfl

private theorem certificate362 :
    search 46 [56, 1] 20 17 = false := by
  rfl

private theorem certificate363 :
    search 20 [56, 1] 21 17 = false := by
  rfl

private theorem certificate364 :
    search 29 [56, 1] 21 17 = false := by
  rfl

private theorem certificate365 :
    search 11 [56, 1] 22 17 = false := by
  rfl

private theorem certificate366 :
    search 38 [56, 1] 22 17 = false := by
  rfl

private theorem certificate367 :
    search 0 [56, 1] 23 17 = false := by
  rfl

private theorem certificate368 :
    search 20 [63, 56, 1] 17 16 = false := by
  rfl

private theorem certificate369 :
    search 34 [63, 56, 1] 17 16 = false := by
  rfl

private theorem certificate370 :
    search 15 [63, 56, 1] 18 16 = false := by
  rfl

private theorem certificate371 :
    search 57 [63, 56, 1] 18 16 = false := by
  rfl

private theorem certificate372 :
    search 14 [63, 56, 1] 19 16 = false := by
  rfl

private theorem certificate373 :
    search 49 [63, 56, 1] 19 16 = false := by
  rfl

private theorem certificate374 :
    search 13 [63, 56, 1] 20 16 = false := by
  rfl

private theorem certificate375 :
    search 13 [41, 63, 56, 1] 16 15 = false := by
  rfl

private theorem certificate376 :
    search 4 [41, 63, 56, 1] 17 15 = false := by
  rfl

private theorem certificate377 :
    search 22 [41, 63, 56, 1] 17 15 = false := by
  rfl

private theorem certificate378 :
    search 47 [41, 63, 56, 1] 18 15 = false := by
  rfl

private theorem certificate379 :
    search 39 [41, 63, 56, 1] 19 15 = false := by
  rfl

private theorem certificate380 :
    search 55 [41, 63, 56, 1] 19 15 = false := by
  rfl

private theorem certificate381 :
    search 41 [63, 56, 1] 20 16 = false := by
  have h : next 41 [63, 56, 1] 20 16 = [(13, 16), (4, 17), (22, 17), (47, 18), (39, 19), (55, 19)] := by rfl
  rewrite [search, h]
  simp only [List.any_cons, List.any_nil, certificate375, certificate376, certificate377, certificate378, certificate379, certificate380, Bool.or_self]

private theorem certificate382 :
    search 19 [63, 56, 1] 21 16 = false := by
  rfl

private theorem certificate383 :
    search 26 [63, 56, 1] 21 16 = false := by
  rfl

private theorem certificate384 :
    search 12 [63, 56, 1] 22 16 = false := by
  rfl

private theorem certificate385 :
    search 5 [33, 63, 56, 1] 16 15 = false := by
  rfl

private theorem certificate386 :
    search 14 [33, 63, 56, 1] 17 15 = false := by
  rfl

private theorem certificate387 :
    search 39 [33, 63, 56, 1] 18 15 = false := by
  rfl

private theorem certificate388 :
    search 31 [33, 63, 56, 1] 19 15 = false := by
  rfl

private theorem certificate389 :
    search 47 [33, 63, 56, 1] 19 15 = false := by
  rfl

private theorem certificate390 :
    search 23 [33, 63, 56, 1] 20 15 = false := by
  rfl

private theorem certificate391 :
    search 55 [33, 63, 56, 1] 20 15 = false := by
  rfl

private theorem certificate392 :
    search 6 [33, 63, 56, 1] 21 15 = false := by
  rfl

private theorem certificate393 :
    search 33 [63, 56, 1] 22 16 = false := by
  have h : next 33 [63, 56, 1] 22 16 = [(5, 16), (14, 17), (39, 18), (31, 19), (47, 19), (23, 20), (55, 20), (6, 21)] := by rfl
  rewrite [search, h]
  simp only [List.any_cons, List.any_nil, certificate385, certificate386, certificate387, certificate388, certificate389, certificate390, certificate391, certificate392, Bool.or_self]

private theorem certificate394 :
    search 63 [56, 1] 23 17 = false := by
  have h : next 63 [56, 1] 23 17 = [(20, 17), (34, 17), (15, 18), (57, 18), (14, 19), (49, 19), (13, 20), (41, 20), (19, 21), (26, 21), (12, 22), (33, 22)] := by rfl
  rewrite [search, h]
  simp only [List.any_cons, List.any_nil, certificate368, certificate369, certificate370, certificate371, certificate372, certificate373, certificate374, certificate381, certificate382, certificate383, certificate384, certificate393, Bool.or_self]

private theorem certificate395 :
    search 56 [1] 24 18 = false := by
  have h : next 56 [1] 24 18 = [(8, 18), (62, 18), (9, 19), (54, 19), (10, 20), (46, 20), (20, 21), (29, 21), (11, 22), (38, 22), (0, 23), (63, 23)] := by rfl
  rewrite [search, h]
  simp only [List.any_cons, List.any_nil, certificate357, certificate358, certificate359, certificate360, certificate361, certificate362, certificate363, certificate364, certificate365, certificate366, certificate367, certificate394, Bool.or_self]

private theorem certificate396 :
    search 58 [1] 24 18 = false := by
  rfl

private theorem certificate397 :
    search 39 [1] 25 18 = false := by
  rfl

private theorem certificate398 :
    search 53 [1] 25 18 = false := by
  rfl

private theorem certificate399 :
    search 11 [59, 1] 18 17 = false := by
  rfl

private theorem certificate400 :
    search 10 [59, 1] 19 17 = false := by
  rfl

private theorem certificate401 :
    search 12 [59, 1] 19 17 = false := by
  rfl

private theorem certificate402 :
    search 9 [59, 1] 20 17 = false := by
  rfl

private theorem certificate403 :
    search 13 [59, 1] 20 17 = false := by
  rfl

private theorem certificate404 :
    search 23 [59, 1] 21 17 = false := by
  rfl

private theorem certificate405 :
    search 8 [59, 1] 22 17 = false := by
  rfl

private theorem certificate406 :
    search 14 [59, 1] 22 17 = false := by
  rfl

private theorem certificate407 :
    search 3 [59, 1] 23 17 = false := by
  rfl

private theorem certificate408 :
    search 2 [59, 1] 24 17 = false := by
  rfl

private theorem certificate409 :
    search 4 [59, 1] 24 17 = false := by
  rfl

private theorem certificate410 :
    search 15 [59, 1] 25 17 = false := by
  rfl

private theorem certificate411 :
    search 59 [1] 26 18 = false := by
  have h : next 59 [1] 26 18 = [(11, 18), (10, 19), (12, 19), (9, 20), (13, 20), (23, 21), (8, 22), (14, 22), (3, 23), (2, 24), (4, 24), (15, 25)] := by rfl
  rewrite [search, h]
  simp only [List.any_cons, List.any_nil, certificate399, certificate400, certificate401, certificate402, certificate403, certificate404, certificate405, certificate406, certificate407, certificate408, certificate409, certificate410, Bool.or_self]

private theorem certificate412 :
    search 12 [60, 1] 18 17 = false := by
  rfl

private theorem certificate413 :
    search 11 [60, 1] 19 17 = false := by
  rfl

private theorem certificate414 :
    search 13 [60, 1] 19 17 = false := by
  rfl

private theorem certificate415 :
    search 10 [60, 1] 20 17 = false := by
  rfl

private theorem certificate416 :
    search 14 [60, 1] 20 17 = false := by
  rfl

private theorem certificate417 :
    search 16 [60, 1] 21 17 = false := by
  rfl

private theorem certificate418 :
    search 9 [60, 1] 22 17 = false := by
  rfl

private theorem certificate419 :
    search 15 [60, 1] 22 17 = false := by
  rfl

private theorem certificate420 :
    search 4 [60, 1] 23 17 = false := by
  rfl

private theorem certificate421 :
    search 3 [60, 1] 24 17 = false := by
  rfl

private theorem certificate422 :
    search 5 [60, 1] 24 17 = false := by
  rfl

private theorem certificate423 :
    search 8 [60, 1] 25 17 = false := by
  rfl

private theorem certificate424 :
    search 2 [60, 1] 26 17 = false := by
  rfl

private theorem certificate425 :
    search 6 [60, 1] 26 17 = false := by
  rfl

private theorem certificate426 :
    search 60 [1] 27 18 = false := by
  have h : next 60 [1] 27 18 = [(12, 18), (11, 19), (13, 19), (10, 20), (14, 20), (16, 21), (9, 22), (15, 22), (4, 23), (3, 24), (5, 24), (8, 25), (2, 26), (6, 26)] := by rfl
  rewrite [search, h]
  simp only [List.any_cons, List.any_nil, certificate412, certificate413, certificate414, certificate415, certificate416, certificate417, certificate418, certificate419, certificate420, certificate421, certificate422, certificate423, certificate424, certificate425, Bool.or_self]

private theorem certificate427 :
    search 41 [47, 1] 18 17 = false := by
  rfl

private theorem certificate428 :
    search 33 [47, 1] 19 17 = false := by
  rfl

private theorem certificate429 :
    search 49 [47, 1] 19 17 = false := by
  rfl

private theorem certificate430 :
    search 25 [47, 1] 20 17 = false := by
  rfl

private theorem certificate431 :
    search 57 [47, 1] 20 17 = false := by
  rfl

private theorem certificate432 :
    search 3 [47, 1] 21 17 = false := by
  rfl

private theorem certificate433 :
    search 10 [47, 1] 21 17 = false := by
  rfl

private theorem certificate434 :
    search 17 [47, 1] 22 17 = false := by
  rfl

private theorem certificate435 :
    search 40 [47, 1] 23 17 = false := by
  rfl

private theorem certificate436 :
    search 2 [47, 1] 24 17 = false := by
  rfl

private theorem certificate437 :
    search 32 [47, 1] 24 17 = false := by
  rfl

private theorem certificate438 :
    search 48 [47, 1] 24 17 = false := by
  rfl

private theorem certificate439 :
    search 9 [47, 1] 25 17 = false := by
  rfl

private theorem certificate440 :
    search 24 [47, 1] 26 17 = false := by
  rfl

private theorem certificate441 :
    search 56 [47, 1] 26 17 = false := by
  rfl

private theorem certificate442 :
    search 16 [47, 1] 27 17 = false := by
  rfl

private theorem certificate443 :
    search 47 [1] 28 18 = false := by
  have h : next 47 [1] 28 18 = [(41, 18), (33, 19), (49, 19), (25, 20), (57, 20), (3, 21), (10, 21), (17, 22), (40, 23), (2, 24), (32, 24), (48, 24), (9, 25), (24, 26), (56, 26), (16, 27)] := by rfl
  rewrite [search, h]
  simp only [List.any_cons, List.any_nil, certificate427, certificate428, certificate429, certificate430, certificate431, certificate432, certificate433, certificate434, certificate435, certificate436, certificate437, certificate438, certificate439, certificate440, certificate441, certificate442, Bool.or_self]

private theorem certificate444 :
    search 54 [1] 28 18 = false := by
  rfl

private theorem certificate445 :
    search 13 [61, 1] 18 17 = false := by
  rfl

private theorem certificate446 :
    search 12 [61, 1] 19 17 = false := by
  rfl

private theorem certificate447 :
    search 14 [61, 1] 19 17 = false := by
  rfl

private theorem certificate448 :
    search 11 [61, 1] 20 17 = false := by
  rfl

private theorem certificate449 :
    search 15 [61, 1] 20 17 = false := by
  rfl

private theorem certificate450 :
    search 17 [61, 1] 21 17 = false := by
  rfl

private theorem certificate451 :
    search 24 [61, 1] 21 17 = false := by
  rfl

private theorem certificate452 :
    search 10 [61, 1] 22 17 = false := by
  rfl

private theorem certificate453 :
    search 5 [61, 1] 23 17 = false := by
  rfl

private theorem certificate454 :
    search 4 [61, 1] 24 17 = false := by
  rfl

private theorem certificate455 :
    search 6 [61, 1] 24 17 = false := by
  rfl

private theorem certificate456 :
    search 16 [61, 1] 24 17 = false := by
  rfl

private theorem certificate457 :
    search 9 [61, 1] 25 17 = false := by
  rfl

private theorem certificate458 :
    search 3 [61, 1] 26 17 = false := by
  rfl

private theorem certificate459 :
    search 7 [61, 1] 26 17 = false := by
  rfl

private theorem certificate460 :
    search 2 [61, 1] 27 17 = false := by
  rfl

private theorem certificate461 :
    search 8 [61, 1] 28 17 = false := by
  rfl

private theorem certificate462 :
    search 61 [1] 29 18 = false := by
  have h : next 61 [1] 29 18 = [(13, 18), (12, 19), (14, 19), (11, 20), (15, 20), (17, 21), (24, 21), (10, 22), (5, 23), (4, 24), (6, 24), (16, 24), (9, 25), (3, 26), (7, 26), (2, 27), (8, 28)] := by rfl
  rewrite [search, h]
  simp only [List.any_cons, List.any_nil, certificate445, certificate446, certificate447, certificate448, certificate449, certificate450, certificate451, certificate452, certificate453, certificate454, certificate455, certificate456, certificate457, certificate458, certificate459, certificate460, certificate461, Bool.or_self]

private theorem certificate463 :
    search 7 [55, 1] 18 17 = false := by
  rfl

private theorem certificate464 :
    search 49 [55, 1] 18 17 = false := by
  rfl

private theorem certificate465 :
    search 6 [55, 1] 19 17 = false := by
  rfl

private theorem certificate466 :
    search 41 [55, 1] 19 17 = false := by
  rfl

private theorem certificate467 :
    search 57 [55, 1] 19 17 = false := by
  rfl

private theorem certificate468 :
    search 5 [55, 1] 20 17 = false := by
  rfl

private theorem certificate469 :
    search 33 [55, 1] 20 17 = false := by
  rfl

private theorem certificate470 :
    search 11 [55, 1] 21 17 = false := by
  rfl

private theorem certificate471 :
    search 18 [55, 1] 21 17 = false := by
  rfl

private theorem certificate472 :
    search 4 [55, 1] 22 17 = false := by
  rfl

private theorem certificate473 :
    search 25 [55, 1] 22 17 = false := by
  rfl

private theorem certificate474 :
    search 48 [55, 1] 23 17 = false := by
  rfl

private theorem certificate475 :
    search 10 [55, 1] 24 17 = false := by
  rfl

private theorem certificate476 :
    search 40 [55, 1] 24 17 = false := by
  rfl

private theorem certificate477 :
    search 56 [55, 1] 24 17 = false := by
  rfl

private theorem certificate478 :
    search 3 [55, 1] 25 17 = false := by
  rfl

private theorem certificate479 :
    search 17 [55, 1] 25 17 = false := by
  rfl

private theorem certificate480 :
    search 32 [55, 1] 26 17 = false := by
  rfl

private theorem certificate481 :
    search 24 [55, 1] 27 17 = false := by
  rfl

private theorem certificate482 :
    search 2 [55, 1] 28 17 = false := by
  rfl

private theorem certificate483 :
    search 9 [55, 1] 28 17 = false := by
  rfl

private theorem certificate484 :
    search 16 [55, 1] 29 17 = false := by
  rfl

private theorem certificate485 :
    search 55 [1] 30 18 = false := by
  have h : next 55 [1] 30 18 = [(7, 18), (49, 18), (6, 19), (41, 19), (57, 19), (5, 20), (33, 20), (11, 21), (18, 21), (4, 22), (25, 22), (48, 23), (10, 24), (40, 24), (56, 24), (3, 25), (17, 25), (32, 26), (24, 27), (2, 28), (9, 28), (16, 29)] := by rfl
  rewrite [search, h]
  simp only [List.any_cons, List.any_nil, certificate463, certificate464, certificate465, certificate466, certificate467, certificate468, certificate469, certificate470, certificate471, certificate472, certificate473, certificate474, certificate475, certificate476, certificate477, certificate478, certificate479, certificate480, certificate481, certificate482, certificate483, certificate484, Bool.or_self]

private theorem certificate486 :
    search 14 [62, 1] 18 17 = false := by
  rfl

private theorem certificate487 :
    search 56 [62, 1] 18 17 = false := by
  rfl

private theorem certificate488 :
    search 13 [62, 1] 19 17 = false := by
  rfl

private theorem certificate489 :
    search 15 [62, 1] 19 17 = false := by
  rfl

private theorem certificate490 :
    search 48 [62, 1] 19 17 = false := by
  rfl

private theorem certificate491 :
    search 12 [62, 1] 20 17 = false := by
  rfl

private theorem certificate492 :
    search 40 [62, 1] 20 17 = false := by
  rfl

private theorem certificate493 :
    search 18 [62, 1] 21 17 = false := by
  rfl

private theorem certificate494 :
    search 25 [62, 1] 21 17 = false := by
  rfl

private theorem certificate495 :
    search 11 [62, 1] 22 17 = false := by
  rfl

private theorem certificate496 :
    search 32 [62, 1] 22 17 = false := by
  rfl

private theorem certificate497 :
    search 6 [62, 1] 23 17 = false := by
  rfl

private theorem certificate498 :
    search 5 [62, 1] 24 17 = false := by
  rfl

private theorem certificate499 :
    search 7 [62, 1] 24 17 = false := by
  rfl

private theorem certificate500 :
    search 17 [62, 1] 24 17 = false := by
  rfl

private theorem certificate501 :
    search 10 [62, 1] 25 17 = false := by
  rfl

private theorem certificate502 :
    search 24 [62, 1] 25 17 = false := by
  rfl

private theorem certificate503 :
    search 4 [62, 1] 26 17 = false := by
  rfl

private theorem certificate504 :
    search 3 [62, 1] 27 17 = false := by
  rfl

private theorem certificate505 :
    search 9 [62, 1] 28 17 = false := by
  rfl

private theorem certificate506 :
    search 16 [62, 1] 28 17 = false := by
  rfl

private theorem certificate507 :
    search 2 [62, 1] 29 17 = false := by
  rfl

private theorem certificate508 :
    search 8 [62, 1] 30 17 = false := by
  rfl

private theorem certificate509 :
    search 62 [1] 31 18 = false := by
  have h : next 62 [1] 31 18 = [(14, 18), (56, 18), (13, 19), (15, 19), (48, 19), (12, 20), (40, 20), (18, 21), (25, 21), (11, 22), (32, 22), (6, 23), (5, 24), (7, 24), (17, 24), (10, 25), (24, 25), (4, 26), (3, 27), (9, 28), (16, 28), (2, 29), (8, 30)] := by rfl
  rewrite [search, h]
  simp only [List.any_cons, List.any_nil, certificate486, certificate487, certificate488, certificate489, certificate490, certificate491, certificate492, certificate493, certificate494, certificate495, certificate496, certificate497, certificate498, certificate499, certificate500, certificate501, certificate502, certificate503, certificate504, certificate505, certificate506, certificate507, certificate508, Bool.or_self]

private theorem certificate510 :
    search 15 [63, 1] 18 17 = false := by
  rfl

private theorem certificate511 :
    search 57 [63, 1] 18 17 = false := by
  rfl

private theorem certificate512 :
    search 14 [63, 1] 19 17 = false := by
  rfl

private theorem certificate513 :
    search 49 [63, 1] 19 17 = false := by
  rfl

private theorem certificate514 :
    search 13 [63, 1] 20 17 = false := by
  rfl

private theorem certificate515 :
    search 41 [63, 1] 20 17 = false := by
  rfl

private theorem certificate516 :
    search 19 [63, 1] 21 17 = false := by
  rfl

private theorem certificate517 :
    search 26 [63, 1] 21 17 = false := by
  rfl

private theorem certificate518 :
    search 12 [63, 1] 22 17 = false := by
  rfl

private theorem certificate519 :
    search 33 [63, 1] 22 17 = false := by
  rfl

private theorem certificate520 :
    search 7 [63, 1] 23 17 = false := by
  rfl

private theorem certificate521 :
    search 56 [63, 1] 23 17 = false := by
  rfl

private theorem certificate522 :
    search 6 [63, 1] 24 17 = false := by
  rfl

private theorem certificate523 :
    search 18 [63, 1] 24 17 = false := by
  rfl

private theorem certificate524 :
    search 48 [63, 1] 24 17 = false := by
  rfl

private theorem certificate525 :
    search 11 [63, 1] 25 17 = false := by
  rfl

private theorem certificate526 :
    search 25 [63, 1] 25 17 = false := by
  rfl

private theorem certificate527 :
    search 5 [63, 1] 26 17 = false := by
  rfl

private theorem certificate528 :
    search 40 [63, 1] 26 17 = false := by
  rfl

private theorem certificate529 :
    search 4 [63, 1] 27 17 = false := by
  rfl

private theorem certificate530 :
    search 32 [63, 1] 27 17 = false := by
  rfl

private theorem certificate531 :
    search 10 [63, 1] 28 17 = false := by
  rfl

private theorem certificate532 :
    search 17 [63, 1] 28 17 = false := by
  rfl

private theorem certificate533 :
    search 3 [63, 1] 29 17 = false := by
  rfl

private theorem certificate534 :
    search 24 [63, 1] 29 17 = false := by
  rfl

private theorem certificate535 :
    search 9 [63, 1] 30 17 = false := by
  rfl

private theorem certificate536 :
    search 2 [63, 1] 31 17 = false := by
  rfl

private theorem certificate537 :
    search 16 [63, 1] 31 17 = false := by
  rfl

private theorem certificate538 :
    search 63 [1] 32 18 = false := by
  have h : next 63 [1] 32 18 = [(15, 18), (57, 18), (14, 19), (49, 19), (13, 20), (41, 20), (19, 21), (26, 21), (12, 22), (33, 22), (7, 23), (56, 23), (6, 24), (18, 24), (48, 24), (11, 25), (25, 25), (5, 26), (40, 26), (4, 27), (32, 27), (10, 28), (17, 28), (3, 29), (24, 29), (9, 30), (2, 31), (16, 31)] := by rfl
  rewrite [search, h]
  simp only [List.any_cons, List.any_nil, certificate510, certificate511, certificate512, certificate513, certificate514, certificate515, certificate516, certificate517, certificate518, certificate519, certificate520, certificate521, certificate522, certificate523, certificate524, certificate525, certificate526, certificate527, certificate528, certificate529, certificate530, certificate531, certificate532, certificate533, certificate534, certificate535, certificate536, certificate537, Bool.or_self]

private theorem certificate539 :
    search 1 [] 34 19 = false := by
  have h : next 1 [] 34 19 = [(15, 19), (48, 19), (50, 19), (23, 20), (51, 20), (38, 21), (45, 21), (31, 22), (52, 22), (57, 23), (46, 24), (56, 24), (58, 24), (39, 25), (53, 25), (59, 26), (60, 27), (47, 28), (54, 28), (61, 29), (55, 30), (62, 31), (63, 32)] := by rfl
  rewrite [search, h]
  simp only [List.any_cons, List.any_nil, certificate346, certificate347, certificate348, certificate349, certificate350, certificate351, certificate352, certificate353, certificate354, certificate355, certificate356, certificate395, certificate396, certificate397, certificate398, certificate411, certificate426, certificate443, certificate444, certificate462, certificate485, certificate509, certificate538, Bool.or_self]

private theorem certificate540 :
    search 49 [2] 19 18 = false := by
  rfl

private theorem certificate541 :
    search 51 [2] 19 18 = false := by
  rfl

private theorem certificate542 :
    search 48 [2] 20 18 = false := by
  rfl

private theorem certificate543 :
    search 52 [2] 20 18 = false := by
  rfl

private theorem certificate544 :
    search 39 [2] 21 18 = false := by
  rfl

private theorem certificate545 :
    search 46 [2] 21 18 = false := by
  rfl

private theorem certificate546 :
    search 53 [2] 22 18 = false := by
  rfl

private theorem certificate547 :
    search 58 [2] 23 18 = false := by
  rfl

private theorem certificate548 :
    search 47 [2] 24 18 = false := by
  rfl

private theorem certificate549 :
    search 57 [2] 24 18 = false := by
  rfl

private theorem certificate550 :
    search 59 [2] 24 18 = false := by
  rfl

private theorem certificate551 :
    search 54 [2] 25 18 = false := by
  rfl

private theorem certificate552 :
    search 8 [56, 2] 18 17 = false := by
  rfl

private theorem certificate553 :
    search 62 [56, 2] 18 17 = false := by
  rfl

private theorem certificate554 :
    search 9 [56, 2] 19 17 = false := by
  rfl

private theorem certificate555 :
    search 54 [56, 2] 19 17 = false := by
  rfl

private theorem certificate556 :
    search 10 [56, 2] 20 17 = false := by
  rfl

private theorem certificate557 :
    search 46 [56, 2] 20 17 = false := by
  rfl

private theorem certificate558 :
    search 20 [56, 2] 21 17 = false := by
  rfl

private theorem certificate559 :
    search 29 [56, 2] 21 17 = false := by
  rfl

private theorem certificate560 :
    search 11 [56, 2] 22 17 = false := by
  rfl

private theorem certificate561 :
    search 38 [56, 2] 22 17 = false := by
  rfl

private theorem certificate562 :
    search 0 [56, 2] 23 17 = false := by
  rfl

private theorem certificate563 :
    search 20 [63, 56, 2] 17 16 = false := by
  rfl

private theorem certificate564 :
    search 34 [63, 56, 2] 17 16 = false := by
  rfl

private theorem certificate565 :
    search 15 [63, 56, 2] 18 16 = false := by
  rfl

private theorem certificate566 :
    search 57 [63, 56, 2] 18 16 = false := by
  rfl

private theorem certificate567 :
    search 14 [63, 56, 2] 19 16 = false := by
  rfl

private theorem certificate568 :
    search 49 [63, 56, 2] 19 16 = false := by
  rfl

private theorem certificate569 :
    search 13 [63, 56, 2] 20 16 = false := by
  rfl

private theorem certificate570 :
    search 41 [63, 56, 2] 20 16 = false := by
  rfl

private theorem certificate571 :
    search 19 [63, 56, 2] 21 16 = false := by
  rfl

private theorem certificate572 :
    search 26 [63, 56, 2] 21 16 = false := by
  rfl

private theorem certificate573 :
    search 12 [63, 56, 2] 22 16 = false := by
  rfl

private theorem certificate574 :
    search 33 [63, 56, 2] 22 16 = false := by
  rfl

private theorem certificate575 :
    search 63 [56, 2] 23 17 = false := by
  have h : next 63 [56, 2] 23 17 = [(20, 17), (34, 17), (15, 18), (57, 18), (14, 19), (49, 19), (13, 20), (41, 20), (19, 21), (26, 21), (12, 22), (33, 22)] := by rfl
  rewrite [search, h]
  simp only [List.any_cons, List.any_nil, certificate563, certificate564, certificate565, certificate566, certificate567, certificate568, certificate569, certificate570, certificate571, certificate572, certificate573, certificate574, Bool.or_self]

private theorem certificate576 :
    search 1 [56, 2] 24 17 = false := by
  rfl

private theorem certificate577 :
    search 21 [56, 2] 24 17 = false := by
  rfl

private theorem certificate578 :
    search 55 [56, 2] 24 17 = false := by
  rfl

private theorem certificate579 :
    search 12 [56, 2] 25 17 = false := by
  rfl

private theorem certificate580 :
    search 30 [56, 2] 25 17 = false := by
  rfl

private theorem certificate581 :
    search 56 [2] 26 18 = false := by
  have h : next 56 [2] 26 18 = [(8, 18), (62, 18), (9, 19), (54, 19), (10, 20), (46, 20), (20, 21), (29, 21), (11, 22), (38, 22), (0, 23), (63, 23), (1, 24), (21, 24), (55, 24), (12, 25), (30, 25)] := by rfl
  rewrite [search, h]
  simp only [List.any_cons, List.any_nil, certificate552, certificate553, certificate554, certificate555, certificate556, certificate557, certificate558, certificate559, certificate560, certificate561, certificate562, certificate575, certificate576, certificate577, certificate578, certificate579, certificate580, Bool.or_self]

private theorem certificate582 :
    search 60 [2] 26 18 = false := by
  rfl

private theorem certificate583 :
    search 61 [2] 27 18 = false := by
  rfl

private theorem certificate584 :
    search 7 [55, 2] 18 17 = false := by
  rfl

private theorem certificate585 :
    search 49 [55, 2] 18 17 = false := by
  rfl

private theorem certificate586 :
    search 6 [55, 2] 19 17 = false := by
  rfl

private theorem certificate587 :
    search 41 [55, 2] 19 17 = false := by
  rfl

private theorem certificate588 :
    search 57 [55, 2] 19 17 = false := by
  rfl

private theorem certificate589 :
    search 5 [55, 2] 20 17 = false := by
  rfl

private theorem certificate590 :
    search 33 [55, 2] 20 17 = false := by
  rfl

private theorem certificate591 :
    search 11 [55, 2] 21 17 = false := by
  rfl

private theorem certificate592 :
    search 18 [55, 2] 21 17 = false := by
  rfl

private theorem certificate593 :
    search 4 [55, 2] 22 17 = false := by
  rfl

private theorem certificate594 :
    search 25 [55, 2] 22 17 = false := by
  rfl

private theorem certificate595 :
    search 48 [55, 2] 23 17 = false := by
  rfl

private theorem certificate596 :
    search 10 [55, 2] 24 17 = false := by
  rfl

private theorem certificate597 :
    search 40 [55, 2] 24 17 = false := by
  rfl

private theorem certificate598 :
    search 56 [55, 2] 24 17 = false := by
  rfl

private theorem certificate599 :
    search 3 [55, 2] 25 17 = false := by
  rfl

private theorem certificate600 :
    search 17 [55, 2] 25 17 = false := by
  rfl

private theorem certificate601 :
    search 32 [55, 2] 26 17 = false := by
  rfl

private theorem certificate602 :
    search 24 [55, 2] 27 17 = false := by
  rfl

private theorem certificate603 :
    search 55 [2] 28 18 = false := by
  have h : next 55 [2] 28 18 = [(7, 18), (49, 18), (6, 19), (41, 19), (57, 19), (5, 20), (33, 20), (11, 21), (18, 21), (4, 22), (25, 22), (48, 23), (10, 24), (40, 24), (56, 24), (3, 25), (17, 25), (32, 26), (24, 27)] := by rfl
  rewrite [search, h]
  simp only [List.any_cons, List.any_nil, certificate584, certificate585, certificate586, certificate587, certificate588, certificate589, certificate590, certificate591, certificate592, certificate593, certificate594, certificate595, certificate596, certificate597, certificate598, certificate599, certificate600, certificate601, certificate602, Bool.or_self]

private theorem certificate604 :
    search 62 [2] 29 18 = false := by
  rfl

private theorem certificate605 :
    search 15 [63, 2] 18 17 = false := by
  rfl

private theorem certificate606 :
    search 57 [63, 2] 18 17 = false := by
  rfl

private theorem certificate607 :
    search 14 [63, 2] 19 17 = false := by
  rfl

private theorem certificate608 :
    search 49 [63, 2] 19 17 = false := by
  rfl

private theorem certificate609 :
    search 13 [63, 2] 20 17 = false := by
  rfl

private theorem certificate610 :
    search 41 [63, 2] 20 17 = false := by
  rfl

private theorem certificate611 :
    search 19 [63, 2] 21 17 = false := by
  rfl

private theorem certificate612 :
    search 26 [63, 2] 21 17 = false := by
  rfl

private theorem certificate613 :
    search 12 [63, 2] 22 17 = false := by
  rfl

private theorem certificate614 :
    search 33 [63, 2] 22 17 = false := by
  rfl

private theorem certificate615 :
    search 7 [63, 2] 23 17 = false := by
  rfl

private theorem certificate616 :
    search 56 [63, 2] 23 17 = false := by
  rfl

private theorem certificate617 :
    search 6 [63, 2] 24 17 = false := by
  rfl

private theorem certificate618 :
    search 18 [63, 2] 24 17 = false := by
  rfl

private theorem certificate619 :
    search 48 [63, 2] 24 17 = false := by
  rfl

private theorem certificate620 :
    search 11 [63, 2] 25 17 = false := by
  rfl

private theorem certificate621 :
    search 25 [63, 2] 25 17 = false := by
  rfl

private theorem certificate622 :
    search 5 [63, 2] 26 17 = false := by
  rfl

private theorem certificate623 :
    search 40 [63, 2] 26 17 = false := by
  rfl

private theorem certificate624 :
    search 4 [63, 2] 27 17 = false := by
  rfl

private theorem certificate625 :
    search 32 [63, 2] 27 17 = false := by
  rfl

private theorem certificate626 :
    search 10 [63, 2] 28 17 = false := by
  rfl

private theorem certificate627 :
    search 17 [63, 2] 28 17 = false := by
  rfl

private theorem certificate628 :
    search 3 [63, 2] 29 17 = false := by
  rfl

private theorem certificate629 :
    search 24 [63, 2] 29 17 = false := by
  rfl

private theorem certificate630 :
    search 9 [63, 2] 30 17 = false := by
  rfl

private theorem certificate631 :
    search 63 [2] 31 18 = false := by
  have h : next 63 [2] 31 18 = [(15, 18), (57, 18), (14, 19), (49, 19), (13, 20), (41, 20), (19, 21), (26, 21), (12, 22), (33, 22), (7, 23), (56, 23), (6, 24), (18, 24), (48, 24), (11, 25), (25, 25), (5, 26), (40, 26), (4, 27), (32, 27), (10, 28), (17, 28), (3, 29), (24, 29), (9, 30)] := by rfl
  rewrite [search, h]
  simp only [List.any_cons, List.any_nil, certificate605, certificate606, certificate607, certificate608, certificate609, certificate610, certificate611, certificate612, certificate613, certificate614, certificate615, certificate616, certificate617, certificate618, certificate619, certificate620, certificate621, certificate622, certificate623, certificate624, certificate625, certificate626, certificate627, certificate628, certificate629, certificate630, Bool.or_self]

private theorem certificate632 :
    search 2 [] 34 19 = false := by
  have h : next 2 [] 34 19 = [(49, 19), (51, 19), (48, 20), (52, 20), (39, 21), (46, 21), (53, 22), (58, 23), (47, 24), (57, 24), (59, 24), (54, 25), (56, 26), (60, 26), (61, 27), (55, 28), (62, 29), (63, 31)] := by rfl
  rewrite [search, h]
  simp only [List.any_cons, List.any_nil, certificate540, certificate541, certificate542, certificate543, certificate544, certificate545, certificate546, certificate547, certificate548, certificate549, certificate550, certificate551, certificate581, certificate582, certificate583, certificate603, certificate604, certificate631, Bool.or_self]

private theorem certificate633 :
    search 50 [3] 19 18 = false := by
  rfl

private theorem certificate634 :
    search 52 [3] 19 18 = false := by
  rfl

private theorem certificate635 :
    search 49 [3] 20 18 = false := by
  rfl

private theorem certificate636 :
    search 53 [3] 20 18 = false := by
  rfl

private theorem certificate637 :
    search 47 [3] 21 18 = false := by
  rfl

private theorem certificate638 :
    search 48 [3] 22 18 = false := by
  rfl

private theorem certificate639 :
    search 54 [3] 22 18 = false := by
  rfl

private theorem certificate640 :
    search 59 [3] 23 18 = false := by
  rfl

private theorem certificate641 :
    search 58 [3] 24 18 = false := by
  rfl

private theorem certificate642 :
    search 60 [3] 24 18 = false := by
  rfl

private theorem certificate643 :
    search 7 [55, 3] 18 17 = false := by
  rfl

private theorem certificate644 :
    search 49 [55, 3] 18 17 = false := by
  rfl

private theorem certificate645 :
    search 6 [55, 3] 19 17 = false := by
  rfl

private theorem certificate646 :
    search 41 [55, 3] 19 17 = false := by
  rfl

private theorem certificate647 :
    search 57 [55, 3] 19 17 = false := by
  rfl

private theorem certificate648 :
    search 5 [55, 3] 20 17 = false := by
  rfl

private theorem certificate649 :
    search 33 [55, 3] 20 17 = false := by
  rfl

private theorem certificate650 :
    search 11 [55, 3] 21 17 = false := by
  rfl

private theorem certificate651 :
    search 18 [55, 3] 21 17 = false := by
  rfl

private theorem certificate652 :
    search 4 [55, 3] 22 17 = false := by
  rfl

private theorem certificate653 :
    search 25 [55, 3] 22 17 = false := by
  rfl

private theorem certificate654 :
    search 48 [55, 3] 23 17 = false := by
  rfl

private theorem certificate655 :
    search 10 [55, 3] 24 17 = false := by
  rfl

private theorem certificate656 :
    search 40 [55, 3] 24 17 = false := by
  rfl

private theorem certificate657 :
    search 56 [55, 3] 24 17 = false := by
  rfl

private theorem certificate658 :
    search 55 [3] 25 18 = false := by
  have h : next 55 [3] 25 18 = [(7, 18), (49, 18), (6, 19), (41, 19), (57, 19), (5, 20), (33, 20), (11, 21), (18, 21), (4, 22), (25, 22), (48, 23), (10, 24), (40, 24), (56, 24)] := by rfl
  rewrite [search, h]
  simp only [List.any_cons, List.any_nil, certificate643, certificate644, certificate645, certificate646, certificate647, certificate648, certificate649, certificate650, certificate651, certificate652, certificate653, certificate654, certificate655, certificate656, certificate657, Bool.or_self]

private theorem certificate659 :
    search 57 [3] 26 18 = false := by
  rfl

private theorem certificate660 :
    search 61 [3] 26 18 = false := by
  rfl

private theorem certificate661 :
    search 8 [56, 3] 18 17 = false := by
  rfl

private theorem certificate662 :
    search 62 [56, 3] 18 17 = false := by
  rfl

private theorem certificate663 :
    search 9 [56, 3] 19 17 = false := by
  rfl

private theorem certificate664 :
    search 54 [56, 3] 19 17 = false := by
  rfl

private theorem certificate665 :
    search 10 [56, 3] 20 17 = false := by
  rfl

private theorem certificate666 :
    search 46 [56, 3] 20 17 = false := by
  rfl

private theorem certificate667 :
    search 20 [56, 3] 21 17 = false := by
  rfl

private theorem certificate668 :
    search 29 [56, 3] 21 17 = false := by
  rfl

private theorem certificate669 :
    search 11 [56, 3] 22 17 = false := by
  rfl

private theorem certificate670 :
    search 38 [56, 3] 22 17 = false := by
  rfl

private theorem certificate671 :
    search 0 [56, 3] 23 17 = false := by
  rfl

private theorem certificate672 :
    search 63 [56, 3] 23 17 = false := by
  rfl

private theorem certificate673 :
    search 1 [56, 3] 24 17 = false := by
  rfl

private theorem certificate674 :
    search 21 [56, 3] 24 17 = false := by
  rfl

private theorem certificate675 :
    search 55 [56, 3] 24 17 = false := by
  rfl

private theorem certificate676 :
    search 12 [56, 3] 25 17 = false := by
  rfl

private theorem certificate677 :
    search 30 [56, 3] 25 17 = false := by
  rfl

private theorem certificate678 :
    search 2 [56, 3] 26 17 = false := by
  rfl

private theorem certificate679 :
    search 47 [56, 3] 26 17 = false := by
  rfl

private theorem certificate680 :
    search 56 [3] 27 18 = false := by
  have h : next 56 [3] 27 18 = [(8, 18), (62, 18), (9, 19), (54, 19), (10, 20), (46, 20), (20, 21), (29, 21), (11, 22), (38, 22), (0, 23), (63, 23), (1, 24), (21, 24), (55, 24), (12, 25), (30, 25), (2, 26), (47, 26)] := by rfl
  rewrite [search, h]
  simp only [List.any_cons, List.any_nil, certificate661, certificate662, certificate663, certificate664, certificate665, certificate666, certificate667, certificate668, certificate669, certificate670, certificate671, certificate672, certificate673, certificate674, certificate675, certificate676, certificate677, certificate678, certificate679, Bool.or_self]

private theorem certificate681 :
    search 62 [3] 27 18 = false := by
  rfl

private theorem certificate682 :
    search 15 [63, 3] 18 17 = false := by
  rfl

private theorem certificate683 :
    search 57 [63, 3] 18 17 = false := by
  rfl

private theorem certificate684 :
    search 14 [63, 3] 19 17 = false := by
  rfl

private theorem certificate685 :
    search 49 [63, 3] 19 17 = false := by
  rfl

private theorem certificate686 :
    search 13 [63, 3] 20 17 = false := by
  rfl

private theorem certificate687 :
    search 41 [63, 3] 20 17 = false := by
  rfl

private theorem certificate688 :
    search 19 [63, 3] 21 17 = false := by
  rfl

private theorem certificate689 :
    search 26 [63, 3] 21 17 = false := by
  rfl

private theorem certificate690 :
    search 12 [63, 3] 22 17 = false := by
  rfl

private theorem certificate691 :
    search 33 [63, 3] 22 17 = false := by
  rfl

private theorem certificate692 :
    search 7 [63, 3] 23 17 = false := by
  rfl

private theorem certificate693 :
    search 56 [63, 3] 23 17 = false := by
  rfl

private theorem certificate694 :
    search 6 [63, 3] 24 17 = false := by
  rfl

private theorem certificate695 :
    search 18 [63, 3] 24 17 = false := by
  rfl

private theorem certificate696 :
    search 48 [63, 3] 24 17 = false := by
  rfl

private theorem certificate697 :
    search 11 [63, 3] 25 17 = false := by
  rfl

private theorem certificate698 :
    search 25 [63, 3] 25 17 = false := by
  rfl

private theorem certificate699 :
    search 5 [63, 3] 26 17 = false := by
  rfl

private theorem certificate700 :
    search 40 [63, 3] 26 17 = false := by
  rfl

private theorem certificate701 :
    search 4 [63, 3] 27 17 = false := by
  rfl

private theorem certificate702 :
    search 32 [63, 3] 27 17 = false := by
  rfl

private theorem certificate703 :
    search 10 [63, 3] 28 17 = false := by
  rfl

private theorem certificate704 :
    search 17 [63, 3] 28 17 = false := by
  rfl

private theorem certificate705 :
    search 63 [3] 29 18 = false := by
  have h : next 63 [3] 29 18 = [(15, 18), (57, 18), (14, 19), (49, 19), (13, 20), (41, 20), (19, 21), (26, 21), (12, 22), (33, 22), (7, 23), (56, 23), (6, 24), (18, 24), (48, 24), (11, 25), (25, 25), (5, 26), (40, 26), (4, 27), (32, 27), (10, 28), (17, 28)] := by rfl
  rewrite [search, h]
  simp only [List.any_cons, List.any_nil, certificate682, certificate683, certificate684, certificate685, certificate686, certificate687, certificate688, certificate689, certificate690, certificate691, certificate692, certificate693, certificate694, certificate695, certificate696, certificate697, certificate698, certificate699, certificate700, certificate701, certificate702, certificate703, certificate704, Bool.or_self]

private theorem certificate706 :
    search 3 [] 34 19 = false := by
  have h : next 3 [] 34 19 = [(50, 19), (52, 19), (49, 20), (53, 20), (47, 21), (48, 22), (54, 22), (59, 23), (58, 24), (60, 24), (55, 25), (57, 26), (61, 26), (56, 27), (62, 27), (63, 29)] := by rfl
  rewrite [search, h]
  simp only [List.any_cons, List.any_nil, certificate633, certificate634, certificate635, certificate636, certificate637, certificate638, certificate639, certificate640, certificate641, certificate642, certificate658, certificate659, certificate660, certificate680, certificate681, certificate705, Bool.or_self]

private theorem certificate707 :
    search 7 [9] 19 18 = false := by
  rfl

private theorem certificate708 :
    search 23 [9] 19 18 = false := by
  rfl

private theorem certificate709 :
    search 56 [9] 19 18 = false := by
  rfl

private theorem certificate710 :
    search 58 [9] 19 18 = false := by
  rfl

private theorem certificate711 :
    search 31 [9] 20 18 = false := by
  rfl

private theorem certificate712 :
    search 59 [9] 20 18 = false := by
  rfl

private theorem certificate713 :
    search 46 [9] 21 18 = false := by
  rfl

private theorem certificate714 :
    search 53 [9] 21 18 = false := by
  rfl

private theorem certificate715 :
    search 39 [9] 22 18 = false := by
  rfl

private theorem certificate716 :
    search 60 [9] 22 18 = false := by
  rfl

private theorem certificate717 :
    search 54 [9] 24 18 = false := by
  rfl

private theorem certificate718 :
    search 47 [9] 25 18 = false := by
  rfl

private theorem certificate719 :
    search 61 [9] 25 18 = false := by
  rfl

private theorem certificate720 :
    search 55 [9] 28 18 = false := by
  rfl

private theorem certificate721 :
    search 62 [9] 28 18 = false := by
  rfl

private theorem certificate722 :
    search 63 [9] 30 18 = false := by
  rfl

private theorem certificate723 :
    search 9 [] 34 19 = false := by
  have h : next 9 [] 34 19 = [(7, 19), (23, 19), (56, 19), (58, 19), (31, 20), (59, 20), (46, 21), (53, 21), (39, 22), (60, 22), (54, 24), (47, 25), (61, 25), (55, 28), (62, 28), (63, 30)] := by rfl
  rewrite [search, h]
  simp only [List.any_cons, List.any_nil, certificate707, certificate708, certificate709, certificate710, certificate711, certificate712, certificate713, certificate714, certificate715, certificate716, certificate717, certificate718, certificate719, certificate720, certificate721, certificate722, Bool.or_self]

private theorem certificate724 :
    search 57 [10] 19 18 = false := by
  rfl

private theorem certificate725 :
    search 59 [10] 19 18 = false := by
  rfl

private theorem certificate726 :
    search 56 [10] 20 18 = false := by
  rfl

private theorem certificate727 :
    search 60 [10] 20 18 = false := by
  rfl

private theorem certificate728 :
    search 47 [10] 21 18 = false := by
  rfl

private theorem certificate729 :
    search 54 [10] 21 18 = false := by
  rfl

private theorem certificate730 :
    search 61 [10] 22 18 = false := by
  rfl

private theorem certificate731 :
    search 55 [10] 24 18 = false := by
  rfl

private theorem certificate732 :
    search 62 [10] 25 18 = false := by
  rfl

private theorem certificate733 :
    search 63 [10] 28 18 = false := by
  rfl

private theorem certificate734 :
    search 10 [] 34 19 = false := by
  have h : next 10 [] 34 19 = [(57, 19), (59, 19), (56, 20), (60, 20), (47, 21), (54, 21), (61, 22), (55, 24), (62, 25), (63, 28)] := by rfl
  rewrite [search, h]
  simp only [List.any_cons, List.any_nil, certificate724, certificate725, certificate726, certificate727, certificate728, certificate729, certificate730, certificate731, certificate732, certificate733, Bool.or_self]

private theorem certificate735 :
    search 58 [11] 19 18 = false := by
  rfl

private theorem certificate736 :
    search 60 [11] 19 18 = false := by
  rfl

private theorem certificate737 :
    search 57 [11] 20 18 = false := by
  rfl

private theorem certificate738 :
    search 61 [11] 20 18 = false := by
  rfl

private theorem certificate739 :
    search 55 [11] 21 18 = false := by
  rfl

private theorem certificate740 :
    search 56 [11] 22 18 = false := by
  rfl

private theorem certificate741 :
    search 62 [11] 22 18 = false := by
  rfl

private theorem certificate742 :
    search 63 [11] 25 18 = false := by
  rfl

private theorem certificate743 :
    search 11 [] 34 19 = false := by
  have h : next 11 [] 34 19 = [(58, 19), (60, 19), (57, 20), (61, 20), (55, 21), (56, 22), (62, 22), (63, 25)] := by rfl
  rewrite [search, h]
  simp only [List.any_cons, List.any_nil, certificate735, certificate736, certificate737, certificate738, certificate739, certificate740, certificate741, certificate742, Bool.or_self]

private theorem certificate744 :
    search 55 [18] 21 18 = false := by
  rfl

private theorem certificate745 :
    search 62 [18] 21 18 = false := by
  rfl

private theorem certificate746 :
    search 63 [18] 24 18 = false := by
  rfl

private theorem certificate747 :
    search 18 [] 34 19 = false := by
  have h : next 18 [] 34 19 = [(55, 21), (62, 21), (63, 24)] := by rfl
  rewrite [search, h]
  simp only [List.any_cons, List.any_nil, certificate744, certificate745, certificate746, Bool.or_self]

private theorem certificate748 :
    search 63 [19] 21 18 = false := by
  rfl

private theorem certificate749 :
    search 19 [] 34 19 = false := by
  have h : next 19 [] 34 19 = [(63, 21)] := by rfl
  rewrite [search, h]
  simp only [List.any_cons, List.any_nil, certificate748, Bool.or_self]

private theorem certificate750 :
    search 27 [] 34 19 = false := by
  rfl

theorem search_canonical (p : Point) (hx : p.1.val ≤ p.2.val) (hy : p.2.val ≤ 3) :
    search (pointCode p) [] 34 19 = false := by
  rcases p with ⟨x,y⟩
  change x.val ≤ y.val at hx
  change y.val ≤ 3 at hy
  have hcases : (x,y) ∈ ([(0,0), (0,1), (0,2), (0,3), (1,1), (1,2), (1,3), (2,2), (2,3), (3,3)] : List Point) := by
    fin_cases x <;> fin_cases y <;> simp_all
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcases
  rcases hcases with h | h | h | h | h | h | h | h | h | h
  · rewrite [h]
    exact certificate345
  · rewrite [h]
    exact certificate539
  · rewrite [h]
    exact certificate632
  · rewrite [h]
    exact certificate706
  · rewrite [h]
    exact certificate723
  · rewrite [h]
    exact certificate734
  · rewrite [h]
    exact certificate743
  · rewrite [h]
    exact certificate747
  · rewrite [h]
    exact certificate749
  · rewrite [h]
    exact certificate750

theorem increasing_le : maxSteps 8 (fun _ => StrictMono) ≤ 18 := by
  unfold maxSteps
  apply csSup_le'
  intro k hk
  rcases hk with ⟨path, hp, hm⟩
  by_contra h
  have hk : 19 ≤ k := by omega
  obtain ⟨fx,fy,sw,hx,hy⟩ := orient_canonical (reversed path 0)
  have hd := reversed_descending hk hp hm fx fy sw
  have hs := search_of_descending hd 19 0 34 (by decide) (fun _ => stepRank_lt_top _ _)
  change search (pointCode (orient fx fy sw (reversed path 0))) [] 34 19 = true at hs
  rw [search_canonical _ hx hy] at hs
  contradiction

end GridCertificate

open OMA.S_oeis_a272719

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a272719.main) := by
  intro claim
  have h := (claim 8 (by decide)).2
  have hmin : (28 : ℤ) ≤ (maxSteps 8 (fun _ => Function.Injective) : ℤ) := by
    exact_mod_cast GridCertificate.distinct_ge
  have hmax : (maxSteps 8 (fun _ => StrictMono) : ℚ) ≤ 18 := by
    exact_mod_cast GridCertificate.increasing_le
  have hceil : ⌈(3 / 2 : ℚ) * (maxSteps 8 (fun _ => StrictMono) : ℚ)⌉ ≤ (27 : ℤ) := calc
    _ ≤ ⌈(3 / 2 : ℚ) * 18⌉ := Int.ceil_mono (mul_le_mul_of_nonneg_left hmax (by norm_num))
    _ = 27 := by norm_num
  have hbad : (28 : ℤ) ≤ 27 := hmin.trans (h.trans hceil)
  omega
