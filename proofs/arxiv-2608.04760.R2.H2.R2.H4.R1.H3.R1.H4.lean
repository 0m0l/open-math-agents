import OMAReductions.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H3_R1

/-!
The size-nine branch is separated by equalities of pair sums. In the
non-proportional cases, twenty pairs certify the lower bound. In the
proportional cases, the common adjacent gap divides all nine entries
and the diameter is too small after normalization.

Source: https://arxiv.org/abs/2608.04760
-/
-- Credit: @gabrielmontufar

open OMA.S_arxiv_2608_04760

private theorem oma_freiman_size9_h4_indexed_sum_mem {A : Finset ℕ} {x y : ℕ}
    (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y) :
    x + y ∈ restrictedSumset A := by
  have hp : (x, y) ∈ A.product A := Finset.mem_product.mpr ⟨hx, hy⟩
  unfold restrictedSumset
  simp only [Finset.mem_image, Finset.mem_filter]
  exact ⟨(x, y), ⟨hp, hxy⟩, rfl⟩

-- Monotonicity handles comparable pairs. The supplied inequalities handle crossing pairs.
set_option maxHeartbeats 240000 in
private theorem oma_freiman_size9_h4_certified_sum_bound {a : ℕ → ℕ} {A : Finset ℕ}
    (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (w : List (ℕ × ℕ)) (cross : List ((ℕ × ℕ) × (ℕ × ℕ)))
    (hsize : w.length = 20)
    (hrange : w.all (fun p => decide (p.1 < p.2 ∧ p.2 < 9)) = true)
    (hlex : w.Pairwise (fun p q => p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)))
    (hcross : (w.flatMap fun p => (w.filter fun q => decide (p.1 < q.1 ∧ q.2 < p.2)).map
      (fun q => (p, q))) = cross)
    (hneq : ∀ e ∈ cross, a e.1.1 + a e.1.2 ≠ a e.2.1 + a e.2.2) :
    20 ≤ (restrictedSumset A).card := by
  let f : ℕ × ℕ → ℕ := fun p => a p.1 + a p.2
  have good (p : ℕ × ℕ) (hp : p ∈ w) : p.1 < p.2 ∧ p.2 < 9 :=
    of_decide_eq_true ((List.all_eq_true.mp hrange) p hp)
  have le9 (p : ℕ × ℕ) (hp : p ∈ w) : p.1 < 9 ∧ p.2 < 9 :=
    ⟨lt_trans (good p hp).1 (good p hp).2, (good p hp).2⟩
  have sep : w.Pairwise (fun p q => f p ≠ f q) := by
    apply hlex.imp_of_mem
    intro p q hp hq hlo
    have hp1 := Set.mem_Iio.mpr (le9 p hp).1
    have hp2 := Set.mem_Iio.mpr (le9 p hp).2
    have hq1 := Set.mem_Iio.mpr (le9 q hq).1
    have hq2 := Set.mem_Iio.mpr (le9 q hq).2
    rcases hlo with h | ⟨h, h'⟩
    · by_cases he : p.2 ≤ q.2
      · exact (Nat.add_lt_add_of_lt_of_le (ha hp1 hq1 h) (ha.monotoneOn hp2 hq2 he)).ne
      · have hi : (p, q) ∈ cross := by
          rw [← hcross]
          exact List.mem_flatMap.mpr ⟨p, hp, List.mem_map.mpr ⟨q,
            List.mem_filter.mpr ⟨hq, decide_eq_true ⟨h, Nat.lt_of_not_le he⟩⟩, rfl⟩⟩
        exact hneq _ hi
    · have hsame : a p.1 = a q.1 := congrArg a h
      exact (Nat.add_lt_add_of_le_of_lt hsame.le (ha hp2 hq2 h')).ne
  have hnodup : (w.map f).Nodup := List.pairwise_map.mpr sep
  have hcards : (w.map f).toFinset.card = 20 := by
    rw [List.toFinset_card_of_nodup hnodup, List.length_map, hsize]
  have hsub : (w.map f).toFinset ⊆ restrictedSumset A := by
    intro z hz
    have hz' : z ∈ w.map f := (List.mem_toFinset).mp hz
    obtain ⟨p, hp, hpz⟩ := List.mem_map.mp hz'
    have ha_mem : f p ∈ restrictedSumset A :=
      oma_freiman_size9_h4_indexed_sum_mem (hm p.1 (le9 p hp).1) (hm p.2 (le9 p hp).2)
        (ha (Set.mem_Iio.mpr (le9 p hp).1) (Set.mem_Iio.mpr (le9 p hp).2) (good p hp).1).ne
    exact hpz ▸ ha_mem
  simpa only [hcards] using Finset.card_le_card hsub

/-- A common scale for the nine entries would contradict the two
normalization conditions if it bounds the diameter by fifteen times itself. -/
private theorem oma_freiman_size9_h4_exclude_common_scale {a : ℕ → ℕ} {d : ℕ}
    (hcommon : ∀ d : ℕ, (∀ i : Fin 9, d ∣ a i.val) → d ∣ (1 : ℕ)) (hbig : 16 ≤ a 8)
    (hdiv : ∀ i : Fin 9, d ∣ a i.val) (hspan : a 8 ≤ 15 * d) : False := by
  have hd1 : d ≤ 1 := Nat.le_of_dvd Nat.one_pos (hcommon d hdiv)
  omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_01 (a : ℕ → ℕ) (A : Finset ℕ) (hcommon : ∀ d : ℕ, (∀ i : Fin 9, d ∣ a i.val) → d ∣ (1 : ℕ))
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep0 : a 0 < a 1)
    (h2 : a 1 + a 3 = a 4)
    (h3 : a 1 + a 4 = a 5)
    (hb0 : a 4 + a 8 = a 5 + a 7)
    (hb1 : a 5 + a 8 = a 6 + a 7)
    (hb2 : a 2 + a 6 = a 3 + a 4)
    (hb3 : a 1 + a 6 = a 2 + a 4)
    (hb4 : a 1 + a 8 = a 3 + a 5) :
    20 ≤ (restrictedSumset A).card := by
  exfalso
  apply oma_freiman_size9_h4_exclude_common_scale (d := a 1 - a 0) hcommon hbig
  · intro i
    fin_cases i
    · refine ⟨0, ?_⟩
      change a 0 = (a 1 - a 0) * 0
      clear hbig h2 h3 hb0 hb1 hb2 hb3 hb4
      omega
    · refine ⟨1, ?_⟩
      change a 1 = (a 1 - a 0) * 1
      clear hbig h2 h3 hb0 hb1 hb2 hb3 hb4
      omega
    · refine ⟨3, ?_⟩
      change a 2 = (a 1 - a 0) * 3
      clear hbig h2 hb2 hb4
      omega
    · refine ⟨5, ?_⟩
      change a 3 = (a 1 - a 0) * 5
      clear hbig h2 hb4
      omega
    · refine ⟨6, ?_⟩
      change a 4 = (a 1 - a 0) * 6
      clear hbig hb4
      omega
    · refine ⟨7, ?_⟩
      change a 5 = (a 1 - a 0) * 7
      clear hbig hb4
      omega
    · refine ⟨8, ?_⟩
      change a 6 = (a 1 - a 0) * 8
      clear hbig hb4
      omega
    · refine ⟨10, ?_⟩
      change a 7 = (a 1 - a 0) * 10
      clear hbig
      omega
    · refine ⟨11, ?_⟩
      change a 8 = (a 1 - a 0) * 11
      clear hbig
      omega
  · change a 8 ≤ 15 * (a 1 - a 0)
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_02 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep1 : a 1 < a 2)
    (hstep4 : a 4 < a 5)
    (hstep5 : a 5 < a 6)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 = a 4)
    (h3 : a 1 + a 4 = a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (hb0 : a 4 + a 8 = a 5 + a 7)
    (hb1 : a 5 + a 8 = a 6 + a 7)
    (hb2 : a 2 + a 6 = a 3 + a 4)
    (hb3 : a 1 + a 6 = a 2 + a 4)
    (hb4 : a 1 + a 8 ≠ a 3 + a 5) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h4_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 6), (2, 5), (2, 6), (2,
    8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 6), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 5), (1, 2)), ((0, 6), (1, 2)), ((0, 6), (2,
    5)), ((0, 6), (3, 5)), ((1, 6), (2, 5)), ((1, 6), (3, 5)), ((2, 6), (3, 5)), ((2, 8),
    (3, 5)), ((2, 8), (3, 6)), ((2, 8), (3, 7)), ((2, 8), (4, 6)), ((3, 7), (4, 6)), ((3,
    8), (4, 6))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear hstep0 hstep1 hstep4 hstep5 hstep6 h2 h3 h4 hb0 hb1 hb2 hb3 hb4
    omega
  · change a 0 + a 4 ≠ a 1 + a 2
    clear hstep0 hstep4 hstep5 hstep6 h1 h3 h4 hb0 hb1 hb4
    omega
  · change a 0 + a 5 ≠ a 1 + a 2
    clear hstep0 hstep1 hstep6 h1 h3 h4 hb0 hb1 hb3 hb4
    omega
  · change a 0 + a 6 ≠ a 1 + a 2
    clear hstep0 hstep1 hstep6 h1 h3 h4 hb0 hb1 hb3 hb4
    omega
  · change a 0 + a 6 ≠ a 2 + a 5
    clear hzero hstep4 hstep5 hstep6 h1 h2 h3 h4 hb2 hb4
    omega
  · change a 0 + a 6 ≠ a 3 + a 5
    clear hzero hstep4 hstep5 hstep6 h1 h2 h3 h4 hb4
    omega
  · change a 1 + a 6 ≠ a 2 + a 5
    clear hzero hstep0 hstep4 hstep5 hstep6 h1 h2 h3 h4 hb2 hb4
    omega
  · change a 1 + a 6 ≠ a 3 + a 5
    clear hzero hstep0 hstep4 hstep5 hstep6 h1 h2 h3 h4 hb4
    omega
  · change a 2 + a 6 ≠ a 3 + a 5
    clear hzero hstep0 hstep4 hstep5 hstep6 h1 h2 h3 h4 hb4
    omega
  · change a 2 + a 8 ≠ a 3 + a 5
    clear hzero hstep0 hstep1 hstep4 hstep5 h1 h2 h3 h4 hb1 hb3 hb4
    omega
  · change a 2 + a 8 ≠ a 3 + a 6
    clear hzero hstep0 hstep1 hstep4 hstep5 hstep6 h1 h2 hb0 hb3 hb4
    omega
  · change a 2 + a 8 ≠ a 3 + a 7
    clear hzero hstep0 hstep4 hstep5 hstep6 h1 h2 h3 h4 hb4
    omega
  · change a 2 + a 8 ≠ a 4 + a 6
    clear hzero hstep0 hstep1 hstep4 hstep5 hstep6 h1 h4 hb0 hb1 hb2
    omega
  · change a 3 + a 7 ≠ a 4 + a 6
    clear hzero hstep0 hstep1 hstep4 hstep5 hstep6 h1 h3 hb0 hb1 hb2 hb3 hb4
    omega
  · change a 3 + a 8 ≠ a 4 + a 6
    clear hzero hstep0 hstep1 hstep4 hstep5 h1 h4 hb1 hb2 hb3 hb4
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_03 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 = a 4)
    (h3 : a 1 + a 4 = a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (h5 : a 1 + a 5 ≠ a 2 + a 4)
    (hb0 : a 4 + a 8 = a 5 + a 7)
    (hb1 : a 5 + a 8 = a 6 + a 7)
    (hb2 : a 2 + a 6 = a 3 + a 4)
    (hb3 : a 1 + a 6 ≠ a 2 + a 4) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h4_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 6), (2, 4), (2, 5), (2,
    6), (3, 5), (3, 6), (3, 7), (3, 8), (4, 6), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 5), (1, 2)), ((0, 5), (2, 4)), ((0, 6), (1,
    2)), ((0, 6), (2, 4)), ((0, 6), (2, 5)), ((0, 6), (3, 5)), ((1, 6), (2, 4)), ((1, 6),
    (2, 5)), ((1, 6), (3, 5)), ((2, 6), (3, 5)), ((3, 7), (4, 6)), ((3, 8), (4, 6))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear hstep0 hstep1 hstep2 hstep6 h2 h3 h4 h5 hb0 hb1 hb2 hb3
    omega
  · change a 0 + a 4 ≠ a 1 + a 2
    clear hstep0 hstep1 hstep6 h1 h3 h4 h5 hb0 hb1 hb2 hb3
    omega
  · change a 0 + a 5 ≠ a 1 + a 2
    clear hstep0 hstep1 hstep6 h1 h3 h4 h5 hb3
    omega
  · change a 0 + a 5 ≠ a 2 + a 4
    clear hstep0 hstep2 hstep6 h1 h2 h4 h5 hb0 hb1 hb2 hb3
    omega
  · change a 0 + a 6 ≠ a 1 + a 2
    clear hstep0 hstep1 hstep6 h1 h3 h4 h5 hb0 hb1 hb3
    omega
  · change a 0 + a 6 ≠ a 2 + a 4
    clear hstep0 hstep1 hstep2 hstep6 h1 h2 h4 hb2 hb3
    omega
  · change a 0 + a 6 ≠ a 2 + a 5
    clear hstep0 hstep2 hstep6 h1 h2 h4 h5 hb2 hb3
    omega
  · change a 0 + a 6 ≠ a 3 + a 5
    clear hzero hstep6 h1 h2 h3 h4 h5 hb3
    omega
  · change a 1 + a 6 ≠ a 2 + a 4
    clear hzero hstep0 hstep1 hstep2 hstep6 h1 h2 h3 h4 h5 hb0 hb1 hb2
    omega
  · change a 1 + a 6 ≠ a 2 + a 5
    clear hzero hstep0 hstep1 hstep2 hstep6 h1 h2 h3 h4 hb2 hb3
    omega
  · change a 1 + a 6 ≠ a 3 + a 5
    clear hzero hstep0 hstep6 h1 h2 h3 h4 h5 hb3
    omega
  · change a 2 + a 6 ≠ a 3 + a 5
    clear hzero hstep0 hstep1 hstep6 h1 h2 h3 h4 h5 hb3
    omega
  · change a 3 + a 7 ≠ a 4 + a 6
    clear hzero hstep0 hstep1 hstep2 hstep6 h1 h3 h5 hb0 hb1 hb2 hb3
    omega
  · change a 3 + a 8 ≠ a 4 + a 6
    clear hzero hstep0 hstep1 hstep2 h1 h4 h5 hb1 hb2 hb3
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_04 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep4 : a 4 < a 5)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 = a 4)
    (h3 : a 1 + a 4 = a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (h5 : a 1 + a 5 ≠ a 2 + a 4)
    (hb0 : a 4 + a 8 = a 5 + a 7)
    (hb1 : a 5 + a 8 = a 6 + a 7)
    (hb2 : a 2 + a 6 ≠ a 3 + a 4) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h4_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (2, 3), (2, 4), (2, 5), (2, 6), (3,
    4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 6), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (2, 3)), ((0, 5), (1, 2)), ((0, 5), (2,
    3)), ((0, 5), (2, 4)), ((0, 5), (3, 4)), ((2, 5), (3, 4)), ((2, 6), (3, 4)), ((2, 6),
    (3, 5)), ((3, 7), (4, 6)), ((3, 8), (4, 6))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear hstep1 hstep2 hstep4 hstep6 h2 h3 h4 h5 hb0 hb1 hb2
    omega
  · change a 0 + a 4 ≠ a 1 + a 2
    clear hstep1 hstep4 hstep6 h1 h3 h4 h5 hb0 hb1 hb2
    omega
  · change a 0 + a 4 ≠ a 2 + a 3
    clear hstep2 hstep4 hstep6 h1 h3 h4 h5 hb0 hb1 hb2
    omega
  · change a 0 + a 5 ≠ a 1 + a 2
    clear hstep1 hstep6 h1 h3 h4 h5 hb0 hb1 hb2
    omega
  · change a 0 + a 5 ≠ a 2 + a 3
    clear hstep1 hstep2 hstep4 hstep6 h1 h3 h4 hb0 hb1 hb2
    omega
  · change a 0 + a 5 ≠ a 2 + a 4
    clear hstep2 hstep4 hstep6 h1 h2 h4 h5 hb0 hb1 hb2
    omega
  · change a 0 + a 5 ≠ a 3 + a 4
    clear hstep4 hstep6 h1 h2 h4 h5 hb0 hb1 hb2
    omega
  · change a 2 + a 5 ≠ a 3 + a 4
    clear hzero hstep1 hstep2 hstep4 hstep6 h2 h4 h5 hb0 hb1 hb2
    omega
  · change a 2 + a 6 ≠ a 3 + a 4
    clear hzero hstep1 hstep2 hstep4 hstep6 h1 h2 h3 h4 h5 hb0 hb1
    omega
  · change a 2 + a 6 ≠ a 3 + a 5
    clear hzero hstep1 hstep2 hstep4 hstep6 h2 h4 h5 hb2
    omega
  · change a 3 + a 7 ≠ a 4 + a 6
    clear hzero hstep1 hstep2 hstep4 hstep6 h1 h3 h5 hb0 hb1 hb2
    omega
  · change a 3 + a 8 ≠ a 4 + a 6
    clear hzero hstep1 hstep2 hstep4 h1 h4 h5 hb1 hb2
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_05 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (hstep5 : a 5 < a 6)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 = a 4)
    (h3 : a 1 + a 4 = a 5)
    (h5 : a 1 + a 5 ≠ a 2 + a 4)
    (hb0 : a 4 + a 8 = a 5 + a 7)
    (hb1 : a 5 + a 8 ≠ a 6 + a 7) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h4_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (2, 3), (2, 4), (2, 5), (3, 4), (3,
    5), (3, 6), (3, 8), (4, 5), (4, 6), (4, 8), (5, 8), (6, 7), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (2, 3)), ((0, 5), (1, 2)), ((0, 5), (2,
    3)), ((0, 5), (2, 4)), ((0, 5), (3, 4)), ((2, 5), (3, 4)), ((3, 6), (4, 5)), ((3, 8),
    (4, 5)), ((3, 8), (4, 6)), ((3, 8), (6, 7)), ((4, 8), (6, 7)), ((5, 8), (6, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 h2 h3 h5 hb0 hb1
    omega
  · change a 0 + a 4 ≠ a 1 + a 2
    clear hstep1 hstep3 hstep4 hstep5 hstep6 h1 h3 h5 hb0 hb1
    omega
  · change a 0 + a 4 ≠ a 2 + a 3
    clear hstep2 hstep3 hstep4 hstep5 hstep6 h1 h3 h5 hb0 hb1
    omega
  · change a 0 + a 5 ≠ a 1 + a 2
    clear hstep1 hstep3 hstep5 hstep6 h1 h3 h5 hb0 hb1
    omega
  · change a 0 + a 5 ≠ a 2 + a 3
    clear hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 h1 h3 hb0 hb1
    omega
  · change a 0 + a 5 ≠ a 2 + a 4
    clear hstep2 hstep3 hstep4 hstep5 hstep6 h1 h2 h5 hb0 hb1
    omega
  · change a 0 + a 5 ≠ a 3 + a 4
    clear hstep3 hstep4 hstep5 hstep6 h1 h2 h5 hb0 hb1
    omega
  · change a 2 + a 5 ≠ a 3 + a 4
    clear hzero hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 h2 h5 hb0 hb1
    omega
  · change a 3 + a 6 ≠ a 4 + a 5
    clear hzero hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 h1 h5
    omega
  · change a 3 + a 8 ≠ a 4 + a 5
    clear hzero hstep1 hstep2 hstep3 hstep4 h1 h5 hb1
    omega
  · change a 3 + a 8 ≠ a 4 + a 6
    clear hzero hstep1 hstep2 hstep3 hstep4 hstep5 h1 h5 hb1
    omega
  · change a 3 + a 8 ≠ a 6 + a 7
    clear hzero hstep1 hstep2 hstep4 hstep6 h1 h2 h3 h5 hb1
    omega
  · change a 4 + a 8 ≠ a 6 + a 7
    clear hzero hstep1 hstep2 hstep3 hstep4 hstep6 h1 h2 h3 h5 hb1
    omega
  · change a 5 + a 8 ≠ a 6 + a 7
    clear hzero hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 h1 h2 h3 h5 hb0
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_06 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep4 : a 4 < a 5)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 = a 4)
    (h3 : a 1 + a 4 = a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (h5 : a 1 + a 5 ≠ a 2 + a 4)
    (hb0 : a 4 + a 8 ≠ a 5 + a 7) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h4_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (2, 3), (2, 4), (2, 5), (3, 4), (3,
    5), (3, 6), (3, 7), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (2, 3)), ((0, 5), (1, 2)), ((0, 5), (2,
    3)), ((0, 5), (2, 4)), ((0, 5), (3, 4)), ((2, 5), (3, 4)), ((3, 7), (4, 6)), ((4, 8),
    (5, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear hstep1 hstep2 hstep4 h2 h3 h4 h5 hb0
    omega
  · change a 0 + a 4 ≠ a 1 + a 2
    clear hstep1 hstep4 h1 h3 h4 h5 hb0
    omega
  · change a 0 + a 4 ≠ a 2 + a 3
    clear hstep2 hstep4 h1 h3 h4 h5 hb0
    omega
  · change a 0 + a 5 ≠ a 1 + a 2
    clear hstep1 h1 h3 h4 h5 hb0
    omega
  · change a 0 + a 5 ≠ a 2 + a 3
    clear hstep1 hstep2 hstep4 h1 h3 h4 hb0
    omega
  · change a 0 + a 5 ≠ a 2 + a 4
    clear hstep2 hstep4 h1 h2 h4 h5 hb0
    omega
  · change a 0 + a 5 ≠ a 3 + a 4
    clear hstep4 h1 h2 h4 h5 hb0
    omega
  · change a 2 + a 5 ≠ a 3 + a 4
    clear hzero hstep1 hstep2 hstep4 h2 h4 h5 hb0
    omega
  · change a 3 + a 7 ≠ a 4 + a 6
    clear hzero hstep1 hstep2 hstep4 h1 h3 h5 hb0
    omega
  · change a 4 + a 8 ≠ a 5 + a 7
    clear hzero hstep1 hstep2 hstep4 h1 h2 h3 h4 h5
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_07 (a : ℕ → ℕ) (A : Finset ℕ) (hcommon : ∀ d : ℕ, (∀ i : Fin 9, d ∣ a i.val) → d ∣ (1 : ℕ))
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep1 : a 1 < a 2)
    (h1 : a 1 + a 2 = a 3)
    (h5 : 3 * a 1 = 2 * a 2)
    (hb5 : a 0 + a 5 = a 1 + a 3)
    (hb6 : a 1 + a 4 = a 2 + a 3)
    (hb7 : a 5 + a 8 = a 6 + a 7)
    (hb8 : a 4 + a 8 = a 5 + a 7)
    (hb9 : a 1 + a 8 = a 3 + a 5) :
    20 ≤ (restrictedSumset A).card := by
  exfalso
  apply oma_freiman_size9_h4_exclude_common_scale (d := a 2 - a 1) hcommon hbig
  · intro i
    fin_cases i
    · refine ⟨0, ?_⟩
      change a 0 = (a 2 - a 1) * 0
      clear hbig h1 h5 hb5 hb6 hb7 hb8 hb9
      omega
    · refine ⟨2, ?_⟩
      change a 1 = (a 2 - a 1) * 2
      clear hzero hbig h1 hb5 hb6 hb7 hb8 hb9
      omega
    · refine ⟨3, ?_⟩
      change a 2 = (a 2 - a 1) * 3
      clear hzero hbig h1 hb5 hb6 hb7 hb8 hb9
      omega
    · refine ⟨5, ?_⟩
      change a 3 = (a 2 - a 1) * 5
      clear hzero hbig hb5 hb6 hb7 hb8 hb9
      omega
    · refine ⟨6, ?_⟩
      change a 4 = (a 2 - a 1) * 6
      clear hzero hbig hb5 hb7 hb8 hb9
      omega
    · refine ⟨7, ?_⟩
      change a 5 = (a 2 - a 1) * 7
      clear hbig hb6 hb7 hb8 hb9
      omega
    · refine ⟨8, ?_⟩
      change a 6 = (a 2 - a 1) * 8
      clear hbig hb9
      omega
    · refine ⟨9, ?_⟩
      change a 7 = (a 2 - a 1) * 9
      clear hzero hbig hb5 hb7
      omega
    · refine ⟨10, ?_⟩
      change a 8 = (a 2 - a 1) * 10
      clear hbig hb6 hb7 hb8
      omega
  · change a 8 ≤ 15 * (a 2 - a 1)
    clear hb6 hb7 hb8
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_08 (a : ℕ → ℕ) (A : Finset ℕ) (hcommon : ∀ d : ℕ, (∀ i : Fin 9, d ∣ a i.val) → d ∣ (1 : ℕ))
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep1 : a 1 < a 2)
    (h1 : a 1 + a 2 = a 3)
    (h5 : 3 * a 1 = 2 * a 2)
    (hb5 : a 0 + a 5 = a 1 + a 3)
    (hb6 : a 1 + a 4 = a 2 + a 3)
    (hb7 : a 5 + a 8 = a 6 + a 7)
    (hb8 : a 4 + a 8 = a 5 + a 7)
    (hb10 : a 1 + a 8 = a 4 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  exfalso
  apply oma_freiman_size9_h4_exclude_common_scale (d := a 2 - a 1) hcommon hbig
  · intro i
    fin_cases i
    · refine ⟨0, ?_⟩
      change a 0 = (a 2 - a 1) * 0
      clear hbig h1 h5 hb5 hb6 hb7 hb8 hb10
      omega
    · refine ⟨2, ?_⟩
      change a 1 = (a 2 - a 1) * 2
      clear hzero hbig h1 hb5 hb6 hb7 hb8 hb10
      omega
    · refine ⟨3, ?_⟩
      change a 2 = (a 2 - a 1) * 3
      clear hzero hbig h1 hb5 hb6 hb7 hb8 hb10
      omega
    · refine ⟨5, ?_⟩
      change a 3 = (a 2 - a 1) * 5
      clear hzero hbig hb5 hb6 hb7 hb8 hb10
      omega
    · refine ⟨6, ?_⟩
      change a 4 = (a 2 - a 1) * 6
      clear hzero hbig hb5 hb7 hb8 hb10
      omega
    · refine ⟨7, ?_⟩
      change a 5 = (a 2 - a 1) * 7
      clear hbig hb6 hb7 hb8 hb10
      omega
    · refine ⟨8, ?_⟩
      change a 6 = (a 2 - a 1) * 8
      clear hbig hb10
      omega
    · refine ⟨11, ?_⟩
      change a 7 = (a 2 - a 1) * 11
      clear hbig hb8
      omega
    · refine ⟨12, ?_⟩
      change a 8 = (a 2 - a 1) * 12
      clear hbig hb6
      omega
  · change a 8 ≤ 15 * (a 2 - a 1)
    clear hb6
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_09 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 = a 3)
    (h4 : a 1 + a 6 ≠ a 7)
    (h5 : 3 * a 1 = 2 * a 2)
    (hb5 : a 0 + a 5 = a 1 + a 3)
    (hb6 : a 1 + a 4 = a 2 + a 3)
    (hb7 : a 5 + a 8 = a 6 + a 7)
    (hb8 : a 4 + a 8 = a 5 + a 7)
    (hb9 : a 1 + a 8 ≠ a 3 + a 5)
    (hb10 : a 1 + a 8 ≠ a 4 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h4_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 5), (1, 6), (1, 8), (2, 6), (2,
    8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 6), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 6), (1, 5)), ((0, 6), (3, 5)), ((1, 6), (3, 5)), ((1, 8), (2, 6)), ((1, 8), (3,
    5)), ((1, 8), (3, 6)), ((1, 8), (3, 7)), ((1, 8), (4, 6)), ((2, 6), (3, 5)), ((2, 8),
    (3, 5)), ((2, 8), (3, 6)), ((2, 8), (3, 7)), ((2, 8), (4, 6)), ((3, 7), (4, 6)), ((3,
    8), (4, 6))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 6 ≠ a 1 + a 5
    clear hzero hstep1 hstep2 hstep6 h1 h4 h5 hb6 hb9 hb10
    omega
  · change a 0 + a 6 ≠ a 3 + a 5
    clear hzero hstep6 h1 h4 h5 hb6 hb9 hb10
    omega
  · change a 1 + a 6 ≠ a 3 + a 5
    clear hstep1 hstep6 h4 hb6 hb9 hb10
    omega
  · change a 1 + a 8 ≠ a 2 + a 6
    clear hstep1 hstep2 hstep3 h1 h4 hb7 hb9 hb10
    omega
  · change a 1 + a 8 ≠ a 3 + a 5
    clear hzero hstep1 hstep2 hstep3 hstep6 h1 h4 h5 hb5 hb6 hb7 hb8 hb10
    omega
  · change a 1 + a 8 ≠ a 3 + a 6
    clear hstep1 hstep2 hstep3 hstep6 hb7 hb9 hb10
    omega
  · change a 1 + a 8 ≠ a 3 + a 7
    clear hstep1 hstep6 h4 hb6 hb7 hb9 hb10
    omega
  · change a 1 + a 8 ≠ a 4 + a 6
    clear hzero hstep1 hstep2 hstep3 hstep6 h1 h4 h5 hb5 hb6 hb7 hb8 hb9
    omega
  · change a 2 + a 6 ≠ a 3 + a 5
    clear hstep1 hstep2 hstep6 h4 h5 hb6 hb9 hb10
    omega
  · change a 2 + a 8 ≠ a 3 + a 5
    clear hstep1 hstep2 hstep3 h4 hb9 hb10
    omega
  · change a 2 + a 8 ≠ a 3 + a 6
    clear hstep1 hstep2 hstep3 hstep6 h1 h4 hb10
    omega
  · change a 2 + a 8 ≠ a 3 + a 7
    clear hstep1 hstep2 hstep6 h4 h5 hb6 hb7 hb9 hb10
    omega
  · change a 2 + a 8 ≠ a 4 + a 6
    clear hstep1 hstep2 hstep3 hstep6 hb7 hb9 hb10
    omega
  · change a 3 + a 7 ≠ a 4 + a 6
    clear hstep1 hstep2 hstep3 hstep6 h4 hb10
    omega
  · change a 3 + a 8 ≠ a 4 + a 6
    clear hstep1 hstep2 hstep3 h1 h4 hb7 hb9 hb10
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_10 (a : ℕ → ℕ) (A : Finset ℕ) (hcommon : ∀ d : ℕ, (∀ i : Fin 9, d ∣ a i.val) → d ∣ (1 : ℕ))
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep1 : a 1 < a 2)
    (h1 : a 1 + a 2 = a 3)
    (h5 : 3 * a 1 = 2 * a 2)
    (hb5 : a 0 + a 5 = a 1 + a 3)
    (hb6 : a 1 + a 4 = a 2 + a 3)
    (hb7 : a 5 + a 8 = a 6 + a 7)
    (hb11 : a 3 + a 8 = a 5 + a 7)
    (hb12 : a 2 + a 8 = a 4 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  exfalso
  apply oma_freiman_size9_h4_exclude_common_scale (d := a 2 - a 1) hcommon hbig
  · intro i
    fin_cases i
    · refine ⟨0, ?_⟩
      change a 0 = (a 2 - a 1) * 0
      clear hbig h1 h5 hb5 hb6 hb7 hb11 hb12
      omega
    · refine ⟨2, ?_⟩
      change a 1 = (a 2 - a 1) * 2
      clear hzero hbig h1 hb5 hb6 hb7 hb11 hb12
      omega
    · refine ⟨3, ?_⟩
      change a 2 = (a 2 - a 1) * 3
      clear hzero hbig h1 hb5 hb6 hb7 hb11 hb12
      omega
    · refine ⟨5, ?_⟩
      change a 3 = (a 2 - a 1) * 5
      clear hzero hbig hb5 hb6 hb7 hb11 hb12
      omega
    · refine ⟨6, ?_⟩
      change a 4 = (a 2 - a 1) * 6
      clear hzero hbig hb5 hb7 hb11 hb12
      omega
    · refine ⟨7, ?_⟩
      change a 5 = (a 2 - a 1) * 7
      clear hbig hb6 hb7 hb11 hb12
      omega
    · refine ⟨9, ?_⟩
      change a 6 = (a 2 - a 1) * 9
      clear hbig hb6 hb12
      omega
    · refine ⟨10, ?_⟩
      change a 7 = (a 2 - a 1) * 10
      clear hbig hb11
      omega
    · refine ⟨12, ?_⟩
      change a 8 = (a 2 - a 1) * 12
      clear hbig
      omega
  · change a 8 ≤ 15 * (a 2 - a 1)
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_11 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 = a 3)
    (h3 : a 1 + a 4 ≠ a 5)
    (h5 : 3 * a 1 = 2 * a 2)
    (hb5 : a 0 + a 5 = a 1 + a 3)
    (hb6 : a 1 + a 4 = a 2 + a 3)
    (hb7 : a 5 + a 8 = a 6 + a 7)
    (hb11 : a 3 + a 8 = a 5 + a 7)
    (hb12 : a 2 + a 8 ≠ a 4 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h4_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 4), (1, 6), (1, 8), (2, 5), (2,
    6), (2, 7), (2, 8), (3, 8), (4, 5), (4, 7), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 5), (1, 4)), ((0, 6), (1, 4)), ((0, 6), (2, 5)), ((0, 6), (4, 5)), ((1, 6), (2,
    5)), ((1, 6), (4, 5)), ((1, 8), (2, 5)), ((1, 8), (2, 6)), ((1, 8), (2, 7)), ((1, 8),
    (4, 5)), ((1, 8), (4, 7)), ((2, 6), (4, 5)), ((2, 7), (4, 5)), ((2, 8), (4, 5)), ((2,
    8), (4, 7)), ((3, 8), (4, 5)), ((3, 8), (4, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 5 ≠ a 1 + a 4
    clear hstep1 hstep2 hstep3 hstep4 hstep6 h1 h5 hb5 hb6 hb7 hb11 hb12
    omega
  · change a 0 + a 6 ≠ a 1 + a 4
    clear hzero hstep1 hstep2 hstep3 hstep6 h1 h3 h5 hb6 hb12
    omega
  · change a 0 + a 6 ≠ a 2 + a 5
    clear hzero hstep2 hstep3 hstep4 hstep6 h1 h3 h5 hb6 hb12
    omega
  · change a 0 + a 6 ≠ a 4 + a 5
    clear hzero hstep4 hstep6 h1 h3 h5 hb6 hb12
    omega
  · change a 1 + a 6 ≠ a 2 + a 5
    clear hzero hstep1 hstep2 hstep3 hstep6 h1 h3 h5 hb5 hb12
    omega
  · change a 1 + a 6 ≠ a 4 + a 5
    clear hstep1 hstep4 hstep6 h3 hb6 hb12
    omega
  · change a 1 + a 8 ≠ a 2 + a 5
    clear hzero hstep1 hstep2 h1 h3 h5 hb5 hb12
    omega
  · change a 1 + a 8 ≠ a 2 + a 6
    clear hzero hstep1 hstep2 hstep3 h1 h3 h5 hb5 hb7 hb12
    omega
  · change a 1 + a 8 ≠ a 2 + a 7
    clear hzero hstep1 hstep2 hstep3 hstep6 h1 h3 h5 hb5 hb7 hb12
    omega
  · change a 1 + a 8 ≠ a 4 + a 5
    clear hstep1 hstep2 hstep3 hstep4 h3 hb12
    omega
  · change a 1 + a 8 ≠ a 4 + a 7
    clear hstep1 hstep4 hstep6 h3 hb6 hb7 hb12
    omega
  · change a 2 + a 6 ≠ a 4 + a 5
    clear hstep1 hstep2 hstep4 hstep6 h3 h5 hb6 hb12
    omega
  · change a 2 + a 7 ≠ a 4 + a 5
    clear hzero hstep1 hstep2 hstep3 hstep4 hstep6 h1 h3 h5 hb5 hb6 hb11
    omega
  · change a 2 + a 8 ≠ a 4 + a 5
    clear hstep1 hstep2 hstep3 h3 h5 hb6 hb12
    omega
  · change a 2 + a 8 ≠ a 4 + a 7
    clear hstep1 hstep2 hstep4 hstep6 h3 h5 hb6 hb7 hb12
    omega
  · change a 3 + a 8 ≠ a 4 + a 5
    clear hzero hstep1 hstep2 h1 h3 h5 hb5 hb6 hb12
    omega
  · change a 3 + a 8 ≠ a 4 + a 7
    clear hzero hstep1 hstep2 hstep3 hstep6 h1 h3 h5 hb5 hb6 hb7 hb12
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_12 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (h1 : a 1 + a 2 = a 3)
    (h3 : a 1 + a 4 ≠ a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (h5 : 3 * a 1 = 2 * a 2)
    (hb5 : a 0 + a 5 = a 1 + a 3)
    (hb6 : a 1 + a 4 = a 2 + a 3)
    (hb7 : a 5 + a 8 = a 6 + a 7)
    (hb8 : a 4 + a 8 ≠ a 5 + a 7)
    (hb11 : a 3 + a 8 ≠ a 5 + a 7) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h4_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 4), (1, 5), (1, 6), (2, 5), (2, 6), (2,
    7), (3, 6), (3, 7), (3, 8), (4, 7), (4, 8), (5, 7), (5, 8), (6, 8), (7, 8)]
    [((0, 5), (1, 4)), ((1, 6), (2, 5)), ((2, 7), (3, 6)), ((3, 8), (4, 7)), ((3, 8), (5,
    7)), ((4, 8), (5, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 5 ≠ a 1 + a 4
    clear h1 h4 h5 hb5 hb6 hb7 hb8 hb11
    omega
  · change a 1 + a 6 ≠ a 2 + a 5
    clear h1 h3 h4 hb11
    omega
  · change a 2 + a 7 ≠ a 3 + a 6
    clear hzero h3 h5 hb5 hb6 hb7 hb8 hb11
    omega
  · change a 3 + a 8 ≠ a 4 + a 7
    clear h1 h3 h4 hb7 hb11
    omega
  · change a 3 + a 8 ≠ a 5 + a 7
    clear hzero h1 h3 h4 h5 hb5 hb6 hb7 hb8
    omega
  · change a 4 + a 8 ≠ a 5 + a 7
    clear hzero h1 h3 h4 h5 hb5 hb6 hb7 hb11
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_13 (a : ℕ → ℕ) (A : Finset ℕ) (hcommon : ∀ d : ℕ, (∀ i : Fin 9, d ∣ a i.val) → d ∣ (1 : ℕ))
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep1 : a 1 < a 2)
    (h1 : a 1 + a 2 = a 3)
    (h5 : 3 * a 1 = 2 * a 2)
    (hb5 : a 0 + a 5 = a 1 + a 3)
    (hb6 : a 1 + a 4 = a 2 + a 3)
    (hb13 : a 4 + a 7 = a 5 + a 6)
    (hb14 : a 4 + a 8 = a 5 + a 7)
    (hb15 : a 1 + a 8 = a 4 + a 5) :
    20 ≤ (restrictedSumset A).card := by
  exfalso
  apply oma_freiman_size9_h4_exclude_common_scale (d := a 2 - a 1) hcommon hbig
  · intro i
    fin_cases i
    · refine ⟨0, ?_⟩
      change a 0 = (a 2 - a 1) * 0
      clear hbig h1 h5 hb5 hb6 hb13 hb14 hb15
      omega
    · refine ⟨2, ?_⟩
      change a 1 = (a 2 - a 1) * 2
      clear hzero hbig h1 hb5 hb6 hb13 hb14 hb15
      omega
    · refine ⟨3, ?_⟩
      change a 2 = (a 2 - a 1) * 3
      clear hzero hbig h1 hb5 hb6 hb13 hb14 hb15
      omega
    · refine ⟨5, ?_⟩
      change a 3 = (a 2 - a 1) * 5
      clear hzero hbig hb5 hb6 hb13 hb14 hb15
      omega
    · refine ⟨6, ?_⟩
      change a 4 = (a 2 - a 1) * 6
      clear hzero hbig hb5 hb13 hb14 hb15
      omega
    · refine ⟨7, ?_⟩
      change a 5 = (a 2 - a 1) * 7
      clear hbig hb6 hb13 hb14 hb15
      omega
    · refine ⟨9, ?_⟩
      change a 6 = (a 2 - a 1) * 9
      clear hbig
      omega
    · refine ⟨10, ?_⟩
      change a 7 = (a 2 - a 1) * 10
      clear hzero hbig hb5 hb13
      omega
    · refine ⟨11, ?_⟩
      change a 8 = (a 2 - a 1) * 11
      clear hbig hb13 hb14
      omega
  · change a 8 ≤ 15 * (a 2 - a 1)
    clear hb13 hb14
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_14 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep5 : a 5 < a 6)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 = a 3)
    (h3 : a 1 + a 4 ≠ a 5)
    (h5 : 3 * a 1 = 2 * a 2)
    (hb5 : a 0 + a 5 = a 1 + a 3)
    (hb6 : a 1 + a 4 = a 2 + a 3)
    (hb7 : a 5 + a 8 ≠ a 6 + a 7)
    (hb13 : a 4 + a 7 = a 5 + a 6)
    (hb14 : a 4 + a 8 = a 5 + a 7)
    (hb15 : a 1 + a 8 ≠ a 4 + a 5) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h4_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 4), (1, 5), (1, 8), (2, 5), (2, 8), (3,
    4), (3, 5), (3, 7), (3, 8), (4, 5), (4, 8), (5, 8), (6, 7), (6, 8), (7, 8)]
    [((0, 5), (1, 4)), ((0, 5), (3, 4)), ((1, 5), (3, 4)), ((1, 8), (2, 5)), ((1, 8), (3,
    4)), ((1, 8), (3, 5)), ((1, 8), (3, 7)), ((1, 8), (4, 5)), ((1, 8), (6, 7)), ((2, 5),
    (3, 4)), ((2, 8), (3, 4)), ((2, 8), (3, 5)), ((2, 8), (3, 7)), ((2, 8), (4, 5)), ((2,
    8), (6, 7)), ((3, 7), (4, 5)), ((3, 8), (4, 5)), ((3, 8), (6, 7)), ((4, 8), (6, 7)),
    ((5, 8), (6, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 5 ≠ a 1 + a 4
    clear hstep1 hstep2 hstep3 hstep5 hstep6 h1 h5 hb5 hb6 hb7 hb13 hb14 hb15
    omega
  · change a 0 + a 5 ≠ a 3 + a 4
    clear hzero hstep5 hstep6 h1 h3 h5 hb6 hb7 hb13 hb14 hb15
    omega
  · change a 1 + a 5 ≠ a 3 + a 4
    clear hstep1 hstep5 hstep6 h3 hb6 hb7 hb13 hb14 hb15
    omega
  · change a 1 + a 8 ≠ a 2 + a 5
    clear hstep1 hstep2 hstep3 h1 h3 hb7 hb13 hb15
    omega
  · change a 1 + a 8 ≠ a 3 + a 4
    clear hstep1 hstep2 hstep3 hstep6 h3 hb7 hb15
    omega
  · change a 1 + a 8 ≠ a 3 + a 5
    clear hstep1 hstep2 hstep3 hstep5 hstep6 h3 hb15
    omega
  · change a 1 + a 8 ≠ a 3 + a 7
    clear hstep1 hstep5 hstep6 h3 hb6 hb7 hb13 hb15
    omega
  · change a 1 + a 8 ≠ a 4 + a 5
    clear hzero hstep1 hstep2 hstep3 hstep5 hstep6 h1 h3 h5 hb5 hb6 hb7 hb13 hb14
    omega
  · change a 1 + a 8 ≠ a 6 + a 7
    clear hzero hstep6 h1 h3 h5 hb5 hb6 hb7 hb13 hb15
    omega
  · change a 2 + a 5 ≠ a 3 + a 4
    clear hstep1 hstep2 hstep5 hstep6 h3 h5 hb6 hb7 hb13 hb14 hb15
    omega
  · change a 2 + a 8 ≠ a 3 + a 4
    clear hstep1 hstep2 hstep3 h3 hb7 hb13 hb15
    omega
  · change a 2 + a 8 ≠ a 3 + a 5
    clear hstep1 hstep2 hstep3 hstep6 h3 hb7 hb15
    omega
  · change a 2 + a 8 ≠ a 3 + a 7
    clear hstep1 hstep2 hstep5 hstep6 h3 h5 hb6 hb7 hb13 hb15
    omega
  · change a 2 + a 8 ≠ a 4 + a 5
    clear hstep1 hstep2 hstep3 hstep5 hstep6 h3 hb15
    omega
  · change a 2 + a 8 ≠ a 6 + a 7
    clear hzero hstep1 hstep6 h1 h3 h5 hb5 hb6 hb7 hb13 hb15
    omega
  · change a 3 + a 7 ≠ a 4 + a 5
    clear hstep1 hstep2 hstep3 hstep6 h1 h3 hb7 hb14 hb15
    omega
  · change a 3 + a 8 ≠ a 4 + a 5
    clear hstep1 hstep2 hstep3 h1 h3 hb7 hb13 hb15
    omega
  · change a 3 + a 8 ≠ a 6 + a 7
    clear hzero hstep1 hstep2 hstep6 h1 h3 h5 hb5 hb6 hb7 hb13 hb15
    omega
  · change a 4 + a 8 ≠ a 6 + a 7
    clear hzero hstep1 hstep2 hstep3 hstep6 h1 h3 h5 hb5 hb6 hb7 hb13 hb15
    omega
  · change a 5 + a 8 ≠ a 6 + a 7
    clear hzero hstep1 hstep2 hstep3 hstep5 hstep6 h1 h3 h5 hb5 hb6 hb13 hb14 hb15
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_15 (a : ℕ → ℕ) (A : Finset ℕ) (hcommon : ∀ d : ℕ, (∀ i : Fin 9, d ∣ a i.val) → d ∣ (1 : ℕ))
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep1 : a 1 < a 2)
    (h1 : a 1 + a 2 = a 3)
    (h5 : 3 * a 1 = 2 * a 2)
    (hb5 : a 0 + a 5 = a 1 + a 3)
    (hb6 : a 1 + a 4 = a 2 + a 3)
    (hb13 : a 4 + a 7 = a 5 + a 6)
    (hb16 : a 4 + a 8 = a 6 + a 7)
    (hb17 : a 3 + a 8 = a 5 + a 7) :
    20 ≤ (restrictedSumset A).card := by
  exfalso
  apply oma_freiman_size9_h4_exclude_common_scale (d := a 2 - a 1) hcommon hbig
  · intro i
    fin_cases i
    · refine ⟨0, ?_⟩
      change a 0 = (a 2 - a 1) * 0
      clear hbig h1 h5 hb5 hb6 hb13 hb16 hb17
      omega
    · refine ⟨2, ?_⟩
      change a 1 = (a 2 - a 1) * 2
      clear hzero hbig h1 hb5 hb6 hb13 hb16 hb17
      omega
    · refine ⟨3, ?_⟩
      change a 2 = (a 2 - a 1) * 3
      clear hzero hbig h1 hb5 hb6 hb13 hb16 hb17
      omega
    · refine ⟨5, ?_⟩
      change a 3 = (a 2 - a 1) * 5
      clear hzero hbig hb5 hb6 hb13 hb16 hb17
      omega
    · refine ⟨6, ?_⟩
      change a 4 = (a 2 - a 1) * 6
      clear hzero hbig hb5 hb13 hb16 hb17
      omega
    · refine ⟨7, ?_⟩
      change a 5 = (a 2 - a 1) * 7
      clear hbig hb6 hb13 hb16 hb17
      omega
    · refine ⟨8, ?_⟩
      change a 6 = (a 2 - a 1) * 8
      clear hbig hb13
      omega
    · refine ⟨9, ?_⟩
      change a 7 = (a 2 - a 1) * 9
      clear hbig hb6
      omega
    · refine ⟨11, ?_⟩
      change a 8 = (a 2 - a 1) * 11
      clear hbig hb6
      omega
  · change a 8 ≤ 15 * (a 2 - a 1)
    clear hb6
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_16 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep5 : a 5 < a 6)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 = a 3)
    (h3 : a 1 + a 4 ≠ a 5)
    (h5 : 3 * a 1 = 2 * a 2)
    (hb5 : a 0 + a 5 = a 1 + a 3)
    (hb6 : a 1 + a 4 = a 2 + a 3)
    (hb13 : a 4 + a 7 = a 5 + a 6)
    (hb14 : a 4 + a 8 ≠ a 5 + a 7)
    (hb16 : a 4 + a 8 = a 6 + a 7)
    (hb17 : a 3 + a 8 ≠ a 5 + a 7) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h4_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 4), (1, 5), (2, 5), (3, 4), (3, 5), (3,
    6), (3, 7), (3, 8), (4, 5), (4, 7), (4, 8), (5, 7), (5, 8), (6, 8), (7, 8)]
    [((0, 5), (1, 4)), ((0, 5), (3, 4)), ((1, 5), (3, 4)), ((2, 5), (3, 4)), ((3, 6), (4,
    5)), ((3, 7), (4, 5)), ((3, 8), (4, 5)), ((3, 8), (4, 7)), ((3, 8), (5, 7)), ((4, 8),
    (5, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 5 ≠ a 1 + a 4
    clear hstep1 hstep2 hstep3 hstep5 hstep6 h1 h5 hb5 hb6 hb13 hb14 hb16 hb17
    omega
  · change a 0 + a 5 ≠ a 3 + a 4
    clear hzero hstep5 hstep6 h1 h3 h5 hb6 hb13 hb14 hb16 hb17
    omega
  · change a 1 + a 5 ≠ a 3 + a 4
    clear hstep1 hstep5 hstep6 h3 hb6 hb13 hb14 hb16 hb17
    omega
  · change a 2 + a 5 ≠ a 3 + a 4
    clear hstep1 hstep2 hstep5 hstep6 h3 h5 hb6 hb13 hb14 hb16 hb17
    omega
  · change a 3 + a 6 ≠ a 4 + a 5
    clear hzero hstep1 hstep2 hstep3 hstep5 hstep6 h1 h3 h5 hb5 hb6 hb13 hb14
    omega
  · change a 3 + a 7 ≠ a 4 + a 5
    clear hstep1 hstep2 hstep3 hstep6 h1 h3 hb14 hb16 hb17
    omega
  · change a 3 + a 8 ≠ a 4 + a 5
    clear hstep1 hstep2 hstep3 h1 h3 hb13 hb14 hb17
    omega
  · change a 3 + a 8 ≠ a 4 + a 7
    clear hstep1 hstep2 hstep3 hstep6 h1 h3 hb13 hb14 hb17
    omega
  · change a 3 + a 8 ≠ a 5 + a 7
    clear hzero hstep1 hstep2 hstep3 hstep5 hstep6 h1 h3 h5 hb5 hb6 hb13 hb14 hb16
    omega
  · change a 4 + a 8 ≠ a 5 + a 7
    clear hzero hstep1 hstep2 hstep3 hstep5 hstep6 h1 h3 h5 hb5 hb6 hb13 hb16 hb17
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_17 (a : ℕ → ℕ) (A : Finset ℕ) (hcommon : ∀ d : ℕ, (∀ i : Fin 9, d ∣ a i.val) → d ∣ (1 : ℕ))
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep1 : a 1 < a 2)
    (h1 : a 1 + a 2 = a 3)
    (h5 : 3 * a 1 = 2 * a 2)
    (hb5 : a 0 + a 5 = a 1 + a 3)
    (hb6 : a 1 + a 4 = a 2 + a 3)
    (hb13 : a 4 + a 7 = a 5 + a 6)
    (hb18 : a 3 + a 6 = a 4 + a 5)
    (hb19 : a 3 + a 8 = a 6 + a 7) :
    20 ≤ (restrictedSumset A).card := by
  exfalso
  apply oma_freiman_size9_h4_exclude_common_scale (d := a 2 - a 1) hcommon hbig
  · intro i
    fin_cases i
    · refine ⟨0, ?_⟩
      change a 0 = (a 2 - a 1) * 0
      clear hbig h1 h5 hb5 hb6 hb13 hb18 hb19
      omega
    · refine ⟨2, ?_⟩
      change a 1 = (a 2 - a 1) * 2
      clear hzero hbig h1 hb5 hb6 hb13 hb18 hb19
      omega
    · refine ⟨3, ?_⟩
      change a 2 = (a 2 - a 1) * 3
      clear hzero hbig h1 hb5 hb6 hb13 hb18 hb19
      omega
    · refine ⟨5, ?_⟩
      change a 3 = (a 2 - a 1) * 5
      clear hzero hbig hb5 hb6 hb13 hb18 hb19
      omega
    · refine ⟨6, ?_⟩
      change a 4 = (a 2 - a 1) * 6
      clear hzero hbig hb5 hb13 hb18 hb19
      omega
    · refine ⟨7, ?_⟩
      change a 5 = (a 2 - a 1) * 7
      clear hbig hb6 hb13 hb18 hb19
      omega
    · refine ⟨8, ?_⟩
      change a 6 = (a 2 - a 1) * 8
      clear hbig hb13 hb19
      omega
    · refine ⟨9, ?_⟩
      change a 7 = (a 2 - a 1) * 9
      clear hbig hb6 hb19
      omega
    · refine ⟨12, ?_⟩
      change a 8 = (a 2 - a 1) * 12
      clear hbig
      omega
  · change a 8 ≤ 15 * (a 2 - a 1)
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_18 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (h1 : a 1 + a 2 = a 3)
    (h4 : a 1 + a 6 ≠ a 7)
    (h5 : 3 * a 1 = 2 * a 2)
    (hb5 : a 0 + a 5 = a 1 + a 3)
    (hb7 : a 5 + a 8 ≠ a 6 + a 7)
    (hb13 : a 4 + a 7 = a 5 + a 6)
    (hb14 : a 4 + a 8 ≠ a 5 + a 7)
    (hb16 : a 4 + a 8 ≠ a 6 + a 7)
    (hb18 : a 3 + a 6 = a 4 + a 5)
    (hb19 : a 3 + a 8 ≠ a 6 + a 7) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h4_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (1, 6), (1, 7), (2, 7), (3,
    6), (3, 7), (3, 8), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    [((0, 7), (1, 6)), ((0, 7), (3, 6)), ((1, 7), (3, 6)), ((2, 7), (3, 6)), ((3, 8), (4,
    7)), ((3, 8), (5, 7)), ((3, 8), (6, 7)), ((4, 8), (5, 7)), ((4, 8), (6, 7)), ((5, 8),
    (6, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 7 ≠ a 1 + a 6
    clear hstep1 hstep2 hstep3 h1 h5 hb5 hb7 hb13 hb14 hb16 hb18 hb19
    omega
  · change a 0 + a 7 ≠ a 3 + a 6
    clear hzero h1 h4 h5 hb7 hb14 hb16 hb18 hb19
    omega
  · change a 1 + a 7 ≠ a 3 + a 6
    clear hstep1 h4 hb7 hb14 hb16 hb18 hb19
    omega
  · change a 2 + a 7 ≠ a 3 + a 6
    clear hstep1 hstep2 h4 h5 hb7 hb14 hb16 hb18 hb19
    omega
  · change a 3 + a 8 ≠ a 4 + a 7
    clear hzero hstep1 hstep2 hstep3 h1 h4 h5 hb5 hb13 hb14 hb16 hb19
    omega
  · change a 3 + a 8 ≠ a 5 + a 7
    clear hzero hstep1 hstep2 hstep3 h1 h4 h5 hb5 hb7 hb13 hb14 hb19
    omega
  · change a 3 + a 8 ≠ a 6 + a 7
    clear hzero hstep1 hstep2 hstep3 h1 h4 h5 hb5 hb7 hb13 hb14 hb16 hb18
    omega
  · change a 4 + a 8 ≠ a 5 + a 7
    clear hzero hstep1 hstep2 hstep3 h1 h4 h5 hb5 hb7 hb13 hb16 hb18 hb19
    omega
  · change a 4 + a 8 ≠ a 6 + a 7
    clear hzero hstep1 hstep2 hstep3 h1 h4 h5 hb5 hb7 hb13 hb14 hb18 hb19
    omega
  · change a 5 + a 8 ≠ a 6 + a 7
    clear hzero hstep1 hstep2 hstep3 h1 h4 h5 hb5 hb13 hb14 hb16 hb18 hb19
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_19 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep5 : a 5 < a 6)
    (h1 : a 1 + a 2 = a 3)
    (h3 : a 1 + a 4 ≠ a 5)
    (h5 : 3 * a 1 = 2 * a 2)
    (hb5 : a 0 + a 5 = a 1 + a 3)
    (hb6 : a 1 + a 4 = a 2 + a 3)
    (hb7 : a 5 + a 8 ≠ a 6 + a 7)
    (hb13 : a 4 + a 7 = a 5 + a 6)
    (hb14 : a 4 + a 8 ≠ a 5 + a 7)
    (hb16 : a 4 + a 8 ≠ a 6 + a 7)
    (hb18 : a 3 + a 6 ≠ a 4 + a 5) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h4_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 4), (1, 5), (2, 5), (3, 4), (3, 5), (3,
    6), (3, 7), (4, 5), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    [((0, 5), (1, 4)), ((0, 5), (3, 4)), ((1, 5), (3, 4)), ((2, 5), (3, 4)), ((3, 6), (4,
    5)), ((3, 7), (4, 5)), ((4, 8), (5, 7)), ((4, 8), (6, 7)), ((5, 8), (6, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 5 ≠ a 1 + a 4
    clear hstep1 hstep2 hstep3 hstep5 h1 h5 hb5 hb6 hb7 hb13 hb14 hb16 hb18
    omega
  · change a 0 + a 5 ≠ a 3 + a 4
    clear hzero hstep5 h1 h3 h5 hb6 hb7 hb13 hb14 hb16 hb18
    omega
  · change a 1 + a 5 ≠ a 3 + a 4
    clear hstep1 hstep5 h3 hb6 hb7 hb13 hb14 hb16 hb18
    omega
  · change a 2 + a 5 ≠ a 3 + a 4
    clear hstep1 hstep2 hstep5 h3 h5 hb6 hb7 hb13 hb14 hb16 hb18
    omega
  · change a 3 + a 6 ≠ a 4 + a 5
    clear hzero hstep1 hstep2 hstep3 hstep5 h1 h3 h5 hb5 hb6 hb7 hb13 hb14 hb16
    omega
  · change a 3 + a 7 ≠ a 4 + a 5
    clear hstep1 hstep2 hstep3 h1 h3 hb7 hb14 hb16 hb18
    omega
  · change a 4 + a 8 ≠ a 5 + a 7
    clear hzero hstep1 hstep2 hstep3 hstep5 h1 h3 h5 hb5 hb6 hb7 hb13 hb16 hb18
    omega
  · change a 4 + a 8 ≠ a 6 + a 7
    clear hzero hstep1 hstep2 hstep3 hstep5 h1 h3 h5 hb5 hb6 hb7 hb13 hb14 hb18
    omega
  · change a 5 + a 8 ≠ a 6 + a 7
    clear hzero hstep1 hstep2 hstep3 hstep5 h1 h3 h5 hb5 hb6 hb13 hb14 hb16 hb18
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_20 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (h1 : a 1 + a 2 = a 3)
    (h3 : a 1 + a 4 ≠ a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (h5 : 3 * a 1 = 2 * a 2)
    (hb5 : a 0 + a 5 = a 1 + a 3)
    (hb6 : a 1 + a 4 = a 2 + a 3)
    (hb7 : a 5 + a 8 ≠ a 6 + a 7)
    (hb13 : a 4 + a 7 ≠ a 5 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h4_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 4), (1, 5), (2, 5), (3, 4), (3, 5), (3,
    6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    [((0, 5), (1, 4)), ((0, 5), (3, 4)), ((1, 5), (3, 4)), ((2, 5), (3, 4)), ((3, 7), (4,
    6)), ((3, 7), (5, 6)), ((4, 7), (5, 6)), ((5, 8), (6, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 5 ≠ a 1 + a 4
    clear hstep1 hstep2 hstep3 h1 h4 h5 hb5 hb6 hb7 hb13
    omega
  · change a 0 + a 5 ≠ a 3 + a 4
    clear hzero h1 h3 h4 h5 hb6 hb7 hb13
    omega
  · change a 1 + a 5 ≠ a 3 + a 4
    clear hstep1 h3 h4 hb6 hb7 hb13
    omega
  · change a 2 + a 5 ≠ a 3 + a 4
    clear hstep1 hstep2 h3 h4 h5 hb6 hb7 hb13
    omega
  · change a 3 + a 7 ≠ a 4 + a 6
    clear hstep1 hstep2 hstep3 h1 h3 h4 hb7
    omega
  · change a 3 + a 7 ≠ a 5 + a 6
    clear hstep1 hstep2 hstep3 h1 h3 h5 hb6 hb7 hb13
    omega
  · change a 4 + a 7 ≠ a 5 + a 6
    clear hzero hstep1 hstep2 hstep3 h1 h3 h4 h5 hb5 hb6 hb7
    omega
  · change a 5 + a 8 ≠ a 6 + a 7
    clear hzero hstep1 hstep2 hstep3 h1 h3 h4 h5 hb5 hb6 hb13
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_21 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (h1 : a 1 + a 2 = a 3)
    (h3 : a 1 + a 4 ≠ a 5)
    (h5 : 3 * a 1 = 2 * a 2)
    (hb5 : a 0 + a 5 = a 1 + a 3)
    (hb6 : a 1 + a 4 ≠ a 2 + a 3)
    (hb20 : a 4 + a 8 = a 5 + a 7) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h4_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (2,
    6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 7), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (2, 3)), ((0, 5), (1, 4)), ((0, 5), (2, 3)), ((0, 5), (2, 4)), ((1, 4), (2,
    3)), ((1, 5), (2, 3)), ((1, 5), (2, 4)), ((2, 8), (3, 7)), ((2, 8), (4, 7)), ((3, 8),
    (4, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 2 + a 3
    clear hzero hstep3 h1 h3 h5 hb6 hb20
    omega
  · change a 0 + a 5 ≠ a 1 + a 4
    clear hstep1 hstep3 hstep4 h1 h5 hb5 hb6 hb20
    omega
  · change a 0 + a 5 ≠ a 2 + a 3
    clear hzero hstep3 hstep4 h1 h3 h5 hb6 hb20
    omega
  · change a 0 + a 5 ≠ a 2 + a 4
    clear hzero hstep4 h1 h3 h5 hb6 hb20
    omega
  · change a 1 + a 4 ≠ a 2 + a 3
    clear hzero hstep1 hstep3 hstep4 h1 h3 h5 hb5 hb20
    omega
  · change a 1 + a 5 ≠ a 2 + a 3
    clear hstep1 h1 h3 hb6 hb20
    omega
  · change a 1 + a 5 ≠ a 2 + a 4
    clear hstep1 hstep3 hstep4 h1 h3 hb20
    omega
  · change a 2 + a 8 ≠ a 3 + a 7
    clear hstep1 hstep4 h3 h5 hb6
    omega
  · change a 2 + a 8 ≠ a 4 + a 7
    clear hstep1 hstep4 h3 h5 hb6
    omega
  · change a 3 + a 8 ≠ a 4 + a 7
    clear hstep1 hstep3 hstep4 h1 h3
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_22 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (h1 : a 1 + a 2 = a 3)
    (h3 : a 1 + a 4 ≠ a 5)
    (h5 : 3 * a 1 = 2 * a 2)
    (hb5 : a 0 + a 5 = a 1 + a 3)
    (hb6 : a 1 + a 4 ≠ a 2 + a 3)
    (hb20 : a 4 + a 8 ≠ a 5 + a 7) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h4_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (3,
    4), (3, 5), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (2, 3)), ((0, 5), (1, 4)), ((0, 5), (2, 3)), ((0, 5), (2, 4)), ((0, 5), (3,
    4)), ((1, 4), (2, 3)), ((1, 5), (2, 3)), ((1, 5), (2, 4)), ((1, 5), (3, 4)), ((2, 5),
    (3, 4)), ((4, 8), (5, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 2 + a 3
    clear hzero hstep2 hstep3 h1 h3 h5 hb6 hb20
    omega
  · change a 0 + a 5 ≠ a 1 + a 4
    clear hstep1 hstep2 hstep3 hstep4 h1 h5 hb5 hb6 hb20
    omega
  · change a 0 + a 5 ≠ a 2 + a 3
    clear hzero hstep2 hstep3 hstep4 h1 h3 h5 hb6 hb20
    omega
  · change a 0 + a 5 ≠ a 2 + a 4
    clear hzero hstep2 hstep4 h1 h3 h5 hb6 hb20
    omega
  · change a 0 + a 5 ≠ a 3 + a 4
    clear hzero hstep4 h1 h3 h5 hb6 hb20
    omega
  · change a 1 + a 4 ≠ a 2 + a 3
    clear hzero hstep1 hstep2 hstep3 hstep4 h1 h3 h5 hb5 hb20
    omega
  · change a 1 + a 5 ≠ a 2 + a 3
    clear hstep1 hstep2 h1 h3 hb6 hb20
    omega
  · change a 1 + a 5 ≠ a 2 + a 4
    clear hstep1 hstep2 hstep3 hstep4 h1 h3 hb20
    omega
  · change a 1 + a 5 ≠ a 3 + a 4
    clear hstep1 hstep4 h3 hb6 hb20
    omega
  · change a 2 + a 5 ≠ a 3 + a 4
    clear hstep1 hstep2 hstep4 h3 h5 hb6 hb20
    omega
  · change a 4 + a 8 ≠ a 5 + a 7
    clear hzero hstep1 hstep2 hstep3 hstep4 h1 h3 h5 hb5 hb6
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_23 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep1 : a 1 < a 2)
    (hstep3 : a 3 < a 4)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 = a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h5 : 3 * a 1 = 2 * a 2)
    (hb5 : a 0 + a 5 ≠ a 1 + a 3)
    (hb21 : a 3 + a 8 = a 4 + a 7)
    (hb22 : a 4 + a 8 = a 5 + a 7)
    (hb23 : a 5 + a 8 = a 6 + a 7)
    (hb24 : a 2 + a 8 = a 3 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h4_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 7), (1, 3), (1, 4), (1, 7), (2, 5), (2,
    6), (2, 7), (2, 8), (3, 4), (3, 8), (4, 6), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 5), (1, 3)), ((0, 5), (1, 4)), ((0, 5), (3, 4)), ((0, 7), (1,
    3)), ((0, 7), (1, 4)), ((0, 7), (2, 5)), ((0, 7), (2, 6)), ((0, 7), (3, 4)), ((0, 7),
    (4, 6)), ((1, 7), (2, 5)), ((1, 7), (2, 6)), ((1, 7), (3, 4)), ((1, 7), (4, 6)), ((2,
    5), (3, 4)), ((2, 6), (3, 4)), ((2, 7), (3, 4)), ((2, 7), (4, 6)), ((2, 8), (3, 4)),
    ((2, 8), (4, 6)), ((3, 8), (4, 6))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear hstep0 hstep1 hstep3 hstep6 h1 h3 h5 hb5 hb21 hb22 hb23 hb24
    omega
  · change a 0 + a 5 ≠ a 1 + a 3
    clear hzero hstep0 hstep1 hstep3 hstep6 h1 h2 h3 h5 hb21 hb22 hb23 hb24
    omega
  · change a 0 + a 5 ≠ a 1 + a 4
    clear hstep0 hstep1 hstep3 hstep6 h1 h2 h5 hb5 hb21 hb22 hb23 hb24
    omega
  · change a 0 + a 5 ≠ a 3 + a 4
    clear hzero hstep3 h1 h2 h3 h5 hb5 hb21 hb23
    omega
  · change a 0 + a 7 ≠ a 1 + a 3
    clear hstep0 hstep1 hstep6 h2 h3 h5 hb5
    omega
  · change a 0 + a 7 ≠ a 1 + a 4
    clear hstep0 hstep1 hstep6 h2 h3 h5 hb5
    omega
  · change a 0 + a 7 ≠ a 2 + a 5
    clear hstep1 hstep3 hstep6 h2 h3 hb5 hb21 hb22
    omega
  · change a 0 + a 7 ≠ a 2 + a 6
    clear hstep1 hstep6 h2 h3 hb5 hb22 hb23
    omega
  · change a 0 + a 7 ≠ a 3 + a 4
    clear hstep0 hstep3 h2 h3 h5 hb5 hb21
    omega
  · change a 0 + a 7 ≠ a 4 + a 6
    clear hzero hstep6 h1 h2 h3 h5 hb5 hb22 hb23
    omega
  · change a 1 + a 7 ≠ a 2 + a 5
    clear hstep1 hstep3 hstep6 h2 h3 hb5 hb21 hb22
    omega
  · change a 1 + a 7 ≠ a 2 + a 6
    clear hstep0 hstep1 hstep3 hstep6 h2 h3 hb23
    omega
  · change a 1 + a 7 ≠ a 3 + a 4
    clear hstep0 hstep1 hstep3 hstep6 h1 h2 h3
    omega
  · change a 1 + a 7 ≠ a 4 + a 6
    clear hzero hstep0 hstep6 h1 h2 h3 h5 hb5 hb22 hb23
    omega
  · change a 2 + a 5 ≠ a 3 + a 4
    clear hzero hstep0 hstep1 hstep3 h1 h2 h3 h5 hb5 hb21 hb23
    omega
  · change a 2 + a 6 ≠ a 3 + a 4
    clear hstep0 hstep1 hstep3 hstep6 h2 h3 h5 hb22 hb24
    omega
  · change a 2 + a 7 ≠ a 3 + a 4
    clear hzero hstep0 hstep1 hstep6 h1 h2 h3 h5 hb5
    omega
  · change a 2 + a 7 ≠ a 4 + a 6
    clear hzero hstep0 hstep1 hstep6 h1 h2 h3 h5 hb5 hb22 hb23
    omega
  · change a 2 + a 8 ≠ a 3 + a 4
    clear hzero hstep0 hstep1 hstep6 h1 h2 h3 h5 hb5
    omega
  · change a 2 + a 8 ≠ a 4 + a 6
    clear hzero hstep0 hstep1 hstep6 h1 h2 h3 h5 hb5 hb21 hb22 hb23
    omega
  · change a 3 + a 8 ≠ a 4 + a 6
    clear hzero hstep0 hstep1 hstep3 h1 h2 h3 h5 hb5 hb22 hb23 hb24
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_24 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (h1 : a 1 + a 2 = a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (h5 : 3 * a 1 = 2 * a 2)
    (hb5 : a 0 + a 5 ≠ a 1 + a 3)
    (hb21 : a 3 + a 8 = a 4 + a 7)
    (hb22 : a 4 + a 8 = a 5 + a 7)
    (hb23 : a 5 + a 8 = a 6 + a 7)
    (hb24 : a 2 + a 8 ≠ a 3 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h4_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (1, 6), (2, 5), (2,
    6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 5), (1, 3)), ((0, 5), (1, 4)), ((1, 6), (2, 5)), ((2, 7), (3,
    6)), ((2, 8), (3, 6)), ((2, 8), (3, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear h1 h3 h4 h5 hb5 hb21 hb22 hb23 hb24
    omega
  · change a 0 + a 5 ≠ a 1 + a 3
    clear hzero h1 h2 h3 h4 h5 hb21 hb22 hb23 hb24
    omega
  · change a 0 + a 5 ≠ a 1 + a 4
    clear h1 h2 h4 h5 hb5 hb21 hb22 hb23 hb24
    omega
  · change a 1 + a 6 ≠ a 2 + a 5
    clear h1 h2 h3 h4 hb24
    omega
  · change a 2 + a 7 ≠ a 3 + a 6
    clear hzero h2 h3 h5 hb5 hb21 hb22 hb23 hb24
    omega
  · change a 2 + a 8 ≠ a 3 + a 6
    clear hzero h1 h2 h3 h4 h5 hb5 hb21 hb22 hb23
    omega
  · change a 2 + a 8 ≠ a 3 + a 7
    clear hzero h3 h4 h5 hb5 hb22 hb23 hb24
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_25 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep5 : a 5 < a 6)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 = a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (hb5 : a 0 + a 5 ≠ a 1 + a 3)
    (hb21 : a 3 + a 8 = a 4 + a 7)
    (hb22 : a 4 + a 8 = a 5 + a 7)
    (hb23 : a 5 + a 8 ≠ a 6 + a 7)
    (hb25 : a 0 + a 5 = a 2 + a 4) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h4_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 8), (1, 3), (1, 4), (1, 5), (1, 8), (2,
    5), (2, 6), (2, 8), (3, 6), (3, 8), (4, 8), (5, 8), (6, 7), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 5), (1, 3)), ((0, 5), (1, 4)), ((0, 8), (1, 3)), ((0, 8), (1,
    4)), ((0, 8), (1, 5)), ((0, 8), (2, 5)), ((0, 8), (2, 6)), ((0, 8), (3, 6)), ((0, 8),
    (6, 7)), ((1, 8), (2, 5)), ((1, 8), (2, 6)), ((1, 8), (3, 6)), ((1, 8), (6, 7)), ((2,
    8), (3, 6)), ((2, 8), (6, 7)), ((3, 8), (6, 7)), ((4, 8), (6, 7)), ((5, 8), (6, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear hstep0 hstep1 hstep2 hstep5 hstep6 h1 h3 h4 hb5 hb21 hb22 hb23 hb25
    omega
  · change a 0 + a 5 ≠ a 1 + a 3
    clear hzero hstep0 hstep1 hstep2 hstep5 hstep6 h1 h2 h3 h4 hb21 hb22 hb23 hb25
    omega
  · change a 0 + a 5 ≠ a 1 + a 4
    clear hstep0 hstep1 hstep2 hstep5 hstep6 h1 h2 h4 hb5 hb21 hb22 hb23 hb25
    omega
  · change a 0 + a 8 ≠ a 1 + a 3
    clear hzero hstep2 h1 h2 h3 h4 hb5 hb23
    omega
  · change a 0 + a 8 ≠ a 1 + a 4
    clear hzero hstep2 h1 h2 h3 h4 hb5 hb21 hb23
    omega
  · change a 0 + a 8 ≠ a 1 + a 5
    clear hzero hstep0 hstep2 h1 h2 h3 h4 hb5 hb21 hb23
    omega
  · change a 0 + a 8 ≠ a 2 + a 5
    clear hzero hstep0 hstep1 hstep2 h1 h2 h3 h4 hb5 hb21 hb23
    omega
  · change a 0 + a 8 ≠ a 2 + a 6
    clear hzero hstep0 hstep1 hstep2 hstep5 h1 h2 h3 h4 hb5 hb21 hb23
    omega
  · change a 0 + a 8 ≠ a 3 + a 6
    clear hzero hstep0 hstep1 hstep2 hstep5 hstep6 h2 h3 hb5 hb21 hb23
    omega
  · change a 0 + a 8 ≠ a 6 + a 7
    clear hzero hstep6 h1 h2 h3 h4 hb5 hb22 hb23
    omega
  · change a 1 + a 8 ≠ a 2 + a 5
    clear hzero hstep1 hstep2 h1 h2 h3 h4 hb5 hb21 hb23
    omega
  · change a 1 + a 8 ≠ a 2 + a 6
    clear hzero hstep1 hstep2 hstep5 h1 h2 h3 h4 hb5 hb21 hb23
    omega
  · change a 1 + a 8 ≠ a 3 + a 6
    clear hstep0 hstep1 hstep2 hstep5 h2 h3 h4 hb5 hb21 hb23
    omega
  · change a 1 + a 8 ≠ a 6 + a 7
    clear hzero hstep6 h1 h2 h3 h4 hb5 hb22 hb23
    omega
  · change a 2 + a 8 ≠ a 3 + a 6
    clear hstep0 hstep2 hstep5 h2 h3 h4 hb5 hb21 hb23
    omega
  · change a 2 + a 8 ≠ a 6 + a 7
    clear hzero hstep6 h1 h2 h3 h4 hb5 hb22 hb23
    omega
  · change a 3 + a 8 ≠ a 6 + a 7
    clear hzero hstep2 hstep6 h1 h2 h3 h4 hb5 hb22 hb23
    omega
  · change a 4 + a 8 ≠ a 6 + a 7
    clear hzero hstep0 hstep1 hstep2 hstep6 h1 h2 h3 h4 hb5 hb21 hb23 hb25
    omega
  · change a 5 + a 8 ≠ a 6 + a 7
    clear hzero hstep0 hstep1 hstep2 hstep5 hstep6 h1 h2 h3 h4 hb5 hb21 hb22 hb25
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_26 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep2 : a 2 < a 3)
    (hstep4 : a 4 < a 5)
    (hstep5 : a 5 < a 6)
    (h1 : a 1 + a 2 = a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h5 : 3 * a 1 = 2 * a 2)
    (hb5 : a 0 + a 5 ≠ a 1 + a 3)
    (hb21 : a 3 + a 8 = a 4 + a 7)
    (hb22 : a 4 + a 8 = a 5 + a 7)
    (hb23 : a 5 + a 8 ≠ a 6 + a 7)
    (hb25 : a 0 + a 5 ≠ a 2 + a 4) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h4_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 4), (2, 5), (2,
    6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (5, 8), (6, 7), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 5), (1, 3)), ((0, 5), (1, 4)), ((0, 5), (2, 4)), ((1, 5), (2,
    4)), ((2, 8), (3, 7)), ((2, 8), (6, 7)), ((3, 8), (6, 7)), ((4, 8), (6, 7)), ((5, 8),
    (6, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear hstep2 hstep4 hstep5 h1 h3 h5 hb5 hb21 hb22 hb23 hb25
    omega
  · change a 0 + a 5 ≠ a 1 + a 3
    clear hzero hstep2 hstep4 hstep5 h1 h2 h3 h5 hb21 hb22 hb23 hb25
    omega
  · change a 0 + a 5 ≠ a 1 + a 4
    clear hstep2 hstep4 hstep5 h1 h2 h5 hb5 hb21 hb22 hb23 hb25
    omega
  · change a 0 + a 5 ≠ a 2 + a 4
    clear hzero hstep2 hstep4 hstep5 h1 h2 h3 h5 hb5 hb21 hb22 hb23
    omega
  · change a 1 + a 5 ≠ a 2 + a 4
    clear hstep2 hstep4 hstep5 h1 h2 h3 hb23 hb25
    omega
  · change a 2 + a 8 ≠ a 3 + a 7
    clear hzero hstep2 hstep4 hstep5 h3 h5 hb5 hb22 hb23 hb25
    omega
  · change a 2 + a 8 ≠ a 6 + a 7
    clear hzero h1 h2 h3 h5 hb5 hb22 hb23 hb25
    omega
  · change a 3 + a 8 ≠ a 6 + a 7
    clear hzero hstep2 h1 h2 h3 h5 hb5 hb22 hb23 hb25
    omega
  · change a 4 + a 8 ≠ a 6 + a 7
    clear hzero hstep2 hstep4 h1 h2 h3 h5 hb5 hb21 hb23 hb25
    omega
  · change a 5 + a 8 ≠ a 6 + a 7
    clear hzero hstep2 hstep4 hstep5 h1 h2 h3 h5 hb5 hb21 hb22 hb25
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_27 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 = a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (hb5 : a 0 + a 5 ≠ a 1 + a 3)
    (hb21 : a 3 + a 8 = a 4 + a 7)
    (hb22 : a 4 + a 8 ≠ a 5 + a 7)
    (hb26 : a 2 + a 8 = a 3 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h4_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 5), (2, 6), (2,
    7), (2, 8), (3, 8), (4, 6), (4, 8), (5, 6), (5, 7), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 5), (1, 3)), ((0, 5), (1, 4)), ((2, 7), (4, 6)), ((2, 7), (5,
    6)), ((2, 8), (4, 6)), ((2, 8), (5, 6)), ((2, 8), (5, 7)), ((3, 8), (4, 6)), ((3, 8),
    (5, 6)), ((3, 8), (5, 7)), ((4, 8), (5, 6)), ((4, 8), (5, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear hstep3 hstep4 hstep6 h1 h3 hb5 hb21 hb22 hb26
    omega
  · change a 0 + a 5 ≠ a 1 + a 3
    clear hzero hstep3 hstep4 hstep6 h1 h2 h3 hb21 hb22 hb26
    omega
  · change a 0 + a 5 ≠ a 1 + a 4
    clear hstep3 hstep4 hstep6 h1 h2 hb5 hb21 hb22 hb26
    omega
  · change a 2 + a 7 ≠ a 4 + a 6
    clear hzero hstep4 hstep6 h1 h2 h3 hb5 hb22
    omega
  · change a 2 + a 7 ≠ a 5 + a 6
    clear hzero hstep6 h1 h2 h3 hb5 hb22
    omega
  · change a 2 + a 8 ≠ a 4 + a 6
    clear hzero hstep4 hstep6 h1 h2 h3 hb5 hb21 hb22
    omega
  · change a 2 + a 8 ≠ a 5 + a 6
    clear hzero hstep6 h1 h2 h3 hb5 hb21 hb22
    omega
  · change a 2 + a 8 ≠ a 5 + a 7
    clear hzero h1 h2 h3 hb5 hb21 hb22
    omega
  · change a 3 + a 8 ≠ a 4 + a 6
    clear hzero hstep3 hstep4 h1 h2 h3 hb5 hb22 hb26
    omega
  · change a 3 + a 8 ≠ a 5 + a 6
    clear hstep3 hstep4 hstep6 h2 h3 hb21 hb22
    omega
  · change a 3 + a 8 ≠ a 5 + a 7
    clear hzero hstep3 hstep6 h1 h2 h3 hb5 hb22 hb26
    omega
  · change a 4 + a 8 ≠ a 5 + a 6
    clear hzero hstep3 hstep4 hstep6 h2 hb5 hb21 hb22
    omega
  · change a 4 + a 8 ≠ a 5 + a 7
    clear hzero hstep3 hstep4 hstep6 h1 h2 h3 hb5 hb21 hb26
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_28 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep2 : a 2 < a 3)
    (hstep4 : a 4 < a 5)
    (h1 : a 1 + a 2 = a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (hb5 : a 0 + a 5 ≠ a 1 + a 3)
    (hb21 : a 3 + a 8 = a 4 + a 7)
    (hb22 : a 4 + a 8 ≠ a 5 + a 7)
    (hb26 : a 2 + a 8 ≠ a 3 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h4_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 5), (2, 6), (2,
    7), (2, 8), (3, 6), (3, 7), (3, 8), (4, 8), (5, 7), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 5), (1, 3)), ((0, 5), (1, 4)), ((2, 7), (3, 6)), ((2, 8), (3,
    6)), ((2, 8), (3, 7)), ((2, 8), (5, 7)), ((3, 8), (5, 7)), ((4, 8), (5, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear hstep2 hstep4 h1 h3 h4 hb5 hb21 hb22 hb26
    omega
  · change a 0 + a 5 ≠ a 1 + a 3
    clear hzero hstep2 hstep4 h1 h2 h3 h4 hb21 hb22 hb26
    omega
  · change a 0 + a 5 ≠ a 1 + a 4
    clear hstep2 hstep4 h1 h2 h4 hb5 hb21 hb22 hb26
    omega
  · change a 2 + a 7 ≠ a 3 + a 6
    clear hzero hstep2 hstep4 h2 h3 hb5 hb21 hb22 hb26
    omega
  · change a 2 + a 8 ≠ a 3 + a 6
    clear hzero hstep2 hstep4 h1 h2 h3 h4 hb5 hb21 hb22
    omega
  · change a 2 + a 8 ≠ a 3 + a 7
    clear hzero hstep2 hstep4 h3 h4 hb5 hb22 hb26
    omega
  · change a 2 + a 8 ≠ a 5 + a 7
    clear hzero h1 h2 h3 h4 hb5 hb22 hb26
    omega
  · change a 3 + a 8 ≠ a 5 + a 7
    clear hzero hstep2 h1 h2 h3 h4 hb5 hb22 hb26
    omega
  · change a 4 + a 8 ≠ a 5 + a 7
    clear hzero hstep2 hstep4 h1 h2 h3 h4 hb5 hb21 hb26
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_29 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (hstep5 : a 5 < a 6)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 = a 3)
    (h3 : a 1 + a 4 ≠ a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (h5 : 3 * a 1 = 2 * a 2)
    (hb27 : a 1 + a 6 = a 2 + a 5)
    (hb28 : a 2 + a 7 = a 3 + a 5)
    (hb29 : a 0 + a 6 = a 1 + a 3) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h4_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (1, 4), (1, 6), (1, 7), (2,
    4), (2, 7), (3, 4), (3, 6), (3, 7), (4, 5), (4, 6), (5, 8), (6, 8), (7, 8)]
    [((0, 5), (1, 4)), ((0, 5), (2, 4)), ((0, 5), (3, 4)), ((0, 6), (1, 4)), ((0, 6), (2,
    4)), ((0, 6), (3, 4)), ((0, 6), (4, 5)), ((0, 7), (1, 4)), ((0, 7), (1, 6)), ((0, 7),
    (2, 4)), ((0, 7), (3, 4)), ((0, 7), (3, 6)), ((0, 7), (4, 5)), ((0, 7), (4, 6)), ((1,
    6), (2, 4)), ((1, 6), (3, 4)), ((1, 6), (4, 5)), ((1, 7), (2, 4)), ((1, 7), (3, 4)),
    ((1, 7), (3, 6)), ((1, 7), (4, 5)), ((1, 7), (4, 6)), ((2, 7), (3, 4)), ((2, 7), (3,
    6)), ((2, 7), (4, 5)), ((2, 7), (4, 6)), ((3, 6), (4, 5)), ((3, 7), (4, 5)), ((3, 7),
    (4, 6))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 5 ≠ a 1 + a 4
    clear hstep1 hstep3 hstep4 hstep5 hstep6 h1 h4 h5 hb27 hb28 hb29
    omega
  · change a 0 + a 5 ≠ a 2 + a 4
    clear hzero hstep4 hstep6 h1 h3 h4 h5 hb27 hb28
    omega
  · change a 0 + a 5 ≠ a 3 + a 4
    clear hzero hstep4 h1 h3 h4 h5 hb27
    omega
  · change a 0 + a 6 ≠ a 1 + a 4
    clear hzero hstep1 hstep4 hstep5 hstep6 h1 h3 h4 h5 hb27 hb28
    omega
  · change a 0 + a 6 ≠ a 2 + a 4
    clear hzero hstep4 hstep5 hstep6 h1 h3 h4 h5 hb27 hb28
    omega
  · change a 0 + a 6 ≠ a 3 + a 4
    clear hzero hstep4 h1 h3 h4 h5 hb27
    omega
  · change a 0 + a 6 ≠ a 4 + a 5
    clear hzero h1 h3 h4 h5 hb27
    omega
  · change a 0 + a 7 ≠ a 1 + a 4
    clear hstep1 hstep3 hstep5 hstep6 h3 h4 h5 hb27 hb29
    omega
  · change a 0 + a 7 ≠ a 1 + a 6
    clear hstep1 hstep3 hstep4 hstep5 hstep6 h1 h3 h5 hb27 hb28 hb29
    omega
  · change a 0 + a 7 ≠ a 2 + a 4
    clear hzero hstep1 hstep4 hstep5 hstep6 h3 h4
    omega
  · change a 0 + a 7 ≠ a 3 + a 4
    clear hzero hstep4 hstep6 h1 h3 h4 h5 hb27
    omega
  · change a 0 + a 7 ≠ a 3 + a 6
    clear hzero hstep6 h1 h3 h4 h5 hb27
    omega
  · change a 0 + a 7 ≠ a 4 + a 5
    clear hzero hstep6 h1 h3 h4 h5 hb27
    omega
  · change a 0 + a 7 ≠ a 4 + a 6
    clear hzero hstep6 h1 h3 h4 h5 hb27
    omega
  · change a 1 + a 6 ≠ a 2 + a 4
    clear hzero hstep1 hstep3 hstep5 hstep6 h1 h3 h4 h5 hb28 hb29
    omega
  · change a 1 + a 6 ≠ a 3 + a 4
    clear hstep1 hstep4 h3 h4 hb27
    omega
  · change a 1 + a 6 ≠ a 4 + a 5
    clear hzero hstep4 hstep5 h1 h3 h4 h5 hb27 hb29
    omega
  · change a 1 + a 7 ≠ a 2 + a 4
    clear hzero hstep1 hstep3 hstep5 h1 h3 h4 h5 hb28 hb29
    omega
  · change a 1 + a 7 ≠ a 3 + a 4
    clear hstep1 hstep4 hstep5 hstep6 h1 h3 h4
    omega
  · change a 1 + a 7 ≠ a 3 + a 6
    clear hzero hstep3 hstep4 hstep6 h1 h3 h4 h5 hb27 hb29
    omega
  · change a 1 + a 7 ≠ a 4 + a 5
    clear hzero hstep4 hstep5 hstep6 h1 h3 h4 h5 hb27 hb29
    omega
  · change a 1 + a 7 ≠ a 4 + a 6
    clear hzero hstep4 hstep6 h1 h3 h4 h5 hb27 hb29
    omega
  · change a 2 + a 7 ≠ a 3 + a 4
    clear hzero hstep1 hstep3 hstep5 hstep6 h1 h3 h4 h5 hb27 hb29
    omega
  · change a 2 + a 7 ≠ a 3 + a 6
    clear hzero hstep1 hstep3 hstep4 hstep6 h1 h3 h4 h5 hb27 hb29
    omega
  · change a 2 + a 7 ≠ a 4 + a 5
    clear hzero hstep1 hstep4 hstep5 hstep6 h1 h3 h4 h5 hb27 hb29
    omega
  · change a 2 + a 7 ≠ a 4 + a 6
    clear hzero hstep1 hstep4 hstep6 h1 h3 h4 h5 hb27 hb29
    omega
  · change a 3 + a 6 ≠ a 4 + a 5
    clear hstep1 hstep3 hstep5 hstep6 h1 h3 h4 hb28
    omega
  · change a 3 + a 7 ≠ a 4 + a 5
    clear hstep1 hstep3 hstep6 h3 h4 h5 hb27
    omega
  · change a 3 + a 7 ≠ a 4 + a 6
    clear hstep1 hstep3 hstep5 hstep6 h3 h4 h5 hb27
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_30 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (hstep5 : a 5 < a 6)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 = a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h4 : a 1 + a 6 ≠ a 7)
    (h5 : 3 * a 1 = 2 * a 2)
    (hb5 : a 0 + a 5 ≠ a 1 + a 3)
    (hb27 : a 1 + a 6 = a 2 + a 5)
    (hb28 : a 2 + a 7 = a 3 + a 5)
    (hb29 : a 0 + a 6 ≠ a 1 + a 3)
    (hb30 : a 0 + a 6 = a 1 + a 4) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h4_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (1, 3), (1, 6), (1, 7), (2,
    7), (3, 6), (3, 7), (4, 5), (4, 6), (4, 7), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 5), (1, 3)), ((0, 6), (1, 3)), ((0, 6), (4, 5)), ((0, 7), (1,
    3)), ((0, 7), (1, 6)), ((0, 7), (3, 6)), ((0, 7), (4, 5)), ((0, 7), (4, 6)), ((1, 6),
    (4, 5)), ((1, 7), (3, 6)), ((1, 7), (4, 5)), ((1, 7), (4, 6)), ((2, 7), (3, 6)), ((2,
    7), (4, 5)), ((2, 7), (4, 6)), ((3, 6), (4, 5)), ((3, 7), (4, 5)), ((3, 7), (4, 6))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear hstep1 hstep3 hstep4 hstep5 hstep6 h1 h4 h5 hb5 hb27 hb28 hb29 hb30
    omega
  · change a 0 + a 5 ≠ a 1 + a 3
    clear hzero hstep1 hstep3 hstep4 hstep5 hstep6 h1 h2 h4 h5 hb27 hb28 hb29 hb30
    omega
  · change a 0 + a 6 ≠ a 1 + a 3
    clear hzero hstep1 hstep3 hstep4 hstep5 hstep6 h1 h2 h4 h5 hb5 hb27 hb28 hb30
    omega
  · change a 0 + a 6 ≠ a 4 + a 5
    clear hzero h1 h2 h4 h5 hb5 hb27 hb29
    omega
  · change a 0 + a 7 ≠ a 1 + a 3
    clear hzero hstep1 hstep4 hstep5 h1 h2 h4 h5 hb5 hb27 hb28 hb29
    omega
  · change a 0 + a 7 ≠ a 1 + a 6
    clear hstep1 hstep3 hstep4 hstep5 hstep6 h1 h2 h5 hb5 hb27 hb28 hb29 hb30
    omega
  · change a 0 + a 7 ≠ a 3 + a 6
    clear hzero hstep3 hstep6 h1 h2 h4 h5 hb5 hb27 hb29
    omega
  · change a 0 + a 7 ≠ a 4 + a 5
    clear hzero hstep6 h1 h2 h4 h5 hb5 hb27 hb29
    omega
  · change a 0 + a 7 ≠ a 4 + a 6
    clear hzero hstep6 h1 h2 h4 h5 hb5 hb27 hb29
    omega
  · change a 1 + a 6 ≠ a 4 + a 5
    clear hzero hstep4 hstep5 h1 h2 h4 h5 hb5 hb27 hb29 hb30
    omega
  · change a 1 + a 7 ≠ a 3 + a 6
    clear hzero hstep3 hstep4 hstep6 h1 h2 h4 h5 hb5 hb27 hb29 hb30
    omega
  · change a 1 + a 7 ≠ a 4 + a 5
    clear hzero hstep4 hstep5 hstep6 h1 h2 h4 h5 hb5 hb27 hb29 hb30
    omega
  · change a 1 + a 7 ≠ a 4 + a 6
    clear hzero hstep4 hstep6 h1 h2 h4 h5 hb5 hb27 hb29 hb30
    omega
  · change a 2 + a 7 ≠ a 3 + a 6
    clear hzero hstep1 hstep3 hstep4 hstep6 h1 h2 h4 h5 hb5 hb27 hb29 hb30
    omega
  · change a 2 + a 7 ≠ a 4 + a 5
    clear hzero hstep1 hstep4 hstep5 hstep6 h1 h2 h4 h5 hb5 hb27 hb29 hb30
    omega
  · change a 2 + a 7 ≠ a 4 + a 6
    clear hzero hstep1 hstep4 hstep6 h1 h2 h4 h5 hb5 hb27 hb29 hb30
    omega
  · change a 3 + a 6 ≠ a 4 + a 5
    clear hzero hstep1 hstep3 hstep4 hstep5 hstep6 h1 h2 h4 h5 hb27 hb28 hb29
    omega
  · change a 3 + a 7 ≠ a 4 + a 5
    clear hzero hstep1 hstep3 hstep4 hstep5 hstep6 h4 h5 hb5 hb27 hb29 hb30
    omega
  · change a 3 + a 7 ≠ a 4 + a 6
    clear hzero hstep1 hstep3 hstep4 hstep5 hstep6 h2 h4 hb29
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_31 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep1 : a 1 < a 2)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (hstep5 : a 5 < a 6)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 = a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (h5 : 3 * a 1 = 2 * a 2)
    (hb27 : a 1 + a 6 = a 2 + a 5)
    (hb28 : a 2 + a 7 = a 3 + a 5)
    (hb29 : a 0 + a 6 ≠ a 1 + a 3)
    (hb30 : a 0 + a 6 ≠ a 1 + a 4) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h4_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 6), (0, 7), (1, 3), (1, 4), (1, 6), (1, 7), (2,
    4), (2, 7), (3, 7), (4, 5), (4, 7), (5, 6), (5, 7), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 6), (1, 3)), ((0, 6), (1, 4)), ((0, 6), (2, 4)), ((0, 6), (4,
    5)), ((0, 7), (1, 3)), ((0, 7), (1, 4)), ((0, 7), (1, 6)), ((0, 7), (2, 4)), ((0, 7),
    (4, 5)), ((0, 7), (5, 6)), ((1, 6), (2, 4)), ((1, 6), (4, 5)), ((1, 7), (2, 4)), ((1,
    7), (4, 5)), ((1, 7), (5, 6)), ((2, 7), (4, 5)), ((2, 7), (5, 6)), ((3, 7), (4, 5)),
    ((3, 7), (5, 6)), ((4, 7), (5, 6))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 h1 h3 h4 h5 hb27 hb28 hb29 hb30
    omega
  · change a 0 + a 6 ≠ a 1 + a 3
    clear hzero hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 h1 h2 h3 h4 h5 hb27 hb28 hb30
    omega
  · change a 0 + a 6 ≠ a 1 + a 4
    clear hzero hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 h1 h2 h3 h4 h5 hb27 hb28 hb29
    omega
  · change a 0 + a 6 ≠ a 2 + a 4
    clear hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 h1 h2 h4 h5 hb28 hb29 hb30
    omega
  · change a 0 + a 6 ≠ a 4 + a 5
    clear hzero hstep4 hstep5 h1 h2 h3 h4 h5 hb27 hb29 hb30
    omega
  · change a 0 + a 7 ≠ a 1 + a 3
    clear hstep0 hstep1 hstep5 hstep6 h2 h3 h4 h5 hb27 hb29 hb30
    omega
  · change a 0 + a 7 ≠ a 1 + a 4
    clear hstep0 hstep1 hstep3 hstep5 hstep6 h2 h3 h4 h5 hb27 hb29 hb30
    omega
  · change a 0 + a 7 ≠ a 1 + a 6
    clear hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 h1 h2 h3 h5 hb27 hb28 hb29 hb30
    omega
  · change a 0 + a 7 ≠ a 2 + a 4
    clear hzero hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 h2 h3 h4 hb29
    omega
  · change a 0 + a 7 ≠ a 4 + a 5
    clear hzero hstep4 hstep5 hstep6 h1 h2 h3 h4 h5 hb27 hb29 hb30
    omega
  · change a 0 + a 7 ≠ a 5 + a 6
    clear hzero hstep6 h1 h2 h3 h4 h5 hb27 hb29 hb30
    omega
  · change a 1 + a 6 ≠ a 2 + a 4
    clear hzero hstep0 hstep1 hstep3 hstep5 hstep6 h1 h2 h3 h4 h5 hb28 hb29 hb30
    omega
  · change a 1 + a 6 ≠ a 4 + a 5
    clear hzero hstep0 hstep4 hstep5 h1 h2 h3 h4 h5 hb27 hb29 hb30
    omega
  · change a 1 + a 7 ≠ a 2 + a 4
    clear hzero hstep0 hstep1 hstep3 hstep5 h1 h2 h3 h4 h5 hb28 hb29 hb30
    omega
  · change a 1 + a 7 ≠ a 4 + a 5
    clear hzero hstep0 hstep4 hstep5 hstep6 h1 h2 h3 h4 h5 hb27 hb29 hb30
    omega
  · change a 1 + a 7 ≠ a 5 + a 6
    clear hzero hstep0 hstep6 h1 h2 h3 h4 h5 hb27 hb29 hb30
    omega
  · change a 2 + a 7 ≠ a 4 + a 5
    clear hzero hstep0 hstep1 hstep4 hstep5 hstep6 h1 h2 h3 h4 h5 hb27 hb29 hb30
    omega
  · change a 2 + a 7 ≠ a 5 + a 6
    clear hzero hstep0 hstep1 hstep6 h1 h2 h3 h4 h5 hb27 hb29 hb30
    omega
  · change a 3 + a 7 ≠ a 4 + a 5
    clear hzero hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 h3 h4 h5 hb27 hb29 hb30
    omega
  · change a 3 + a 7 ≠ a 5 + a 6
    clear hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 h2 h3 h4 h5 hb27 hb30
    omega
  · change a 4 + a 7 ≠ a 5 + a 6
    clear hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 h2 h3 h4 h5 hb27 hb29
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_32 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (h1 : a 1 + a 2 = a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (h5 : 3 * a 1 = 2 * a 2)
    (hb5 : a 0 + a 5 ≠ a 1 + a 3)
    (hb21 : a 3 + a 8 ≠ a 4 + a 7)
    (hb27 : a 1 + a 6 = a 2 + a 5)
    (hb28 : a 2 + a 7 ≠ a 3 + a 5) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h4_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (2,
    6), (2, 7), (3, 5), (3, 7), (3, 8), (4, 7), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 5), (1, 3)), ((0, 5), (1, 4)), ((1, 6), (3, 5)), ((1, 7), (2,
    6)), ((1, 7), (3, 5)), ((2, 6), (3, 5)), ((2, 7), (3, 5)), ((3, 8), (4, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear hstep1 hstep2 h1 h3 h4 h5 hb5 hb21 hb27 hb28
    omega
  · change a 0 + a 5 ≠ a 1 + a 3
    clear hzero hstep1 hstep2 h1 h2 h3 h4 h5 hb21 hb27 hb28
    omega
  · change a 0 + a 5 ≠ a 1 + a 4
    clear hstep1 hstep2 h1 h2 h4 h5 hb5 hb21 hb27 hb28
    omega
  · change a 1 + a 6 ≠ a 3 + a 5
    clear hzero hstep1 h1 h2 h3 h4 h5 hb5 hb21 hb28
    omega
  · change a 1 + a 7 ≠ a 2 + a 6
    clear hzero hstep1 hstep2 h2 h3 h4 hb5 hb21
    omega
  · change a 1 + a 7 ≠ a 3 + a 5
    clear hzero hstep1 hstep2 h2 h3 h5 hb5 hb21 hb28
    omega
  · change a 2 + a 6 ≠ a 3 + a 5
    clear hzero hstep2 h2 h3 h4 hb5 hb21 hb28
    omega
  · change a 2 + a 7 ≠ a 3 + a 5
    clear hzero hstep1 hstep2 h1 h2 h3 h4 h5 hb5 hb21 hb27
    omega
  · change a 3 + a 8 ≠ a 4 + a 7
    clear hzero hstep1 hstep2 h1 h2 h3 h4 h5 hb5 hb27 hb28
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_33 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (h1 : a 1 + a 2 = a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (hb5 : a 0 + a 5 ≠ a 1 + a 3)
    (hb21 : a 3 + a 8 ≠ a 4 + a 7)
    (hb27 : a 1 + a 6 ≠ a 2 + a 5) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h4_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (1, 6), (2, 5), (2,
    6), (2, 7), (3, 6), (3, 7), (3, 8), (4, 7), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 5), (1, 3)), ((0, 5), (1, 4)), ((1, 6), (2, 5)), ((2, 7), (3,
    6)), ((3, 8), (4, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear h1 h3 h4 hb5 hb21 hb27
    omega
  · change a 0 + a 5 ≠ a 1 + a 3
    clear hzero h1 h2 h3 h4 hb21 hb27
    omega
  · change a 0 + a 5 ≠ a 1 + a 4
    clear h1 h2 h4 hb5 hb21 hb27
    omega
  · change a 1 + a 6 ≠ a 2 + a 5
    clear hzero h1 h2 h3 h4 hb5 hb21
    omega
  · change a 2 + a 7 ≠ a 3 + a 6
    clear hzero h2 h3 hb5 hb21 hb27
    omega
  · change a 3 + a 8 ≠ a 4 + a 7
    clear hzero h1 h2 h3 h4 hb5 hb27
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_34 (a : ℕ → ℕ) (A : Finset ℕ) (hcommon : ∀ d : ℕ, (∀ i : Fin 9, d ∣ a i.val) → d ∣ (1 : ℕ))
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep0 : a 0 < a 1)
    (h1 : a 1 + a 2 = a 3)
    (h2 : a 1 + a 3 = a 4)
    (h3 : a 1 + a 4 = a 5)
    (hb31 : a 4 + a 8 = a 5 + a 7)
    (hb32 : a 5 + a 8 = a 6 + a 7)
    (hb33 : a 1 + a 6 = a 2 + a 4)
    (hb34 : a 2 + a 7 = a 4 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  exfalso
  apply oma_freiman_size9_h4_exclude_common_scale (d := a 1 - a 0) hcommon hbig
  · intro i
    fin_cases i
    · refine ⟨0, ?_⟩
      change a 0 = (a 1 - a 0) * 0
      clear hbig h1 h2 h3 hb31 hb32 hb33 hb34
      omega
    · refine ⟨1, ?_⟩
      change a 1 = (a 1 - a 0) * 1
      clear hbig h1 h2 h3 hb31 hb32 hb33 hb34
      omega
    · refine ⟨3, ?_⟩
      change a 2 = (a 1 - a 0) * 3
      clear hbig h1 h2 hb34
      omega
    · refine ⟨4, ?_⟩
      change a 3 = (a 1 - a 0) * 4
      clear hbig h2 hb34
      omega
    · refine ⟨5, ?_⟩
      change a 4 = (a 1 - a 0) * 5
      clear hbig hb34
      omega
    · refine ⟨6, ?_⟩
      change a 5 = (a 1 - a 0) * 6
      clear hbig hb34
      omega
    · refine ⟨7, ?_⟩
      change a 6 = (a 1 - a 0) * 7
      clear hbig hb34
      omega
    · refine ⟨9, ?_⟩
      change a 7 = (a 1 - a 0) * 9
      clear hbig
      omega
    · refine ⟨10, ?_⟩
      change a 8 = (a 1 - a 0) * 10
      clear hbig
      omega
  · change a 8 ≤ 15 * (a 1 - a 0)
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_35 (a : ℕ → ℕ) (A : Finset ℕ) (hcommon : ∀ d : ℕ, (∀ i : Fin 9, d ∣ a i.val) → d ∣ (1 : ℕ))
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep0 : a 0 < a 1)
    (h1 : a 1 + a 2 = a 3)
    (h2 : a 1 + a 3 = a 4)
    (h3 : a 1 + a 4 = a 5)
    (hb31 : a 4 + a 8 = a 5 + a 7)
    (hb32 : a 5 + a 8 = a 6 + a 7)
    (hb33 : a 1 + a 6 = a 2 + a 4)
    (hb35 : a 1 + a 8 = a 4 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  exfalso
  apply oma_freiman_size9_h4_exclude_common_scale (d := a 1 - a 0) hcommon hbig
  · intro i
    fin_cases i
    · refine ⟨0, ?_⟩
      change a 0 = (a 1 - a 0) * 0
      clear hbig h1 h2 h3 hb31 hb32 hb33 hb35
      omega
    · refine ⟨1, ?_⟩
      change a 1 = (a 1 - a 0) * 1
      clear hbig h1 h2 h3 hb31 hb32 hb33 hb35
      omega
    · refine ⟨3, ?_⟩
      change a 2 = (a 1 - a 0) * 3
      clear hbig h1 h2 hb35
      omega
    · refine ⟨4, ?_⟩
      change a 3 = (a 1 - a 0) * 4
      clear hbig h2 hb35
      omega
    · refine ⟨5, ?_⟩
      change a 4 = (a 1 - a 0) * 5
      clear hbig hb35
      omega
    · refine ⟨6, ?_⟩
      change a 5 = (a 1 - a 0) * 6
      clear hbig hb35
      omega
    · refine ⟨7, ?_⟩
      change a 6 = (a 1 - a 0) * 7
      clear hbig hb35
      omega
    · refine ⟨10, ?_⟩
      change a 7 = (a 1 - a 0) * 10
      clear hbig
      omega
    · refine ⟨11, ?_⟩
      change a 8 = (a 1 - a 0) * 11
      clear hbig
      omega
  · change a 8 ≤ 15 * (a 1 - a 0)
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_36 (a : ℕ → ℕ) (A : Finset ℕ) (hcommon : ∀ d : ℕ, (∀ i : Fin 9, d ∣ a i.val) → d ∣ (1 : ℕ))
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep0 : a 0 < a 1)
    (h1 : a 1 + a 2 = a 3)
    (h2 : a 1 + a 3 = a 4)
    (h3 : a 1 + a 4 = a 5)
    (hb31 : a 4 + a 8 = a 5 + a 7)
    (hb32 : a 5 + a 8 = a 6 + a 7)
    (hb33 : a 1 + a 6 = a 2 + a 4)
    (hb36 : a 0 + a 7 = a 3 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  exfalso
  apply oma_freiman_size9_h4_exclude_common_scale (d := a 1 - a 0) hcommon hbig
  · intro i
    fin_cases i
    · refine ⟨0, ?_⟩
      change a 0 = (a 1 - a 0) * 0
      clear hbig h1 h2 h3 hb31 hb32 hb33 hb36
      omega
    · refine ⟨1, ?_⟩
      change a 1 = (a 1 - a 0) * 1
      clear hbig h1 h2 h3 hb31 hb32 hb33 hb36
      omega
    · refine ⟨3, ?_⟩
      change a 2 = (a 1 - a 0) * 3
      clear hbig h1 h2 hb36
      omega
    · refine ⟨4, ?_⟩
      change a 3 = (a 1 - a 0) * 4
      clear hbig h2 hb36
      omega
    · refine ⟨5, ?_⟩
      change a 4 = (a 1 - a 0) * 5
      clear hbig hb36
      omega
    · refine ⟨6, ?_⟩
      change a 5 = (a 1 - a 0) * 6
      clear hbig hb36
      omega
    · refine ⟨7, ?_⟩
      change a 6 = (a 1 - a 0) * 7
      clear hbig hb36
      omega
    · refine ⟨11, ?_⟩
      change a 7 = (a 1 - a 0) * 11
      clear hbig
      omega
    · refine ⟨12, ?_⟩
      change a 8 = (a 1 - a 0) * 12
      clear hbig
      omega
  · change a 8 ≤ 15 * (a 1 - a 0)
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_37 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep1 : a 1 < a 2)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 = a 3)
    (h2 : a 1 + a 3 = a 4)
    (h3 : a 1 + a 4 = a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (hb31 : a 4 + a 8 = a 5 + a 7)
    (hb32 : a 5 + a 8 = a 6 + a 7)
    (hb33 : a 1 + a 6 = a 2 + a 4)
    (hb34 : a 2 + a 7 ≠ a 4 + a 6)
    (hb35 : a 1 + a 8 ≠ a 4 + a 6)
    (hb36 : a 0 + a 7 ≠ a 3 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h4_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 6), (1, 8), (2, 5), (2, 6), (2,
    7), (2, 8), (3, 6), (3, 8), (4, 6), (4, 8), (5, 6), (5, 8), (6, 8), (7, 8)]
    [((0, 6), (2, 5)), ((1, 6), (2, 5)), ((1, 8), (2, 5)), ((1, 8), (2, 6)), ((1, 8), (2,
    7)), ((1, 8), (3, 6)), ((1, 8), (4, 6)), ((1, 8), (5, 6)), ((2, 7), (3, 6)), ((2, 7),
    (4, 6)), ((2, 7), (5, 6)), ((2, 8), (3, 6)), ((2, 8), (4, 6)), ((2, 8), (5, 6)), ((3,
    8), (4, 6)), ((3, 8), (5, 6)), ((4, 8), (5, 6))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 6 ≠ a 2 + a 5
    clear hzero hstep6 h1 h2 h3 h4 hb34 hb35 hb36
    omega
  · change a 1 + a 6 ≠ a 2 + a 5
    clear hzero hstep0 hstep6 h1 h2 h3 h4 hb34 hb35 hb36
    omega
  · change a 1 + a 8 ≠ a 2 + a 5
    clear hzero hstep0 hstep1 h1 h2 h3 h4 hb32 hb34 hb35 hb36
    omega
  · change a 1 + a 8 ≠ a 2 + a 6
    clear hzero hstep0 hstep1 hstep6 h1 h2 hb31 hb34 hb35 hb36
    omega
  · change a 1 + a 8 ≠ a 2 + a 7
    clear hzero hstep0 hstep6 h1 h2 h3 h4 hb34 hb35 hb36
    omega
  · change a 1 + a 8 ≠ a 3 + a 6
    clear hzero hstep0 hstep1 hstep6 h1 h4 hb31 hb35 hb36
    omega
  · change a 1 + a 8 ≠ a 4 + a 6
    clear hzero hstep0 hstep1 hstep6 h1 h2 h3 h4 hb31 hb32 hb33 hb34 hb36
    omega
  · change a 1 + a 8 ≠ a 5 + a 6
    clear hstep0 hstep1 hstep6 h1 h3 h4 hb32 hb33 hb34 hb35
    omega
  · change a 2 + a 7 ≠ a 3 + a 6
    clear hzero hstep0 hstep1 hstep6 h2 h3 hb31 hb32 hb33 hb34 hb35 hb36
    omega
  · change a 2 + a 7 ≠ a 4 + a 6
    clear hzero hstep0 hstep1 hstep6 h1 h2 h3 h4 hb31 hb32 hb33 hb35 hb36
    omega
  · change a 2 + a 7 ≠ a 5 + a 6
    clear hzero hstep0 hstep1 hstep6 h1 h2 h3 h4 hb31 hb34 hb36
    omega
  · change a 2 + a 8 ≠ a 3 + a 6
    clear hzero hstep0 hstep1 h2 h4 hb32 hb33 hb34 hb35 hb36
    omega
  · change a 2 + a 8 ≠ a 4 + a 6
    clear hzero hstep0 hstep1 hstep6 hb32 hb33 hb34 hb35 hb36
    omega
  · change a 2 + a 8 ≠ a 5 + a 6
    clear hzero hstep0 hstep1 hstep6 h1 h2 h3 h4 hb32 hb33 hb35 hb36
    omega
  · change a 3 + a 8 ≠ a 4 + a 6
    clear hzero hstep0 hstep1 h1 h4 hb32 hb33 hb34 hb35 hb36
    omega
  · change a 3 + a 8 ≠ a 5 + a 6
    clear hzero hstep0 hstep1 hstep6 h1 h3 hb32 hb33 hb34 hb35 hb36
    omega
  · change a 4 + a 8 ≠ a 5 + a 6
    clear hzero hstep0 hstep1 h1 h2 h3 h4 hb32 hb33 hb34 hb35 hb36
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_38 (a : ℕ → ℕ) (A : Finset ℕ) (hcommon : ∀ d : ℕ, (∀ i : Fin 9, d ∣ a i.val) → d ∣ (1 : ℕ))
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep0 : a 0 < a 1)
    (h1 : a 1 + a 2 = a 3)
    (h2 : a 1 + a 3 = a 4)
    (h3 : a 1 + a 4 = a 5)
    (hb31 : a 4 + a 8 = a 5 + a 7)
    (hb32 : a 5 + a 8 = a 6 + a 7)
    (hb37 : a 1 + a 6 = a 2 + a 3)
    (hb38 : a 2 + a 7 = a 4 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  exfalso
  apply oma_freiman_size9_h4_exclude_common_scale (d := a 1 - a 0) hcommon hbig
  · intro i
    fin_cases i
    · refine ⟨0, ?_⟩
      change a 0 = (a 1 - a 0) * 0
      clear hbig h1 h2 h3 hb31 hb32 hb37 hb38
      omega
    · refine ⟨1, ?_⟩
      change a 1 = (a 1 - a 0) * 1
      clear hbig h1 h2 h3 hb31 hb32 hb37 hb38
      omega
    · refine ⟨4, ?_⟩
      change a 2 = (a 1 - a 0) * 4
      clear hbig h1 hb38
      omega
    · refine ⟨5, ?_⟩
      change a 3 = (a 1 - a 0) * 5
      clear hbig hb38
      omega
    · refine ⟨6, ?_⟩
      change a 4 = (a 1 - a 0) * 6
      clear hbig hb38
      omega
    · refine ⟨7, ?_⟩
      change a 5 = (a 1 - a 0) * 7
      clear hbig hb38
      omega
    · refine ⟨8, ?_⟩
      change a 6 = (a 1 - a 0) * 8
      clear hbig hb38
      omega
    · refine ⟨10, ?_⟩
      change a 7 = (a 1 - a 0) * 10
      clear hbig
      omega
    · refine ⟨11, ?_⟩
      change a 8 = (a 1 - a 0) * 11
      clear hbig
      omega
  · change a 8 ≤ 15 * (a 1 - a 0)
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_39 (a : ℕ → ℕ) (A : Finset ℕ) (hcommon : ∀ d : ℕ, (∀ i : Fin 9, d ∣ a i.val) → d ∣ (1 : ℕ))
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep0 : a 0 < a 1)
    (h1 : a 1 + a 2 = a 3)
    (h2 : a 1 + a 3 = a 4)
    (h3 : a 1 + a 4 = a 5)
    (hb31 : a 4 + a 8 = a 5 + a 7)
    (hb32 : a 5 + a 8 = a 6 + a 7)
    (hb37 : a 1 + a 6 = a 2 + a 3)
    (hb39 : a 2 + a 7 = a 5 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  exfalso
  apply oma_freiman_size9_h4_exclude_common_scale (d := a 1 - a 0) hcommon hbig
  · intro i
    fin_cases i
    · refine ⟨0, ?_⟩
      change a 0 = (a 1 - a 0) * 0
      clear hbig h1 h2 h3 hb31 hb32 hb37 hb39
      omega
    · refine ⟨1, ?_⟩
      change a 1 = (a 1 - a 0) * 1
      clear hbig h1 h2 h3 hb31 hb32 hb37 hb39
      omega
    · refine ⟨4, ?_⟩
      change a 2 = (a 1 - a 0) * 4
      clear hbig h1 hb39
      omega
    · refine ⟨5, ?_⟩
      change a 3 = (a 1 - a 0) * 5
      clear hbig hb39
      omega
    · refine ⟨6, ?_⟩
      change a 4 = (a 1 - a 0) * 6
      clear hbig hb39
      omega
    · refine ⟨7, ?_⟩
      change a 5 = (a 1 - a 0) * 7
      clear hbig hb39
      omega
    · refine ⟨8, ?_⟩
      change a 6 = (a 1 - a 0) * 8
      clear hbig hb39
      omega
    · refine ⟨11, ?_⟩
      change a 7 = (a 1 - a 0) * 11
      clear hbig
      omega
    · refine ⟨12, ?_⟩
      change a 8 = (a 1 - a 0) * 12
      clear hbig
      omega
  · change a 8 ≤ 15 * (a 1 - a 0)
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_40 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hstep0 : a 0 < a 1)
    (hstep1 : a 1 < a 2)
    (hstep3 : a 3 < a 4)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 = a 3)
    (h2 : a 1 + a 3 = a 4)
    (h3 : a 1 + a 4 = a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (hb31 : a 4 + a 8 = a 5 + a 7)
    (hb32 : a 5 + a 8 = a 6 + a 7)
    (hb33 : a 1 + a 6 ≠ a 2 + a 4)
    (hb37 : a 1 + a 6 = a 2 + a 3)
    (hb38 : a 2 + a 7 ≠ a 4 + a 6)
    (hb39 : a 2 + a 7 ≠ a 5 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h4_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 6), (2, 4), (2, 5), (2, 6), (2,
    7), (2, 8), (3, 6), (3, 8), (4, 6), (4, 8), (5, 6), (5, 8), (6, 8), (7, 8)]
    [((0, 5), (2, 4)), ((0, 6), (2, 4)), ((0, 6), (2, 5)), ((1, 6), (2, 4)), ((1, 6), (2,
    5)), ((2, 7), (3, 6)), ((2, 7), (4, 6)), ((2, 7), (5, 6)), ((2, 8), (3, 6)), ((2, 8),
    (4, 6)), ((2, 8), (5, 6)), ((3, 8), (4, 6)), ((3, 8), (5, 6)), ((4, 8), (5, 6))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 5 ≠ a 2 + a 4
    clear hstep6 h1 h2 h3 h4 hb33 hb38 hb39
    omega
  · change a 0 + a 6 ≠ a 2 + a 4
    clear hstep1 hstep6 h1 h2 h3 h4 hb31 hb32 hb33 hb38 hb39
    omega
  · change a 0 + a 6 ≠ a 2 + a 5
    clear hstep6 h1 h2 h3 h4 hb33 hb38 hb39
    omega
  · change a 1 + a 6 ≠ a 2 + a 4
    clear hstep0 hstep1 hstep3 hstep6 h1 h2 h3 h4 hb31 hb32 hb37 hb38 hb39
    omega
  · change a 1 + a 6 ≠ a 2 + a 5
    clear hstep0 hstep6 h1 h2 h3 h4 hb33 hb38 hb39
    omega
  · change a 2 + a 7 ≠ a 3 + a 6
    clear hstep0 hstep1 hstep3 hstep6 h2 h3 hb31 hb32 hb33 hb37 hb38 hb39
    omega
  · change a 2 + a 7 ≠ a 4 + a 6
    clear hstep0 hstep1 hstep3 hstep6 h1 h2 h3 h4 hb31 hb32 hb33 hb37 hb39
    omega
  · change a 2 + a 7 ≠ a 5 + a 6
    clear hstep0 hstep1 hstep3 hstep6 h1 h2 h3 h4 hb31 hb32 hb33 hb37 hb38
    omega
  · change a 2 + a 8 ≠ a 3 + a 6
    clear hstep0 hstep1 hstep3 h2 h4 hb32 hb33 hb37 hb38 hb39
    omega
  · change a 2 + a 8 ≠ a 4 + a 6
    clear hstep0 hstep1 hstep3 hstep6 hb32 hb33 hb37 hb38 hb39
    omega
  · change a 2 + a 8 ≠ a 5 + a 6
    clear hstep0 hstep1 hstep3 hstep6 h1 h2 h3 h4 hb32 hb33 hb37 hb39
    omega
  · change a 3 + a 8 ≠ a 4 + a 6
    clear hstep0 hstep1 hstep3 h1 h4 hb32 hb33 hb37 hb38 hb39
    omega
  · change a 3 + a 8 ≠ a 5 + a 6
    clear hstep0 hstep1 hstep3 hstep6 h1 h3 hb32 hb33 hb37 hb38 hb39
    omega
  · change a 4 + a 8 ≠ a 5 + a 6
    clear hstep0 hstep1 hstep3 h1 h2 h3 h4 hb32 hb33 hb37 hb38 hb39
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_41 (a : ℕ → ℕ) (A : Finset ℕ) (hcommon : ∀ d : ℕ, (∀ i : Fin 9, d ∣ a i.val) → d ∣ (1 : ℕ))
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep0 : a 0 < a 1)
    (h1 : a 1 + a 2 = a 3)
    (h2 : a 1 + a 3 = a 4)
    (h3 : a 1 + a 4 = a 5)
    (hb31 : a 4 + a 8 = a 5 + a 7)
    (hb32 : a 5 + a 8 = a 6 + a 7)
    (hb40 : a 2 + a 7 = a 4 + a 6)
    (hb41 : a 0 + a 8 = a 2 + a 4) :
    20 ≤ (restrictedSumset A).card := by
  exfalso
  apply oma_freiman_size9_h4_exclude_common_scale (d := a 1 - a 0) hcommon hbig
  · intro i
    fin_cases i
    · refine ⟨0, ?_⟩
      change a 0 = (a 1 - a 0) * 0
      clear hbig h1 h2 h3 hb31 hb32 hb40 hb41
      omega
    · refine ⟨1, ?_⟩
      change a 1 = (a 1 - a 0) * 1
      clear hbig h1 h2 h3 hb31 hb32 hb40 hb41
      omega
    · refine ⟨5, ?_⟩
      change a 2 = (a 1 - a 0) * 5
      clear hbig
      omega
    · refine ⟨6, ?_⟩
      change a 3 = (a 1 - a 0) * 6
      clear hbig
      omega
    · refine ⟨7, ?_⟩
      change a 4 = (a 1 - a 0) * 7
      clear hbig
      omega
    · refine ⟨8, ?_⟩
      change a 5 = (a 1 - a 0) * 8
      clear hbig
      omega
    · refine ⟨9, ?_⟩
      change a 6 = (a 1 - a 0) * 9
      clear hbig
      omega
    · refine ⟨11, ?_⟩
      change a 7 = (a 1 - a 0) * 11
      clear hbig
      omega
    · refine ⟨12, ?_⟩
      change a 8 = (a 1 - a 0) * 12
      clear hbig
      omega
  · change a 8 ≤ 15 * (a 1 - a 0)
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_42 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (h1 : a 1 + a 2 = a 3)
    (h2 : a 1 + a 3 = a 4)
    (h3 : a 1 + a 4 = a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (h5 : 3 * a 1 ≠ a 3)
    (hb31 : a 4 + a 8 = a 5 + a 7)
    (hb32 : a 5 + a 8 = a 6 + a 7)
    (hb33 : a 1 + a 6 ≠ a 2 + a 4)
    (hb37 : a 1 + a 6 ≠ a 2 + a 3)
    (hb40 : a 2 + a 7 = a 4 + a 6)
    (hb41 : a 0 + a 8 ≠ a 2 + a 4) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h4_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (1, 6), (2, 3), (2, 4), (2,
    5), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (2, 3)), ((0, 5), (2, 3)), ((0, 5), (2, 4)), ((0, 6), (2, 3)), ((0, 6), (2,
    4)), ((0, 6), (2, 5)), ((0, 7), (1, 6)), ((0, 7), (2, 3)), ((0, 7), (2, 4)), ((0, 7),
    (2, 5)), ((0, 7), (2, 6)), ((0, 7), (3, 6)), ((1, 6), (2, 3)), ((1, 6), (2, 4)), ((1,
    6), (2, 5)), ((2, 7), (3, 6)), ((2, 8), (3, 6))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 2 + a 3
    clear hstep3 hstep4 h1 h3 h4 h5 hb31 hb32 hb33 hb37 hb40 hb41
    omega
  · change a 0 + a 5 ≠ a 2 + a 3
    clear hstep1 hstep3 hstep4 h4 hb31 hb32 hb33 hb37 hb40 hb41
    omega
  · change a 0 + a 5 ≠ a 2 + a 4
    clear hstep3 hstep4 h1 h2 h4 h5 hb31 hb32 hb33 hb37 hb40 hb41
    omega
  · change a 0 + a 6 ≠ a 2 + a 3
    clear hstep1 hstep3 hstep4 h1 h3 h4 h5 hb31 hb32 hb37 hb40 hb41
    omega
  · change a 0 + a 6 ≠ a 2 + a 4
    clear hstep1 hstep3 hstep4 h2 h4 hb33 hb37 hb40 hb41
    omega
  · change a 0 + a 6 ≠ a 2 + a 5
    clear hstep3 hstep4 h1 h2 h4 h5 hb33 hb37 hb40 hb41
    omega
  · change a 0 + a 7 ≠ a 1 + a 6
    clear hstep1 hstep3 hstep4 h1 h2 h3 h5 hb31 hb32 hb33 hb37 hb40 hb41
    omega
  · change a 0 + a 7 ≠ a 2 + a 3
    clear hzero hstep1 hstep3 hstep4 h1 h4 h5 hb32 hb33 hb37 hb40
    omega
  · change a 0 + a 7 ≠ a 2 + a 4
    clear hstep1 hstep3 hstep4 h2 h3 h4 h5 hb31 hb32 hb33 hb41
    omega
  · change a 0 + a 7 ≠ a 2 + a 5
    clear hstep1 hstep3 hstep4 h4 h5 hb31 hb32 hb37 hb41
    omega
  · change a 0 + a 7 ≠ a 2 + a 6
    clear hstep1 hstep3 hstep4 h3 h4 hb31 hb32 hb33 hb37 hb41
    omega
  · change a 0 + a 7 ≠ a 3 + a 6
    clear hstep3 hstep4 h1 h3 h4 h5 hb31 hb32 hb33 hb37 hb41
    omega
  · change a 1 + a 6 ≠ a 2 + a 3
    clear hzero hstep1 hstep3 hstep4 h1 h2 h3 h4 h5 hb31 hb32 hb33 hb40 hb41
    omega
  · change a 1 + a 6 ≠ a 2 + a 4
    clear hzero hstep1 hstep3 hstep4 h1 h2 h3 h4 h5 hb31 hb32 hb37 hb40 hb41
    omega
  · change a 1 + a 6 ≠ a 2 + a 5
    clear hzero hstep1 hstep3 hstep4 h2 h4 hb33 hb37 hb40 hb41
    omega
  · change a 2 + a 7 ≠ a 3 + a 6
    clear hzero hstep1 hstep4 h1 h2 h3 h4 h5 hb31 hb32 hb33 hb37 hb41
    omega
  · change a 2 + a 8 ≠ a 3 + a 6
    clear hzero hstep1 h1 h2 h3 h4 h5 hb32 hb33 hb37 hb41
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_43 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 = a 3)
    (h2 : a 1 + a 3 = a 4)
    (h3 : a 1 + a 4 = a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (h5 : 3 * a 1 ≠ a 3)
    (hb31 : a 4 + a 8 = a 5 + a 7)
    (hb32 : a 5 + a 8 = a 6 + a 7)
    (hb33 : a 1 + a 6 ≠ a 2 + a 4)
    (hb37 : a 1 + a 6 ≠ a 2 + a 3)
    (hb40 : a 2 + a 7 ≠ a 4 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h4_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 6), (2, 3), (2, 4), (2, 5), (2,
    6), (2, 7), (2, 8), (3, 6), (3, 8), (4, 6), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (2, 3)), ((0, 5), (2, 3)), ((0, 5), (2, 4)), ((0, 6), (2, 3)), ((0, 6), (2,
    4)), ((0, 6), (2, 5)), ((1, 6), (2, 3)), ((1, 6), (2, 4)), ((1, 6), (2, 5)), ((2, 7),
    (3, 6)), ((2, 7), (4, 6)), ((2, 8), (3, 6)), ((2, 8), (4, 6)), ((3, 8), (4, 6))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 2 + a 3
    clear hstep6 h1 h3 h4 h5 hb31 hb32 hb33 hb37 hb40
    omega
  · change a 0 + a 5 ≠ a 2 + a 3
    clear hstep1 hstep6 h4 hb31 hb32 hb33 hb37 hb40
    omega
  · change a 0 + a 5 ≠ a 2 + a 4
    clear hstep6 h1 h2 h4 h5 hb31 hb32 hb33 hb37 hb40
    omega
  · change a 0 + a 6 ≠ a 2 + a 3
    clear hstep1 hstep6 h1 h3 h4 h5 hb31 hb32 hb37 hb40
    omega
  · change a 0 + a 6 ≠ a 2 + a 4
    clear hstep1 hstep6 h2 h4 hb33 hb37 hb40
    omega
  · change a 0 + a 6 ≠ a 2 + a 5
    clear hstep6 h1 h2 h4 h5 hb33 hb37 hb40
    omega
  · change a 1 + a 6 ≠ a 2 + a 3
    clear hzero hstep1 hstep6 h1 h2 h3 h4 h5 hb31 hb32 hb33 hb40
    omega
  · change a 1 + a 6 ≠ a 2 + a 4
    clear hzero hstep1 hstep6 h1 h2 h3 h4 h5 hb31 hb32 hb37 hb40
    omega
  · change a 1 + a 6 ≠ a 2 + a 5
    clear hzero hstep1 hstep6 h2 h4 hb33 hb37 hb40
    omega
  · change a 2 + a 7 ≠ a 3 + a 6
    clear hzero hstep1 hstep6 h2 h3 h5 hb31 hb32 hb33 hb37 hb40
    omega
  · change a 2 + a 7 ≠ a 4 + a 6
    clear hzero hstep1 hstep6 h1 h2 h3 h4 h5 hb31 hb32 hb33 hb37
    omega
  · change a 2 + a 8 ≠ a 3 + a 6
    clear hzero hstep1 h2 h4 h5 hb32 hb33 hb37 hb40
    omega
  · change a 2 + a 8 ≠ a 4 + a 6
    clear hzero hstep1 hstep6 h5 hb32 hb33 hb37 hb40
    omega
  · change a 3 + a 8 ≠ a 4 + a 6
    clear hzero hstep1 h1 h4 h5 hb32 hb33 hb37 hb40
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_44 (a : ℕ → ℕ) (A : Finset ℕ) (hcommon : ∀ d : ℕ, (∀ i : Fin 9, d ∣ a i.val) → d ∣ (1 : ℕ))
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep0 : a 0 < a 1)
    (h1 : a 1 + a 2 = a 3)
    (h2 : a 1 + a 3 = a 4)
    (h3 : a 1 + a 4 = a 5)
    (hb31 : a 4 + a 8 = a 5 + a 7)
    (hb42 : a 2 + a 6 = a 4 + a 5)
    (hb43 : a 0 + a 6 = a 2 + a 4)
    (hb44 : a 2 + a 7 = a 4 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  exfalso
  apply oma_freiman_size9_h4_exclude_common_scale (d := a 1 - a 0) hcommon hbig
  · intro i
    fin_cases i
    · refine ⟨0, ?_⟩
      change a 0 = (a 1 - a 0) * 0
      clear hbig h1 h2 h3 hb31 hb42 hb43 hb44
      omega
    · refine ⟨1, ?_⟩
      change a 1 = (a 1 - a 0) * 1
      clear hbig h1 h2 h3 hb31 hb42 hb43 hb44
      omega
    · refine ⟨3, ?_⟩
      change a 2 = (a 1 - a 0) * 3
      clear hbig hb31 hb44
      omega
    · refine ⟨4, ?_⟩
      change a 3 = (a 1 - a 0) * 4
      clear hbig hb31 hb44
      omega
    · refine ⟨5, ?_⟩
      change a 4 = (a 1 - a 0) * 5
      clear hbig hb31 hb44
      omega
    · refine ⟨6, ?_⟩
      change a 5 = (a 1 - a 0) * 6
      clear hbig hb31 hb44
      omega
    · refine ⟨8, ?_⟩
      change a 6 = (a 1 - a 0) * 8
      clear hbig hb31 hb44
      omega
    · refine ⟨10, ?_⟩
      change a 7 = (a 1 - a 0) * 10
      clear hbig hb31
      omega
    · refine ⟨11, ?_⟩
      change a 8 = (a 1 - a 0) * 11
      clear hbig
      omega
  · change a 8 ≤ 15 * (a 1 - a 0)
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_45 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 = a 3)
    (h2 : a 1 + a 3 = a 4)
    (h3 : a 1 + a 4 = a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (hb31 : a 4 + a 8 = a 5 + a 7)
    (hb32 : a 5 + a 8 ≠ a 6 + a 7)
    (hb42 : a 2 + a 6 = a 4 + a 5)
    (hb43 : a 0 + a 6 = a 2 + a 4)
    (hb44 : a 2 + a 7 ≠ a 4 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h4_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 8), (1, 5), (1, 6), (1, 8), (2,
    6), (2, 7), (2, 8), (3, 5), (3, 8), (4, 8), (5, 8), (6, 7), (6, 8), (7, 8)]
    [((0, 6), (1, 5)), ((0, 6), (3, 5)), ((0, 8), (1, 5)), ((0, 8), (1, 6)), ((0, 8), (2,
    6)), ((0, 8), (2, 7)), ((0, 8), (3, 5)), ((0, 8), (6, 7)), ((1, 6), (3, 5)), ((1, 8),
    (2, 6)), ((1, 8), (2, 7)), ((1, 8), (3, 5)), ((1, 8), (6, 7)), ((2, 6), (3, 5)), ((2,
    7), (3, 5)), ((2, 8), (3, 5)), ((2, 8), (6, 7)), ((3, 8), (6, 7)), ((4, 8), (6, 7)),
    ((5, 8), (6, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 6 ≠ a 1 + a 5
    clear hstep0 hstep1 hstep2 hstep4 hstep6 h2 h3 h4 hb31 hb32 hb43 hb44
    omega
  · change a 0 + a 6 ≠ a 3 + a 5
    clear hzero hstep0 hstep1 hstep3 hstep6 h1 h2 h3 h4 hb31 hb32 hb42 hb44
    omega
  · change a 0 + a 8 ≠ a 1 + a 5
    clear hzero hstep0 hstep2 hstep3 hstep4 h1 h2 h3 h4 hb32 hb42 hb44
    omega
  · change a 0 + a 8 ≠ a 1 + a 6
    clear hstep0 hstep1 hstep2 hstep3 hstep4 h1 h2 h4 hb32 hb42 hb43 hb44
    omega
  · change a 0 + a 8 ≠ a 2 + a 6
    clear hzero hstep0 hstep1 hstep2 hstep3 hstep4 hstep6 h1 h2 h3 h4 hb32
    omega
  · change a 0 + a 8 ≠ a 2 + a 7
    clear hzero hstep0 hstep1 hstep4 hstep6 h1 h2 h3 h4 hb32 hb44
    omega
  · change a 0 + a 8 ≠ a 3 + a 5
    clear hzero hstep0 hstep1 hstep2 hstep3 hstep4 hstep6 h2 h3 hb32 hb42 hb44
    omega
  · change a 0 + a 8 ≠ a 6 + a 7
    clear hzero hstep4 hstep6 h1 h2 h3 h4 hb32 hb43 hb44
    omega
  · change a 1 + a 6 ≠ a 3 + a 5
    clear hstep0 hstep1 hstep3 hstep4 hstep6 h1 h2 h4 hb31 hb32 hb42 hb44
    omega
  · change a 1 + a 8 ≠ a 2 + a 6
    clear hstep0 hstep1 hstep2 hstep3 hstep4 hstep6 h3 hb32 hb44
    omega
  · change a 1 + a 8 ≠ a 2 + a 7
    clear hstep0 hstep1 hstep2 hstep4 hstep6 h2 h3 h4 hb32 hb44
    omega
  · change a 1 + a 8 ≠ a 3 + a 5
    clear hstep0 hstep1 hstep2 hstep3 hstep4 h2 h3 h4 hb32 hb42 hb44
    omega
  · change a 1 + a 8 ≠ a 6 + a 7
    clear hzero hstep0 hstep4 hstep6 h1 h2 h3 h4 hb32 hb43 hb44
    omega
  · change a 2 + a 6 ≠ a 3 + a 5
    clear hzero hstep0 hstep1 hstep2 hstep4 hstep6 h1 h2 h3 h4 hb31 hb32 hb43 hb44
    omega
  · change a 2 + a 7 ≠ a 3 + a 5
    clear hzero hstep0 hstep1 hstep2 hstep4 h1 h2 h3 h4 hb31 hb32 hb43 hb44
    omega
  · change a 2 + a 8 ≠ a 3 + a 5
    clear hzero hstep0 hstep1 hstep2 h1 h2 h3 h4 hb32 hb43 hb44
    omega
  · change a 2 + a 8 ≠ a 6 + a 7
    clear hzero hstep0 hstep1 hstep4 hstep6 h1 h2 h3 h4 hb32 hb43 hb44
    omega
  · change a 3 + a 8 ≠ a 6 + a 7
    clear hzero hstep0 hstep1 hstep4 hstep6 h1 h2 h3 h4 hb32 hb43 hb44
    omega
  · change a 4 + a 8 ≠ a 6 + a 7
    clear hzero hstep0 hstep1 hstep4 hstep6 h1 h2 h3 h4 hb32 hb43 hb44
    omega
  · change a 5 + a 8 ≠ a 6 + a 7
    clear hzero hstep0 hstep1 hstep2 hstep3 hstep4 hstep6 h1 h2 h3 h4 hb31 hb42 hb43 hb44
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_46 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 = a 3)
    (h2 : a 1 + a 3 = a 4)
    (h3 : a 1 + a 4 = a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (h5 : 3 * a 1 ≠ a 3)
    (hb31 : a 4 + a 8 = a 5 + a 7)
    (hb32 : a 5 + a 8 ≠ a 6 + a 7)
    (hb42 : a 2 + a 6 = a 4 + a 5)
    (hb43 : a 0 + a 6 ≠ a 2 + a 4) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h4_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 5), (2, 4), (2, 5), (2, 6), (2,
    7), (2, 8), (3, 5), (3, 6), (3, 8), (4, 8), (5, 8), (6, 7), (6, 8), (7, 8)]
    [((0, 5), (2, 4)), ((0, 6), (1, 5)), ((0, 6), (2, 4)), ((0, 6), (2, 5)), ((0, 6), (3,
    5)), ((1, 5), (2, 4)), ((2, 6), (3, 5)), ((2, 7), (3, 5)), ((2, 7), (3, 6)), ((2, 8),
    (3, 5)), ((2, 8), (3, 6)), ((2, 8), (6, 7)), ((3, 8), (6, 7)), ((4, 8), (6, 7)), ((5,
    8), (6, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 5 ≠ a 2 + a 4
    clear hstep2 hstep3 hstep4 hstep6 h1 h2 h4 h5 hb31 hb32 hb42 hb43
    omega
  · change a 0 + a 6 ≠ a 1 + a 5
    clear hstep1 hstep2 hstep4 hstep6 h2 h3 h4 h5 hb31 hb32 hb43
    omega
  · change a 0 + a 6 ≠ a 2 + a 4
    clear hzero hstep1 hstep2 hstep3 hstep4 hstep6 h1 h2 h3 h4 h5 hb31 hb32 hb42
    omega
  · change a 0 + a 6 ≠ a 2 + a 5
    clear hstep1 hstep2 hstep3 hstep4 hstep6 h3 h4 hb31 hb32 hb43
    omega
  · change a 0 + a 6 ≠ a 3 + a 5
    clear hstep2 hstep3 hstep4 hstep6 h1 h3 h4 h5 hb31 hb32 hb43
    omega
  · change a 1 + a 5 ≠ a 2 + a 4
    clear hzero hstep1 hstep2 hstep3 hstep4 hstep6 h2 h4 hb31 hb32 hb42 hb43
    omega
  · change a 2 + a 6 ≠ a 3 + a 5
    clear hzero hstep1 hstep2 hstep4 hstep6 h1 h2 h3 h4 h5 hb31 hb32 hb43
    omega
  · change a 2 + a 7 ≠ a 3 + a 5
    clear hzero hstep1 hstep2 hstep4 h1 h2 h3 h4 h5 hb31 hb32 hb43
    omega
  · change a 2 + a 7 ≠ a 3 + a 6
    clear hzero hstep1 hstep2 hstep3 hstep4 hstep6 h2 h3 h5 hb31 hb32 hb42 hb43
    omega
  · change a 2 + a 8 ≠ a 3 + a 5
    clear hzero hstep1 hstep2 h1 h2 h3 h4 h5 hb32 hb43
    omega
  · change a 2 + a 8 ≠ a 3 + a 6
    clear hzero hstep1 hstep2 hstep3 hstep4 h2 h4 h5 hb32 hb42 hb43
    omega
  · change a 2 + a 8 ≠ a 6 + a 7
    clear hzero hstep1 hstep4 hstep6 h1 h2 h3 h4 h5 hb32 hb43
    omega
  · change a 3 + a 8 ≠ a 6 + a 7
    clear hzero hstep1 hstep4 hstep6 h1 h2 h3 h4 h5 hb32 hb43
    omega
  · change a 4 + a 8 ≠ a 6 + a 7
    clear hzero hstep1 hstep4 hstep6 h1 h2 h3 h4 h5 hb32 hb43
    omega
  · change a 5 + a 8 ≠ a 6 + a 7
    clear hzero hstep1 hstep2 hstep3 hstep4 hstep6 h1 h2 h3 h4 h5 hb31 hb42 hb43
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_47 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep3 : a 3 < a 4)
    (hstep5 : a 5 < a 6)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 = a 3)
    (h2 : a 1 + a 3 = a 4)
    (h3 : a 1 + a 4 = a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (h5 : 3 * a 1 ≠ a 3)
    (hb31 : a 4 + a 8 = a 5 + a 7)
    (hb32 : a 5 + a 8 ≠ a 6 + a 7)
    (hb42 : a 2 + a 6 ≠ a 4 + a 5) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h4_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 5), (2, 4), (2, 5), (2, 6), (3, 5), (3,
    6), (3, 8), (4, 5), (4, 6), (4, 8), (5, 6), (5, 8), (6, 7), (6, 8), (7, 8)]
    [((0, 5), (2, 4)), ((1, 5), (2, 4)), ((2, 6), (3, 5)), ((2, 6), (4, 5)), ((3, 6), (4,
    5)), ((3, 8), (4, 5)), ((3, 8), (4, 6)), ((3, 8), (5, 6)), ((3, 8), (6, 7)), ((4, 8),
    (5, 6)), ((4, 8), (6, 7)), ((5, 8), (6, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 5 ≠ a 2 + a 4
    clear hstep3 hstep5 hstep6 h1 h2 h4 h5 hb31 hb32 hb42
    omega
  · change a 1 + a 5 ≠ a 2 + a 4
    clear hzero hstep1 hstep3 hstep5 hstep6 h2 h4 hb31 hb32 hb42
    omega
  · change a 2 + a 6 ≠ a 3 + a 5
    clear hzero hstep1 hstep3 hstep5 hstep6 h2 h4 h5 hb42
    omega
  · change a 2 + a 6 ≠ a 4 + a 5
    clear hzero hstep1 hstep3 hstep5 hstep6 h1 h2 h3 h4 h5 hb31 hb32
    omega
  · change a 3 + a 6 ≠ a 4 + a 5
    clear hzero hstep1 hstep3 hstep5 hstep6 h1 h4 h5 hb42
    omega
  · change a 3 + a 8 ≠ a 4 + a 5
    clear hzero hstep1 hstep3 h1 h4 h5 hb32 hb42
    omega
  · change a 3 + a 8 ≠ a 4 + a 6
    clear hzero hstep1 hstep3 hstep5 h1 h4 h5 hb32 hb42
    omega
  · change a 3 + a 8 ≠ a 5 + a 6
    clear hzero hstep1 hstep3 hstep5 hstep6 h1 h3 h5 hb32 hb42
    omega
  · change a 3 + a 8 ≠ a 6 + a 7
    clear hzero hstep1 hstep6 h1 h2 h3 h4 h5 hb32 hb42
    omega
  · change a 4 + a 8 ≠ a 5 + a 6
    clear hzero hstep1 hstep3 hstep5 h1 h2 h3 h4 h5 hb32 hb42
    omega
  · change a 4 + a 8 ≠ a 6 + a 7
    clear hzero hstep1 hstep3 hstep6 h1 h2 h3 h4 h5 hb32 hb42
    omega
  · change a 5 + a 8 ≠ a 6 + a 7
    clear hzero hstep1 hstep3 hstep5 hstep6 h1 h2 h3 h4 h5 hb31 hb42
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_48 (a : ℕ → ℕ) (A : Finset ℕ) (hcommon : ∀ d : ℕ, (∀ i : Fin 9, d ∣ a i.val) → d ∣ (1 : ℕ))
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep0 : a 0 < a 1)
    (h1 : a 1 + a 2 = a 3)
    (h2 : a 1 + a 3 = a 4)
    (h3 : a 1 + a 4 = a 5)
    (hb45 : a 3 + a 8 = a 5 + a 7)
    (hb46 : a 1 + a 5 = a 2 + a 3)
    (hb47 : a 3 + a 7 = a 5 + a 6)
    (hb48 : a 4 + a 8 = a 6 + a 7) :
    20 ≤ (restrictedSumset A).card := by
  exfalso
  apply oma_freiman_size9_h4_exclude_common_scale (d := a 1 - a 0) hcommon hbig
  · intro i
    fin_cases i
    · refine ⟨0, ?_⟩
      change a 0 = (a 1 - a 0) * 0
      clear hbig h1 h2 h3 hb45 hb46 hb47 hb48
      omega
    · refine ⟨1, ?_⟩
      change a 1 = (a 1 - a 0) * 1
      clear hbig h1 h2 h3 hb45 hb46 hb47 hb48
      omega
    · refine ⟨3, ?_⟩
      change a 2 = (a 1 - a 0) * 3
      clear hbig h1 hb45 hb47 hb48
      omega
    · refine ⟨4, ?_⟩
      change a 3 = (a 1 - a 0) * 4
      clear hbig hb45 hb47 hb48
      omega
    · refine ⟨5, ?_⟩
      change a 4 = (a 1 - a 0) * 5
      clear hbig hb45 hb47 hb48
      omega
    · refine ⟨6, ?_⟩
      change a 5 = (a 1 - a 0) * 6
      clear hbig hb45 hb47 hb48
      omega
    · refine ⟨7, ?_⟩
      change a 6 = (a 1 - a 0) * 7
      clear hbig hb47
      omega
    · refine ⟨9, ?_⟩
      change a 7 = (a 1 - a 0) * 9
      clear hbig
      omega
    · refine ⟨11, ?_⟩
      change a 8 = (a 1 - a 0) * 11
      clear hbig
      omega
  · change a 8 ≤ 15 * (a 1 - a 0)
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_49 (a : ℕ → ℕ) (A : Finset ℕ) (hcommon : ∀ d : ℕ, (∀ i : Fin 9, d ∣ a i.val) → d ∣ (1 : ℕ))
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep0 : a 0 < a 1)
    (h1 : a 1 + a 2 = a 3)
    (h2 : a 1 + a 3 = a 4)
    (h3 : a 1 + a 4 = a 5)
    (hb45 : a 3 + a 8 = a 5 + a 7)
    (hb46 : a 1 + a 5 = a 2 + a 3)
    (hb47 : a 3 + a 7 = a 5 + a 6)
    (hb49 : a 5 + a 8 = a 6 + a 7) :
    20 ≤ (restrictedSumset A).card := by
  exfalso
  apply oma_freiman_size9_h4_exclude_common_scale (d := a 1 - a 0) hcommon hbig
  · intro i
    fin_cases i
    · refine ⟨0, ?_⟩
      change a 0 = (a 1 - a 0) * 0
      clear hbig h1 h2 h3 hb45 hb46 hb47 hb49
      omega
    · refine ⟨1, ?_⟩
      change a 1 = (a 1 - a 0) * 1
      clear hbig h1 h2 h3 hb45 hb46 hb47 hb49
      omega
    · refine ⟨3, ?_⟩
      change a 2 = (a 1 - a 0) * 3
      clear hbig h1 hb45 hb47 hb49
      omega
    · refine ⟨4, ?_⟩
      change a 3 = (a 1 - a 0) * 4
      clear hbig hb45 hb47 hb49
      omega
    · refine ⟨5, ?_⟩
      change a 4 = (a 1 - a 0) * 5
      clear hbig hb45 hb47 hb49
      omega
    · refine ⟨6, ?_⟩
      change a 5 = (a 1 - a 0) * 6
      clear hbig hb45 hb47 hb49
      omega
    · refine ⟨8, ?_⟩
      change a 6 = (a 1 - a 0) * 8
      clear hbig hb47
      omega
    · refine ⟨10, ?_⟩
      change a 7 = (a 1 - a 0) * 10
      clear hbig
      omega
    · refine ⟨12, ?_⟩
      change a 8 = (a 1 - a 0) * 12
      clear hbig
      omega
  · change a 8 ≤ 15 * (a 1 - a 0)
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_50 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (hstep5 : a 5 < a 6)
    (h1 : a 1 + a 2 = a 3)
    (h2 : a 1 + a 3 = a 4)
    (h3 : a 1 + a 4 = a 5)
    (hb45 : a 3 + a 8 = a 5 + a 7)
    (hb46 : a 1 + a 5 = a 2 + a 3)
    (hb47 : a 3 + a 7 = a 5 + a 6)
    (hb48 : a 4 + a 8 ≠ a 6 + a 7)
    (hb49 : a 5 + a 8 ≠ a 6 + a 7) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h4_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 8), (1, 5), (1, 7), (1, 8), (2, 4), (2,
    5), (2, 8), (3, 7), (3, 8), (4, 5), (4, 8), (5, 8), (6, 7), (6, 8), (7, 8)]
    [((0, 5), (2, 4)), ((0, 8), (1, 5)), ((0, 8), (1, 7)), ((0, 8), (2, 4)), ((0, 8), (2,
    5)), ((0, 8), (3, 7)), ((0, 8), (4, 5)), ((0, 8), (6, 7)), ((1, 5), (2, 4)), ((1, 7),
    (2, 4)), ((1, 7), (2, 5)), ((1, 7), (4, 5)), ((1, 8), (2, 4)), ((1, 8), (2, 5)), ((1,
    8), (3, 7)), ((1, 8), (4, 5)), ((1, 8), (6, 7)), ((2, 8), (3, 7)), ((2, 8), (4, 5)),
    ((2, 8), (6, 7)), ((3, 7), (4, 5)), ((3, 8), (4, 5)), ((3, 8), (6, 7)), ((4, 8), (6,
    7)), ((5, 8), (6, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 5 ≠ a 2 + a 4
    clear hzero hstep1 hstep2 hstep4 hstep5 h1 h2 h3 hb45 hb47 hb48 hb49
    omega
  · change a 0 + a 8 ≠ a 1 + a 5
    clear hstep0 hstep1 hstep2 h1 h3 hb46 hb48 hb49
    omega
  · change a 0 + a 8 ≠ a 1 + a 7
    clear hstep0 hstep1 hstep2 hstep3 hstep5 h1 h3 hb46 hb47 hb48 hb49
    omega
  · change a 0 + a 8 ≠ a 2 + a 4
    clear hstep0 hstep1 hstep2 hstep3 h1 h3 hb48 hb49
    omega
  · change a 0 + a 8 ≠ a 2 + a 5
    clear hstep0 hstep1 hstep2 hstep3 h1 h3 hb48 hb49
    omega
  · change a 0 + a 8 ≠ a 3 + a 7
    clear hzero hstep1 hstep3 hstep4 hstep5 h1 h2 h3 hb47 hb48 hb49
    omega
  · change a 0 + a 8 ≠ a 4 + a 5
    clear hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hb49
    omega
  · change a 0 + a 8 ≠ a 6 + a 7
    clear hzero hstep1 h1 h2 h3 hb47 hb48 hb49
    omega
  · change a 1 + a 5 ≠ a 2 + a 4
    clear hzero hstep0 hstep1 hstep2 hstep4 hstep5 h1 h2 h3 hb45 hb47 hb48 hb49
    omega
  · change a 1 + a 7 ≠ a 2 + a 4
    clear hzero hstep0 hstep1 hstep2 hstep3 h1 h2 h3 hb45 hb48 hb49
    omega
  · change a 1 + a 7 ≠ a 2 + a 5
    clear hzero hstep0 hstep1 hstep2 hstep3 hstep4 h1 h2 h3 hb45 hb48 hb49
    omega
  · change a 1 + a 7 ≠ a 4 + a 5
    clear hzero hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 h2 hb48
    omega
  · change a 1 + a 8 ≠ a 2 + a 4
    clear hzero hstep0 hstep2 hstep3 h1 h2 h3 hb48 hb49
    omega
  · change a 1 + a 8 ≠ a 2 + a 5
    clear hzero hstep0 hstep2 hstep3 hstep4 h1 h2 h3 hb48 hb49
    omega
  · change a 1 + a 8 ≠ a 3 + a 7
    clear hzero hstep0 hstep1 hstep3 hstep4 hstep5 h1 h2 h3 hb47 hb48 hb49
    omega
  · change a 1 + a 8 ≠ a 4 + a 5
    clear hzero hstep0 hstep1 hstep2 hstep3 hstep4 h2 hb48 hb49
    omega
  · change a 1 + a 8 ≠ a 6 + a 7
    clear hzero hstep0 hstep1 h1 h2 h3 hb47 hb48 hb49
    omega
  · change a 2 + a 8 ≠ a 3 + a 7
    clear hzero hstep0 hstep1 hstep2 hstep3 hstep5 h3 hb46 hb47 hb48 hb49
    omega
  · change a 2 + a 8 ≠ a 4 + a 5
    clear hzero hstep0 hstep1 hstep2 hstep3 h3 hb46 hb48 hb49
    omega
  · change a 2 + a 8 ≠ a 6 + a 7
    clear hzero hstep0 hstep1 hstep3 hstep4 h1 h2 h3 hb46 hb47 hb48 hb49
    omega
  · change a 3 + a 7 ≠ a 4 + a 5
    clear hzero hstep0 hstep1 hstep2 hstep3 h1 h2 h3 hb45 hb46 hb48 hb49
    omega
  · change a 3 + a 8 ≠ a 4 + a 5
    clear hzero hstep0 hstep2 hstep3 h1 h2 h3 hb48 hb49
    omega
  · change a 3 + a 8 ≠ a 6 + a 7
    clear hzero hstep0 hstep1 hstep2 hstep3 hstep4 h1 h2 h3 hb46 hb47 hb48 hb49
    omega
  · change a 4 + a 8 ≠ a 6 + a 7
    clear hzero hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 h1 h2 h3 hb45 hb46 hb47 hb49
    omega
  · change a 5 + a 8 ≠ a 6 + a 7
    clear hzero hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 h1 h2 h3 hb45 hb46 hb47 hb48
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_51 (a : ℕ → ℕ) (A : Finset ℕ) (hcommon : ∀ d : ℕ, (∀ i : Fin 9, d ∣ a i.val) → d ∣ (1 : ℕ))
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep0 : a 0 < a 1)
    (h1 : a 1 + a 2 = a 3)
    (h2 : a 1 + a 3 = a 4)
    (h3 : a 1 + a 4 = a 5)
    (hb45 : a 3 + a 8 = a 5 + a 7)
    (hb46 : a 1 + a 5 = a 2 + a 3)
    (hb50 : a 1 + a 8 = a 5 + a 6)
    (hb51 : a 1 + a 7 = a 4 + a 5) :
    20 ≤ (restrictedSumset A).card := by
  exfalso
  apply oma_freiman_size9_h4_exclude_common_scale (d := a 1 - a 0) hcommon hbig
  · intro i
    fin_cases i
    · refine ⟨0, ?_⟩
      change a 0 = (a 1 - a 0) * 0
      clear hbig h1 h2 h3 hb45 hb46 hb50 hb51
      omega
    · refine ⟨1, ?_⟩
      change a 1 = (a 1 - a 0) * 1
      clear hbig h1 h2 h3 hb45 hb46 hb50 hb51
      omega
    · refine ⟨3, ?_⟩
      change a 2 = (a 1 - a 0) * 3
      clear hbig h1 hb45 hb50 hb51
      omega
    · refine ⟨4, ?_⟩
      change a 3 = (a 1 - a 0) * 4
      clear hbig hb45 hb50 hb51
      omega
    · refine ⟨5, ?_⟩
      change a 4 = (a 1 - a 0) * 5
      clear hbig hb45 hb50 hb51
      omega
    · refine ⟨6, ?_⟩
      change a 5 = (a 1 - a 0) * 6
      clear hbig hb45 hb50 hb51
      omega
    · refine ⟨7, ?_⟩
      change a 6 = (a 1 - a 0) * 7
      clear hbig
      omega
    · refine ⟨10, ?_⟩
      change a 7 = (a 1 - a 0) * 10
      clear hbig hb45 hb50
      omega
    · refine ⟨12, ?_⟩
      change a 8 = (a 1 - a 0) * 12
      clear hbig hb50
      omega
  · change a 8 ≤ 15 * (a 1 - a 0)
    clear hb50
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_52 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (hstep5 : a 5 < a 6)
    (h1 : a 1 + a 2 = a 3)
    (h2 : a 1 + a 3 = a 4)
    (h3 : a 1 + a 4 = a 5)
    (hb45 : a 3 + a 8 = a 5 + a 7)
    (hb46 : a 1 + a 5 = a 2 + a 3)
    (hb47 : a 3 + a 7 ≠ a 5 + a 6)
    (hb50 : a 1 + a 8 = a 5 + a 6)
    (hb51 : a 1 + a 7 ≠ a 4 + a 5) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h4_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 8), (1, 5), (1, 7), (1, 8), (2, 4), (2,
    5), (2, 8), (3, 5), (3, 7), (3, 8), (4, 5), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 5), (2, 4)), ((0, 8), (1, 5)), ((0, 8), (1, 7)), ((0, 8), (2, 4)), ((0, 8), (2,
    5)), ((0, 8), (3, 5)), ((0, 8), (3, 7)), ((0, 8), (4, 5)), ((1, 5), (2, 4)), ((1, 7),
    (2, 4)), ((1, 7), (2, 5)), ((1, 7), (3, 5)), ((1, 7), (4, 5)), ((1, 8), (2, 4)), ((1,
    8), (2, 5)), ((1, 8), (3, 5)), ((1, 8), (3, 7)), ((1, 8), (4, 5)), ((2, 8), (3, 5)),
    ((2, 8), (3, 7)), ((2, 8), (4, 5)), ((3, 7), (4, 5)), ((3, 8), (4, 5))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 5 ≠ a 2 + a 4
    clear hzero hstep2 hstep4 hstep5 h1 h2 h3 hb45 hb47 hb50 hb51
    omega
  · change a 0 + a 8 ≠ a 1 + a 5
    clear hstep0 hstep2 h2 h3 hb45 hb47 hb51
    omega
  · change a 0 + a 8 ≠ a 1 + a 7
    clear hstep0 hstep2 hstep3 hstep5 h1 h3 hb46 hb47 hb50 hb51
    omega
  · change a 0 + a 8 ≠ a 2 + a 4
    clear hstep0 hstep2 h2 h3 hb45 hb46 hb47 hb51
    omega
  · change a 0 + a 8 ≠ a 2 + a 5
    clear hstep0 hstep2 h2 h3 hb45 hb46 hb47 hb51
    omega
  · change a 0 + a 8 ≠ a 3 + a 5
    clear hstep0 hstep2 hstep3 h1 h3 hb45 hb46 hb47 hb51
    omega
  · change a 0 + a 8 ≠ a 3 + a 7
    clear hzero hstep3 hstep4 hstep5 h1 h2 h3 hb47 hb50 hb51
    omega
  · change a 0 + a 8 ≠ a 4 + a 5
    clear hstep0 hstep2 hstep3 hstep4 h1 h2 hb45 hb46 hb47 hb51
    omega
  · change a 1 + a 5 ≠ a 2 + a 4
    clear hzero hstep0 hstep2 hstep4 hstep5 h1 h2 h3 hb45 hb47 hb50 hb51
    omega
  · change a 1 + a 7 ≠ a 2 + a 4
    clear hzero hstep0 hstep3 h1 h2 h3 hb46 hb47 hb51
    omega
  · change a 1 + a 7 ≠ a 2 + a 5
    clear hzero hstep0 hstep3 hstep4 h1 h2 h3 hb46 hb47 hb51
    omega
  · change a 1 + a 7 ≠ a 3 + a 5
    clear hzero hstep0 hstep2 hstep3 hstep4 h1 h2 h3 hb46 hb47 hb51
    omega
  · change a 1 + a 7 ≠ a 4 + a 5
    clear hzero hstep0 hstep2 hstep3 hstep4 hstep5 h1 h2 h3 hb45 hb46 hb47 hb50
    omega
  · change a 1 + a 8 ≠ a 2 + a 4
    clear hzero hstep0 h1 h2 h3 hb45 hb46 hb47 hb51
    omega
  · change a 1 + a 8 ≠ a 2 + a 5
    clear hzero hstep0 h1 h2 h3 hb45 hb46 hb47 hb51
    omega
  · change a 1 + a 8 ≠ a 3 + a 5
    clear hzero hstep0 hstep2 h1 h2 h3 hb45 hb46 hb47 hb51
    omega
  · change a 1 + a 8 ≠ a 3 + a 7
    clear hzero hstep0 hstep2 hstep3 hstep4 hstep5 h1 h2 h3 hb45 hb46 hb51
    omega
  · change a 1 + a 8 ≠ a 4 + a 5
    clear hzero hstep0 hstep2 hstep3 h1 h2 h3 hb45 hb46 hb47 hb51
    omega
  · change a 2 + a 8 ≠ a 3 + a 5
    clear hzero hstep0 hstep2 h1 h2 h3 hb45 hb47 hb51
    omega
  · change a 2 + a 8 ≠ a 3 + a 7
    clear hzero hstep0 hstep2 hstep3 hstep5 h3 hb46 hb47 hb50 hb51
    omega
  · change a 2 + a 8 ≠ a 4 + a 5
    clear hzero hstep0 hstep2 h1 h2 h3 hb45 hb47 hb51
    omega
  · change a 3 + a 7 ≠ a 4 + a 5
    clear hzero hstep0 hstep3 h1 h2 h3 hb47 hb51
    omega
  · change a 3 + a 8 ≠ a 4 + a 5
    clear hzero hstep0 h1 h2 h3 hb45 hb47 hb51
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_53 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hstep0 : a 0 < a 1)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (hstep5 : a 5 < a 6)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 = a 3)
    (h2 : a 1 + a 3 = a 4)
    (h3 : a 1 + a 4 = a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (hb45 : a 3 + a 8 = a 5 + a 7)
    (hb46 : a 1 + a 5 = a 2 + a 3)
    (hb47 : a 3 + a 7 ≠ a 5 + a 6)
    (hb50 : a 1 + a 8 ≠ a 5 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h4_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 5), (1, 8), (2, 4), (2, 5), (2, 6), (2,
    8), (3, 6), (3, 7), (3, 8), (4, 6), (4, 8), (5, 6), (5, 8), (6, 8), (7, 8)]
    [((0, 5), (2, 4)), ((1, 5), (2, 4)), ((1, 8), (2, 4)), ((1, 8), (2, 5)), ((1, 8), (2,
    6)), ((1, 8), (3, 6)), ((1, 8), (3, 7)), ((1, 8), (4, 6)), ((1, 8), (5, 6)), ((2, 8),
    (3, 6)), ((2, 8), (3, 7)), ((2, 8), (4, 6)), ((2, 8), (5, 6)), ((3, 7), (4, 6)), ((3,
    7), (5, 6)), ((3, 8), (4, 6)), ((3, 8), (5, 6)), ((4, 8), (5, 6))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 5 ≠ a 2 + a 4
    clear hstep2 hstep4 hstep5 hstep6 h1 h2 h3 h4 hb45 hb47 hb50
    omega
  · change a 1 + a 5 ≠ a 2 + a 4
    clear hstep0 hstep2 hstep4 hstep5 hstep6 h1 h2 h3 h4 hb45 hb47 hb50
    omega
  · change a 1 + a 8 ≠ a 2 + a 4
    clear hstep0 hstep2 hstep3 h1 h2 h3 h4 hb47 hb50
    omega
  · change a 1 + a 8 ≠ a 2 + a 5
    clear hstep0 hstep2 hstep3 hstep4 h1 h2 h3 h4 hb47 hb50
    omega
  · change a 1 + a 8 ≠ a 2 + a 6
    clear hstep0 hstep2 hstep3 hstep4 hstep5 h1 h2 h3 h4 hb47 hb50
    omega
  · change a 1 + a 8 ≠ a 3 + a 6
    clear hstep0 hstep2 hstep3 hstep4 hstep5 hstep6 h2 h3 hb47 hb50
    omega
  · change a 1 + a 8 ≠ a 3 + a 7
    clear hstep0 hstep3 hstep4 hstep5 hstep6 h1 h2 h3 h4 hb47 hb50
    omega
  · change a 1 + a 8 ≠ a 4 + a 6
    clear hstep0 hstep2 hstep3 hstep4 hstep5 hstep6 h2 h4 hb50
    omega
  · change a 1 + a 8 ≠ a 5 + a 6
    clear hstep0 hstep2 hstep3 hstep4 hstep5 hstep6 h1 h2 h3 h4 hb45 hb46 hb47
    omega
  · change a 2 + a 8 ≠ a 3 + a 6
    clear hstep0 hstep2 hstep3 hstep5 h3 h4 hb46 hb47 hb50
    omega
  · change a 2 + a 8 ≠ a 3 + a 7
    clear hstep0 hstep2 hstep3 hstep5 hstep6 h3 h4 hb46 hb47 hb50
    omega
  · change a 2 + a 8 ≠ a 4 + a 6
    clear hstep0 hstep2 hstep3 hstep4 hstep5 h2 h4 hb46 hb47 hb50
    omega
  · change a 2 + a 8 ≠ a 5 + a 6
    clear hstep0 hstep2 hstep3 hstep4 hstep5 hstep6 h2 h3 hb46 hb47 hb50
    omega
  · change a 3 + a 7 ≠ a 4 + a 6
    clear hstep0 hstep2 hstep3 hstep4 hstep5 hstep6 h1 h3 hb45 hb46 hb47 hb50
    omega
  · change a 3 + a 7 ≠ a 5 + a 6
    clear hstep0 hstep2 hstep3 hstep4 hstep5 hstep6 h1 h2 h3 h4 hb45 hb46 hb50
    omega
  · change a 3 + a 8 ≠ a 4 + a 6
    clear hstep0 hstep2 hstep3 hstep5 h1 h2 h3 h4 hb46 hb47 hb50
    omega
  · change a 3 + a 8 ≠ a 5 + a 6
    clear hstep0 hstep2 hstep3 hstep4 hstep5 h1 h2 h3 h4 hb46 hb47 hb50
    omega
  · change a 4 + a 8 ≠ a 5 + a 6
    clear hstep0 hstep2 hstep4 hstep5 h1 h2 h3 h4 hb46 hb47 hb50
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_54 (a : ℕ → ℕ) (A : Finset ℕ) (hcommon : ∀ d : ℕ, (∀ i : Fin 9, d ∣ a i.val) → d ∣ (1 : ℕ))
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep0 : a 0 < a 1)
    (h1 : a 1 + a 2 = a 3)
    (h2 : a 1 + a 3 = a 4)
    (h3 : a 1 + a 4 = a 5)
    (hb45 : a 3 + a 8 = a 5 + a 7)
    (hb52 : a 2 + a 7 = a 4 + a 6)
    (hb53 : a 3 + a 6 = a 4 + a 5)
    (hb54 : a 0 + a 7 = a 2 + a 4) :
    20 ≤ (restrictedSumset A).card := by
  exfalso
  apply oma_freiman_size9_h4_exclude_common_scale (d := a 1 - a 0) hcommon hbig
  · intro i
    fin_cases i
    · refine ⟨0, ?_⟩
      change a 0 = (a 1 - a 0) * 0
      clear hbig h1 h2 h3 hb45 hb52 hb53 hb54
      omega
    · refine ⟨1, ?_⟩
      change a 1 = (a 1 - a 0) * 1
      clear hbig h1 h2 h3 hb45 hb52 hb53 hb54
      omega
    · refine ⟨4, ?_⟩
      change a 2 = (a 1 - a 0) * 4
      clear hbig hb45
      omega
    · refine ⟨5, ?_⟩
      change a 3 = (a 1 - a 0) * 5
      clear hbig hb45
      omega
    · refine ⟨6, ?_⟩
      change a 4 = (a 1 - a 0) * 6
      clear hbig hb45
      omega
    · refine ⟨7, ?_⟩
      change a 5 = (a 1 - a 0) * 7
      clear hbig hb45
      omega
    · refine ⟨8, ?_⟩
      change a 6 = (a 1 - a 0) * 8
      clear hbig hb45
      omega
    · refine ⟨10, ?_⟩
      change a 7 = (a 1 - a 0) * 10
      clear hbig hb45
      omega
    · refine ⟨12, ?_⟩
      change a 8 = (a 1 - a 0) * 12
      clear hbig
      omega
  · change a 8 ≤ 15 * (a 1 - a 0)
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_55 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (hstep5 : a 5 < a 6)
    (h1 : a 1 + a 2 = a 3)
    (h2 : a 1 + a 3 = a 4)
    (h3 : a 1 + a 4 = a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (h5 : 3 * a 1 ≠ a 3)
    (hb45 : a 3 + a 8 = a 5 + a 7)
    (hb46 : a 1 + a 5 ≠ a 2 + a 3)
    (hb52 : a 2 + a 7 = a 4 + a 6)
    (hb53 : a 3 + a 6 = a 4 + a 5)
    (hb54 : a 0 + a 7 ≠ a 2 + a 4) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h4_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (1, 6), (2, 4), (2, 5), (2,
    6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 5), (2, 4)), ((0, 6), (2, 4)), ((0, 6), (2, 5)), ((0, 7), (1, 6)), ((0, 7), (2,
    4)), ((0, 7), (2, 5)), ((0, 7), (2, 6)), ((0, 7), (3, 6)), ((1, 6), (2, 4)), ((1, 6),
    (2, 5)), ((2, 7), (3, 6)), ((2, 8), (3, 6)), ((2, 8), (3, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 5 ≠ a 2 + a 4
    clear hstep3 hstep4 hstep5 h1 h2 h4 h5 hb45 hb46 hb52 hb53 hb54
    omega
  · change a 0 + a 6 ≠ a 2 + a 4
    clear hstep1 hstep3 hstep4 hstep5 h4 hb45 hb46 hb52 hb54
    omega
  · change a 0 + a 6 ≠ a 2 + a 5
    clear hstep3 hstep4 hstep5 h1 h3 h4 h5 hb45 hb46 hb52 hb54
    omega
  · change a 0 + a 7 ≠ a 1 + a 6
    clear hstep1 hstep3 hstep4 hstep5 h1 h2 h3 h5 hb45 hb46 hb52 hb53 hb54
    omega
  · change a 0 + a 7 ≠ a 2 + a 4
    clear hzero hstep1 hstep3 hstep4 hstep5 h1 h2 h3 h4 h5 hb45 hb46 hb52 hb53
    omega
  · change a 0 + a 7 ≠ a 2 + a 5
    clear hstep1 hstep3 hstep4 hstep5 h4 h5 hb45 hb54
    omega
  · change a 0 + a 7 ≠ a 2 + a 6
    clear hstep1 hstep3 hstep4 hstep5 h3 h4 hb45 hb46 hb53 hb54
    omega
  · change a 0 + a 7 ≠ a 3 + a 6
    clear hstep3 hstep4 hstep5 h1 h3 h4 h5 hb45 hb46 hb53 hb54
    omega
  · change a 1 + a 6 ≠ a 2 + a 4
    clear hzero hstep1 hstep3 hstep4 hstep5 h1 h2 h3 h4 h5 hb45 hb52 hb54
    omega
  · change a 1 + a 6 ≠ a 2 + a 5
    clear hzero hstep1 hstep3 hstep4 hstep5 h3 h4 hb45 hb46 hb52 hb54
    omega
  · change a 2 + a 7 ≠ a 3 + a 6
    clear hzero hstep1 hstep3 hstep4 h1 h2 h3 h4 h5 hb45 hb46 hb54
    omega
  · change a 2 + a 8 ≠ a 3 + a 6
    clear hzero hstep1 h1 h2 h3 h4 h5 hb46 hb54
    omega
  · change a 2 + a 8 ≠ a 3 + a 7
    clear hzero hstep1 hstep3 hstep5 h3 h4 h5 hb46 hb52 hb53 hb54
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_56 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (hstep5 : a 5 < a 6)
    (h1 : a 1 + a 2 = a 3)
    (h2 : a 1 + a 3 = a 4)
    (h3 : a 1 + a 4 = a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (h5 : 3 * a 1 ≠ a 3)
    (hb45 : a 3 + a 8 = a 5 + a 7)
    (hb46 : a 1 + a 5 ≠ a 2 + a 3)
    (hb52 : a 2 + a 7 = a 4 + a 6)
    (hb53 : a 3 + a 6 ≠ a 4 + a 5) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h4_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 6), (1,
    7), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 6), (1, 5)), ((0, 7), (1, 5)), ((0, 7), (1, 6)), ((0, 8), (1, 5)), ((0, 8), (1,
    6)), ((0, 8), (1, 7)), ((0, 8), (2, 7)), ((0, 8), (3, 7)), ((1, 8), (2, 7)), ((1, 8),
    (3, 7)), ((2, 8), (3, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 6 ≠ a 1 + a 5
    clear hstep1 hstep3 hstep4 hstep5 h1 h3 h4 h5 hb45 hb46 hb52
    omega
  · change a 0 + a 7 ≠ a 1 + a 5
    clear hstep1 hstep4 h2 h3 h4 h5 hb45 hb46 hb53
    omega
  · change a 0 + a 7 ≠ a 1 + a 6
    clear hstep1 hstep3 hstep4 hstep5 h1 h2 h3 h5 hb45 hb46 hb52 hb53
    omega
  · change a 0 + a 8 ≠ a 1 + a 5
    clear hstep1 h2 h3 h4 h5 hb46 hb53
    omega
  · change a 0 + a 8 ≠ a 1 + a 6
    clear hstep1 hstep5 h2 h3 h4 h5 hb46 hb53
    omega
  · change a 0 + a 8 ≠ a 1 + a 7
    clear hstep1 hstep3 hstep5 h1 h3 h4 h5 hb46 hb52 hb53
    omega
  · change a 0 + a 8 ≠ a 2 + a 7
    clear hstep1 hstep3 hstep4 hstep5 h4 hb46 hb52 hb53
    omega
  · change a 0 + a 8 ≠ a 3 + a 7
    clear hstep3 hstep4 hstep5 h4 h5 hb46 hb52 hb53
    omega
  · change a 1 + a 8 ≠ a 2 + a 7
    clear hzero hstep1 hstep3 hstep4 hstep5 h1 h2 h3 h4 h5 hb52 hb53
    omega
  · change a 1 + a 8 ≠ a 3 + a 7
    clear hzero hstep1 hstep3 hstep4 hstep5 h1 h4 hb46 hb52 hb53
    omega
  · change a 2 + a 8 ≠ a 3 + a 7
    clear hzero hstep1 hstep3 hstep5 h3 h4 h5 hb46 hb52 hb53
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_57 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep4 : a 4 < a 5)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 = a 3)
    (h2 : a 1 + a 3 = a 4)
    (h3 : a 1 + a 4 = a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (h5 : 3 * a 1 ≠ a 3)
    (hb45 : a 3 + a 8 = a 5 + a 7)
    (hb46 : a 1 + a 5 ≠ a 2 + a 3)
    (hb52 : a 2 + a 7 ≠ a 4 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h4_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 5), (2, 3), (2, 4), (2, 5), (2, 6), (2,
    7), (2, 8), (3, 6), (3, 7), (3, 8), (4, 6), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (2, 3)), ((0, 5), (2, 3)), ((0, 5), (2, 4)), ((1, 5), (2, 3)), ((1, 5), (2,
    4)), ((2, 7), (3, 6)), ((2, 7), (4, 6)), ((2, 8), (3, 6)), ((2, 8), (3, 7)), ((2, 8),
    (4, 6)), ((3, 7), (4, 6)), ((3, 8), (4, 6))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 2 + a 3
    clear hstep4 hstep6 h1 h3 h4 h5 hb45 hb46 hb52
    omega
  · change a 0 + a 5 ≠ a 2 + a 3
    clear hstep1 hstep4 hstep6 h4 hb45 hb46 hb52
    omega
  · change a 0 + a 5 ≠ a 2 + a 4
    clear hstep4 hstep6 h1 h2 h4 h5 hb45 hb46 hb52
    omega
  · change a 1 + a 5 ≠ a 2 + a 3
    clear hzero hstep1 hstep4 hstep6 h1 h2 h3 h4 h5 hb45 hb52
    omega
  · change a 1 + a 5 ≠ a 2 + a 4
    clear hzero hstep1 hstep4 hstep6 h2 h4 hb45 hb46 hb52
    omega
  · change a 2 + a 7 ≠ a 3 + a 6
    clear hzero hstep1 hstep4 hstep6 h2 h3 h5 hb45 hb46 hb52
    omega
  · change a 2 + a 7 ≠ a 4 + a 6
    clear hzero hstep1 hstep4 hstep6 h1 h2 h3 h4 h5 hb45 hb46
    omega
  · change a 2 + a 8 ≠ a 3 + a 6
    clear hzero hstep1 h3 h4 h5 hb46 hb52
    omega
  · change a 2 + a 8 ≠ a 3 + a 7
    clear hzero hstep1 hstep6 h3 h4 h5 hb46 hb52
    omega
  · change a 2 + a 8 ≠ a 4 + a 6
    clear hzero hstep1 hstep4 h2 h4 h5 hb46 hb52
    omega
  · change a 3 + a 7 ≠ a 4 + a 6
    clear hzero hstep1 hstep4 hstep6 h1 h3 h5 hb45 hb46 hb52
    omega
  · change a 3 + a 8 ≠ a 4 + a 6
    clear hzero hstep1 h1 h2 h3 h4 h5 hb46 hb52
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_58 (a : ℕ → ℕ) (A : Finset ℕ) (hcommon : ∀ d : ℕ, (∀ i : Fin 9, d ∣ a i.val) → d ∣ (1 : ℕ))
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep0 : a 0 < a 1)
    (h1 : a 1 + a 2 = a 3)
    (h2 : a 1 + a 3 = a 4)
    (h3 : a 1 + a 4 = a 5)
    (hb55 : a 1 + a 5 = a 2 + a 3)
    (hb56 : a 1 + a 6 = a 2 + a 4)
    (hb57 : a 2 + a 7 = a 4 + a 6)
    (hb58 : a 3 + a 8 = a 6 + a 7) :
    20 ≤ (restrictedSumset A).card := by
  exfalso
  apply oma_freiman_size9_h4_exclude_common_scale (d := a 1 - a 0) hcommon hbig
  · intro i
    fin_cases i
    · refine ⟨0, ?_⟩
      change a 0 = (a 1 - a 0) * 0
      clear hbig h1 h2 h3 hb55 hb56 hb57 hb58
      omega
    · refine ⟨1, ?_⟩
      change a 1 = (a 1 - a 0) * 1
      clear hbig h1 h2 h3 hb55 hb56 hb57 hb58
      omega
    · refine ⟨3, ?_⟩
      change a 2 = (a 1 - a 0) * 3
      clear hbig h1 hb56 hb57 hb58
      omega
    · refine ⟨4, ?_⟩
      change a 3 = (a 1 - a 0) * 4
      clear hbig hb56 hb57 hb58
      omega
    · refine ⟨5, ?_⟩
      change a 4 = (a 1 - a 0) * 5
      clear hbig hb56 hb57 hb58
      omega
    · refine ⟨6, ?_⟩
      change a 5 = (a 1 - a 0) * 6
      clear hbig hb56 hb57 hb58
      omega
    · refine ⟨7, ?_⟩
      change a 6 = (a 1 - a 0) * 7
      clear hbig hb57 hb58
      omega
    · refine ⟨9, ?_⟩
      change a 7 = (a 1 - a 0) * 9
      clear hbig hb58
      omega
    · refine ⟨12, ?_⟩
      change a 8 = (a 1 - a 0) * 12
      clear hbig
      omega
  · change a 8 ≤ 15 * (a 1 - a 0)
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_59 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (h2 : a 1 + a 3 = a 4)
    (h3 : a 1 + a 4 = a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (hb31 : a 4 + a 8 ≠ a 5 + a 7)
    (hb45 : a 3 + a 8 ≠ a 5 + a 7)
    (hb55 : a 1 + a 5 = a 2 + a 3)
    (hb56 : a 1 + a 6 = a 2 + a 4)
    (hb57 : a 2 + a 7 = a 4 + a 6)
    (hb58 : a 3 + a 8 ≠ a 6 + a 7) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h4_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (1, 6), (1, 7), (2, 7), (3,
    6), (3, 7), (3, 8), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    [((0, 7), (1, 6)), ((0, 7), (3, 6)), ((1, 7), (3, 6)), ((2, 7), (3, 6)), ((3, 8), (4,
    7)), ((3, 8), (5, 7)), ((3, 8), (6, 7)), ((4, 8), (5, 7)), ((4, 8), (6, 7)), ((5, 8),
    (6, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 7 ≠ a 1 + a 6
    clear hstep0 hstep3 hstep4 h2 h3 hb31 hb45 hb55 hb56 hb57 hb58
    omega
  · change a 0 + a 7 ≠ a 3 + a 6
    clear hzero hstep3 h2 h3 h4 hb31 hb45 hb56 hb58
    omega
  · change a 1 + a 7 ≠ a 3 + a 6
    clear hzero hstep0 hstep3 h2 h3 h4 hb31 hb45 hb56 hb58
    omega
  · change a 2 + a 7 ≠ a 3 + a 6
    clear hzero hstep0 hstep4 h2 h3 h4 hb31 hb45 hb55 hb56 hb58
    omega
  · change a 3 + a 8 ≠ a 4 + a 7
    clear hzero hstep0 hstep3 hstep4 h4 hb45 hb55 hb56 hb57 hb58
    omega
  · change a 3 + a 8 ≠ a 5 + a 7
    clear hzero hstep0 hstep3 hstep4 h2 h3 h4 hb31 hb55 hb56 hb57 hb58
    omega
  · change a 3 + a 8 ≠ a 6 + a 7
    clear hzero hstep0 hstep3 hstep4 h2 h3 h4 hb31 hb45 hb55 hb56 hb57
    omega
  · change a 4 + a 8 ≠ a 5 + a 7
    clear hzero hstep0 hstep3 hstep4 h2 h3 h4 hb45 hb55 hb56 hb57 hb58
    omega
  · change a 4 + a 8 ≠ a 6 + a 7
    clear hzero hstep0 hstep3 hstep4 h2 h3 h4 hb31 hb57 hb58
    omega
  · change a 5 + a 8 ≠ a 6 + a 7
    clear hzero hstep0 hstep3 hstep4 h4 hb45 hb57 hb58
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_60 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hstep0 : a 0 < a 1)
    (hstep4 : a 4 < a 5)
    (h1 : a 1 + a 2 = a 3)
    (h2 : a 1 + a 3 = a 4)
    (h3 : a 1 + a 4 = a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (hb31 : a 4 + a 8 ≠ a 5 + a 7)
    (hb45 : a 3 + a 8 ≠ a 5 + a 7)
    (hb55 : a 1 + a 5 = a 2 + a 3)
    (hb56 : a 1 + a 6 = a 2 + a 4)
    (hb57 : a 2 + a 7 ≠ a 4 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h4_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 6), (2, 5), (2, 6), (2, 7), (3,
    6), (3, 7), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    [((0, 6), (2, 5)), ((1, 6), (2, 5)), ((2, 7), (3, 6)), ((2, 7), (4, 6)), ((3, 7), (4,
    6)), ((4, 8), (5, 7)), ((4, 8), (6, 7)), ((5, 8), (6, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 6 ≠ a 2 + a 5
    clear h1 h2 h3 h4 hb31 hb45 hb55 hb57
    omega
  · change a 1 + a 6 ≠ a 2 + a 5
    clear hstep0 h1 h2 h3 h4 hb31 hb45 hb55 hb57
    omega
  · change a 2 + a 7 ≠ a 3 + a 6
    clear hstep0 hstep4 h2 h3 hb31 hb45 hb55 hb56 hb57
    omega
  · change a 2 + a 7 ≠ a 4 + a 6
    clear hstep0 hstep4 h1 h2 h3 h4 hb31 hb45 hb55 hb56
    omega
  · change a 3 + a 7 ≠ a 4 + a 6
    clear hstep0 hstep4 h1 h3 hb31 hb45 hb55 hb56 hb57
    omega
  · change a 4 + a 8 ≠ a 5 + a 7
    clear hstep0 hstep4 h1 h2 h3 h4 hb45 hb55 hb56 hb57
    omega
  · change a 4 + a 8 ≠ a 6 + a 7
    clear hstep0 hstep4 h1 h2 h3 h4 hb31 hb57
    omega
  · change a 5 + a 8 ≠ a 6 + a 7
    clear hstep0 hstep4 h1 h4 hb45 hb57
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_61 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep2 : a 2 < a 3)
    (hstep4 : a 4 < a 5)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 = a 3)
    (h2 : a 1 + a 3 = a 4)
    (h3 : a 1 + a 4 = a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (hb31 : a 4 + a 8 ≠ a 5 + a 7)
    (hb45 : a 3 + a 8 ≠ a 5 + a 7)
    (hb55 : a 1 + a 5 = a 2 + a 3)
    (hb59 : a 1 + a 6 = a 2 + a 5) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h4_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 5), (1, 6), (2, 6), (2, 7), (3,
    5), (3, 6), (3, 7), (3, 8), (4, 7), (4, 8), (5, 7), (5, 8), (6, 8), (7, 8)]
    [((0, 6), (1, 5)), ((0, 6), (3, 5)), ((1, 6), (3, 5)), ((2, 6), (3, 5)), ((2, 7), (3,
    5)), ((2, 7), (3, 6)), ((3, 8), (4, 7)), ((3, 8), (5, 7)), ((4, 8), (5, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 6 ≠ a 1 + a 5
    clear hstep0 hstep2 hstep6 h1 h3 h4 hb31 hb45
    omega
  · change a 0 + a 6 ≠ a 3 + a 5
    clear hzero hstep4 hstep6 h1 h2 h3 h4 hb31 hb45 hb55
    omega
  · change a 1 + a 6 ≠ a 3 + a 5
    clear hzero hstep0 hstep4 hstep6 h1 h2 h3 h4 hb31 hb45 hb55
    omega
  · change a 2 + a 6 ≠ a 3 + a 5
    clear hzero hstep0 hstep2 hstep6 h3 h4 hb31 hb45
    omega
  · change a 2 + a 7 ≠ a 3 + a 5
    clear hzero hstep0 hstep2 h3 h4 hb31 hb45
    omega
  · change a 2 + a 7 ≠ a 3 + a 6
    clear hzero hstep0 hstep2 hstep4 hstep6 h2 h3 hb31 hb45 hb55 hb59
    omega
  · change a 3 + a 8 ≠ a 4 + a 7
    clear hzero hstep0 hstep2 hstep4 hstep6 h1 h4 hb45 hb55 hb59
    omega
  · change a 3 + a 8 ≠ a 5 + a 7
    clear hzero hstep0 hstep2 hstep4 hstep6 h1 h2 h3 h4 hb31 hb55 hb59
    omega
  · change a 4 + a 8 ≠ a 5 + a 7
    clear hzero hstep0 hstep2 hstep4 hstep6 h1 h2 h3 h4 hb45 hb55 hb59
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_62 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hstep0 : a 0 < a 1)
    (hstep3 : a 3 < a 4)
    (h1 : a 1 + a 2 = a 3)
    (h2 : a 1 + a 3 = a 4)
    (h3 : a 1 + a 4 = a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (hb31 : a 4 + a 8 ≠ a 5 + a 7)
    (hb45 : a 3 + a 8 ≠ a 5 + a 7)
    (hb55 : a 1 + a 5 = a 2 + a 3)
    (hb56 : a 1 + a 6 ≠ a 2 + a 4)
    (hb59 : a 1 + a 6 ≠ a 2 + a 5) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h4_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (2,
    7), (3, 6), (3, 7), (3, 8), (4, 7), (4, 8), (5, 7), (5, 8), (6, 8), (7, 8)]
    [((0, 5), (2, 4)), ((1, 5), (2, 4)), ((1, 6), (2, 4)), ((1, 6), (2, 5)), ((2, 7), (3,
    6)), ((3, 8), (4, 7)), ((3, 8), (5, 7)), ((4, 8), (5, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 5 ≠ a 2 + a 4
    clear h1 h2 h3 h4 hb31 hb45 hb56 hb59
    omega
  · change a 1 + a 5 ≠ a 2 + a 4
    clear hstep0 h1 h2 h3 h4 hb31 hb45 hb56 hb59
    omega
  · change a 1 + a 6 ≠ a 2 + a 4
    clear hstep0 hstep3 h1 h2 h3 h4 hb31 hb45 hb55 hb59
    omega
  · change a 1 + a 6 ≠ a 2 + a 5
    clear hstep0 hstep3 h1 h2 h3 h4 hb31 hb45 hb55 hb56
    omega
  · change a 2 + a 7 ≠ a 3 + a 6
    clear hstep0 hstep3 h2 h3 hb31 hb45 hb55 hb56 hb59
    omega
  · change a 3 + a 8 ≠ a 4 + a 7
    clear hstep0 hstep3 h1 h4 hb45 hb55 hb56 hb59
    omega
  · change a 3 + a 8 ≠ a 5 + a 7
    clear hstep0 hstep3 h1 h2 h3 h4 hb31 hb55 hb56 hb59
    omega
  · change a 4 + a 8 ≠ a 5 + a 7
    clear hstep0 hstep3 h1 h2 h3 h4 hb45 hb55 hb56 hb59
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_63 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (h1 : a 1 + a 2 = a 3)
    (h2 : a 1 + a 3 = a 4)
    (h3 : a 1 + a 4 = a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (h5 : 3 * a 1 ≠ a 3)
    (hb31 : a 4 + a 8 ≠ a 5 + a 7)
    (hb45 : a 3 + a 8 ≠ a 5 + a 7)
    (hb55 : a 1 + a 5 ≠ a 2 + a 3) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h4_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 5), (2, 3), (2, 4), (2, 5), (2, 6), (2,
    7), (3, 6), (3, 7), (3, 8), (4, 7), (4, 8), (5, 7), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (2, 3)), ((0, 5), (2, 3)), ((0, 5), (2, 4)), ((1, 5), (2, 3)), ((1, 5), (2,
    4)), ((2, 7), (3, 6)), ((3, 8), (4, 7)), ((3, 8), (5, 7)), ((4, 8), (5, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 2 + a 3
    clear h1 h3 h4 h5 hb31 hb45 hb55
    omega
  · change a 0 + a 5 ≠ a 2 + a 3
    clear hstep1 h4 hb31 hb45 hb55
    omega
  · change a 0 + a 5 ≠ a 2 + a 4
    clear h1 h2 h4 h5 hb31 hb45 hb55
    omega
  · change a 1 + a 5 ≠ a 2 + a 3
    clear hzero hstep1 h1 h2 h3 h4 h5 hb31 hb45
    omega
  · change a 1 + a 5 ≠ a 2 + a 4
    clear hzero hstep1 h2 h4 hb31 hb45 hb55
    omega
  · change a 2 + a 7 ≠ a 3 + a 6
    clear hzero hstep1 h2 h3 h5 hb31 hb45 hb55
    omega
  · change a 3 + a 8 ≠ a 4 + a 7
    clear hzero hstep1 h1 h4 h5 hb45 hb55
    omega
  · change a 3 + a 8 ≠ a 5 + a 7
    clear hzero hstep1 h1 h2 h3 h4 h5 hb31 hb55
    omega
  · change a 4 + a 8 ≠ a 5 + a 7
    clear hzero hstep1 h1 h2 h3 h4 h5 hb45 hb55
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_64 (a : ℕ → ℕ) (A : Finset ℕ) (hcommon : ∀ d : ℕ, (∀ i : Fin 9, d ∣ a i.val) → d ∣ (1 : ℕ))
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep1 : a 1 < a 2)
    (h2 : a 1 + a 3 = a 4)
    (hb60 : a 4 + a 8 = a 5 + a 7)
    (hb61 : a 5 + a 8 = a 6 + a 7)
    (hb62 : a 1 + a 6 = a 2 + a 5)
    (hb63 : a 0 + a 6 = a 1 + a 4)
    (hb64 : a 2 + a 6 = a 3 + a 5)
    (hb65 : a 1 + a 8 = a 3 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  exfalso
  apply oma_freiman_size9_h4_exclude_common_scale (d := a 2 - a 1) hcommon hbig
  · intro i
    fin_cases i
    · refine ⟨0, ?_⟩
      change a 0 = (a 2 - a 1) * 0
      clear hbig h2 hb60 hb61 hb62 hb63 hb64 hb65
      omega
    · refine ⟨2, ?_⟩
      change a 1 = (a 2 - a 1) * 2
      clear hbig h2 hb64 hb65
      omega
    · refine ⟨3, ?_⟩
      change a 2 = (a 2 - a 1) * 3
      clear hbig h2 hb64 hb65
      omega
    · refine ⟨4, ?_⟩
      change a 3 = (a 2 - a 1) * 4
      clear hbig h2 hb65
      omega
    · refine ⟨6, ?_⟩
      change a 4 = (a 2 - a 1) * 6
      clear hbig hb65
      omega
    · refine ⟨7, ?_⟩
      change a 5 = (a 2 - a 1) * 7
      clear hbig hb65
      omega
    · refine ⟨8, ?_⟩
      change a 6 = (a 2 - a 1) * 8
      clear hbig hb65
      omega
    · refine ⟨9, ?_⟩
      change a 7 = (a 2 - a 1) * 9
      clear hbig
      omega
    · refine ⟨10, ?_⟩
      change a 8 = (a 2 - a 1) * 10
      clear hbig
      omega
  · change a 8 ≤ 15 * (a 2 - a 1)
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_65 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep5 : a 5 < a 6)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 = a 4)
    (h4 : a 1 + a 6 ≠ a 7)
    (hb60 : a 4 + a 8 = a 5 + a 7)
    (hb61 : a 5 + a 8 = a 6 + a 7)
    (hb62 : a 1 + a 6 = a 2 + a 5)
    (hb63 : a 0 + a 6 = a 1 + a 4)
    (hb64 : a 2 + a 6 = a 3 + a 5)
    (hb65 : a 1 + a 8 ≠ a 3 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h4_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 5), (1, 6), (2, 6), (2,
    8), (3, 6), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 5), (1, 2)), ((0, 6), (1, 2)), ((0, 6), (1,
    5)), ((0, 6), (4, 5)), ((1, 6), (4, 5)), ((2, 6), (4, 5)), ((2, 8), (3, 6)), ((2, 8),
    (4, 5)), ((2, 8), (4, 6)), ((2, 8), (4, 7)), ((3, 6), (4, 5)), ((3, 8), (4, 5)), ((3,
    8), (4, 6)), ((3, 8), (4, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear hstep0 hstep1 hstep2 hstep3 hstep5 hstep6 h2 h4 hb60 hb61 hb62 hb63 hb64 hb65
    omega
  · change a 0 + a 4 ≠ a 1 + a 2
    clear hstep1 hstep2 hstep3 hstep5 hstep6 h1 h4 hb62 hb65
    omega
  · change a 0 + a 5 ≠ a 1 + a 2
    clear hzero hstep0 hstep1 hstep2 hstep5 hstep6 h1 h2 h4 hb60 hb61 hb62 hb65
    omega
  · change a 0 + a 6 ≠ a 1 + a 2
    clear hzero hstep1 hstep2 hstep5 hstep6 h1 h2 h4 hb62 hb65
    omega
  · change a 0 + a 6 ≠ a 1 + a 5
    clear hzero hstep0 hstep1 hstep2 hstep3 hstep6 h1 h2 h4 hb62 hb64 hb65
    omega
  · change a 0 + a 6 ≠ a 4 + a 5
    clear hzero hstep0 hstep6 h1 h2 h4 hb62 hb64 hb65
    omega
  · change a 1 + a 6 ≠ a 4 + a 5
    clear hzero hstep0 hstep1 hstep5 hstep6 h1 h2 h4 hb60 hb61 hb63 hb64 hb65
    omega
  · change a 2 + a 6 ≠ a 4 + a 5
    clear hzero hstep0 hstep1 hstep2 hstep5 hstep6 h1 h2 h4 hb60 hb61 hb62 hb63 hb65
    omega
  · change a 2 + a 8 ≠ a 3 + a 6
    clear hzero hstep0 hstep1 hstep2 hstep3 hstep5 h1 h2 h4 hb60 hb62 hb63 hb65
    omega
  · change a 2 + a 8 ≠ a 4 + a 5
    clear hstep0 hstep1 hstep2 hstep3 hstep5 hstep6 h1 h4 hb64
    omega
  · change a 2 + a 8 ≠ a 4 + a 6
    clear hzero hstep0 hstep1 hstep2 hstep3 hstep5 hstep6 h1 hb60 hb62 hb63 hb65
    omega
  · change a 2 + a 8 ≠ a 4 + a 7
    clear hzero hstep0 hstep1 hstep2 hstep5 hstep6 h1 h2 h4 hb60 hb62 hb63 hb65
    omega
  · change a 3 + a 6 ≠ a 4 + a 5
    clear hstep0 hstep1 hstep2 hstep3 hstep6 h1 h4 hb62 hb64 hb65
    omega
  · change a 3 + a 8 ≠ a 4 + a 5
    clear hstep0 hstep1 hstep2 hstep3 hstep5 h1 h4 hb61 hb62 hb64 hb65
    omega
  · change a 3 + a 8 ≠ a 4 + a 6
    clear hstep0 hstep1 hstep2 hstep3 hstep5 hstep6 h1 h4
    omega
  · change a 3 + a 8 ≠ a 4 + a 7
    clear hstep1 hstep2 hstep3 hstep5 hstep6 h1 h4 hb62 hb64 hb65
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_66 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 = a 4)
    (hb60 : a 4 + a 8 = a 5 + a 7)
    (hb61 : a 5 + a 8 = a 6 + a 7)
    (hb62 : a 1 + a 6 = a 2 + a 5)
    (hb63 : a 0 + a 6 = a 1 + a 4)
    (hb64 : a 2 + a 6 ≠ a 3 + a 5) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h4_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 5), (1, 6), (2, 6), (3,
    4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 7), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 5), (1, 2)), ((0, 5), (3, 4)), ((0, 6), (1,
    2)), ((0, 6), (1, 5)), ((0, 6), (3, 4)), ((0, 6), (3, 5)), ((1, 5), (3, 4)), ((1, 6),
    (3, 4)), ((1, 6), (3, 5)), ((2, 6), (3, 4)), ((2, 6), (3, 5)), ((3, 8), (4, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear hstep0 hstep2 hstep3 h2 hb60 hb61 hb62 hb63 hb64
    omega
  · change a 0 + a 4 ≠ a 1 + a 2
    clear hstep0 hstep3 h1 hb60 hb61 hb62 hb63 hb64
    omega
  · change a 0 + a 5 ≠ a 1 + a 2
    clear hstep3 h1 hb62 hb64
    omega
  · change a 0 + a 5 ≠ a 3 + a 4
    clear hzero hstep3 h1 h2 hb63 hb64
    omega
  · change a 0 + a 6 ≠ a 1 + a 2
    clear hzero hstep0 h1 h2 hb60 hb61 hb62 hb64
    omega
  · change a 0 + a 6 ≠ a 1 + a 5
    clear hzero hstep2 hstep3 h1 h2 hb62 hb64
    omega
  · change a 0 + a 6 ≠ a 3 + a 4
    clear hzero hstep3 h1 h2 hb64
    omega
  · change a 0 + a 6 ≠ a 3 + a 5
    clear hzero hstep3 h1 h2 hb60 hb61 hb63 hb64
    omega
  · change a 1 + a 5 ≠ a 3 + a 4
    clear hzero hstep0 hstep3 h1 h2 hb63 hb64
    omega
  · change a 1 + a 6 ≠ a 3 + a 4
    clear hzero hstep0 hstep2 hstep3 h1 h2 hb63
    omega
  · change a 1 + a 6 ≠ a 3 + a 5
    clear hzero hstep0 hstep3 h1 h2 hb60 hb61 hb63 hb64
    omega
  · change a 2 + a 6 ≠ a 3 + a 4
    clear hstep0 hstep2 hstep3 h2 hb60 hb61 hb62 hb64
    omega
  · change a 2 + a 6 ≠ a 3 + a 5
    clear hzero hstep0 hstep2 hstep3 h1 h2 hb60 hb61 hb62 hb63
    omega
  · change a 3 + a 8 ≠ a 4 + a 7
    clear hstep2 hstep3 h1 hb62 hb64
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_67 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 = a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (hb60 : a 4 + a 8 = a 5 + a 7)
    (hb61 : a 5 + a 8 = a 6 + a 7)
    (hb62 : a 1 + a 6 = a 2 + a 5)
    (hb63 : a 0 + a 6 ≠ a 1 + a 4)
    (hb66 : a 1 + a 8 = a 3 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h4_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 4), (1, 5), (1, 6), (1,
    7), (1, 8), (2, 8), (4, 5), (4, 6), (4, 8), (5, 6), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 5), (1, 2)), ((0, 5), (1, 4)), ((0, 6), (1,
    2)), ((0, 6), (1, 4)), ((0, 6), (1, 5)), ((0, 6), (4, 5)), ((1, 6), (4, 5)), ((1, 7),
    (4, 5)), ((1, 7), (4, 6)), ((1, 7), (5, 6)), ((1, 8), (4, 5)), ((1, 8), (4, 6)), ((1,
    8), (5, 6)), ((2, 8), (4, 5)), ((2, 8), (4, 6)), ((2, 8), (5, 6)), ((4, 8), (5, 6))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear hstep0 hstep1 hstep2 hstep3 hstep6 h2 h3 hb60 hb61 hb62 hb63 hb66
    omega
  · change a 0 + a 4 ≠ a 1 + a 2
    clear hstep0 hstep1 hstep3 hstep6 h1 h3 hb60 hb61 hb62 hb63 hb66
    omega
  · change a 0 + a 5 ≠ a 1 + a 2
    clear hstep0 hstep3 hstep6 h1 h3 hb63 hb66
    omega
  · change a 0 + a 5 ≠ a 1 + a 4
    clear hstep0 hstep1 hstep2 hstep3 hstep6 h1 h2 hb60 hb61 hb62 hb63 hb66
    omega
  · change a 0 + a 6 ≠ a 1 + a 2
    clear hstep0 hstep3 hstep6 h1 h3 hb63 hb66
    omega
  · change a 0 + a 6 ≠ a 1 + a 4
    clear hzero hstep0 hstep1 hstep2 hstep3 hstep6 h1 h2 h3 hb60 hb61 hb62 hb66
    omega
  · change a 0 + a 6 ≠ a 1 + a 5
    clear hstep0 hstep1 hstep2 hstep3 hstep6 h1 h2 hb62 hb63 hb66
    omega
  · change a 0 + a 6 ≠ a 4 + a 5
    clear hzero hstep1 hstep6 h1 h2 h3 hb60 hb61 hb63 hb66
    omega
  · change a 1 + a 6 ≠ a 4 + a 5
    clear hzero hstep0 hstep1 hstep6 h1 h2 h3 hb60 hb61 hb63 hb66
    omega
  · change a 1 + a 7 ≠ a 4 + a 5
    clear hzero hstep0 hstep1 hstep2 hstep6 h1 h2 h3 hb60 hb62 hb63
    omega
  · change a 1 + a 7 ≠ a 4 + a 6
    clear hzero hstep0 hstep2 hstep6 h1 h2 h3 hb60 hb63
    omega
  · change a 1 + a 7 ≠ a 5 + a 6
    clear hzero hstep0 hstep2 hstep6 h1 h2 h3 hb63
    omega
  · change a 1 + a 8 ≠ a 4 + a 5
    clear hzero hstep0 hstep1 hstep2 hstep3 hstep6 h1 hb62 hb63
    omega
  · change a 1 + a 8 ≠ a 4 + a 6
    clear hzero hstep0 hstep1 hstep2 hstep6 h1 h2 h3 hb60 hb61 hb62 hb63
    omega
  · change a 1 + a 8 ≠ a 5 + a 6
    clear hzero hstep0 hstep2 hstep6 h1 h2 h3 hb63
    omega
  · change a 2 + a 8 ≠ a 4 + a 5
    clear hstep0 hstep1 hstep2 hstep3 hstep6 h1 h3
    omega
  · change a 2 + a 8 ≠ a 4 + a 6
    clear hzero hstep0 hstep1 hstep2 hstep3 hstep6 h1 hb63
    omega
  · change a 2 + a 8 ≠ a 5 + a 6
    clear hzero hstep0 hstep1 hstep2 hstep6 h1 h2 h3 hb63
    omega
  · change a 4 + a 8 ≠ a 5 + a 6
    clear hzero hstep0 hstep1 hstep2 hstep3 h1 h2 h3 hb61 hb62 hb63 hb66
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_68 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 = a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (hb60 : a 4 + a 8 = a 5 + a 7)
    (hb61 : a 5 + a 8 = a 6 + a 7)
    (hb62 : a 1 + a 6 = a 2 + a 5)
    (hb63 : a 0 + a 6 ≠ a 1 + a 4)
    (hb66 : a 1 + a 8 ≠ a 3 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h4_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 4), (1, 5), (1, 6), (1,
    8), (2, 6), (3, 6), (3, 7), (3, 8), (4, 7), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 5), (1, 2)), ((0, 5), (1, 4)), ((0, 6), (1,
    2)), ((0, 6), (1, 4)), ((0, 6), (1, 5)), ((1, 8), (2, 6)), ((1, 8), (3, 6)), ((1, 8),
    (3, 7)), ((1, 8), (4, 7)), ((3, 8), (4, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear hstep1 hstep2 hstep3 hstep6 h2 h3 hb60 hb61 hb62 hb63 hb66
    omega
  · change a 0 + a 4 ≠ a 1 + a 2
    clear hstep1 hstep3 hstep6 h1 h3 hb60 hb61 hb62 hb63 hb66
    omega
  · change a 0 + a 5 ≠ a 1 + a 2
    clear hstep3 hstep6 h1 h3 hb63 hb66
    omega
  · change a 0 + a 5 ≠ a 1 + a 4
    clear hstep1 hstep2 hstep3 hstep6 h1 h2 hb60 hb61 hb62 hb63 hb66
    omega
  · change a 0 + a 6 ≠ a 1 + a 2
    clear hstep3 hstep6 h1 h3 hb63 hb66
    omega
  · change a 0 + a 6 ≠ a 1 + a 4
    clear hzero hstep1 hstep2 hstep3 hstep6 h1 h2 h3 hb60 hb61 hb62 hb66
    omega
  · change a 0 + a 6 ≠ a 1 + a 5
    clear hstep1 hstep2 hstep3 hstep6 h1 h2 hb62 hb63 hb66
    omega
  · change a 1 + a 8 ≠ a 2 + a 6
    clear hzero hstep1 hstep2 hstep3 h1 h2 h3 hb60 hb63 hb66
    omega
  · change a 1 + a 8 ≠ a 3 + a 6
    clear hzero hstep1 hstep2 hstep3 hstep6 h1 h2 h3 hb60 hb61 hb62 hb63
    omega
  · change a 1 + a 8 ≠ a 3 + a 7
    clear hzero hstep1 hstep3 hstep6 h1 h2 h3 hb60 hb63 hb66
    omega
  · change a 1 + a 8 ≠ a 4 + a 7
    clear hzero hstep1 hstep6 h1 h2 h3 hb60 hb63 hb66
    omega
  · change a 3 + a 8 ≠ a 4 + a 7
    clear hzero hstep1 hstep2 hstep3 hstep6 h1 hb61 hb62 hb63 hb66
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_69 (a : ℕ → ℕ) (A : Finset ℕ) (hcommon : ∀ d : ℕ, (∀ i : Fin 9, d ∣ a i.val) → d ∣ (1 : ℕ))
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep2 : a 2 < a 3)
    (h2 : a 1 + a 3 = a 4)
    (hb60 : a 4 + a 8 = a 5 + a 7)
    (hb61 : a 5 + a 8 = a 6 + a 7)
    (hb67 : a 2 + a 7 = a 3 + a 6)
    (hb68 : a 3 + a 8 = a 4 + a 6)
    (hb69 : a 4 + a 7 = a 5 + a 6)
    (hb70 : a 0 + a 8 = a 2 + a 4) :
    20 ≤ (restrictedSumset A).card := by
  exfalso
  apply oma_freiman_size9_h4_exclude_common_scale (d := a 3 - a 2) hcommon hbig
  · intro i
    fin_cases i
    · refine ⟨0, ?_⟩
      change a 0 = (a 3 - a 2) * 0
      clear hbig h2 hb60 hb61 hb67 hb68 hb69 hb70
      omega
    · refine ⟨2, ?_⟩
      change a 1 = (a 3 - a 2) * 2
      clear hzero hbig hb61 hb70
      omega
    · refine ⟨4, ?_⟩
      change a 2 = (a 3 - a 2) * 4
      clear hbig h2 hb68
      omega
    · refine ⟨5, ?_⟩
      change a 3 = (a 3 - a 2) * 5
      clear hbig h2 hb68
      omega
    · refine ⟨7, ?_⟩
      change a 4 = (a 3 - a 2) * 7
      clear hbig h2
      omega
    · refine ⟨8, ?_⟩
      change a 5 = (a 3 - a 2) * 8
      clear hbig h2
      omega
    · refine ⟨9, ?_⟩
      change a 6 = (a 3 - a 2) * 9
      clear hbig h2
      omega
    · refine ⟨10, ?_⟩
      change a 7 = (a 3 - a 2) * 10
      clear hbig h2
      omega
    · refine ⟨11, ?_⟩
      change a 8 = (a 3 - a 2) * 11
      clear hbig h2
      omega
  · change a 8 ≤ 15 * (a 3 - a 2)
    clear h2
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_70 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep0 : a 0 < a 1)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep4 : a 4 < a 5)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 = a 4)
    (hb60 : a 4 + a 8 = a 5 + a 7)
    (hb61 : a 5 + a 8 = a 6 + a 7)
    (hb62 : a 1 + a 6 ≠ a 2 + a 5)
    (hb67 : a 2 + a 7 = a 3 + a 6)
    (hb68 : a 3 + a 8 = a 4 + a 6)
    (hb69 : a 4 + a 7 = a 5 + a 6)
    (hb70 : a 0 + a 8 ≠ a 2 + a 4) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h4_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (1, 2), (2, 4), (2,
    5), (2, 6), (2, 7), (2, 8), (3, 8), (4, 7), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 5), (1, 2)), ((0, 5), (2, 4)), ((0, 6), (1,
    2)), ((0, 6), (2, 4)), ((0, 6), (2, 5)), ((0, 7), (1, 2)), ((0, 7), (2, 4)), ((0, 7),
    (2, 5)), ((0, 7), (2, 6)), ((0, 8), (1, 2)), ((0, 8), (2, 4)), ((0, 8), (2, 5)), ((0,
    8), (2, 6)), ((0, 8), (2, 7)), ((0, 8), (4, 7)), ((2, 8), (4, 7)), ((3, 8), (4, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear hbig hstep0 hstep1 hstep2 hstep4 h2 hb60 hb61 hb62 hb67 hb68 hb69 hb70
    omega
  · change a 0 + a 4 ≠ a 1 + a 2
    clear hbig hstep1 hstep2 hstep4 h1 hb61 hb62 hb70
    omega
  · change a 0 + a 5 ≠ a 1 + a 2
    clear hbig hstep1 hstep2 hstep4 h1 hb61 hb62 hb69 hb70
    omega
  · change a 0 + a 5 ≠ a 2 + a 4
    clear hstep0 hstep2 hstep4 h1 hb62 hb70
    omega
  · change a 0 + a 6 ≠ a 1 + a 2
    clear hbig hstep1 hstep2 hstep4 h1 hb62 hb70
    omega
  · change a 0 + a 6 ≠ a 2 + a 4
    clear hbig hstep0 hstep2 hstep4 h1 hb60 hb62 hb67 hb70
    omega
  · change a 0 + a 6 ≠ a 2 + a 5
    clear hstep0 hstep2 hstep4 h1 hb62 hb70
    omega
  · change a 0 + a 7 ≠ a 1 + a 2
    clear hbig hstep1 hstep2 hstep4 h1 hb62 hb69 hb70
    omega
  · change a 0 + a 7 ≠ a 2 + a 4
    clear hbig hstep0 hstep1 hstep2 hstep4 h1 hb61 hb67 hb69 hb70
    omega
  · change a 0 + a 7 ≠ a 2 + a 5
    clear hbig hstep0 hstep2 hstep4 h1 hb60 hb62 hb67 hb69 hb70
    omega
  · change a 0 + a 7 ≠ a 2 + a 6
    clear hstep0 hstep2 hstep4 h1 hb62 hb70
    omega
  · change a 0 + a 8 ≠ a 1 + a 2
    clear hbig hstep1 hstep2 hstep4 h1 hb62 hb70
    omega
  · change a 0 + a 8 ≠ a 2 + a 4
    clear hzero hbig hstep0 hstep1 hstep2 hstep4 h1 h2 hb60 hb61 hb62 hb67 hb68 hb69
    omega
  · change a 0 + a 8 ≠ a 2 + a 5
    clear hbig hstep0 hstep1 hstep2 hstep4 h1 hb60 hb61 hb67 hb69 hb70
    omega
  · change a 0 + a 8 ≠ a 2 + a 6
    clear hbig hstep0 hstep2 hstep4 h1 hb60 hb61 hb62 hb67 hb69 hb70
    omega
  · change a 0 + a 8 ≠ a 2 + a 7
    clear hstep0 hstep2 hstep4 h1 hb62 hb70
    omega
  · change a 0 + a 8 ≠ a 4 + a 7
    clear hzero hbig h1 h2 hb60 hb61 hb62 hb67 hb70
    omega
  · change a 2 + a 8 ≠ a 4 + a 7
    clear hzero hbig hstep0 hstep1 h1 h2 hb60 hb61 hb62 hb67 hb70
    omega
  · change a 3 + a 8 ≠ a 4 + a 7
    clear hzero hbig hstep0 hstep1 hstep2 h1 h2 hb60 hb61 hb62 hb67 hb70
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_71 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep4 : a 4 < a 5)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 = a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (hb60 : a 4 + a 8 = a 5 + a 7)
    (hb61 : a 5 + a 8 = a 6 + a 7)
    (hb62 : a 1 + a 6 ≠ a 2 + a 5)
    (hb67 : a 2 + a 7 = a 3 + a 6)
    (hb68 : a 3 + a 8 = a 4 + a 6)
    (hb69 : a 4 + a 7 ≠ a 5 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h4_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 7), (1, 2), (1, 4), (2, 4), (2, 5), (2,
    7), (2, 8), (3, 7), (3, 8), (4, 7), (4, 8), (5, 6), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 5), (1, 2)), ((0, 5), (1, 4)), ((0, 5), (2,
    4)), ((0, 7), (1, 2)), ((0, 7), (1, 4)), ((0, 7), (2, 4)), ((0, 7), (2, 5)), ((0, 7),
    (5, 6)), ((2, 7), (5, 6)), ((2, 8), (3, 7)), ((2, 8), (4, 7)), ((2, 8), (5, 6)), ((3,
    7), (5, 6)), ((3, 8), (4, 7)), ((3, 8), (5, 6)), ((4, 7), (5, 6)), ((4, 8), (5, 6))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear hstep0 hstep1 hstep2 hstep4 hstep6 h2 h3 hb60 hb61 hb62 hb67 hb68 hb69
    omega
  · change a 0 + a 4 ≠ a 1 + a 2
    clear hstep0 hstep1 hstep4 hstep6 h1 h3 hb60 hb61 hb62 hb67 hb68 hb69
    omega
  · change a 0 + a 5 ≠ a 1 + a 2
    clear hstep0 hstep1 hstep6 h1 h3 hb60 hb61 hb62 hb67 hb68 hb69
    omega
  · change a 0 + a 5 ≠ a 1 + a 4
    clear hstep0 hstep1 hstep2 hstep4 hstep6 h1 h2 hb60 hb61 hb62 hb67 hb68 hb69
    omega
  · change a 0 + a 5 ≠ a 2 + a 4
    clear hstep0 hstep2 hstep4 h1 h3 hb61 hb62 hb67 hb69
    omega
  · change a 0 + a 7 ≠ a 1 + a 2
    clear hstep1 hstep6 h1 h3 hb60 hb62 hb67 hb69
    omega
  · change a 0 + a 7 ≠ a 1 + a 4
    clear hstep0 hstep1 hstep2 hstep6 h1 h3 hb60 hb62 hb67 hb69
    omega
  · change a 0 + a 7 ≠ a 2 + a 4
    clear hstep0 hstep1 hstep2 hstep4 hstep6 h1 h3 hb61 hb67 hb69
    omega
  · change a 0 + a 7 ≠ a 2 + a 5
    clear hstep0 hstep2 hstep4 hstep6 h1 h3 hb60 hb62 hb67 hb69
    omega
  · change a 0 + a 7 ≠ a 5 + a 6
    clear hzero hstep6 h1 h2 h3 hb61 hb62 hb67 hb69
    omega
  · change a 2 + a 7 ≠ a 5 + a 6
    clear hzero hstep0 hstep1 hstep6 h1 h2 h3 hb61 hb62 hb67 hb69
    omega
  · change a 2 + a 8 ≠ a 3 + a 7
    clear hzero hstep0 hstep1 hstep2 hstep4 hstep6 h1 h2 h3 hb61 hb62 hb68
    omega
  · change a 2 + a 8 ≠ a 4 + a 7
    clear hzero hstep0 hstep1 hstep4 h1 h2 h3 hb60 hb61 hb62 hb67 hb69
    omega
  · change a 2 + a 8 ≠ a 5 + a 6
    clear hzero hstep0 hstep1 hstep6 h1 h2 h3 hb60 hb61 hb62 hb67 hb69
    omega
  · change a 3 + a 7 ≠ a 5 + a 6
    clear hzero hstep0 hstep1 hstep2 hstep6 h1 h2 h3 hb61 hb62 hb67 hb69
    omega
  · change a 3 + a 8 ≠ a 4 + a 7
    clear hzero hstep0 hstep1 hstep2 hstep4 h1 h2 h3 hb60 hb61 hb62 hb67 hb69
    omega
  · change a 3 + a 8 ≠ a 5 + a 6
    clear hzero hstep0 hstep1 hstep2 hstep6 h1 h2 h3 hb60 hb61 hb62 hb67 hb69
    omega
  · change a 4 + a 7 ≠ a 5 + a 6
    clear hzero hstep0 hstep1 hstep2 hstep4 hstep6 h1 h2 h3 hb60 hb61 hb62 hb67 hb68
    omega
  · change a 4 + a 8 ≠ a 5 + a 6
    clear hzero hstep0 hstep1 hstep2 hstep4 h1 h2 h3 hb61 hb62 hb67 hb68 hb69
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_72 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 = a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (hb60 : a 4 + a 8 = a 5 + a 7)
    (hb62 : a 1 + a 6 ≠ a 2 + a 5)
    (hb67 : a 2 + a 7 = a 3 + a 6)
    (hb68 : a 3 + a 8 ≠ a 4 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h4_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 4), (1, 5), (1, 6), (2, 5), (2,
    6), (2, 7), (3, 7), (3, 8), (4, 6), (4, 7), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 5), (1, 2)), ((0, 5), (1, 4)), ((1, 6), (2,
    5)), ((2, 7), (4, 6)), ((3, 7), (4, 6)), ((3, 8), (4, 6)), ((3, 8), (4, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear hstep2 hstep3 hstep4 h2 h3 h4 hb60 hb62 hb67 hb68
    omega
  · change a 0 + a 4 ≠ a 1 + a 2
    clear hstep3 hstep4 h1 h3 h4 hb60 hb62 hb67 hb68
    omega
  · change a 0 + a 5 ≠ a 1 + a 2
    clear hstep3 h1 h3 h4 hb60 hb62 hb67 hb68
    omega
  · change a 0 + a 5 ≠ a 1 + a 4
    clear hstep2 hstep3 hstep4 h1 h2 h4 hb60 hb62 hb67 hb68
    omega
  · change a 1 + a 6 ≠ a 2 + a 5
    clear hzero hstep2 hstep3 hstep4 h1 h2 h3 h4 hb60 hb67 hb68
    omega
  · change a 2 + a 7 ≠ a 4 + a 6
    clear hzero hstep2 hstep4 h1 h2 h3 h4 hb60 hb62 hb68
    omega
  · change a 3 + a 7 ≠ a 4 + a 6
    clear hzero hstep2 hstep3 hstep4 h1 h3 hb60 hb62 hb67 hb68
    omega
  · change a 3 + a 8 ≠ a 4 + a 6
    clear hzero hstep2 hstep3 hstep4 h1 h2 h3 h4 hb60 hb62 hb67
    omega
  · change a 3 + a 8 ≠ a 4 + a 7
    clear hzero hstep2 hstep3 hstep4 h1 h4 hb62 hb67 hb68
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_73 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep2 : a 2 < a 3)
    (hstep4 : a 4 < a 5)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 = a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (hb60 : a 4 + a 8 = a 5 + a 7)
    (hb62 : a 1 + a 6 ≠ a 2 + a 5)
    (hb67 : a 2 + a 7 ≠ a 3 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h4_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 4), (1, 5), (1, 6), (2, 5), (2,
    6), (2, 7), (3, 6), (3, 7), (3, 8), (4, 7), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 5), (1, 2)), ((0, 5), (1, 4)), ((1, 6), (2,
    5)), ((2, 7), (3, 6)), ((3, 8), (4, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear hstep2 hstep4 h2 h3 hb60 hb62 hb67
    omega
  · change a 0 + a 4 ≠ a 1 + a 2
    clear hstep4 h1 h3 hb60 hb62 hb67
    omega
  · change a 0 + a 5 ≠ a 1 + a 2
    clear h1 h3 hb60 hb62 hb67
    omega
  · change a 0 + a 5 ≠ a 1 + a 4
    clear hstep2 hstep4 h1 h2 hb60 hb62 hb67
    omega
  · change a 1 + a 6 ≠ a 2 + a 5
    clear hzero hstep2 hstep4 h1 h2 h3 hb60 hb67
    omega
  · change a 2 + a 7 ≠ a 3 + a 6
    clear hzero hstep2 hstep4 h1 h2 h3 hb60 hb62
    omega
  · change a 3 + a 8 ≠ a 4 + a 7
    clear hzero hstep2 hstep4 h1 hb62 hb67
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_74 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (hstep5 : a 5 < a 6)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 = a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (hb60 : a 4 + a 8 = a 5 + a 7)
    (hb61 : a 5 + a 8 ≠ a 6 + a 7)
    (hb71 : a 1 + a 6 = a 2 + a 5) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h4_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (1, 2), (1, 6), (1, 7), (2,
    3), (2, 7), (3, 7), (3, 8), (4, 7), (4, 8), (5, 8), (6, 7), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (2, 3)), ((0, 5), (1, 2)), ((0, 5), (2,
    3)), ((0, 6), (1, 2)), ((0, 6), (2, 3)), ((0, 7), (1, 2)), ((0, 7), (1, 6)), ((0, 7),
    (2, 3)), ((1, 6), (2, 3)), ((1, 7), (2, 3)), ((3, 8), (4, 7)), ((3, 8), (6, 7)), ((4,
    8), (6, 7)), ((5, 8), (6, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 h2 h3 h4 hb60 hb61 hb71
    omega
  · change a 0 + a 4 ≠ a 1 + a 2
    clear hstep1 hstep3 hstep4 hstep5 hstep6 h1 h3 h4 hb60 hb61 hb71
    omega
  · change a 0 + a 4 ≠ a 2 + a 3
    clear hstep2 hstep3 hstep4 hstep5 hstep6 h1 h3 h4 hb60 hb61 hb71
    omega
  · change a 0 + a 5 ≠ a 1 + a 2
    clear hstep1 hstep3 hstep5 hstep6 h1 h3 h4 hb60 hb61 hb71
    omega
  · change a 0 + a 5 ≠ a 2 + a 3
    clear hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 h1 h3 h4
    omega
  · change a 0 + a 6 ≠ a 1 + a 2
    clear hstep1 hstep3 hstep6 h1 h3 h4 hb60 hb61 hb71
    omega
  · change a 0 + a 6 ≠ a 2 + a 3
    clear hstep1 hstep2 hstep3 hstep5 hstep6 h1 h3 h4 hb60 hb61
    omega
  · change a 0 + a 7 ≠ a 1 + a 2
    clear hstep1 hstep3 h1 h3 h4 hb60 hb61 hb71
    omega
  · change a 0 + a 7 ≠ a 1 + a 6
    clear hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 h1 h2 h3 hb60 hb61 hb71
    omega
  · change a 0 + a 7 ≠ a 2 + a 3
    clear hstep1 hstep2 hstep3 hstep5 h1 h3 h4 hb60 hb61
    omega
  · change a 1 + a 6 ≠ a 2 + a 3
    clear hzero hstep1 hstep2 hstep5 hstep6 h1 h2 h3 h4 hb60 hb61
    omega
  · change a 1 + a 7 ≠ a 2 + a 3
    clear hzero hstep1 hstep2 hstep5 h1 h2 h3 h4 hb60 hb61
    omega
  · change a 3 + a 8 ≠ a 4 + a 7
    clear hzero hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 h1 h4 hb61 hb71
    omega
  · change a 3 + a 8 ≠ a 6 + a 7
    clear hzero hstep1 hstep2 hstep4 hstep6 h1 h2 h3 h4 hb61 hb71
    omega
  · change a 4 + a 8 ≠ a 6 + a 7
    clear hzero hstep1 hstep2 hstep3 hstep4 hstep6 h1 h2 h3 h4 hb61 hb71
    omega
  · change a 5 + a 8 ≠ a 6 + a 7
    clear hzero hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 h1 h2 h3 h4 hb60 hb71
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_75 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (hstep5 : a 5 < a 6)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 = a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (hb60 : a 4 + a 8 = a 5 + a 7)
    (hb61 : a 5 + a 8 ≠ a 6 + a 7)
    (hb71 : a 1 + a 6 ≠ a 2 + a 5) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h4_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 4), (1, 5), (1, 6), (2, 5), (2,
    6), (2, 7), (3, 7), (3, 8), (4, 7), (4, 8), (5, 8), (6, 7), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 5), (1, 2)), ((0, 5), (1, 4)), ((1, 6), (2,
    5)), ((3, 8), (4, 7)), ((3, 8), (6, 7)), ((4, 8), (6, 7)), ((5, 8), (6, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear hstep2 hstep3 hstep4 hstep5 h2 h3 hb60 hb61 hb71
    omega
  · change a 0 + a 4 ≠ a 1 + a 2
    clear hstep3 hstep4 hstep5 h1 h3 hb60 hb61 hb71
    omega
  · change a 0 + a 5 ≠ a 1 + a 2
    clear hstep3 hstep5 h1 h3 hb60 hb61 hb71
    omega
  · change a 0 + a 5 ≠ a 1 + a 4
    clear hstep2 hstep3 hstep4 hstep5 h1 h2 hb60 hb61 hb71
    omega
  · change a 1 + a 6 ≠ a 2 + a 5
    clear hzero hstep2 hstep3 hstep4 hstep5 h1 h2 h3 hb60 hb61
    omega
  · change a 3 + a 8 ≠ a 4 + a 7
    clear hzero hstep2 hstep3 hstep4 hstep5 h1 hb61 hb71
    omega
  · change a 3 + a 8 ≠ a 6 + a 7
    clear hzero hstep2 hstep4 h1 h2 h3 hb61 hb71
    omega
  · change a 4 + a 8 ≠ a 6 + a 7
    clear hzero hstep2 hstep3 hstep4 h1 h2 h3 hb61 hb71
    omega
  · change a 5 + a 8 ≠ a 6 + a 7
    clear hzero hstep2 hstep3 hstep4 hstep5 h1 h2 h3 hb60 hb71
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_76 (a : ℕ → ℕ) (A : Finset ℕ) (hcommon : ∀ d : ℕ, (∀ i : Fin 9, d ∣ a i.val) → d ∣ (1 : ℕ))
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep1 : a 1 < a 2)
    (hstep6 : a 6 < a 7)
    (h2 : a 1 + a 3 = a 4)
    (hb72 : a 1 + a 6 = a 2 + a 5)
    (hb73 : a 2 + a 6 = a 3 + a 5)
    (hb74 : a 0 + a 6 = a 1 + a 4)
    (hb75 : a 0 + a 5 = a 2 + a 3)
    (hb76 : a 4 + a 8 = a 6 + a 7)
    (hb77 : a 2 + a 8 = a 4 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  exfalso
  apply oma_freiman_size9_h4_exclude_common_scale (d := a 2 - a 1) hcommon hbig
  · intro i
    fin_cases i
    · refine ⟨0, ?_⟩
      change a 0 = (a 2 - a 1) * 0
      clear hbig hstep6 h2 hb72 hb73 hb74 hb75 hb76 hb77
      omega
    · refine ⟨2, ?_⟩
      change a 1 = (a 2 - a 1) * 2
      clear hzero hbig hstep6 hb73 hb76 hb77
      omega
    · refine ⟨3, ?_⟩
      change a 2 = (a 2 - a 1) * 3
      clear hzero hbig hstep6 hb73 hb76 hb77
      omega
    · refine ⟨4, ?_⟩
      change a 3 = (a 2 - a 1) * 4
      clear hzero hbig hstep6 hb76 hb77
      omega
    · refine ⟨6, ?_⟩
      change a 4 = (a 2 - a 1) * 6
      clear hzero hbig hstep6 hb76 hb77
      omega
    · refine ⟨7, ?_⟩
      change a 5 = (a 2 - a 1) * 7
      clear hbig hstep6 hb76 hb77
      omega
    · refine ⟨8, ?_⟩
      change a 6 = (a 2 - a 1) * 8
      clear hbig hstep6 hb76 hb77
      omega
    · refine ⟨9, ?_⟩
      change a 7 = (a 2 - a 1) * 9
      clear hzero hbig hstep6
      omega
    · refine ⟨11, ?_⟩
      change a 8 = (a 2 - a 1) * 11
      clear hbig hstep6 hb76
      omega
  · change a 8 ≤ 15 * (a 2 - a 1)
    clear hzero
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_77 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep4 : a 4 < a 5)
    (hstep5 : a 5 < a 6)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 = a 4)
    (hb60 : a 4 + a 8 ≠ a 5 + a 7)
    (hb72 : a 1 + a 6 = a 2 + a 5)
    (hb73 : a 2 + a 6 = a 3 + a 5)
    (hb74 : a 0 + a 6 = a 1 + a 4)
    (hb75 : a 0 + a 5 = a 2 + a 3)
    (hb76 : a 4 + a 8 = a 6 + a 7)
    (hb77 : a 2 + a 8 ≠ a 4 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h4_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 5), (1, 6), (1, 8), (2,
    6), (2, 8), (3, 6), (3, 8), (4, 5), (4, 8), (5, 7), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 5), (1, 2)), ((0, 6), (1, 2)), ((0, 6), (1,
    5)), ((0, 6), (4, 5)), ((1, 6), (4, 5)), ((1, 8), (2, 6)), ((1, 8), (3, 6)), ((1, 8),
    (4, 5)), ((1, 8), (5, 7)), ((2, 6), (4, 5)), ((2, 8), (3, 6)), ((2, 8), (4, 5)), ((2,
    8), (5, 7)), ((3, 6), (4, 5)), ((3, 8), (4, 5)), ((3, 8), (5, 7)), ((4, 8), (5, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear hstep1 hstep2 hstep4 hstep5 hstep6 h2 hb60 hb72 hb73 hb74 hb75 hb76 hb77
    omega
  · change a 0 + a 4 ≠ a 1 + a 2
    clear hstep1 hstep4 hstep5 hstep6 h1 hb60 hb72 hb73 hb74 hb75 hb76 hb77
    omega
  · change a 0 + a 5 ≠ a 1 + a 2
    clear hzero hstep4 hstep5 hstep6 h1 h2 hb60 hb72 hb73 hb74 hb76 hb77
    omega
  · change a 0 + a 6 ≠ a 1 + a 2
    clear hzero hstep4 hstep6 h1 h2 hb60 hb72 hb73 hb74 hb76 hb77
    omega
  · change a 0 + a 6 ≠ a 1 + a 5
    clear hzero hstep1 hstep2 hstep5 hstep6 h1 h2 hb60 hb72 hb73 hb75 hb76 hb77
    omega
  · change a 0 + a 6 ≠ a 4 + a 5
    clear hzero hstep6 h1 h2 hb60 hb72 hb73 hb76 hb77
    omega
  · change a 1 + a 6 ≠ a 4 + a 5
    clear hzero hstep4 hstep5 hstep6 h1 h2 hb60 hb72 hb73 hb76 hb77
    omega
  · change a 1 + a 8 ≠ a 2 + a 6
    clear hzero hstep1 hstep2 hstep5 h1 h2 hb60 hb73 hb74 hb75 hb77
    omega
  · change a 1 + a 8 ≠ a 3 + a 6
    clear hstep1 hstep2 hstep4 hstep5 h1 hb60 hb72 hb74 hb77
    omega
  · change a 1 + a 8 ≠ a 4 + a 5
    clear hzero hstep1 hstep2 hstep4 hstep5 hstep6 h1 h2 hb60 hb73 hb74 hb75 hb76
    omega
  · change a 1 + a 8 ≠ a 5 + a 7
    clear hzero hstep4 hstep5 hstep6 h1 h2 hb60 hb72 hb73 hb77
    omega
  · change a 2 + a 6 ≠ a 4 + a 5
    clear hzero hstep4 hstep5 hstep6 h1 h2 hb60 hb72 hb73 hb76 hb77
    omega
  · change a 2 + a 8 ≠ a 3 + a 6
    clear hzero hstep1 hstep2 hstep5 h1 h2 hb60 hb72 hb74 hb75 hb77
    omega
  · change a 2 + a 8 ≠ a 4 + a 5
    clear hstep1 hstep2 hstep4 hstep5 h1 hb60 hb72 hb75 hb77
    omega
  · change a 2 + a 8 ≠ a 5 + a 7
    clear hzero hstep4 hstep5 hstep6 h1 h2 hb60 hb72 hb73 hb77
    omega
  · change a 3 + a 6 ≠ a 4 + a 5
    clear hzero hstep2 hstep4 hstep5 hstep6 h1 h2 hb60 hb72 hb73 hb76 hb77
    omega
  · change a 3 + a 8 ≠ a 4 + a 5
    clear hzero hstep1 hstep2 hstep5 h1 h2 hb60 hb73 hb77
    omega
  · change a 3 + a 8 ≠ a 5 + a 7
    clear hzero hstep2 hstep4 hstep5 hstep6 h1 h2 hb60 hb72 hb73 hb77
    omega
  · change a 4 + a 8 ≠ a 5 + a 7
    clear hzero hstep1 hstep2 hstep4 hstep5 hstep6 h1 h2 hb72 hb73 hb74 hb75 hb76 hb77
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_78 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep4 : a 4 < a 5)
    (hstep5 : a 5 < a 6)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 = a 4)
    (h4 : a 1 + a 6 ≠ a 7)
    (hb60 : a 4 + a 8 ≠ a 5 + a 7)
    (hb72 : a 1 + a 6 = a 2 + a 5)
    (hb74 : a 0 + a 6 = a 1 + a 4)
    (hb75 : a 0 + a 5 = a 2 + a 3)
    (hb76 : a 4 + a 8 ≠ a 6 + a 7) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h4_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 5), (1, 6), (2, 6), (3,
    6), (3, 7), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 5), (1, 2)), ((0, 6), (1, 2)), ((0, 6), (1,
    5)), ((3, 7), (4, 6)), ((4, 8), (5, 7)), ((4, 8), (6, 7)), ((5, 8), (6, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear hstep1 hstep2 hstep4 hstep5 h2 h4 hb60 hb72 hb74 hb75 hb76
    omega
  · change a 0 + a 4 ≠ a 1 + a 2
    clear hstep1 hstep4 hstep5 h1 h4 hb60 hb72 hb74 hb75 hb76
    omega
  · change a 0 + a 5 ≠ a 1 + a 2
    clear hzero hstep4 hstep5 h1 h2 h4 hb60 hb72 hb74 hb76
    omega
  · change a 0 + a 6 ≠ a 1 + a 2
    clear hzero hstep4 h1 h2 h4 hb60 hb72 hb74 hb76
    omega
  · change a 0 + a 6 ≠ a 1 + a 5
    clear hzero hstep1 hstep2 hstep5 h1 h2 h4 hb60 hb72 hb75 hb76
    omega
  · change a 3 + a 7 ≠ a 4 + a 6
    clear hzero hstep1 hstep2 hstep4 hstep5 h1 hb60 hb72 hb74 hb75 hb76
    omega
  · change a 4 + a 8 ≠ a 5 + a 7
    clear hzero hstep1 hstep2 hstep4 hstep5 h1 h2 h4 hb72 hb74 hb75 hb76
    omega
  · change a 4 + a 8 ≠ a 6 + a 7
    clear hzero hstep1 hstep2 hstep4 hstep5 h1 h2 h4 hb60 hb72 hb74 hb75
    omega
  · change a 5 + a 8 ≠ a 6 + a 7
    clear hstep1 hstep2 hstep4 hstep5 h1 h4 hb74 hb76
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_79 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (hstep5 : a 5 < a 6)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 = a 4)
    (hb60 : a 4 + a 8 ≠ a 5 + a 7)
    (hb72 : a 1 + a 6 = a 2 + a 5)
    (hb73 : a 2 + a 6 = a 3 + a 5)
    (hb74 : a 0 + a 6 = a 1 + a 4)
    (hb75 : a 0 + a 5 ≠ a 2 + a 3) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h4_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 5), (1, 6), (2, 3), (2,
    4), (2, 6), (3, 6), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (2, 3)), ((0, 5), (1, 2)), ((0, 5), (2,
    3)), ((0, 5), (2, 4)), ((0, 6), (1, 2)), ((0, 6), (1, 5)), ((0, 6), (2, 3)), ((0, 6),
    (2, 4)), ((1, 5), (2, 3)), ((1, 5), (2, 4)), ((1, 6), (2, 3)), ((1, 6), (2, 4)), ((4,
    8), (5, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear hstep1 hstep2 hstep3 hstep4 hstep5 h2 hb60 hb72 hb73 hb74 hb75
    omega
  · change a 0 + a 4 ≠ a 1 + a 2
    clear hstep1 hstep3 hstep4 hstep5 h1 hb60 hb72 hb73 hb74 hb75
    omega
  · change a 0 + a 4 ≠ a 2 + a 3
    clear hstep2 hstep3 hstep4 hstep5 h1 hb60 hb72 hb73 hb74 hb75
    omega
  · change a 0 + a 5 ≠ a 1 + a 2
    clear hzero hstep1 hstep2 hstep4 hstep5 h1 h2 hb60 hb72 hb75
    omega
  · change a 0 + a 5 ≠ a 2 + a 3
    clear hzero hstep1 hstep2 hstep3 hstep4 hstep5 h1 h2 hb60 hb72 hb73 hb74
    omega
  · change a 0 + a 5 ≠ a 2 + a 4
    clear hzero hstep2 hstep3 hstep4 h1 h2 hb60 hb72 hb73 hb75
    omega
  · change a 0 + a 6 ≠ a 1 + a 2
    clear hzero hstep1 hstep4 hstep5 h1 h2 hb60 hb72 hb73 hb75
    omega
  · change a 0 + a 6 ≠ a 1 + a 5
    clear hzero hstep1 hstep2 hstep3 hstep5 h1 h2 hb60 hb72 hb73 hb75
    omega
  · change a 0 + a 6 ≠ a 2 + a 3
    clear hstep1 hstep2 hstep3 hstep5 h1 hb60 hb73 hb74 hb75
    omega
  · change a 0 + a 6 ≠ a 2 + a 4
    clear hzero hstep2 hstep3 hstep4 hstep5 h1 h2 hb60 hb72 hb73 hb75
    omega
  · change a 1 + a 5 ≠ a 2 + a 3
    clear hstep1 hstep2 hstep3 hstep5 h1 hb60 hb73 hb75
    omega
  · change a 1 + a 5 ≠ a 2 + a 4
    clear hstep1 hstep2 hstep3 hstep4 hstep5 h1 hb60 hb72 hb73 hb74
    omega
  · change a 1 + a 6 ≠ a 2 + a 3
    clear hzero hstep1 hstep2 hstep5 h1 h2 hb60 hb73 hb74 hb75
    omega
  · change a 1 + a 6 ≠ a 2 + a 4
    clear hzero hstep1 hstep2 hstep3 hstep5 h1 h2 hb60 hb73 hb74 hb75
    omega
  · change a 4 + a 8 ≠ a 5 + a 7
    clear hzero hstep1 hstep2 hstep3 hstep4 hstep5 h1 h2 hb72 hb73 hb74 hb75
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_80 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (hstep5 : a 5 < a 6)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 = a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (hb60 : a 4 + a 8 ≠ a 5 + a 7)
    (hb72 : a 1 + a 6 = a 2 + a 5)
    (hb73 : a 2 + a 6 = a 3 + a 5)
    (hb74 : a 0 + a 6 ≠ a 1 + a 4) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h4_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 6), (1, 2), (1, 4), (1, 6), (2, 3), (2, 4), (2,
    6), (3, 6), (3, 7), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (2, 3)), ((0, 6), (1, 2)), ((0, 6), (1,
    4)), ((0, 6), (2, 3)), ((0, 6), (2, 4)), ((1, 4), (2, 3)), ((1, 6), (2, 3)), ((1, 6),
    (2, 4)), ((3, 7), (4, 6)), ((4, 8), (5, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear hstep1 hstep2 hstep3 hstep4 hstep5 h2 h3 h4 hb60 hb72 hb73 hb74
    omega
  · change a 0 + a 4 ≠ a 1 + a 2
    clear hstep1 hstep3 hstep4 hstep5 h1 h3 h4 hb60 hb72 hb73 hb74
    omega
  · change a 0 + a 4 ≠ a 2 + a 3
    clear hstep2 hstep3 hstep4 hstep5 h1 h3 h4 hb60 hb72 hb73 hb74
    omega
  · change a 0 + a 6 ≠ a 1 + a 2
    clear hstep1 hstep3 h1 h3 h4 hb60 hb72 hb73 hb74
    omega
  · change a 0 + a 6 ≠ a 1 + a 4
    clear hzero hstep1 hstep2 hstep3 hstep4 hstep5 h1 h2 h3 h4 hb60 hb72 hb73
    omega
  · change a 0 + a 6 ≠ a 2 + a 3
    clear hstep1 hstep2 hstep3 hstep5 h1 h3 h4 hb60 hb73 hb74
    omega
  · change a 0 + a 6 ≠ a 2 + a 4
    clear hstep1 hstep2 hstep3 hstep4 hstep5 h1 h2 h4 hb60 hb73 hb74
    omega
  · change a 1 + a 4 ≠ a 2 + a 3
    clear hzero hstep1 hstep2 hstep3 hstep4 hstep5 h3 h4 hb60 hb74
    omega
  · change a 1 + a 6 ≠ a 2 + a 3
    clear hzero hstep1 hstep2 hstep5 h1 h2 h3 h4 hb60 hb73 hb74
    omega
  · change a 1 + a 6 ≠ a 2 + a 4
    clear hzero hstep1 hstep2 hstep3 hstep5 h1 h2 h3 h4 hb60 hb73 hb74
    omega
  · change a 3 + a 7 ≠ a 4 + a 6
    clear hzero hstep1 hstep2 hstep3 hstep4 hstep5 h1 h3 hb60 hb72 hb73 hb74
    omega
  · change a 4 + a 8 ≠ a 5 + a 7
    clear hzero hstep1 hstep2 hstep3 hstep4 hstep5 h1 h2 h3 h4 hb72 hb73 hb74
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_81 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (hstep5 : a 5 < a 6)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 = a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (hb60 : a 4 + a 8 ≠ a 5 + a 7)
    (hb72 : a 1 + a 6 = a 2 + a 5)
    (hb73 : a 2 + a 6 ≠ a 3 + a 5) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h4_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 6), (1, 2), (1, 6), (2, 3), (2, 4), (2, 6), (3,
    5), (3, 6), (3, 7), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (2, 3)), ((0, 6), (1, 2)), ((0, 6), (2,
    3)), ((0, 6), (2, 4)), ((0, 6), (3, 5)), ((1, 6), (2, 3)), ((1, 6), (2, 4)), ((1, 6),
    (3, 5)), ((2, 6), (3, 5)), ((3, 7), (4, 6)), ((4, 8), (5, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 h2 h3 h4 hb60 hb72 hb73
    omega
  · change a 0 + a 4 ≠ a 1 + a 2
    clear hstep0 hstep1 hstep3 hstep4 hstep5 h1 h3 h4 hb60 hb72 hb73
    omega
  · change a 0 + a 4 ≠ a 2 + a 3
    clear hstep0 hstep2 hstep3 hstep4 hstep5 h1 h3 h4 hb60 hb72 hb73
    omega
  · change a 0 + a 6 ≠ a 1 + a 2
    clear hstep0 hstep1 hstep3 h1 h3 h4 hb60 hb72 hb73
    omega
  · change a 0 + a 6 ≠ a 2 + a 3
    clear hstep0 hstep1 hstep2 hstep3 hstep5 h1 h3 h4 hb60 hb73
    omega
  · change a 0 + a 6 ≠ a 2 + a 4
    clear hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 h1 h2 h4 hb60 hb73
    omega
  · change a 0 + a 6 ≠ a 3 + a 5
    clear hzero hstep1 hstep3 hstep4 hstep5 h1 h2 h3 h4 hb60 hb73
    omega
  · change a 1 + a 6 ≠ a 2 + a 3
    clear hzero hstep0 hstep1 hstep2 hstep5 h1 h2 h3 h4 hb60 hb73
    omega
  · change a 1 + a 6 ≠ a 2 + a 4
    clear hzero hstep0 hstep1 hstep2 hstep3 hstep5 h1 h2 h3 h4 hb60 hb73
    omega
  · change a 1 + a 6 ≠ a 3 + a 5
    clear hzero hstep0 hstep1 hstep3 hstep4 hstep5 h1 h2 h3 h4 hb60 hb73
    omega
  · change a 2 + a 6 ≠ a 3 + a 5
    clear hzero hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 h1 h2 h3 h4 hb60 hb72
    omega
  · change a 3 + a 7 ≠ a 4 + a 6
    clear hzero hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 h1 h3 hb60 hb72 hb73
    omega
  · change a 4 + a 8 ≠ a 5 + a 7
    clear hzero hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 h1 h2 h3 h4 hb72 hb73
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h4_case_82 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep2 : a 2 < a 3)
    (hstep4 : a 4 < a 5)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 = a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (hb60 : a 4 + a 8 ≠ a 5 + a 7)
    (hb72 : a 1 + a 6 ≠ a 2 + a 5) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h4_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 4), (1, 5), (1, 6), (2, 5), (2,
    6), (3, 6), (3, 7), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 5), (1, 2)), ((0, 5), (1, 4)), ((1, 6), (2,
    5)), ((3, 7), (4, 6)), ((4, 8), (5, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear hstep2 hstep4 h2 h3 h4 hb60 hb72
    omega
  · change a 0 + a 4 ≠ a 1 + a 2
    clear hstep4 h1 h3 h4 hb60 hb72
    omega
  · change a 0 + a 5 ≠ a 1 + a 2
    clear h1 h3 h4 hb60 hb72
    omega
  · change a 0 + a 5 ≠ a 1 + a 4
    clear hstep2 hstep4 h1 h2 h4 hb60 hb72
    omega
  · change a 1 + a 6 ≠ a 2 + a 5
    clear hzero hstep2 hstep4 h1 h2 h3 h4 hb60
    omega
  · change a 3 + a 7 ≠ a 4 + a 6
    clear hzero hstep2 hstep4 h1 h3 hb60 hb72
    omega
  · change a 4 + a 8 ≠ a 5 + a 7
    clear hzero hstep2 hstep4 h1 h2 h3 h4 hb72
    omega

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H3_R1.H4 := by
  intro a ha hzero hgcd hbig h
  let A : Finset ℕ := (Finset.range 9).image a
  change 20 ≤ (restrictedSumset A).card
  have hm (i : ℕ) (hi : i < 9) : a i ∈ A :=
    Finset.mem_image_of_mem a (Finset.mem_range.mpr hi)
  have hcommon (d : ℕ) (hd : ∀ i : Fin 9, d ∣ a i.val) : d ∣ (1 : ℕ) := by
    rw [← hgcd]
    exact Finset.dvd_gcd (fun i hi => hd ⟨i, Finset.mem_range.mp hi⟩)
  have hstep0 : a 0 < a 1 := ha (Set.mem_Iio.mpr (by decide)) (Set.mem_Iio.mpr (by decide)) (by decide)
  have hstep1 : a 1 < a 2 := ha (Set.mem_Iio.mpr (by decide)) (Set.mem_Iio.mpr (by decide)) (by decide)
  have hstep2 : a 2 < a 3 := ha (Set.mem_Iio.mpr (by decide)) (Set.mem_Iio.mpr (by decide)) (by decide)
  have hstep3 : a 3 < a 4 := ha (Set.mem_Iio.mpr (by decide)) (Set.mem_Iio.mpr (by decide)) (by decide)
  have hstep4 : a 4 < a 5 := ha (Set.mem_Iio.mpr (by decide)) (Set.mem_Iio.mpr (by decide)) (by decide)
  have hstep5 : a 5 < a 6 := ha (Set.mem_Iio.mpr (by decide)) (Set.mem_Iio.mpr (by decide)) (by decide)
  have hstep6 : a 6 < a 7 := ha (Set.mem_Iio.mpr (by decide)) (Set.mem_Iio.mpr (by decide)) (by decide)
  have hstep7 : a 7 < a 8 := ha (Set.mem_Iio.mpr (by decide)) (Set.mem_Iio.mpr (by decide)) (by decide)
  rcases h with h | h | h | h
  · rcases h with ⟨h1, h2, h3, h4, h5⟩
    by_cases hb0 : a 4 + a 8 = a 5 + a 7
    · by_cases hb1 : a 5 + a 8 = a 6 + a 7
      · by_cases hb2 : a 2 + a 6 = a 3 + a 4
        · by_cases hb3 : a 1 + a 6 = a 2 + a 4
          · by_cases hb4 : a 1 + a 8 = a 3 + a 5
            · exact oma_freiman_size9_h4_case_01 a A hcommon hzero hbig hstep0 h2 h3 hb0 hb1 hb2 hb3 hb4
            · exact oma_freiman_size9_h4_case_02 a A ha hm hzero hstep0 hstep1 hstep4 hstep5 hstep6 h1 h2 h3 h4 hb0 hb1 hb2 hb3 hb4
          · exact oma_freiman_size9_h4_case_03 a A ha hm hzero hstep0 hstep1 hstep2 hstep6 h1 h2 h3 h4 h5 hb0 hb1 hb2 hb3
        · exact oma_freiman_size9_h4_case_04 a A ha hm hzero hstep1 hstep2 hstep4 hstep6 h1 h2 h3 h4 h5 hb0 hb1 hb2
      · exact oma_freiman_size9_h4_case_05 a A ha hm hzero hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 h1 h2 h3 h5 hb0 hb1
    · exact oma_freiman_size9_h4_case_06 a A ha hm hzero hstep1 hstep2 hstep4 h1 h2 h3 h4 h5 hb0
  · rcases h with ⟨h1, h2, h3, h4, h5⟩
    by_cases hb5 : a 0 + a 5 = a 1 + a 3
    · by_cases hb6 : a 1 + a 4 = a 2 + a 3
      · by_cases hb7 : a 5 + a 8 = a 6 + a 7
        · by_cases hb8 : a 4 + a 8 = a 5 + a 7
          · by_cases hb9 : a 1 + a 8 = a 3 + a 5
            · exact oma_freiman_size9_h4_case_07 a A hcommon hzero hbig hstep1 h1 h5 hb5 hb6 hb7 hb8 hb9
            · by_cases hb10 : a 1 + a 8 = a 4 + a 6
              · exact oma_freiman_size9_h4_case_08 a A hcommon hzero hbig hstep1 h1 h5 hb5 hb6 hb7 hb8 hb10
              · exact oma_freiman_size9_h4_case_09 a A ha hm hzero hstep1 hstep2 hstep3 hstep6 h1 h4 h5 hb5 hb6 hb7 hb8 hb9 hb10
          · by_cases hb11 : a 3 + a 8 = a 5 + a 7
            · by_cases hb12 : a 2 + a 8 = a 4 + a 6
              · exact oma_freiman_size9_h4_case_10 a A hcommon hzero hbig hstep1 h1 h5 hb5 hb6 hb7 hb11 hb12
              · exact oma_freiman_size9_h4_case_11 a A ha hm hzero hstep1 hstep2 hstep3 hstep4 hstep6 h1 h3 h5 hb5 hb6 hb7 hb11 hb12
            · exact oma_freiman_size9_h4_case_12 a A ha hm hzero h1 h3 h4 h5 hb5 hb6 hb7 hb8 hb11
        · by_cases hb13 : a 4 + a 7 = a 5 + a 6
          · by_cases hb14 : a 4 + a 8 = a 5 + a 7
            · by_cases hb15 : a 1 + a 8 = a 4 + a 5
              · exact oma_freiman_size9_h4_case_13 a A hcommon hzero hbig hstep1 h1 h5 hb5 hb6 hb13 hb14 hb15
              · exact oma_freiman_size9_h4_case_14 a A ha hm hzero hstep1 hstep2 hstep3 hstep5 hstep6 h1 h3 h5 hb5 hb6 hb7 hb13 hb14 hb15
            · by_cases hb16 : a 4 + a 8 = a 6 + a 7
              · by_cases hb17 : a 3 + a 8 = a 5 + a 7
                · exact oma_freiman_size9_h4_case_15 a A hcommon hzero hbig hstep1 h1 h5 hb5 hb6 hb13 hb16 hb17
                · exact oma_freiman_size9_h4_case_16 a A ha hm hzero hstep1 hstep2 hstep3 hstep5 hstep6 h1 h3 h5 hb5 hb6 hb13 hb14 hb16 hb17
              · by_cases hb18 : a 3 + a 6 = a 4 + a 5
                · by_cases hb19 : a 3 + a 8 = a 6 + a 7
                  · exact oma_freiman_size9_h4_case_17 a A hcommon hzero hbig hstep1 h1 h5 hb5 hb6 hb13 hb18 hb19
                  · exact oma_freiman_size9_h4_case_18 a A ha hm hzero hstep1 hstep2 hstep3 h1 h4 h5 hb5 hb7 hb13 hb14 hb16 hb18 hb19
                · exact oma_freiman_size9_h4_case_19 a A ha hm hzero hstep1 hstep2 hstep3 hstep5 h1 h3 h5 hb5 hb6 hb7 hb13 hb14 hb16 hb18
          · exact oma_freiman_size9_h4_case_20 a A ha hm hzero hstep1 hstep2 hstep3 h1 h3 h4 h5 hb5 hb6 hb7 hb13
      · by_cases hb20 : a 4 + a 8 = a 5 + a 7
        · exact oma_freiman_size9_h4_case_21 a A ha hm hzero hstep1 hstep3 hstep4 h1 h3 h5 hb5 hb6 hb20
        · exact oma_freiman_size9_h4_case_22 a A ha hm hzero hstep1 hstep2 hstep3 hstep4 h1 h3 h5 hb5 hb6 hb20
    · by_cases hb21 : a 3 + a 8 = a 4 + a 7
      · by_cases hb22 : a 4 + a 8 = a 5 + a 7
        · by_cases hb23 : a 5 + a 8 = a 6 + a 7
          · by_cases hb24 : a 2 + a 8 = a 3 + a 6
            · exact oma_freiman_size9_h4_case_23 a A ha hm hzero hstep0 hstep1 hstep3 hstep6 h1 h2 h3 h5 hb5 hb21 hb22 hb23 hb24
            · exact oma_freiman_size9_h4_case_24 a A ha hm hzero h1 h2 h3 h4 h5 hb5 hb21 hb22 hb23 hb24
          · by_cases hb25 : a 0 + a 5 = a 2 + a 4
            · exact oma_freiman_size9_h4_case_25 a A ha hm hzero hstep0 hstep1 hstep2 hstep5 hstep6 h1 h2 h3 h4 hb5 hb21 hb22 hb23 hb25
            · exact oma_freiman_size9_h4_case_26 a A ha hm hzero hstep2 hstep4 hstep5 h1 h2 h3 h5 hb5 hb21 hb22 hb23 hb25
        · by_cases hb26 : a 2 + a 8 = a 3 + a 6
          · exact oma_freiman_size9_h4_case_27 a A ha hm hzero hstep3 hstep4 hstep6 h1 h2 h3 hb5 hb21 hb22 hb26
          · exact oma_freiman_size9_h4_case_28 a A ha hm hzero hstep2 hstep4 h1 h2 h3 h4 hb5 hb21 hb22 hb26
      · by_cases hb27 : a 1 + a 6 = a 2 + a 5
        · by_cases hb28 : a 2 + a 7 = a 3 + a 5
          · by_cases hb29 : a 0 + a 6 = a 1 + a 3
            · exact oma_freiman_size9_h4_case_29 a A ha hm hzero hstep1 hstep3 hstep4 hstep5 hstep6 h1 h3 h4 h5 hb27 hb28 hb29
            · by_cases hb30 : a 0 + a 6 = a 1 + a 4
              · exact oma_freiman_size9_h4_case_30 a A ha hm hzero hstep1 hstep3 hstep4 hstep5 hstep6 h1 h2 h4 h5 hb5 hb27 hb28 hb29 hb30
              · exact oma_freiman_size9_h4_case_31 a A ha hm hzero hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 h1 h2 h3 h4 h5 hb27 hb28 hb29 hb30
          · exact oma_freiman_size9_h4_case_32 a A ha hm hzero hstep1 hstep2 h1 h2 h3 h4 h5 hb5 hb21 hb27 hb28
        · exact oma_freiman_size9_h4_case_33 a A ha hm hzero h1 h2 h3 h4 hb5 hb21 hb27
  · rcases h with ⟨h1, h2, h3, h4, h5⟩
    by_cases hb31 : a 4 + a 8 = a 5 + a 7
    · by_cases hb32 : a 5 + a 8 = a 6 + a 7
      · by_cases hb33 : a 1 + a 6 = a 2 + a 4
        · by_cases hb34 : a 2 + a 7 = a 4 + a 6
          · exact oma_freiman_size9_h4_case_34 a A hcommon hzero hbig hstep0 h1 h2 h3 hb31 hb32 hb33 hb34
          · by_cases hb35 : a 1 + a 8 = a 4 + a 6
            · exact oma_freiman_size9_h4_case_35 a A hcommon hzero hbig hstep0 h1 h2 h3 hb31 hb32 hb33 hb35
            · by_cases hb36 : a 0 + a 7 = a 3 + a 6
              · exact oma_freiman_size9_h4_case_36 a A hcommon hzero hbig hstep0 h1 h2 h3 hb31 hb32 hb33 hb36
              · exact oma_freiman_size9_h4_case_37 a A ha hm hzero hstep0 hstep1 hstep6 h1 h2 h3 h4 hb31 hb32 hb33 hb34 hb35 hb36
        · by_cases hb37 : a 1 + a 6 = a 2 + a 3
          · by_cases hb38 : a 2 + a 7 = a 4 + a 6
            · exact oma_freiman_size9_h4_case_38 a A hcommon hzero hbig hstep0 h1 h2 h3 hb31 hb32 hb37 hb38
            · by_cases hb39 : a 2 + a 7 = a 5 + a 6
              · exact oma_freiman_size9_h4_case_39 a A hcommon hzero hbig hstep0 h1 h2 h3 hb31 hb32 hb37 hb39
              · exact oma_freiman_size9_h4_case_40 a A ha hm hstep0 hstep1 hstep3 hstep6 h1 h2 h3 h4 hb31 hb32 hb33 hb37 hb38 hb39
          · by_cases hb40 : a 2 + a 7 = a 4 + a 6
            · by_cases hb41 : a 0 + a 8 = a 2 + a 4
              · exact oma_freiman_size9_h4_case_41 a A hcommon hzero hbig hstep0 h1 h2 h3 hb31 hb32 hb40 hb41
              · exact oma_freiman_size9_h4_case_42 a A ha hm hzero hstep1 hstep3 hstep4 h1 h2 h3 h4 h5 hb31 hb32 hb33 hb37 hb40 hb41
            · exact oma_freiman_size9_h4_case_43 a A ha hm hzero hstep1 hstep6 h1 h2 h3 h4 h5 hb31 hb32 hb33 hb37 hb40
      · by_cases hb42 : a 2 + a 6 = a 4 + a 5
        · by_cases hb43 : a 0 + a 6 = a 2 + a 4
          · by_cases hb44 : a 2 + a 7 = a 4 + a 6
            · exact oma_freiman_size9_h4_case_44 a A hcommon hzero hbig hstep0 h1 h2 h3 hb31 hb42 hb43 hb44
            · exact oma_freiman_size9_h4_case_45 a A ha hm hzero hstep0 hstep1 hstep2 hstep3 hstep4 hstep6 h1 h2 h3 h4 hb31 hb32 hb42 hb43 hb44
          · exact oma_freiman_size9_h4_case_46 a A ha hm hzero hstep1 hstep2 hstep3 hstep4 hstep6 h1 h2 h3 h4 h5 hb31 hb32 hb42 hb43
        · exact oma_freiman_size9_h4_case_47 a A ha hm hzero hstep1 hstep3 hstep5 hstep6 h1 h2 h3 h4 h5 hb31 hb32 hb42
    · by_cases hb45 : a 3 + a 8 = a 5 + a 7
      · by_cases hb46 : a 1 + a 5 = a 2 + a 3
        · by_cases hb47 : a 3 + a 7 = a 5 + a 6
          · by_cases hb48 : a 4 + a 8 = a 6 + a 7
            · exact oma_freiman_size9_h4_case_48 a A hcommon hzero hbig hstep0 h1 h2 h3 hb45 hb46 hb47 hb48
            · by_cases hb49 : a 5 + a 8 = a 6 + a 7
              · exact oma_freiman_size9_h4_case_49 a A hcommon hzero hbig hstep0 h1 h2 h3 hb45 hb46 hb47 hb49
              · exact oma_freiman_size9_h4_case_50 a A ha hm hzero hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 h1 h2 h3 hb45 hb46 hb47 hb48 hb49
          · by_cases hb50 : a 1 + a 8 = a 5 + a 6
            · by_cases hb51 : a 1 + a 7 = a 4 + a 5
              · exact oma_freiman_size9_h4_case_51 a A hcommon hzero hbig hstep0 h1 h2 h3 hb45 hb46 hb50 hb51
              · exact oma_freiman_size9_h4_case_52 a A ha hm hzero hstep0 hstep2 hstep3 hstep4 hstep5 h1 h2 h3 hb45 hb46 hb47 hb50 hb51
            · exact oma_freiman_size9_h4_case_53 a A ha hm hstep0 hstep2 hstep3 hstep4 hstep5 hstep6 h1 h2 h3 h4 hb45 hb46 hb47 hb50
        · by_cases hb52 : a 2 + a 7 = a 4 + a 6
          · by_cases hb53 : a 3 + a 6 = a 4 + a 5
            · by_cases hb54 : a 0 + a 7 = a 2 + a 4
              · exact oma_freiman_size9_h4_case_54 a A hcommon hzero hbig hstep0 h1 h2 h3 hb45 hb52 hb53 hb54
              · exact oma_freiman_size9_h4_case_55 a A ha hm hzero hstep1 hstep3 hstep4 hstep5 h1 h2 h3 h4 h5 hb45 hb46 hb52 hb53 hb54
            · exact oma_freiman_size9_h4_case_56 a A ha hm hzero hstep1 hstep3 hstep4 hstep5 h1 h2 h3 h4 h5 hb45 hb46 hb52 hb53
          · exact oma_freiman_size9_h4_case_57 a A ha hm hzero hstep1 hstep4 hstep6 h1 h2 h3 h4 h5 hb45 hb46 hb52
      · by_cases hb55 : a 1 + a 5 = a 2 + a 3
        · by_cases hb56 : a 1 + a 6 = a 2 + a 4
          · by_cases hb57 : a 2 + a 7 = a 4 + a 6
            · by_cases hb58 : a 3 + a 8 = a 6 + a 7
              · exact oma_freiman_size9_h4_case_58 a A hcommon hzero hbig hstep0 h1 h2 h3 hb55 hb56 hb57 hb58
              · exact oma_freiman_size9_h4_case_59 a A ha hm hzero hstep0 hstep3 hstep4 h2 h3 h4 hb31 hb45 hb55 hb56 hb57 hb58
            · exact oma_freiman_size9_h4_case_60 a A ha hm hstep0 hstep4 h1 h2 h3 h4 hb31 hb45 hb55 hb56 hb57
          · by_cases hb59 : a 1 + a 6 = a 2 + a 5
            · exact oma_freiman_size9_h4_case_61 a A ha hm hzero hstep0 hstep2 hstep4 hstep6 h1 h2 h3 h4 hb31 hb45 hb55 hb59
            · exact oma_freiman_size9_h4_case_62 a A ha hm hstep0 hstep3 h1 h2 h3 h4 hb31 hb45 hb55 hb56 hb59
        · exact oma_freiman_size9_h4_case_63 a A ha hm hzero hstep1 h1 h2 h3 h4 h5 hb31 hb45 hb55
  · rcases h with ⟨h1, h2, h3, h4⟩
    by_cases hb60 : a 4 + a 8 = a 5 + a 7
    · by_cases hb61 : a 5 + a 8 = a 6 + a 7
      · by_cases hb62 : a 1 + a 6 = a 2 + a 5
        · by_cases hb63 : a 0 + a 6 = a 1 + a 4
          · by_cases hb64 : a 2 + a 6 = a 3 + a 5
            · by_cases hb65 : a 1 + a 8 = a 3 + a 6
              · exact oma_freiman_size9_h4_case_64 a A hcommon hzero hbig hstep1 h2 hb60 hb61 hb62 hb63 hb64 hb65
              · exact oma_freiman_size9_h4_case_65 a A ha hm hzero hstep0 hstep1 hstep2 hstep3 hstep5 hstep6 h1 h2 h4 hb60 hb61 hb62 hb63 hb64 hb65
            · exact oma_freiman_size9_h4_case_66 a A ha hm hzero hstep0 hstep2 hstep3 h1 h2 hb60 hb61 hb62 hb63 hb64
          · by_cases hb66 : a 1 + a 8 = a 3 + a 6
            · exact oma_freiman_size9_h4_case_67 a A ha hm hzero hstep0 hstep1 hstep2 hstep3 hstep6 h1 h2 h3 hb60 hb61 hb62 hb63 hb66
            · exact oma_freiman_size9_h4_case_68 a A ha hm hzero hstep1 hstep2 hstep3 hstep6 h1 h2 h3 hb60 hb61 hb62 hb63 hb66
        · by_cases hb67 : a 2 + a 7 = a 3 + a 6
          · by_cases hb68 : a 3 + a 8 = a 4 + a 6
            · by_cases hb69 : a 4 + a 7 = a 5 + a 6
              · by_cases hb70 : a 0 + a 8 = a 2 + a 4
                · exact oma_freiman_size9_h4_case_69 a A hcommon hzero hbig hstep2 h2 hb60 hb61 hb67 hb68 hb69 hb70
                · exact oma_freiman_size9_h4_case_70 a A ha hm hzero hbig hstep0 hstep1 hstep2 hstep4 h1 h2 hb60 hb61 hb62 hb67 hb68 hb69 hb70
              · exact oma_freiman_size9_h4_case_71 a A ha hm hzero hstep0 hstep1 hstep2 hstep4 hstep6 h1 h2 h3 hb60 hb61 hb62 hb67 hb68 hb69
            · exact oma_freiman_size9_h4_case_72 a A ha hm hzero hstep2 hstep3 hstep4 h1 h2 h3 h4 hb60 hb62 hb67 hb68
          · exact oma_freiman_size9_h4_case_73 a A ha hm hzero hstep2 hstep4 h1 h2 h3 hb60 hb62 hb67
      · by_cases hb71 : a 1 + a 6 = a 2 + a 5
        · exact oma_freiman_size9_h4_case_74 a A ha hm hzero hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 h1 h2 h3 h4 hb60 hb61 hb71
        · exact oma_freiman_size9_h4_case_75 a A ha hm hzero hstep2 hstep3 hstep4 hstep5 h1 h2 h3 hb60 hb61 hb71
    · by_cases hb72 : a 1 + a 6 = a 2 + a 5
      · by_cases hb73 : a 2 + a 6 = a 3 + a 5
        · by_cases hb74 : a 0 + a 6 = a 1 + a 4
          · by_cases hb75 : a 0 + a 5 = a 2 + a 3
            · by_cases hb76 : a 4 + a 8 = a 6 + a 7
              · by_cases hb77 : a 2 + a 8 = a 4 + a 6
                · exact oma_freiman_size9_h4_case_76 a A hcommon hzero hbig hstep1 hstep6 h2 hb72 hb73 hb74 hb75 hb76 hb77
                · exact oma_freiman_size9_h4_case_77 a A ha hm hzero hstep1 hstep2 hstep4 hstep5 hstep6 h1 h2 hb60 hb72 hb73 hb74 hb75 hb76 hb77
              · exact oma_freiman_size9_h4_case_78 a A ha hm hzero hstep1 hstep2 hstep4 hstep5 h1 h2 h4 hb60 hb72 hb74 hb75 hb76
            · exact oma_freiman_size9_h4_case_79 a A ha hm hzero hstep1 hstep2 hstep3 hstep4 hstep5 h1 h2 hb60 hb72 hb73 hb74 hb75
          · exact oma_freiman_size9_h4_case_80 a A ha hm hzero hstep1 hstep2 hstep3 hstep4 hstep5 h1 h2 h3 h4 hb60 hb72 hb73 hb74
        · exact oma_freiman_size9_h4_case_81 a A ha hm hzero hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 h1 h2 h3 h4 hb60 hb72 hb73
      · exact oma_freiman_size9_h4_case_82 a A ha hm hzero hstep2 hstep4 h1 h2 h3 h4 hb60 hb72
