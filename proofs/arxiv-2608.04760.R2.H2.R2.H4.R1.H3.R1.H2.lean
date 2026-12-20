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

private theorem oma_freiman_size9_h2_indexed_sum_mem {A : Finset ℕ} {x y : ℕ}
    (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y) :
    x + y ∈ restrictedSumset A := by
  have hp : (x, y) ∈ A.product A := Finset.mem_product.mpr ⟨hx, hy⟩
  unfold restrictedSumset
  simp only [Finset.mem_image, Finset.mem_filter]
  exact ⟨(x, y), ⟨hp, hxy⟩, rfl⟩

-- Monotonicity handles comparable pairs. The supplied inequalities handle crossing pairs.
set_option maxHeartbeats 240000 in
private theorem oma_freiman_size9_h2_certified_sum_bound {a : ℕ → ℕ} {A : Finset ℕ}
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
      oma_freiman_size9_h2_indexed_sum_mem (hm p.1 (le9 p hp).1) (hm p.2 (le9 p hp).2)
        (ha (Set.mem_Iio.mpr (le9 p hp).1) (Set.mem_Iio.mpr (le9 p hp).2) (good p hp).1).ne
    exact hpz ▸ ha_mem
  simpa only [hcards] using Finset.card_le_card hsub

/-- A common scale for the nine entries would contradict the two
normalization conditions if it bounds the diameter by fifteen times itself. -/
private theorem oma_freiman_size9_h2_exclude_common_scale {a : ℕ → ℕ} {d : ℕ}
    (hcommon : ∀ d : ℕ, (∀ i : Fin 9, d ∣ a i.val) → d ∣ (1 : ℕ)) (hbig : 16 ≤ a 8)
    (hdiv : ∀ i : Fin 9, d ∣ a i.val) (hspan : a 8 ≤ 15 * d) : False := by
  have hd1 : d ≤ 1 := Nat.le_of_dvd Nat.one_pos (hcommon d hdiv)
  omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h2_case_01 (a : ℕ → ℕ) (A : Finset ℕ) (hcommon : ∀ d : ℕ, (∀ i : Fin 9, d ∣ a i.val) → d ∣ (1 : ℕ))
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep2 : a 2 < a 3)
    (h9 : a 2 + a 6 = a 3 + a 5)
    (hb0 : a 3 + a 8 = a 4 + a 7)
    (hb1 : a 4 + a 8 = a 5 + a 7)
    (hb2 : a 5 + a 8 = a 6 + a 7)
    (hb3 : a 0 + a 4 = a 1 + a 2)
    (hb4 : a 1 + a 6 = a 2 + a 4)
    (hb5 : a 1 + a 8 = a 2 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  exfalso
  apply oma_freiman_size9_h2_exclude_common_scale (d := a 3 - a 2) hcommon hbig
  · intro i
    fin_cases i
    · refine ⟨0, ?_⟩
      change a 0 = (a 3 - a 2) * 0
      clear hbig h9 hb0 hb1 hb2 hb3 hb4 hb5
      omega
    · refine ⟨2, ?_⟩
      change a 1 = (a 3 - a 2) * 2
      clear hbig hb1 hb4 hb5
      omega
    · refine ⟨4, ?_⟩
      change a 2 = (a 3 - a 2) * 4
      clear hbig hb5
      omega
    · refine ⟨5, ?_⟩
      change a 3 = (a 3 - a 2) * 5
      clear hbig hb5
      omega
    · refine ⟨6, ?_⟩
      change a 4 = (a 3 - a 2) * 6
      clear hbig hb5
      omega
    · refine ⟨7, ?_⟩
      change a 5 = (a 3 - a 2) * 7
      clear hbig hb5
      omega
    · refine ⟨8, ?_⟩
      change a 6 = (a 3 - a 2) * 8
      clear hbig hb5
      omega
    · refine ⟨9, ?_⟩
      change a 7 = (a 3 - a 2) * 9
      clear hbig
      omega
    · refine ⟨10, ?_⟩
      change a 8 = (a 3 - a 2) * 10
      clear hbig
      omega
  · change a 8 ≤ 15 * (a 3 - a 2)
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h2_case_02 (a : ℕ → ℕ) (A : Finset ℕ) (hcommon : ∀ d : ℕ, (∀ i : Fin 9, d ∣ a i.val) → d ∣ (1 : ℕ))
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep2 : a 2 < a 3)
    (h9 : a 2 + a 6 = a 3 + a 5)
    (hb0 : a 3 + a 8 = a 4 + a 7)
    (hb1 : a 4 + a 8 = a 5 + a 7)
    (hb2 : a 5 + a 8 = a 6 + a 7)
    (hb3 : a 0 + a 4 = a 1 + a 2)
    (hb4 : a 1 + a 6 = a 2 + a 4)
    (hb6 : a 1 + a 8 = a 4 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  exfalso
  apply oma_freiman_size9_h2_exclude_common_scale (d := a 3 - a 2) hcommon hbig
  · intro i
    fin_cases i
    · refine ⟨0, ?_⟩
      change a 0 = (a 3 - a 2) * 0
      clear hbig h9 hb0 hb1 hb2 hb3 hb4 hb6
      omega
    · refine ⟨2, ?_⟩
      change a 1 = (a 3 - a 2) * 2
      clear hbig hb1 hb4 hb6
      omega
    · refine ⟨4, ?_⟩
      change a 2 = (a 3 - a 2) * 4
      clear hbig hb6
      omega
    · refine ⟨5, ?_⟩
      change a 3 = (a 3 - a 2) * 5
      clear hbig hb6
      omega
    · refine ⟨6, ?_⟩
      change a 4 = (a 3 - a 2) * 6
      clear hbig hb6
      omega
    · refine ⟨7, ?_⟩
      change a 5 = (a 3 - a 2) * 7
      clear hbig hb6
      omega
    · refine ⟨8, ?_⟩
      change a 6 = (a 3 - a 2) * 8
      clear hbig hb6
      omega
    · refine ⟨11, ?_⟩
      change a 7 = (a 3 - a 2) * 11
      clear hbig
      omega
    · refine ⟨12, ?_⟩
      change a 8 = (a 3 - a 2) * 12
      clear hbig
      omega
  · change a 8 ≤ 15 * (a 3 - a 2)
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h2_case_03 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep6 : a 6 < a 7)
    (h4 : a 1 + a 6 ≠ a 7)
    (h5 : a 1 + a 5 ≠ a 6)
    (h8 : a 1 + a 8 ≠ a 2 + a 7)
    (h9 : a 2 + a 6 = a 3 + a 5)
    (hb0 : a 3 + a 8 = a 4 + a 7)
    (hb1 : a 4 + a 8 = a 5 + a 7)
    (hb2 : a 5 + a 8 = a 6 + a 7)
    (hb3 : a 0 + a 4 = a 1 + a 2)
    (hb4 : a 1 + a 6 = a 2 + a 4)
    (hb5 : a 1 + a 8 ≠ a 2 + a 6)
    (hb6 : a 1 + a 8 ≠ a 4 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h2_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 5), (1, 6), (1, 8), (2, 5), (2,
    6), (2, 7), (2, 8), (3, 6), (3, 8), (4, 6), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 6), (1, 5)), ((0, 6), (2, 5)), ((1, 6), (2, 5)), ((1, 8), (2, 5)), ((1, 8), (2,
    6)), ((1, 8), (2, 7)), ((1, 8), (3, 6)), ((1, 8), (4, 6)), ((2, 7), (3, 6)), ((2, 7),
    (4, 6)), ((2, 8), (3, 6)), ((2, 8), (4, 6)), ((3, 8), (4, 6))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 6 ≠ a 1 + a 5
    clear hstep0 hstep6 h4 h8 h9 hb0 hb1 hb2 hb3 hb4 hb5 hb6
    omega
  · change a 0 + a 6 ≠ a 2 + a 5
    clear hzero hstep6 h4 h5 h8 hb5 hb6
    omega
  · change a 1 + a 6 ≠ a 2 + a 5
    clear hzero hstep6 h4 h5 h8 hb5 hb6
    omega
  · change a 1 + a 8 ≠ a 2 + a 5
    clear hzero hstep0 h4 h5 h8 h9 hb0 hb2 hb3 hb5 hb6
    omega
  · change a 1 + a 8 ≠ a 2 + a 6
    clear hzero hstep0 hstep6 h4 h5 h8 h9 hb0 hb1 hb2 hb3 hb4 hb6
    omega
  · change a 1 + a 8 ≠ a 2 + a 7
    clear hzero hstep0 hstep6 h4 h5 h9 hb0 hb1 hb2 hb3 hb4 hb5 hb6
    omega
  · change a 1 + a 8 ≠ a 3 + a 6
    clear hstep0 hstep6 h5 h8 h9 hb5 hb6
    omega
  · change a 1 + a 8 ≠ a 4 + a 6
    clear hzero hstep0 hstep6 h4 h5 h8 h9 hb0 hb1 hb2 hb3 hb4 hb5
    omega
  · change a 2 + a 7 ≠ a 3 + a 6
    clear hzero hstep0 hstep6 h4 h5 h8 hb0 hb2 hb3 hb6
    omega
  · change a 2 + a 7 ≠ a 4 + a 6
    clear hstep0 hstep6 h5 h8 h9 hb0 hb1 hb2 hb4 hb5 hb6
    omega
  · change a 2 + a 8 ≠ a 3 + a 6
    clear hzero hstep0 h4 h5 h8 hb0 hb1 hb3 hb4 hb5 hb6
    omega
  · change a 2 + a 8 ≠ a 4 + a 6
    clear hzero hstep0 hstep6 h4 h5 h8 hb2 hb3 hb6
    omega
  · change a 3 + a 8 ≠ a 4 + a 6
    clear hzero hstep0 h4 h5 h8 h9 hb1 hb2 hb3 hb4 hb5 hb6
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h2_case_04 (a : ℕ → ℕ) (A : Finset ℕ) (hcommon : ∀ d : ℕ, (∀ i : Fin 9, d ∣ a i.val) → d ∣ (1 : ℕ))
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep2 : a 2 < a 3)
    (h9 : a 2 + a 6 = a 3 + a 5)
    (hb0 : a 3 + a 8 = a 4 + a 7)
    (hb1 : a 4 + a 8 = a 5 + a 7)
    (hb2 : a 5 + a 8 = a 6 + a 7)
    (hb3 : a 0 + a 4 = a 1 + a 2)
    (hb7 : a 1 + a 6 = a 2 + a 3)
    (hb8 : a 2 + a 8 = a 4 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  exfalso
  apply oma_freiman_size9_h2_exclude_common_scale (d := a 3 - a 2) hcommon hbig
  · intro i
    fin_cases i
    · refine ⟨0, ?_⟩
      change a 0 = (a 3 - a 2) * 0
      clear hbig h9 hb0 hb1 hb2 hb3 hb7 hb8
      omega
    · refine ⟨2, ?_⟩
      change a 1 = (a 3 - a 2) * 2
      clear hbig hb1 hb7 hb8
      omega
    · refine ⟨5, ?_⟩
      change a 2 = (a 3 - a 2) * 5
      clear hbig hb8
      omega
    · refine ⟨6, ?_⟩
      change a 3 = (a 3 - a 2) * 6
      clear hbig hb8
      omega
    · refine ⟨7, ?_⟩
      change a 4 = (a 3 - a 2) * 7
      clear hbig hb8
      omega
    · refine ⟨8, ?_⟩
      change a 5 = (a 3 - a 2) * 8
      clear hbig hb8
      omega
    · refine ⟨9, ?_⟩
      change a 6 = (a 3 - a 2) * 9
      clear hbig hb8
      omega
    · refine ⟨10, ?_⟩
      change a 7 = (a 3 - a 2) * 10
      clear hbig
      omega
    · refine ⟨11, ?_⟩
      change a 8 = (a 3 - a 2) * 11
      clear hbig
      omega
  · change a 8 ≤ 15 * (a 3 - a 2)
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h2_case_05 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep6 : a 6 < a 7)
    (h4 : a 1 + a 6 ≠ a 7)
    (h5 : a 1 + a 5 ≠ a 6)
    (h9 : a 2 + a 6 = a 3 + a 5)
    (hb0 : a 3 + a 8 = a 4 + a 7)
    (hb1 : a 4 + a 8 = a 5 + a 7)
    (hb2 : a 5 + a 8 = a 6 + a 7)
    (hb3 : a 0 + a 4 = a 1 + a 2)
    (hb4 : a 1 + a 6 ≠ a 2 + a 4)
    (hb7 : a 1 + a 6 = a 2 + a 3)
    (hb8 : a 2 + a 8 ≠ a 4 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h2_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 5), (1, 6), (2, 4), (2, 5), (2,
    6), (2, 7), (2, 8), (3, 6), (3, 8), (4, 6), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 5), (2, 4)), ((0, 6), (1, 5)), ((0, 6), (2, 4)), ((0, 6), (2, 5)), ((1, 5), (2,
    4)), ((1, 6), (2, 4)), ((1, 6), (2, 5)), ((2, 7), (3, 6)), ((2, 7), (4, 6)), ((2, 8),
    (3, 6)), ((2, 8), (4, 6)), ((3, 8), (4, 6))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 5 ≠ a 2 + a 4
    clear hzero hstep6 h4 h5 hb0 hb1 hb2 hb4 hb8
    omega
  · change a 0 + a 6 ≠ a 1 + a 5
    clear hstep0 hstep6 h4 h9 hb0 hb1 hb2 hb3 hb4 hb7 hb8
    omega
  · change a 0 + a 6 ≠ a 2 + a 4
    clear hzero hstep6 h4 h5 hb1 hb4 hb8
    omega
  · change a 0 + a 6 ≠ a 2 + a 5
    clear hzero hstep6 h4 h5 hb0 hb4 hb8
    omega
  · change a 1 + a 5 ≠ a 2 + a 4
    clear hzero hstep6 h4 h5 hb0 hb1 hb2 hb4 hb8
    omega
  · change a 1 + a 6 ≠ a 2 + a 4
    clear hzero hstep0 hstep6 h4 h5 h9 hb0 hb1 hb2 hb3 hb7 hb8
    omega
  · change a 1 + a 6 ≠ a 2 + a 5
    clear hzero hstep6 h4 h5 hb0 hb4 hb8
    omega
  · change a 2 + a 7 ≠ a 3 + a 6
    clear hzero hstep0 hstep6 h4 h5 h9 hb1 hb2 hb3 hb4 hb7
    omega
  · change a 2 + a 7 ≠ a 4 + a 6
    clear hstep0 hstep6 h5 h9 hb0 hb1 hb2 hb4 hb7 hb8
    omega
  · change a 2 + a 8 ≠ a 3 + a 6
    clear hzero hstep0 h4 h5 hb0 hb1 hb3 hb4 hb7 hb8
    omega
  · change a 2 + a 8 ≠ a 4 + a 6
    clear hzero hstep0 hstep6 h4 h5 h9 hb0 hb1 hb2 hb3 hb4 hb7
    omega
  · change a 3 + a 8 ≠ a 4 + a 6
    clear hzero hstep0 h4 h5 h9 hb1 hb2 hb3 hb4 hb7 hb8
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h2_case_06 (a : ℕ → ℕ) (A : Finset ℕ) (hcommon : ∀ d : ℕ, (∀ i : Fin 9, d ∣ a i.val) → d ∣ (1 : ℕ))
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep2 : a 2 < a 3)
    (h9 : a 2 + a 6 = a 3 + a 5)
    (hb0 : a 3 + a 8 = a 4 + a 7)
    (hb1 : a 4 + a 8 = a 5 + a 7)
    (hb2 : a 5 + a 8 = a 6 + a 7)
    (hb3 : a 0 + a 4 = a 1 + a 2)
    (hb9 : a 2 + a 8 = a 4 + a 6)
    (hb10 : a 1 + a 8 = a 2 + a 4) :
    20 ≤ (restrictedSumset A).card := by
  exfalso
  apply oma_freiman_size9_h2_exclude_common_scale (d := a 3 - a 2) hcommon hbig
  · intro i
    fin_cases i
    · refine ⟨0, ?_⟩
      change a 0 = (a 3 - a 2) * 0
      clear hbig h9 hb0 hb1 hb2 hb3 hb9 hb10
      omega
    · refine ⟨2, ?_⟩
      change a 1 = (a 3 - a 2) * 2
      clear hbig hb1 hb9 hb10
      omega
    · refine ⟨6, ?_⟩
      change a 2 = (a 3 - a 2) * 6
      clear hbig
      omega
    · refine ⟨7, ?_⟩
      change a 3 = (a 3 - a 2) * 7
      clear hbig
      omega
    · refine ⟨8, ?_⟩
      change a 4 = (a 3 - a 2) * 8
      clear hbig
      omega
    · refine ⟨9, ?_⟩
      change a 5 = (a 3 - a 2) * 9
      clear hbig
      omega
    · refine ⟨10, ?_⟩
      change a 6 = (a 3 - a 2) * 10
      clear hbig
      omega
    · refine ⟨11, ?_⟩
      change a 7 = (a 3 - a 2) * 11
      clear hbig
      omega
    · refine ⟨12, ?_⟩
      change a 8 = (a 3 - a 2) * 12
      clear hbig
      omega
  · change a 8 ≤ 15 * (a 3 - a 2)
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h2_case_07 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (h6 : a 1 + a 7 ≠ a 8)
    (h8 : a 1 + a 8 ≠ a 2 + a 7)
    (h9 : a 2 + a 6 = a 3 + a 5)
    (hb0 : a 3 + a 8 = a 4 + a 7)
    (hb1 : a 4 + a 8 = a 5 + a 7)
    (hb2 : a 5 + a 8 = a 6 + a 7)
    (hb3 : a 0 + a 4 = a 1 + a 2)
    (hb4 : a 1 + a 6 ≠ a 2 + a 4)
    (hb7 : a 1 + a 6 ≠ a 2 + a 3)
    (hb9 : a 2 + a 8 = a 4 + a 6)
    (hb10 : a 1 + a 8 ≠ a 2 + a 4) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h2_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (2,
    4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 5), (2, 4)), ((0, 6), (2, 4)), ((0, 6), (2, 5)), ((0, 7), (2, 4)), ((0, 7), (2,
    5)), ((0, 7), (2, 6)), ((0, 8), (1, 7)), ((0, 8), (2, 4)), ((0, 8), (2, 5)), ((0, 8),
    (2, 6)), ((0, 8), (2, 7)), ((1, 7), (2, 4)), ((1, 7), (2, 5)), ((1, 7), (2, 6)), ((1,
    8), (2, 4)), ((1, 8), (2, 5)), ((1, 8), (2, 6)), ((1, 8), (2, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 5 ≠ a 2 + a 4
    clear hzero hstep2 h6 h8 hb4 hb7 hb9 hb10
    omega
  · change a 0 + a 6 ≠ a 2 + a 4
    clear hzero hstep0 hstep2 h6 h8 hb2 hb4 hb7 hb9 hb10
    omega
  · change a 0 + a 6 ≠ a 2 + a 5
    clear hzero hstep2 h6 h8 hb1 hb4 hb7 hb9 hb10
    omega
  · change a 0 + a 7 ≠ a 2 + a 4
    clear hzero hstep0 hstep1 hstep2 h6 h9 hb0 hb4 hb7 hb10
    omega
  · change a 0 + a 7 ≠ a 2 + a 5
    clear hzero hstep0 hstep2 h6 h8 h9 hb0 hb1 hb4 hb7 hb10
    omega
  · change a 0 + a 7 ≠ a 2 + a 6
    clear hzero hstep0 h6 h8 hb0 hb1 hb4 hb7 hb10
    omega
  · change a 0 + a 8 ≠ a 1 + a 7
    clear hstep0 hstep1 hstep2 h8 h9 hb0 hb1 hb2 hb3 hb4 hb7 hb9 hb10
    omega
  · change a 0 + a 8 ≠ a 2 + a 4
    clear hzero hstep0 hstep1 hstep2 h6 h8 h9 hb0 hb1 hb2 hb7 hb10
    omega
  · change a 0 + a 8 ≠ a 2 + a 5
    clear hzero hstep0 hstep1 hstep2 h6 h9 hb0 hb1 hb4 hb7 hb10
    omega
  · change a 0 + a 8 ≠ a 2 + a 6
    clear hzero hstep0 hstep2 h6 h8 h9 hb0 hb1 hb2 hb4 hb7 hb10
    omega
  · change a 0 + a 8 ≠ a 2 + a 7
    clear hzero hstep2 h6 h8 hb1 hb4 hb7 hb9 hb10
    omega
  · change a 1 + a 7 ≠ a 2 + a 4
    clear hzero hstep0 hstep1 hstep2 h6 h8 hb0 hb1 hb3 hb4 hb10
    omega
  · change a 1 + a 7 ≠ a 2 + a 5
    clear hzero hstep0 hstep1 hstep2 h6 h8 hb3 hb7 hb10
    omega
  · change a 1 + a 7 ≠ a 2 + a 6
    clear hzero hstep0 hstep1 hstep2 h6 hb1 hb3 hb4 hb7 hb10
    omega
  · change a 1 + a 8 ≠ a 2 + a 4
    clear hzero hstep0 hstep1 hstep2 h6 h8 h9 hb0 hb1 hb2 hb3 hb4 hb7 hb9
    omega
  · change a 1 + a 8 ≠ a 2 + a 5
    clear hzero hstep0 hstep1 hstep2 h6 h8 hb0 hb3 hb4 hb10
    omega
  · change a 1 + a 8 ≠ a 2 + a 6
    clear hzero hstep0 hstep1 hstep2 h6 h8 hb2 hb3 hb7 hb10
    omega
  · change a 1 + a 8 ≠ a 2 + a 7
    clear hzero hstep0 hstep1 hstep2 h6 h9 hb0 hb1 hb2 hb3 hb4 hb7 hb9 hb10
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h2_case_08 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep1 : a 1 < a 2)
    (hstep6 : a 6 < a 7)
    (h4 : a 1 + a 6 ≠ a 7)
    (h5 : a 1 + a 5 ≠ a 6)
    (h7 : a 1 + a 4 ≠ a 2 + a 3)
    (h8 : a 1 + a 8 ≠ a 2 + a 7)
    (h9 : a 2 + a 6 = a 3 + a 5)
    (hb0 : a 3 + a 8 = a 4 + a 7)
    (hb1 : a 4 + a 8 = a 5 + a 7)
    (hb2 : a 5 + a 8 = a 6 + a 7)
    (hb3 : a 0 + a 4 = a 1 + a 2)
    (hb4 : a 1 + a 6 ≠ a 2 + a 4)
    (hb7 : a 1 + a 6 ≠ a 2 + a 3)
    (hb9 : a 2 + a 8 ≠ a 4 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h2_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 5), (1, 6), (2, 3), (2, 4), (2,
    5), (2, 6), (2, 7), (2, 8), (3, 8), (4, 6), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (2, 3)), ((0, 5), (2, 3)), ((0, 5), (2, 4)), ((0, 6), (1, 5)), ((0, 6), (2,
    3)), ((0, 6), (2, 4)), ((0, 6), (2, 5)), ((1, 5), (2, 3)), ((1, 5), (2, 4)), ((1, 6),
    (2, 3)), ((1, 6), (2, 4)), ((1, 6), (2, 5)), ((2, 7), (4, 6)), ((2, 8), (4, 6)), ((3,
    8), (4, 6))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 2 + a 3
    clear hzero hstep6 h4 h5 h7 h8 hb1 hb4 hb7 hb9
    omega
  · change a 0 + a 5 ≠ a 2 + a 3
    clear hzero hstep0 hstep6 h4 h5 h7 h8 hb0 hb4 hb7 hb9
    omega
  · change a 0 + a 5 ≠ a 2 + a 4
    clear hzero hstep6 h4 h5 h7 h8 hb4 hb7 hb9
    omega
  · change a 0 + a 6 ≠ a 1 + a 5
    clear hstep0 hstep1 hstep6 h4 h7 h8 h9 hb0 hb1 hb2 hb3 hb4 hb7 hb9
    omega
  · change a 0 + a 6 ≠ a 2 + a 3
    clear hzero hstep0 hstep1 hstep6 h4 h5 h8 hb2 hb4 hb7 hb9
    omega
  · change a 0 + a 6 ≠ a 2 + a 4
    clear hzero hstep0 hstep6 h4 h5 h7 h8 hb2 hb4 hb7 hb9
    omega
  · change a 0 + a 6 ≠ a 2 + a 5
    clear hzero hstep6 h4 h5 h7 h8 hb1 hb4 hb7 hb9
    omega
  · change a 1 + a 5 ≠ a 2 + a 3
    clear hzero hstep0 hstep1 hstep6 h4 h5 h7 h8 h9 hb1 hb3 hb7 hb9
    omega
  · change a 1 + a 5 ≠ a 2 + a 4
    clear hzero hstep0 hstep1 hstep6 h4 h5 h7 h9 hb0 hb2 hb3 hb4 hb7 hb9
    omega
  · change a 1 + a 6 ≠ a 2 + a 3
    clear hzero hstep0 hstep1 hstep6 h4 h5 h7 h8 h9 hb0 hb1 hb2 hb3 hb4 hb9
    omega
  · change a 1 + a 6 ≠ a 2 + a 4
    clear hzero hstep0 hstep1 hstep6 h4 h5 h7 h8 h9 hb0 hb1 hb2 hb3 hb7 hb9
    omega
  · change a 1 + a 6 ≠ a 2 + a 5
    clear hzero hstep0 hstep1 hstep6 h4 h5 h7 h9 hb0 hb1 hb3 hb4 hb7 hb9
    omega
  · change a 2 + a 7 ≠ a 4 + a 6
    clear hstep0 hstep1 hstep6 h5 h7 h8 h9 hb0 hb1 hb2 hb4 hb7 hb9
    omega
  · change a 2 + a 8 ≠ a 4 + a 6
    clear hzero hstep0 hstep1 hstep6 h4 h5 h7 h8 h9 hb0 hb1 hb2 hb3 hb4 hb7
    omega
  · change a 3 + a 8 ≠ a 4 + a 6
    clear hzero hstep0 hstep1 h4 h5 h7 h8 h9 hb1 hb2 hb3 hb4 hb7 hb9
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h2_case_09 (a : ℕ → ℕ) (A : Finset ℕ) (hcommon : ∀ d : ℕ, (∀ i : Fin 9, d ∣ a i.val) → d ∣ (1 : ℕ))
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep2 : a 2 < a 3)
    (h9 : a 2 + a 6 = a 3 + a 5)
    (hb0 : a 3 + a 8 = a 4 + a 7)
    (hb1 : a 4 + a 8 = a 5 + a 7)
    (hb2 : a 5 + a 8 = a 6 + a 7)
    (hb11 : a 1 + a 6 = a 2 + a 4)
    (hb12 : a 0 + a 5 = a 1 + a 2)
    (hb13 : a 2 + a 7 = a 3 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  exfalso
  apply oma_freiman_size9_h2_exclude_common_scale (d := a 3 - a 2) hcommon hbig
  · intro i
    fin_cases i
    · refine ⟨0, ?_⟩
      change a 0 = (a 3 - a 2) * 0
      clear hbig h9 hb0 hb1 hb2 hb11 hb12 hb13
      omega
    · refine ⟨3, ?_⟩
      change a 1 = (a 3 - a 2) * 3
      clear hbig hb11 hb13
      omega
    · refine ⟨5, ?_⟩
      change a 2 = (a 3 - a 2) * 5
      clear hbig hb13
      omega
    · refine ⟨6, ?_⟩
      change a 3 = (a 3 - a 2) * 6
      clear hbig hb13
      omega
    · refine ⟨7, ?_⟩
      change a 4 = (a 3 - a 2) * 7
      clear hbig hb13
      omega
    · refine ⟨8, ?_⟩
      change a 5 = (a 3 - a 2) * 8
      clear hbig hb13
      omega
    · refine ⟨9, ?_⟩
      change a 6 = (a 3 - a 2) * 9
      clear hbig hb13
      omega
    · refine ⟨10, ?_⟩
      change a 7 = (a 3 - a 2) * 10
      clear hbig
      omega
    · refine ⟨11, ?_⟩
      change a 8 = (a 3 - a 2) * 11
      clear hbig
      omega
  · change a 8 ≤ 15 * (a 3 - a 2)
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h2_case_10 (a : ℕ → ℕ) (A : Finset ℕ) (hcommon : ∀ d : ℕ, (∀ i : Fin 9, d ∣ a i.val) → d ∣ (1 : ℕ))
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep2 : a 2 < a 3)
    (h9 : a 2 + a 6 = a 3 + a 5)
    (hb0 : a 3 + a 8 = a 4 + a 7)
    (hb1 : a 4 + a 8 = a 5 + a 7)
    (hb2 : a 5 + a 8 = a 6 + a 7)
    (hb11 : a 1 + a 6 = a 2 + a 4)
    (hb12 : a 0 + a 5 = a 1 + a 2)
    (hb14 : a 2 + a 7 = a 4 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  exfalso
  apply oma_freiman_size9_h2_exclude_common_scale (d := a 3 - a 2) hcommon hbig
  · intro i
    fin_cases i
    · refine ⟨0, ?_⟩
      change a 0 = (a 3 - a 2) * 0
      clear hbig h9 hb0 hb1 hb2 hb11 hb12 hb14
      omega
    · refine ⟨3, ?_⟩
      change a 1 = (a 3 - a 2) * 3
      clear hbig hb11 hb14
      omega
    · refine ⟨5, ?_⟩
      change a 2 = (a 3 - a 2) * 5
      clear hbig hb14
      omega
    · refine ⟨6, ?_⟩
      change a 3 = (a 3 - a 2) * 6
      clear hbig hb14
      omega
    · refine ⟨7, ?_⟩
      change a 4 = (a 3 - a 2) * 7
      clear hbig hb14
      omega
    · refine ⟨8, ?_⟩
      change a 5 = (a 3 - a 2) * 8
      clear hbig hb14
      omega
    · refine ⟨9, ?_⟩
      change a 6 = (a 3 - a 2) * 9
      clear hbig hb14
      omega
    · refine ⟨11, ?_⟩
      change a 7 = (a 3 - a 2) * 11
      clear hbig
      omega
    · refine ⟨12, ?_⟩
      change a 8 = (a 3 - a 2) * 12
      clear hbig
      omega
  · change a 8 ≤ 15 * (a 3 - a 2)
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h2_case_11 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep6 : a 6 < a 7)
    (h3 : a 1 + a 4 ≠ a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (h5 : a 1 + a 5 ≠ a 6)
    (h8 : a 1 + a 8 ≠ a 2 + a 7)
    (h9 : a 2 + a 6 = a 3 + a 5)
    (hb0 : a 3 + a 8 = a 4 + a 7)
    (hb1 : a 4 + a 8 = a 5 + a 7)
    (hb2 : a 5 + a 8 = a 6 + a 7)
    (hb11 : a 1 + a 6 = a 2 + a 4)
    (hb12 : a 0 + a 5 = a 1 + a 2)
    (hb13 : a 2 + a 7 ≠ a 3 + a 6)
    (hb14 : a 2 + a 7 ≠ a 4 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h2_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 4), (1, 5), (1, 6), (1, 8), (2,
    5), (2, 6), (2, 7), (2, 8), (3, 8), (4, 6), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 5), (1, 4)), ((0, 6), (1, 4)), ((0, 6), (1, 5)), ((0, 6), (2, 5)), ((1, 6), (2,
    5)), ((1, 8), (2, 5)), ((1, 8), (2, 6)), ((1, 8), (2, 7)), ((1, 8), (4, 6)), ((2, 7),
    (4, 6)), ((2, 8), (4, 6)), ((3, 8), (4, 6))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 5 ≠ a 1 + a 4
    clear hstep0 hstep6 h4 h5 h8 h9 hb0 hb1 hb2 hb11 hb12 hb13 hb14
    omega
  · change a 0 + a 6 ≠ a 1 + a 4
    clear hzero hstep6 h3 h4 h5 h8 hb11 hb13 hb14
    omega
  · change a 0 + a 6 ≠ a 1 + a 5
    clear hstep0 hstep6 h3 h4 h8 h9 hb0 hb1 hb2 hb11 hb12 hb13 hb14
    omega
  · change a 0 + a 6 ≠ a 2 + a 5
    clear hzero hstep6 h3 h4 h5 h8 hb13 hb14
    omega
  · change a 1 + a 6 ≠ a 2 + a 5
    clear hzero hstep6 h3 h4 h5 h8 hb13 hb14
    omega
  · change a 1 + a 8 ≠ a 2 + a 5
    clear hzero hstep0 h3 h4 h5 h8 h9 hb0 hb2 hb12 hb13 hb14
    omega
  · change a 1 + a 8 ≠ a 2 + a 6
    clear hzero hstep0 hstep6 h3 h4 h5 h8 hb0 hb2 hb12 hb14
    omega
  · change a 1 + a 8 ≠ a 2 + a 7
    clear hzero hstep0 hstep6 h3 h4 h5 h9 hb0 hb1 hb2 hb11 hb12 hb13 hb14
    omega
  · change a 1 + a 8 ≠ a 4 + a 6
    clear hstep0 hstep6 h3 h5 h8 h9 hb0 hb1 hb13 hb14
    omega
  · change a 2 + a 7 ≠ a 4 + a 6
    clear hzero hstep0 hstep6 h3 h4 h5 h8 h9 hb0 hb1 hb2 hb11 hb12 hb13
    omega
  · change a 2 + a 8 ≠ a 4 + a 6
    clear hzero hstep0 hstep6 h3 h4 h5 h8 h9 hb1 hb2 hb11 hb12 hb14
    omega
  · change a 3 + a 8 ≠ a 4 + a 6
    clear hzero hstep0 h3 h4 h5 h8 h9 hb1 hb2 hb11 hb12 hb13 hb14
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h2_case_12 (a : ℕ → ℕ) (A : Finset ℕ) (hcommon : ∀ d : ℕ, (∀ i : Fin 9, d ∣ a i.val) → d ∣ (1 : ℕ))
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep2 : a 2 < a 3)
    (h9 : a 2 + a 6 = a 3 + a 5)
    (hb0 : a 3 + a 8 = a 4 + a 7)
    (hb1 : a 4 + a 8 = a 5 + a 7)
    (hb2 : a 5 + a 8 = a 6 + a 7)
    (hb11 : a 1 + a 6 = a 2 + a 4)
    (hb15 : a 0 + a 6 = a 1 + a 2)
    (hb16 : a 1 + a 8 = a 2 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  exfalso
  apply oma_freiman_size9_h2_exclude_common_scale (d := a 3 - a 2) hcommon hbig
  · intro i
    fin_cases i
    · refine ⟨0, ?_⟩
      change a 0 = (a 3 - a 2) * 0
      clear hbig h9 hb0 hb1 hb2 hb11 hb15 hb16
      omega
    · refine ⟨4, ?_⟩
      change a 1 = (a 3 - a 2) * 4
      clear hbig hb11 hb16
      omega
    · refine ⟨6, ?_⟩
      change a 2 = (a 3 - a 2) * 6
      clear hbig hb16
      omega
    · refine ⟨7, ?_⟩
      change a 3 = (a 3 - a 2) * 7
      clear hbig hb16
      omega
    · refine ⟨8, ?_⟩
      change a 4 = (a 3 - a 2) * 8
      clear hbig hb16
      omega
    · refine ⟨9, ?_⟩
      change a 5 = (a 3 - a 2) * 9
      clear hbig hb16
      omega
    · refine ⟨10, ?_⟩
      change a 6 = (a 3 - a 2) * 10
      clear hbig hb16
      omega
    · refine ⟨11, ?_⟩
      change a 7 = (a 3 - a 2) * 11
      clear hbig
      omega
    · refine ⟨12, ?_⟩
      change a 8 = (a 3 - a 2) * 12
      clear hbig
      omega
  · change a 8 ≤ 15 * (a 3 - a 2)
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h2_case_13 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep6 : a 6 < a 7)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h5 : a 1 + a 5 ≠ a 6)
    (h8 : a 1 + a 8 ≠ a 2 + a 7)
    (h9 : a 2 + a 6 = a 3 + a 5)
    (hb0 : a 3 + a 8 = a 4 + a 7)
    (hb1 : a 4 + a 8 = a 5 + a 7)
    (hb2 : a 5 + a 8 = a 6 + a 7)
    (hb11 : a 1 + a 6 = a 2 + a 4)
    (hb15 : a 0 + a 6 = a 1 + a 2)
    (hb16 : a 1 + a 8 ≠ a 2 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h2_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (1,
    8), (2, 5), (2, 6), (2, 7), (2, 8), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 5), (1, 3)), ((0, 5), (1, 4)), ((0, 6), (1, 3)), ((0, 6), (1,
    4)), ((0, 6), (1, 5)), ((0, 6), (2, 5)), ((1, 6), (2, 5)), ((1, 8), (2, 5)), ((1, 8),
    (2, 6)), ((1, 8), (2, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear hstep0 hstep6 h3 h5 h8 h9 hb0 hb1 hb2 hb11 hb15 hb16
    omega
  · change a 0 + a 5 ≠ a 1 + a 3
    clear hzero hstep6 h2 h3 h5 h8 hb11 hb16
    omega
  · change a 0 + a 5 ≠ a 1 + a 4
    clear hstep0 hstep6 h2 h5 h8 h9 hb0 hb1 hb2 hb11 hb15 hb16
    omega
  · change a 0 + a 6 ≠ a 1 + a 3
    clear hzero hstep6 h2 h3 h5 h8 hb11 hb16
    omega
  · change a 0 + a 6 ≠ a 1 + a 4
    clear hzero hstep6 h2 h3 h5 h8 hb2 hb11 hb16
    omega
  · change a 0 + a 6 ≠ a 1 + a 5
    clear hstep0 hstep6 h2 h3 h8 h9 hb0 hb1 hb2 hb11 hb15 hb16
    omega
  · change a 0 + a 6 ≠ a 2 + a 5
    clear hzero hstep6 h2 h3 h5 h8 hb16
    omega
  · change a 1 + a 6 ≠ a 2 + a 5
    clear hzero hstep6 h2 h3 h5 h8 hb16
    omega
  · change a 1 + a 8 ≠ a 2 + a 5
    clear hzero hstep0 h2 h3 h5 h8 h9 hb0 hb2 hb15 hb16
    omega
  · change a 1 + a 8 ≠ a 2 + a 6
    clear hzero hstep0 hstep6 h2 h3 h5 h8 h9 hb0 hb1 hb2 hb11 hb15
    omega
  · change a 1 + a 8 ≠ a 2 + a 7
    clear hzero hstep0 hstep6 h2 h3 h5 h9 hb0 hb1 hb2 hb11 hb15 hb16
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h2_case_14 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep1 : a 1 < a 2)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h5 : a 1 + a 5 ≠ a 6)
    (h9 : a 2 + a 6 = a 3 + a 5)
    (hb0 : a 3 + a 8 = a 4 + a 7)
    (hb1 : a 4 + a 8 = a 5 + a 7)
    (hb2 : a 5 + a 8 = a 6 + a 7)
    (hb3 : a 0 + a 4 ≠ a 1 + a 2)
    (hb11 : a 1 + a 6 = a 2 + a 4)
    (hb12 : a 0 + a 5 ≠ a 1 + a 2)
    (hb15 : a 0 + a 6 ≠ a 1 + a 2) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h2_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (1, 5), (1,
    6), (2, 5), (2, 6), (2, 7), (2, 8), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (1, 3)), ((0, 5), (1, 2)), ((0, 5), (1,
    3)), ((0, 5), (1, 4)), ((0, 6), (1, 2)), ((0, 6), (1, 3)), ((0, 6), (1, 4)), ((0, 6),
    (1, 5)), ((0, 6), (2, 5)), ((1, 6), (2, 5))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear hstep0 hstep1 h2 h3 h5 h9 hb0 hb1 hb2 hb3 hb11 hb12 hb15
    omega
  · change a 0 + a 4 ≠ a 1 + a 2
    clear hzero hstep0 hstep1 h1 h2 h3 h5 h9 hb0 hb1 hb2 hb11 hb12 hb15
    omega
  · change a 0 + a 4 ≠ a 1 + a 3
    clear hstep0 hstep1 h1 h3 h5 h9 hb0 hb1 hb2 hb3 hb11 hb12 hb15
    omega
  · change a 0 + a 5 ≠ a 1 + a 2
    clear hzero hstep0 hstep1 h1 h2 h3 h5 h9 hb0 hb1 hb2 hb3 hb11 hb15
    omega
  · change a 0 + a 5 ≠ a 1 + a 3
    clear hzero hstep0 hstep1 h1 h2 h3 h5 hb0 hb11 hb12 hb15
    omega
  · change a 0 + a 5 ≠ a 1 + a 4
    clear hstep0 hstep1 h1 h2 h5 h9 hb0 hb1 hb2 hb3 hb11 hb12 hb15
    omega
  · change a 0 + a 6 ≠ a 1 + a 2
    clear hzero hstep0 hstep1 h1 h2 h3 h5 h9 hb0 hb1 hb2 hb3 hb11 hb12
    omega
  · change a 0 + a 6 ≠ a 1 + a 3
    clear hzero hstep0 hstep1 h1 h2 h3 h5 hb0 hb1 hb2 hb3 hb11 hb15
    omega
  · change a 0 + a 6 ≠ a 1 + a 4
    clear hzero hstep0 hstep1 h1 h2 h3 h5 hb2 hb11 hb12 hb15
    omega
  · change a 0 + a 6 ≠ a 1 + a 5
    clear hstep0 hstep1 h1 h2 h3 h9 hb0 hb1 hb2 hb3 hb11 hb12 hb15
    omega
  · change a 0 + a 6 ≠ a 2 + a 5
    clear hzero h1 h2 h3 h5 h9 hb0 hb3 hb12 hb15
    omega
  · change a 1 + a 6 ≠ a 2 + a 5
    clear hzero hstep0 h1 h2 h3 h5 h9 hb0 hb3 hb12 hb15
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h2_case_15 (a : ℕ → ℕ) (A : Finset ℕ) (hcommon : ∀ d : ℕ, (∀ i : Fin 9, d ∣ a i.val) → d ∣ (1 : ℕ))
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep2 : a 2 < a 3)
    (h9 : a 2 + a 6 = a 3 + a 5)
    (hb0 : a 3 + a 8 = a 4 + a 7)
    (hb1 : a 4 + a 8 = a 5 + a 7)
    (hb2 : a 5 + a 8 = a 6 + a 7)
    (hb17 : a 2 + a 8 = a 4 + a 6)
    (hb18 : a 1 + a 7 = a 2 + a 4)
    (hb19 : a 0 + a 5 = a 1 + a 2) :
    20 ≤ (restrictedSumset A).card := by
  exfalso
  apply oma_freiman_size9_h2_exclude_common_scale (d := a 3 - a 2) hcommon hbig
  · intro i
    fin_cases i
    · refine ⟨0, ?_⟩
      change a 0 = (a 3 - a 2) * 0
      clear hbig h9 hb0 hb1 hb2 hb17 hb18 hb19
      omega
    · refine ⟨3, ?_⟩
      change a 1 = (a 3 - a 2) * 3
      clear hbig hb17 hb18
      omega
    · refine ⟨6, ?_⟩
      change a 2 = (a 3 - a 2) * 6
      clear hbig
      omega
    · refine ⟨7, ?_⟩
      change a 3 = (a 3 - a 2) * 7
      clear hbig
      omega
    · refine ⟨8, ?_⟩
      change a 4 = (a 3 - a 2) * 8
      clear hbig
      omega
    · refine ⟨9, ?_⟩
      change a 5 = (a 3 - a 2) * 9
      clear hbig
      omega
    · refine ⟨10, ?_⟩
      change a 6 = (a 3 - a 2) * 10
      clear hbig
      omega
    · refine ⟨11, ?_⟩
      change a 7 = (a 3 - a 2) * 11
      clear hbig
      omega
    · refine ⟨12, ?_⟩
      change a 8 = (a 3 - a 2) * 12
      clear hbig
      omega
  · change a 8 ≤ 15 * (a 3 - a 2)
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h2_case_16 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h8 : a 1 + a 8 ≠ a 2 + a 7)
    (h9 : a 2 + a 6 = a 3 + a 5)
    (hb0 : a 3 + a 8 = a 4 + a 7)
    (hb1 : a 4 + a 8 = a 5 + a 7)
    (hb2 : a 5 + a 8 = a 6 + a 7)
    (hb3 : a 0 + a 4 ≠ a 1 + a 2)
    (hb17 : a 2 + a 8 = a 4 + a 6)
    (hb18 : a 1 + a 7 = a 2 + a 4)
    (hb19 : a 0 + a 5 ≠ a 1 + a 2) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h2_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1,
    7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (1, 3)), ((0, 5), (1, 2)), ((0, 5), (1,
    3)), ((0, 5), (1, 4)), ((1, 7), (2, 6)), ((1, 8), (2, 6)), ((1, 8), (2, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear hstep1 hstep6 h2 h3 h8 h9 hb0 hb1 hb2 hb3 hb17 hb18 hb19
    omega
  · change a 0 + a 4 ≠ a 1 + a 2
    clear hzero hstep1 hstep6 h1 h2 h3 h8 h9 hb0 hb1 hb2 hb17 hb18 hb19
    omega
  · change a 0 + a 4 ≠ a 1 + a 3
    clear hstep1 hstep6 h1 h3 h8 h9 hb0 hb1 hb2 hb3 hb17 hb18 hb19
    omega
  · change a 0 + a 5 ≠ a 1 + a 2
    clear hzero hstep1 hstep6 h1 h2 h3 h8 h9 hb0 hb1 hb2 hb3 hb17 hb18
    omega
  · change a 0 + a 5 ≠ a 1 + a 3
    clear hzero hstep1 hstep6 h1 h2 h3 h8 hb0 hb17 hb18 hb19
    omega
  · change a 0 + a 5 ≠ a 1 + a 4
    clear hstep1 hstep6 h1 h2 h8 h9 hb0 hb1 hb2 hb3 hb17 hb18 hb19
    omega
  · change a 1 + a 7 ≠ a 2 + a 6
    clear hzero h1 h2 h3 h8 hb3 hb19
    omega
  · change a 1 + a 8 ≠ a 2 + a 6
    clear hzero hstep1 h1 h2 h3 h8 hb2 hb3 hb19
    omega
  · change a 1 + a 8 ≠ a 2 + a 7
    clear hzero hstep1 hstep6 h1 h2 h3 h9 hb0 hb1 hb2 hb3 hb17 hb18 hb19
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h2_case_17 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h8 : a 1 + a 8 ≠ a 2 + a 7)
    (h9 : a 2 + a 6 = a 3 + a 5)
    (hb0 : a 3 + a 8 = a 4 + a 7)
    (hb1 : a 4 + a 8 = a 5 + a 7)
    (hb2 : a 5 + a 8 = a 6 + a 7)
    (hb3 : a 0 + a 4 ≠ a 1 + a 2)
    (hb11 : a 1 + a 6 ≠ a 2 + a 4)
    (hb17 : a 2 + a 8 = a 4 + a 6)
    (hb18 : a 1 + a 7 ≠ a 2 + a 4) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h2_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (2,
    4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (1, 3)), ((1, 5), (2, 4)), ((1, 6), (2,
    4)), ((1, 6), (2, 5)), ((1, 7), (2, 4)), ((1, 7), (2, 5)), ((1, 7), (2, 6))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear h2 h8 h9 hb0 hb1 hb2 hb3 hb11 hb17 hb18
    omega
  · change a 0 + a 4 ≠ a 1 + a 2
    clear hzero h1 h2 h8 h9 hb0 hb1 hb2 hb11 hb17 hb18
    omega
  · change a 0 + a 4 ≠ a 1 + a 3
    clear h1 h8 h9 hb0 hb1 hb2 hb3 hb11 hb17 hb18
    omega
  · change a 1 + a 5 ≠ a 2 + a 4
    clear hzero h1 h2 h9 hb0 hb2 hb3 hb11 hb17 hb18
    omega
  · change a 1 + a 6 ≠ a 2 + a 4
    clear hzero h1 h2 h8 h9 hb0 hb1 hb2 hb3 hb17 hb18
    omega
  · change a 1 + a 6 ≠ a 2 + a 5
    clear hzero h1 h2 h9 hb0 hb1 hb3 hb11 hb17 hb18
    omega
  · change a 1 + a 7 ≠ a 2 + a 4
    clear hzero h1 h2 h8 h9 hb0 hb1 hb2 hb3 hb11 hb17
    omega
  · change a 1 + a 7 ≠ a 2 + a 5
    clear hzero h1 h2 h8 hb3 hb18
    omega
  · change a 1 + a 7 ≠ a 2 + a 6
    clear hzero h1 h2 hb1 hb3 hb11 hb18
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h2_case_18 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h8 : a 1 + a 8 ≠ a 2 + a 7)
    (h9 : a 2 + a 6 = a 3 + a 5)
    (hb0 : a 3 + a 8 = a 4 + a 7)
    (hb1 : a 4 + a 8 = a 5 + a 7)
    (hb2 : a 5 + a 8 = a 6 + a 7)
    (hb3 : a 0 + a 4 ≠ a 1 + a 2)
    (hb11 : a 1 + a 6 ≠ a 2 + a 4)
    (hb17 : a 2 + a 8 ≠ a 4 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h2_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2,
    5), (2, 6), (2, 8), (3, 6), (3, 8), (4, 6), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (1, 3)), ((1, 5), (2, 4)), ((1, 6), (2,
    4)), ((1, 6), (2, 5)), ((2, 8), (3, 6)), ((2, 8), (4, 6)), ((3, 8), (4, 6))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear hstep6 h2 h8 h9 hb0 hb1 hb2 hb3 hb11 hb17
    omega
  · change a 0 + a 4 ≠ a 1 + a 2
    clear hzero hstep6 h1 h2 h8 h9 hb0 hb1 hb2 hb11 hb17
    omega
  · change a 0 + a 4 ≠ a 1 + a 3
    clear hstep6 h1 h8 h9 hb0 hb1 hb2 hb3 hb11 hb17
    omega
  · change a 1 + a 5 ≠ a 2 + a 4
    clear hzero hstep6 h1 h2 h9 hb0 hb2 hb3 hb11 hb17
    omega
  · change a 1 + a 6 ≠ a 2 + a 4
    clear hzero hstep6 h1 h2 h8 h9 hb0 hb1 hb2 hb3 hb17
    omega
  · change a 1 + a 6 ≠ a 2 + a 5
    clear hzero hstep6 h1 h2 h9 hb0 hb1 hb3 hb11 hb17
    omega
  · change a 2 + a 8 ≠ a 3 + a 6
    clear hzero h1 h2 h8 hb0 hb1 hb3 hb11 hb17
    omega
  · change a 2 + a 8 ≠ a 4 + a 6
    clear hzero hstep6 h1 h2 h8 h9 hb0 hb1 hb2 hb3 hb11
    omega
  · change a 3 + a 8 ≠ a 4 + a 6
    clear hzero h1 h2 h8 h9 hb1 hb2 hb3 hb11 hb17
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h2_case_19 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep3 : a 3 < a 4)
    (hstep5 : a 5 < a 6)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 ≠ a 3)
    (h7 : a 1 + a 4 ≠ a 2 + a 3)
    (h9 : a 2 + a 6 = a 3 + a 5)
    (hb0 : a 3 + a 8 = a 4 + a 7)
    (hb1 : a 4 + a 8 = a 5 + a 7)
    (hb2 : a 5 + a 8 ≠ a 6 + a 7) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h2_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (2, 5), (2, 6), (3,
    4), (3, 6), (3, 8), (4, 5), (4, 6), (4, 8), (5, 8), (6, 7), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((1, 4), (2, 3)), ((2, 5), (3, 4)), ((2, 6), (3, 4)), ((2, 6), (4,
    5)), ((3, 6), (4, 5)), ((3, 8), (4, 5)), ((3, 8), (4, 6)), ((3, 8), (6, 7)), ((4, 8),
    (6, 7)), ((5, 8), (6, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear hstep3 hstep5 hstep6 h7 h9 hb0 hb1 hb2
    omega
  · change a 1 + a 4 ≠ a 2 + a 3
    clear hzero hstep3 hstep5 hstep6 h1 h9 hb0 hb1 hb2
    omega
  · change a 2 + a 5 ≠ a 3 + a 4
    clear hzero hstep3 hstep5 hstep6 h1 h7 hb0
    omega
  · change a 2 + a 6 ≠ a 3 + a 4
    clear hzero hstep5 hstep6 h1 h7 hb2
    omega
  · change a 2 + a 6 ≠ a 4 + a 5
    clear hzero hstep5 hstep6 h1 h7 hb0 hb1 hb2
    omega
  · change a 3 + a 6 ≠ a 4 + a 5
    clear hzero hstep3 hstep5 hstep6 h1 h7 h9 hb1
    omega
  · change a 3 + a 8 ≠ a 4 + a 5
    clear hzero hstep3 h1 h7 h9 hb1 hb2
    omega
  · change a 3 + a 8 ≠ a 4 + a 6
    clear hzero hstep3 hstep5 h1 h7 h9 hb1 hb2
    omega
  · change a 3 + a 8 ≠ a 6 + a 7
    clear hzero hstep6 h1 h7 h9 hb0 hb2
    omega
  · change a 4 + a 8 ≠ a 6 + a 7
    clear hzero hstep3 hstep6 h1 h7 h9 hb0 hb2
    omega
  · change a 5 + a 8 ≠ a 6 + a 7
    clear hzero hstep3 hstep5 hstep6 h1 h7 h9 hb0 hb1
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h2_case_20 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep1 : a 1 < a 2)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h7 : a 1 + a 4 ≠ a 2 + a 3)
    (h8 : a 1 + a 8 ≠ a 2 + a 7)
    (h9 : a 2 + a 6 = a 3 + a 5)
    (hb0 : a 3 + a 8 = a 4 + a 7)
    (hb1 : a 4 + a 8 ≠ a 5 + a 7)
    (hb20 : a 2 + a 8 = a 4 + a 6)
    (hb21 : a 2 + a 8 = a 3 + a 7)
    (hb22 : a 4 + a 8 = a 5 + a 6)
    (hb23 : a 1 + a 5 = a 2 + a 4) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h2_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1,
    8), (2, 3), (2, 7), (2, 8), (3, 8), (4, 8), (5, 7), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (1, 3)), ((0, 4), (2, 3)), ((1, 4), (2,
    3)), ((1, 5), (2, 3)), ((1, 6), (2, 3)), ((1, 7), (2, 3)), ((1, 8), (2, 3)), ((1, 8),
    (2, 7)), ((1, 8), (5, 7)), ((2, 8), (5, 7)), ((3, 8), (5, 7)), ((4, 8), (5, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear hstep0 hstep1 h2 h3 h7 h8 h9 hb0 hb1 hb20 hb21 hb22 hb23
    omega
  · change a 0 + a 4 ≠ a 1 + a 2
    clear hstep0 hstep1 h1 h2 h7 h8 h9 hb0 hb1 hb21 hb23
    omega
  · change a 0 + a 4 ≠ a 1 + a 3
    clear hstep0 hstep1 h1 h3 h7 h8 h9 hb0 hb1 hb20 hb21 hb22 hb23
    omega
  · change a 0 + a 4 ≠ a 2 + a 3
    clear hzero h1 h2 h3 h7 h8 h9 hb1
    omega
  · change a 1 + a 4 ≠ a 2 + a 3
    clear hzero hstep0 hstep1 h1 h2 h3 h8 h9 hb0 hb1 hb20 hb21 hb22 hb23
    omega
  · change a 1 + a 5 ≠ a 2 + a 3
    clear hzero hstep0 h1 h2 h3 h7 h8 h9 hb1
    omega
  · change a 1 + a 6 ≠ a 2 + a 3
    clear hzero hstep0 h1 h2 h3 h7 h8 hb0 hb1 hb21
    omega
  · change a 1 + a 7 ≠ a 2 + a 3
    clear hzero hstep0 h1 h2 h3 h7 h8 hb1
    omega
  · change a 1 + a 8 ≠ a 2 + a 3
    clear hzero hstep0 h1 h2 h3 h7 h8 hb0 hb1 hb21
    omega
  · change a 1 + a 8 ≠ a 2 + a 7
    clear hzero hstep0 hstep1 h1 h2 h3 h7 h9 hb0 hb1 hb20 hb21 hb22 hb23
    omega
  · change a 1 + a 8 ≠ a 5 + a 7
    clear hzero hstep0 h1 h2 h3 h7 h8 h9 hb1
    omega
  · change a 2 + a 8 ≠ a 5 + a 7
    clear hzero hstep0 h1 h2 h3 h7 h8 h9 hb1
    omega
  · change a 3 + a 8 ≠ a 5 + a 7
    clear hzero hstep0 h1 h2 h3 h7 h8 h9 hb1 hb20 hb21 hb22
    omega
  · change a 4 + a 8 ≠ a 5 + a 7
    clear hzero hstep0 hstep1 h1 h2 h3 h7 h8 h9 hb0 hb20 hb21 hb22 hb23
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h2_case_21 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep2 : a 2 < a 3)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h8 : a 1 + a 8 ≠ a 2 + a 7)
    (h9 : a 2 + a 6 = a 3 + a 5)
    (hb0 : a 3 + a 8 = a 4 + a 7)
    (hb1 : a 4 + a 8 ≠ a 5 + a 7)
    (hb20 : a 2 + a 8 = a 4 + a 6)
    (hb21 : a 2 + a 8 = a 3 + a 7)
    (hb22 : a 4 + a 8 = a 5 + a 6)
    (hb23 : a 1 + a 5 ≠ a 2 + a 4) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h2_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (2, 4), (2, 5), (2,
    6), (2, 7), (2, 8), (3, 4), (3, 8), (4, 8), (5, 7), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (1, 3)), ((1, 5), (2, 4)), ((1, 5), (3,
    4)), ((2, 5), (3, 4)), ((2, 6), (3, 4)), ((2, 7), (3, 4)), ((2, 8), (3, 4)), ((2, 8),
    (5, 7)), ((3, 8), (5, 7)), ((4, 8), (5, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear hstep2 h2 h3 h8 h9 hb0 hb1 hb20 hb21 hb22 hb23
    omega
  · change a 0 + a 4 ≠ a 1 + a 2
    clear hstep2 h1 h2 h8 h9 hb0 hb1 hb21 hb23
    omega
  · change a 0 + a 4 ≠ a 1 + a 3
    clear hstep2 h1 h3 h8 h9 hb0 hb1 hb20 hb21 hb22 hb23
    omega
  · change a 1 + a 5 ≠ a 2 + a 4
    clear hzero hstep2 h1 h2 h3 h8 h9 hb0 hb1 hb20 hb21 hb22
    omega
  · change a 1 + a 5 ≠ a 3 + a 4
    clear hzero hstep2 h1 h2 h3 h9 hb1 hb21 hb23
    omega
  · change a 2 + a 5 ≠ a 3 + a 4
    clear hzero h1 h2 h3 h8 h9 hb1 hb23
    omega
  · change a 2 + a 6 ≠ a 3 + a 4
    clear hzero h1 h2 h3 h8 hb1 hb23
    omega
  · change a 2 + a 7 ≠ a 3 + a 4
    clear hzero h1 h2 h3 h8 hb1 hb23
    omega
  · change a 2 + a 8 ≠ a 3 + a 4
    clear hzero h1 h2 h3 h8 hb1 hb23
    omega
  · change a 2 + a 8 ≠ a 5 + a 7
    clear hzero h1 h2 h3 h8 h9 hb1 hb23
    omega
  · change a 3 + a 8 ≠ a 5 + a 7
    clear hzero h1 h2 h3 h8 h9 hb1 hb23
    omega
  · change a 4 + a 8 ≠ a 5 + a 7
    clear hzero hstep2 h1 h2 h3 h8 h9 hb0 hb20 hb21 hb22 hb23
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h2_case_22 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep2 : a 2 < a 3)
    (hstep4 : a 4 < a 5)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 ≠ a 3)
    (h7 : a 1 + a 4 ≠ a 2 + a 3)
    (h9 : a 2 + a 6 = a 3 + a 5)
    (hb0 : a 3 + a 8 = a 4 + a 7)
    (hb1 : a 4 + a 8 ≠ a 5 + a 7)
    (hb20 : a 2 + a 8 = a 4 + a 6)
    (hb21 : a 2 + a 8 = a 3 + a 7)
    (hb22 : a 4 + a 8 ≠ a 5 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h2_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (2, 5), (2, 6), (2,
    7), (2, 8), (3, 4), (3, 8), (4, 8), (5, 6), (5, 7), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((1, 4), (2, 3)), ((2, 5), (3, 4)), ((2, 6), (3, 4)), ((2, 7), (3,
    4)), ((2, 7), (5, 6)), ((2, 8), (3, 4)), ((2, 8), (5, 6)), ((2, 8), (5, 7)), ((3, 8),
    (5, 6)), ((3, 8), (5, 7)), ((4, 8), (5, 6)), ((4, 8), (5, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear hstep2 hstep4 hstep6 h7 h9 hb0 hb1 hb20 hb21 hb22
    omega
  · change a 1 + a 4 ≠ a 2 + a 3
    clear hzero hstep2 hstep4 hstep6 h1 h9 hb0 hb1 hb20 hb21 hb22
    omega
  · change a 2 + a 5 ≠ a 3 + a 4
    clear hzero hstep2 hstep4 hstep6 h1 h7 h9 hb0 hb20 hb22
    omega
  · change a 2 + a 6 ≠ a 3 + a 4
    clear hzero hstep2 hstep6 h1 h7 hb0 hb1 hb20 hb21 hb22
    omega
  · change a 2 + a 7 ≠ a 3 + a 4
    clear hzero hstep2 h1 h7 hb0 hb1 hb20 hb21 hb22
    omega
  · change a 2 + a 7 ≠ a 5 + a 6
    clear hzero hstep6 h1 h7 h9 hb0 hb1 hb22
    omega
  · change a 2 + a 8 ≠ a 3 + a 4
    clear hzero hstep6 h1 h7 hb1 hb22
    omega
  · change a 2 + a 8 ≠ a 5 + a 6
    clear hzero hstep2 hstep6 h1 h7 h9 hb0 hb1 hb21 hb22
    omega
  · change a 2 + a 8 ≠ a 5 + a 7
    clear hzero hstep6 h1 h7 h9 hb1 hb20 hb21 hb22
    omega
  · change a 3 + a 8 ≠ a 5 + a 6
    clear hzero hstep2 hstep4 hstep6 h1 h7 h9 hb0 hb22
    omega
  · change a 3 + a 8 ≠ a 5 + a 7
    clear hzero hstep2 hstep6 h1 h7 h9 hb1 hb20 hb21 hb22
    omega
  · change a 4 + a 8 ≠ a 5 + a 6
    clear hzero hstep2 hstep4 hstep6 h1 h7 h9 hb0 hb1 hb20 hb21
    omega
  · change a 4 + a 8 ≠ a 5 + a 7
    clear hzero hstep2 hstep4 hstep6 h1 h7 h9 hb0 hb20 hb21 hb22
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h2_case_23 (a : ℕ → ℕ) (A : Finset ℕ) (hcommon : ∀ d : ℕ, (∀ i : Fin 9, d ∣ a i.val) → d ∣ (1 : ℕ))
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep2 : a 2 < a 3)
    (h9 : a 2 + a 6 = a 3 + a 5)
    (hb0 : a 3 + a 8 = a 4 + a 7)
    (hb20 : a 2 + a 8 = a 4 + a 6)
    (hb24 : a 4 + a 8 = a 6 + a 7)
    (hb25 : a 3 + a 8 = a 5 + a 6)
    (hb26 : a 1 + a 7 = a 2 + a 6)
    (hb27 : a 0 + a 4 = a 1 + a 2) :
    20 ≤ (restrictedSumset A).card := by
  exfalso
  apply oma_freiman_size9_h2_exclude_common_scale (d := a 3 - a 2) hcommon hbig
  · intro i
    fin_cases i
    · refine ⟨0, ?_⟩
      change a 0 = (a 3 - a 2) * 0
      clear hbig h9 hb0 hb20 hb24 hb25 hb26 hb27
      omega
    · refine ⟨3, ?_⟩
      change a 1 = (a 3 - a 2) * 3
      clear hbig hb26
      omega
    · refine ⟨4, ?_⟩
      change a 2 = (a 3 - a 2) * 4
      clear hbig
      omega
    · refine ⟨5, ?_⟩
      change a 3 = (a 3 - a 2) * 5
      clear hbig
      omega
    · refine ⟨7, ?_⟩
      change a 4 = (a 3 - a 2) * 7
      clear hbig
      omega
    · refine ⟨8, ?_⟩
      change a 5 = (a 3 - a 2) * 8
      clear hbig
      omega
    · refine ⟨9, ?_⟩
      change a 6 = (a 3 - a 2) * 9
      clear hbig
      omega
    · refine ⟨10, ?_⟩
      change a 7 = (a 3 - a 2) * 10
      clear hbig
      omega
    · refine ⟨12, ?_⟩
      change a 8 = (a 3 - a 2) * 12
      clear hbig
      omega
  · change a 8 ≤ 15 * (a 3 - a 2)
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h2_case_24 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h5 : a 1 + a 5 ≠ a 6)
    (h7 : a 1 + a 4 ≠ a 2 + a 3)
    (h8 : a 1 + a 8 ≠ a 2 + a 7)
    (h9 : a 2 + a 6 = a 3 + a 5)
    (hb0 : a 3 + a 8 = a 4 + a 7)
    (hb1 : a 4 + a 8 ≠ a 5 + a 7)
    (hb20 : a 2 + a 8 = a 4 + a 6)
    (hb24 : a 4 + a 8 = a 6 + a 7)
    (hb25 : a 3 + a 8 = a 5 + a 6)
    (hb26 : a 1 + a 7 = a 2 + a 6)
    (hb27 : a 0 + a 4 ≠ a 1 + a 2) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h2_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1,
    8), (2, 3), (2, 7), (2, 8), (3, 8), (4, 8), (5, 7), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (1, 3)), ((0, 4), (2, 3)), ((1, 4), (2,
    3)), ((1, 5), (2, 3)), ((1, 6), (2, 3)), ((1, 7), (2, 3)), ((1, 8), (2, 3)), ((1, 8),
    (2, 7)), ((1, 8), (5, 7)), ((2, 8), (5, 7)), ((3, 8), (5, 7)), ((4, 8), (5, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear hstep1 h2 h5 h7 h8 h9 hb0 hb1 hb20 hb24 hb25 hb26 hb27
    omega
  · change a 0 + a 4 ≠ a 1 + a 2
    clear hzero hstep1 h1 h2 h5 h7 h8 h9 hb0 hb1 hb20 hb24 hb25 hb26
    omega
  · change a 0 + a 4 ≠ a 1 + a 3
    clear hstep1 h1 h5 h7 h8 h9 hb0 hb1 hb20 hb24 hb25 hb26 hb27
    omega
  · change a 0 + a 4 ≠ a 2 + a 3
    clear hstep1 h1 h2 h7 h8 h9 hb0 hb1 hb20 hb27
    omega
  · change a 1 + a 4 ≠ a 2 + a 3
    clear hzero hstep1 h1 h2 h5 h8 h9 hb0 hb1 hb20 hb24 hb25 hb26 hb27
    omega
  · change a 1 + a 5 ≠ a 2 + a 3
    clear hzero h1 h2 h5 h7 h8 hb1 hb27
    omega
  · change a 1 + a 6 ≠ a 2 + a 3
    clear hzero h1 h2 h5 h7 h8 hb1 hb27
    omega
  · change a 1 + a 7 ≠ a 2 + a 3
    clear hzero h1 h2 h5 h7 h8 hb1 hb27
    omega
  · change a 1 + a 8 ≠ a 2 + a 3
    clear hzero h1 h2 h5 h7 h8 hb1 hb27
    omega
  · change a 1 + a 8 ≠ a 2 + a 7
    clear hzero hstep1 h1 h2 h5 h7 h9 hb0 hb1 hb20 hb24 hb25 hb26 hb27
    omega
  · change a 1 + a 8 ≠ a 5 + a 7
    clear hzero h1 h2 h5 h7 h8 h9 hb1 hb24 hb27
    omega
  · change a 2 + a 8 ≠ a 5 + a 7
    clear hzero h1 h2 h5 h7 h8 h9 hb1 hb24 hb27
    omega
  · change a 3 + a 8 ≠ a 5 + a 7
    clear hzero h1 h2 h5 h7 h8 h9 hb0 hb1 hb20 hb24 hb27
    omega
  · change a 4 + a 8 ≠ a 5 + a 7
    clear hzero hstep1 h1 h2 h5 h7 h8 h9 hb0 hb20 hb24 hb25 hb26 hb27
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h2_case_25 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep2 : a 2 < a 3)
    (h1 : a 1 + a 2 ≠ a 3)
    (h8 : a 1 + a 8 ≠ a 2 + a 7)
    (h9 : a 2 + a 6 = a 3 + a 5)
    (hb0 : a 3 + a 8 = a 4 + a 7)
    (hb1 : a 4 + a 8 ≠ a 5 + a 7)
    (hb20 : a 2 + a 8 = a 4 + a 6)
    (hb21 : a 2 + a 8 ≠ a 3 + a 7)
    (hb24 : a 4 + a 8 = a 6 + a 7)
    (hb25 : a 3 + a 8 = a 5 + a 6)
    (hb26 : a 1 + a 7 ≠ a 2 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h2_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2,
    6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (5, 7), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((1, 5), (2, 4)), ((1, 6), (2, 4)), ((1, 6), (2, 5)), ((2, 8), (3,
    7)), ((2, 8), (5, 7)), ((3, 8), (5, 7)), ((4, 8), (5, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear hstep2 h8 h9 hb0 hb1 hb20 hb21 hb24 hb25 hb26
    omega
  · change a 1 + a 5 ≠ a 2 + a 4
    clear hzero hstep2 h1 h8 h9 hb1 hb20 hb21 hb24
    omega
  · change a 1 + a 6 ≠ a 2 + a 4
    clear hzero hstep2 h1 h9 hb0 hb1 hb20 hb21 hb25 hb26
    omega
  · change a 1 + a 6 ≠ a 2 + a 5
    clear hzero hstep2 h1 h8 hb1 hb21 hb24 hb25
    omega
  · change a 2 + a 8 ≠ a 3 + a 7
    clear hzero hstep2 h1 h8 h9 hb0 hb1 hb20 hb24 hb25 hb26
    omega
  · change a 2 + a 8 ≠ a 5 + a 7
    clear hzero h1 h8 h9 hb1 hb21 hb24 hb26
    omega
  · change a 3 + a 8 ≠ a 5 + a 7
    clear hzero h1 h8 h9 hb1 hb21 hb24 hb26
    omega
  · change a 4 + a 8 ≠ a 5 + a 7
    clear hzero hstep2 h1 h8 h9 hb0 hb20 hb21 hb24 hb25 hb26
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h2_case_26 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (hstep5 : a 5 < a 6)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 ≠ a 3)
    (h9 : a 2 + a 6 = a 3 + a 5)
    (hb0 : a 3 + a 8 = a 4 + a 7)
    (hb1 : a 4 + a 8 ≠ a 5 + a 7)
    (hb20 : a 2 + a 8 = a 4 + a 6)
    (hb21 : a 2 + a 8 ≠ a 3 + a 7)
    (hb24 : a 4 + a 8 = a 6 + a 7)
    (hb25 : a 3 + a 8 ≠ a 5 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h2_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (1, 4), (2, 4), (2, 5), (2, 6), (2, 7), (2,
    8), (3, 7), (3, 8), (4, 5), (4, 8), (5, 6), (5, 7), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((2, 6), (4, 5)), ((2, 7), (4, 5)), ((2, 7), (5, 6)), ((2, 8), (3,
    7)), ((2, 8), (4, 5)), ((2, 8), (5, 6)), ((2, 8), (5, 7)), ((3, 7), (4, 5)), ((3, 7),
    (5, 6)), ((3, 8), (4, 5)), ((3, 8), (5, 6)), ((3, 8), (5, 7)), ((4, 8), (5, 6)), ((4,
    8), (5, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear hstep2 hstep3 hstep4 hstep5 hstep6 h9 hb0 hb1 hb20 hb21 hb24 hb25
    omega
  · change a 2 + a 6 ≠ a 4 + a 5
    clear hzero hstep3 hstep5 hstep6 h1 h9 hb1 hb20 hb21 hb25
    omega
  · change a 2 + a 7 ≠ a 4 + a 5
    clear hzero hstep2 hstep3 hstep5 hstep6 h1 h9 hb0 hb1 hb21 hb25
    omega
  · change a 2 + a 7 ≠ a 5 + a 6
    clear hzero hstep2 hstep5 hstep6 h1 h9 hb1 hb21 hb24 hb25
    omega
  · change a 2 + a 8 ≠ a 3 + a 7
    clear hzero hstep2 hstep3 hstep4 hstep5 hstep6 h1 h9 hb0 hb1 hb20 hb24 hb25
    omega
  · change a 2 + a 8 ≠ a 4 + a 5
    clear hzero hstep2 hstep3 hstep4 hstep5 h1 hb1 hb20 hb21 hb24 hb25
    omega
  · change a 2 + a 8 ≠ a 5 + a 6
    clear hzero hstep2 hstep3 hstep5 hstep6 h1 h9 hb0 hb1 hb21 hb24 hb25
    omega
  · change a 2 + a 8 ≠ a 5 + a 7
    clear hzero hstep3 hstep5 hstep6 h1 h9 hb1 hb20 hb21 hb24 hb25
    omega
  · change a 3 + a 7 ≠ a 4 + a 5
    clear hzero hstep2 hstep3 hstep4 hstep5 hstep6 h1 h9 hb0 hb1 hb20 hb21
    omega
  · change a 3 + a 7 ≠ a 5 + a 6
    clear hzero hstep2 hstep3 hstep5 hstep6 h1 hb0 hb1 hb21 hb25
    omega
  · change a 3 + a 8 ≠ a 4 + a 5
    clear hzero hstep2 hstep3 hstep4 h1 h9 hb1 hb20 hb21 hb24 hb25
    omega
  · change a 3 + a 8 ≠ a 5 + a 6
    clear hzero hstep2 hstep3 hstep4 hstep5 hstep6 h1 h9 hb0 hb1 hb20 hb21 hb24
    omega
  · change a 3 + a 8 ≠ a 5 + a 7
    clear hzero hstep2 hstep3 hstep5 hstep6 h1 h9 hb1 hb20 hb21 hb24 hb25
    omega
  · change a 4 + a 8 ≠ a 5 + a 6
    clear hzero hstep2 hstep3 hstep4 h1 h9 hb0 hb1 hb20 hb21 hb25
    omega
  · change a 4 + a 8 ≠ a 5 + a 7
    clear hzero hstep2 hstep3 hstep4 hstep5 hstep6 h1 h9 hb0 hb20 hb21 hb24 hb25
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h2_case_27 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep2 : a 2 < a 3)
    (hstep4 : a 4 < a 5)
    (hstep5 : a 5 < a 6)
    (h1 : a 1 + a 2 ≠ a 3)
    (h7 : a 1 + a 4 ≠ a 2 + a 3)
    (h9 : a 2 + a 6 = a 3 + a 5)
    (hb0 : a 3 + a 8 = a 4 + a 7)
    (hb1 : a 4 + a 8 ≠ a 5 + a 7)
    (hb21 : a 2 + a 8 ≠ a 3 + a 7)
    (hb24 : a 4 + a 8 ≠ a 6 + a 7) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h2_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (2, 5), (2, 6), (2,
    7), (2, 8), (3, 7), (3, 8), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((1, 4), (2, 3)), ((2, 8), (3, 7)), ((2, 8), (5, 7)), ((2, 8), (6,
    7)), ((3, 8), (5, 7)), ((3, 8), (6, 7)), ((4, 8), (5, 7)), ((4, 8), (6, 7)), ((5, 8),
    (6, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear hstep2 hstep4 hstep5 h7 h9 hb0 hb1 hb21 hb24
    omega
  · change a 1 + a 4 ≠ a 2 + a 3
    clear hzero hstep2 hstep4 hstep5 h1 h9 hb0 hb1 hb21 hb24
    omega
  · change a 2 + a 8 ≠ a 3 + a 7
    clear hzero hstep2 hstep4 hstep5 h1 h7 h9 hb0 hb1 hb24
    omega
  · change a 2 + a 8 ≠ a 5 + a 7
    clear hzero hstep5 h1 h7 h9 hb1 hb21 hb24
    omega
  · change a 2 + a 8 ≠ a 6 + a 7
    clear hzero h1 h7 h9 hb1 hb21 hb24
    omega
  · change a 3 + a 8 ≠ a 5 + a 7
    clear hzero hstep2 hstep5 h1 h7 h9 hb1 hb21 hb24
    omega
  · change a 3 + a 8 ≠ a 6 + a 7
    clear hzero hstep2 h1 h7 h9 hb1 hb21 hb24
    omega
  · change a 4 + a 8 ≠ a 5 + a 7
    clear hzero hstep2 hstep4 hstep5 h1 h7 h9 hb0 hb21 hb24
    omega
  · change a 4 + a 8 ≠ a 6 + a 7
    clear hzero hstep2 hstep4 hstep5 h1 h7 h9 hb0 hb1 hb21
    omega
  · change a 5 + a 8 ≠ a 6 + a 7
    clear hzero hstep2 hstep4 hstep5 h1 h7 hb0 hb1 hb24
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h2_case_28 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (hstep5 : a 5 < a 6)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 ≠ a 3)
    (h7 : a 1 + a 4 ≠ a 2 + a 3)
    (h9 : a 2 + a 6 = a 3 + a 5)
    (hb0 : a 3 + a 8 = a 4 + a 7)
    (hb1 : a 4 + a 8 ≠ a 5 + a 7)
    (hb20 : a 2 + a 8 ≠ a 4 + a 6)
    (hb28 : a 2 + a 5 = a 3 + a 4) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h2_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (2, 5), (2, 6), (3,
    6), (3, 8), (4, 5), (4, 6), (5, 6), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((1, 4), (2, 3)), ((2, 6), (4, 5)), ((3, 6), (4, 5)), ((3, 8), (4,
    5)), ((3, 8), (4, 6)), ((3, 8), (5, 6)), ((3, 8), (5, 7)), ((3, 8), (6, 7)), ((5, 8),
    (6, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear hstep3 hstep4 hstep5 hstep6 h7 h9 hb0 hb1 hb20 hb28
    omega
  · change a 1 + a 4 ≠ a 2 + a 3
    clear hzero hstep3 hstep4 hstep5 hstep6 h1 h9 hb0 hb1 hb20 hb28
    omega
  · change a 2 + a 6 ≠ a 4 + a 5
    clear hzero hstep4 hstep5 hstep6 h1 h7 hb0 hb1 hb20 hb28
    omega
  · change a 3 + a 6 ≠ a 4 + a 5
    clear hzero hstep3 hstep4 hstep5 hstep6 h1 h7 hb20
    omega
  · change a 3 + a 8 ≠ a 4 + a 5
    clear hzero hstep3 hstep4 h1 h7 h9 hb1 hb20 hb28
    omega
  · change a 3 + a 8 ≠ a 4 + a 6
    clear hzero hstep3 hstep4 hstep5 h1 h7 h9 hb1 hb20 hb28
    omega
  · change a 3 + a 8 ≠ a 5 + a 6
    clear hzero hstep3 hstep4 hstep5 hstep6 h1 h7 h9 hb0 hb1
    omega
  · change a 3 + a 8 ≠ a 5 + a 7
    clear hzero hstep3 hstep5 hstep6 h1 h7 h9 hb1 hb20 hb28
    omega
  · change a 3 + a 8 ≠ a 6 + a 7
    clear hzero hstep3 hstep6 h1 h7 h9 hb1 hb20 hb28
    omega
  · change a 5 + a 8 ≠ a 6 + a 7
    clear hzero hstep3 hstep4 hstep5 hstep6 h1 h7 hb0 hb20
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h2_case_29 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (hstep5 : a 5 < a 6)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 ≠ a 3)
    (h7 : a 1 + a 4 ≠ a 2 + a 3)
    (h9 : a 2 + a 6 = a 3 + a 5)
    (hb0 : a 3 + a 8 = a 4 + a 7)
    (hb1 : a 4 + a 8 ≠ a 5 + a 7)
    (hb20 : a 2 + a 8 ≠ a 4 + a 6)
    (hb28 : a 2 + a 5 ≠ a 3 + a 4) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h2_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (2, 5), (2, 6), (2,
    8), (3, 4), (3, 8), (4, 5), (4, 6), (4, 8), (5, 7), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((1, 4), (2, 3)), ((2, 5), (3, 4)), ((2, 6), (3, 4)), ((2, 6), (4,
    5)), ((2, 8), (3, 4)), ((2, 8), (4, 5)), ((2, 8), (4, 6)), ((2, 8), (5, 7)), ((3, 8),
    (4, 5)), ((3, 8), (4, 6)), ((3, 8), (5, 7)), ((4, 8), (5, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear hstep2 hstep3 hstep4 hstep5 hstep6 h7 h9 hb0 hb1 hb20 hb28
    omega
  · change a 1 + a 4 ≠ a 2 + a 3
    clear hzero hstep2 hstep3 hstep4 hstep5 hstep6 h1 h9 hb0 hb1 hb20 hb28
    omega
  · change a 2 + a 5 ≠ a 3 + a 4
    clear hzero hstep2 hstep3 hstep4 hstep5 hstep6 h1 h7 h9 hb0 hb1 hb20
    omega
  · change a 2 + a 6 ≠ a 3 + a 4
    clear hzero hstep2 hstep3 hstep5 hstep6 h1 h7 hb0 hb1 hb20 hb28
    omega
  · change a 2 + a 6 ≠ a 4 + a 5
    clear hzero hstep2 hstep4 hstep5 hstep6 h1 h7 hb0 hb1 hb20 hb28
    omega
  · change a 2 + a 8 ≠ a 3 + a 4
    clear hzero hstep2 hstep5 h1 h7 hb1 hb20 hb28
    omega
  · change a 2 + a 8 ≠ a 4 + a 5
    clear hzero hstep2 hstep3 hstep4 hstep5 h1 h7 hb1 hb20 hb28
    omega
  · change a 2 + a 8 ≠ a 4 + a 6
    clear hzero hstep2 hstep3 hstep4 hstep5 hstep6 h1 h7 h9 hb0 hb1 hb28
    omega
  · change a 2 + a 8 ≠ a 5 + a 7
    clear hzero hstep3 hstep5 hstep6 h1 h7 h9 hb1 hb20 hb28
    omega
  · change a 3 + a 8 ≠ a 4 + a 5
    clear hzero hstep2 hstep3 hstep4 h1 h7 h9 hb1 hb20 hb28
    omega
  · change a 3 + a 8 ≠ a 4 + a 6
    clear hzero hstep2 hstep3 hstep4 hstep5 h1 h7 h9 hb1 hb20 hb28
    omega
  · change a 3 + a 8 ≠ a 5 + a 7
    clear hzero hstep2 hstep3 hstep5 hstep6 h1 h7 h9 hb1 hb20 hb28
    omega
  · change a 4 + a 8 ≠ a 5 + a 7
    clear hzero hstep2 hstep3 hstep4 hstep5 hstep6 h1 h7 h9 hb0 hb20 hb28
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h2_case_30 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep4 : a 4 < a 5)
    (hstep5 : a 5 < a 6)
    (hstep6 : a 6 < a 7)
    (h2 : a 1 + a 3 ≠ a 4)
    (h4 : a 1 + a 6 ≠ a 7)
    (h6 : a 1 + a 7 ≠ a 8)
    (h7 : a 1 + a 4 ≠ a 2 + a 3)
    (h8 : a 1 + a 8 ≠ a 2 + a 7)
    (h9 : a 2 + a 6 = a 3 + a 5)
    (hb0 : a 3 + a 8 ≠ a 4 + a 7)
    (hb29 : a 2 + a 7 = a 3 + a 6)
    (hb30 : a 0 + a 4 = a 1 + a 2)
    (hb31 : a 2 + a 8 = a 3 + a 7)
    (hb32 : a 3 + a 8 = a 4 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h2_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 6), (0, 7), (0, 8), (1, 3), (1, 6), (1, 7), (2,
    5), (2, 6), (2, 7), (2, 8), (3, 8), (4, 7), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 6), (1, 3)), ((0, 6), (2, 5)), ((0, 7), (1, 3)), ((0, 7), (1,
    6)), ((0, 7), (2, 5)), ((0, 7), (2, 6)), ((0, 8), (1, 3)), ((0, 8), (1, 6)), ((0, 8),
    (1, 7)), ((0, 8), (2, 5)), ((0, 8), (2, 6)), ((0, 8), (2, 7)), ((0, 8), (4, 7)), ((1,
    6), (2, 5)), ((1, 7), (2, 5)), ((1, 7), (2, 6)), ((2, 8), (4, 7)), ((3, 8), (4, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear hstep1 hstep2 hstep4 hstep5 hstep6 h4 h6 h7 h8 h9 hb0 hb29 hb30 hb31 hb32
    omega
  · change a 0 + a 6 ≠ a 1 + a 3
    clear hzero hstep1 hstep2 hstep5 hstep6 h2 h4 h6 h7 h8 hb0 hb29 hb31 hb32
    omega
  · change a 0 + a 6 ≠ a 2 + a 5
    clear hzero hstep4 hstep5 h2 h4 h6 h7 h8 hb0 hb29
    omega
  · change a 0 + a 7 ≠ a 1 + a 3
    clear hzero hstep1 hstep2 hstep5 h2 h4 h6 h7 h8 hb0 hb29 hb31 hb32
    omega
  · change a 0 + a 7 ≠ a 1 + a 6
    clear hstep1 hstep2 hstep4 hstep5 hstep6 h2 h6 h7 h8 h9 hb0 hb29 hb30 hb31 hb32
    omega
  · change a 0 + a 7 ≠ a 2 + a 5
    clear hzero hstep4 hstep5 hstep6 h2 h4 h6 h7 h8 hb0 hb29
    omega
  · change a 0 + a 7 ≠ a 2 + a 6
    clear hzero hstep4 hstep5 hstep6 h2 h4 h6 h7 h8 h9 hb0 hb29
    omega
  · change a 0 + a 8 ≠ a 1 + a 3
    clear hzero hstep1 hstep6 h2 h4 h6 h7 h8 h9 hb0 hb32
    omega
  · change a 0 + a 8 ≠ a 1 + a 6
    clear hzero hstep1 hstep4 hstep5 hstep6 h2 h4 h6 h7 h8 h9 hb0 hb29 hb31
    omega
  · change a 0 + a 8 ≠ a 1 + a 7
    clear hstep1 hstep2 hstep4 hstep5 hstep6 h2 h4 h7 h8 h9 hb0 hb29 hb30 hb31 hb32
    omega
  · change a 0 + a 8 ≠ a 2 + a 5
    clear hzero hstep2 hstep4 hstep5 hstep6 h2 h4 h6 h7 h8 hb0 hb29 hb31
    omega
  · change a 0 + a 8 ≠ a 2 + a 6
    clear hzero hstep4 hstep5 hstep6 h2 h4 h6 h7 h8 h9 hb0 hb29 hb31
    omega
  · change a 0 + a 8 ≠ a 2 + a 7
    clear hzero hstep4 hstep5 hstep6 h2 h4 h6 h7 h8 h9 hb0 hb31
    omega
  · change a 0 + a 8 ≠ a 4 + a 7
    clear hzero hstep4 hstep5 h2 h4 h6 h7 h8 h9 hb0 hb29
    omega
  · change a 1 + a 6 ≠ a 2 + a 5
    clear hzero hstep1 hstep2 hstep4 hstep5 hstep6 h2 h4 h6 h7 hb0 hb29 hb30 hb32
    omega
  · change a 1 + a 7 ≠ a 2 + a 5
    clear hzero hstep1 hstep2 hstep4 hstep5 hstep6 h2 h4 h6 h8 hb0 hb29 hb30
    omega
  · change a 1 + a 7 ≠ a 2 + a 6
    clear hzero hstep1 hstep2 hstep4 hstep5 hstep6 h2 h4 h6 h7 h9 hb0 hb30 hb32
    omega
  · change a 2 + a 8 ≠ a 4 + a 7
    clear hzero hstep1 hstep4 hstep5 h2 h4 h6 h7 h8 h9 hb0 hb29 hb30 hb31
    omega
  · change a 3 + a 8 ≠ a 4 + a 7
    clear hzero hstep1 hstep2 hstep4 hstep5 hstep6 h2 h4 h6 h7 h8 h9 hb29 hb30 hb31 hb32
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h2_case_31 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (hstep6 : a 6 < a 7)
    (h2 : a 1 + a 3 ≠ a 4)
    (h4 : a 1 + a 6 ≠ a 7)
    (h5 : a 1 + a 5 ≠ a 6)
    (h8 : a 1 + a 8 ≠ a 2 + a 7)
    (h9 : a 2 + a 6 = a 3 + a 5)
    (hb0 : a 3 + a 8 ≠ a 4 + a 7)
    (hb29 : a 2 + a 7 = a 3 + a 6)
    (hb30 : a 0 + a 4 = a 1 + a 2)
    (hb31 : a 2 + a 8 = a 3 + a 7)
    (hb32 : a 3 + a 8 ≠ a 4 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h2_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 6), (0, 7), (1, 3), (1, 5), (1, 6), (1, 7), (2,
    6), (2, 7), (2, 8), (3, 8), (4, 6), (4, 7), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 6), (1, 3)), ((0, 6), (1, 5)), ((0, 7), (1, 3)), ((0, 7), (1,
    5)), ((0, 7), (1, 6)), ((0, 7), (2, 6)), ((0, 7), (4, 6)), ((1, 7), (2, 6)), ((1, 7),
    (4, 6)), ((2, 7), (4, 6)), ((2, 8), (4, 6)), ((2, 8), (4, 7)), ((3, 8), (4, 6)), ((3,
    8), (4, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear hstep1 hstep2 hstep3 hstep4 hstep6 h4 h5 h8 h9 hb0 hb29 hb30 hb31 hb32
    omega
  · change a 0 + a 6 ≠ a 1 + a 3
    clear hzero hstep1 hstep2 hstep3 hstep6 h2 h4 h5 h8 hb0 hb29 hb31 hb32
    omega
  · change a 0 + a 6 ≠ a 1 + a 5
    clear hstep1 hstep2 hstep3 hstep4 hstep6 h2 h4 h8 h9 hb0 hb29 hb30 hb31 hb32
    omega
  · change a 0 + a 7 ≠ a 1 + a 3
    clear hzero hstep1 hstep2 hstep3 h2 h4 h5 h8 hb0 hb29 hb31 hb32
    omega
  · change a 0 + a 7 ≠ a 1 + a 5
    clear hzero hstep1 hstep2 hstep3 hstep4 hstep6 h2 h4 h5 h8 hb32
    omega
  · change a 0 + a 7 ≠ a 1 + a 6
    clear hstep1 hstep2 hstep3 hstep4 hstep6 h2 h5 h8 h9 hb0 hb29 hb30 hb31 hb32
    omega
  · change a 0 + a 7 ≠ a 2 + a 6
    clear hzero hstep2 hstep4 hstep6 h2 h4 h5 h8 h9 hb0 hb31 hb32
    omega
  · change a 0 + a 7 ≠ a 4 + a 6
    clear hzero hstep4 hstep6 h2 h4 h5 h8 h9 hb0 hb31 hb32
    omega
  · change a 1 + a 7 ≠ a 2 + a 6
    clear hzero hstep1 hstep2 hstep3 hstep4 hstep6 h2 h4 h5 h9 hb0 hb30 hb32
    omega
  · change a 1 + a 7 ≠ a 4 + a 6
    clear hzero hstep2 hstep4 hstep6 h2 h4 h5 h8 h9 hb0 hb30 hb31 hb32
    omega
  · change a 2 + a 7 ≠ a 4 + a 6
    clear hzero hstep1 hstep2 hstep4 hstep6 h2 h4 h5 h8 h9 hb0 hb30 hb31 hb32
    omega
  · change a 2 + a 8 ≠ a 4 + a 6
    clear hzero hstep1 hstep2 hstep3 hstep4 hstep6 h2 h4 h5 h8 h9 hb30 hb31 hb32
    omega
  · change a 2 + a 8 ≠ a 4 + a 7
    clear hzero hstep1 hstep2 hstep4 hstep6 h2 h4 h5 h8 h9 hb0 hb29 hb30 hb32
    omega
  · change a 3 + a 8 ≠ a 4 + a 6
    clear hzero hstep1 hstep2 hstep3 hstep4 hstep6 h2 h4 h5 h8 h9 hb0 hb29 hb30 hb31
    omega
  · change a 3 + a 8 ≠ a 4 + a 7
    clear hzero hstep1 hstep2 hstep3 hstep4 hstep6 h2 h4 h5 h8 h9 hb29 hb30 hb31 hb32
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h2_case_32 (a : ℕ → ℕ) (A : Finset ℕ) (hcommon : ∀ d : ℕ, (∀ i : Fin 9, d ∣ a i.val) → d ∣ (1 : ℕ))
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep2 : a 2 < a 3)
    (h9 : a 2 + a 6 = a 3 + a 5)
    (hb29 : a 2 + a 7 = a 3 + a 6)
    (hb30 : a 0 + a 4 = a 1 + a 2)
    (hb33 : a 2 + a 5 = a 3 + a 4)
    (hb34 : a 2 + a 8 = a 5 + a 7)
    (hb35 : a 3 + a 7 = a 4 + a 6)
    (hb36 : a 1 + a 6 = a 2 + a 4) :
    20 ≤ (restrictedSumset A).card := by
  exfalso
  apply oma_freiman_size9_h2_exclude_common_scale (d := a 3 - a 2) hcommon hbig
  · intro i
    fin_cases i
    · refine ⟨0, ?_⟩
      change a 0 = (a 3 - a 2) * 0
      clear hbig h9 hb29 hb30 hb33 hb34 hb35 hb36
      omega
    · refine ⟨2, ?_⟩
      change a 1 = (a 3 - a 2) * 2
      clear hbig h9 hb33 hb34 hb36
      omega
    · refine ⟨4, ?_⟩
      change a 2 = (a 3 - a 2) * 4
      clear hbig hb34
      omega
    · refine ⟨5, ?_⟩
      change a 3 = (a 3 - a 2) * 5
      clear hbig hb34
      omega
    · refine ⟨6, ?_⟩
      change a 4 = (a 3 - a 2) * 6
      clear hbig hb34
      omega
    · refine ⟨7, ?_⟩
      change a 5 = (a 3 - a 2) * 7
      clear hbig hb34
      omega
    · refine ⟨8, ?_⟩
      change a 6 = (a 3 - a 2) * 8
      clear hbig hb34
      omega
    · refine ⟨9, ?_⟩
      change a 7 = (a 3 - a 2) * 9
      clear hbig hb34
      omega
    · refine ⟨12, ?_⟩
      change a 8 = (a 3 - a 2) * 12
      clear hbig
      omega
  · change a 8 ≤ 15 * (a 3 - a 2)
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h2_case_33 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (h4 : a 1 + a 6 ≠ a 7)
    (h7 : a 1 + a 4 ≠ a 2 + a 3)
    (h8 : a 1 + a 8 ≠ a 2 + a 7)
    (h9 : a 2 + a 6 = a 3 + a 5)
    (hb0 : a 3 + a 8 ≠ a 4 + a 7)
    (hb29 : a 2 + a 7 = a 3 + a 6)
    (hb30 : a 0 + a 4 = a 1 + a 2)
    (hb31 : a 2 + a 8 ≠ a 3 + a 7)
    (hb33 : a 2 + a 5 = a 3 + a 4)
    (hb34 : a 2 + a 8 = a 5 + a 7)
    (hb35 : a 3 + a 7 = a 4 + a 6)
    (hb36 : a 1 + a 6 ≠ a 2 + a 4) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h2_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (1, 6), (1, 7), (2, 4), (2,
    5), (2, 7), (2, 8), (3, 7), (3, 8), (4, 7), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 5), (2, 4)), ((0, 6), (2, 4)), ((0, 6), (2, 5)), ((0, 7), (1, 6)), ((0, 7), (2,
    4)), ((0, 7), (2, 5)), ((1, 6), (2, 4)), ((1, 6), (2, 5)), ((1, 7), (2, 4)), ((1, 7),
    (2, 5)), ((2, 8), (3, 7)), ((2, 8), (4, 7)), ((3, 8), (4, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 5 ≠ a 2 + a 4
    clear hzero hstep2 h4 h7 h8 h9 hb0 hb29 hb31 hb34 hb35 hb36
    omega
  · change a 0 + a 6 ≠ a 2 + a 4
    clear hzero hstep2 hstep3 h4 h7 h8 hb0 hb31 hb34 hb36
    omega
  · change a 0 + a 6 ≠ a 2 + a 5
    clear hzero hstep2 h4 h7 h8 hb0 hb29 hb31 hb33 hb34 hb35 hb36
    omega
  · change a 0 + a 7 ≠ a 1 + a 6
    clear hstep1 hstep2 hstep3 h7 h8 h9 hb0 hb29 hb30 hb31 hb33 hb34 hb35 hb36
    omega
  · change a 0 + a 7 ≠ a 2 + a 4
    clear hzero hstep1 hstep2 hstep3 h4 h8 hb0 hb31 hb34 hb36
    omega
  · change a 0 + a 7 ≠ a 2 + a 5
    clear hzero hstep2 hstep3 h4 h7 h8 hb0 hb29 hb31 hb33 hb34 hb36
    omega
  · change a 1 + a 6 ≠ a 2 + a 4
    clear hzero hstep1 hstep2 hstep3 h4 h7 h8 h9 hb0 hb29 hb30 hb31 hb33 hb34 hb35
    omega
  · change a 1 + a 6 ≠ a 2 + a 5
    clear hzero hstep1 hstep2 hstep3 h4 h8 hb0 hb30 hb31 hb33 hb34 hb36
    omega
  · change a 1 + a 7 ≠ a 2 + a 4
    clear hzero hstep1 hstep2 hstep3 h4 h7 hb0 hb29 hb30 hb31 hb33 hb36
    omega
  · change a 1 + a 7 ≠ a 2 + a 5
    clear hzero hstep1 hstep2 hstep3 h4 h7 h8 h9 hb0 hb30 hb31 hb34 hb35
    omega
  · change a 2 + a 8 ≠ a 3 + a 7
    clear hzero hstep1 hstep2 hstep3 h4 h7 h8 h9 hb0 hb29 hb30 hb33 hb34 hb35 hb36
    omega
  · change a 2 + a 8 ≠ a 4 + a 7
    clear hzero hstep1 hstep3 h4 h7 h8 h9 hb0 hb29 hb30 hb31 hb35 hb36
    omega
  · change a 3 + a 8 ≠ a 4 + a 7
    clear hzero hstep1 hstep2 hstep3 h4 h7 h8 h9 hb29 hb30 hb31 hb33 hb34 hb35 hb36
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h2_case_34 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep6 : a 6 < a 7)
    (h3 : a 1 + a 4 ≠ a 5)
    (h7 : a 1 + a 4 ≠ a 2 + a 3)
    (hb0 : a 3 + a 8 ≠ a 4 + a 7)
    (hb29 : a 2 + a 7 = a 3 + a 6)
    (hb30 : a 0 + a 4 = a 1 + a 2)
    (hb31 : a 2 + a 8 ≠ a 3 + a 7)
    (hb33 : a 2 + a 5 = a 3 + a 4)
    (hb34 : a 2 + a 8 = a 5 + a 7)
    (hb35 : a 3 + a 7 ≠ a 4 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h2_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 4), (2, 3), (2, 4), (2, 5), (2, 6), (2,
    7), (2, 8), (3, 7), (3, 8), (4, 6), (4, 7), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (2, 3)), ((0, 5), (1, 4)), ((0, 5), (2, 3)), ((0, 5), (2, 4)), ((1, 4), (2,
    3)), ((2, 7), (4, 6)), ((2, 8), (3, 7)), ((2, 8), (4, 6)), ((2, 8), (4, 7)), ((3, 7),
    (4, 6)), ((3, 8), (4, 6)), ((3, 8), (4, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 2 + a 3
    clear hzero hstep3 hstep6 h3 h7 hb0 hb29 hb31 hb33 hb34 hb35
    omega
  · change a 0 + a 5 ≠ a 1 + a 4
    clear hstep1 hstep2 hstep3 hstep6 h7 hb0 hb29 hb30 hb31 hb33 hb34 hb35
    omega
  · change a 0 + a 5 ≠ a 2 + a 3
    clear hzero hstep2 hstep3 hstep6 h3 h7 hb0 hb29 hb31 hb34 hb35
    omega
  · change a 0 + a 5 ≠ a 2 + a 4
    clear hzero hstep2 hstep6 h3 h7 hb0 hb29 hb31 hb34 hb35
    omega
  · change a 1 + a 4 ≠ a 2 + a 3
    clear hzero hstep1 hstep2 hstep3 hstep6 h3 hb0 hb29 hb30 hb31 hb33 hb34 hb35
    omega
  · change a 2 + a 7 ≠ a 4 + a 6
    clear hzero hstep1 hstep2 hstep6 h3 h7 hb0 hb30 hb31 hb33 hb34 hb35
    omega
  · change a 2 + a 8 ≠ a 3 + a 7
    clear hzero hstep1 hstep2 hstep3 hstep6 h3 h7 hb0 hb29 hb30 hb33 hb34 hb35
    omega
  · change a 2 + a 8 ≠ a 4 + a 6
    clear hzero hstep1 hstep3 h3 h7 hb0 hb29 hb30 hb31 hb35
    omega
  · change a 2 + a 8 ≠ a 4 + a 7
    clear hzero hstep1 hstep3 hstep6 h3 h7 hb0 hb29 hb30 hb31 hb35
    omega
  · change a 3 + a 7 ≠ a 4 + a 6
    clear hzero hstep1 hstep2 hstep3 hstep6 h3 h7 hb0 hb29 hb30 hb31 hb33 hb34
    omega
  · change a 3 + a 8 ≠ a 4 + a 6
    clear hzero hstep1 hstep3 h3 h7 hb0 hb29 hb30 hb31 hb35
    omega
  · change a 3 + a 8 ≠ a 4 + a 7
    clear hzero hstep1 hstep2 hstep3 hstep6 h3 h7 hb29 hb30 hb31 hb33 hb34 hb35
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h2_case_35 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h6 : a 1 + a 7 ≠ a 8)
    (h7 : a 1 + a 4 ≠ a 2 + a 3)
    (hb0 : a 3 + a 8 ≠ a 4 + a 7)
    (hb30 : a 0 + a 4 = a 1 + a 2)
    (hb31 : a 2 + a 8 ≠ a 3 + a 7)
    (hb33 : a 2 + a 5 = a 3 + a 4)
    (hb34 : a 2 + a 8 ≠ a 5 + a 7) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h2_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 4), (2, 3), (2, 4), (2, 5), (2, 6), (2,
    7), (2, 8), (3, 7), (3, 8), (4, 7), (4, 8), (5, 7), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (2, 3)), ((0, 5), (1, 4)), ((0, 5), (2, 3)), ((0, 5), (2, 4)), ((1, 4), (2,
    3)), ((2, 8), (3, 7)), ((2, 8), (4, 7)), ((2, 8), (5, 7)), ((3, 8), (4, 7)), ((3, 8),
    (5, 7)), ((4, 8), (5, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 2 + a 3
    clear hzero hstep3 h3 h6 h7 hb0 hb31 hb33 hb34
    omega
  · change a 0 + a 5 ≠ a 1 + a 4
    clear hstep1 hstep2 hstep3 h6 h7 hb0 hb30 hb31 hb33 hb34
    omega
  · change a 0 + a 5 ≠ a 2 + a 3
    clear hzero hstep2 hstep3 h3 h6 h7 hb0 hb31 hb34
    omega
  · change a 0 + a 5 ≠ a 2 + a 4
    clear hzero hstep2 h3 h6 h7 hb0 hb31 hb34
    omega
  · change a 1 + a 4 ≠ a 2 + a 3
    clear hzero hstep1 hstep2 hstep3 h3 h6 hb0 hb30 hb31 hb33 hb34
    omega
  · change a 2 + a 8 ≠ a 3 + a 7
    clear hzero hstep1 hstep2 hstep3 h3 h6 h7 hb0 hb30 hb33 hb34
    omega
  · change a 2 + a 8 ≠ a 4 + a 7
    clear hstep1 hstep2 hstep3 h3 h7 hb0 hb31 hb33 hb34
    omega
  · change a 2 + a 8 ≠ a 5 + a 7
    clear hzero hstep1 hstep2 hstep3 h3 h6 h7 hb0 hb30 hb31 hb33
    omega
  · change a 3 + a 8 ≠ a 4 + a 7
    clear hzero hstep1 hstep2 hstep3 h3 h6 h7 hb30 hb31 hb33 hb34
    omega
  · change a 3 + a 8 ≠ a 5 + a 7
    clear hstep1 hstep2 hstep3 h3 h7 hb0 hb31 hb34
    omega
  · change a 4 + a 8 ≠ a 5 + a 7
    clear hzero hstep1 hstep2 hstep3 h3 h6 h7 hb0 hb30 hb34
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h2_case_36 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (h2 : a 1 + a 3 ≠ a 4)
    (h7 : a 1 + a 4 ≠ a 2 + a 3)
    (h9 : a 2 + a 6 = a 3 + a 5)
    (hb29 : a 2 + a 7 = a 3 + a 6)
    (hb30 : a 0 + a 4 = a 1 + a 2)
    (hb31 : a 2 + a 8 ≠ a 3 + a 7)
    (hb33 : a 2 + a 5 ≠ a 3 + a 4) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h2_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (1, 3), (1, 4), (2, 3), (2, 4), (2, 5), (2, 6), (3,
    4), (4, 5), (4, 6), (4, 7), (5, 6), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 4), (2, 3)), ((1, 4), (2, 3)), ((2, 5), (3, 4)), ((2, 6), (3,
    4)), ((2, 6), (4, 5)), ((4, 7), (5, 6)), ((5, 8), (6, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear hstep1 hstep2 hstep3 hstep4 h7 h9 hb29 hb30 hb31 hb33
    omega
  · change a 0 + a 4 ≠ a 2 + a 3
    clear hzero hstep3 hstep4 h2 h7 h9 hb29 hb31 hb33
    omega
  · change a 1 + a 4 ≠ a 2 + a 3
    clear hzero hstep1 hstep2 hstep3 hstep4 h2 h9 hb29 hb30 hb31 hb33
    omega
  · change a 2 + a 5 ≠ a 3 + a 4
    clear hzero hstep1 hstep2 hstep3 hstep4 h2 h7 h9 hb29 hb30 hb31
    omega
  · change a 2 + a 6 ≠ a 3 + a 4
    clear hzero hstep1 hstep2 hstep3 h2 h7 hb29 hb30 hb31 hb33
    omega
  · change a 2 + a 6 ≠ a 4 + a 5
    clear hzero hstep1 hstep2 hstep4 h2 h7 hb29 hb30 hb31 hb33
    omega
  · change a 4 + a 7 ≠ a 5 + a 6
    clear hzero hstep1 hstep2 hstep3 hstep4 h2 h7 h9 hb30 hb31
    omega
  · change a 5 + a 8 ≠ a 6 + a 7
    clear hzero hstep1 hstep2 hstep3 hstep4 h2 h7 hb29 hb30 hb33
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h2_case_37 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep4 : a 4 < a 5)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h5 : a 1 + a 5 ≠ a 6)
    (h8 : a 1 + a 8 ≠ a 2 + a 7)
    (h9 : a 2 + a 6 = a 3 + a 5)
    (hb29 : a 2 + a 7 = a 3 + a 6)
    (hb30 : a 0 + a 4 ≠ a 1 + a 2)
    (hb37 : a 0 + a 4 = a 2 + a 3)
    (hb38 : a 1 + a 6 = a 2 + a 5) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h2_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1,
    7), (2, 7), (3, 7), (4, 5), (4, 6), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (1, 3)), ((0, 5), (1, 2)), ((0, 5), (1,
    3)), ((0, 5), (1, 4)), ((1, 6), (4, 5)), ((1, 7), (4, 5)), ((1, 7), (4, 6)), ((2, 7),
    (4, 5)), ((2, 7), (4, 6)), ((3, 7), (4, 5)), ((3, 7), (4, 6)), ((5, 8), (6, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear hstep0 hstep1 hstep2 hstep4 h2 h3 h5 h8 h9 hb29 hb30 hb37 hb38
    omega
  · change a 0 + a 4 ≠ a 1 + a 2
    clear hzero hstep0 hstep1 hstep2 hstep4 h1 h2 h3 h5 h8 h9 hb29 hb37 hb38
    omega
  · change a 0 + a 4 ≠ a 1 + a 3
    clear hstep0 hstep1 hstep2 hstep4 h1 h3 h5 h8 h9 hb29 hb30 hb37 hb38
    omega
  · change a 0 + a 5 ≠ a 1 + a 2
    clear hzero hstep0 h1 h2 h3 h5 h8 h9 hb29 hb30 hb38
    omega
  · change a 0 + a 5 ≠ a 1 + a 3
    clear hzero hstep0 hstep2 h1 h2 h3 h5 h8 h9 hb29 hb30 hb38
    omega
  · change a 0 + a 5 ≠ a 1 + a 4
    clear hstep0 hstep1 hstep2 hstep4 h1 h2 h5 h8 h9 hb29 hb30 hb37 hb38
    omega
  · change a 1 + a 6 ≠ a 4 + a 5
    clear hzero hstep2 hstep4 h1 h2 h3 h5 h8 hb29 hb30 hb38
    omega
  · change a 1 + a 7 ≠ a 4 + a 5
    clear hzero hstep2 hstep4 h1 h2 h3 h5 h8 h9 hb30
    omega
  · change a 1 + a 7 ≠ a 4 + a 6
    clear hzero hstep2 hstep4 h1 h2 h3 h5 h8 h9 hb30 hb38
    omega
  · change a 2 + a 7 ≠ a 4 + a 5
    clear hzero hstep1 hstep2 hstep4 h1 h2 h3 h5 h8 h9 hb30
    omega
  · change a 2 + a 7 ≠ a 4 + a 6
    clear hzero hstep2 hstep4 h1 h2 h3 h5 h8 h9 hb30 hb38
    omega
  · change a 3 + a 7 ≠ a 4 + a 5
    clear hstep0 hstep1 hstep2 hstep4 h1 h2 h3 h8 hb30
    omega
  · change a 3 + a 7 ≠ a 4 + a 6
    clear hzero hstep1 hstep2 hstep4 h1 h2 h3 h5 h8 hb30
    omega
  · change a 5 + a 8 ≠ a 6 + a 7
    clear hzero hstep0 hstep1 hstep2 hstep4 h1 h2 h3 h5 h9 hb29 hb30 hb37
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h2_case_38 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep4 : a 4 < a 5)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (hb0 : a 3 + a 8 ≠ a 4 + a 7)
    (hb30 : a 0 + a 4 ≠ a 1 + a 2)
    (hb37 : a 0 + a 4 = a 2 + a 3)
    (hb38 : a 1 + a 6 ≠ a 2 + a 5) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h2_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (2,
    5), (2, 6), (2, 7), (3, 7), (3, 8), (4, 7), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (1, 3)), ((0, 5), (1, 2)), ((0, 5), (1,
    3)), ((0, 5), (1, 4)), ((1, 6), (2, 5)), ((3, 8), (4, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear hstep1 hstep2 hstep4 h2 h3 hb0 hb30 hb37 hb38
    omega
  · change a 0 + a 4 ≠ a 1 + a 2
    clear hzero hstep1 hstep2 hstep4 h1 h2 h3 hb0 hb37 hb38
    omega
  · change a 0 + a 4 ≠ a 1 + a 3
    clear hstep1 hstep2 hstep4 h1 h3 hb0 hb30 hb37 hb38
    omega
  · change a 0 + a 5 ≠ a 1 + a 2
    clear hzero h1 h2 h3 hb0 hb30 hb38
    omega
  · change a 0 + a 5 ≠ a 1 + a 3
    clear hzero hstep2 h1 h2 h3 hb0 hb30 hb38
    omega
  · change a 0 + a 5 ≠ a 1 + a 4
    clear hstep1 hstep2 hstep4 h1 h2 hb0 hb30 hb37 hb38
    omega
  · change a 1 + a 6 ≠ a 2 + a 5
    clear hzero hstep1 hstep2 hstep4 h1 h2 h3 hb0 hb30 hb37
    omega
  · change a 3 + a 8 ≠ a 4 + a 7
    clear hzero hstep1 hstep2 hstep4 h1 h2 h3 hb30 hb37 hb38
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h2_case_39 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (h5 : a 1 + a 5 ≠ a 6)
    (h6 : a 1 + a 7 ≠ a 8)
    (h7 : a 1 + a 4 ≠ a 2 + a 3)
    (h8 : a 1 + a 8 ≠ a 2 + a 7)
    (h9 : a 2 + a 6 = a 3 + a 5)
    (hb0 : a 3 + a 8 ≠ a 4 + a 7)
    (hb29 : a 2 + a 7 = a 3 + a 6)
    (hb40 : a 1 + a 5 = a 2 + a 3)
    (hb41 : a 0 + a 5 = a 1 + a 2)
    (hb42 : a 0 + a 7 = a 1 + a 4) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h2_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (1, 5), (1, 6), (1, 7), (2,
    6), (2, 7), (3, 7), (3, 8), (4, 7), (4, 8), (5, 8), (6, 7), (6, 8), (7, 8)]
    [((0, 6), (1, 5)), ((0, 7), (1, 5)), ((0, 7), (1, 6)), ((0, 7), (2, 6)), ((1, 7), (2,
    6)), ((3, 8), (4, 7)), ((3, 8), (6, 7)), ((4, 8), (6, 7)), ((5, 8), (6, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 6 ≠ a 1 + a 5
    clear hstep2 hstep3 hstep4 h4 h6 h7 h8 h9 hb0 hb29 hb40 hb41 hb42
    omega
  · change a 0 + a 7 ≠ a 1 + a 5
    clear hzero hstep2 hstep3 hstep4 h4 h5 h6 h8 h9 hb0 hb29 hb41
    omega
  · change a 0 + a 7 ≠ a 1 + a 6
    clear hstep2 hstep3 hstep4 h5 h6 h7 h8 h9 hb0 hb29 hb40 hb41 hb42
    omega
  · change a 0 + a 7 ≠ a 2 + a 6
    clear hzero h4 h5 h6 h7 h8 hb0 hb29 hb41
    omega
  · change a 1 + a 7 ≠ a 2 + a 6
    clear hzero hstep2 hstep3 h4 h5 h6 h7 h8 hb0 hb29
    omega
  · change a 3 + a 8 ≠ a 4 + a 7
    clear hzero hstep2 hstep3 hstep4 h4 h5 h6 h7 h8 h9 hb29 hb40 hb41 hb42
    omega
  · change a 3 + a 8 ≠ a 6 + a 7
    clear hstep2 hstep3 hstep4 h4 h5 h7 h8 hb0 hb29 hb40 hb42
    omega
  · change a 4 + a 8 ≠ a 6 + a 7
    clear hzero hstep2 hstep3 hstep4 h4 h5 h6 h7 h9 hb0
    omega
  · change a 5 + a 8 ≠ a 6 + a 7
    clear hzero hstep2 hstep3 hstep4 h4 h5 h6 h7 h8 h9 hb40
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h2_case_40 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (h3 : a 1 + a 4 ≠ a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (h5 : a 1 + a 5 ≠ a 6)
    (h9 : a 2 + a 6 = a 3 + a 5)
    (hb0 : a 3 + a 8 ≠ a 4 + a 7)
    (hb29 : a 2 + a 7 = a 3 + a 6)
    (hb39 : a 2 + a 5 = a 3 + a 4)
    (hb40 : a 1 + a 5 = a 2 + a 3)
    (hb41 : a 0 + a 5 = a 1 + a 2)
    (hb42 : a 0 + a 7 ≠ a 1 + a 4) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h2_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (1, 4), (1, 5), (1, 6), (2,
    4), (2, 5), (2, 6), (2, 7), (3, 7), (3, 8), (4, 7), (5, 8), (6, 8), (7, 8)]
    [((0, 5), (1, 4)), ((0, 5), (2, 4)), ((0, 6), (1, 4)), ((0, 6), (1, 5)), ((0, 6), (2,
    4)), ((0, 6), (2, 5)), ((0, 7), (1, 4)), ((0, 7), (1, 5)), ((0, 7), (1, 6)), ((0, 7),
    (2, 4)), ((0, 7), (2, 5)), ((0, 7), (2, 6)), ((1, 5), (2, 4)), ((1, 6), (2, 4)), ((1,
    6), (2, 5)), ((3, 8), (4, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 5 ≠ a 1 + a 4
    clear hstep0 hstep2 hstep3 hstep4 h4 h5 h9 hb0 hb29 hb39 hb40 hb41 hb42
    omega
  · change a 0 + a 5 ≠ a 2 + a 4
    clear hzero hstep0 h3 h4 h5 h9 hb0 hb29 hb39 hb42
    omega
  · change a 0 + a 6 ≠ a 1 + a 4
    clear hzero hstep0 hstep2 hstep4 h3 h4 h5 hb0 hb29 hb39 hb40 hb42
    omega
  · change a 0 + a 6 ≠ a 1 + a 5
    clear hstep0 hstep2 hstep3 hstep4 h3 h4 h9 hb0 hb29 hb39 hb40 hb41 hb42
    omega
  · change a 0 + a 6 ≠ a 2 + a 4
    clear hzero hstep0 hstep2 h3 h4 h5 hb0 hb29 hb39 hb42
    omega
  · change a 0 + a 6 ≠ a 2 + a 5
    clear hzero hstep2 hstep4 h3 h4 h5 hb0 hb29 hb41 hb42
    omega
  · change a 0 + a 7 ≠ a 1 + a 4
    clear hzero hstep0 hstep2 hstep3 hstep4 h3 h4 h5 h9 hb0 hb29 hb39 hb40 hb41
    omega
  · change a 0 + a 7 ≠ a 1 + a 5
    clear hzero hstep0 hstep2 hstep4 h3 h4 h5 hb0 hb40 hb42
    omega
  · change a 0 + a 7 ≠ a 1 + a 6
    clear hstep0 hstep2 hstep3 hstep4 h3 h5 h9 hb0 hb29 hb39 hb40 hb41 hb42
    omega
  · change a 0 + a 7 ≠ a 2 + a 4
    clear hzero hstep0 hstep2 hstep4 h3 h4 h5 hb0 hb42
    omega
  · change a 0 + a 7 ≠ a 2 + a 5
    clear hzero hstep0 hstep2 h3 h4 h5 hb0 hb42
    omega
  · change a 0 + a 7 ≠ a 2 + a 6
    clear hzero hstep0 hstep2 h3 h4 h5 h9 hb0 hb39 hb42
    omega
  · change a 1 + a 5 ≠ a 2 + a 4
    clear hzero hstep0 hstep2 hstep4 h3 h4 h5 h9 hb0 hb29 hb39 hb41 hb42
    omega
  · change a 1 + a 6 ≠ a 2 + a 4
    clear hzero hstep0 hstep2 hstep3 hstep4 h3 h4 h5 h9 hb0 hb39
    omega
  · change a 1 + a 6 ≠ a 2 + a 5
    clear hzero hstep0 hstep2 hstep4 h3 h4 h5 hb0 hb29 hb41 hb42
    omega
  · change a 3 + a 8 ≠ a 4 + a 7
    clear hzero hstep0 hstep2 hstep3 hstep4 h3 h4 h5 h9 hb29 hb39 hb40 hb41 hb42
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h2_case_41 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep3 : a 3 < a 4)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (hb0 : a 3 + a 8 ≠ a 4 + a 7)
    (hb30 : a 0 + a 4 ≠ a 1 + a 2)
    (hb39 : a 2 + a 5 = a 3 + a 4)
    (hb40 : a 1 + a 5 = a 2 + a 3)
    (hb41 : a 0 + a 5 ≠ a 1 + a 2) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h2_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 4), (2,
    5), (2, 6), (2, 7), (3, 7), (3, 8), (4, 7), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (1, 3)), ((0, 5), (1, 2)), ((0, 5), (1,
    3)), ((0, 5), (1, 4)), ((0, 5), (2, 4)), ((1, 5), (2, 4)), ((3, 8), (4, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear hstep0 hstep3 h2 h3 hb0 hb30 hb39 hb40 hb41
    omega
  · change a 0 + a 4 ≠ a 1 + a 2
    clear hzero hstep0 hstep3 h1 h2 h3 hb0 hb39 hb40 hb41
    omega
  · change a 0 + a 4 ≠ a 1 + a 3
    clear hstep0 hstep3 h1 h3 hb0 hb30 hb39 hb40 hb41
    omega
  · change a 0 + a 5 ≠ a 1 + a 2
    clear hzero hstep0 hstep3 h1 h2 h3 hb0 hb30 hb39 hb40
    omega
  · change a 0 + a 5 ≠ a 1 + a 3
    clear hzero hstep0 hstep3 h1 h2 h3 hb0 hb40 hb41
    omega
  · change a 0 + a 5 ≠ a 1 + a 4
    clear hstep0 hstep3 h1 h2 hb0 hb30 hb39 hb40 hb41
    omega
  · change a 0 + a 5 ≠ a 2 + a 4
    clear hzero h1 h2 h3 hb0 hb30 hb39 hb41
    omega
  · change a 1 + a 5 ≠ a 2 + a 4
    clear hzero hstep0 h1 h2 h3 hb0 hb30 hb39 hb41
    omega
  · change a 3 + a 8 ≠ a 4 + a 7
    clear hzero hstep0 hstep3 h1 h2 h3 hb30 hb39 hb40 hb41
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h2_case_42 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep3 : a 3 < a 4)
    (hstep5 : a 5 < a 6)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h7 : a 1 + a 4 ≠ a 2 + a 3)
    (h8 : a 1 + a 8 ≠ a 2 + a 7)
    (h9 : a 2 + a 6 = a 3 + a 5)
    (hb29 : a 2 + a 7 = a 3 + a 6)
    (hb30 : a 0 + a 4 ≠ a 1 + a 2)
    (hb37 : a 0 + a 4 ≠ a 2 + a 3)
    (hb39 : a 2 + a 5 = a 3 + a 4)
    (hb40 : a 1 + a 5 ≠ a 2 + a 3)
    (hb43 : a 1 + a 5 = a 2 + a 4) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h2_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (2,
    3), (2, 7), (3, 7), (4, 6), (4, 7), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (1, 3)), ((0, 4), (2, 3)), ((1, 4), (2,
    3)), ((1, 5), (2, 3)), ((1, 6), (2, 3)), ((1, 7), (2, 3)), ((1, 7), (4, 6)), ((2, 7),
    (4, 6)), ((3, 7), (4, 6)), ((5, 8), (6, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear hstep1 hstep3 hstep5 hstep6 h2 h7 h8 h9 hb29 hb30 hb37 hb39 hb40 hb43
    omega
  · change a 0 + a 4 ≠ a 1 + a 2
    clear hzero hstep1 hstep3 hstep5 hstep6 h1 h2 h7 h8 h9 hb29 hb37 hb39 hb40 hb43
    omega
  · change a 0 + a 4 ≠ a 1 + a 3
    clear hstep1 hstep3 hstep5 hstep6 h1 h7 h8 h9 hb29 hb30 hb37 hb39 hb40 hb43
    omega
  · change a 0 + a 4 ≠ a 2 + a 3
    clear hzero hstep1 hstep3 hstep5 hstep6 h1 h2 h7 h8 h9 hb29 hb30 hb39 hb40 hb43
    omega
  · change a 1 + a 4 ≠ a 2 + a 3
    clear hzero hstep1 hstep3 hstep5 hstep6 h1 h2 h8 h9 hb29 hb30 hb37 hb39 hb40 hb43
    omega
  · change a 1 + a 5 ≠ a 2 + a 3
    clear hzero hstep1 hstep3 hstep5 hstep6 h1 h2 h7 h8 h9 hb29 hb30 hb37 hb39 hb43
    omega
  · change a 1 + a 6 ≠ a 2 + a 3
    clear hzero hstep1 hstep6 h1 h2 h7 h8 h9 hb29 hb30 hb37 hb39 hb40
    omega
  · change a 1 + a 7 ≠ a 2 + a 3
    clear hzero hstep1 h1 h2 h7 h8 h9 hb29 hb30 hb37 hb39 hb40
    omega
  · change a 1 + a 7 ≠ a 4 + a 6
    clear hzero hstep5 hstep6 h1 h2 h7 h8 h9 hb30 hb37 hb39 hb40 hb43
    omega
  · change a 2 + a 7 ≠ a 4 + a 6
    clear hzero hstep1 hstep5 hstep6 h1 h2 h7 h8 h9 hb30 hb37 hb39 hb40 hb43
    omega
  · change a 3 + a 7 ≠ a 4 + a 6
    clear hzero hstep1 hstep3 hstep5 hstep6 h1 h2 h8 h9 hb30 hb37 hb40
    omega
  · change a 5 + a 8 ≠ a 6 + a 7
    clear hzero hstep1 hstep3 hstep5 hstep6 h1 h2 h7 hb29 hb30 hb37 hb40
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h2_case_43 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h7 : a 1 + a 4 ≠ a 2 + a 3)
    (hb0 : a 3 + a 8 ≠ a 4 + a 7)
    (hb30 : a 0 + a 4 ≠ a 1 + a 2)
    (hb37 : a 0 + a 4 ≠ a 2 + a 3)
    (hb40 : a 1 + a 5 ≠ a 2 + a 3)
    (hb43 : a 1 + a 5 ≠ a 2 + a 4) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h2_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2,
    5), (2, 6), (2, 7), (3, 7), (3, 8), (4, 7), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (1, 3)), ((0, 4), (2, 3)), ((1, 4), (2,
    3)), ((1, 5), (2, 3)), ((1, 5), (2, 4)), ((3, 8), (4, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear h2 h7 hb0 hb30 hb37 hb40 hb43
    omega
  · change a 0 + a 4 ≠ a 1 + a 2
    clear hzero h1 h2 h7 hb0 hb37 hb40 hb43
    omega
  · change a 0 + a 4 ≠ a 1 + a 3
    clear h1 h7 hb0 hb30 hb37 hb40 hb43
    omega
  · change a 0 + a 4 ≠ a 2 + a 3
    clear hzero h1 h2 h7 hb0 hb30 hb40 hb43
    omega
  · change a 1 + a 4 ≠ a 2 + a 3
    clear hzero h1 h2 hb0 hb30 hb37 hb40 hb43
    omega
  · change a 1 + a 5 ≠ a 2 + a 3
    clear hzero h1 h2 h7 hb0 hb30 hb37 hb43
    omega
  · change a 1 + a 5 ≠ a 2 + a 4
    clear hzero h1 h2 h7 hb0 hb30 hb37 hb40
    omega
  · change a 3 + a 8 ≠ a 4 + a 7
    clear hzero h1 h2 h7 hb30 hb37 hb40 hb43
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h2_case_44 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h7 : a 1 + a 4 ≠ a 2 + a 3)
    (h9 : a 2 + a 6 = a 3 + a 5)
    (hb29 : a 2 + a 7 = a 3 + a 6)
    (hb30 : a 0 + a 4 ≠ a 1 + a 2)
    (hb37 : a 0 + a 4 ≠ a 2 + a 3)
    (hb39 : a 2 + a 5 ≠ a 3 + a 4) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h2_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (2, 5), (2,
    6), (3, 4), (4, 5), (4, 6), (4, 7), (5, 6), (5, 7), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (1, 3)), ((0, 4), (2, 3)), ((1, 4), (2,
    3)), ((2, 5), (3, 4)), ((2, 6), (3, 4)), ((2, 6), (4, 5)), ((4, 7), (5, 6))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear hstep3 hstep4 h2 h7 h9 hb29 hb30 hb37 hb39
    omega
  · change a 0 + a 4 ≠ a 1 + a 2
    clear hzero hstep3 hstep4 h1 h2 h7 h9 hb29 hb37 hb39
    omega
  · change a 0 + a 4 ≠ a 1 + a 3
    clear hstep3 hstep4 h1 h7 h9 hb29 hb30 hb37 hb39
    omega
  · change a 0 + a 4 ≠ a 2 + a 3
    clear hzero hstep3 hstep4 h1 h2 h7 h9 hb29 hb30 hb39
    omega
  · change a 1 + a 4 ≠ a 2 + a 3
    clear hzero hstep3 hstep4 h1 h2 h9 hb29 hb30 hb37 hb39
    omega
  · change a 2 + a 5 ≠ a 3 + a 4
    clear hzero hstep3 hstep4 h1 h2 h7 h9 hb29 hb30 hb37
    omega
  · change a 2 + a 6 ≠ a 3 + a 4
    clear hzero hstep3 h1 h2 h7 hb29 hb30 hb37 hb39
    omega
  · change a 2 + a 6 ≠ a 4 + a 5
    clear hzero hstep4 h1 h2 h7 hb29 hb30 hb37 hb39
    omega
  · change a 4 + a 7 ≠ a 5 + a 6
    clear hzero hstep3 hstep4 h1 h2 h7 h9 hb30 hb37
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h2_case_45 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep6 : a 6 < a 7)
    (h3 : a 1 + a 4 ≠ a 5)
    (h5 : a 1 + a 5 ≠ a 6)
    (h8 : a 1 + a 8 ≠ a 2 + a 7)
    (h9 : a 2 + a 6 = a 3 + a 5)
    (hb0 : a 3 + a 8 ≠ a 4 + a 7)
    (hb29 : a 2 + a 7 ≠ a 3 + a 6)
    (hb44 : a 2 + a 5 = a 3 + a 4)
    (hb45 : a 0 + a 4 = a 1 + a 2)
    (hb46 : a 4 + a 8 = a 5 + a 7) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h2_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 4), (1, 5), (1, 6), (2, 5), (2,
    6), (3, 6), (4, 5), (4, 6), (4, 7), (4, 8), (5, 6), (5, 8), (6, 8), (7, 8)]
    [((0, 5), (1, 4)), ((0, 6), (1, 4)), ((0, 6), (1, 5)), ((0, 6), (2, 5)), ((0, 6), (4,
    5)), ((1, 6), (2, 5)), ((1, 6), (4, 5)), ((2, 6), (4, 5)), ((3, 6), (4, 5)), ((4, 7),
    (5, 6)), ((4, 8), (5, 6))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 5 ≠ a 1 + a 4
    clear hstep1 hstep2 hstep3 hstep6 h5 h8 h9 hb0 hb29 hb44 hb45 hb46
    omega
  · change a 0 + a 6 ≠ a 1 + a 4
    clear hzero hstep1 hstep2 hstep3 hstep6 h3 h5 h8 hb29 hb44
    omega
  · change a 0 + a 6 ≠ a 1 + a 5
    clear hstep1 hstep2 hstep3 hstep6 h3 h8 h9 hb0 hb29 hb44 hb45 hb46
    omega
  · change a 0 + a 6 ≠ a 2 + a 5
    clear hzero hstep2 hstep6 h3 h5 h8 hb0 hb29 hb44 hb46
    omega
  · change a 0 + a 6 ≠ a 4 + a 5
    clear hzero hstep6 h3 h5 h8 hb0 hb29 hb44 hb46
    omega
  · change a 1 + a 6 ≠ a 2 + a 5
    clear hzero hstep1 hstep2 hstep3 hstep6 h3 h5 hb0 hb29 hb45
    omega
  · change a 1 + a 6 ≠ a 4 + a 5
    clear hzero hstep2 hstep6 h3 h5 h8 hb0 hb29 hb44 hb45 hb46
    omega
  · change a 2 + a 6 ≠ a 4 + a 5
    clear hzero hstep1 hstep2 hstep6 h3 h5 h8 hb0 hb29 hb44 hb45 hb46
    omega
  · change a 3 + a 6 ≠ a 4 + a 5
    clear hzero hstep1 hstep2 hstep3 hstep6 h3 h5 h8 hb29 hb45
    omega
  · change a 4 + a 7 ≠ a 5 + a 6
    clear hzero hstep1 hstep2 hstep3 hstep6 h3 h5 h8 h9 hb0 hb45 hb46
    omega
  · change a 4 + a 8 ≠ a 5 + a 6
    clear hzero hstep1 hstep2 hstep3 h3 h5 h8 h9 hb0 hb29 hb44 hb45
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h2_case_46 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h6 : a 1 + a 7 ≠ a 8)
    (h7 : a 1 + a 4 ≠ a 2 + a 3)
    (hb0 : a 3 + a 8 ≠ a 4 + a 7)
    (hb29 : a 2 + a 7 ≠ a 3 + a 6)
    (hb44 : a 2 + a 5 = a 3 + a 4)
    (hb45 : a 0 + a 4 = a 1 + a 2)
    (hb46 : a 4 + a 8 ≠ a 5 + a 7) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h2_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 4), (2, 3), (2, 4), (2, 5), (2, 6), (2,
    7), (3, 6), (3, 7), (3, 8), (4, 7), (4, 8), (5, 7), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (2, 3)), ((0, 5), (1, 4)), ((0, 5), (2, 3)), ((0, 5), (2, 4)), ((1, 4), (2,
    3)), ((2, 7), (3, 6)), ((3, 8), (4, 7)), ((3, 8), (5, 7)), ((4, 8), (5, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 2 + a 3
    clear hzero hstep3 h3 h6 h7 hb0 hb29 hb44 hb46
    omega
  · change a 0 + a 5 ≠ a 1 + a 4
    clear hstep1 hstep2 hstep3 h6 h7 hb0 hb29 hb44 hb45 hb46
    omega
  · change a 0 + a 5 ≠ a 2 + a 3
    clear hzero hstep2 hstep3 h3 h6 h7 hb0 hb29 hb46
    omega
  · change a 0 + a 5 ≠ a 2 + a 4
    clear hzero hstep2 h3 h6 h7 hb0 hb29 hb46
    omega
  · change a 1 + a 4 ≠ a 2 + a 3
    clear hzero hstep1 hstep2 hstep3 h3 h6 hb0 hb29 hb44 hb45 hb46
    omega
  · change a 2 + a 7 ≠ a 3 + a 6
    clear hzero hstep1 hstep2 hstep3 h3 h6 h7 hb0 hb44 hb45 hb46
    omega
  · change a 3 + a 8 ≠ a 4 + a 7
    clear hzero hstep1 hstep2 hstep3 h3 h6 h7 hb29 hb44 hb45 hb46
    omega
  · change a 3 + a 8 ≠ a 5 + a 7
    clear hstep1 hstep2 hstep3 h3 h7 hb0 hb29 hb46
    omega
  · change a 4 + a 8 ≠ a 5 + a 7
    clear hzero hstep1 hstep2 hstep3 h3 h6 h7 hb0 hb29 hb44 hb45
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h2_case_47 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep3 : a 3 < a 4)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h7 : a 1 + a 4 ≠ a 2 + a 3)
    (h8 : a 1 + a 8 ≠ a 2 + a 7)
    (h9 : a 2 + a 6 = a 3 + a 5)
    (hb29 : a 2 + a 7 ≠ a 3 + a 6)
    (hb44 : a 2 + a 5 = a 3 + a 4)
    (hb45 : a 0 + a 4 ≠ a 1 + a 2)
    (hb47 : a 1 + a 5 = a 2 + a 4) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h2_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (2, 6), (3,
    6), (4, 5), (4, 6), (4, 7), (5, 6), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (1, 3)), ((1, 6), (4, 5)), ((2, 6), (4,
    5)), ((3, 6), (4, 5)), ((4, 7), (5, 6)), ((5, 8), (6, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear hstep1 hstep3 h2 h7 h8 h9 hb29 hb44 hb45 hb47
    omega
  · change a 0 + a 4 ≠ a 1 + a 2
    clear hzero hstep1 hstep3 h1 h2 h7 h8 h9 hb29 hb44 hb47
    omega
  · change a 0 + a 4 ≠ a 1 + a 3
    clear hstep1 hstep3 h1 h7 h8 h9 hb29 hb44 hb45 hb47
    omega
  · change a 1 + a 6 ≠ a 4 + a 5
    clear hzero h1 h2 h7 h8 hb29 hb44 hb45 hb47
    omega
  · change a 2 + a 6 ≠ a 4 + a 5
    clear hzero hstep1 h1 h2 h7 h8 hb29 hb44 hb45 hb47
    omega
  · change a 3 + a 6 ≠ a 4 + a 5
    clear hzero hstep1 hstep3 h1 h2 h8 hb29 hb45
    omega
  · change a 4 + a 7 ≠ a 5 + a 6
    clear hzero hstep1 hstep3 h1 h2 h7 h8 h9 hb45 hb47
    omega
  · change a 5 + a 8 ≠ a 6 + a 7
    clear hzero hstep1 hstep3 h1 h2 h7 hb29 hb45
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h2_case_48 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (hb0 : a 3 + a 8 ≠ a 4 + a 7)
    (hb29 : a 2 + a 7 ≠ a 3 + a 6)
    (hb45 : a 0 + a 4 ≠ a 1 + a 2)
    (hb47 : a 1 + a 5 ≠ a 2 + a 4) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h2_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (2, 4), (2, 5), (2,
    6), (2, 7), (3, 6), (3, 7), (3, 8), (4, 7), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (1, 3)), ((1, 5), (2, 4)), ((2, 7), (3,
    6)), ((3, 8), (4, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear h2 hb0 hb29 hb45 hb47
    omega
  · change a 0 + a 4 ≠ a 1 + a 2
    clear hzero h1 h2 hb0 hb29 hb47
    omega
  · change a 0 + a 4 ≠ a 1 + a 3
    clear h1 hb0 hb29 hb45 hb47
    omega
  · change a 1 + a 5 ≠ a 2 + a 4
    clear hzero h1 h2 hb0 hb29 hb45
    omega
  · change a 2 + a 7 ≠ a 3 + a 6
    clear hzero h1 h2 hb0 hb45 hb47
    omega
  · change a 3 + a 8 ≠ a 4 + a 7
    clear hzero h1 h2 hb29 hb45 hb47
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem oma_freiman_size9_h2_case_49 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep4 : a 4 < a 5)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 ≠ a 3)
    (h7 : a 1 + a 4 ≠ a 2 + a 3)
    (h9 : a 2 + a 6 = a 3 + a 5)
    (hb0 : a 3 + a 8 ≠ a 4 + a 7)
    (hb29 : a 2 + a 7 ≠ a 3 + a 6)
    (hb44 : a 2 + a 5 ≠ a 3 + a 4) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_h2_certified_sum_bound ha hm
    [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (2, 5), (2, 6), (2,
    7), (3, 4), (3, 6), (3, 7), (3, 8), (4, 7), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((1, 4), (2, 3)), ((2, 5), (3, 4)), ((2, 6), (3, 4)), ((2, 7), (3,
    4)), ((2, 7), (3, 6)), ((3, 8), (4, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear hstep4 hstep6 h7 h9 hb0 hb29 hb44
    omega
  · change a 1 + a 4 ≠ a 2 + a 3
    clear hzero hstep4 hstep6 h1 h9 hb0 hb29 hb44
    omega
  · change a 2 + a 5 ≠ a 3 + a 4
    clear hzero hstep4 hstep6 h1 h7 h9 hb0 hb29
    omega
  · change a 2 + a 6 ≠ a 3 + a 4
    clear hzero hstep6 h1 h7 hb0 hb29 hb44
    omega
  · change a 2 + a 7 ≠ a 3 + a 4
    clear hzero h1 h7 hb0 hb29 hb44
    omega
  · change a 2 + a 7 ≠ a 3 + a 6
    clear hzero hstep4 hstep6 h1 h7 h9 hb0 hb44
    omega
  · change a 3 + a 8 ≠ a 4 + a 7
    clear hzero hstep4 hstep6 h1 h7 h9 hb29 hb44
    omega

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H3_R1.H2 := by
  intro a ha hzero hgcd hbig h
  let A : Finset ℕ := (Finset.range 9).image a
  change 20 ≤ (restrictedSumset A).card
  have hm (i : ℕ) (hi : i < 9) : a i ∈ A :=
    Finset.mem_image_of_mem a (Finset.mem_range.mpr hi)
  have hcommon (d : ℕ) (hd : ∀ i : Fin 9, d ∣ a i.val) : d ∣ (1 : ℕ) := by
    rw [← hgcd]
    exact Finset.dvd_gcd (fun i hi => hd ⟨i, Finset.mem_range.mp hi⟩)
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  have hstep0 : a 0 < a 1 := ha (Set.mem_Iio.mpr (by decide)) (Set.mem_Iio.mpr (by decide)) (by decide)
  have hstep1 : a 1 < a 2 := ha (Set.mem_Iio.mpr (by decide)) (Set.mem_Iio.mpr (by decide)) (by decide)
  have hstep2 : a 2 < a 3 := ha (Set.mem_Iio.mpr (by decide)) (Set.mem_Iio.mpr (by decide)) (by decide)
  have hstep3 : a 3 < a 4 := ha (Set.mem_Iio.mpr (by decide)) (Set.mem_Iio.mpr (by decide)) (by decide)
  have hstep4 : a 4 < a 5 := ha (Set.mem_Iio.mpr (by decide)) (Set.mem_Iio.mpr (by decide)) (by decide)
  have hstep5 : a 5 < a 6 := ha (Set.mem_Iio.mpr (by decide)) (Set.mem_Iio.mpr (by decide)) (by decide)
  have hstep6 : a 6 < a 7 := ha (Set.mem_Iio.mpr (by decide)) (Set.mem_Iio.mpr (by decide)) (by decide)
  have hstep7 : a 7 < a 8 := ha (Set.mem_Iio.mpr (by decide)) (Set.mem_Iio.mpr (by decide)) (by decide)
  by_cases hb0 : a 3 + a 8 = a 4 + a 7
  · by_cases hb1 : a 4 + a 8 = a 5 + a 7
    · by_cases hb2 : a 5 + a 8 = a 6 + a 7
      · by_cases hb3 : a 0 + a 4 = a 1 + a 2
        · by_cases hb4 : a 1 + a 6 = a 2 + a 4
          · by_cases hb5 : a 1 + a 8 = a 2 + a 6
            · exact oma_freiman_size9_h2_case_01 a A hcommon hzero hbig hstep2 h9 hb0 hb1 hb2 hb3 hb4 hb5
            · by_cases hb6 : a 1 + a 8 = a 4 + a 6
              · exact oma_freiman_size9_h2_case_02 a A hcommon hzero hbig hstep2 h9 hb0 hb1 hb2 hb3 hb4 hb6
              · exact oma_freiman_size9_h2_case_03 a A ha hm hzero hstep0 hstep6 h4 h5 h8 h9 hb0 hb1 hb2 hb3 hb4 hb5 hb6
          · by_cases hb7 : a 1 + a 6 = a 2 + a 3
            · by_cases hb8 : a 2 + a 8 = a 4 + a 6
              · exact oma_freiman_size9_h2_case_04 a A hcommon hzero hbig hstep2 h9 hb0 hb1 hb2 hb3 hb7 hb8
              · exact oma_freiman_size9_h2_case_05 a A ha hm hzero hstep0 hstep6 h4 h5 h9 hb0 hb1 hb2 hb3 hb4 hb7 hb8
            · by_cases hb9 : a 2 + a 8 = a 4 + a 6
              · by_cases hb10 : a 1 + a 8 = a 2 + a 4
                · exact oma_freiman_size9_h2_case_06 a A hcommon hzero hbig hstep2 h9 hb0 hb1 hb2 hb3 hb9 hb10
                · exact oma_freiman_size9_h2_case_07 a A ha hm hzero hstep0 hstep1 hstep2 h6 h8 h9 hb0 hb1 hb2 hb3 hb4 hb7 hb9 hb10
              · exact oma_freiman_size9_h2_case_08 a A ha hm hzero hstep0 hstep1 hstep6 h4 h5 h7 h8 h9 hb0 hb1 hb2 hb3 hb4 hb7 hb9
        · by_cases hb11 : a 1 + a 6 = a 2 + a 4
          · by_cases hb12 : a 0 + a 5 = a 1 + a 2
            · by_cases hb13 : a 2 + a 7 = a 3 + a 6
              · exact oma_freiman_size9_h2_case_09 a A hcommon hzero hbig hstep2 h9 hb0 hb1 hb2 hb11 hb12 hb13
              · by_cases hb14 : a 2 + a 7 = a 4 + a 6
                · exact oma_freiman_size9_h2_case_10 a A hcommon hzero hbig hstep2 h9 hb0 hb1 hb2 hb11 hb12 hb14
                · exact oma_freiman_size9_h2_case_11 a A ha hm hzero hstep0 hstep6 h3 h4 h5 h8 h9 hb0 hb1 hb2 hb11 hb12 hb13 hb14
            · by_cases hb15 : a 0 + a 6 = a 1 + a 2
              · by_cases hb16 : a 1 + a 8 = a 2 + a 6
                · exact oma_freiman_size9_h2_case_12 a A hcommon hzero hbig hstep2 h9 hb0 hb1 hb2 hb11 hb15 hb16
                · exact oma_freiman_size9_h2_case_13 a A ha hm hzero hstep0 hstep6 h2 h3 h5 h8 h9 hb0 hb1 hb2 hb11 hb15 hb16
              · exact oma_freiman_size9_h2_case_14 a A ha hm hzero hstep0 hstep1 h1 h2 h3 h5 h9 hb0 hb1 hb2 hb3 hb11 hb12 hb15
          · by_cases hb17 : a 2 + a 8 = a 4 + a 6
            · by_cases hb18 : a 1 + a 7 = a 2 + a 4
              · by_cases hb19 : a 0 + a 5 = a 1 + a 2
                · exact oma_freiman_size9_h2_case_15 a A hcommon hzero hbig hstep2 h9 hb0 hb1 hb2 hb17 hb18 hb19
                · exact oma_freiman_size9_h2_case_16 a A ha hm hzero hstep1 hstep6 h1 h2 h3 h8 h9 hb0 hb1 hb2 hb3 hb17 hb18 hb19
              · exact oma_freiman_size9_h2_case_17 a A ha hm hzero h1 h2 h8 h9 hb0 hb1 hb2 hb3 hb11 hb17 hb18
            · exact oma_freiman_size9_h2_case_18 a A ha hm hzero hstep6 h1 h2 h8 h9 hb0 hb1 hb2 hb3 hb11 hb17
      · exact oma_freiman_size9_h2_case_19 a A ha hm hzero hstep3 hstep5 hstep6 h1 h7 h9 hb0 hb1 hb2
    · by_cases hb20 : a 2 + a 8 = a 4 + a 6
      · by_cases hb21 : a 2 + a 8 = a 3 + a 7
        · by_cases hb22 : a 4 + a 8 = a 5 + a 6
          · by_cases hb23 : a 1 + a 5 = a 2 + a 4
            · exact oma_freiman_size9_h2_case_20 a A ha hm hzero hstep0 hstep1 h1 h2 h3 h7 h8 h9 hb0 hb1 hb20 hb21 hb22 hb23
            · exact oma_freiman_size9_h2_case_21 a A ha hm hzero hstep2 h1 h2 h3 h8 h9 hb0 hb1 hb20 hb21 hb22 hb23
          · exact oma_freiman_size9_h2_case_22 a A ha hm hzero hstep2 hstep4 hstep6 h1 h7 h9 hb0 hb1 hb20 hb21 hb22
        · by_cases hb24 : a 4 + a 8 = a 6 + a 7
          · by_cases hb25 : a 3 + a 8 = a 5 + a 6
            · by_cases hb26 : a 1 + a 7 = a 2 + a 6
              · by_cases hb27 : a 0 + a 4 = a 1 + a 2
                · exact oma_freiman_size9_h2_case_23 a A hcommon hzero hbig hstep2 h9 hb0 hb20 hb24 hb25 hb26 hb27
                · exact oma_freiman_size9_h2_case_24 a A ha hm hzero hstep1 h1 h2 h5 h7 h8 h9 hb0 hb1 hb20 hb24 hb25 hb26 hb27
              · exact oma_freiman_size9_h2_case_25 a A ha hm hzero hstep2 h1 h8 h9 hb0 hb1 hb20 hb21 hb24 hb25 hb26
            · exact oma_freiman_size9_h2_case_26 a A ha hm hzero hstep2 hstep3 hstep4 hstep5 hstep6 h1 h9 hb0 hb1 hb20 hb21 hb24 hb25
          · exact oma_freiman_size9_h2_case_27 a A ha hm hzero hstep2 hstep4 hstep5 h1 h7 h9 hb0 hb1 hb21 hb24
      · by_cases hb28 : a 2 + a 5 = a 3 + a 4
        · exact oma_freiman_size9_h2_case_28 a A ha hm hzero hstep3 hstep4 hstep5 hstep6 h1 h7 h9 hb0 hb1 hb20 hb28
        · exact oma_freiman_size9_h2_case_29 a A ha hm hzero hstep2 hstep3 hstep4 hstep5 hstep6 h1 h7 h9 hb0 hb1 hb20 hb28
  · by_cases hb29 : a 2 + a 7 = a 3 + a 6
    · by_cases hb30 : a 0 + a 4 = a 1 + a 2
      · by_cases hb31 : a 2 + a 8 = a 3 + a 7
        · by_cases hb32 : a 3 + a 8 = a 4 + a 6
          · exact oma_freiman_size9_h2_case_30 a A ha hm hzero hstep1 hstep2 hstep4 hstep5 hstep6 h2 h4 h6 h7 h8 h9 hb0 hb29 hb30 hb31 hb32
          · exact oma_freiman_size9_h2_case_31 a A ha hm hzero hstep1 hstep2 hstep3 hstep4 hstep6 h2 h4 h5 h8 h9 hb0 hb29 hb30 hb31 hb32
        · by_cases hb33 : a 2 + a 5 = a 3 + a 4
          · by_cases hb34 : a 2 + a 8 = a 5 + a 7
            · by_cases hb35 : a 3 + a 7 = a 4 + a 6
              · by_cases hb36 : a 1 + a 6 = a 2 + a 4
                · exact oma_freiman_size9_h2_case_32 a A hcommon hzero hbig hstep2 h9 hb29 hb30 hb33 hb34 hb35 hb36
                · exact oma_freiman_size9_h2_case_33 a A ha hm hzero hstep1 hstep2 hstep3 h4 h7 h8 h9 hb0 hb29 hb30 hb31 hb33 hb34 hb35 hb36
              · exact oma_freiman_size9_h2_case_34 a A ha hm hzero hstep1 hstep2 hstep3 hstep6 h3 h7 hb0 hb29 hb30 hb31 hb33 hb34 hb35
            · exact oma_freiman_size9_h2_case_35 a A ha hm hzero hstep1 hstep2 hstep3 h3 h6 h7 hb0 hb30 hb31 hb33 hb34
          · exact oma_freiman_size9_h2_case_36 a A ha hm hzero hstep1 hstep2 hstep3 hstep4 h2 h7 h9 hb29 hb30 hb31 hb33
      · by_cases hb37 : a 0 + a 4 = a 2 + a 3
        · by_cases hb38 : a 1 + a 6 = a 2 + a 5
          · exact oma_freiman_size9_h2_case_37 a A ha hm hzero hstep0 hstep1 hstep2 hstep4 h1 h2 h3 h5 h8 h9 hb29 hb30 hb37 hb38
          · exact oma_freiman_size9_h2_case_38 a A ha hm hzero hstep1 hstep2 hstep4 h1 h2 h3 hb0 hb30 hb37 hb38
        · by_cases hb39 : a 2 + a 5 = a 3 + a 4
          · by_cases hb40 : a 1 + a 5 = a 2 + a 3
            · by_cases hb41 : a 0 + a 5 = a 1 + a 2
              · by_cases hb42 : a 0 + a 7 = a 1 + a 4
                · exact oma_freiman_size9_h2_case_39 a A ha hm hzero hstep2 hstep3 hstep4 h4 h5 h6 h7 h8 h9 hb0 hb29 hb40 hb41 hb42
                · exact oma_freiman_size9_h2_case_40 a A ha hm hzero hstep0 hstep2 hstep3 hstep4 h3 h4 h5 h9 hb0 hb29 hb39 hb40 hb41 hb42
              · exact oma_freiman_size9_h2_case_41 a A ha hm hzero hstep0 hstep3 h1 h2 h3 hb0 hb30 hb39 hb40 hb41
            · by_cases hb43 : a 1 + a 5 = a 2 + a 4
              · exact oma_freiman_size9_h2_case_42 a A ha hm hzero hstep1 hstep3 hstep5 hstep6 h1 h2 h7 h8 h9 hb29 hb30 hb37 hb39 hb40 hb43
              · exact oma_freiman_size9_h2_case_43 a A ha hm hzero h1 h2 h7 hb0 hb30 hb37 hb40 hb43
          · exact oma_freiman_size9_h2_case_44 a A ha hm hzero hstep3 hstep4 h1 h2 h7 h9 hb29 hb30 hb37 hb39
    · by_cases hb44 : a 2 + a 5 = a 3 + a 4
      · by_cases hb45 : a 0 + a 4 = a 1 + a 2
        · by_cases hb46 : a 4 + a 8 = a 5 + a 7
          · exact oma_freiman_size9_h2_case_45 a A ha hm hzero hstep1 hstep2 hstep3 hstep6 h3 h5 h8 h9 hb0 hb29 hb44 hb45 hb46
          · exact oma_freiman_size9_h2_case_46 a A ha hm hzero hstep1 hstep2 hstep3 h3 h6 h7 hb0 hb29 hb44 hb45 hb46
        · by_cases hb47 : a 1 + a 5 = a 2 + a 4
          · exact oma_freiman_size9_h2_case_47 a A ha hm hzero hstep1 hstep3 h1 h2 h7 h8 h9 hb29 hb44 hb45 hb47
          · exact oma_freiman_size9_h2_case_48 a A ha hm hzero h1 h2 hb0 hb29 hb45 hb47
      · exact oma_freiman_size9_h2_case_49 a A ha hm hzero hstep4 hstep6 h1 h7 h9 hb0 hb29 hb44
