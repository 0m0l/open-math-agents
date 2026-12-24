import OMAReductions.R_arxiv_2608_04760_R2_H2_R2_H4_R1
import Mathlib.Tactic.ClearExcept

/-!
Ten size-nine configurations are separated by equalities of pair sums. In the
non-proportional cases, twenty pairs certify the lower bound. In the
proportional cases, the common adjacent gap divides all nine entries
and the diameter is too small after normalization.

Source: https://arxiv.org/abs/2608.04760
-/
-- Credit: @gabrielmontufar

open OMA.S_arxiv_2608_04760

private theorem oma_freiman_size9_complement_sum_mem {A : Finset ℕ} {x y : ℕ}
    (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y) :
    x + y ∈ restrictedSumset A := by
  have hp : (x, y) ∈ A.product A := Finset.mem_product.mpr ⟨hx, hy⟩
  unfold restrictedSumset
  simp only [Finset.mem_image, Finset.mem_filter]
  exact ⟨(x, y), ⟨hp, hxy⟩, rfl⟩

-- Monotonicity handles comparable pairs. The supplied inequalities handle crossing pairs.
set_option maxHeartbeats 240000 in
private theorem oma_freiman_size9_complement_twenty_sums {a : ℕ → ℕ} {A : Finset ℕ}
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
      oma_freiman_size9_complement_sum_mem (hm p.1 (le9 p hp).1) (hm p.2 (le9 p hp).2)
        (ha (Set.mem_Iio.mpr (le9 p hp).1) (Set.mem_Iio.mpr (le9 p hp).2) (good p hp).1).ne
    exact hpz ▸ ha_mem
  simpa only [hcards] using Finset.card_le_card hsub

/-- A common scale for the nine entries would contradict the two
normalization conditions if it bounds the diameter by fifteen times itself. -/
private theorem oma_freiman_size9_complement_impossible_scale {a : ℕ → ℕ} {d : ℕ}
    (hcommon : ∀ d : ℕ, (∀ i : Fin 9, d ∣ a i.val) → d ∣ (1 : ℕ)) (hbig : 16 ≤ a 8)
    (hdiv : ∀ i : Fin 9, d ∣ a i.val) (hspan : a 8 ≤ 15 * d) : False := by
  have hd1 : d ≤ 1 := Nat.le_of_dvd Nat.one_pos (hcommon d hdiv)
  omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase01 (a : ℕ → ℕ) (A : Finset ℕ) (hcommon : ∀ d : ℕ, (∀ i : Fin 9, d ∣ a i.val) → d ∣ (1 : ℕ))
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep1 : a 1 < a 2)
    (h5 : a 1 + a 5 = a 6)
    (hb0 : a 0 + a 4 = a 1 + a 2)
    (hb1 : a 2 + a 7 = a 3 + a 6)
    (hb2 : a 3 + a 7 = a 4 + a 6)
    (hb3 : a 4 + a 7 = a 5 + a 6)
    (hb4 : a 4 + a 8 = a 5 + a 7)
    (hb5 : a 0 + a 6 = a 2 + a 4) :
    20 ≤ (restrictedSumset A).card := by
  exfalso
  apply oma_freiman_size9_complement_impossible_scale (d := a 2 - a 1) hcommon hbig
  · intro i
    fin_cases i
    · refine ⟨0, ?_⟩
      change a 0 = (a 2 - a 1) * 0
      clear * - a hzero hstep1
      omega
    · refine ⟨2, ?_⟩
      change a 1 = (a 2 - a 1) * 2
      clear hbig hb4
      omega
    · refine ⟨3, ?_⟩
      change a 2 = (a 2 - a 1) * 3
      clear hbig hb4
      omega
    · refine ⟨4, ?_⟩
      change a 3 = (a 2 - a 1) * 4
      clear hbig hb4
      omega
    · refine ⟨5, ?_⟩
      change a 4 = (a 2 - a 1) * 5
      clear hbig hb4
      omega
    · refine ⟨6, ?_⟩
      change a 5 = (a 2 - a 1) * 6
      clear hbig hb4
      omega
    · refine ⟨8, ?_⟩
      change a 6 = (a 2 - a 1) * 8
      clear hbig hb4
      omega
    · refine ⟨9, ?_⟩
      change a 7 = (a 2 - a 1) * 9
      clear hbig hb4
      omega
    · refine ⟨10, ?_⟩
      change a 8 = (a 2 - a 1) * 10
      clear hbig
      omega
  · change a 8 ≤ 15 * (a 2 - a 1)
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase02 (a : ℕ → ℕ) (A : Finset ℕ) (hcommon : ∀ d : ℕ, (∀ i : Fin 9, d ∣ a i.val) → d ∣ (1 : ℕ))
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep2 : a 2 < a 3)
    (h5 : a 1 + a 5 = a 6)
    (hb0 : a 0 + a 4 = a 1 + a 2)
    (hb1 : a 2 + a 7 = a 3 + a 6)
    (hb2 : a 3 + a 7 = a 4 + a 6)
    (hb3 : a 4 + a 7 = a 5 + a 6)
    (hb4 : a 4 + a 8 = a 5 + a 7)
    (hb6 : a 0 + a 7 = a 2 + a 4) :
    20 ≤ (restrictedSumset A).card := by
  exfalso
  apply oma_freiman_size9_complement_impossible_scale (d := a 3 - a 2) hcommon hbig
  · intro i
    fin_cases i
    · refine ⟨0, ?_⟩
      change a 0 = (a 3 - a 2) * 0
      clear * - a hzero hstep2
      omega
    · refine ⟨2, ?_⟩
      change a 1 = (a 3 - a 2) * 2
      clear hbig h5 hb3 hb4 hb6
      omega
    · refine ⟨4, ?_⟩
      change a 2 = (a 3 - a 2) * 4
      clear hbig hb4
      omega
    · refine ⟨5, ?_⟩
      change a 3 = (a 3 - a 2) * 5
      clear hbig hb4
      omega
    · refine ⟨6, ?_⟩
      change a 4 = (a 3 - a 2) * 6
      clear hbig hb4
      omega
    · refine ⟨7, ?_⟩
      change a 5 = (a 3 - a 2) * 7
      clear hbig hb4
      omega
    · refine ⟨9, ?_⟩
      change a 6 = (a 3 - a 2) * 9
      clear hbig hb4
      omega
    · refine ⟨10, ?_⟩
      change a 7 = (a 3 - a 2) * 10
      clear hbig hb4
      omega
    · refine ⟨11, ?_⟩
      change a 8 = (a 3 - a 2) * 11
      clear hbig
      omega
  · change a 8 ≤ 15 * (a 3 - a 2)
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase03 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep0 : a 0 < a 1)
    (hstep1 : a 1 < a 2)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (hstep5 : a 5 < a 6)
    (h3 : a 1 + a 4 ≠ a 5)
    (h5 : a 1 + a 5 = a 6)
    (hb0 : a 0 + a 4 = a 1 + a 2)
    (hb1 : a 2 + a 7 = a 3 + a 6)
    (hb2 : a 3 + a 7 = a 4 + a 6)
    (hb3 : a 4 + a 7 = a 5 + a 6)
    (hb4 : a 4 + a 8 = a 5 + a 7)
    (hb5 : a 0 + a 6 ≠ a 2 + a 4)
    (hb6 : a 0 + a 7 ≠ a 2 + a 4) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (1, 4), (2, 4), (2, 5), (2,
    6), (2, 7), (2, 8), (3, 5), (3, 8), (4, 8), (5, 8), (6, 7), (6, 8), (7, 8)]
    [((0, 5), (1, 4)), ((0, 5), (2, 4)), ((0, 6), (1, 4)), ((0, 6), (2, 4)), ((0, 6), (2,
    5)), ((0, 6), (3, 5)), ((0, 7), (1, 4)), ((0, 7), (2, 4)), ((0, 7), (2, 5)), ((0, 7),
    (2, 6)), ((0, 7), (3, 5)), ((2, 6), (3, 5)), ((2, 7), (3, 5)), ((2, 8), (3, 5)), ((2,
    8), (6, 7)), ((3, 8), (6, 7)), ((4, 8), (6, 7)), ((5, 8), (6, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · change a 0 + a 5 ≠ a 2 + a 4
    clear * - a hstep1 hstep3 hb0 hb1 hb3
    omega
  · change a 0 + a 6 ≠ a 1 + a 4
    clear * - a hzero hstep4 h5
    omega
  · exact hb5
  · change a 0 + a 6 ≠ a 2 + a 5
    clear * - a hzero hstep1 h5
    omega
  · change a 0 + a 6 ≠ a 3 + a 5
    clear hstep0 hstep3 hstep4 hstep5 h3 hb5 hb6
    omega
  · change a 0 + a 7 ≠ a 1 + a 4
    clear * - a hstep5 hb0 hb1 hb2 hb3
    omega
  · exact hb6
  · change a 0 + a 7 ≠ a 2 + a 5
    clear * - a hb3 hb5
    omega
  · change a 0 + a 7 ≠ a 2 + a 6
    clear * - a hstep1 hstep3 hb0 hb1
    omega
  · change a 0 + a 7 ≠ a 3 + a 5
    clear * - a hzero hstep1 h5 hb1
    omega
  · change a 2 + a 6 ≠ a 3 + a 5
    clear * - a hzero hstep0 h5 hb0 hb1 hb2
    omega
  · change a 2 + a 7 ≠ a 3 + a 5
    clear * - a hstep5 hb1
    omega
  · change a 2 + a 8 ≠ a 3 + a 5
    clear * - a hstep0 hstep5 hb0 hb1 hb2 hb3 hb4
    omega
  · change a 2 + a 8 ≠ a 6 + a 7
    clear * - a hstep0 hstep5 hb0 hb4
    omega
  · change a 3 + a 8 ≠ a 6 + a 7
    clear * - a hstep0 hstep5 hb0 hb1 hb2 hb4
    omega
  · change a 4 + a 8 ≠ a 6 + a 7
    clear * - a hstep5 hb4
    omega
  · change a 5 + a 8 ≠ a 6 + a 7
    clear * - a hzero hstep0 h5 hb0 hb1 hb2 hb3 hb4
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase04 (a : ℕ → ℕ) (A : Finset ℕ) (hcommon : ∀ d : ℕ, (∀ i : Fin 9, d ∣ a i.val) → d ∣ (1 : ℕ))
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep1 : a 1 < a 2)
    (h5 : a 1 + a 5 = a 6)
    (hb0 : a 0 + a 4 = a 1 + a 2)
    (hb1 : a 2 + a 7 = a 3 + a 6)
    (hb2 : a 3 + a 7 = a 4 + a 6)
    (hb3 : a 4 + a 7 = a 5 + a 6)
    (hb7 : a 0 + a 6 = a 2 + a 4)
    (hb8 : a 2 + a 8 = a 5 + a 7) :
    20 ≤ (restrictedSumset A).card := by
  exfalso
  apply oma_freiman_size9_complement_impossible_scale (d := a 2 - a 1) hcommon hbig
  · intro i
    fin_cases i
    · refine ⟨0, ?_⟩
      change a 0 = (a 2 - a 1) * 0
      clear * - a hzero hstep1
      omega
    · refine ⟨2, ?_⟩
      change a 1 = (a 2 - a 1) * 2
      clear hbig hb8
      omega
    · refine ⟨3, ?_⟩
      change a 2 = (a 2 - a 1) * 3
      clear hbig hb8
      omega
    · refine ⟨4, ?_⟩
      change a 3 = (a 2 - a 1) * 4
      clear hbig hb8
      omega
    · refine ⟨5, ?_⟩
      change a 4 = (a 2 - a 1) * 5
      clear hbig hb8
      omega
    · refine ⟨6, ?_⟩
      change a 5 = (a 2 - a 1) * 6
      clear hbig hb8
      omega
    · refine ⟨8, ?_⟩
      change a 6 = (a 2 - a 1) * 8
      clear hbig hb8
      omega
    · refine ⟨9, ?_⟩
      change a 7 = (a 2 - a 1) * 9
      clear hbig hb8
      omega
    · refine ⟨12, ?_⟩
      change a 8 = (a 2 - a 1) * 12
      clear hbig
      omega
  · change a 8 ≤ 15 * (a 2 - a 1)
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase05 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep6 : a 6 < a 7)
    (h3 : a 1 + a 4 ≠ a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (h5 : a 1 + a 5 = a 6)
    (h6 : a 1 + a 7 ≠ a 8)
    (hb0 : a 0 + a 4 = a 1 + a 2)
    (hb1 : a 2 + a 7 = a 3 + a 6)
    (hb2 : a 3 + a 7 = a 4 + a 6)
    (hb3 : a 4 + a 7 = a 5 + a 6)
    (hb4 : a 4 + a 8 ≠ a 5 + a 7)
    (hb7 : a 0 + a 6 = a 2 + a 4)
    (hb8 : a 2 + a 8 ≠ a 5 + a 7) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (1, 4), (1, 6), (1, 7), (1,
    8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 7), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 5), (1, 4)), ((0, 6), (1, 4)), ((0, 7), (1, 4)), ((0, 7), (1, 6)), ((1, 8), (2,
    7)), ((1, 8), (3, 7)), ((1, 8), (4, 7)), ((2, 8), (3, 7)), ((2, 8), (4, 7)), ((3, 8),
    (4, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · change a 0 + a 6 ≠ a 1 + a 4
    clear * - a hstep1 hb7
    omega
  · change a 0 + a 7 ≠ a 1 + a 4
    clear * - a hstep1 hstep6 hb7
    omega
  · change a 0 + a 7 ≠ a 1 + a 6
    clear * - a hzero h4
    omega
  · change a 1 + a 8 ≠ a 2 + a 7
    clear * - a hzero h5 hb4 hb7
    omega
  · change a 1 + a 8 ≠ a 3 + a 7
    clear * - a h5 h6 hb0 hb2 hb3 hb7
    omega
  · change a 1 + a 8 ≠ a 4 + a 7
    clear * - a hzero h5 hb7 hb8
    omega
  · change a 2 + a 8 ≠ a 3 + a 7
    clear * - a hb1 hb3 hb4
    omega
  · change a 2 + a 8 ≠ a 4 + a 7
    clear * - a hzero h6 hb0
    omega
  · change a 3 + a 8 ≠ a 4 + a 7
    clear * - a hb2 hb3 hb4
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase06 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (hstep5 : a 5 < a 6)
    (hstep7 : a 7 < a 8)
    (h3 : a 1 + a 4 ≠ a 5)
    (h5 : a 1 + a 5 = a 6)
    (h6 : a 1 + a 7 ≠ a 8)
    (hb0 : a 0 + a 4 = a 1 + a 2)
    (hb1 : a 2 + a 7 = a 3 + a 6)
    (hb2 : a 3 + a 7 = a 4 + a 6)
    (hb3 : a 4 + a 7 = a 5 + a 6)
    (hb4 : a 4 + a 8 ≠ a 5 + a 7)
    (hb7 : a 0 + a 6 ≠ a 2 + a 4) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 4), (2, 4), (2, 5), (2, 6), (2,
    7), (2, 8), (3, 5), (3, 7), (3, 8), (4, 7), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 5), (1, 4)), ((0, 5), (2, 4)), ((0, 6), (1, 4)), ((0, 6), (2, 4)), ((0, 6), (2,
    5)), ((0, 6), (3, 5)), ((2, 6), (3, 5)), ((2, 7), (3, 5)), ((2, 8), (3, 5)), ((2, 8),
    (3, 7)), ((2, 8), (4, 7)), ((3, 8), (4, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · change a 0 + a 5 ≠ a 2 + a 4
    clear * - a hstep1 hstep3 hb0 hb1 hb3
    omega
  · change a 0 + a 6 ≠ a 1 + a 4
    clear * - a hzero hstep4 h5
    omega
  · exact hb7
  · change a 0 + a 6 ≠ a 2 + a 5
    clear * - a hzero hstep1 h5
    omega
  · change a 0 + a 6 ≠ a 3 + a 5
    clear * - a hzero hstep1 hstep2 h5
    omega
  · change a 2 + a 6 ≠ a 3 + a 5
    clear * - a hzero hstep3 h5 hb0
    omega
  · change a 2 + a 7 ≠ a 3 + a 5
    clear * - a hstep5 hb1
    omega
  · change a 2 + a 8 ≠ a 3 + a 5
    clear * - a hstep5 hstep7 hb1
    omega
  · change a 2 + a 8 ≠ a 3 + a 7
    clear * - a hb1 hb3 hb4
    omega
  · change a 2 + a 8 ≠ a 4 + a 7
    clear * - a hzero h6 hb0
    omega
  · change a 3 + a 8 ≠ a 4 + a 7
    clear * - a hb2 hb3 hb4
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase07 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (hstep5 : a 5 < a 6)
    (h2 : a 1 + a 3 ≠ a 4)
    (h5 : a 1 + a 5 = a 6)
    (h6 : a 1 + a 7 ≠ a 8)
    (hb0 : a 0 + a 4 = a 1 + a 2)
    (hb1 : a 2 + a 7 = a 3 + a 6)
    (hb2 : a 3 + a 7 = a 4 + a 6)
    (hb3 : a 4 + a 7 ≠ a 5 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (1, 3), (1, 4), (2, 4), (2, 5), (2, 6), (2, 7), (3,
    4), (3, 5), (3, 7), (4, 7), (5, 6), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((2, 5), (3, 4)), ((2, 6), (3, 4)), ((2, 6), (3, 5)), ((2, 7), (3,
    4)), ((2, 7), (3, 5)), ((2, 7), (5, 6)), ((3, 7), (5, 6)), ((4, 7), (5, 6)), ((5, 8),
    (6, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · change a 2 + a 5 ≠ a 3 + a 4
    clear * - a hb1 hb3
    omega
  · change a 2 + a 6 ≠ a 3 + a 4
    clear hstep3 h2 h6 hb3
    omega
  · change a 2 + a 6 ≠ a 3 + a 5
    clear * - a hzero hstep3 h5 hb0
    omega
  · change a 2 + a 7 ≠ a 3 + a 4
    clear * - a hstep4 hstep5 hb1
    omega
  · change a 2 + a 7 ≠ a 3 + a 5
    clear * - a hstep5 hb1
    omega
  · change a 2 + a 7 ≠ a 5 + a 6
    clear * - a hstep3 hstep4 hb1
    omega
  · change a 3 + a 7 ≠ a 5 + a 6
    clear * - a hstep4 hb2
    omega
  · exact hb3
  · change a 5 + a 8 ≠ a 6 + a 7
    clear * - a h5 h6
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase08 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep6 : a 6 < a 7)
    (h3 : a 1 + a 4 ≠ a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (h5 : a 1 + a 5 = a 6)
    (h6 : a 1 + a 7 ≠ a 8)
    (hb0 : a 0 + a 4 = a 1 + a 2)
    (hb1 : a 2 + a 7 = a 3 + a 6)
    (hb2 : a 3 + a 7 ≠ a 4 + a 6)
    (hb9 : a 0 + a 6 = a 2 + a 4)
    (hb10 : a 0 + a 5 = a 1 + a 3) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (1, 4), (1, 6), (1, 7), (2,
    3), (2, 7), (3, 5), (3, 7), (4, 6), (4, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    [((0, 4), (2, 3)), ((0, 5), (1, 4)), ((0, 5), (2, 3)), ((0, 6), (1, 4)), ((0, 6), (2,
    3)), ((0, 6), (3, 5)), ((0, 7), (1, 4)), ((0, 7), (1, 6)), ((0, 7), (2, 3)), ((0, 7),
    (3, 5)), ((0, 7), (4, 6)), ((1, 4), (2, 3)), ((1, 6), (2, 3)), ((1, 6), (3, 5)), ((1,
    7), (2, 3)), ((1, 7), (3, 5)), ((1, 7), (4, 6)), ((2, 7), (3, 5)), ((2, 7), (4, 6)),
    ((3, 7), (4, 6)), ((5, 8), (6, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 2 + a 3
    clear * - a hstep1 hstep2 hb0
    omega
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · change a 0 + a 5 ≠ a 2 + a 3
    clear * - a hstep1 hb10
    omega
  · change a 0 + a 6 ≠ a 1 + a 4
    clear * - a hstep1 hb9
    omega
  · change a 0 + a 6 ≠ a 2 + a 3
    clear * - a hstep3 hb9
    omega
  · change a 0 + a 6 ≠ a 3 + a 5
    clear * - a hstep2 hb0 hb9 hb10
    omega
  · change a 0 + a 7 ≠ a 1 + a 4
    clear * - a hstep1 hstep6 hb9
    omega
  · change a 0 + a 7 ≠ a 1 + a 6
    clear * - a hzero h4
    omega
  · change a 0 + a 7 ≠ a 2 + a 3
    clear * - a hstep3 hstep6 hb9
    omega
  · change a 0 + a 7 ≠ a 3 + a 5
    clear * - a hstep2 hb0 hb1 hb9 hb10
    omega
  · change a 0 + a 7 ≠ a 4 + a 6
    clear * - a hstep1 hstep2 hstep3 hb0 hb1
    omega
  · change a 1 + a 4 ≠ a 2 + a 3
    clear * - a hzero h5 hb0 hb1 hb2 hb9 hb10
    omega
  · change a 1 + a 6 ≠ a 2 + a 3
    clear * - a hstep2 hstep3 hb0 hb9
    omega
  · change a 1 + a 6 ≠ a 3 + a 5
    clear * - a hb1 hb2 hb9 hb10
    omega
  · change a 1 + a 7 ≠ a 2 + a 3
    clear * - a hstep2 hstep3 hstep6 hb0 hb9
    omega
  · change a 1 + a 7 ≠ a 3 + a 5
    clear * - a hstep3 hb1 hb9 hb10
    omega
  · change a 1 + a 7 ≠ a 4 + a 6
    clear * - a hstep1 hstep3 hb1
    omega
  · change a 2 + a 7 ≠ a 3 + a 5
    clear * - a hstep1 hstep3 hb1 hb9 hb10
    omega
  · change a 2 + a 7 ≠ a 4 + a 6
    clear * - a hstep3 hb1
    omega
  · exact hb2
  · change a 5 + a 8 ≠ a 6 + a 7
    clear * - a h5 h6
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase09 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (hstep6 : a 6 < a 7)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (h5 : a 1 + a 5 = a 6)
    (h6 : a 1 + a 7 ≠ a 8)
    (hb0 : a 0 + a 4 = a 1 + a 2)
    (hb1 : a 2 + a 7 = a 3 + a 6)
    (hb9 : a 0 + a 6 = a 2 + a 4)
    (hb10 : a 0 + a 5 ≠ a 1 + a 3) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (1, 3), (1, 4), (1, 6), (2,
    5), (2, 6), (2, 7), (4, 6), (4, 7), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 5), (1, 3)), ((0, 5), (1, 4)), ((0, 6), (1, 3)), ((0, 6), (1,
    4)), ((0, 6), (2, 5)), ((0, 7), (1, 3)), ((0, 7), (1, 4)), ((0, 7), (1, 6)), ((0, 7),
    (2, 5)), ((0, 7), (2, 6)), ((0, 7), (4, 6)), ((1, 6), (2, 5)), ((2, 7), (4, 6)), ((5,
    8), (6, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · exact hb10
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · change a 0 + a 6 ≠ a 1 + a 3
    clear * - a hstep1 hstep3 hb9
    omega
  · change a 0 + a 6 ≠ a 1 + a 4
    clear * - a hstep1 hb9
    omega
  · change a 0 + a 6 ≠ a 2 + a 5
    clear * - a hstep4 hb9
    omega
  · change a 0 + a 7 ≠ a 1 + a 3
    clear * - a hstep1 hstep3 hstep6 hb9
    omega
  · change a 0 + a 7 ≠ a 1 + a 4
    clear * - a hstep1 hstep6 hb9
    omega
  · change a 0 + a 7 ≠ a 1 + a 6
    clear * - a hzero h4
    omega
  · change a 0 + a 7 ≠ a 2 + a 5
    clear * - a hb0 hb1 hb9 hb10
    omega
  · change a 0 + a 7 ≠ a 2 + a 6
    clear * - a hstep1 hstep3 hb0 hb1
    omega
  · change a 0 + a 7 ≠ a 4 + a 6
    clear * - a hstep1 hstep2 hstep3 hb0 hb1
    omega
  · change a 1 + a 6 ≠ a 2 + a 5
    clear * - a hzero h3 hb9
    omega
  · change a 2 + a 7 ≠ a 4 + a 6
    clear * - a hstep3 hb1
    omega
  · change a 5 + a 8 ≠ a 6 + a 7
    clear * - a h5 h6
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase10 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (hstep5 : a 5 < a 6)
    (h2 : a 1 + a 3 ≠ a 4)
    (h5 : a 1 + a 5 = a 6)
    (h6 : a 1 + a 7 ≠ a 8)
    (hb0 : a 0 + a 4 = a 1 + a 2)
    (hb1 : a 2 + a 7 = a 3 + a 6)
    (hb2 : a 3 + a 7 ≠ a 4 + a 6)
    (hb9 : a 0 + a 6 ≠ a 2 + a 4) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 6), (1, 3), (1, 4), (2, 4), (2, 5), (2, 6), (2,
    7), (3, 5), (3, 7), (4, 6), (4, 7), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 6), (1, 3)), ((0, 6), (1, 4)), ((0, 6), (2, 4)), ((0, 6), (2,
    5)), ((0, 6), (3, 5)), ((2, 6), (3, 5)), ((2, 7), (3, 5)), ((2, 7), (4, 6)), ((3, 7),
    (4, 6)), ((5, 8), (6, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · change a 0 + a 6 ≠ a 1 + a 3
    clear * - a hzero hstep3 hstep4 h5
    omega
  · change a 0 + a 6 ≠ a 1 + a 4
    clear * - a hzero hstep4 h5
    omega
  · exact hb9
  · change a 0 + a 6 ≠ a 2 + a 5
    clear * - a hzero hstep1 h5
    omega
  · change a 0 + a 6 ≠ a 3 + a 5
    clear * - a hzero hstep1 hstep2 h5
    omega
  · change a 2 + a 6 ≠ a 3 + a 5
    clear * - a hzero hstep3 h5 hb0
    omega
  · change a 2 + a 7 ≠ a 3 + a 5
    clear * - a hstep5 hb1
    omega
  · change a 2 + a 7 ≠ a 4 + a 6
    clear * - a hstep3 hb1
    omega
  · exact hb2
  · change a 5 + a 8 ≠ a 6 + a 7
    clear * - a h5 h6
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase11 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (h5 : a 1 + a 5 = a 6)
    (h6 : a 1 + a 7 ≠ a 8)
    (hb0 : a 0 + a 4 = a 1 + a 2)
    (hb1 : a 2 + a 7 ≠ a 3 + a 6)
    (hb11 : a 0 + a 6 = a 2 + a 4)
    (hb12 : a 0 + a 5 = a 1 + a 3)
    (hb13 : a 1 + a 4 = a 2 + a 3) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 4), (1, 6), (2, 5), (2, 6), (2,
    7), (3, 6), (3, 7), (4, 6), (4, 7), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    [((0, 5), (1, 4)), ((0, 6), (1, 4)), ((0, 6), (2, 5)), ((1, 6), (2, 5)), ((2, 7), (3,
    6)), ((2, 7), (4, 6)), ((3, 7), (4, 6)), ((5, 8), (6, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · change a 0 + a 6 ≠ a 1 + a 4
    clear * - a hstep3 hb11 hb13
    omega
  · change a 0 + a 6 ≠ a 2 + a 5
    clear * - a hstep2 hb0 hb11 hb12
    omega
  · change a 1 + a 6 ≠ a 2 + a 5
    clear * - a hstep3 hb11 hb12
    omega
  · exact hb1
  · change a 2 + a 7 ≠ a 4 + a 6
    clear * - a hzero h4 hb0
    omega
  · change a 3 + a 7 ≠ a 4 + a 6
    clear hstep2 hstep3 h3 h4 h6
    omega
  · change a 5 + a 8 ≠ a 6 + a 7
    clear * - a h5 h6
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase12 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep6 : a 6 < a 7)
    (h3 : a 1 + a 4 ≠ a 5)
    (h5 : a 1 + a 5 = a 6)
    (h6 : a 1 + a 7 ≠ a 8)
    (hb0 : a 0 + a 4 = a 1 + a 2)
    (hb1 : a 2 + a 7 ≠ a 3 + a 6)
    (hb11 : a 0 + a 6 = a 2 + a 4)
    (hb12 : a 0 + a 5 = a 1 + a 3)
    (hb13 : a 1 + a 4 ≠ a 2 + a 3) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 4), (1, 6), (2, 3), (2, 5), (2,
    6), (2, 7), (3, 5), (3, 6), (3, 7), (4, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    [((0, 4), (2, 3)), ((0, 5), (1, 4)), ((0, 5), (2, 3)), ((0, 6), (1, 4)), ((0, 6), (2,
    3)), ((0, 6), (2, 5)), ((0, 6), (3, 5)), ((1, 4), (2, 3)), ((1, 6), (2, 3)), ((1, 6),
    (2, 5)), ((1, 6), (3, 5)), ((2, 6), (3, 5)), ((2, 7), (3, 5)), ((2, 7), (3, 6)), ((5,
    8), (6, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 2 + a 3
    clear * - a hstep1 hstep2 hb0
    omega
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · change a 0 + a 5 ≠ a 2 + a 3
    clear * - a hstep1 hb12
    omega
  · change a 0 + a 6 ≠ a 1 + a 4
    clear * - a hstep1 hb11
    omega
  · change a 0 + a 6 ≠ a 2 + a 3
    clear * - a hstep3 hb11
    omega
  · change a 0 + a 6 ≠ a 2 + a 5
    clear * - a hstep2 hb0 hb11 hb12
    omega
  · change a 0 + a 6 ≠ a 3 + a 5
    clear * - a hstep2 hb0 hb11 hb12
    omega
  · exact hb13
  · change a 1 + a 6 ≠ a 2 + a 3
    clear * - a hstep2 hstep3 hb0 hb11
    omega
  · change a 1 + a 6 ≠ a 2 + a 5
    clear * - a hstep3 hb11 hb12
    omega
  · change a 1 + a 6 ≠ a 3 + a 5
    clear * - a hzero h5 hb0 hb13
    omega
  · change a 2 + a 6 ≠ a 3 + a 5
    clear * - a hzero hstep3 h5 hb0
    omega
  · change a 2 + a 7 ≠ a 3 + a 5
    clear * - a hzero hstep3 hstep6 h5 hb0
    omega
  · exact hb1
  · change a 5 + a 8 ≠ a 6 + a 7
    clear * - a h5 h6
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase13 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (hstep5 : a 5 < a 6)
    (hstep6 : a 6 < a 7)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h5 : a 1 + a 5 = a 6)
    (h6 : a 1 + a 7 ≠ a 8)
    (hb0 : a 0 + a 4 = a 1 + a 2)
    (hb11 : a 0 + a 6 = a 2 + a 4)
    (hb12 : a 0 + a 5 ≠ a 1 + a 3) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 6), (2, 5), (2,
    6), (2, 7), (3, 4), (3, 7), (4, 7), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 5), (1, 3)), ((0, 5), (1, 4)), ((0, 5), (3, 4)), ((0, 6), (1,
    3)), ((0, 6), (1, 4)), ((0, 6), (2, 5)), ((0, 6), (3, 4)), ((1, 6), (2, 5)), ((1, 6),
    (3, 4)), ((2, 5), (3, 4)), ((2, 6), (3, 4)), ((2, 7), (3, 4)), ((5, 8), (6, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · exact hb12
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · change a 0 + a 5 ≠ a 3 + a 4
    clear * - a hstep2 hstep5 hb11
    omega
  · change a 0 + a 6 ≠ a 1 + a 3
    clear * - a hstep1 hstep3 hb11
    omega
  · change a 0 + a 6 ≠ a 1 + a 4
    clear * - a hstep1 hb11
    omega
  · change a 0 + a 6 ≠ a 2 + a 5
    clear * - a hstep4 hb11
    omega
  · change a 0 + a 6 ≠ a 3 + a 4
    clear * - a hstep2 hb11
    omega
  · change a 1 + a 6 ≠ a 2 + a 5
    clear * - a hzero h3 hb11
    omega
  · change a 1 + a 6 ≠ a 3 + a 4
    clear * - a hstep3 hb0 hb11
    omega
  · change a 2 + a 5 ≠ a 3 + a 4
    clear * - a hb0 hb12
    omega
  · change a 2 + a 6 ≠ a 3 + a 4
    clear * - a hstep1 hstep3 hb0 hb11
    omega
  · change a 2 + a 7 ≠ a 3 + a 4
    clear * - a hstep1 hstep3 hstep6 hb0 hb11
    omega
  · change a 5 + a 8 ≠ a 6 + a 7
    clear * - a h5 h6
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase14 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (hstep6 : a 6 < a 7)
    (h2 : a 1 + a 3 ≠ a 4)
    (h5 : a 1 + a 5 = a 6)
    (h6 : a 1 + a 7 ≠ a 8)
    (hb0 : a 0 + a 4 = a 1 + a 2)
    (hb1 : a 2 + a 7 ≠ a 3 + a 6)
    (hb11 : a 0 + a 6 ≠ a 2 + a 4) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 6), (1, 3), (1, 4), (2, 4), (2, 5), (2, 6), (2,
    7), (3, 5), (3, 6), (3, 7), (4, 7), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 6), (1, 3)), ((0, 6), (1, 4)), ((0, 6), (2, 4)), ((0, 6), (2,
    5)), ((0, 6), (3, 5)), ((2, 6), (3, 5)), ((2, 7), (3, 5)), ((2, 7), (3, 6)), ((5, 8),
    (6, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · change a 0 + a 6 ≠ a 1 + a 3
    clear * - a hzero hstep3 hstep4 h5
    omega
  · change a 0 + a 6 ≠ a 1 + a 4
    clear * - a hzero hstep4 h5
    omega
  · exact hb11
  · change a 0 + a 6 ≠ a 2 + a 5
    clear * - a hzero hstep1 h5
    omega
  · change a 0 + a 6 ≠ a 3 + a 5
    clear * - a hzero hstep1 hstep2 h5
    omega
  · change a 2 + a 6 ≠ a 3 + a 5
    clear * - a hzero hstep3 h5 hb0
    omega
  · change a 2 + a 7 ≠ a 3 + a 5
    clear * - a hzero hstep3 hstep6 h5 hb0
    omega
  · exact hb1
  · change a 5 + a 8 ≠ a 6 + a 7
    clear * - a h5 h6
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase15 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h5 : a 1 + a 5 = a 6)
    (h6 : a 1 + a 7 ≠ a 8)
    (hb0 : a 0 + a 4 ≠ a 1 + a 2) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 4), (2, 5), (2, 6), (3,
    5), (3, 6), (4, 5), (4, 6), (4, 7), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (1, 3)), ((2, 6), (3, 5)), ((2, 6), (4,
    5)), ((3, 6), (4, 5)), ((5, 8), (6, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear h2 h5 h6 hb0
    omega
  · exact hb0
  · change a 0 + a 4 ≠ a 1 + a 3
    clear h1 h5 h6 hb0
    omega
  · change a 2 + a 6 ≠ a 3 + a 5
    clear * - a h1 h5
    omega
  · change a 2 + a 6 ≠ a 4 + a 5
    clear h1 h2 h6
    omega
  · change a 3 + a 6 ≠ a 4 + a 5
    clear * - a h2 h5
    omega
  · change a 5 + a 8 ≠ a 6 + a 7
    clear * - a h5 h6
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase16 (a : ℕ → ℕ) (A : Finset ℕ) (hcommon : ∀ d : ℕ, (∀ i : Fin 9, d ∣ a i.val) → d ∣ (1 : ℕ))
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep0 : a 0 < a 1)
    (h2 : a 1 + a 3 = a 4)
    (h3 : a 1 + a 4 = a 5)
    (h5 : a 1 + a 5 = a 2 + a 4)
    (hb14 : a 5 + a 8 = a 6 + a 7)
    (hb15 : a 4 + a 8 = a 5 + a 7)
    (hb16 : a 3 + a 7 = a 5 + a 6)
    (hb17 : a 0 + a 8 = a 3 + a 5) :
    20 ≤ (restrictedSumset A).card := by
  exfalso
  apply oma_freiman_size9_complement_impossible_scale (d := a 1 - a 0) hcommon hbig
  · intro i
    fin_cases i
    · refine ⟨0, ?_⟩
      change a 0 = (a 1 - a 0) * 0
      clear * - a hzero hstep0
      omega
    · refine ⟨1, ?_⟩
      change a 1 = (a 1 - a 0) * 1
      clear * - a hzero hstep0
      omega
    · refine ⟨2, ?_⟩
      change a 2 = (a 1 - a 0) * 2
      clear * - a hzero hstep0 h3 h5
      omega
    · refine ⟨4, ?_⟩
      change a 3 = (a 1 - a 0) * 4
      clear hbig h5
      omega
    · refine ⟨5, ?_⟩
      change a 4 = (a 1 - a 0) * 5
      clear hbig h5
      omega
    · refine ⟨6, ?_⟩
      change a 5 = (a 1 - a 0) * 6
      clear hbig h5
      omega
    · refine ⟨7, ?_⟩
      change a 6 = (a 1 - a 0) * 7
      clear hbig h5
      omega
    · refine ⟨9, ?_⟩
      change a 7 = (a 1 - a 0) * 9
      clear hbig h5
      omega
    · refine ⟨10, ?_⟩
      change a 8 = (a 1 - a 0) * 10
      clear hbig h5
      omega
  · change a 8 ≤ 15 * (a 1 - a 0)
    clear h5
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase17 (a : ℕ → ℕ) (A : Finset ℕ) (hcommon : ∀ d : ℕ, (∀ i : Fin 9, d ∣ a i.val) → d ∣ (1 : ℕ))
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep0 : a 0 < a 1)
    (h2 : a 1 + a 3 = a 4)
    (h3 : a 1 + a 4 = a 5)
    (h5 : a 1 + a 5 = a 2 + a 4)
    (hb14 : a 5 + a 8 = a 6 + a 7)
    (hb15 : a 4 + a 8 = a 5 + a 7)
    (hb16 : a 3 + a 7 = a 5 + a 6)
    (hb18 : a 0 + a 8 = a 3 + a 4) :
    20 ≤ (restrictedSumset A).card := by
  exfalso
  apply oma_freiman_size9_complement_impossible_scale (d := a 1 - a 0) hcommon hbig
  · intro i
    fin_cases i
    · refine ⟨0, ?_⟩
      change a 0 = (a 1 - a 0) * 0
      clear * - a hzero hstep0
      omega
    · refine ⟨1, ?_⟩
      change a 1 = (a 1 - a 0) * 1
      clear * - a hzero hstep0
      omega
    · refine ⟨2, ?_⟩
      change a 2 = (a 1 - a 0) * 2
      clear * - a hzero hstep0 h3 h5
      omega
    · refine ⟨5, ?_⟩
      change a 3 = (a 1 - a 0) * 5
      clear hbig h5
      omega
    · refine ⟨6, ?_⟩
      change a 4 = (a 1 - a 0) * 6
      clear hbig h5
      omega
    · refine ⟨7, ?_⟩
      change a 5 = (a 1 - a 0) * 7
      clear hbig h5
      omega
    · refine ⟨8, ?_⟩
      change a 6 = (a 1 - a 0) * 8
      clear hbig h5
      omega
    · refine ⟨10, ?_⟩
      change a 7 = (a 1 - a 0) * 10
      clear hbig h5
      omega
    · refine ⟨11, ?_⟩
      change a 8 = (a 1 - a 0) * 11
      clear hbig h5
      omega
  · change a 8 ≤ 15 * (a 1 - a 0)
    clear h5
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase18 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep0 : a 0 < a 1)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep4 : a 4 < a 5)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 = a 4)
    (h3 : a 1 + a 4 = a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (h5 : a 1 + a 5 = a 2 + a 4)
    (hb14 : a 5 + a 8 = a 6 + a 7)
    (hb15 : a 4 + a 8 = a 5 + a 7)
    (hb16 : a 3 + a 7 = a 5 + a 6)
    (hb17 : a 0 + a 8 ≠ a 3 + a 5)
    (hb18 : a 0 + a 8 ≠ a 3 + a 4) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (1, 2), (1, 6), (3,
    4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 6), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 5), (1, 2)), ((0, 5), (3, 4)), ((0, 6), (1,
    2)), ((0, 6), (3, 4)), ((0, 6), (3, 5)), ((0, 7), (1, 2)), ((0, 7), (1, 6)), ((0, 7),
    (3, 4)), ((0, 7), (3, 5)), ((0, 7), (3, 6)), ((0, 7), (4, 6)), ((0, 8), (1, 2)), ((0,
    8), (1, 6)), ((0, 8), (3, 4)), ((0, 8), (3, 5)), ((0, 8), (3, 6)), ((0, 8), (3, 7)),
    ((0, 8), (4, 6)), ((1, 6), (3, 4)), ((1, 6), (3, 5)), ((3, 7), (4, 6)), ((3, 8), (4,
    6))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear * - a hzero h1
    omega
  · change a 0 + a 4 ≠ a 1 + a 2
    clear * - a hzero hstep2 h2
    omega
  · change a 0 + a 5 ≠ a 1 + a 2
    clear * - a hzero hstep2 hstep4 h2
    omega
  · change a 0 + a 5 ≠ a 3 + a 4
    clear * - a hstep0 hstep2 h5
    omega
  · change a 0 + a 6 ≠ a 1 + a 2
    clear * - a hzero hstep1 hstep2 h2 h5 hb14 hb15
    omega
  · change a 0 + a 6 ≠ a 3 + a 4
    clear * - a hzero hstep2 h3 h5 hb14 hb15
    omega
  · change a 0 + a 6 ≠ a 3 + a 5
    clear * - a hstep0 hstep2 h5 hb14 hb15
    omega
  · change a 0 + a 7 ≠ a 1 + a 2
    clear hstep0 hstep4 h1 h3 h4 hb17 hb18
    omega
  · change a 0 + a 7 ≠ a 1 + a 6
    clear * - a hzero h4
    omega
  · change a 0 + a 7 ≠ a 3 + a 4
    clear * - a hb15 hb17
    omega
  · change a 0 + a 7 ≠ a 3 + a 5
    clear * - a hzero h1 h2 h3 h5 hb14 hb15 hb16
    omega
  · change a 0 + a 7 ≠ a 3 + a 6
    clear * - a hzero hstep2 h2 h5 hb16
    omega
  · change a 0 + a 7 ≠ a 4 + a 6
    clear * - a hstep0 hstep2 h5 hb16
    omega
  · change a 0 + a 8 ≠ a 1 + a 2
    clear hstep0 hstep4 h1 h3 h4 hb17 hb18
    omega
  · change a 0 + a 8 ≠ a 1 + a 6
    clear * - a hzero hstep1 h2 h5 hb15 hb16
    omega
  · exact hb18
  · exact hb17
  · change a 0 + a 8 ≠ a 3 + a 6
    clear * - a hzero h1 h2 h3 h5 hb15 hb16
    omega
  · change a 0 + a 8 ≠ a 3 + a 7
    clear * - a hstep0 hstep2 h5 hb15
    omega
  · change a 0 + a 8 ≠ a 4 + a 6
    clear * - a hzero hstep2 h3 h5 hb15 hb16
    omega
  · change a 1 + a 6 ≠ a 3 + a 4
    clear * - a h1 h3 h5 hb14 hb15
    omega
  · change a 1 + a 6 ≠ a 3 + a 5
    clear * - a hstep2 h5 hb14 hb15
    omega
  · change a 3 + a 7 ≠ a 4 + a 6
    clear * - a hstep1 h5 hb16
    omega
  · change a 3 + a 8 ≠ a 4 + a 6
    clear * - a hstep1 h5 hb15 hb16
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase19 (a : ℕ → ℕ) (A : Finset ℕ) (hcommon : ∀ d : ℕ, (∀ i : Fin 9, d ∣ a i.val) → d ∣ (1 : ℕ))
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep0 : a 0 < a 1)
    (h2 : a 1 + a 3 = a 4)
    (h3 : a 1 + a 4 = a 5)
    (h5 : a 1 + a 5 = a 2 + a 4)
    (hb14 : a 5 + a 8 = a 6 + a 7)
    (hb15 : a 4 + a 8 = a 5 + a 7)
    (hb19 : a 2 + a 6 = a 3 + a 4)
    (hb20 : a 1 + a 8 = a 4 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  exfalso
  apply oma_freiman_size9_complement_impossible_scale (d := a 1 - a 0) hcommon hbig
  · intro i
    fin_cases i
    · refine ⟨0, ?_⟩
      change a 0 = (a 1 - a 0) * 0
      clear * - a hzero hstep0
      omega
    · refine ⟨1, ?_⟩
      change a 1 = (a 1 - a 0) * 1
      clear * - a hzero hstep0
      omega
    · refine ⟨2, ?_⟩
      change a 2 = (a 1 - a 0) * 2
      clear * - a hzero hstep0 h3 h5
      omega
    · refine ⟨4, ?_⟩
      change a 3 = (a 1 - a 0) * 4
      clear hbig h2 hb20
      omega
    · refine ⟨5, ?_⟩
      change a 4 = (a 1 - a 0) * 5
      clear hbig hb20
      omega
    · refine ⟨6, ?_⟩
      change a 5 = (a 1 - a 0) * 6
      clear hbig hb20
      omega
    · refine ⟨7, ?_⟩
      change a 6 = (a 1 - a 0) * 7
      clear hbig hb20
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
private theorem freimanSizeNineCase20 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep1 : a 1 < a 2)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 = a 4)
    (h3 : a 1 + a 4 = a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (h5 : a 1 + a 5 = a 2 + a 4)
    (hb14 : a 5 + a 8 = a 6 + a 7)
    (hb15 : a 4 + a 8 = a 5 + a 7)
    (hb16 : a 3 + a 7 ≠ a 5 + a 6)
    (hb19 : a 2 + a 6 = a 3 + a 4)
    (hb20 : a 1 + a 8 ≠ a 4 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (1, 2), (1, 6), (1,
    8), (2, 6), (2, 8), (3, 5), (3, 7), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 5), (1, 2)), ((0, 6), (1, 2)), ((0, 6), (3,
    5)), ((0, 7), (1, 2)), ((0, 7), (1, 6)), ((0, 7), (2, 6)), ((0, 7), (3, 5)), ((0, 8),
    (1, 2)), ((0, 8), (1, 6)), ((0, 8), (2, 6)), ((0, 8), (3, 5)), ((0, 8), (3, 7)), ((1,
    6), (3, 5)), ((1, 8), (2, 6)), ((1, 8), (3, 5)), ((1, 8), (3, 7)), ((2, 6), (3, 5)),
    ((2, 8), (3, 5)), ((2, 8), (3, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear * - a hzero h1
    omega
  · change a 0 + a 4 ≠ a 1 + a 2
    clear hstep0 hstep6 h1 h3 h4 hb16 hb20
    omega
  · change a 0 + a 5 ≠ a 1 + a 2
    clear hstep0 hstep6 h1 h3 h4 hb16 hb20
    omega
  · change a 0 + a 6 ≠ a 1 + a 2
    clear hstep0 hstep6 h1 h3 h4 hb16 hb20
    omega
  · change a 0 + a 6 ≠ a 3 + a 5
    clear * - a hstep0 hstep1 h5 hb19
    omega
  · change a 0 + a 7 ≠ a 1 + a 2
    clear hstep0 h1 h3 h4 hb16 hb20
    omega
  · change a 0 + a 7 ≠ a 1 + a 6
    clear * - a hzero h4
    omega
  · change a 0 + a 7 ≠ a 2 + a 6
    clear * - a hzero h2 h5 hb16
    omega
  · change a 0 + a 7 ≠ a 3 + a 5
    clear * - a hzero h2 hb14 hb20
    omega
  · change a 0 + a 8 ≠ a 1 + a 2
    clear hstep0 h1 h3 h4 hb16 hb20
    omega
  · change a 0 + a 8 ≠ a 1 + a 6
    clear * - a hzero hstep6 h3 hb15
    omega
  · change a 0 + a 8 ≠ a 2 + a 6
    clear * - a hzero h4 h5 hb15
    omega
  · change a 0 + a 8 ≠ a 3 + a 5
    clear * - a hzero h2 h5 hb15 hb16 hb19
    omega
  · change a 0 + a 8 ≠ a 3 + a 7
    clear * - a hstep0 hstep1 h5 hb14 hb19
    omega
  · change a 1 + a 6 ≠ a 3 + a 5
    clear * - a hstep1 h5 hb19
    omega
  · change a 1 + a 8 ≠ a 2 + a 6
    clear * - a hstep6 h5 hb15
    omega
  · change a 1 + a 8 ≠ a 3 + a 5
    clear * - a h3 h4 h5 hb15 hb19
    omega
  · change a 1 + a 8 ≠ a 3 + a 7
    clear * - a hstep1 h5 hb14 hb19
    omega
  · change a 2 + a 6 ≠ a 3 + a 5
    clear * - a hstep1 h5 hb19
    omega
  · change a 2 + a 8 ≠ a 3 + a 5
    clear * - a hstep6 hb15 hb19
    omega
  · change a 2 + a 8 ≠ a 3 + a 7
    clear * - a hstep1 h5 hb14 hb19
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase21 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 = a 4)
    (h3 : a 1 + a 4 = a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (h5 : a 1 + a 5 = a 2 + a 4)
    (hb14 : a 5 + a 8 = a 6 + a 7)
    (hb15 : a 4 + a 8 = a 5 + a 7)
    (hb16 : a 3 + a 7 ≠ a 5 + a 6)
    (hb19 : a 2 + a 6 ≠ a 3 + a 4) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 6), (2, 6), (3, 4), (3,
    5), (3, 6), (3, 7), (3, 8), (4, 6), (4, 8), (5, 6), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 5), (1, 2)), ((0, 5), (3, 4)), ((0, 6), (1,
    2)), ((0, 6), (3, 4)), ((0, 6), (3, 5)), ((1, 6), (3, 4)), ((1, 6), (3, 5)), ((2, 6),
    (3, 4)), ((2, 6), (3, 5)), ((3, 7), (4, 6)), ((3, 7), (5, 6)), ((3, 8), (4, 6)), ((3,
    8), (5, 6)), ((4, 8), (5, 6))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear * - a hzero h1
    omega
  · change a 0 + a 4 ≠ a 1 + a 2
    clear * - a hzero hstep2 h2
    omega
  · change a 0 + a 5 ≠ a 1 + a 2
    clear * - a hzero hstep1 hstep2 h2 h5
    omega
  · change a 0 + a 5 ≠ a 3 + a 4
    clear * - a hstep0 hstep2 h5
    omega
  · change a 0 + a 6 ≠ a 1 + a 2
    clear hstep0 hstep6 h1 h3 h4 hb16 hb19
    omega
  · change a 0 + a 6 ≠ a 3 + a 4
    clear * - a hzero hstep2 h3 h5 hb14 hb15
    omega
  · change a 0 + a 6 ≠ a 3 + a 5
    clear * - a hstep0 hstep2 h5 hb14 hb15
    omega
  · change a 1 + a 6 ≠ a 3 + a 4
    clear * - a h1 h3 h5 hb14 hb15
    omega
  · change a 1 + a 6 ≠ a 3 + a 5
    clear * - a hstep2 h5 hb14 hb15
    omega
  · exact hb19
  · change a 2 + a 6 ≠ a 3 + a 5
    clear * - a h1 h3 hb14 hb15
    omega
  · change a 3 + a 7 ≠ a 4 + a 6
    clear * - a h2 h4
    omega
  · exact hb16
  · change a 3 + a 8 ≠ a 4 + a 6
    clear * - a hstep6 h2 h3 hb15
    omega
  · change a 3 + a 8 ≠ a 5 + a 6
    clear * - a h2 h4 hb15
    omega
  · change a 4 + a 8 ≠ a 5 + a 6
    clear * - a hstep6 hb15
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase22 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 = a 4)
    (h3 : a 1 + a 4 = a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (h5 : a 1 + a 5 = a 2 + a 4)
    (hb14 : a 5 + a 8 = a 6 + a 7)
    (hb21 : a 3 + a 8 = a 5 + a 7) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 5), (1, 6), (2, 6), (3,
    6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 5), (1, 2)), ((0, 6), (1, 2)), ((0, 6), (1,
    5)), ((0, 6), (4, 5)), ((1, 6), (4, 5)), ((2, 6), (4, 5)), ((3, 6), (4, 5)), ((3, 7),
    (4, 5)), ((3, 7), (4, 6)), ((3, 8), (4, 5)), ((3, 8), (4, 6)), ((3, 8), (4, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear * - a hzero h1
    omega
  · change a 0 + a 4 ≠ a 1 + a 2
    clear * - a hzero hstep2 h2
    omega
  · change a 0 + a 5 ≠ a 1 + a 2
    clear * - a hzero hstep2 hstep4 h2
    omega
  · change a 0 + a 6 ≠ a 1 + a 2
    clear hstep3 hstep6 h1 h3 h4 h5
    omega
  · change a 0 + a 6 ≠ a 1 + a 5
    clear * - a hzero hstep4 h2 hb14 hb21
    omega
  · change a 0 + a 6 ≠ a 4 + a 5
    clear * - a hstep0 hstep2 h5 hb14 hb21
    omega
  · change a 1 + a 6 ≠ a 4 + a 5
    clear * - a hstep2 h5 hb14 hb21
    omega
  · change a 2 + a 6 ≠ a 4 + a 5
    clear * - a h1 h3 hb14 hb21
    omega
  · change a 3 + a 6 ≠ a 4 + a 5
    clear * - a hstep4 hb14 hb21
    omega
  · change a 3 + a 7 ≠ a 4 + a 5
    clear * - a hstep4 hstep6 hb14 hb21
    omega
  · change a 3 + a 7 ≠ a 4 + a 6
    clear * - a h2 h4
    omega
  · change a 3 + a 8 ≠ a 4 + a 5
    clear hzero hstep0 hstep2 h1 h2 h3 h4 h5
    omega
  · change a 3 + a 8 ≠ a 4 + a 6
    clear * - a hstep4 hstep6 hb21
    omega
  · change a 3 + a 8 ≠ a 4 + a 7
    clear * - a hstep4 hb21
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase23 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep2 : a 2 < a 3)
    (hstep4 : a 4 < a 5)
    (hstep5 : a 5 < a 6)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 = a 4)
    (h3 : a 1 + a 4 = a 5)
    (h5 : a 1 + a 5 = a 2 + a 4)
    (hb14 : a 5 + a 8 = a 6 + a 7)
    (hb15 : a 4 + a 8 ≠ a 5 + a 7)
    (hb21 : a 3 + a 8 ≠ a 5 + a 7) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 5), (1, 6), (2, 5), (2,
    6), (2, 7), (3, 7), (3, 8), (4, 7), (4, 8), (5, 7), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 5), (1, 2)), ((0, 6), (1, 2)), ((0, 6), (1,
    5)), ((0, 6), (2, 5)), ((1, 6), (2, 5)), ((3, 8), (4, 7)), ((3, 8), (5, 7)), ((4, 8),
    (5, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear * - a hzero h1
    omega
  · change a 0 + a 4 ≠ a 1 + a 2
    clear * - a hzero hstep2 h2
    omega
  · change a 0 + a 5 ≠ a 1 + a 2
    clear * - a hzero hstep2 hstep4 h2
    omega
  · change a 0 + a 6 ≠ a 1 + a 2
    clear h1 h3 h5 hb14 hb15 hb21
    omega
  · change a 0 + a 6 ≠ a 1 + a 5
    clear * - a hzero h3 hb14 hb15
    omega
  · change a 0 + a 6 ≠ a 2 + a 5
    clear * - a hzero h2 h5 hb14 hb21
    omega
  · change a 1 + a 6 ≠ a 2 + a 5
    clear * - a h5 hb14 hb15
    omega
  · change a 3 + a 8 ≠ a 4 + a 7
    clear * - a h2 h3 hb15
    omega
  · exact hb21
  · exact hb15

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase24 (a : ℕ → ℕ) (A : Finset ℕ) (hcommon : ∀ d : ℕ, (∀ i : Fin 9, d ∣ a i.val) → d ∣ (1 : ℕ))
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep0 : a 0 < a 1)
    (h2 : a 1 + a 3 = a 4)
    (h3 : a 1 + a 4 = a 5)
    (h5 : a 1 + a 5 = a 2 + a 4)
    (hb22 : a 3 + a 7 = a 5 + a 6)
    (hb23 : a 3 + a 6 = a 4 + a 5)
    (hb24 : a 4 + a 8 = a 6 + a 7)
    (hb25 : a 0 + a 7 = a 3 + a 4) :
    20 ≤ (restrictedSumset A).card := by
  exfalso
  apply oma_freiman_size9_complement_impossible_scale (d := a 1 - a 0) hcommon hbig
  · intro i
    fin_cases i
    · refine ⟨0, ?_⟩
      change a 0 = (a 1 - a 0) * 0
      clear * - a hzero hstep0
      omega
    · refine ⟨1, ?_⟩
      change a 1 = (a 1 - a 0) * 1
      clear * - a hzero hstep0
      omega
    · refine ⟨2, ?_⟩
      change a 2 = (a 1 - a 0) * 2
      clear * - a hzero hstep0 h3 h5
      omega
    · refine ⟨4, ?_⟩
      change a 3 = (a 1 - a 0) * 4
      clear hbig h5 hb24
      omega
    · refine ⟨5, ?_⟩
      change a 4 = (a 1 - a 0) * 5
      clear hbig h5 hb24
      omega
    · refine ⟨6, ?_⟩
      change a 5 = (a 1 - a 0) * 6
      clear hbig h5 hb24
      omega
    · refine ⟨7, ?_⟩
      change a 6 = (a 1 - a 0) * 7
      clear hbig h5 hb24
      omega
    · refine ⟨9, ?_⟩
      change a 7 = (a 1 - a 0) * 9
      clear hbig h5 hb24
      omega
    · refine ⟨11, ?_⟩
      change a 8 = (a 1 - a 0) * 11
      clear hbig h5
      omega
  · change a 8 ≤ 15 * (a 1 - a 0)
    clear h5
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase25 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (hstep5 : a 5 < a 6)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 = a 4)
    (h3 : a 1 + a 4 = a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (h5 : a 1 + a 5 = a 2 + a 4)
    (hb22 : a 3 + a 7 = a 5 + a 6)
    (hb23 : a 3 + a 6 = a 4 + a 5)
    (hb24 : a 4 + a 8 = a 6 + a 7)
    (hb25 : a 0 + a 7 ≠ a 3 + a 4) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (1, 2), (1, 6), (3, 4), (3,
    5), (3, 6), (3, 7), (3, 8), (4, 6), (4, 7), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 5), (1, 2)), ((0, 5), (3, 4)), ((0, 6), (1,
    2)), ((0, 6), (3, 4)), ((0, 6), (3, 5)), ((0, 7), (1, 2)), ((0, 7), (1, 6)), ((0, 7),
    (3, 4)), ((0, 7), (3, 5)), ((0, 7), (3, 6)), ((0, 7), (4, 6)), ((1, 6), (3, 4)), ((1,
    6), (3, 5)), ((3, 7), (4, 6)), ((3, 8), (4, 6)), ((3, 8), (4, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear * - a hzero h1
    omega
  · change a 0 + a 4 ≠ a 1 + a 2
    clear * - a hzero hstep2 h2
    omega
  · change a 0 + a 5 ≠ a 1 + a 2
    clear * - a hzero hstep2 hstep4 h2
    omega
  · change a 0 + a 5 ≠ a 3 + a 4
    clear * - a hstep0 hstep2 h5
    omega
  · change a 0 + a 6 ≠ a 1 + a 2
    clear * - a hzero hstep2 hstep4 hstep5 h2
    omega
  · change a 0 + a 6 ≠ a 3 + a 4
    clear * - a hzero hstep2 h2 h5 hb23
    omega
  · change a 0 + a 6 ≠ a 3 + a 5
    clear * - a hzero hstep1 hstep2 h2 hb23
    omega
  · change a 0 + a 7 ≠ a 1 + a 2
    clear hstep0 hstep1 h1 h3 h4 h5 hb23 hb24 hb25
    omega
  · change a 0 + a 7 ≠ a 1 + a 6
    clear * - a hzero h4
    omega
  · exact hb25
  · change a 0 + a 7 ≠ a 3 + a 5
    clear * - a hzero h1 h2 h5 hb22 hb23
    omega
  · change a 0 + a 7 ≠ a 3 + a 6
    clear * - a hzero hstep2 h2 h5 hb22
    omega
  · change a 0 + a 7 ≠ a 4 + a 6
    clear * - a hstep0 hstep2 h5 hb22
    omega
  · change a 1 + a 6 ≠ a 3 + a 4
    clear * - a h1 h2 h5 hb23
    omega
  · change a 1 + a 6 ≠ a 3 + a 5
    clear * - a hstep2 h2 h3 h5 hb23
    omega
  · change a 3 + a 7 ≠ a 4 + a 6
    clear * - a hstep4 hb22
    omega
  · change a 3 + a 8 ≠ a 4 + a 6
    clear * - a hstep3 hstep4 hb22 hb23 hb24
    omega
  · change a 3 + a 8 ≠ a 4 + a 7
    clear * - a hstep4 hb23 hb24
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase26 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep4 : a 4 < a 5)
    (hstep5 : a 5 < a 6)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 = a 4)
    (h3 : a 1 + a 4 = a 5)
    (h5 : a 1 + a 5 = a 2 + a 4)
    (hb14 : a 5 + a 8 ≠ a 6 + a 7)
    (hb22 : a 3 + a 7 = a 5 + a 6)
    (hb23 : a 3 + a 6 = a 4 + a 5)
    (hb24 : a 4 + a 8 ≠ a 6 + a 7) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 6), (3, 4), (3, 5), (3,
    6), (3, 7), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 5), (1, 2)), ((0, 5), (3, 4)), ((0, 6), (1,
    2)), ((0, 6), (3, 4)), ((0, 6), (3, 5)), ((1, 6), (3, 4)), ((1, 6), (3, 5)), ((3, 7),
    (4, 6)), ((4, 8), (5, 7)), ((4, 8), (6, 7)), ((5, 8), (6, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear * - a hzero h1
    omega
  · change a 0 + a 4 ≠ a 1 + a 2
    clear * - a hzero hstep2 h2
    omega
  · change a 0 + a 5 ≠ a 1 + a 2
    clear * - a hzero hstep2 hstep4 h2
    omega
  · change a 0 + a 5 ≠ a 3 + a 4
    clear * - a hstep0 hstep2 h5
    omega
  · change a 0 + a 6 ≠ a 1 + a 2
    clear * - a hzero hstep2 hstep4 hstep5 h2
    omega
  · change a 0 + a 6 ≠ a 3 + a 4
    clear * - a hzero hstep2 h2 h5 hb23
    omega
  · change a 0 + a 6 ≠ a 3 + a 5
    clear * - a hzero hstep1 hstep2 h2 hb23
    omega
  · change a 1 + a 6 ≠ a 3 + a 4
    clear * - a h1 h2 h5 hb23
    omega
  · change a 1 + a 6 ≠ a 3 + a 5
    clear * - a hstep2 h2 h3 h5 hb23
    omega
  · change a 3 + a 7 ≠ a 4 + a 6
    clear * - a hstep4 hb22
    omega
  · change a 4 + a 8 ≠ a 5 + a 7
    clear * - a h2 h3 hb14 hb23
    omega
  · exact hb24
  · exact hb14

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase27 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (hstep5 : a 5 < a 6)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 = a 4)
    (h3 : a 1 + a 4 = a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (h5 : a 1 + a 5 = a 2 + a 4)
    (hb14 : a 5 + a 8 ≠ a 6 + a 7)
    (hb22 : a 3 + a 7 = a 5 + a 6)
    (hb23 : a 3 + a 6 ≠ a 4 + a 5) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 7), (1, 2), (1, 5), (1, 6), (1, 7), (2,
    5), (2, 7), (3, 7), (4, 6), (4, 7), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 5), (1, 2)), ((0, 7), (1, 2)), ((0, 7), (1,
    5)), ((0, 7), (1, 6)), ((0, 7), (2, 5)), ((0, 7), (4, 6)), ((1, 6), (2, 5)), ((1, 7),
    (2, 5)), ((1, 7), (4, 6)), ((2, 7), (4, 6)), ((3, 7), (4, 6)), ((5, 8), (6, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear * - a hzero h1
    omega
  · change a 0 + a 4 ≠ a 1 + a 2
    clear * - a hzero hstep2 h2
    omega
  · change a 0 + a 5 ≠ a 1 + a 2
    clear * - a hzero hstep2 hstep4 h2
    omega
  · change a 0 + a 7 ≠ a 1 + a 2
    clear hstep0 h1 h3 h4 h5 hb14 hb23
    omega
  · change a 0 + a 7 ≠ a 1 + a 5
    clear * - a hzero hstep4 hstep5 h2 hb22
    omega
  · change a 0 + a 7 ≠ a 1 + a 6
    clear * - a hzero h4
    omega
  · change a 0 + a 7 ≠ a 2 + a 5
    clear * - a hzero hstep5 h2 h5 hb22
    omega
  · change a 0 + a 7 ≠ a 4 + a 6
    clear * - a hstep0 hstep2 h5 hb22
    omega
  · change a 1 + a 6 ≠ a 2 + a 5
    clear * - a h2 h3 h5 hb23
    omega
  · change a 1 + a 7 ≠ a 2 + a 5
    clear * - a hstep3 hstep5 h5 hb22
    omega
  · change a 1 + a 7 ≠ a 4 + a 6
    clear * - a hstep2 h5 hb22
    omega
  · change a 2 + a 7 ≠ a 4 + a 6
    clear * - a h1 h3 hb22
    omega
  · change a 3 + a 7 ≠ a 4 + a 6
    clear * - a hstep4 hb22
    omega
  · exact hb14

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase28 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep2 : a 2 < a 3)
    (hstep4 : a 4 < a 5)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 = a 4)
    (h3 : a 1 + a 4 = a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (h5 : a 1 + a 5 = a 2 + a 4)
    (hb14 : a 5 + a 8 ≠ a 6 + a 7)
    (hb22 : a 3 + a 7 ≠ a 5 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 5), (2, 5), (3, 4), (3, 5), (3,
    6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 5), (1, 2)), ((0, 5), (3, 4)), ((1, 5), (3,
    4)), ((2, 5), (3, 4)), ((3, 7), (4, 6)), ((3, 7), (5, 6)), ((4, 7), (5, 6)), ((5, 8),
    (6, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear * - a hzero h1
    omega
  · change a 0 + a 4 ≠ a 1 + a 2
    clear * - a hzero hstep2 h2
    omega
  · change a 0 + a 5 ≠ a 1 + a 2
    clear hstep0 h1 h3 h4 h5 hb14 hb22
    omega
  · change a 0 + a 5 ≠ a 3 + a 4
    clear * - a hstep0 hstep2 h5
    omega
  · change a 1 + a 5 ≠ a 3 + a 4
    clear * - a hstep2 h5
    omega
  · change a 2 + a 5 ≠ a 3 + a 4
    clear * - a h1 h3
    omega
  · change a 3 + a 7 ≠ a 4 + a 6
    clear * - a h2 h4
    omega
  · exact hb22
  · change a 4 + a 7 ≠ a 5 + a 6
    clear * - a h3 h4
    omega
  · exact hb14

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase29 (a : ℕ → ℕ) (A : Finset ℕ) (hcommon : ∀ d : ℕ, (∀ i : Fin 9, d ∣ a i.val) → d ∣ (1 : ℕ))
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep3 : a 3 < a 4)
    (hb26 : a 4 + a 8 = a 5 + a 7)
    (hb27 : a 5 + a 8 = a 6 + a 7)
    (hb28 : a 0 + a 4 = a 1 + a 2)
    (hb29 : a 3 + a 8 = a 4 + a 7)
    (hb30 : a 1 + a 6 = a 2 + a 4)
    (hb31 : a 0 + a 6 = a 1 + a 3)
    (hb32 : a 2 + a 7 = a 3 + a 5) :
    20 ≤ (restrictedSumset A).card := by
  exfalso
  apply oma_freiman_size9_complement_impossible_scale (d := a 4 - a 3) hcommon hbig
  · intro i
    fin_cases i
    · refine ⟨0, ?_⟩
      change a 0 = (a 4 - a 3) * 0
      clear * - a hzero hstep3
      omega
    · refine ⟨3, ?_⟩
      change a 1 = (a 4 - a 3) * 3
      clear hbig hb28 hb30 hb32
      omega
    · refine ⟨5, ?_⟩
      change a 2 = (a 4 - a 3) * 5
      clear hbig hb28 hb32
      omega
    · refine ⟨7, ?_⟩
      change a 3 = (a 4 - a 3) * 7
      clear hbig hb32
      omega
    · refine ⟨8, ?_⟩
      change a 4 = (a 4 - a 3) * 8
      clear hbig hb32
      omega
    · refine ⟨9, ?_⟩
      change a 5 = (a 4 - a 3) * 9
      clear hbig hb32
      omega
    · refine ⟨10, ?_⟩
      change a 6 = (a 4 - a 3) * 10
      clear hbig hb32
      omega
    · refine ⟨11, ?_⟩
      change a 7 = (a 4 - a 3) * 11
      clear hbig
      omega
    · refine ⟨12, ?_⟩
      change a 8 = (a 4 - a 3) * 12
      clear hbig
      omega
  · change a 8 ≤ 15 * (a 4 - a 3)
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase30 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep6 : a 6 < a 7)
    (h3 : a 1 + a 4 ≠ a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (h5 : a 1 + a 5 ≠ a 6)
    (h9 : a 2 + a 6 ≠ a 3 + a 5)
    (hb26 : a 4 + a 8 = a 5 + a 7)
    (hb27 : a 5 + a 8 = a 6 + a 7)
    (hb28 : a 0 + a 4 = a 1 + a 2)
    (hb29 : a 3 + a 8 = a 4 + a 7)
    (hb30 : a 1 + a 6 = a 2 + a 4)
    (hb31 : a 0 + a 6 = a 1 + a 3)
    (hb32 : a 2 + a 7 ≠ a 3 + a 5) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 4), (1, 5), (1, 6), (2, 5), (2,
    6), (2, 7), (3, 5), (3, 7), (3, 8), (4, 6), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 5), (1, 4)), ((0, 6), (1, 4)), ((0, 6), (1, 5)), ((0, 6), (2, 5)), ((0, 6), (3,
    5)), ((1, 6), (2, 5)), ((1, 6), (3, 5)), ((2, 6), (3, 5)), ((2, 7), (3, 5)), ((2, 7),
    (4, 6)), ((3, 7), (4, 6)), ((3, 8), (4, 6))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · change a 0 + a 6 ≠ a 1 + a 4
    clear * - a hstep0 hb26 hb27 hb29 hb31
    omega
  · change a 0 + a 6 ≠ a 1 + a 5
    clear * - a hzero h5
    omega
  · change a 0 + a 6 ≠ a 2 + a 5
    clear hzero hstep6 h3 h4 h5 h9 hb28 hb32
    omega
  · change a 0 + a 6 ≠ a 3 + a 5
    clear * - a hstep0 hb26 hb28 hb29 hb30
    omega
  · change a 1 + a 6 ≠ a 2 + a 5
    clear hzero hstep6 h3 h4 h5 h9 hb28 hb32
    omega
  · change a 1 + a 6 ≠ a 3 + a 5
    clear * - a hstep0 hb26 hb28 hb29 hb30
    omega
  · exact h9
  · exact hb32
  · change a 2 + a 7 ≠ a 4 + a 6
    clear * - a hzero h4 hb28
    omega
  · change a 3 + a 7 ≠ a 4 + a 6
    clear * - a hb26 hb28 hb29 hb31 hb32
    omega
  · change a 3 + a 8 ≠ a 4 + a 6
    clear * - a hstep6 hb29
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase31 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h5 : a 1 + a 5 ≠ a 6)
    (h9 : a 2 + a 6 ≠ a 3 + a 5)
    (hb26 : a 4 + a 8 = a 5 + a 7)
    (hb27 : a 5 + a 8 = a 6 + a 7)
    (hb28 : a 0 + a 4 = a 1 + a 2)
    (hb29 : a 3 + a 8 = a 4 + a 7)
    (hb30 : a 1 + a 6 = a 2 + a 4)
    (hb31 : a 0 + a 6 ≠ a 1 + a 3) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2,
    5), (2, 6), (3, 4), (3, 5), (3, 7), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 5), (1, 3)), ((0, 5), (1, 4)), ((0, 5), (3, 4)), ((0, 6), (1,
    3)), ((0, 6), (1, 4)), ((0, 6), (1, 5)), ((0, 6), (2, 5)), ((0, 6), (3, 4)), ((0, 6),
    (3, 5)), ((1, 5), (3, 4)), ((1, 6), (2, 5)), ((1, 6), (3, 4)), ((1, 6), (3, 5)), ((2,
    5), (3, 4)), ((2, 6), (3, 4)), ((2, 6), (3, 5))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · change a 0 + a 5 ≠ a 1 + a 3
    clear * - a h9 hb26 hb27 hb28
    omega
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · change a 0 + a 5 ≠ a 3 + a 4
    clear * - a hstep0 hb27 hb28 hb29 hb30
    omega
  · exact hb31
  · change a 0 + a 6 ≠ a 1 + a 4
    clear * - a h9 hb26 hb28 hb29
    omega
  · change a 0 + a 6 ≠ a 1 + a 5
    clear * - a hzero h5
    omega
  · change a 0 + a 6 ≠ a 2 + a 5
    clear * - a hstep0 hstep1 hb26 hb27 hb30
    omega
  · change a 0 + a 6 ≠ a 3 + a 4
    clear * - a hstep0 hstep2 hb30
    omega
  · change a 0 + a 6 ≠ a 3 + a 5
    clear * - a hstep0 hb26 hb28 hb29 hb30
    omega
  · change a 1 + a 5 ≠ a 3 + a 4
    clear * - a hstep0 hb27 hb28 hb29 hb30
    omega
  · change a 1 + a 6 ≠ a 2 + a 5
    clear * - a hstep1 hb26 hb27 hb30
    omega
  · change a 1 + a 6 ≠ a 3 + a 4
    clear * - a hstep2 hb30
    omega
  · change a 1 + a 6 ≠ a 3 + a 5
    clear * - a hstep0 hb26 hb28 hb29 hb30
    omega
  · change a 2 + a 5 ≠ a 3 + a 4
    clear * - a h9 hb26 hb27
    omega
  · change a 2 + a 6 ≠ a 3 + a 4
    clear * - a hb28 hb31
    omega
  · exact h9

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase32 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h8 : a 1 + a 8 ≠ a 2 + a 7)
    (h9 : a 2 + a 6 ≠ a 3 + a 5)
    (hb26 : a 4 + a 8 = a 5 + a 7)
    (hb27 : a 5 + a 8 = a 6 + a 7)
    (hb28 : a 0 + a 4 = a 1 + a 2)
    (hb29 : a 3 + a 8 = a 4 + a 7)
    (hb30 : a 1 + a 6 ≠ a 2 + a 4) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2,
    5), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 5), (1, 3)), ((0, 5), (1, 4)), ((0, 5), (2, 4)), ((1, 5), (2,
    4)), ((1, 6), (2, 4)), ((1, 6), (2, 5)), ((2, 8), (3, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · change a 0 + a 5 ≠ a 1 + a 3
    clear * - a h9 hb26 hb27 hb28
    omega
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · change a 0 + a 5 ≠ a 2 + a 4
    clear hzero h2 h3 h8 h9 hb27 hb30
    omega
  · change a 1 + a 5 ≠ a 2 + a 4
    clear * - a h8 hb26
    omega
  · exact hb30
  · change a 1 + a 6 ≠ a 2 + a 5
    clear * - a h8 hb27
    omega
  · change a 2 + a 8 ≠ a 3 + a 7
    clear * - a h9 hb27
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase33 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h5 : a 1 + a 5 ≠ a 6)
    (h8 : a 1 + a 8 ≠ a 2 + a 7)
    (h9 : a 2 + a 6 ≠ a 3 + a 5)
    (hb26 : a 4 + a 8 = a 5 + a 7)
    (hb27 : a 5 + a 8 = a 6 + a 7)
    (hb28 : a 0 + a 4 = a 1 + a 2)
    (hb29 : a 3 + a 8 ≠ a 4 + a 7) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (1, 6), (2, 5), (2,
    6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 7), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 5), (1, 3)), ((0, 5), (1, 4)), ((1, 6), (2, 5)), ((2, 8), (3,
    7)), ((2, 8), (4, 7)), ((3, 8), (4, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · change a 0 + a 5 ≠ a 1 + a 3
    clear hzero h2 h3 h5 h8 hb29
    omega
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · change a 1 + a 6 ≠ a 2 + a 5
    clear * - a h8 hb27
    omega
  · change a 2 + a 8 ≠ a 3 + a 7
    clear * - a h9 hb27
    omega
  · change a 2 + a 8 ≠ a 4 + a 7
    clear h2 h3 h8 h9 hb26 hb29
    omega
  · exact hb29

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase34 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h5 : a 1 + a 5 ≠ a 6)
    (h8 : a 1 + a 8 ≠ a 2 + a 7)
    (hb26 : a 4 + a 8 = a 5 + a 7)
    (hb27 : a 5 + a 8 = a 6 + a 7)
    (hb28 : a 0 + a 4 ≠ a 1 + a 2)
    (hb33 : a 1 + a 6 = a 2 + a 4)
    (hb34 : a 1 + a 8 = a 2 + a 6)
    (hb35 : a 3 + a 6 = a 4 + a 5)
    (hb36 : a 1 + a 8 = a 3 + a 4) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (1,
    7), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 5), (1, 3)), ((0, 5), (1, 4)), ((0, 6), (1, 3)), ((0, 6), (1,
    4)), ((0, 6), (1, 5)), ((1, 8), (2, 7)), ((1, 8), (3, 7)), ((2, 8), (3, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · change a 0 + a 5 ≠ a 1 + a 3
    clear * - a hzero h1 hb34 hb35 hb36
    omega
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · change a 0 + a 6 ≠ a 1 + a 3
    clear * - a hb28 hb34 hb36
    omega
  · change a 0 + a 6 ≠ a 1 + a 4
    clear * - a hzero h1 hb34 hb36
    omega
  · change a 0 + a 6 ≠ a 1 + a 5
    clear * - a hzero h5
    omega
  · exact h8
  · change a 1 + a 8 ≠ a 3 + a 7
    clear hzero h1 h2 h3 h5 h8 hb28 hb35
    omega
  · change a 2 + a 8 ≠ a 3 + a 7
    clear hzero h1 h2 h3 h5 h8 hb28 hb35
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase35 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h8 : a 1 + a 8 ≠ a 2 + a 7)
    (h9 : a 2 + a 6 ≠ a 3 + a 5)
    (hb26 : a 4 + a 8 = a 5 + a 7)
    (hb27 : a 5 + a 8 = a 6 + a 7)
    (hb28 : a 0 + a 4 ≠ a 1 + a 2)
    (hb33 : a 1 + a 6 = a 2 + a 4)
    (hb34 : a 1 + a 8 = a 2 + a 6)
    (hb35 : a 3 + a 6 = a 4 + a 5)
    (hb36 : a 1 + a 8 ≠ a 3 + a 4) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1,
    8), (2, 7), (2, 8), (3, 6), (3, 7), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (1, 3)), ((1, 7), (3, 6)), ((1, 8), (2,
    7)), ((1, 8), (3, 6)), ((1, 8), (3, 7)), ((2, 7), (3, 6)), ((2, 8), (3, 6)), ((2, 8),
    (3, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear * - a hzero h1
    omega
  · exact hb28
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · change a 1 + a 7 ≠ a 3 + a 6
    clear * - a hstep2 hstep3 hb27 hb34 hb35
    omega
  · exact h8
  · change a 1 + a 8 ≠ a 3 + a 6
    clear * - a hstep2 hb34
    omega
  · change a 1 + a 8 ≠ a 3 + a 7
    clear * - a hstep1 hstep2 hb26 hb27 hb33
    omega
  · change a 2 + a 7 ≠ a 3 + a 6
    clear * - a h9 hb26 hb33 hb34
    omega
  · change a 2 + a 8 ≠ a 3 + a 6
    clear * - a hb33 hb36
    omega
  · change a 2 + a 8 ≠ a 3 + a 7
    clear * - a h9 hb27
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase36 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h7 : a 1 + a 4 ≠ a 2 + a 3)
    (hb26 : a 4 + a 8 = a 5 + a 7)
    (hb27 : a 5 + a 8 = a 6 + a 7)
    (hb28 : a 0 + a 4 ≠ a 1 + a 2)
    (hb33 : a 1 + a 6 = a 2 + a 4)
    (hb34 : a 1 + a 8 = a 2 + a 6)
    (hb35 : a 3 + a 6 ≠ a 4 + a 5) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (3,
    5), (3, 6), (3, 7), (3, 8), (4, 6), (4, 7), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (1, 3)), ((1, 6), (3, 5)), ((1, 7), (3,
    5)), ((1, 7), (3, 6)), ((1, 7), (4, 6)), ((3, 7), (4, 6)), ((3, 8), (4, 6)), ((3, 8),
    (4, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear * - a hzero h1
    omega
  · exact hb28
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · change a 1 + a 6 ≠ a 3 + a 5
    clear * - a hstep1 hstep2 hb26 hb27 hb33
    omega
  · change a 1 + a 7 ≠ a 3 + a 5
    clear * - a hstep2 hb27 hb34
    omega
  · change a 1 + a 7 ≠ a 3 + a 6
    clear hzero hstep3 h1 h2 h7 hb28 hb35
    omega
  · change a 1 + a 7 ≠ a 4 + a 6
    clear hzero h1 h2 h7 hb28 hb35
    omega
  · change a 3 + a 7 ≠ a 4 + a 6
    clear * - a hb26 hb33 hb34 hb35
    omega
  · change a 3 + a 8 ≠ a 4 + a 6
    clear * - a h7 hb34
    omega
  · change a 3 + a 8 ≠ a 4 + a 7
    clear * - a hb27 hb35
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase37 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h8 : a 1 + a 8 ≠ a 2 + a 7)
    (h9 : a 2 + a 6 ≠ a 3 + a 5)
    (hb26 : a 4 + a 8 = a 5 + a 7)
    (hb27 : a 5 + a 8 = a 6 + a 7)
    (hb28 : a 0 + a 4 ≠ a 1 + a 2)
    (hb33 : a 1 + a 6 = a 2 + a 4)
    (hb34 : a 1 + a 8 ≠ a 2 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 8), (2,
    5), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (1, 3)), ((1, 6), (2, 5)), ((1, 8), (2,
    5)), ((1, 8), (2, 6)), ((1, 8), (2, 7)), ((1, 8), (3, 7)), ((2, 8), (3, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear * - a hzero h1
    omega
  · exact hb28
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · change a 1 + a 6 ≠ a 2 + a 5
    clear * - a hstep1 hb26 hb27 hb33
    omega
  · change a 1 + a 8 ≠ a 2 + a 5
    clear * - a hstep6 hb26 hb33
    omega
  · exact hb34
  · exact h8
  · change a 1 + a 8 ≠ a 3 + a 7
    clear hzero hstep6 h1 h2 h8 h9 hb28 hb34
    omega
  · change a 2 + a 8 ≠ a 3 + a 7
    clear * - a h9 hb27
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase38 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h8 : a 1 + a 8 ≠ a 2 + a 7)
    (h9 : a 2 + a 6 ≠ a 3 + a 5)
    (hb26 : a 4 + a 8 = a 5 + a 7)
    (hb27 : a 5 + a 8 = a 6 + a 7)
    (hb28 : a 0 + a 4 ≠ a 1 + a 2)
    (hb33 : a 1 + a 6 ≠ a 2 + a 4) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2,
    5), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (1, 3)), ((1, 5), (2, 4)), ((1, 6), (2,
    4)), ((1, 6), (2, 5)), ((2, 8), (3, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear * - a hzero h1
    omega
  · exact hb28
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · change a 1 + a 5 ≠ a 2 + a 4
    clear * - a h8 hb26
    omega
  · exact hb33
  · change a 1 + a 6 ≠ a 2 + a 5
    clear * - a h8 hb27
    omega
  · change a 2 + a 8 ≠ a 3 + a 7
    clear * - a h9 hb27
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase39 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep3 : a 3 < a 4)
    (hstep5 : a 5 < a 6)
    (h2 : a 1 + a 3 ≠ a 4)
    (h8 : a 1 + a 8 ≠ a 2 + a 7)
    (h9 : a 2 + a 6 ≠ a 3 + a 5)
    (hb26 : a 4 + a 8 = a 5 + a 7)
    (hb27 : a 5 + a 8 ≠ a 6 + a 7)
    (hb38 : a 3 + a 6 = a 4 + a 5) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (1, 3), (1, 4), (1, 5), (2, 4), (2, 5), (2, 6), (3,
    5), (3, 6), (3, 7), (3, 8), (4, 7), (4, 8), (5, 8), (6, 7), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((1, 5), (2, 4)), ((2, 6), (3, 5)), ((3, 8), (4, 7)), ((3, 8), (6,
    7)), ((4, 8), (6, 7)), ((5, 8), (6, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · change a 1 + a 5 ≠ a 2 + a 4
    clear * - a h8 hb26
    omega
  · exact h9
  · change a 3 + a 8 ≠ a 4 + a 7
    clear * - a hb27 hb38
    omega
  · change a 3 + a 8 ≠ a 6 + a 7
    clear hzero h2 h8 h9 hb27 hb38
    omega
  · change a 4 + a 8 ≠ a 6 + a 7
    clear * - a hstep5 hb26
    omega
  · exact hb27

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase40 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep5 : a 5 < a 6)
    (h2 : a 1 + a 3 ≠ a 4)
    (h5 : a 1 + a 5 ≠ a 6)
    (h8 : a 1 + a 8 ≠ a 2 + a 7)
    (h9 : a 2 + a 6 ≠ a 3 + a 5)
    (hb26 : a 4 + a 8 = a 5 + a 7)
    (hb27 : a 5 + a 8 ≠ a 6 + a 7)
    (hb37 : a 0 + a 4 = a 1 + a 2)
    (hb38 : a 3 + a 6 ≠ a 4 + a 5) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (1, 3), (1, 4), (1, 5), (2, 4), (2, 5), (2, 6), (3,
    5), (3, 6), (4, 5), (4, 6), (4, 7), (4, 8), (5, 8), (6, 7), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((1, 5), (2, 4)), ((2, 6), (3, 5)), ((2, 6), (4, 5)), ((3, 6), (4,
    5)), ((4, 8), (6, 7)), ((5, 8), (6, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · change a 1 + a 5 ≠ a 2 + a 4
    clear * - a h8 hb26
    omega
  · exact h9
  · change a 2 + a 6 ≠ a 4 + a 5
    clear * - a hzero h5 hb37
    omega
  · exact hb38
  · change a 4 + a 8 ≠ a 6 + a 7
    clear * - a hstep5 hb26
    omega
  · exact hb27

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase41 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep3 : a 3 < a 4)
    (hstep5 : a 5 < a 6)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h8 : a 1 + a 8 ≠ a 2 + a 7)
    (h9 : a 2 + a 6 ≠ a 3 + a 5)
    (hb26 : a 4 + a 8 = a 5 + a 7)
    (hb27 : a 5 + a 8 ≠ a 6 + a 7)
    (hb37 : a 0 + a 4 ≠ a 1 + a 2) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (2, 4), (2, 5), (2,
    6), (3, 5), (3, 6), (3, 7), (3, 8), (4, 8), (5, 8), (6, 7), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (1, 3)), ((1, 5), (2, 4)), ((2, 6), (3,
    5)), ((3, 8), (6, 7)), ((4, 8), (6, 7)), ((5, 8), (6, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear * - a hzero h1
    omega
  · exact hb37
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · change a 1 + a 5 ≠ a 2 + a 4
    clear * - a h8 hb26
    omega
  · exact h9
  · change a 3 + a 8 ≠ a 6 + a 7
    clear * - a hstep3 hstep5 hb26
    omega
  · change a 4 + a 8 ≠ a 6 + a 7
    clear * - a hstep5 hb26
    omega
  · exact hb27

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase42 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep3 : a 3 < a 4)
    (hstep5 : a 5 < a 6)
    (hstep6 : a 6 < a 7)
    (h4 : a 1 + a 6 ≠ a 7)
    (h5 : a 1 + a 5 ≠ a 6)
    (h7 : a 1 + a 4 ≠ a 2 + a 3)
    (hb26 : a 4 + a 8 ≠ a 5 + a 7)
    (hb39 : a 3 + a 7 = a 4 + a 6)
    (hb40 : a 0 + a 4 = a 1 + a 2)
    (hb41 : a 2 + a 7 = a 3 + a 5) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (1, 5), (1, 6), (1, 7), (2,
    6), (2, 7), (3, 7), (4, 5), (4, 7), (4, 8), (5, 7), (5, 8), (6, 8), (7, 8)]
    [((0, 6), (1, 5)), ((0, 6), (4, 5)), ((0, 7), (1, 5)), ((0, 7), (1, 6)), ((0, 7), (2,
    6)), ((0, 7), (4, 5)), ((1, 6), (4, 5)), ((1, 7), (2, 6)), ((1, 7), (4, 5)), ((2, 6),
    (4, 5)), ((2, 7), (4, 5)), ((3, 7), (4, 5)), ((4, 8), (5, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 6 ≠ a 1 + a 5
    clear * - a hzero h5
    omega
  · change a 0 + a 6 ≠ a 4 + a 5
    clear hzero h4 h5 h7 hb26 hb39
    omega
  · change a 0 + a 7 ≠ a 1 + a 5
    clear * - a hstep3 hb40 hb41
    omega
  · change a 0 + a 7 ≠ a 1 + a 6
    clear * - a hzero h4
    omega
  · change a 0 + a 7 ≠ a 2 + a 6
    clear hzero hstep6 h4 h5 h7 hb26 hb39
    omega
  · change a 0 + a 7 ≠ a 4 + a 5
    clear hzero h4 h5 h7 hb26 hb39
    omega
  · change a 1 + a 6 ≠ a 4 + a 5
    clear * - a hstep1 hstep3 hstep6 hb41
    omega
  · change a 1 + a 7 ≠ a 2 + a 6
    clear * - a h7 hb39
    omega
  · change a 1 + a 7 ≠ a 4 + a 5
    clear * - a hstep1 hstep3 hb41
    omega
  · change a 2 + a 6 ≠ a 4 + a 5
    clear * - a hstep3 hstep6 hb41
    omega
  · change a 2 + a 7 ≠ a 4 + a 5
    clear * - a hstep3 hb41
    omega
  · change a 3 + a 7 ≠ a 4 + a 5
    clear * - a hstep5 hb39
    omega
  · exact hb26

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase43 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep5 : a 5 < a 6)
    (h2 : a 1 + a 3 ≠ a 4)
    (h5 : a 1 + a 5 ≠ a 6)
    (h7 : a 1 + a 4 ≠ a 2 + a 3)
    (h9 : a 2 + a 6 ≠ a 3 + a 5)
    (hb26 : a 4 + a 8 ≠ a 5 + a 7)
    (hb39 : a 3 + a 7 = a 4 + a 6)
    (hb40 : a 0 + a 4 = a 1 + a 2)
    (hb41 : a 2 + a 7 ≠ a 3 + a 5) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (1, 3), (1, 4), (2, 3), (2, 4), (2, 5), (2, 6), (2,
    7), (3, 5), (3, 7), (4, 5), (4, 7), (4, 8), (5, 7), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 4), (2, 3)), ((1, 4), (2, 3)), ((2, 6), (3, 5)), ((2, 6), (4,
    5)), ((2, 7), (3, 5)), ((2, 7), (4, 5)), ((3, 7), (4, 5)), ((4, 8), (5, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · change a 0 + a 4 ≠ a 2 + a 3
    clear * - a hstep1 hstep2 hb40
    omega
  · exact h7
  · exact h9
  · change a 2 + a 6 ≠ a 4 + a 5
    clear * - a hzero h5 hb40
    omega
  · exact hb41
  · change a 2 + a 7 ≠ a 4 + a 5
    clear * - a h9 hb39
    omega
  · change a 3 + a 7 ≠ a 4 + a 5
    clear * - a hstep5 hb39
    omega
  · exact hb26

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase44 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep4 : a 4 < a 5)
    (hstep5 : a 5 < a 6)
    (hstep7 : a 7 < a 8)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (hb39 : a 3 + a 7 = a 4 + a 6)
    (hb40 : a 0 + a 4 ≠ a 1 + a 2)
    (hb42 : a 1 + a 5 = a 2 + a 4)
    (hb43 : a 0 + a 4 = a 2 + a 3) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 7), (1, 2), (1, 3), (1, 4), (1, 5), (1,
    7), (2, 5), (2, 7), (3, 7), (4, 7), (4, 8), (5, 6), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (1, 3)), ((0, 5), (1, 2)), ((0, 5), (1,
    3)), ((0, 5), (1, 4)), ((0, 7), (1, 2)), ((0, 7), (1, 3)), ((0, 7), (1, 4)), ((0, 7),
    (1, 5)), ((0, 7), (2, 5)), ((0, 7), (5, 6)), ((1, 7), (2, 5)), ((1, 7), (5, 6)), ((2,
    7), (5, 6)), ((3, 7), (5, 6)), ((4, 7), (5, 6)), ((4, 8), (5, 6))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear * - a hzero h1
    omega
  · exact hb40
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · change a 0 + a 5 ≠ a 1 + a 2
    clear * - a hstep1 hstep2 hstep4 hb43
    omega
  · change a 0 + a 5 ≠ a 1 + a 3
    clear * - a hstep1 hstep4 hb43
    omega
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · change a 0 + a 7 ≠ a 1 + a 2
    clear hzero hstep7 h1 h2 h3 hb40 hb42
    omega
  · change a 0 + a 7 ≠ a 1 + a 3
    clear hzero hstep2 hstep7 h1 h2 h3 hb40 hb42
    omega
  · change a 0 + a 7 ≠ a 1 + a 4
    clear * - a hstep1 hstep4 hstep5 hb39 hb43
    omega
  · change a 0 + a 7 ≠ a 1 + a 5
    clear * - a hstep4 hstep5 hb39 hb42 hb43
    omega
  · change a 0 + a 7 ≠ a 2 + a 5
    clear * - a hstep5 hb39 hb43
    omega
  · change a 0 + a 7 ≠ a 5 + a 6
    clear * - a hstep0 hstep1 hstep2 hstep4 hb39
    omega
  · change a 1 + a 7 ≠ a 2 + a 5
    clear * - a hstep0 hstep5 hb39 hb43
    omega
  · change a 1 + a 7 ≠ a 5 + a 6
    clear * - a hstep1 hstep2 hstep4 hb39
    omega
  · change a 2 + a 7 ≠ a 5 + a 6
    clear * - a hstep2 hstep4 hb39
    omega
  · change a 3 + a 7 ≠ a 5 + a 6
    clear * - a hstep4 hb39
    omega
  · change a 4 + a 7 ≠ a 5 + a 6
    clear * - a hstep0 hb39 hb42 hb43
    omega
  · change a 4 + a 8 ≠ a 5 + a 6
    clear * - a hstep0 hstep7 hb39 hb42 hb43
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase45 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep3 : a 3 < a 4)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h7 : a 1 + a 4 ≠ a 2 + a 3)
    (h9 : a 2 + a 6 ≠ a 3 + a 5)
    (hb26 : a 4 + a 8 ≠ a 5 + a 7)
    (hb40 : a 0 + a 4 ≠ a 1 + a 2)
    (hb42 : a 1 + a 5 = a 2 + a 4)
    (hb43 : a 0 + a 4 ≠ a 2 + a 3) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 5), (2,
    6), (3, 5), (3, 6), (3, 7), (4, 7), (4, 8), (5, 7), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (1, 3)), ((0, 4), (2, 3)), ((1, 4), (2,
    3)), ((1, 5), (2, 3)), ((2, 6), (3, 5)), ((4, 8), (5, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear * - a hzero h1
    omega
  · exact hb40
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · exact hb43
  · exact h7
  · change a 1 + a 5 ≠ a 2 + a 3
    clear * - a hstep3 hb42
    omega
  · exact h9
  · exact hb26

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase46 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h9 : a 2 + a 6 ≠ a 3 + a 5)
    (hb26 : a 4 + a 8 ≠ a 5 + a 7)
    (hb40 : a 0 + a 4 ≠ a 1 + a 2)
    (hb42 : a 1 + a 5 ≠ a 2 + a 4) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (2, 4), (2, 5), (2,
    6), (3, 5), (3, 6), (3, 7), (4, 7), (4, 8), (5, 7), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (1, 3)), ((1, 5), (2, 4)), ((2, 6), (3,
    5)), ((4, 8), (5, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear * - a hzero h1
    omega
  · exact hb40
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · exact hb42
  · exact h9
  · exact hb26

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase47 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (h1 : a 1 + a 2 ≠ a 3)
    (h7 : a 1 + a 4 ≠ a 2 + a 3)
    (h9 : a 2 + a 6 ≠ a 3 + a 5)
    (hb26 : a 4 + a 8 ≠ a 5 + a 7)
    (hb39 : a 3 + a 7 ≠ a 4 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (2, 5), (2, 6), (3,
    5), (3, 6), (3, 7), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((1, 4), (2, 3)), ((2, 6), (3, 5)), ((3, 7), (4, 6)), ((4, 8), (5,
    7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear * - a hzero h1
    omega
  · exact h7
  · exact h9
  · exact hb39
  · exact hb26

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase48 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep5 : a 5 < a 6)
    (hstep6 : a 6 < a 7)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h7 : a 1 + a 4 ≠ a 2 + a 3)
    (h8 : a 1 + a 8 = a 2 + a 7)
    (h9 : a 2 + a 5 ≠ a 3 + a 4)
    (hb44 : a 0 + a 4 = a 1 + a 2)
    (hb45 : a 4 + a 8 = a 5 + a 7) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (1, 8), (2, 3), (2,
    5), (2, 6), (2, 8), (3, 7), (3, 8), (4, 7), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 4), (2, 3)), ((0, 5), (1, 3)), ((0, 5), (1, 4)), ((0, 5), (2,
    3)), ((1, 4), (2, 3)), ((1, 5), (2, 3)), ((1, 8), (2, 3)), ((1, 8), (2, 5)), ((1, 8),
    (2, 6)), ((1, 8), (3, 7)), ((1, 8), (4, 7)), ((2, 8), (3, 7)), ((2, 8), (4, 7)), ((3,
    8), (4, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · change a 0 + a 4 ≠ a 2 + a 3
    clear * - a hstep1 hstep2 hb44
    omega
  · change a 0 + a 5 ≠ a 1 + a 3
    clear * - a h9 hb44
    omega
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · change a 0 + a 5 ≠ a 2 + a 3
    clear * - a hstep2 h8 hb44 hb45
    omega
  · exact h7
  · change a 1 + a 5 ≠ a 2 + a 3
    clear * - a hstep3 h8 hb45
    omega
  · change a 1 + a 8 ≠ a 2 + a 3
    clear hzero hstep2 h2 h3 h7 h9 hb44
    omega
  · change a 1 + a 8 ≠ a 2 + a 5
    clear * - a hstep5 hstep6 h8
    omega
  · change a 1 + a 8 ≠ a 2 + a 6
    clear * - a hstep6 h8
    omega
  · change a 1 + a 8 ≠ a 3 + a 7
    clear * - a hstep2 h8
    omega
  · change a 1 + a 8 ≠ a 4 + a 7
    clear * - a hstep2 hstep3 h8
    omega
  · change a 2 + a 8 ≠ a 3 + a 7
    clear * - a h9 hb45
    omega
  · change a 2 + a 8 ≠ a 4 + a 7
    clear * - a hzero h3 hb44 hb45
    omega
  · change a 3 + a 8 ≠ a 4 + a 7
    clear * - a h7 h8
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase49 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h8 : a 1 + a 8 = a 2 + a 7)
    (h9 : a 2 + a 5 ≠ a 3 + a 4)
    (hb44 : a 0 + a 4 = a 1 + a 2)
    (hb46 : a 3 + a 8 = a 5 + a 7) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 4), (2, 5), (3,
    4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 7), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 5), (1, 3)), ((0, 5), (1, 4)), ((0, 5), (2, 4)), ((0, 5), (3,
    4)), ((1, 5), (2, 4)), ((1, 5), (3, 4)), ((2, 5), (3, 4)), ((3, 8), (4, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · change a 0 + a 5 ≠ a 1 + a 3
    clear * - a h9 hb44
    omega
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · change a 0 + a 5 ≠ a 2 + a 4
    clear hzero hstep0 hstep4 h2 h3 h9
    omega
  · change a 0 + a 5 ≠ a 3 + a 4
    clear hzero hstep0 hstep4 h2 h3 h9
    omega
  · change a 1 + a 5 ≠ a 2 + a 4
    clear * - a hstep3 h8 hb46
    omega
  · change a 1 + a 5 ≠ a 3 + a 4
    clear * - a hstep0 h8 hb44 hb46
    omega
  · exact h9
  · change a 3 + a 8 ≠ a 4 + a 7
    clear * - a hstep4 hb46
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase50 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (hstep5 : a 5 < a 6)
    (hstep6 : a 6 < a 7)
    (h2 : a 1 + a 3 ≠ a 4)
    (h7 : a 1 + a 4 ≠ a 2 + a 3)
    (h8 : a 1 + a 8 = a 2 + a 7)
    (hb44 : a 0 + a 4 = a 1 + a 2)
    (hb45 : a 4 + a 8 ≠ a 5 + a 7)
    (hb46 : a 3 + a 8 ≠ a 5 + a 7) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (1, 3), (1, 4), (1, 5), (1, 8), (2, 3), (2, 4), (2,
    5), (2, 6), (3, 7), (3, 8), (4, 7), (4, 8), (5, 7), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 4), (2, 3)), ((1, 4), (2, 3)), ((1, 5), (2, 3)), ((1, 5), (2,
    4)), ((1, 8), (2, 3)), ((1, 8), (2, 4)), ((1, 8), (2, 5)), ((1, 8), (2, 6)), ((1, 8),
    (3, 7)), ((1, 8), (4, 7)), ((1, 8), (5, 7)), ((3, 8), (4, 7)), ((3, 8), (5, 7)), ((4,
    8), (5, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · change a 0 + a 4 ≠ a 2 + a 3
    clear * - a hstep1 hstep2 hb44
    omega
  · exact h7
  · change a 1 + a 5 ≠ a 2 + a 3
    clear * - a h8 hb46
    omega
  · change a 1 + a 5 ≠ a 2 + a 4
    clear * - a h8 hb45
    omega
  · change a 1 + a 8 ≠ a 2 + a 3
    clear * - a hstep3 hstep4 hstep5 hstep6 h8
    omega
  · change a 1 + a 8 ≠ a 2 + a 4
    clear * - a hstep4 hstep5 hstep6 h8
    omega
  · change a 1 + a 8 ≠ a 2 + a 5
    clear * - a hstep5 hstep6 h8
    omega
  · change a 1 + a 8 ≠ a 2 + a 6
    clear * - a hstep6 h8
    omega
  · change a 1 + a 8 ≠ a 3 + a 7
    clear * - a hstep2 h8
    omega
  · change a 1 + a 8 ≠ a 4 + a 7
    clear * - a hstep2 hstep3 h8
    omega
  · change a 1 + a 8 ≠ a 5 + a 7
    clear * - a hstep2 hstep3 hstep4 h8
    omega
  · change a 3 + a 8 ≠ a 4 + a 7
    clear * - a h7 h8
    omega
  · exact hb46
  · exact hb45

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase51 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep5 : a 5 < a 6)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h8 : a 1 + a 8 = a 2 + a 7)
    (h9 : a 2 + a 5 ≠ a 3 + a 4)
    (hb44 : a 0 + a 4 ≠ a 1 + a 2)
    (hb47 : a 0 + a 4 = a 2 + a 3)
    (hb48 : a 4 + a 8 = a 5 + a 7) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (1, 8), (2,
    5), (2, 6), (2, 8), (3, 7), (3, 8), (4, 7), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (1, 3)), ((0, 5), (1, 2)), ((0, 5), (1,
    3)), ((0, 5), (1, 4)), ((1, 8), (2, 5)), ((1, 8), (2, 6)), ((1, 8), (3, 7)), ((1, 8),
    (4, 7)), ((2, 8), (3, 7)), ((2, 8), (4, 7)), ((3, 8), (4, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear * - a hzero h1
    omega
  · exact hb44
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · change a 0 + a 5 ≠ a 1 + a 2
    clear * - a hstep1 hstep2 h8 hb47 hb48
    omega
  · change a 0 + a 5 ≠ a 1 + a 3
    clear * - a hstep1 h8 hb47 hb48
    omega
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · change a 1 + a 8 ≠ a 2 + a 5
    clear * - a hstep5 hstep6 h8
    omega
  · change a 1 + a 8 ≠ a 2 + a 6
    clear * - a hstep6 h8
    omega
  · change a 1 + a 8 ≠ a 3 + a 7
    clear * - a hstep2 h8
    omega
  · change a 1 + a 8 ≠ a 4 + a 7
    clear * - a hstep0 hstep1 hstep2 h8 hb47
    omega
  · change a 2 + a 8 ≠ a 3 + a 7
    clear * - a h9 hb48
    omega
  · change a 2 + a 8 ≠ a 4 + a 7
    clear * - a hstep0 hstep2 h8 hb47
    omega
  · change a 3 + a 8 ≠ a 4 + a 7
    clear * - a hstep0 h8 hb47
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase52 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep4 : a 4 < a 5)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h4 : a 1 + a 6 ≠ a 7)
    (h8 : a 1 + a 8 = a 2 + a 7)
    (hb44 : a 0 + a 4 ≠ a 1 + a 2)
    (hb47 : a 0 + a 4 = a 2 + a 3)
    (hb48 : a 4 + a 8 ≠ a 5 + a 7) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (2, 4), (2, 5), (2,
    6), (3, 6), (3, 8), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (1, 3)), ((1, 5), (2, 4)), ((3, 8), (4,
    6)), ((3, 8), (4, 7)), ((3, 8), (5, 7)), ((4, 8), (5, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear * - a hzero h1
    omega
  · exact hb44
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · change a 1 + a 5 ≠ a 2 + a 4
    clear * - a h8 hb48
    omega
  · change a 3 + a 8 ≠ a 4 + a 6
    clear * - a hzero h4 h8 hb47
    omega
  · change a 3 + a 8 ≠ a 4 + a 7
    clear * - a hstep0 h8 hb47
    omega
  · change a 3 + a 8 ≠ a 5 + a 7
    clear hzero h1 h2 h4 hb44 hb48
    omega
  · exact hb48

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase53 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h7 : a 1 + a 4 ≠ a 2 + a 3)
    (h8 : a 1 + a 8 = a 2 + a 7)
    (h9 : a 2 + a 5 ≠ a 3 + a 4)
    (hb44 : a 0 + a 4 ≠ a 1 + a 2)
    (hb47 : a 0 + a 4 ≠ a 2 + a 3) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (2, 5), (3,
    4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 7), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (1, 3)), ((0, 4), (2, 3)), ((1, 4), (2,
    3)), ((2, 5), (3, 4)), ((3, 8), (4, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear * - a hzero h1
    omega
  · exact hb44
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · exact hb47
  · exact h7
  · exact h9
  · change a 3 + a 8 ≠ a 4 + a 7
    clear * - a h7 h8
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase54 (a : ℕ → ℕ) (A : Finset ℕ) (hcommon : ∀ d : ℕ, (∀ i : Fin 9, d ∣ a i.val) → d ∣ (1 : ℕ))
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep1 : a 1 < a 2)
    (h7 : a 1 + a 4 = a 2 + a 3)
    (h8 : a 1 + a 8 = a 2 + a 7)
    (hb49 : a 4 + a 8 = a 5 + a 7)
    (hb50 : a 5 + a 8 = a 6 + a 7)
    (hb51 : a 0 + a 4 = a 1 + a 2)
    (hb52 : a 0 + a 6 = a 1 + a 3)
    (hb53 : a 1 + a 7 = a 2 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  exfalso
  apply oma_freiman_size9_complement_impossible_scale (d := a 2 - a 1) hcommon hbig
  · intro i
    fin_cases i
    · refine ⟨0, ?_⟩
      change a 0 = (a 2 - a 1) * 0
      clear * - a hzero hstep1
      omega
    · refine ⟨3, ?_⟩
      change a 1 = (a 2 - a 1) * 3
      clear hbig hb51 hb53
      omega
    · refine ⟨4, ?_⟩
      change a 2 = (a 2 - a 1) * 4
      clear hbig hb51 hb53
      omega
    · refine ⟨6, ?_⟩
      change a 3 = (a 2 - a 1) * 6
      clear hbig hb53
      omega
    · refine ⟨7, ?_⟩
      change a 4 = (a 2 - a 1) * 7
      clear hbig hb53
      omega
    · refine ⟨8, ?_⟩
      change a 5 = (a 2 - a 1) * 8
      clear hbig hb53
      omega
    · refine ⟨9, ?_⟩
      change a 6 = (a 2 - a 1) * 9
      clear hbig hb53
      omega
    · refine ⟨10, ?_⟩
      change a 7 = (a 2 - a 1) * 10
      clear hbig
      omega
    · refine ⟨11, ?_⟩
      change a 8 = (a 2 - a 1) * 11
      clear hbig
      omega
  · change a 8 ≤ 15 * (a 2 - a 1)
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase55 (a : ℕ → ℕ) (A : Finset ℕ) (hcommon : ∀ d : ℕ, (∀ i : Fin 9, d ∣ a i.val) → d ∣ (1 : ℕ))
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep1 : a 1 < a 2)
    (h7 : a 1 + a 4 = a 2 + a 3)
    (h8 : a 1 + a 8 = a 2 + a 7)
    (hb49 : a 4 + a 8 = a 5 + a 7)
    (hb50 : a 5 + a 8 = a 6 + a 7)
    (hb51 : a 0 + a 4 = a 1 + a 2)
    (hb52 : a 0 + a 6 = a 1 + a 3)
    (hb54 : a 2 + a 8 = a 4 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  exfalso
  apply oma_freiman_size9_complement_impossible_scale (d := a 2 - a 1) hcommon hbig
  · intro i
    fin_cases i
    · refine ⟨0, ?_⟩
      change a 0 = (a 2 - a 1) * 0
      clear * - a hzero hstep1
      omega
    · refine ⟨3, ?_⟩
      change a 1 = (a 2 - a 1) * 3
      clear hbig hb51 hb54
      omega
    · refine ⟨4, ?_⟩
      change a 2 = (a 2 - a 1) * 4
      clear hbig hb51 hb54
      omega
    · refine ⟨6, ?_⟩
      change a 3 = (a 2 - a 1) * 6
      clear hbig hb54
      omega
    · refine ⟨7, ?_⟩
      change a 4 = (a 2 - a 1) * 7
      clear hbig hb54
      omega
    · refine ⟨8, ?_⟩
      change a 5 = (a 2 - a 1) * 8
      clear hbig hb54
      omega
    · refine ⟨9, ?_⟩
      change a 6 = (a 2 - a 1) * 9
      clear hbig hb54
      omega
    · refine ⟨11, ?_⟩
      change a 7 = (a 2 - a 1) * 11
      clear hbig
      omega
    · refine ⟨12, ?_⟩
      change a 8 = (a 2 - a 1) * 12
      clear hbig
      omega
  · change a 8 ≤ 15 * (a 2 - a 1)
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase56 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep1 : a 1 < a 2)
    (hstep6 : a 6 < a 7)
    (h3 : a 1 + a 4 ≠ a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (h5 : a 1 + a 5 ≠ a 6)
    (h7 : a 1 + a 4 = a 2 + a 3)
    (h8 : a 1 + a 8 = a 2 + a 7)
    (hb49 : a 4 + a 8 = a 5 + a 7)
    (hb50 : a 5 + a 8 = a 6 + a 7)
    (hb51 : a 0 + a 4 = a 1 + a 2)
    (hb52 : a 0 + a 6 = a 1 + a 3)
    (hb53 : a 1 + a 7 ≠ a 2 + a 6)
    (hb54 : a 2 + a 8 ≠ a 4 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 4), (1, 5), (1, 6), (1, 8), (2,
    6), (2, 8), (3, 5), (3, 7), (3, 8), (4, 6), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 5), (1, 4)), ((0, 6), (1, 4)), ((0, 6), (1, 5)), ((0, 6), (3, 5)), ((1, 6), (3,
    5)), ((1, 8), (2, 6)), ((1, 8), (3, 5)), ((1, 8), (3, 7)), ((1, 8), (4, 6)), ((2, 6),
    (3, 5)), ((2, 8), (3, 5)), ((2, 8), (3, 7)), ((2, 8), (4, 6)), ((3, 7), (4, 6)), ((3,
    8), (4, 6))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · change a 0 + a 6 ≠ a 1 + a 4
    clear * - a hstep1 h7 hb52
    omega
  · change a 0 + a 6 ≠ a 1 + a 5
    clear * - a hzero h5
    omega
  · change a 0 + a 6 ≠ a 3 + a 5
    clear hzero hstep1 hstep6 h3 h4 h5 hb53 hb54
    omega
  · change a 1 + a 6 ≠ a 3 + a 5
    clear hzero hstep1 hstep6 h3 h4 h5 hb53 hb54
    omega
  · change a 1 + a 8 ≠ a 2 + a 6
    clear * - a hstep6 h8
    omega
  · change a 1 + a 8 ≠ a 3 + a 5
    clear * - a hb49 hb51 hb52 hb53
    omega
  · change a 1 + a 8 ≠ a 3 + a 7
    clear hzero hstep1 hstep6 h3 h4 h5 hb53 hb54
    omega
  · change a 1 + a 8 ≠ a 4 + a 6
    clear * - a hzero h4 h8 hb51
    omega
  · change a 2 + a 6 ≠ a 3 + a 5
    clear hzero hstep1 hstep6 h3 h4 h5 hb53 hb54
    omega
  · change a 2 + a 8 ≠ a 3 + a 5
    clear * - a hstep6 hb49 hb51 hb52
    omega
  · change a 2 + a 8 ≠ a 3 + a 7
    clear hzero hstep1 hstep6 h3 h4 h5 hb53 hb54
    omega
  · exact hb54
  · change a 3 + a 7 ≠ a 4 + a 6
    clear * - a h7 hb53
    omega
  · change a 3 + a 8 ≠ a 4 + a 6
    clear * - a hstep6 h7 h8
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase57 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep2 : a 2 < a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h5 : a 1 + a 5 ≠ a 6)
    (h7 : a 1 + a 4 = a 2 + a 3)
    (h8 : a 1 + a 8 = a 2 + a 7)
    (h9 : a 2 + a 5 ≠ a 3 + a 4)
    (hb49 : a 4 + a 8 = a 5 + a 7)
    (hb50 : a 5 + a 8 = a 6 + a 7)
    (hb51 : a 0 + a 4 = a 1 + a 2)
    (hb52 : a 0 + a 6 ≠ a 1 + a 3) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2,
    6), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 5), (1, 3)), ((0, 5), (1, 4)), ((0, 5), (3, 4)), ((0, 6), (1,
    3)), ((0, 6), (1, 4)), ((0, 6), (1, 5)), ((0, 6), (3, 4)), ((0, 6), (3, 5)), ((1, 5),
    (3, 4)), ((1, 6), (3, 4)), ((1, 6), (3, 5)), ((2, 6), (3, 4)), ((2, 6), (3, 5))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · change a 0 + a 5 ≠ a 1 + a 3
    clear * - a h9 hb51
    omega
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · change a 0 + a 5 ≠ a 3 + a 4
    clear * - a hstep0 hstep2 h8 hb49
    omega
  · exact hb52
  · change a 0 + a 6 ≠ a 1 + a 4
    clear * - a h7 h8 h9 hb50 hb51
    omega
  · change a 0 + a 6 ≠ a 1 + a 5
    clear * - a hzero h5
    omega
  · change a 0 + a 6 ≠ a 3 + a 4
    clear hzero hstep0 h2 h3 h5 h9 hb52
    omega
  · change a 0 + a 6 ≠ a 3 + a 5
    clear * - a hstep0 hstep2 h8 hb50
    omega
  · change a 1 + a 5 ≠ a 3 + a 4
    clear * - a hstep2 h8 hb49
    omega
  · change a 1 + a 6 ≠ a 3 + a 4
    clear * - a h8 h9 hb50
    omega
  · change a 1 + a 6 ≠ a 3 + a 5
    clear * - a hstep2 h8 hb50
    omega
  · change a 2 + a 6 ≠ a 3 + a 4
    clear * - a hb51 hb52
    omega
  · change a 2 + a 6 ≠ a 3 + a 5
    clear * - a h9 hb49 hb50
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase58 (a : ℕ → ℕ) (A : Finset ℕ) (hcommon : ∀ d : ℕ, (∀ i : Fin 9, d ∣ a i.val) → d ∣ (1 : ℕ))
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep1 : a 1 < a 2)
    (h7 : a 1 + a 4 = a 2 + a 3)
    (h8 : a 1 + a 8 = a 2 + a 7)
    (hb49 : a 4 + a 8 = a 5 + a 7)
    (hb50 : a 5 + a 8 = a 6 + a 7)
    (hb55 : a 3 + a 7 = a 4 + a 6)
    (hb56 : a 0 + a 5 = a 1 + a 2)
    (hb57 : a 0 + a 7 = a 1 + a 3) :
    20 ≤ (restrictedSumset A).card := by
  exfalso
  apply oma_freiman_size9_complement_impossible_scale (d := a 2 - a 1) hcommon hbig
  · intro i
    fin_cases i
    · refine ⟨0, ?_⟩
      change a 0 = (a 2 - a 1) * 0
      clear * - a hzero hstep1
      omega
    · refine ⟨4, ?_⟩
      change a 1 = (a 2 - a 1) * 4
      clear hbig hb56
      omega
    · refine ⟨5, ?_⟩
      change a 2 = (a 2 - a 1) * 5
      clear hbig hb56
      omega
    · refine ⟨7, ?_⟩
      change a 3 = (a 2 - a 1) * 7
      clear hbig
      omega
    · refine ⟨8, ?_⟩
      change a 4 = (a 2 - a 1) * 8
      clear hbig
      omega
    · refine ⟨9, ?_⟩
      change a 5 = (a 2 - a 1) * 9
      clear hbig
      omega
    · refine ⟨10, ?_⟩
      change a 6 = (a 2 - a 1) * 10
      clear hbig
      omega
    · refine ⟨11, ?_⟩
      change a 7 = (a 2 - a 1) * 11
      clear hbig
      omega
    · refine ⟨12, ?_⟩
      change a 8 = (a 2 - a 1) * 12
      clear hbig
      omega
  · change a 8 ≤ 15 * (a 2 - a 1)
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase59 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep2 : a 2 < a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (h5 : a 1 + a 5 ≠ a 6)
    (h7 : a 1 + a 4 = a 2 + a 3)
    (h8 : a 1 + a 8 = a 2 + a 7)
    (h9 : a 2 + a 5 ≠ a 3 + a 4)
    (hb49 : a 4 + a 8 = a 5 + a 7)
    (hb50 : a 5 + a 8 = a 6 + a 7)
    (hb55 : a 3 + a 7 = a 4 + a 6)
    (hb56 : a 0 + a 5 = a 1 + a 2)
    (hb57 : a 0 + a 7 ≠ a 1 + a 3) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (1, 3), (1, 4), (1, 5), (1,
    6), (1, 7), (3, 4), (3, 6), (3, 7), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 5), (1, 3)), ((0, 5), (1, 4)), ((0, 5), (3, 4)), ((0, 6), (1,
    3)), ((0, 6), (1, 4)), ((0, 6), (1, 5)), ((0, 6), (3, 4)), ((0, 7), (1, 3)), ((0, 7),
    (1, 4)), ((0, 7), (1, 5)), ((0, 7), (1, 6)), ((0, 7), (3, 4)), ((0, 7), (3, 6)), ((1,
    5), (3, 4)), ((1, 6), (3, 4)), ((1, 7), (3, 4)), ((1, 7), (3, 6))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · change a 0 + a 5 ≠ a 1 + a 3
    clear * - a hstep2 hb56
    omega
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · change a 0 + a 5 ≠ a 3 + a 4
    clear * - a hstep0 hstep2 h8 hb49
    omega
  · change a 0 + a 6 ≠ a 1 + a 3
    clear * - a h9 hb49 hb50 hb56
    omega
  · change a 0 + a 6 ≠ a 1 + a 4
    clear * - a hstep2 h7 h8 hb50 hb56
    omega
  · change a 0 + a 6 ≠ a 1 + a 5
    clear * - a hzero h5
    omega
  · change a 0 + a 6 ≠ a 3 + a 4
    clear hzero h2 h3 h4 h5 h9 hb55 hb57
    omega
  · exact hb57
  · change a 0 + a 7 ≠ a 1 + a 4
    clear * - a h9 hb49 hb50 hb55 hb56
    omega
  · change a 0 + a 7 ≠ a 1 + a 5
    clear * - a hstep2 hb49 hb50 hb55 hb56
    omega
  · change a 0 + a 7 ≠ a 1 + a 6
    clear * - a hzero h4
    omega
  · change a 0 + a 7 ≠ a 3 + a 4
    clear * - a hstep2 h8 hb50 hb55 hb56
    omega
  · change a 0 + a 7 ≠ a 3 + a 6
    clear * - a hstep0 hstep2 h7 hb55
    omega
  · change a 1 + a 5 ≠ a 3 + a 4
    clear * - a hstep2 h8 hb49
    omega
  · change a 1 + a 6 ≠ a 3 + a 4
    clear * - a h8 h9 hb50
    omega
  · change a 1 + a 7 ≠ a 3 + a 4
    clear * - a h8 hb49 hb56 hb57
    omega
  · change a 1 + a 7 ≠ a 3 + a 6
    clear * - a hstep2 h7 hb55
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase60 (a : ℕ → ℕ) (A : Finset ℕ) (hcommon : ∀ d : ℕ, (∀ i : Fin 9, d ∣ a i.val) → d ∣ (1 : ℕ))
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep1 : a 1 < a 2)
    (h7 : a 1 + a 4 = a 2 + a 3)
    (h8 : a 1 + a 8 = a 2 + a 7)
    (hb49 : a 4 + a 8 = a 5 + a 7)
    (hb50 : a 5 + a 8 = a 6 + a 7)
    (hb55 : a 3 + a 7 = a 4 + a 6)
    (hb58 : a 0 + a 5 = a 1 + a 3)
    (hb59 : a 1 + a 8 = a 3 + a 4) :
    20 ≤ (restrictedSumset A).card := by
  exfalso
  apply oma_freiman_size9_complement_impossible_scale (d := a 2 - a 1) hcommon hbig
  · intro i
    fin_cases i
    · refine ⟨0, ?_⟩
      change a 0 = (a 2 - a 1) * 0
      clear * - a hzero hstep1
      omega
    · refine ⟨2, ?_⟩
      change a 1 = (a 2 - a 1) * 2
      clear hbig hb50 hb55 hb59
      omega
    · refine ⟨3, ?_⟩
      change a 2 = (a 2 - a 1) * 3
      clear hbig hb50 hb55 hb59
      omega
    · refine ⟨6, ?_⟩
      change a 3 = (a 2 - a 1) * 6
      clear hbig
      omega
    · refine ⟨7, ?_⟩
      change a 4 = (a 2 - a 1) * 7
      clear hbig
      omega
    · refine ⟨8, ?_⟩
      change a 5 = (a 2 - a 1) * 8
      clear hbig
      omega
    · refine ⟨9, ?_⟩
      change a 6 = (a 2 - a 1) * 9
      clear hbig
      omega
    · refine ⟨10, ?_⟩
      change a 7 = (a 2 - a 1) * 10
      clear hbig
      omega
    · refine ⟨11, ?_⟩
      change a 8 = (a 2 - a 1) * 11
      clear hbig
      omega
  · change a 8 ≤ 15 * (a 2 - a 1)
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase61 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep2 : a 2 < a 3)
    (h1 : a 1 + a 2 ≠ a 3)
    (h6 : a 1 + a 7 ≠ a 8)
    (h7 : a 1 + a 4 = a 2 + a 3)
    (h8 : a 1 + a 8 = a 2 + a 7)
    (hb49 : a 4 + a 8 = a 5 + a 7)
    (hb50 : a 5 + a 8 = a 6 + a 7)
    (hb51 : a 0 + a 4 ≠ a 1 + a 2)
    (hb55 : a 3 + a 7 = a 4 + a 6)
    (hb56 : a 0 + a 5 ≠ a 1 + a 2)
    (hb58 : a 0 + a 5 = a 1 + a 3)
    (hb59 : a 1 + a 8 ≠ a 3 + a 4) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (1, 2), (1, 7), (1,
    8), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 5), (1, 2)), ((0, 6), (1, 2)), ((0, 6), (3,
    5)), ((0, 7), (1, 2)), ((0, 7), (3, 5)), ((0, 7), (3, 6)), ((0, 8), (1, 2)), ((0, 8),
    (1, 7)), ((0, 8), (3, 5)), ((0, 8), (3, 6)), ((0, 8), (3, 7)), ((1, 7), (3, 5)), ((1,
    7), (3, 6)), ((1, 8), (3, 5)), ((1, 8), (3, 6)), ((1, 8), (3, 7)), ((2, 8), (3, 5)),
    ((2, 8), (3, 6)), ((2, 8), (3, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear * - a hzero h1
    omega
  · exact hb51
  · exact hb56
  · change a 0 + a 6 ≠ a 1 + a 2
    clear hzero h1 h6 hb51 hb55 hb56 hb59
    omega
  · change a 0 + a 6 ≠ a 3 + a 5
    clear * - a hstep0 hstep2 h8 hb50
    omega
  · change a 0 + a 7 ≠ a 1 + a 2
    clear hzero h1 h6 h7 h8 hb51 hb56 hb59
    omega
  · change a 0 + a 7 ≠ a 3 + a 5
    clear hzero h1 h6 hb51 hb56 hb59
    omega
  · change a 0 + a 7 ≠ a 3 + a 6
    clear * - a hstep0 hstep2 h7 hb55
    omega
  · change a 0 + a 8 ≠ a 1 + a 2
    clear hzero h1 h6 hb51 hb56 hb59
    omega
  · change a 0 + a 8 ≠ a 1 + a 7
    clear * - a hzero h6
    omega
  · change a 0 + a 8 ≠ a 3 + a 5
    clear * - a hstep2 h8 hb49 hb50 hb55 hb58
    omega
  · change a 0 + a 8 ≠ a 3 + a 6
    clear hzero h1 h6 hb50 hb51 hb56 hb59
    omega
  · change a 0 + a 8 ≠ a 3 + a 7
    clear * - a hstep0 hstep2 h8
    omega
  · change a 1 + a 7 ≠ a 3 + a 5
    clear * - a h7 hb49 hb50 hb51 hb55 hb58
    omega
  · change a 1 + a 7 ≠ a 3 + a 6
    clear * - a hstep2 h7 hb55
    omega
  · change a 1 + a 8 ≠ a 3 + a 5
    clear hstep0 hstep2 h6 h7 hb51 hb56 hb59
    omega
  · change a 1 + a 8 ≠ a 3 + a 6
    clear * - a h7 hb49 hb51 hb55 hb58
    omega
  · change a 1 + a 8 ≠ a 3 + a 7
    clear * - a hstep2 h8
    omega
  · change a 2 + a 8 ≠ a 3 + a 5
    clear * - a h8 hb49 hb59
    omega
  · change a 2 + a 8 ≠ a 3 + a 6
    clear * - a hzero h1 hb49 hb55 hb58
    omega
  · change a 2 + a 8 ≠ a 3 + a 7
    clear * - a hb49 hb51 hb58
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase62 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (h5 : a 1 + a 5 ≠ a 6)
    (h7 : a 1 + a 4 = a 2 + a 3)
    (h8 : a 1 + a 8 = a 2 + a 7)
    (hb49 : a 4 + a 8 = a 5 + a 7)
    (hb50 : a 5 + a 8 = a 6 + a 7)
    (hb51 : a 0 + a 4 ≠ a 1 + a 2)
    (hb55 : a 3 + a 7 = a 4 + a 6)
    (hb56 : a 0 + a 5 ≠ a 1 + a 2)
    (hb58 : a 0 + a 5 ≠ a 1 + a 3)
    (hb60 : a 1 + a 7 = a 3 + a 4) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (1, 3), (1, 4), (1, 5), (1,
    6), (1, 7), (1, 8), (2, 8), (3, 7), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 5), (1, 3)), ((0, 5), (1, 4)), ((0, 6), (1, 3)), ((0, 6), (1,
    4)), ((0, 6), (1, 5)), ((0, 7), (1, 3)), ((0, 7), (1, 4)), ((0, 7), (1, 5)), ((0, 7),
    (1, 6)), ((1, 8), (3, 7)), ((2, 8), (3, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · exact hb58
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · change a 0 + a 6 ≠ a 1 + a 3
    clear * - a h7 hb51 hb55 hb60
    omega
  · change a 0 + a 6 ≠ a 1 + a 4
    clear * - a h7 h8 hb50 hb58
    omega
  · change a 0 + a 6 ≠ a 1 + a 5
    clear * - a hzero h5
    omega
  · change a 0 + a 7 ≠ a 1 + a 3
    clear * - a h8 hb49 hb56 hb60
    omega
  · change a 0 + a 7 ≠ a 1 + a 4
    clear * - a h7 hb51 hb60
    omega
  · change a 0 + a 7 ≠ a 1 + a 5
    clear * - a hb49 hb50 hb55 hb58
    omega
  · change a 0 + a 7 ≠ a 1 + a 6
    clear * - a hzero h4
    omega
  · change a 1 + a 8 ≠ a 3 + a 7
    clear hzero h2 h3 h4 h5 hb51 hb56 hb58
    omega
  · change a 2 + a 8 ≠ a 3 + a 7
    clear hzero h2 h3 h4 h5 hb51 hb56 hb58
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase63 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep2 : a 2 < a 3)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h7 : a 1 + a 4 = a 2 + a 3)
    (h8 : a 1 + a 8 = a 2 + a 7)
    (h9 : a 2 + a 5 ≠ a 3 + a 4)
    (hb49 : a 4 + a 8 = a 5 + a 7)
    (hb50 : a 5 + a 8 = a 6 + a 7)
    (hb51 : a 0 + a 4 ≠ a 1 + a 2)
    (hb55 : a 3 + a 7 = a 4 + a 6)
    (hb56 : a 0 + a 5 ≠ a 1 + a 2)
    (hb58 : a 0 + a 5 ≠ a 1 + a 3)
    (hb60 : a 1 + a 7 ≠ a 3 + a 4) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1,
    7), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (1, 3)), ((0, 5), (1, 2)), ((0, 5), (1,
    3)), ((0, 5), (1, 4)), ((0, 5), (3, 4)), ((1, 5), (3, 4)), ((1, 6), (3, 4)), ((1, 6),
    (3, 5)), ((1, 7), (3, 4)), ((1, 7), (3, 5)), ((1, 7), (3, 6))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear * - a hzero h1
    omega
  · exact hb51
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · exact hb56
  · exact hb58
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · change a 0 + a 5 ≠ a 3 + a 4
    clear * - a hstep0 hstep2 h8 hb49
    omega
  · change a 1 + a 5 ≠ a 3 + a 4
    clear * - a hstep2 h8 hb49
    omega
  · change a 1 + a 6 ≠ a 3 + a 4
    clear * - a h8 h9 hb50
    omega
  · change a 1 + a 6 ≠ a 3 + a 5
    clear * - a hstep2 h8 hb50
    omega
  · exact hb60
  · change a 1 + a 7 ≠ a 3 + a 5
    clear * - a h7 h9 hb49 hb50 hb55
    omega
  · change a 1 + a 7 ≠ a 3 + a 6
    clear * - a hstep2 h7 hb55
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase64 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h5 : a 1 + a 5 ≠ a 6)
    (h7 : a 1 + a 4 = a 2 + a 3)
    (h8 : a 1 + a 8 = a 2 + a 7)
    (h9 : a 2 + a 5 ≠ a 3 + a 4)
    (hb49 : a 4 + a 8 = a 5 + a 7)
    (hb50 : a 5 + a 8 = a 6 + a 7)
    (hb55 : a 3 + a 7 ≠ a 4 + a 6)
    (hb61 : a 3 + a 7 = a 5 + a 6)
    (hb62 : a 0 + a 5 = a 1 + a 2) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (1,
    7), (1, 8), (2, 6), (3, 7), (3, 8), (4, 6), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 5), (1, 3)), ((0, 5), (1, 4)), ((0, 6), (1, 3)), ((0, 6), (1,
    4)), ((0, 6), (1, 5)), ((1, 7), (2, 6)), ((1, 7), (4, 6)), ((1, 8), (2, 6)), ((1, 8),
    (3, 7)), ((1, 8), (4, 6)), ((3, 7), (4, 6)), ((3, 8), (4, 6))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · change a 0 + a 5 ≠ a 1 + a 3
    clear * - a hstep2 hb62
    omega
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · change a 0 + a 6 ≠ a 1 + a 3
    clear * - a h9 hb49 hb50 hb62
    omega
  · change a 0 + a 6 ≠ a 1 + a 4
    clear * - a hstep2 h7 h8 hb50 hb62
    omega
  · change a 0 + a 6 ≠ a 1 + a 5
    clear * - a hzero h5
    omega
  · change a 1 + a 7 ≠ a 2 + a 6
    clear * - a hstep1 h7 h8 hb49 hb61
    omega
  · change a 1 + a 7 ≠ a 4 + a 6
    clear * - a hstep2 h8 hb49 hb61
    omega
  · change a 1 + a 8 ≠ a 2 + a 6
    clear * - a hstep1 h7 h8 hb49 hb61
    omega
  · change a 1 + a 8 ≠ a 3 + a 7
    clear * - a hstep2 h8
    omega
  · change a 1 + a 8 ≠ a 4 + a 6
    clear * - a h8 h9 hb61
    omega
  · exact hb55
  · change a 3 + a 8 ≠ a 4 + a 6
    clear * - a hstep1 h8 hb49 hb61
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase65 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (h7 : a 1 + a 4 = a 2 + a 3)
    (h8 : a 1 + a 8 = a 2 + a 7)
    (h9 : a 2 + a 5 ≠ a 3 + a 4)
    (hb49 : a 4 + a 8 = a 5 + a 7)
    (hb51 : a 0 + a 4 ≠ a 1 + a 2)
    (hb55 : a 3 + a 7 ≠ a 4 + a 6)
    (hb61 : a 3 + a 7 = a 5 + a 6)
    (hb62 : a 0 + a 5 ≠ a 1 + a 2) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1,
    7), (1, 8), (2, 6), (3, 7), (3, 8), (4, 6), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (1, 3)), ((0, 5), (1, 2)), ((0, 5), (1,
    3)), ((0, 5), (1, 4)), ((1, 7), (2, 6)), ((1, 7), (4, 6)), ((1, 8), (2, 6)), ((1, 8),
    (3, 7)), ((1, 8), (4, 6)), ((3, 7), (4, 6)), ((3, 8), (4, 6))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear * - a hzero h1
    omega
  · exact hb51
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · exact hb62
  · change a 0 + a 5 ≠ a 1 + a 3
    clear * - a hzero h4 hb61
    omega
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · change a 1 + a 7 ≠ a 2 + a 6
    clear * - a hstep1 h7 h8 hb49 hb61
    omega
  · change a 1 + a 7 ≠ a 4 + a 6
    clear * - a hstep2 h8 hb49 hb61
    omega
  · change a 1 + a 8 ≠ a 2 + a 6
    clear * - a hstep1 h7 h8 hb49 hb61
    omega
  · change a 1 + a 8 ≠ a 3 + a 7
    clear * - a hstep2 h8
    omega
  · change a 1 + a 8 ≠ a 4 + a 6
    clear * - a h8 h9 hb61
    omega
  · exact hb55
  · change a 3 + a 8 ≠ a 4 + a 6
    clear * - a hstep1 h8 hb49 hb61
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase66 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep2 : a 2 < a 3)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h7 : a 1 + a 4 = a 2 + a 3)
    (h8 : a 1 + a 8 = a 2 + a 7)
    (h9 : a 2 + a 5 ≠ a 3 + a 4)
    (hb49 : a 4 + a 8 = a 5 + a 7)
    (hb50 : a 5 + a 8 = a 6 + a 7)
    (hb51 : a 0 + a 4 ≠ a 1 + a 2)
    (hb55 : a 3 + a 7 ≠ a 4 + a 6)
    (hb61 : a 3 + a 7 ≠ a 5 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (2, 6), (3,
    5), (3, 6), (3, 7), (3, 8), (4, 6), (4, 8), (5, 6), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (1, 3)), ((1, 6), (3, 5)), ((2, 6), (3,
    5)), ((3, 7), (4, 6)), ((3, 7), (5, 6)), ((3, 8), (4, 6)), ((3, 8), (5, 6)), ((4, 8),
    (5, 6))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear * - a hzero h1
    omega
  · exact hb51
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · change a 1 + a 6 ≠ a 3 + a 5
    clear * - a hstep2 h8 hb50
    omega
  · change a 2 + a 6 ≠ a 3 + a 5
    clear * - a h9 hb49 hb50
    omega
  · exact hb55
  · exact hb61
  · change a 3 + a 8 ≠ a 4 + a 6
    clear * - a hstep6 h7 h8
    omega
  · change a 3 + a 8 ≠ a 5 + a 6
    clear * - a hb49 hb55
    omega
  · change a 4 + a 8 ≠ a 5 + a 6
    clear * - a hstep6 hb49
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase67 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep5 : a 5 < a 6)
    (hstep6 : a 6 < a 7)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h7 : a 1 + a 4 = a 2 + a 3)
    (h8 : a 1 + a 8 = a 2 + a 7)
    (h9 : a 2 + a 5 ≠ a 3 + a 4)
    (hb49 : a 4 + a 8 = a 5 + a 7)
    (hb50 : a 5 + a 8 ≠ a 6 + a 7)
    (hb63 : a 0 + a 4 = a 1 + a 2) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 5), (3, 4), (3,
    5), (3, 6), (3, 8), (4, 5), (4, 6), (4, 8), (5, 8), (6, 7), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 5), (1, 3)), ((0, 5), (1, 4)), ((0, 5), (3, 4)), ((1, 5), (3,
    4)), ((2, 5), (3, 4)), ((3, 6), (4, 5)), ((3, 8), (4, 5)), ((3, 8), (4, 6)), ((3, 8),
    (6, 7)), ((4, 8), (6, 7)), ((5, 8), (6, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · change a 0 + a 5 ≠ a 1 + a 3
    clear * - a h9 hb63
    omega
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · change a 0 + a 5 ≠ a 3 + a 4
    clear * - a hstep0 hstep2 h8 hb49
    omega
  · change a 1 + a 5 ≠ a 3 + a 4
    clear * - a hstep2 h8 hb49
    omega
  · exact h9
  · change a 3 + a 6 ≠ a 4 + a 5
    clear * - a h7 h8 hb50
    omega
  · change a 3 + a 8 ≠ a 4 + a 5
    clear * - a hstep5 hstep6 h7 h8
    omega
  · change a 3 + a 8 ≠ a 4 + a 6
    clear * - a hstep6 h7 h8
    omega
  · change a 3 + a 8 ≠ a 6 + a 7
    clear * - a hstep1 hstep5 h7 hb49
    omega
  · change a 4 + a 8 ≠ a 6 + a 7
    clear * - a hstep5 hb49
    omega
  · exact hb50

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase68 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep5 : a 5 < a 6)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h7 : a 1 + a 4 = a 2 + a 3)
    (h8 : a 1 + a 8 = a 2 + a 7)
    (h9 : a 2 + a 5 ≠ a 3 + a 4)
    (hb49 : a 4 + a 8 = a 5 + a 7)
    (hb50 : a 5 + a 8 ≠ a 6 + a 7)
    (hb63 : a 0 + a 4 ≠ a 1 + a 2) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 8), (2,
    5), (2, 6), (2, 8), (3, 7), (3, 8), (4, 8), (5, 8), (6, 7), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (1, 3)), ((1, 6), (2, 5)), ((1, 8), (2,
    5)), ((1, 8), (2, 6)), ((1, 8), (3, 7)), ((1, 8), (6, 7)), ((2, 8), (3, 7)), ((2, 8),
    (6, 7)), ((3, 8), (6, 7)), ((4, 8), (6, 7)), ((5, 8), (6, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear * - a hzero h1
    omega
  · exact hb63
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · change a 1 + a 6 ≠ a 2 + a 5
    clear * - a h8 hb50
    omega
  · change a 1 + a 8 ≠ a 2 + a 5
    clear * - a hstep5 hstep6 h8
    omega
  · change a 1 + a 8 ≠ a 2 + a 6
    clear * - a hstep6 h8
    omega
  · change a 1 + a 8 ≠ a 3 + a 7
    clear * - a hstep2 h8
    omega
  · change a 1 + a 8 ≠ a 6 + a 7
    clear hzero hstep6 h1 h2 h8 h9 hb50 hb63
    omega
  · change a 2 + a 8 ≠ a 3 + a 7
    clear * - a h9 hb49
    omega
  · change a 2 + a 8 ≠ a 6 + a 7
    clear hzero hstep6 h1 h2 h8 h9 hb50 hb63
    omega
  · change a 3 + a 8 ≠ a 6 + a 7
    clear * - a hstep1 hstep5 h7 hb49
    omega
  · change a 4 + a 8 ≠ a 6 + a 7
    clear * - a hstep5 hb49
    omega
  · exact hb50

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase69 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep5 : a 5 < a 6)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h7 : a 1 + a 4 = a 2 + a 3)
    (h8 : a 1 + a 8 = a 2 + a 7)
    (h9 : a 2 + a 5 ≠ a 3 + a 4)
    (hb49 : a 4 + a 8 ≠ a 5 + a 7)
    (hb64 : a 0 + a 4 = a 1 + a 2)
    (hb65 : a 3 + a 7 = a 4 + a 6)
    (hb66 : a 4 + a 8 = a 5 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (1, 7), (2, 4), (2,
    5), (2, 8), (3, 6), (3, 7), (3, 8), (4, 8), (5, 7), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 5), (1, 3)), ((0, 5), (1, 4)), ((0, 5), (2, 4)), ((1, 5), (2,
    4)), ((1, 7), (2, 4)), ((1, 7), (2, 5)), ((1, 7), (3, 6)), ((2, 8), (3, 6)), ((2, 8),
    (3, 7)), ((2, 8), (5, 7)), ((3, 8), (5, 7)), ((4, 8), (5, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · change a 0 + a 5 ≠ a 1 + a 3
    clear * - a h9 hb64
    omega
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · change a 0 + a 5 ≠ a 2 + a 4
    clear * - a hstep2 h8 hb64 hb65 hb66
    omega
  · change a 1 + a 5 ≠ a 2 + a 4
    clear * - a hstep1 h7 h8 hb65 hb66
    omega
  · change a 1 + a 7 ≠ a 2 + a 4
    clear * - a hstep1 hstep5 h7 h8 hb65 hb66
    omega
  · change a 1 + a 7 ≠ a 2 + a 5
    clear * - a hstep5 h7 hb65
    omega
  · change a 1 + a 7 ≠ a 3 + a 6
    clear * - a hstep2 h7 hb65
    omega
  · change a 2 + a 8 ≠ a 3 + a 6
    clear * - a h9 hb66
    omega
  · change a 2 + a 8 ≠ a 3 + a 7
    clear * - a hzero h3 hb64 hb65 hb66
    omega
  · change a 2 + a 8 ≠ a 5 + a 7
    clear hzero hstep2 hstep5 h2 h3 h8 h9 hb49
    omega
  · change a 3 + a 8 ≠ a 5 + a 7
    clear * - a hstep1 h7 hb65 hb66
    omega
  · exact hb49

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase70 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep4 : a 4 < a 5)
    (hstep5 : a 5 < a 6)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h7 : a 1 + a 4 = a 2 + a 3)
    (h8 : a 1 + a 8 = a 2 + a 7)
    (h9 : a 2 + a 5 ≠ a 3 + a 4)
    (hb49 : a 4 + a 8 ≠ a 5 + a 7)
    (hb64 : a 0 + a 4 = a 1 + a 2)
    (hb65 : a 3 + a 7 = a 4 + a 6)
    (hb66 : a 4 + a 8 ≠ a 5 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (1, 3), (1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3,
    5), (3, 7), (3, 8), (4, 5), (4, 8), (5, 6), (5, 7), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((1, 5), (2, 4)), ((1, 5), (3, 4)), ((2, 5), (3, 4)), ((3, 7), (4,
    5)), ((3, 7), (5, 6)), ((3, 8), (4, 5)), ((3, 8), (5, 6)), ((3, 8), (5, 7)), ((4, 8),
    (5, 6)), ((4, 8), (5, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · change a 1 + a 5 ≠ a 2 + a 4
    clear * - a h8 hb49
    omega
  · change a 1 + a 5 ≠ a 3 + a 4
    clear * - a hzero h3 h7 hb64
    omega
  · exact h9
  · change a 3 + a 7 ≠ a 4 + a 5
    clear * - a hstep5 hb65
    omega
  · change a 3 + a 7 ≠ a 5 + a 6
    clear * - a hstep4 hb65
    omega
  · change a 3 + a 8 ≠ a 4 + a 5
    clear * - a hstep1 hstep5 h8 hb65
    omega
  · change a 3 + a 8 ≠ a 5 + a 6
    clear * - a hb49 hb65
    omega
  · change a 3 + a 8 ≠ a 5 + a 7
    clear * - a hstep4 h7 h8
    omega
  · exact hb66
  · exact hb49

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase71 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep4 : a 4 < a 5)
    (hstep6 : a 6 < a 7)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h7 : a 1 + a 4 = a 2 + a 3)
    (h8 : a 1 + a 8 = a 2 + a 7)
    (h9 : a 2 + a 5 ≠ a 3 + a 4)
    (hb49 : a 4 + a 8 ≠ a 5 + a 7)
    (hb64 : a 0 + a 4 = a 1 + a 2)
    (hb65 : a 3 + a 7 ≠ a 4 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (1, 3), (1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3,
    5), (3, 6), (3, 7), (3, 8), (4, 6), (4, 8), (5, 7), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((1, 5), (2, 4)), ((1, 5), (3, 4)), ((2, 5), (3, 4)), ((3, 7), (4,
    6)), ((3, 8), (4, 6)), ((3, 8), (5, 7)), ((4, 8), (5, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · change a 1 + a 5 ≠ a 2 + a 4
    clear * - a h8 hb49
    omega
  · change a 1 + a 5 ≠ a 3 + a 4
    clear * - a hzero h3 h7 hb64
    omega
  · exact h9
  · exact hb65
  · change a 3 + a 8 ≠ a 4 + a 6
    clear * - a hstep6 h7 h8
    omega
  · change a 3 + a 8 ≠ a 5 + a 7
    clear * - a hstep4 h7 h8
    omega
  · exact hb49

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase72 (a : ℕ → ℕ) (A : Finset ℕ) (hcommon : ∀ d : ℕ, (∀ i : Fin 9, d ∣ a i.val) → d ∣ (1 : ℕ))
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep1 : a 1 < a 2)
    (h7 : a 1 + a 4 = a 2 + a 3)
    (h8 : a 1 + a 8 = a 2 + a 7)
    (hb67 : a 3 + a 7 = a 4 + a 6)
    (hb68 : a 4 + a 8 = a 5 + a 6)
    (hb69 : a 5 + a 8 = a 6 + a 7)
    (hb70 : a 2 + a 8 = a 3 + a 7)
    (hb71 : a 0 + a 5 = a 1 + a 2) :
    20 ≤ (restrictedSumset A).card := by
  exfalso
  apply oma_freiman_size9_complement_impossible_scale (d := a 2 - a 1) hcommon hbig
  · intro i
    fin_cases i
    · refine ⟨0, ?_⟩
      change a 0 = (a 2 - a 1) * 0
      clear * - a hzero hstep1
      omega
    · refine ⟨4, ?_⟩
      change a 1 = (a 2 - a 1) * 4
      clear hbig hb69
      omega
    · refine ⟨5, ?_⟩
      change a 2 = (a 2 - a 1) * 5
      clear hbig hb69
      omega
    · refine ⟨6, ?_⟩
      change a 3 = (a 2 - a 1) * 6
      clear hbig hb69
      omega
    · refine ⟨7, ?_⟩
      change a 4 = (a 2 - a 1) * 7
      clear hbig hb69
      omega
    · refine ⟨9, ?_⟩
      change a 5 = (a 2 - a 1) * 9
      clear hbig hb69
      omega
    · refine ⟨10, ?_⟩
      change a 6 = (a 2 - a 1) * 10
      clear hbig
      omega
    · refine ⟨11, ?_⟩
      change a 7 = (a 2 - a 1) * 11
      clear hbig
      omega
    · refine ⟨12, ?_⟩
      change a 8 = (a 2 - a 1) * 12
      clear hbig
      omega
  · change a 8 ≤ 15 * (a 2 - a 1)
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase73 (a : ℕ → ℕ) (A : Finset ℕ) (hcommon : ∀ d : ℕ, (∀ i : Fin 9, d ∣ a i.val) → d ∣ (1 : ℕ))
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep1 : a 1 < a 2)
    (h7 : a 1 + a 4 = a 2 + a 3)
    (h8 : a 1 + a 8 = a 2 + a 7)
    (hb67 : a 3 + a 7 = a 4 + a 6)
    (hb68 : a 4 + a 8 = a 5 + a 6)
    (hb69 : a 5 + a 8 = a 6 + a 7)
    (hb70 : a 2 + a 8 = a 3 + a 7)
    (hb72 : a 0 + a 5 = a 1 + a 3) :
    20 ≤ (restrictedSumset A).card := by
  exfalso
  apply oma_freiman_size9_complement_impossible_scale (d := a 2 - a 1) hcommon hbig
  · intro i
    fin_cases i
    · refine ⟨0, ?_⟩
      change a 0 = (a 2 - a 1) * 0
      clear * - a hzero hstep1
      omega
    · refine ⟨3, ?_⟩
      change a 1 = (a 2 - a 1) * 3
      clear hbig hb69 hb70
      omega
    · refine ⟨4, ?_⟩
      change a 2 = (a 2 - a 1) * 4
      clear hbig hb69 hb70
      omega
    · refine ⟨5, ?_⟩
      change a 3 = (a 2 - a 1) * 5
      clear hbig hb69
      omega
    · refine ⟨6, ?_⟩
      change a 4 = (a 2 - a 1) * 6
      clear hbig hb69
      omega
    · refine ⟨8, ?_⟩
      change a 5 = (a 2 - a 1) * 8
      clear hbig hb69
      omega
    · refine ⟨9, ?_⟩
      change a 6 = (a 2 - a 1) * 9
      clear hbig
      omega
    · refine ⟨10, ?_⟩
      change a 7 = (a 2 - a 1) * 10
      clear hbig
      omega
    · refine ⟨11, ?_⟩
      change a 8 = (a 2 - a 1) * 11
      clear hbig
      omega
  · change a 8 ≤ 15 * (a 2 - a 1)
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase74 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h5 : a 1 + a 5 ≠ a 6)
    (h7 : a 1 + a 4 = a 2 + a 3)
    (h8 : a 1 + a 8 = a 2 + a 7)
    (hb49 : a 4 + a 8 ≠ a 5 + a 7)
    (hb64 : a 0 + a 4 ≠ a 1 + a 2)
    (hb67 : a 3 + a 7 = a 4 + a 6)
    (hb68 : a 4 + a 8 = a 5 + a 6)
    (hb69 : a 5 + a 8 = a 6 + a 7)
    (hb70 : a 2 + a 8 = a 3 + a 7)
    (hb71 : a 0 + a 5 ≠ a 1 + a 2)
    (hb72 : a 0 + a 5 ≠ a 1 + a 3) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1,
    7), (1, 8), (2, 4), (2, 8), (3, 8), (4, 8), (5, 7), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (1, 3)), ((0, 5), (1, 2)), ((0, 5), (1,
    3)), ((0, 5), (1, 4)), ((0, 5), (2, 4)), ((1, 5), (2, 4)), ((1, 6), (2, 4)), ((1, 7),
    (2, 4)), ((1, 8), (2, 4)), ((1, 8), (5, 7)), ((2, 8), (5, 7)), ((3, 8), (5, 7)), ((4,
    8), (5, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear * - a hzero h1
    omega
  · exact hb64
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · exact hb71
  · exact hb72
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · change a 0 + a 5 ≠ a 2 + a 4
    clear * - a hzero h5 h7 hb67 hb68 hb69
    omega
  · change a 1 + a 5 ≠ a 2 + a 4
    clear * - a hstep1 h7 h8 hb67 hb68
    omega
  · change a 1 + a 6 ≠ a 2 + a 4
    clear * - a hstep1 h7 h8 hb67 hb68 hb69
    omega
  · change a 1 + a 7 ≠ a 2 + a 4
    clear * - a hstep1 h7 h8 hb67 hb68 hb69
    omega
  · change a 1 + a 8 ≠ a 2 + a 4
    clear * - a hstep1 h7 h8 hb67 hb68 hb69
    omega
  · change a 1 + a 8 ≠ a 5 + a 7
    clear * - a hstep1 h7 h8 hb67 hb68 hb70
    omega
  · change a 2 + a 8 ≠ a 5 + a 7
    clear * - a hstep1 h7 h8 hb67 hb68 hb70
    omega
  · change a 3 + a 8 ≠ a 5 + a 7
    clear * - a hstep1 h7 hb67 hb68
    omega
  · exact hb49

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase75 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h7 : a 1 + a 4 = a 2 + a 3)
    (h8 : a 1 + a 8 = a 2 + a 7)
    (hb49 : a 4 + a 8 ≠ a 5 + a 7)
    (hb64 : a 0 + a 4 ≠ a 1 + a 2)
    (hb67 : a 3 + a 7 = a 4 + a 6)
    (hb68 : a 4 + a 8 = a 5 + a 6)
    (hb69 : a 5 + a 8 = a 6 + a 7)
    (hb70 : a 2 + a 8 ≠ a 3 + a 7) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1,
    8), (2, 4), (3, 6), (3, 7), (3, 8), (4, 8), (5, 7), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (1, 3)), ((1, 5), (2, 4)), ((1, 6), (2,
    4)), ((1, 7), (2, 4)), ((1, 7), (3, 6)), ((1, 8), (2, 4)), ((1, 8), (3, 6)), ((1, 8),
    (3, 7)), ((1, 8), (5, 7)), ((3, 8), (5, 7)), ((4, 8), (5, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear * - a hzero h1
    omega
  · exact hb64
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · change a 1 + a 5 ≠ a 2 + a 4
    clear * - a hstep1 h7 h8 hb67 hb68
    omega
  · change a 1 + a 6 ≠ a 2 + a 4
    clear hzero hstep2 h1 h2 hb49 hb64 hb70
    omega
  · change a 1 + a 7 ≠ a 2 + a 4
    clear hzero hstep2 h1 h2 hb49 hb64 hb70
    omega
  · change a 1 + a 7 ≠ a 3 + a 6
    clear * - a hstep2 h7 hb67
    omega
  · change a 1 + a 8 ≠ a 2 + a 4
    clear hzero hstep2 h1 h2 hb49 hb64 hb70
    omega
  · change a 1 + a 8 ≠ a 3 + a 6
    clear * - a h7 hb67 hb70
    omega
  · change a 1 + a 8 ≠ a 3 + a 7
    clear * - a hstep2 h8
    omega
  · change a 1 + a 8 ≠ a 5 + a 7
    clear * - a hstep1 hstep2 h7 hb67 hb68
    omega
  · change a 3 + a 8 ≠ a 5 + a 7
    clear * - a hstep1 h7 hb67 hb68
    omega
  · exact hb49

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase76 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep5 : a 5 < a 6)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h7 : a 1 + a 4 = a 2 + a 3)
    (h8 : a 1 + a 8 = a 2 + a 7)
    (hb49 : a 4 + a 8 ≠ a 5 + a 7)
    (hb64 : a 0 + a 4 ≠ a 1 + a 2)
    (hb67 : a 3 + a 7 = a 4 + a 6)
    (hb68 : a 4 + a 8 = a 5 + a 6)
    (hb69 : a 5 + a 8 ≠ a 6 + a 7) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 8), (2,
    4), (2, 5), (3, 7), (3, 8), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (1, 3)), ((1, 5), (2, 4)), ((1, 6), (2,
    4)), ((1, 6), (2, 5)), ((1, 8), (2, 4)), ((1, 8), (2, 5)), ((1, 8), (3, 7)), ((1, 8),
    (5, 7)), ((1, 8), (6, 7)), ((3, 8), (5, 7)), ((3, 8), (6, 7)), ((4, 8), (5, 7)), ((4,
    8), (6, 7)), ((5, 8), (6, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear * - a hzero h1
    omega
  · exact hb64
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · change a 1 + a 5 ≠ a 2 + a 4
    clear * - a hstep1 h7 h8 hb67 hb68
    omega
  · change a 1 + a 6 ≠ a 2 + a 4
    clear hzero hstep2 h1 h2 hb49 hb64 hb69
    omega
  · change a 1 + a 6 ≠ a 2 + a 5
    clear * - a h8 hb69
    omega
  · change a 1 + a 8 ≠ a 2 + a 4
    clear hzero hstep2 h1 h2 hb49 hb64 hb69
    omega
  · change a 1 + a 8 ≠ a 2 + a 5
    clear * - a hstep1 hstep5 h7 h8 hb67
    omega
  · change a 1 + a 8 ≠ a 3 + a 7
    clear * - a hstep2 h8
    omega
  · change a 1 + a 8 ≠ a 5 + a 7
    clear * - a hstep1 hstep2 h7 hb67 hb68
    omega
  · change a 1 + a 8 ≠ a 6 + a 7
    clear hzero h1 h2 h8 hb49 hb64 hb69
    omega
  · change a 3 + a 8 ≠ a 5 + a 7
    clear * - a hstep1 h7 hb67 hb68
    omega
  · change a 3 + a 8 ≠ a 6 + a 7
    clear * - a hstep1 hstep5 h7 hb67 hb68
    omega
  · exact hb49
  · change a 4 + a 8 ≠ a 6 + a 7
    clear * - a hstep1 hstep5 h7 hb67 hb68
    omega
  · exact hb69

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase77 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep4 : a 4 < a 5)
    (hstep5 : a 5 < a 6)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h7 : a 1 + a 4 = a 2 + a 3)
    (h8 : a 1 + a 8 = a 2 + a 7)
    (hb49 : a 4 + a 8 ≠ a 5 + a 7)
    (hb64 : a 0 + a 4 ≠ a 1 + a 2)
    (hb67 : a 3 + a 7 = a 4 + a 6)
    (hb68 : a 4 + a 8 ≠ a 5 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (2, 4), (2, 5), (3,
    5), (3, 7), (3, 8), (4, 5), (4, 8), (5, 6), (5, 7), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (1, 3)), ((1, 5), (2, 4)), ((3, 7), (4,
    5)), ((3, 7), (5, 6)), ((3, 8), (4, 5)), ((3, 8), (5, 6)), ((3, 8), (5, 7)), ((4, 8),
    (5, 6)), ((4, 8), (5, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear * - a hzero h1
    omega
  · exact hb64
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · change a 1 + a 5 ≠ a 2 + a 4
    clear * - a h8 hb49
    omega
  · change a 3 + a 7 ≠ a 4 + a 5
    clear * - a hstep5 hb67
    omega
  · change a 3 + a 7 ≠ a 5 + a 6
    clear * - a hstep4 hb67
    omega
  · change a 3 + a 8 ≠ a 4 + a 5
    clear * - a hstep1 hstep5 h8 hb67
    omega
  · change a 3 + a 8 ≠ a 5 + a 6
    clear * - a hb49 hb67
    omega
  · change a 3 + a 8 ≠ a 5 + a 7
    clear * - a hstep4 h7 h8
    omega
  · exact hb68
  · exact hb49

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase78 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep4 : a 4 < a 5)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h7 : a 1 + a 4 = a 2 + a 3)
    (h8 : a 1 + a 8 = a 2 + a 7)
    (hb49 : a 4 + a 8 ≠ a 5 + a 7)
    (hb64 : a 0 + a 4 ≠ a 1 + a 2)
    (hb67 : a 3 + a 7 ≠ a 4 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (2, 4), (2, 5), (2,
    6), (3, 6), (3, 7), (3, 8), (4, 6), (4, 8), (5, 7), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (1, 3)), ((1, 5), (2, 4)), ((3, 7), (4,
    6)), ((3, 8), (4, 6)), ((3, 8), (5, 7)), ((4, 8), (5, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear * - a hzero h1
    omega
  · exact hb64
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · change a 1 + a 5 ≠ a 2 + a 4
    clear * - a h8 hb49
    omega
  · exact hb67
  · change a 3 + a 8 ≠ a 4 + a 6
    clear * - a hstep6 h7 h8
    omega
  · change a 3 + a 8 ≠ a 5 + a 7
    clear * - a hstep4 h7 h8
    omega
  · exact hb49

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase79 (a : ℕ → ℕ) (A : Finset ℕ) (hcommon : ∀ d : ℕ, (∀ i : Fin 9, d ∣ a i.val) → d ∣ (1 : ℕ))
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep2 : a 2 < a 3)
    (h7 : a 1 + a 4 = a 2 + a 3)
    (hb73 : a 0 + a 4 = a 1 + a 2)
    (hb74 : a 0 + a 5 = a 1 + a 3)
    (hb75 : a 4 + a 8 = a 5 + a 7)
    (hb76 : a 5 + a 8 = a 6 + a 7)
    (hb77 : a 2 + a 7 = a 3 + a 6)
    (hb78 : a 3 + a 8 = a 4 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  exfalso
  apply oma_freiman_size9_complement_impossible_scale (d := a 3 - a 2) hcommon hbig
  · intro i
    fin_cases i
    · refine ⟨0, ?_⟩
      change a 0 = (a 3 - a 2) * 0
      clear * - a hzero hstep2
      omega
    · refine ⟨3, ?_⟩
      change a 1 = (a 3 - a 2) * 3
      clear hbig h7 hb76
      omega
    · refine ⟨5, ?_⟩
      change a 2 = (a 3 - a 2) * 5
      clear hbig hb76
      omega
    · refine ⟨6, ?_⟩
      change a 3 = (a 3 - a 2) * 6
      clear hbig hb76
      omega
    · refine ⟨8, ?_⟩
      change a 4 = (a 3 - a 2) * 8
      clear hbig hb76
      omega
    · refine ⟨9, ?_⟩
      change a 5 = (a 3 - a 2) * 9
      clear hbig hb76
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
private theorem freimanSizeNineCase80 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep3 : a 3 < a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h5 : a 1 + a 5 ≠ a 6)
    (h7 : a 1 + a 4 = a 2 + a 3)
    (h8 : a 1 + a 8 ≠ a 2 + a 7)
    (hb73 : a 0 + a 4 = a 1 + a 2)
    (hb74 : a 0 + a 5 = a 1 + a 3)
    (hb75 : a 4 + a 8 = a 5 + a 7)
    (hb76 : a 5 + a 8 = a 6 + a 7)
    (hb77 : a 2 + a 7 = a 3 + a 6)
    (hb78 : a 3 + a 8 ≠ a 4 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 4), (1, 5), (1, 6), (2, 5), (2,
    6), (2, 7), (2, 8), (3, 8), (4, 6), (4, 7), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 5), (1, 4)), ((0, 6), (1, 4)), ((0, 6), (1, 5)), ((0, 6), (2, 5)), ((1, 6), (2,
    5)), ((2, 7), (4, 6)), ((2, 8), (4, 6)), ((2, 8), (4, 7)), ((3, 8), (4, 6)), ((3, 8),
    (4, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · change a 0 + a 6 ≠ a 1 + a 4
    clear * - a h7 h8 hb74 hb76
    omega
  · change a 0 + a 6 ≠ a 1 + a 5
    clear * - a hzero h5
    omega
  · change a 0 + a 6 ≠ a 2 + a 5
    clear hzero h3 h5 h7 h8 hb73 hb77 hb78
    omega
  · change a 1 + a 6 ≠ a 2 + a 5
    clear * - a h8 hb76
    omega
  · change a 2 + a 7 ≠ a 4 + a 6
    clear * - a hstep3 hb77
    omega
  · change a 2 + a 8 ≠ a 4 + a 6
    clear * - a h7 h8 hb77
    omega
  · change a 2 + a 8 ≠ a 4 + a 7
    clear * - a hstep3 hb73 hb74 hb75
    omega
  · exact hb78
  · change a 3 + a 8 ≠ a 4 + a 7
    clear * - a h7 h8
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase81 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep1 : a 1 < a 2)
    (hstep3 : a 3 < a 4)
    (hstep6 : a 6 < a 7)
    (h3 : a 1 + a 4 ≠ a 5)
    (h5 : a 1 + a 5 ≠ a 6)
    (h7 : a 1 + a 4 = a 2 + a 3)
    (h8 : a 1 + a 8 ≠ a 2 + a 7)
    (hb73 : a 0 + a 4 = a 1 + a 2)
    (hb74 : a 0 + a 5 = a 1 + a 3)
    (hb75 : a 4 + a 8 = a 5 + a 7)
    (hb76 : a 5 + a 8 = a 6 + a 7)
    (hb77 : a 2 + a 7 ≠ a 3 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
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
    clear * - a hzero h3
    omega
  · change a 0 + a 6 ≠ a 1 + a 4
    clear * - a h7 h8 hb74 hb76
    omega
  · change a 0 + a 6 ≠ a 1 + a 5
    clear * - a hzero h5
    omega
  · change a 0 + a 6 ≠ a 2 + a 5
    clear * - a hstep1 hstep3 hb74 hb75 hb76
    omega
  · change a 0 + a 6 ≠ a 4 + a 5
    clear hzero hstep6 h3 h5 h7 h8 hb77
    omega
  · change a 1 + a 6 ≠ a 2 + a 5
    clear * - a h8 hb76
    omega
  · change a 1 + a 6 ≠ a 4 + a 5
    clear hzero hstep0 hstep6 h3 h5 h7 h8 hb77
    omega
  · change a 2 + a 6 ≠ a 4 + a 5
    clear * - a hstep3 hb73 hb74 hb75 hb76
    omega
  · change a 3 + a 6 ≠ a 4 + a 5
    clear * - a h7 h8 hb76
    omega
  · change a 4 + a 7 ≠ a 5 + a 6
    clear * - a hb73 hb74 hb77
    omega
  · change a 4 + a 8 ≠ a 5 + a 6
    clear * - a hstep6 hb75
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase82 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep1 : a 1 < a 2)
    (hstep3 : a 3 < a 4)
    (hstep5 : a 5 < a 6)
    (hstep6 : a 6 < a 7)
    (h3 : a 1 + a 4 ≠ a 5)
    (h7 : a 1 + a 4 = a 2 + a 3)
    (h8 : a 1 + a 8 ≠ a 2 + a 7)
    (hb73 : a 0 + a 4 = a 1 + a 2)
    (hb74 : a 0 + a 5 = a 1 + a 3)
    (hb75 : a 4 + a 8 = a 5 + a 7)
    (hb76 : a 5 + a 8 ≠ a 6 + a 7) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 4), (1, 5), (2, 4), (2, 5), (2, 6), (2,
    8), (3, 5), (3, 6), (3, 8), (4, 7), (4, 8), (5, 8), (6, 7), (6, 8), (7, 8)]
    [((0, 5), (1, 4)), ((0, 5), (2, 4)), ((1, 5), (2, 4)), ((2, 6), (3, 5)), ((2, 8), (3,
    5)), ((2, 8), (3, 6)), ((2, 8), (4, 7)), ((2, 8), (6, 7)), ((3, 8), (4, 7)), ((3, 8),
    (6, 7)), ((4, 8), (6, 7)), ((5, 8), (6, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · change a 0 + a 5 ≠ a 2 + a 4
    clear * - a hstep1 hstep3 hb74
    omega
  · change a 1 + a 5 ≠ a 2 + a 4
    clear * - a h8 hb75
    omega
  · change a 2 + a 6 ≠ a 3 + a 5
    clear * - a hb73 hb74 hb75 hb76
    omega
  · change a 2 + a 8 ≠ a 3 + a 5
    clear * - a hstep5 hstep6 hb73 hb74 hb75
    omega
  · change a 2 + a 8 ≠ a 3 + a 6
    clear * - a hstep6 hb73 hb74 hb75
    omega
  · change a 2 + a 8 ≠ a 4 + a 7
    clear * - a hstep3 hb73 hb74 hb75
    omega
  · change a 2 + a 8 ≠ a 6 + a 7
    clear * - a hstep0 hstep5 hb73 hb75
    omega
  · change a 3 + a 8 ≠ a 4 + a 7
    clear * - a h7 h8
    omega
  · change a 3 + a 8 ≠ a 6 + a 7
    clear * - a hstep3 hstep5 hb75
    omega
  · change a 4 + a 8 ≠ a 6 + a 7
    clear * - a hstep5 hb75
    omega
  · exact hb76

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase83 (a : ℕ → ℕ) (A : Finset ℕ) (hcommon : ∀ d : ℕ, (∀ i : Fin 9, d ∣ a i.val) → d ∣ (1 : ℕ))
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep1 : a 1 < a 2)
    (h7 : a 1 + a 4 = a 2 + a 3)
    (hb73 : a 0 + a 4 = a 1 + a 2)
    (hb74 : a 0 + a 5 = a 1 + a 3)
    (hb79 : a 1 + a 5 = a 2 + a 4)
    (hb80 : a 2 + a 8 = a 5 + a 7)
    (hb81 : a 3 + a 7 = a 4 + a 6)
    (hb82 : a 1 + a 7 = a 3 + a 5) :
    20 ≤ (restrictedSumset A).card := by
  exfalso
  apply oma_freiman_size9_complement_impossible_scale (d := a 2 - a 1) hcommon hbig
  · intro i
    fin_cases i
    · refine ⟨0, ?_⟩
      change a 0 = (a 2 - a 1) * 0
      clear * - a hzero hstep1
      omega
    · refine ⟨2, ?_⟩
      change a 1 = (a 2 - a 1) * 2
      clear hbig hb73 hb80 hb81 hb82
      omega
    · refine ⟨3, ?_⟩
      change a 2 = (a 2 - a 1) * 3
      clear hbig hb73 hb80 hb81 hb82
      omega
    · refine ⟨4, ?_⟩
      change a 3 = (a 2 - a 1) * 4
      clear hbig hb80 hb81 hb82
      omega
    · refine ⟨5, ?_⟩
      change a 4 = (a 2 - a 1) * 5
      clear hbig hb80 hb81 hb82
      omega
    · refine ⟨6, ?_⟩
      change a 5 = (a 2 - a 1) * 6
      clear hbig hb80 hb81 hb82
      omega
    · refine ⟨7, ?_⟩
      change a 6 = (a 2 - a 1) * 7
      clear hbig hb80
      omega
    · refine ⟨8, ?_⟩
      change a 7 = (a 2 - a 1) * 8
      clear hbig hb80 hb81
      omega
    · refine ⟨11, ?_⟩
      change a 8 = (a 2 - a 1) * 11
      clear hbig hb81
      omega
  · change a 8 ≤ 15 * (a 2 - a 1)
    clear hb81
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase84 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (hstep5 : a 5 < a 6)
    (hstep6 : a 6 < a 7)
    (hstep7 : a 7 < a 8)
    (h3 : a 1 + a 4 ≠ a 5)
    (h5 : a 1 + a 5 ≠ a 6)
    (h6 : a 1 + a 7 ≠ a 8)
    (h7 : a 1 + a 4 = a 2 + a 3)
    (hb73 : a 0 + a 4 = a 1 + a 2)
    (hb74 : a 0 + a 5 = a 1 + a 3)
    (hb79 : a 1 + a 5 = a 2 + a 4)
    (hb80 : a 2 + a 8 = a 5 + a 7)
    (hb81 : a 3 + a 7 = a 4 + a 6)
    (hb82 : a 1 + a 7 ≠ a 3 + a 5) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 8), (1, 4), (1, 5), (1, 7), (1, 8), (2,
    5), (2, 8), (3, 5), (3, 7), (3, 8), (4, 5), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 5), (1, 4)), ((0, 8), (1, 4)), ((0, 8), (1, 5)), ((0, 8), (1, 7)), ((0, 8), (2,
    5)), ((0, 8), (3, 5)), ((0, 8), (3, 7)), ((0, 8), (4, 5)), ((1, 7), (2, 5)), ((1, 7),
    (3, 5)), ((1, 7), (4, 5)), ((1, 8), (2, 5)), ((1, 8), (3, 5)), ((1, 8), (3, 7)), ((1,
    8), (4, 5)), ((2, 8), (3, 5)), ((2, 8), (3, 7)), ((2, 8), (4, 5)), ((3, 7), (4, 5)),
    ((3, 8), (4, 5))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · change a 0 + a 8 ≠ a 1 + a 4
    clear hzero hstep0 hstep2 hstep4 h3 h5 h6 hb81 hb82
    omega
  · change a 0 + a 8 ≠ a 1 + a 5
    clear * - a hstep4 hstep5 h7 hb73 hb79 hb80 hb81
    omega
  · change a 0 + a 8 ≠ a 1 + a 7
    clear * - a hzero h6
    omega
  · change a 0 + a 8 ≠ a 2 + a 5
    clear * - a hstep0 hstep5 h7 hb73 hb74 hb79 hb80 hb81
    omega
  · change a 0 + a 8 ≠ a 3 + a 5
    clear * - a hstep5 h7 hb74 hb80 hb81
    omega
  · change a 0 + a 8 ≠ a 3 + a 7
    clear * - a hstep0 h7 hb74 hb79 hb80
    omega
  · change a 0 + a 8 ≠ a 4 + a 5
    clear * - a h7 hb73 hb79 hb80 hb82
    omega
  · change a 1 + a 7 ≠ a 2 + a 5
    clear * - a hstep5 h7 hb81
    omega
  · exact hb82
  · change a 1 + a 7 ≠ a 4 + a 5
    clear * - a hzero h5 h7 hb73 hb81
    omega
  · change a 1 + a 8 ≠ a 2 + a 5
    clear * - a hstep4 hstep5 hstep6 h7 hb73 hb74 hb80
    omega
  · change a 1 + a 8 ≠ a 3 + a 5
    clear * - a hstep3 hstep5 hstep6 hb79 hb80
    omega
  · change a 1 + a 8 ≠ a 3 + a 7
    clear * - a hstep6 hb79 hb80 hb81
    omega
  · change a 1 + a 8 ≠ a 4 + a 5
    clear * - a hstep0 hstep5 h7 hb74 hb79 hb80 hb81
    omega
  · change a 2 + a 8 ≠ a 3 + a 5
    clear * - a hstep0 hstep5 h7 hb74 hb79 hb80 hb81
    omega
  · change a 2 + a 8 ≠ a 3 + a 7
    clear * - a hstep2 hstep6 hb73 hb74 hb80 hb81
    omega
  · change a 2 + a 8 ≠ a 4 + a 5
    clear * - a hstep0 hstep5 hb74 hb80 hb81
    omega
  · change a 3 + a 7 ≠ a 4 + a 5
    clear * - a hstep5 hb81
    omega
  · change a 3 + a 8 ≠ a 4 + a 5
    clear * - a hstep0 hstep5 h7 hb73 hb74 hb79 hb80 hb81
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase85 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep4 : a 4 < a 5)
    (hstep5 : a 5 < a 6)
    (hstep6 : a 6 < a 7)
    (h3 : a 1 + a 4 ≠ a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (h7 : a 1 + a 4 = a 2 + a 3)
    (hb73 : a 0 + a 4 = a 1 + a 2)
    (hb74 : a 0 + a 5 = a 1 + a 3)
    (hb79 : a 1 + a 5 = a 2 + a 4)
    (hb80 : a 2 + a 8 = a 5 + a 7)
    (hb81 : a 3 + a 7 ≠ a 4 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 4), (1, 5), (1, 8), (2, 5), (2, 6), (2,
    8), (3, 6), (3, 7), (3, 8), (4, 6), (4, 8), (5, 6), (5, 8), (6, 8), (7, 8)]
    [((0, 5), (1, 4)), ((1, 8), (2, 5)), ((1, 8), (2, 6)), ((1, 8), (3, 6)), ((1, 8), (3,
    7)), ((1, 8), (4, 6)), ((1, 8), (5, 6)), ((2, 8), (3, 6)), ((2, 8), (3, 7)), ((2, 8),
    (4, 6)), ((2, 8), (5, 6)), ((3, 7), (4, 6)), ((3, 7), (5, 6)), ((3, 8), (4, 6)), ((3,
    8), (5, 6)), ((4, 8), (5, 6))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · change a 1 + a 8 ≠ a 2 + a 5
    clear hzero hstep0 h3 h4 hb79 hb81
    omega
  · change a 1 + a 8 ≠ a 2 + a 6
    clear hzero hstep0 hstep5 h3 h4 hb79 hb81
    omega
  · change a 1 + a 8 ≠ a 3 + a 6
    clear * - a hstep4 hstep6 h7 hb80
    omega
  · change a 1 + a 8 ≠ a 3 + a 7
    clear * - a hstep4 h7 hb80
    omega
  · change a 1 + a 8 ≠ a 4 + a 6
    clear * - a hstep6 hb79 hb80
    omega
  · change a 1 + a 8 ≠ a 5 + a 6
    clear * - a h7 hb80 hb81
    omega
  · change a 2 + a 8 ≠ a 3 + a 6
    clear * - a hstep0 hstep6 hb74 hb80
    omega
  · change a 2 + a 8 ≠ a 3 + a 7
    clear * - a hstep4 h7 hb79 hb80
    omega
  · change a 2 + a 8 ≠ a 4 + a 6
    clear hzero hstep4 hstep5 h3 h4 hb73 hb81
    omega
  · change a 2 + a 8 ≠ a 5 + a 6
    clear * - a hstep6 hb80
    omega
  · exact hb81
  · change a 3 + a 7 ≠ a 5 + a 6
    clear * - a hzero h4 hb74
    omega
  · change a 3 + a 8 ≠ a 4 + a 6
    clear * - a hstep4 hstep6 hb73 hb74 hb80
    omega
  · change a 3 + a 8 ≠ a 5 + a 6
    clear * - a hstep4 hstep6 hb73 hb74 hb80
    omega
  · change a 4 + a 8 ≠ a 5 + a 6
    clear * - a hstep0 hstep6 hb73 hb80
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase86 (a : ℕ → ℕ) (A : Finset ℕ) (hcommon : ∀ d : ℕ, (∀ i : Fin 9, d ∣ a i.val) → d ∣ (1 : ℕ))
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep1 : a 1 < a 2)
    (h7 : a 1 + a 4 = a 2 + a 3)
    (hb73 : a 0 + a 4 = a 1 + a 2)
    (hb74 : a 0 + a 5 = a 1 + a 3)
    (hb79 : a 1 + a 5 = a 2 + a 4)
    (hb83 : a 1 + a 8 = a 5 + a 7)
    (hb84 : a 3 + a 6 = a 4 + a 5)
    (hb85 : a 0 + a 8 = a 4 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  exfalso
  apply oma_freiman_size9_complement_impossible_scale (d := a 2 - a 1) hcommon hbig
  · intro i
    fin_cases i
    · refine ⟨0, ?_⟩
      change a 0 = (a 2 - a 1) * 0
      clear * - a hzero hstep1
      omega
    · refine ⟨2, ?_⟩
      change a 1 = (a 2 - a 1) * 2
      clear hbig hb73 hb83 hb84 hb85
      omega
    · refine ⟨3, ?_⟩
      change a 2 = (a 2 - a 1) * 3
      clear hbig hb73 hb83 hb84 hb85
      omega
    · refine ⟨4, ?_⟩
      change a 3 = (a 2 - a 1) * 4
      clear hbig hb83 hb84 hb85
      omega
    · refine ⟨5, ?_⟩
      change a 4 = (a 2 - a 1) * 5
      clear hbig hb83 hb84 hb85
      omega
    · refine ⟨6, ?_⟩
      change a 5 = (a 2 - a 1) * 6
      clear hbig hb83 hb84 hb85
      omega
    · refine ⟨7, ?_⟩
      change a 6 = (a 2 - a 1) * 7
      clear hbig hb83 hb85
      omega
    · refine ⟨8, ?_⟩
      change a 7 = (a 2 - a 1) * 8
      clear hbig
      omega
    · refine ⟨12, ?_⟩
      change a 8 = (a 2 - a 1) * 12
      clear hbig hb83
      omega
  · change a 8 ≤ 15 * (a 2 - a 1)
    clear hb83
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase87 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep1 : a 1 < a 2)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (hstep5 : a 5 < a 6)
    (hstep6 : a 6 < a 7)
    (h5 : a 1 + a 5 ≠ a 6)
    (h7 : a 1 + a 4 = a 2 + a 3)
    (hb73 : a 0 + a 4 = a 1 + a 2)
    (hb74 : a 0 + a 5 = a 1 + a 3)
    (hb79 : a 1 + a 5 = a 2 + a 4)
    (hb83 : a 1 + a 8 = a 5 + a 7)
    (hb84 : a 3 + a 6 = a 4 + a 5)
    (hb85 : a 0 + a 8 ≠ a 4 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 8), (1, 5), (1, 6), (1, 8), (2,
    6), (2, 8), (3, 6), (3, 8), (4, 6), (4, 7), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 6), (1, 5)), ((0, 8), (1, 5)), ((0, 8), (1, 6)), ((0, 8), (2, 6)), ((0, 8), (3,
    6)), ((0, 8), (4, 6)), ((0, 8), (4, 7)), ((1, 8), (2, 6)), ((1, 8), (3, 6)), ((1, 8),
    (4, 6)), ((1, 8), (4, 7)), ((2, 8), (3, 6)), ((2, 8), (4, 6)), ((2, 8), (4, 7)), ((3,
    8), (4, 6)), ((3, 8), (4, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 6 ≠ a 1 + a 5
    clear * - a hzero h5
    omega
  · change a 0 + a 8 ≠ a 1 + a 5
    clear * - a hstep4 hstep5 hstep6 hb73 hb79 hb83
    omega
  · change a 0 + a 8 ≠ a 1 + a 6
    clear * - a hstep0 hstep6 h7 hb73 hb74 hb83
    omega
  · change a 0 + a 8 ≠ a 2 + a 6
    clear * - a hstep0 hstep6 h7 hb73 hb74 hb79 hb83
    omega
  · change a 0 + a 8 ≠ a 3 + a 6
    clear * - a hstep6 hb74 hb83
    omega
  · exact hb85
  · change a 0 + a 8 ≠ a 4 + a 7
    clear * - a hstep3 hb74 hb83
    omega
  · change a 1 + a 8 ≠ a 2 + a 6
    clear * - a hstep0 hstep6 h7 hb73 hb74 hb79 hb83
    omega
  · change a 1 + a 8 ≠ a 3 + a 6
    clear * - a hstep4 hstep5 hstep6 hb83 hb84
    omega
  · change a 1 + a 8 ≠ a 4 + a 6
    clear * - a hstep0 hstep6 h7 hb74 hb79 hb83
    omega
  · change a 1 + a 8 ≠ a 4 + a 7
    clear * - a hstep0 h7 hb74 hb79 hb83
    omega
  · change a 2 + a 8 ≠ a 3 + a 6
    clear * - a hstep1 hstep4 hstep5 hstep6 hb83 hb84
    omega
  · change a 2 + a 8 ≠ a 4 + a 6
    clear * - a hstep0 hstep6 h7 hb74 hb83
    omega
  · change a 2 + a 8 ≠ a 4 + a 7
    clear * - a hstep0 h7 hb74 hb83
    omega
  · change a 3 + a 8 ≠ a 4 + a 6
    clear * - a hstep0 hstep6 h7 hb73 hb74 hb79 hb83
    omega
  · change a 3 + a 8 ≠ a 4 + a 7
    clear * - a hstep0 h7 hb73 hb74 hb79 hb83
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase88 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep1 : a 1 < a 2)
    (hstep4 : a 4 < a 5)
    (hstep5 : a 5 < a 6)
    (hstep6 : a 6 < a 7)
    (h3 : a 1 + a 4 ≠ a 5)
    (h5 : a 1 + a 5 ≠ a 6)
    (h7 : a 1 + a 4 = a 2 + a 3)
    (hb73 : a 0 + a 4 = a 1 + a 2)
    (hb74 : a 0 + a 5 = a 1 + a 3)
    (hb79 : a 1 + a 5 = a 2 + a 4)
    (hb83 : a 1 + a 8 = a 5 + a 7)
    (hb84 : a 3 + a 6 ≠ a 4 + a 5) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 4), (1, 5), (1, 8), (2, 5), (2, 6), (2,
    8), (3, 5), (3, 6), (3, 8), (4, 5), (4, 6), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 5), (1, 4)), ((1, 8), (2, 5)), ((1, 8), (2, 6)), ((1, 8), (3, 5)), ((1, 8), (3,
    6)), ((1, 8), (4, 5)), ((1, 8), (4, 6)), ((2, 6), (3, 5)), ((2, 6), (4, 5)), ((2, 8),
    (3, 5)), ((2, 8), (3, 6)), ((2, 8), (4, 5)), ((2, 8), (4, 6)), ((3, 6), (4, 5)), ((3,
    8), (4, 5)), ((3, 8), (4, 6))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · change a 1 + a 8 ≠ a 2 + a 5
    clear hzero hstep1 hstep4 h3 h5 hb84
    omega
  · change a 1 + a 8 ≠ a 2 + a 6
    clear hzero hstep1 hstep4 hstep5 h3 h5 hb84
    omega
  · change a 1 + a 8 ≠ a 3 + a 5
    clear hzero hstep0 h3 h5 hb73 hb74 hb79 hb84
    omega
  · change a 1 + a 8 ≠ a 3 + a 6
    clear * - a hstep1 hstep4 hstep6 h7 hb83
    omega
  · change a 1 + a 8 ≠ a 4 + a 5
    clear * - a hstep1 hstep5 hstep6 hb79 hb83
    omega
  · change a 1 + a 8 ≠ a 4 + a 6
    clear * - a hstep1 hstep6 hb79 hb83
    omega
  · change a 2 + a 6 ≠ a 3 + a 5
    clear * - a h7 hb73 hb74 hb79 hb84
    omega
  · change a 2 + a 6 ≠ a 4 + a 5
    clear * - a hzero h5 hb73
    omega
  · change a 2 + a 8 ≠ a 3 + a 5
    clear hzero hstep1 hstep4 h3 h5 hb73 hb84
    omega
  · change a 2 + a 8 ≠ a 3 + a 6
    clear * - a hstep0 hstep6 h7 hb74 hb79 hb83
    omega
  · change a 2 + a 8 ≠ a 4 + a 5
    clear * - a hstep0 hstep5 hstep6 h7 hb74 hb83
    omega
  · change a 2 + a 8 ≠ a 4 + a 6
    clear * - a hstep0 hstep6 h7 hb74 hb83
    omega
  · exact hb84
  · change a 3 + a 8 ≠ a 4 + a 5
    clear hzero hstep1 hstep4 h3 h5 hb84
    omega
  · change a 3 + a 8 ≠ a 4 + a 6
    clear hzero hstep1 hstep4 hstep5 h3 h5 hb84
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase89 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (h3 : a 1 + a 4 ≠ a 5)
    (h6 : a 1 + a 7 ≠ a 8)
    (h7 : a 1 + a 4 = a 2 + a 3)
    (h8 : a 1 + a 8 ≠ a 2 + a 7)
    (hb73 : a 0 + a 4 = a 1 + a 2)
    (hb74 : a 0 + a 5 = a 1 + a 3)
    (hb75 : a 4 + a 8 ≠ a 5 + a 7)
    (hb79 : a 1 + a 5 = a 2 + a 4)
    (hb80 : a 2 + a 8 ≠ a 5 + a 7)
    (hb83 : a 1 + a 8 ≠ a 5 + a 7) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2,
    7), (2, 8), (3, 7), (3, 8), (4, 7), (4, 8), (5, 7), (5, 8), (6, 8), (7, 8)]
    [((0, 5), (1, 4)), ((1, 8), (2, 7)), ((1, 8), (3, 7)), ((1, 8), (4, 7)), ((1, 8), (5,
    7)), ((2, 8), (3, 7)), ((2, 8), (4, 7)), ((2, 8), (5, 7)), ((3, 8), (4, 7)), ((3, 8),
    (5, 7)), ((4, 8), (5, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · exact h8
  · change a 1 + a 8 ≠ a 3 + a 7
    clear * - a hzero h6 h7 hb73
    omega
  · change a 1 + a 8 ≠ a 4 + a 7
    clear * - a hb79 hb80
    omega
  · exact hb83
  · change a 2 + a 8 ≠ a 3 + a 7
    clear * - a hb73 hb74 hb75
    omega
  · change a 2 + a 8 ≠ a 4 + a 7
    clear * - a hzero h6 hb73
    omega
  · exact hb80
  · change a 3 + a 8 ≠ a 4 + a 7
    clear * - a h7 hb75 hb79
    omega
  · change a 3 + a 8 ≠ a 5 + a 7
    clear * - a hzero h6 hb74
    omega
  · exact hb75

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase90 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (hstep5 : a 5 < a 6)
    (hstep6 : a 6 < a 7)
    (h3 : a 1 + a 4 ≠ a 5)
    (h7 : a 1 + a 4 = a 2 + a 3)
    (h8 : a 1 + a 8 ≠ a 2 + a 7)
    (hb73 : a 0 + a 4 = a 1 + a 2)
    (hb74 : a 0 + a 5 = a 1 + a 3)
    (hb79 : a 1 + a 5 ≠ a 2 + a 4)
    (hb86 : a 2 + a 8 = a 5 + a 7) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 4), (1, 5), (1, 8), (2, 4), (2, 5), (2,
    6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 7), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 5), (1, 4)), ((0, 5), (2, 4)), ((1, 5), (2, 4)), ((1, 8), (2, 4)), ((1, 8), (2,
    5)), ((1, 8), (2, 6)), ((1, 8), (2, 7)), ((1, 8), (3, 7)), ((1, 8), (4, 7)), ((2, 8),
    (3, 7)), ((2, 8), (4, 7)), ((3, 8), (4, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · change a 0 + a 5 ≠ a 2 + a 4
    clear * - a hstep1 hstep3 hb74
    omega
  · exact hb79
  · change a 1 + a 8 ≠ a 2 + a 4
    clear hzero hstep0 hstep1 hstep2 hstep3 h3 h8 hb79
    omega
  · change a 1 + a 8 ≠ a 2 + a 5
    clear hzero hstep0 hstep1 hstep3 hstep4 h3 h8 hb79
    omega
  · change a 1 + a 8 ≠ a 2 + a 6
    clear * - a hstep2 hstep6 h7 hb73 hb74 hb86
    omega
  · exact h8
  · change a 1 + a 8 ≠ a 3 + a 7
    clear * - a hstep2 h7 hb73 hb74 hb86
    omega
  · change a 1 + a 8 ≠ a 4 + a 7
    clear * - a hb79 hb86
    omega
  · change a 2 + a 8 ≠ a 3 + a 7
    clear * - a hstep0 hb74 hb86
    omega
  · change a 2 + a 8 ≠ a 4 + a 7
    clear * - a hstep2 hb73 hb74 hb86
    omega
  · change a 3 + a 8 ≠ a 4 + a 7
    clear * - a hstep2 hb73 hb74 hb86
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase91 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep3 : a 3 < a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h6 : a 1 + a 7 ≠ a 8)
    (h7 : a 1 + a 4 = a 2 + a 3)
    (h8 : a 1 + a 8 ≠ a 2 + a 7)
    (hb73 : a 0 + a 4 = a 1 + a 2)
    (hb74 : a 0 + a 5 = a 1 + a 3)
    (hb75 : a 4 + a 8 ≠ a 5 + a 7)
    (hb79 : a 1 + a 5 ≠ a 2 + a 4)
    (hb86 : a 2 + a 8 ≠ a 5 + a 7) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 4), (1, 5), (2, 4), (2, 5), (2, 6), (2,
    7), (2, 8), (3, 7), (3, 8), (4, 7), (4, 8), (5, 7), (5, 8), (6, 8), (7, 8)]
    [((0, 5), (1, 4)), ((0, 5), (2, 4)), ((1, 5), (2, 4)), ((2, 8), (3, 7)), ((2, 8), (4,
    7)), ((2, 8), (5, 7)), ((3, 8), (4, 7)), ((3, 8), (5, 7)), ((4, 8), (5, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · change a 0 + a 5 ≠ a 2 + a 4
    clear * - a hstep1 hstep3 hb74
    omega
  · exact hb79
  · change a 2 + a 8 ≠ a 3 + a 7
    clear * - a hb73 hb74 hb75
    omega
  · change a 2 + a 8 ≠ a 4 + a 7
    clear * - a hzero h6 hb73
    omega
  · exact hb86
  · change a 3 + a 8 ≠ a 4 + a 7
    clear * - a h7 h8
    omega
  · change a 3 + a 8 ≠ a 5 + a 7
    clear * - a hzero h6 hb74
    omega
  · exact hb75

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase92 (a : ℕ → ℕ) (A : Finset ℕ) (hcommon : ∀ d : ℕ, (∀ i : Fin 9, d ∣ a i.val) → d ∣ (1 : ℕ))
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep1 : a 1 < a 2)
    (h7 : a 1 + a 4 = a 2 + a 3)
    (hb73 : a 0 + a 4 = a 1 + a 2)
    (hb87 : a 1 + a 6 = a 2 + a 5)
    (hb88 : a 1 + a 5 = a 2 + a 4)
    (hb89 : a 0 + a 6 = a 1 + a 3)
    (hb90 : a 4 + a 8 = a 6 + a 7)
    (hb91 : a 2 + a 7 = a 3 + a 5) :
    20 ≤ (restrictedSumset A).card := by
  exfalso
  apply oma_freiman_size9_complement_impossible_scale (d := a 2 - a 1) hcommon hbig
  · intro i
    fin_cases i
    · refine ⟨0, ?_⟩
      change a 0 = (a 2 - a 1) * 0
      clear * - a hzero hstep1
      omega
    · refine ⟨3, ?_⟩
      change a 1 = (a 2 - a 1) * 3
      clear hbig hb73 hb90 hb91
      omega
    · refine ⟨4, ?_⟩
      change a 2 = (a 2 - a 1) * 4
      clear hbig hb73 hb90 hb91
      omega
    · refine ⟨6, ?_⟩
      change a 3 = (a 2 - a 1) * 6
      clear hbig hb90 hb91
      omega
    · refine ⟨7, ?_⟩
      change a 4 = (a 2 - a 1) * 7
      clear hbig hb90 hb91
      omega
    · refine ⟨8, ?_⟩
      change a 5 = (a 2 - a 1) * 8
      clear hbig hb90 hb91
      omega
    · refine ⟨9, ?_⟩
      change a 6 = (a 2 - a 1) * 9
      clear hbig hb90 hb91
      omega
    · refine ⟨10, ?_⟩
      change a 7 = (a 2 - a 1) * 10
      clear hbig hb90
      omega
    · refine ⟨12, ?_⟩
      change a 8 = (a 2 - a 1) * 12
      clear hbig
      omega
  · change a 8 ≤ 15 * (a 2 - a 1)
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase93 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (hstep5 : a 5 < a 6)
    (hstep6 : a 6 < a 7)
    (h3 : a 1 + a 4 ≠ a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (h5 : a 1 + a 5 ≠ a 6)
    (h7 : a 1 + a 4 = a 2 + a 3)
    (hb73 : a 0 + a 4 = a 1 + a 2)
    (hb87 : a 1 + a 6 = a 2 + a 5)
    (hb88 : a 1 + a 5 = a 2 + a 4)
    (hb89 : a 0 + a 6 = a 1 + a 3)
    (hb90 : a 4 + a 8 = a 6 + a 7)
    (hb91 : a 2 + a 7 ≠ a 3 + a 5) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 4), (1, 5), (1, 6), (2, 6), (2,
    7), (2, 8), (3, 5), (3, 8), (4, 6), (4, 7), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 5), (1, 4)), ((0, 6), (1, 4)), ((0, 6), (1, 5)), ((0, 6), (3, 5)), ((1, 6), (3,
    5)), ((2, 6), (3, 5)), ((2, 7), (3, 5)), ((2, 7), (4, 6)), ((2, 8), (3, 5)), ((2, 8),
    (4, 6)), ((2, 8), (4, 7)), ((3, 8), (4, 6)), ((3, 8), (4, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · change a 0 + a 6 ≠ a 1 + a 4
    clear * - a hstep1 h7 hb89
    omega
  · change a 0 + a 6 ≠ a 1 + a 5
    clear * - a hzero h5
    omega
  · change a 0 + a 6 ≠ a 3 + a 5
    clear * - a hstep1 hstep3 hstep4 hstep5 hb73 hb89
    omega
  · change a 1 + a 6 ≠ a 3 + a 5
    clear * - a hstep1 hstep4 hb73 hb89
    omega
  · change a 2 + a 6 ≠ a 3 + a 5
    clear * - a hstep4 hb73 hb89
    omega
  · exact hb91
  · change a 2 + a 7 ≠ a 4 + a 6
    clear * - a hzero h4 hb73
    omega
  · change a 2 + a 8 ≠ a 3 + a 5
    clear * - a hstep5 hstep6 hb73 hb89 hb90
    omega
  · change a 2 + a 8 ≠ a 4 + a 6
    clear * - a h7 hb88 hb90 hb91
    omega
  · change a 2 + a 8 ≠ a 4 + a 7
    clear * - a hstep3 hb73 hb89 hb90
    omega
  · change a 3 + a 8 ≠ a 4 + a 6
    clear * - a hstep4 hstep6 h7 hb87 hb90
    omega
  · change a 3 + a 8 ≠ a 4 + a 7
    clear * - a hstep4 h7 hb87 hb90
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase94 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (hstep5 : a 5 < a 6)
    (h3 : a 1 + a 4 ≠ a 5)
    (h5 : a 1 + a 5 ≠ a 6)
    (h6 : a 1 + a 7 ≠ a 8)
    (h7 : a 1 + a 4 = a 2 + a 3)
    (h8 : a 1 + a 8 ≠ a 2 + a 7)
    (hb73 : a 0 + a 4 = a 1 + a 2)
    (hb87 : a 1 + a 6 = a 2 + a 5)
    (hb88 : a 1 + a 5 = a 2 + a 4)
    (hb89 : a 0 + a 6 = a 1 + a 3)
    (hb90 : a 4 + a 8 ≠ a 6 + a 7) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 4), (1, 5), (1, 6), (2, 6), (3,
    5), (3, 7), (3, 8), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    [((0, 5), (1, 4)), ((0, 6), (1, 4)), ((0, 6), (1, 5)), ((0, 6), (3, 5)), ((1, 6), (3,
    5)), ((2, 6), (3, 5)), ((3, 8), (4, 7)), ((3, 8), (5, 7)), ((3, 8), (6, 7)), ((4, 8),
    (5, 7)), ((4, 8), (6, 7)), ((5, 8), (6, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · change a 0 + a 6 ≠ a 1 + a 4
    clear * - a hstep1 h7 hb89
    omega
  · change a 0 + a 6 ≠ a 1 + a 5
    clear * - a hzero h5
    omega
  · change a 0 + a 6 ≠ a 3 + a 5
    clear hzero h3 h5 h6 h7 h8 hb87 hb88 hb90
    omega
  · change a 1 + a 6 ≠ a 3 + a 5
    clear * - a hstep1 hstep4 hb73 hb89
    omega
  · change a 2 + a 6 ≠ a 3 + a 5
    clear * - a hstep4 hb73 hb89
    omega
  · change a 3 + a 8 ≠ a 4 + a 7
    clear * - a h7 h8
    omega
  · change a 3 + a 8 ≠ a 5 + a 7
    clear * - a h7 hb87 hb90
    omega
  · change a 3 + a 8 ≠ a 6 + a 7
    clear * - a hzero h6 hb89
    omega
  · change a 4 + a 8 ≠ a 5 + a 7
    clear * - a h8 hb88
    omega
  · exact hb90
  · change a 5 + a 8 ≠ a 6 + a 7
    clear * - a h8 hb87
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase95 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h5 : a 1 + a 5 ≠ a 6)
    (h7 : a 1 + a 4 = a 2 + a 3)
    (h8 : a 1 + a 8 ≠ a 2 + a 7)
    (hb73 : a 0 + a 4 = a 1 + a 2)
    (hb74 : a 0 + a 5 ≠ a 1 + a 3)
    (hb87 : a 1 + a 6 = a 2 + a 5)
    (hb88 : a 1 + a 5 = a 2 + a 4)
    (hb89 : a 0 + a 6 ≠ a 1 + a 3) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2,
    6), (3, 4), (3, 5), (3, 6), (4, 7), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 5), (1, 3)), ((0, 5), (1, 4)), ((0, 5), (3, 4)), ((0, 6), (1,
    3)), ((0, 6), (1, 4)), ((0, 6), (1, 5)), ((0, 6), (3, 4)), ((0, 6), (3, 5)), ((1, 5),
    (3, 4)), ((1, 6), (3, 4)), ((1, 6), (3, 5)), ((2, 6), (3, 4)), ((2, 6), (3, 5)), ((5,
    8), (6, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · exact hb74
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · change a 0 + a 5 ≠ a 3 + a 4
    clear * - a hstep2 hstep3 hb73 hb88
    omega
  · exact hb89
  · change a 0 + a 6 ≠ a 1 + a 4
    clear * - a h7 hb74 hb87
    omega
  · change a 0 + a 6 ≠ a 1 + a 5
    clear * - a hzero h5
    omega
  · change a 0 + a 6 ≠ a 3 + a 4
    clear * - a hstep2 h7 hb73 hb87 hb88
    omega
  · change a 0 + a 6 ≠ a 3 + a 5
    clear * - a hstep2 hstep3 hb73 hb87
    omega
  · change a 1 + a 5 ≠ a 3 + a 4
    clear * - a hstep2 hb88
    omega
  · change a 1 + a 6 ≠ a 3 + a 4
    clear * - a hb73 hb74 hb87
    omega
  · change a 1 + a 6 ≠ a 3 + a 5
    clear * - a hstep2 hb87
    omega
  · change a 2 + a 6 ≠ a 3 + a 4
    clear * - a hb73 hb89
    omega
  · change a 2 + a 6 ≠ a 3 + a 5
    clear * - a hb73 hb74 hb87 hb88
    omega
  · change a 5 + a 8 ≠ a 6 + a 7
    clear * - a h8 hb87
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase96 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep2 : a 2 < a 3)
    (hstep4 : a 4 < a 5)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h7 : a 1 + a 4 = a 2 + a 3)
    (h8 : a 1 + a 8 ≠ a 2 + a 7)
    (hb73 : a 0 + a 4 = a 1 + a 2)
    (hb74 : a 0 + a 5 ≠ a 1 + a 3)
    (hb87 : a 1 + a 6 = a 2 + a 5)
    (hb88 : a 1 + a 5 ≠ a 2 + a 4)
    (hb92 : a 3 + a 7 = a 4 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (3, 4), (3,
    5), (3, 6), (3, 7), (4, 7), (5, 6), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((1, 5), (2, 4)), ((1, 5), (3, 4)), ((1, 6), (2, 4)), ((1, 6), (3,
    4)), ((1, 6), (3, 5)), ((3, 7), (5, 6)), ((4, 7), (5, 6)), ((5, 8), (6, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · exact hb88
  · change a 1 + a 5 ≠ a 3 + a 4
    clear * - a hzero h3 h7 hb73
    omega
  · change a 1 + a 6 ≠ a 2 + a 4
    clear * - a hstep4 hb87
    omega
  · change a 1 + a 6 ≠ a 3 + a 4
    clear * - a hb73 hb74 hb87
    omega
  · change a 1 + a 6 ≠ a 3 + a 5
    clear * - a hstep2 hb87
    omega
  · change a 3 + a 7 ≠ a 5 + a 6
    clear * - a hstep4 hb92
    omega
  · change a 4 + a 7 ≠ a 5 + a 6
    clear * - a h7 hb88 hb92
    omega
  · change a 5 + a 8 ≠ a 6 + a 7
    clear * - a h8 hb87
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase97 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep2 : a 2 < a 3)
    (hstep4 : a 4 < a 5)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h7 : a 1 + a 4 = a 2 + a 3)
    (h8 : a 1 + a 8 ≠ a 2 + a 7)
    (hb73 : a 0 + a 4 = a 1 + a 2)
    (hb74 : a 0 + a 5 ≠ a 1 + a 3)
    (hb87 : a 1 + a 6 = a 2 + a 5)
    (hb88 : a 1 + a 5 ≠ a 2 + a 4)
    (hb92 : a 3 + a 7 ≠ a 4 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (3, 4), (3,
    5), (3, 6), (3, 7), (4, 6), (4, 7), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((1, 5), (2, 4)), ((1, 5), (3, 4)), ((1, 6), (2, 4)), ((1, 6), (3,
    4)), ((1, 6), (3, 5)), ((3, 7), (4, 6)), ((5, 8), (6, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · exact hb88
  · change a 1 + a 5 ≠ a 3 + a 4
    clear * - a hzero h3 h7 hb73
    omega
  · change a 1 + a 6 ≠ a 2 + a 4
    clear * - a hstep4 hb87
    omega
  · change a 1 + a 6 ≠ a 3 + a 4
    clear * - a hb73 hb74 hb87
    omega
  · change a 1 + a 6 ≠ a 3 + a 5
    clear * - a hstep2 hb87
    omega
  · exact hb92
  · change a 5 + a 8 ≠ a 6 + a 7
    clear * - a h8 hb87
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase98 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep3 : a 3 < a 4)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h7 : a 1 + a 4 = a 2 + a 3)
    (h8 : a 1 + a 8 ≠ a 2 + a 7)
    (hb73 : a 0 + a 4 = a 1 + a 2)
    (hb74 : a 0 + a 5 ≠ a 1 + a 3)
    (hb93 : a 2 + a 7 = a 3 + a 6)
    (hb94 : a 1 + a 5 = a 2 + a 4) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (2,
    6), (2, 7), (3, 7), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 5), (1, 3)), ((0, 5), (1, 4)), ((1, 7), (2, 6)), ((1, 7), (4,
    6)), ((2, 7), (4, 6)), ((3, 7), (4, 6)), ((4, 8), (5, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · exact hb74
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · change a 1 + a 7 ≠ a 2 + a 6
    clear * - a hb73 hb74 hb93 hb94
    omega
  · change a 1 + a 7 ≠ a 4 + a 6
    clear * - a hstep1 hstep3 hb93
    omega
  · change a 2 + a 7 ≠ a 4 + a 6
    clear * - a hstep3 hb93
    omega
  · change a 3 + a 7 ≠ a 4 + a 6
    clear hzero hstep1 hstep3 h2 h3 h8
    omega
  · change a 4 + a 8 ≠ a 5 + a 7
    clear * - a h8 hb94
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase99 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (hstep5 : a 5 < a 6)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h7 : a 1 + a 4 = a 2 + a 3)
    (hb73 : a 0 + a 4 = a 1 + a 2)
    (hb74 : a 0 + a 5 ≠ a 1 + a 3)
    (hb87 : a 1 + a 6 ≠ a 2 + a 5)
    (hb93 : a 2 + a 7 = a 3 + a 6)
    (hb94 : a 1 + a 5 ≠ a 2 + a 4) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (1, 3), (1, 4), (1, 5), (2, 4), (2, 5), (2, 7), (3,
    4), (3, 5), (4, 5), (4, 6), (4, 7), (5, 6), (5, 7), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((1, 5), (2, 4)), ((1, 5), (3, 4)), ((2, 5), (3, 4)), ((2, 7), (3,
    4)), ((2, 7), (3, 5)), ((2, 7), (4, 5)), ((2, 7), (4, 6)), ((2, 7), (5, 6)), ((4, 7),
    (5, 6))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · exact hb94
  · change a 1 + a 5 ≠ a 3 + a 4
    clear * - a hzero h3 h7 hb73
    omega
  · change a 2 + a 5 ≠ a 3 + a 4
    clear * - a hb73 hb74
    omega
  · change a 2 + a 7 ≠ a 3 + a 4
    clear * - a hstep4 hstep5 hb93
    omega
  · change a 2 + a 7 ≠ a 3 + a 5
    clear * - a hstep5 hb93
    omega
  · change a 2 + a 7 ≠ a 4 + a 5
    clear * - a h7 hb87 hb93
    omega
  · change a 2 + a 7 ≠ a 4 + a 6
    clear * - a hstep3 hb93
    omega
  · change a 2 + a 7 ≠ a 5 + a 6
    clear * - a hstep3 hstep4 hb93
    omega
  · change a 4 + a 7 ≠ a 5 + a 6
    clear * - a hb73 hb74 hb93
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase100 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h7 : a 1 + a 4 = a 2 + a 3)
    (h8 : a 1 + a 8 ≠ a 2 + a 7)
    (hb74 : a 0 + a 5 ≠ a 1 + a 3)
    (hb87 : a 1 + a 6 ≠ a 2 + a 5)
    (hb93 : a 2 + a 7 ≠ a 3 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (1, 6), (2, 5), (2,
    6), (2, 7), (3, 6), (3, 7), (3, 8), (4, 7), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 5), (1, 3)), ((0, 5), (1, 4)), ((1, 6), (2, 5)), ((2, 7), (3,
    6)), ((3, 8), (4, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · exact hb74
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · exact hb87
  · exact hb93
  · change a 3 + a 8 ≠ a 4 + a 7
    clear * - a h7 h8
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase101 (a : ℕ → ℕ) (A : Finset ℕ) (hcommon : ∀ d : ℕ, (∀ i : Fin 9, d ∣ a i.val) → d ∣ (1 : ℕ))
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep1 : a 1 < a 2)
    (h7 : a 1 + a 4 = a 2 + a 3)
    (hb95 : a 1 + a 5 = a 2 + a 4)
    (hb96 : a 3 + a 8 = a 5 + a 7)
    (hb97 : a 0 + a 5 = a 1 + a 2)
    (hb98 : a 1 + a 6 = a 2 + a 5)
    (hb99 : a 0 + a 6 = a 1 + a 3)
    (hb100 : a 2 + a 7 = a 3 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  exfalso
  apply oma_freiman_size9_complement_impossible_scale (d := a 2 - a 1) hcommon hbig
  · intro i
    fin_cases i
    · refine ⟨0, ?_⟩
      change a 0 = (a 2 - a 1) * 0
      clear * - a hzero hstep1
      omega
    · refine ⟨3, ?_⟩
      change a 1 = (a 2 - a 1) * 3
      clear hbig hb96 hb97 hb100
      omega
    · refine ⟨4, ?_⟩
      change a 2 = (a 2 - a 1) * 4
      clear hbig hb96 hb97 hb100
      omega
    · refine ⟨5, ?_⟩
      change a 3 = (a 2 - a 1) * 5
      clear hbig hb96 hb100
      omega
    · refine ⟨6, ?_⟩
      change a 4 = (a 2 - a 1) * 6
      clear hbig hb96 hb100
      omega
    · refine ⟨7, ?_⟩
      change a 5 = (a 2 - a 1) * 7
      clear hbig hb96 hb100
      omega
    · refine ⟨8, ?_⟩
      change a 6 = (a 2 - a 1) * 8
      clear hbig hb96 hb100
      omega
    · refine ⟨9, ?_⟩
      change a 7 = (a 2 - a 1) * 9
      clear hbig hb96
      omega
    · refine ⟨11, ?_⟩
      change a 8 = (a 2 - a 1) * 11
      clear hbig
      omega
  · change a 8 ≤ 15 * (a 2 - a 1)
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase102 (a : ℕ → ℕ) (A : Finset ℕ) (hcommon : ∀ d : ℕ, (∀ i : Fin 9, d ∣ a i.val) → d ∣ (1 : ℕ))
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep1 : a 1 < a 2)
    (h7 : a 1 + a 4 = a 2 + a 3)
    (hb95 : a 1 + a 5 = a 2 + a 4)
    (hb96 : a 3 + a 8 = a 5 + a 7)
    (hb97 : a 0 + a 5 = a 1 + a 2)
    (hb98 : a 1 + a 6 = a 2 + a 5)
    (hb99 : a 0 + a 6 = a 1 + a 3)
    (hb101 : a 2 + a 7 = a 4 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  exfalso
  apply oma_freiman_size9_complement_impossible_scale (d := a 2 - a 1) hcommon hbig
  · intro i
    fin_cases i
    · refine ⟨0, ?_⟩
      change a 0 = (a 2 - a 1) * 0
      clear * - a hzero hstep1
      omega
    · refine ⟨3, ?_⟩
      change a 1 = (a 2 - a 1) * 3
      clear hbig hb96 hb97 hb101
      omega
    · refine ⟨4, ?_⟩
      change a 2 = (a 2 - a 1) * 4
      clear hbig hb96 hb97 hb101
      omega
    · refine ⟨5, ?_⟩
      change a 3 = (a 2 - a 1) * 5
      clear hbig hb96 hb101
      omega
    · refine ⟨6, ?_⟩
      change a 4 = (a 2 - a 1) * 6
      clear hbig hb96 hb101
      omega
    · refine ⟨7, ?_⟩
      change a 5 = (a 2 - a 1) * 7
      clear hbig hb96 hb101
      omega
    · refine ⟨8, ?_⟩
      change a 6 = (a 2 - a 1) * 8
      clear hbig hb96 hb101
      omega
    · refine ⟨10, ?_⟩
      change a 7 = (a 2 - a 1) * 10
      clear hbig hb96
      omega
    · refine ⟨12, ?_⟩
      change a 8 = (a 2 - a 1) * 12
      clear hbig
      omega
  · change a 8 ≤ 15 * (a 2 - a 1)
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase103 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep2 : a 2 < a 3)
    (hstep4 : a 4 < a 5)
    (hstep6 : a 6 < a 7)
    (h3 : a 1 + a 4 ≠ a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (h5 : a 1 + a 5 ≠ a 6)
    (h7 : a 1 + a 4 = a 2 + a 3)
    (h8 : a 1 + a 8 ≠ a 2 + a 7)
    (hb95 : a 1 + a 5 = a 2 + a 4)
    (hb96 : a 3 + a 8 = a 5 + a 7)
    (hb97 : a 0 + a 5 = a 1 + a 2)
    (hb98 : a 1 + a 6 = a 2 + a 5)
    (hb99 : a 0 + a 6 = a 1 + a 3)
    (hb100 : a 2 + a 7 ≠ a 3 + a 6)
    (hb101 : a 2 + a 7 ≠ a 4 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 4), (1, 5), (1, 6), (1, 7), (1,
    8), (2, 6), (2, 7), (2, 8), (3, 8), (4, 6), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 5), (1, 4)), ((0, 6), (1, 4)), ((0, 6), (1, 5)), ((1, 7), (2, 6)), ((1, 7), (4,
    6)), ((1, 8), (2, 6)), ((1, 8), (2, 7)), ((1, 8), (4, 6)), ((2, 7), (4, 6)), ((2, 8),
    (4, 6)), ((3, 8), (4, 6))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · change a 0 + a 6 ≠ a 1 + a 4
    clear * - a hstep2 h7 hb97 hb98
    omega
  · change a 0 + a 6 ≠ a 1 + a 5
    clear * - a hzero h5
    omega
  · change a 1 + a 7 ≠ a 2 + a 6
    clear * - a hb97 hb98 hb99 hb100
    omega
  · change a 1 + a 7 ≠ a 4 + a 6
    clear * - a hzero h4 hb95 hb97
    omega
  · change a 1 + a 8 ≠ a 2 + a 6
    clear * - a hstep4 hstep6 h7 hb96
    omega
  · exact h8
  · change a 1 + a 8 ≠ a 4 + a 6
    clear * - a hb95 hb96 hb100
    omega
  · exact hb101
  · change a 2 + a 8 ≠ a 4 + a 6
    clear * - a hstep6 hb95 hb96 hb97 hb98 hb99
    omega
  · change a 3 + a 8 ≠ a 4 + a 6
    clear * - a hstep4 hstep6 hb96
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase104 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep6 : a 6 < a 7)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h5 : a 1 + a 5 ≠ a 6)
    (h7 : a 1 + a 4 = a 2 + a 3)
    (h8 : a 1 + a 8 ≠ a 2 + a 7)
    (hb95 : a 1 + a 5 = a 2 + a 4)
    (hb96 : a 3 + a 8 = a 5 + a 7)
    (hb97 : a 0 + a 5 = a 1 + a 2)
    (hb98 : a 1 + a 6 = a 2 + a 5)
    (hb99 : a 0 + a 6 ≠ a 1 + a 3) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (1,
    8), (2, 6), (2, 7), (3, 7), (3, 8), (4, 7), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 5), (1, 3)), ((0, 5), (1, 4)), ((0, 6), (1, 3)), ((0, 6), (1,
    4)), ((0, 6), (1, 5)), ((1, 8), (2, 6)), ((1, 8), (2, 7)), ((1, 8), (3, 7)), ((1, 8),
    (4, 7)), ((3, 8), (4, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · change a 0 + a 5 ≠ a 1 + a 3
    clear * - a hstep2 hb97
    omega
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · exact hb99
  · change a 0 + a 6 ≠ a 1 + a 4
    clear * - a hstep2 h7 hb97 hb98
    omega
  · change a 0 + a 6 ≠ a 1 + a 5
    clear * - a hzero h5
    omega
  · change a 1 + a 8 ≠ a 2 + a 6
    clear * - a hstep1 hstep6 h7 hb95 hb96
    omega
  · exact h8
  · change a 1 + a 8 ≠ a 3 + a 7
    clear * - a h7 hb95 hb96 hb97 hb98 hb99
    omega
  · change a 1 + a 8 ≠ a 4 + a 7
    clear * - a hstep2 hb95 hb96
    omega
  · change a 3 + a 8 ≠ a 4 + a 7
    clear * - a hstep1 hb95 hb96
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase105 (a : ℕ → ℕ) (A : Finset ℕ) (hcommon : ∀ d : ℕ, (∀ i : Fin 9, d ∣ a i.val) → d ∣ (1 : ℕ))
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep1 : a 1 < a 2)
    (h7 : a 1 + a 4 = a 2 + a 3)
    (hb95 : a 1 + a 5 = a 2 + a 4)
    (hb96 : a 3 + a 8 = a 5 + a 7)
    (hb97 : a 0 + a 5 = a 1 + a 2)
    (hb102 : a 5 + a 8 = a 6 + a 7)
    (hb103 : a 3 + a 7 = a 4 + a 6)
    (hb104 : a 2 + a 8 = a 4 + a 7) :
    20 ≤ (restrictedSumset A).card := by
  exfalso
  apply oma_freiman_size9_complement_impossible_scale (d := a 2 - a 1) hcommon hbig
  · intro i
    fin_cases i
    · refine ⟨0, ?_⟩
      change a 0 = (a 2 - a 1) * 0
      clear * - a hzero hstep1
      omega
    · refine ⟨3, ?_⟩
      change a 1 = (a 2 - a 1) * 3
      clear hbig hb102 hb103
      omega
    · refine ⟨4, ?_⟩
      change a 2 = (a 2 - a 1) * 4
      clear hbig hb102 hb103
      omega
    · refine ⟨5, ?_⟩
      change a 3 = (a 2 - a 1) * 5
      clear hbig hb102 hb103
      omega
    · refine ⟨6, ?_⟩
      change a 4 = (a 2 - a 1) * 6
      clear hbig hb102 hb103
      omega
    · refine ⟨7, ?_⟩
      change a 5 = (a 2 - a 1) * 7
      clear hbig hb102 hb103
      omega
    · refine ⟨9, ?_⟩
      change a 6 = (a 2 - a 1) * 9
      clear hbig hb103
      omega
    · refine ⟨10, ?_⟩
      change a 7 = (a 2 - a 1) * 10
      clear hbig
      omega
    · refine ⟨12, ?_⟩
      change a 8 = (a 2 - a 1) * 12
      clear hbig
      omega
  · change a 8 ≤ 15 * (a 2 - a 1)
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase106 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h7 : a 1 + a 4 = a 2 + a 3)
    (hb95 : a 1 + a 5 = a 2 + a 4)
    (hb96 : a 3 + a 8 = a 5 + a 7)
    (hb97 : a 0 + a 5 = a 1 + a 2)
    (hb98 : a 1 + a 6 ≠ a 2 + a 5)
    (hb102 : a 5 + a 8 = a 6 + a 7)
    (hb103 : a 3 + a 7 = a 4 + a 6)
    (hb104 : a 2 + a 8 ≠ a 4 + a 7) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (2,
    5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 7), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 5), (1, 3)), ((0, 5), (1, 4)), ((1, 6), (2, 5)), ((1, 6), (4,
    5)), ((1, 7), (2, 5)), ((1, 7), (3, 6)), ((1, 7), (4, 5)), ((3, 6), (4, 5)), ((3, 7),
    (4, 5)), ((3, 8), (4, 5)), ((3, 8), (4, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · change a 0 + a 5 ≠ a 1 + a 3
    clear * - a hstep2 hb97
    omega
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · exact hb98
  · change a 1 + a 6 ≠ a 4 + a 5
    clear * - a hstep2 hb95 hb96 hb102
    omega
  · change a 1 + a 7 ≠ a 2 + a 5
    clear hzero hstep2 h2 h3 hb97 hb98 hb104
    omega
  · change a 1 + a 7 ≠ a 3 + a 6
    clear * - a hstep2 h7 hb103
    omega
  · change a 1 + a 7 ≠ a 4 + a 5
    clear * - a h7 hb102 hb103 hb104
    omega
  · change a 3 + a 6 ≠ a 4 + a 5
    clear * - a hstep1 hb95 hb96 hb102
    omega
  · change a 3 + a 7 ≠ a 4 + a 5
    clear hzero hstep2 h2 h3 hb97 hb98 hb104
    omega
  · change a 3 + a 8 ≠ a 4 + a 5
    clear hzero hstep2 h2 h3 hb97 hb98 hb104
    omega
  · change a 3 + a 8 ≠ a 4 + a 7
    clear * - a hstep1 hb95 hb96
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase107 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep6 : a 6 < a 7)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h7 : a 1 + a 4 = a 2 + a 3)
    (h8 : a 1 + a 8 ≠ a 2 + a 7)
    (hb95 : a 1 + a 5 = a 2 + a 4)
    (hb96 : a 3 + a 8 = a 5 + a 7)
    (hb97 : a 0 + a 5 = a 1 + a 2)
    (hb98 : a 1 + a 6 ≠ a 2 + a 5)
    (hb102 : a 5 + a 8 = a 6 + a 7)
    (hb103 : a 3 + a 7 ≠ a 4 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1,
    8), (2, 5), (2, 6), (2, 7), (2, 8), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 5), (1, 3)), ((0, 5), (1, 4)), ((1, 6), (2, 5)), ((1, 7), (2,
    5)), ((1, 7), (2, 6)), ((1, 8), (2, 5)), ((1, 8), (2, 6)), ((1, 8), (2, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · change a 0 + a 5 ≠ a 1 + a 3
    clear * - a hstep2 hb97
    omega
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · exact hb98
  · change a 1 + a 7 ≠ a 2 + a 5
    clear hzero hstep2 h2 h3 h8 hb97 hb98 hb103
    omega
  · change a 1 + a 7 ≠ a 2 + a 6
    clear * - a h7 hb103
    omega
  · change a 1 + a 8 ≠ a 2 + a 5
    clear hzero hstep2 h2 h3 h8 hb97 hb98 hb103
    omega
  · change a 1 + a 8 ≠ a 2 + a 6
    clear * - a hstep1 hstep6 h7 hb95 hb96
    omega
  · exact h8

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase108 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep5 : a 5 < a 6)
    (hstep6 : a 6 < a 7)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h7 : a 1 + a 4 = a 2 + a 3)
    (hb95 : a 1 + a 5 = a 2 + a 4)
    (hb96 : a 3 + a 8 = a 5 + a 7)
    (hb97 : a 0 + a 5 = a 1 + a 2)
    (hb98 : a 1 + a 6 ≠ a 2 + a 5)
    (hb102 : a 5 + a 8 ≠ a 6 + a 7) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (1, 6), (2, 5), (2,
    6), (3, 6), (3, 8), (4, 6), (4, 7), (4, 8), (5, 8), (6, 7), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 5), (1, 3)), ((0, 5), (1, 4)), ((1, 6), (2, 5)), ((3, 8), (4,
    6)), ((3, 8), (4, 7)), ((3, 8), (6, 7)), ((4, 8), (6, 7)), ((5, 8), (6, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · change a 0 + a 5 ≠ a 1 + a 3
    clear * - a hstep2 hb97
    omega
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · exact hb98
  · change a 3 + a 8 ≠ a 4 + a 6
    clear * - a hstep1 hstep6 hb95 hb96
    omega
  · change a 3 + a 8 ≠ a 4 + a 7
    clear * - a hstep1 hb95 hb96
    omega
  · change a 3 + a 8 ≠ a 6 + a 7
    clear * - a hstep5 hb96
    omega
  · change a 4 + a 8 ≠ a 6 + a 7
    clear * - a h7 hb96 hb98
    omega
  · exact hb102

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase109 (a : ℕ → ℕ) (A : Finset ℕ) (hcommon : ∀ d : ℕ, (∀ i : Fin 9, d ∣ a i.val) → d ∣ (1 : ℕ))
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep1 : a 1 < a 2)
    (h7 : a 1 + a 4 = a 2 + a 3)
    (hb95 : a 1 + a 5 = a 2 + a 4)
    (hb96 : a 3 + a 8 = a 5 + a 7)
    (hb105 : a 2 + a 8 = a 4 + a 7)
    (hb106 : a 3 + a 6 = a 4 + a 5)
    (hb107 : a 0 + a 6 = a 1 + a 2)
    (hb108 : a 1 + a 8 = a 4 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  exfalso
  apply oma_freiman_size9_complement_impossible_scale (d := a 2 - a 1) hcommon hbig
  · intro i
    fin_cases i
    · refine ⟨0, ?_⟩
      change a 0 = (a 2 - a 1) * 0
      clear * - a hzero hstep1
      omega
    · refine ⟨4, ?_⟩
      change a 1 = (a 2 - a 1) * 4
      clear hbig hb108
      omega
    · refine ⟨5, ?_⟩
      change a 2 = (a 2 - a 1) * 5
      clear hbig hb108
      omega
    · refine ⟨6, ?_⟩
      change a 3 = (a 2 - a 1) * 6
      clear hbig hb108
      omega
    · refine ⟨7, ?_⟩
      change a 4 = (a 2 - a 1) * 7
      clear hbig hb108
      omega
    · refine ⟨8, ?_⟩
      change a 5 = (a 2 - a 1) * 8
      clear hbig hb108
      omega
    · refine ⟨9, ?_⟩
      change a 6 = (a 2 - a 1) * 9
      clear hbig hb108
      omega
    · refine ⟨10, ?_⟩
      change a 7 = (a 2 - a 1) * 10
      clear hbig
      omega
    · refine ⟨12, ?_⟩
      change a 8 = (a 2 - a 1) * 12
      clear hbig
      omega
  · change a 8 ≤ 15 * (a 2 - a 1)
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase110 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep2 : a 2 < a 3)
    (hstep4 : a 4 < a 5)
    (hstep5 : a 5 < a 6)
    (hstep6 : a 6 < a 7)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h5 : a 1 + a 5 ≠ a 6)
    (h7 : a 1 + a 4 = a 2 + a 3)
    (h8 : a 1 + a 8 ≠ a 2 + a 7)
    (hb95 : a 1 + a 5 = a 2 + a 4)
    (hb96 : a 3 + a 8 = a 5 + a 7)
    (hb105 : a 2 + a 8 = a 4 + a 7)
    (hb106 : a 3 + a 6 = a 4 + a 5)
    (hb107 : a 0 + a 6 = a 1 + a 2)
    (hb108 : a 1 + a 8 ≠ a 4 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (1,
    7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 5), (1, 3)), ((0, 5), (1, 4)), ((0, 6), (1, 3)), ((0, 6), (1,
    4)), ((0, 6), (1, 5)), ((1, 7), (2, 6)), ((1, 8), (2, 6)), ((1, 8), (2, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · change a 0 + a 5 ≠ a 1 + a 3
    clear * - a hstep2 hstep5 hb107
    omega
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · change a 0 + a 6 ≠ a 1 + a 3
    clear * - a hstep2 hb107
    omega
  · change a 0 + a 6 ≠ a 1 + a 4
    clear * - a hstep2 hstep4 h7 hb95 hb107
    omega
  · change a 0 + a 6 ≠ a 1 + a 5
    clear * - a hzero h5
    omega
  · change a 1 + a 7 ≠ a 2 + a 6
    clear * - a hb105 hb108
    omega
  · change a 1 + a 8 ≠ a 2 + a 6
    clear hzero hstep2 hstep4 hstep5 h2 h3 h5 h8 hb108
    omega
  · exact h8

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase111 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep5 : a 5 < a 6)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h5 : a 1 + a 5 ≠ a 6)
    (h7 : a 1 + a 4 = a 2 + a 3)
    (hb73 : a 0 + a 4 ≠ a 1 + a 2)
    (hb95 : a 1 + a 5 = a 2 + a 4)
    (hb96 : a 3 + a 8 = a 5 + a 7)
    (hb97 : a 0 + a 5 ≠ a 1 + a 2)
    (hb105 : a 2 + a 8 = a 4 + a 7)
    (hb106 : a 3 + a 6 = a 4 + a 5)
    (hb107 : a 0 + a 6 ≠ a 1 + a 2) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (1, 5), (1,
    6), (2, 6), (2, 8), (3, 6), (3, 8), (4, 6), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (1, 3)), ((0, 5), (1, 2)), ((0, 5), (1,
    3)), ((0, 5), (1, 4)), ((0, 6), (1, 2)), ((0, 6), (1, 3)), ((0, 6), (1, 4)), ((0, 6),
    (1, 5)), ((2, 8), (3, 6)), ((2, 8), (4, 6)), ((3, 8), (4, 6))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear * - a hzero h1
    omega
  · exact hb73
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · exact hb97
  · change a 0 + a 5 ≠ a 1 + a 3
    clear * - a hb73 hb96 hb105
    omega
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · exact hb107
  · change a 0 + a 6 ≠ a 1 + a 3
    clear * - a h7 hb95 hb96 hb97 hb105 hb106
    omega
  · change a 0 + a 6 ≠ a 1 + a 4
    clear * - a hb73 hb96 hb105 hb106
    omega
  · change a 0 + a 6 ≠ a 1 + a 5
    clear * - a hzero h5
    omega
  · change a 2 + a 8 ≠ a 3 + a 6
    clear * - a hstep5 hstep6 hb105 hb106
    omega
  · change a 2 + a 8 ≠ a 4 + a 6
    clear * - a hstep6 hb105
    omega
  · change a 3 + a 8 ≠ a 4 + a 6
    clear * - a hstep1 hstep6 hb95 hb96
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase112 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h7 : a 1 + a 4 = a 2 + a 3)
    (hb73 : a 0 + a 4 ≠ a 1 + a 2)
    (hb95 : a 1 + a 5 = a 2 + a 4)
    (hb96 : a 3 + a 8 = a 5 + a 7)
    (hb97 : a 0 + a 5 ≠ a 1 + a 2)
    (hb105 : a 2 + a 8 = a 4 + a 7)
    (hb106 : a 3 + a 6 ≠ a 4 + a 5) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (2,
    5), (2, 6), (2, 8), (3, 6), (3, 8), (4, 6), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (1, 3)), ((0, 5), (1, 2)), ((0, 5), (1,
    3)), ((0, 5), (1, 4)), ((1, 6), (2, 5)), ((2, 8), (3, 6)), ((2, 8), (4, 6)), ((3, 8),
    (4, 6))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear * - a hzero h1
    omega
  · exact hb73
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · exact hb97
  · change a 0 + a 5 ≠ a 1 + a 3
    clear * - a hb73 hb96 hb105
    omega
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · change a 1 + a 6 ≠ a 2 + a 5
    clear * - a h7 hb106
    omega
  · change a 2 + a 8 ≠ a 3 + a 6
    clear * - a hstep1 hstep6 h7 hb105
    omega
  · change a 2 + a 8 ≠ a 4 + a 6
    clear * - a hstep6 hb105
    omega
  · change a 3 + a 8 ≠ a 4 + a 6
    clear * - a hstep1 hstep6 hb95 hb96
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase113 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep5 : a 5 < a 6)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h6 : a 1 + a 7 ≠ a 8)
    (h7 : a 1 + a 4 = a 2 + a 3)
    (h8 : a 1 + a 8 ≠ a 2 + a 7)
    (hb73 : a 0 + a 4 ≠ a 1 + a 2)
    (hb95 : a 1 + a 5 = a 2 + a 4)
    (hb96 : a 3 + a 8 = a 5 + a 7)
    (hb97 : a 0 + a 5 ≠ a 1 + a 2)
    (hb105 : a 2 + a 8 ≠ a 4 + a 7) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (1, 8), (2,
    5), (2, 6), (2, 7), (3, 7), (3, 8), (4, 7), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (1, 3)), ((0, 5), (1, 2)), ((0, 5), (1,
    3)), ((0, 5), (1, 4)), ((1, 8), (2, 5)), ((1, 8), (2, 6)), ((1, 8), (2, 7)), ((1, 8),
    (3, 7)), ((1, 8), (4, 7)), ((3, 8), (4, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear * - a hzero h1
    omega
  · exact hb73
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · exact hb97
  · change a 0 + a 5 ≠ a 1 + a 3
    clear * - a hzero h6 hb96
    omega
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · change a 1 + a 8 ≠ a 2 + a 5
    clear * - a hstep1 hstep5 hstep6 h7 hb95 hb96
    omega
  · change a 1 + a 8 ≠ a 2 + a 6
    clear * - a hstep1 hstep6 h7 hb95 hb96
    omega
  · exact h8
  · change a 1 + a 8 ≠ a 3 + a 7
    clear * - a h7 hb105
    omega
  · change a 1 + a 8 ≠ a 4 + a 7
    clear * - a hstep2 hb95 hb96
    omega
  · change a 3 + a 8 ≠ a 4 + a 7
    clear * - a hstep1 hb95 hb96
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase114 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h6 : a 1 + a 7 ≠ a 8)
    (h7 : a 1 + a 4 = a 2 + a 3)
    (h8 : a 1 + a 8 ≠ a 2 + a 7)
    (hb73 : a 0 + a 4 ≠ a 1 + a 2)
    (hb95 : a 1 + a 5 = a 2 + a 4)
    (hb109 : a 1 + a 6 = a 2 + a 5)
    (hb110 : a 3 + a 8 = a 6 + a 7)
    (hb111 : a 1 + a 7 = a 2 + a 6)
    (hb112 : a 2 + a 7 = a 3 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1,
    7), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (1, 3)), ((0, 5), (1, 2)), ((0, 5), (1,
    3)), ((0, 5), (1, 4)), ((1, 8), (2, 7)), ((1, 8), (3, 7)), ((2, 8), (3, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear * - a hzero h1
    omega
  · exact hb73
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · change a 0 + a 5 ≠ a 1 + a 2
    clear hstep1 h1 h2 h3 h7 h8 hb73 hb95
    omega
  · change a 0 + a 5 ≠ a 1 + a 3
    clear * - a hb73 hb95 hb111 hb112
    omega
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · exact h8
  · change a 1 + a 8 ≠ a 3 + a 7
    clear hzero h1 h2 h3 h6 h8 hb73
    omega
  · change a 2 + a 8 ≠ a 3 + a 7
    clear hzero h1 h2 h3 h6 h8 hb73
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase115 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h7 : a 1 + a 4 = a 2 + a 3)
    (hb73 : a 0 + a 4 ≠ a 1 + a 2)
    (hb95 : a 1 + a 5 = a 2 + a 4)
    (hb96 : a 3 + a 8 ≠ a 5 + a 7)
    (hb109 : a 1 + a 6 = a 2 + a 5)
    (hb110 : a 3 + a 8 = a 6 + a 7)
    (hb111 : a 1 + a 7 = a 2 + a 6)
    (hb112 : a 2 + a 7 ≠ a 3 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (3, 4), (3,
    5), (3, 6), (3, 7), (3, 8), (4, 7), (4, 8), (5, 7), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (1, 3)), ((1, 5), (3, 4)), ((1, 6), (3,
    4)), ((1, 6), (3, 5)), ((3, 8), (4, 7)), ((3, 8), (5, 7)), ((4, 8), (5, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear * - a hzero h1
    omega
  · exact hb73
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · change a 1 + a 5 ≠ a 3 + a 4
    clear * - a hstep2 hb95
    omega
  · change a 1 + a 6 ≠ a 3 + a 4
    clear * - a hb95 hb109 hb111 hb112
    omega
  · change a 1 + a 6 ≠ a 3 + a 5
    clear * - a hstep2 hb109
    omega
  · change a 3 + a 8 ≠ a 4 + a 7
    clear * - a hstep1 hb95 hb109 hb110
    omega
  · exact hb96
  · change a 4 + a 8 ≠ a 5 + a 7
    clear * - a hstep1 h7 hb109 hb110
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase116 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h7 : a 1 + a 4 = a 2 + a 3)
    (hb73 : a 0 + a 4 ≠ a 1 + a 2)
    (hb95 : a 1 + a 5 = a 2 + a 4)
    (hb96 : a 3 + a 8 ≠ a 5 + a 7)
    (hb109 : a 1 + a 6 = a 2 + a 5)
    (hb110 : a 3 + a 8 = a 6 + a 7)
    (hb111 : a 1 + a 7 ≠ a 2 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (2,
    6), (2, 7), (3, 7), (3, 8), (4, 7), (4, 8), (5, 7), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (1, 3)), ((1, 7), (2, 6)), ((3, 8), (4,
    7)), ((3, 8), (5, 7)), ((4, 8), (5, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear * - a hzero h1
    omega
  · exact hb73
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · exact hb111
  · change a 3 + a 8 ≠ a 4 + a 7
    clear * - a hstep1 hb95 hb109 hb110
    omega
  · exact hb96
  · change a 4 + a 8 ≠ a 5 + a 7
    clear * - a hstep1 h7 hb109 hb110
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase117 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h7 : a 1 + a 4 = a 2 + a 3)
    (h8 : a 1 + a 8 ≠ a 2 + a 7)
    (hb73 : a 0 + a 4 ≠ a 1 + a 2)
    (hb95 : a 1 + a 5 = a 2 + a 4)
    (hb96 : a 3 + a 8 ≠ a 5 + a 7)
    (hb109 : a 1 + a 6 = a 2 + a 5)
    (hb110 : a 3 + a 8 ≠ a 6 + a 7) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (2, 6), (2,
    7), (3, 7), (3, 8), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (1, 3)), ((3, 8), (4, 7)), ((3, 8), (5,
    7)), ((3, 8), (6, 7)), ((4, 8), (5, 7)), ((4, 8), (6, 7)), ((5, 8), (6, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear * - a hzero h1
    omega
  · exact hb73
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · change a 3 + a 8 ≠ a 4 + a 7
    clear * - a h7 h8
    omega
  · exact hb96
  · exact hb110
  · change a 4 + a 8 ≠ a 5 + a 7
    clear * - a h8 hb95
    omega
  · change a 4 + a 8 ≠ a 6 + a 7
    clear * - a h7 hb96 hb109
    omega
  · change a 5 + a 8 ≠ a 6 + a 7
    clear * - a h8 hb109
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase118 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h7 : a 1 + a 4 = a 2 + a 3)
    (h8 : a 1 + a 8 ≠ a 2 + a 7)
    (hb73 : a 0 + a 4 ≠ a 1 + a 2)
    (hb95 : a 1 + a 5 = a 2 + a 4)
    (hb96 : a 3 + a 8 ≠ a 5 + a 7)
    (hb109 : a 1 + a 6 ≠ a 2 + a 5) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (2, 5), (2,
    6), (2, 7), (3, 7), (3, 8), (4, 7), (4, 8), (5, 7), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (1, 3)), ((1, 6), (2, 5)), ((3, 8), (4,
    7)), ((3, 8), (5, 7)), ((4, 8), (5, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear * - a hzero h1
    omega
  · exact hb73
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · exact hb109
  · change a 3 + a 8 ≠ a 4 + a 7
    clear * - a h7 h8
    omega
  · exact hb96
  · change a 4 + a 8 ≠ a 5 + a 7
    clear * - a h8 hb95
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase119 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep4 : a 4 < a 5)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (h5 : a 1 + a 5 ≠ a 6)
    (h7 : a 1 + a 4 = a 2 + a 3)
    (h8 : a 1 + a 8 ≠ a 2 + a 7)
    (hb73 : a 0 + a 4 ≠ a 1 + a 2)
    (hb113 : a 2 + a 7 = a 3 + a 6)
    (hb114 : a 2 + a 6 = a 3 + a 5)
    (hb115 : a 1 + a 6 = a 2 + a 4)
    (hb116 : a 1 + a 7 = a 2 + a 5) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (1, 4), (1, 5), (1, 6), (1,
    7), (2, 6), (2, 7), (3, 7), (3, 8), (4, 7), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 5), (1, 4)), ((0, 6), (1, 4)), ((0, 6), (1, 5)), ((0, 7), (1, 4)), ((0, 7), (1,
    5)), ((0, 7), (1, 6)), ((0, 7), (2, 6)), ((1, 7), (2, 6)), ((3, 8), (4, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · change a 0 + a 6 ≠ a 1 + a 4
    clear * - a hzero h2 h7 hb115
    omega
  · change a 0 + a 6 ≠ a 1 + a 5
    clear * - a hzero h5
    omega
  · change a 0 + a 7 ≠ a 1 + a 4
    clear * - a h7 hb73 hb113 hb115
    omega
  · change a 0 + a 7 ≠ a 1 + a 5
    clear * - a hzero h2 h7 hb116
    omega
  · change a 0 + a 7 ≠ a 1 + a 6
    clear * - a hzero h4
    omega
  · change a 0 + a 7 ≠ a 2 + a 6
    clear hzero h2 h3 h4 h5 h7 h8 hb73 hb116
    omega
  · change a 1 + a 7 ≠ a 2 + a 6
    clear * - a hstep4 hb113 hb114 hb115
    omega
  · change a 3 + a 8 ≠ a 4 + a 7
    clear * - a h7 h8
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase120 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hstep2 : a 2 < a 3)
    (hstep4 : a 4 < a 5)
    (hstep5 : a 5 < a 6)
    (h7 : a 1 + a 4 = a 2 + a 3)
    (hb113 : a 2 + a 7 = a 3 + a 6)
    (hb114 : a 2 + a 6 = a 3 + a 5)
    (hb115 : a 1 + a 6 = a 2 + a 4)
    (hb116 : a 1 + a 7 ≠ a 2 + a 5) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (1, 4), (1, 5), (1, 6), (1, 7), (2, 5), (2, 6), (2,
    7), (3, 7), (4, 5), (4, 6), (4, 7), (5, 6), (5, 7), (5, 8), (6, 8), (7, 8)]
    [((1, 6), (2, 5)), ((1, 6), (4, 5)), ((1, 7), (2, 5)), ((1, 7), (2, 6)), ((1, 7), (4,
    5)), ((1, 7), (4, 6)), ((1, 7), (5, 6)), ((2, 6), (4, 5)), ((2, 7), (4, 5)), ((2, 7),
    (4, 6)), ((2, 7), (5, 6)), ((3, 7), (4, 5)), ((3, 7), (4, 6)), ((3, 7), (5, 6)), ((4,
    7), (5, 6))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 1 + a 6 ≠ a 2 + a 5
    clear * - a hstep4 hb115
    omega
  · change a 1 + a 6 ≠ a 4 + a 5
    clear hb113 hb114 hb116
    omega
  · exact hb116
  · change a 1 + a 7 ≠ a 2 + a 6
    clear hstep2 hstep5 h7 hb116
    omega
  · change a 1 + a 7 ≠ a 4 + a 5
    clear hstep2 hb114 hb116
    omega
  · change a 1 + a 7 ≠ a 4 + a 6
    clear hstep2 hb114 hb116
    omega
  · change a 1 + a 7 ≠ a 5 + a 6
    clear hstep2 hb114 hb116
    omega
  · change a 2 + a 6 ≠ a 4 + a 5
    clear hstep5 hb113 hb114 hb116
    omega
  · change a 2 + a 7 ≠ a 4 + a 5
    clear hstep2 hstep5 hb114 hb116
    omega
  · change a 2 + a 7 ≠ a 4 + a 6
    clear hstep2 hb114 hb116
    omega
  · change a 2 + a 7 ≠ a 5 + a 6
    clear hstep2 hb114 hb116
    omega
  · change a 3 + a 7 ≠ a 4 + a 5
    clear * - a h7 hb116
    omega
  · change a 3 + a 7 ≠ a 4 + a 6
    clear hstep2 hstep5 hb116
    omega
  · change a 3 + a 7 ≠ a 5 + a 6
    clear hstep2 hstep5 hb116
    omega
  · change a 4 + a 7 ≠ a 5 + a 6
    clear * - a hb115 hb116
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase121 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h7 : a 1 + a 4 = a 2 + a 3)
    (h8 : a 1 + a 8 ≠ a 2 + a 7)
    (hb73 : a 0 + a 4 ≠ a 1 + a 2)
    (hb95 : a 1 + a 5 ≠ a 2 + a 4)
    (hb113 : a 2 + a 7 = a 3 + a 6)
    (hb114 : a 2 + a 6 = a 3 + a 5)
    (hb115 : a 1 + a 6 ≠ a 2 + a 4)
    (hb117 : a 1 + a 6 = a 2 + a 5) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (2,
    4), (2, 7), (3, 7), (4, 7), (5, 6), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (1, 3)), ((1, 5), (2, 4)), ((1, 6), (2,
    4)), ((1, 7), (2, 4)), ((1, 7), (5, 6)), ((2, 7), (5, 6)), ((3, 7), (5, 6)), ((4, 7),
    (5, 6)), ((5, 8), (6, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear * - a hzero h1
    omega
  · exact hb73
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · exact hb95
  · exact hb115
  · change a 1 + a 7 ≠ a 2 + a 4
    clear * - a hstep4 hstep6 hb117
    omega
  · change a 1 + a 7 ≠ a 5 + a 6
    clear * - a hstep1 hstep3 hstep4 hb113
    omega
  · change a 2 + a 7 ≠ a 5 + a 6
    clear * - a hstep3 hstep4 hb113
    omega
  · change a 3 + a 7 ≠ a 5 + a 6
    clear * - a hstep4 h7 hb113 hb114 hb117
    omega
  · change a 4 + a 7 ≠ a 5 + a 6
    clear * - a hb95 hb113 hb114 hb117
    omega
  · change a 5 + a 8 ≠ a 6 + a 7
    clear * - a h8 hb117
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase122 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h7 : a 1 + a 4 = a 2 + a 3)
    (h8 : a 1 + a 8 ≠ a 2 + a 7)
    (hb73 : a 0 + a 4 ≠ a 1 + a 2)
    (hb95 : a 1 + a 5 ≠ a 2 + a 4)
    (hb115 : a 1 + a 6 ≠ a 2 + a 4)
    (hb117 : a 1 + a 6 ≠ a 2 + a 5) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2,
    5), (2, 6), (2, 7), (3, 7), (3, 8), (4, 7), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (1, 3)), ((1, 5), (2, 4)), ((1, 6), (2,
    4)), ((1, 6), (2, 5)), ((3, 8), (4, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear * - a hzero h1
    omega
  · exact hb73
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · exact hb95
  · exact hb115
  · exact hb117
  · change a 3 + a 8 ≠ a 4 + a 7
    clear * - a h7 h8
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase123 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep5 : a 5 < a 6)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h7 : a 1 + a 4 = a 2 + a 3)
    (h8 : a 1 + a 8 ≠ a 2 + a 7)
    (hb73 : a 0 + a 4 ≠ a 1 + a 2)
    (hb95 : a 1 + a 5 ≠ a 2 + a 4)
    (hb113 : a 2 + a 7 = a 3 + a 6)
    (hb114 : a 2 + a 6 ≠ a 3 + a 5) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (2, 4), (2, 5), (2,
    6), (2, 7), (3, 5), (3, 7), (3, 8), (4, 7), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (1, 3)), ((1, 5), (2, 4)), ((2, 6), (3,
    5)), ((2, 7), (3, 5)), ((3, 8), (4, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear * - a hzero h1
    omega
  · exact hb73
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · exact hb95
  · exact hb114
  · change a 2 + a 7 ≠ a 3 + a 5
    clear * - a hstep5 hb113
    omega
  · change a 3 + a 8 ≠ a 4 + a 7
    clear * - a h7 h8
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase124 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h7 : a 1 + a 4 = a 2 + a 3)
    (h8 : a 1 + a 8 ≠ a 2 + a 7)
    (hb73 : a 0 + a 4 ≠ a 1 + a 2)
    (hb95 : a 1 + a 5 ≠ a 2 + a 4)
    (hb113 : a 2 + a 7 ≠ a 3 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (2, 4), (2, 5), (2,
    6), (2, 7), (3, 6), (3, 7), (3, 8), (4, 7), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (1, 3)), ((1, 5), (2, 4)), ((2, 7), (3,
    6)), ((3, 8), (4, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear * - a hzero h1
    omega
  · exact hb73
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · exact hb95
  · exact hb113
  · change a 3 + a 8 ≠ a 4 + a 7
    clear * - a h7 h8
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase125 (a : ℕ → ℕ) (A : Finset ℕ) (hcommon : ∀ d : ℕ, (∀ i : Fin 9, d ∣ a i.val) → d ∣ (1 : ℕ))
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep2 : a 2 < a 3)
    (h4 : a 1 + a 6 = a 7)
    (hb118 : a 4 + a 8 = a 5 + a 7)
    (hb119 : a 5 + a 8 = a 6 + a 7)
    (hb120 : a 3 + a 7 = a 5 + a 6)
    (hb121 : a 0 + a 4 = a 1 + a 2)
    (hb122 : a 3 + a 8 = a 4 + a 7)
    (hb123 : a 0 + a 7 = a 2 + a 4) :
    20 ≤ (restrictedSumset A).card := by
  exfalso
  apply oma_freiman_size9_complement_impossible_scale (d := a 3 - a 2) hcommon hbig
  · intro i
    fin_cases i
    · refine ⟨0, ?_⟩
      change a 0 = (a 3 - a 2) * 0
      clear * - a hzero hstep2
      omega
    · refine ⟨2, ?_⟩
      change a 1 = (a 3 - a 2) * 2
      clear hbig hb119 hb123
      omega
    · refine ⟨4, ?_⟩
      change a 2 = (a 3 - a 2) * 4
      clear hbig
      omega
    · refine ⟨5, ?_⟩
      change a 3 = (a 3 - a 2) * 5
      clear hbig
      omega
    · refine ⟨6, ?_⟩
      change a 4 = (a 3 - a 2) * 6
      clear hbig
      omega
    · refine ⟨7, ?_⟩
      change a 5 = (a 3 - a 2) * 7
      clear hbig
      omega
    · refine ⟨8, ?_⟩
      change a 6 = (a 3 - a 2) * 8
      clear hbig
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
private theorem freimanSizeNineCase126 (a : ℕ → ℕ) (A : Finset ℕ) (hcommon : ∀ d : ℕ, (∀ i : Fin 9, d ∣ a i.val) → d ∣ (1 : ℕ))
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep2 : a 2 < a 3)
    (h4 : a 1 + a 6 = a 7)
    (hb118 : a 4 + a 8 = a 5 + a 7)
    (hb119 : a 5 + a 8 = a 6 + a 7)
    (hb120 : a 3 + a 7 = a 5 + a 6)
    (hb121 : a 0 + a 4 = a 1 + a 2)
    (hb122 : a 3 + a 8 = a 4 + a 7)
    (hb124 : a 0 + a 8 = a 2 + a 4) :
    20 ≤ (restrictedSumset A).card := by
  exfalso
  apply oma_freiman_size9_complement_impossible_scale (d := a 3 - a 2) hcommon hbig
  · intro i
    fin_cases i
    · refine ⟨0, ?_⟩
      change a 0 = (a 3 - a 2) * 0
      clear * - a hzero hstep2
      omega
    · refine ⟨2, ?_⟩
      change a 1 = (a 3 - a 2) * 2
      clear hbig hb119 hb124
      omega
    · refine ⟨5, ?_⟩
      change a 2 = (a 3 - a 2) * 5
      clear hbig
      omega
    · refine ⟨6, ?_⟩
      change a 3 = (a 3 - a 2) * 6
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
private theorem freimanSizeNineCase127 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (h4 : a 1 + a 6 = a 7)
    (h5 : a 1 + a 4 ≠ a 2 + a 3)
    (hb118 : a 4 + a 8 = a 5 + a 7)
    (hb119 : a 5 + a 8 = a 6 + a 7)
    (hb120 : a 3 + a 7 = a 5 + a 6)
    (hb121 : a 0 + a 4 = a 1 + a 2)
    (hb122 : a 3 + a 8 = a 4 + a 7)
    (hb123 : a 0 + a 7 ≠ a 2 + a 4)
    (hb124 : a 0 + a 8 ≠ a 2 + a 4) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (1, 5), (2, 3), (2, 4), (2,
    5), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (2, 3)), ((0, 5), (2, 3)), ((0, 5), (2, 4)), ((0, 6), (1, 5)), ((0, 6), (2,
    3)), ((0, 6), (2, 4)), ((0, 6), (2, 5)), ((0, 7), (1, 5)), ((0, 7), (2, 3)), ((0, 7),
    (2, 4)), ((0, 7), (2, 5)), ((0, 7), (2, 6)), ((0, 7), (3, 6)), ((1, 5), (2, 3)), ((1,
    5), (2, 4)), ((2, 7), (3, 6)), ((2, 8), (3, 6))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 2 + a 3
    clear * - a hstep1 hstep2 hb121
    omega
  · change a 0 + a 5 ≠ a 2 + a 3
    clear * - a hzero hstep1 h4 hb120
    omega
  · change a 0 + a 5 ≠ a 2 + a 4
    clear * - a hstep1 hstep2 hb118 hb121 hb122
    omega
  · change a 0 + a 6 ≠ a 1 + a 5
    clear * - a hstep2 hb119 hb121 hb122
    omega
  · change a 0 + a 6 ≠ a 2 + a 3
    clear * - a hzero h4 h5 hb119 hb120 hb122
    omega
  · change a 0 + a 6 ≠ a 2 + a 4
    clear * - a hzero hstep1 h4 hb119 hb120 hb122
    omega
  · change a 0 + a 6 ≠ a 2 + a 5
    clear * - a hstep1 hstep2 hb119 hb121 hb122
    omega
  · change a 0 + a 7 ≠ a 1 + a 5
    clear hstep1 hstep2 h5 hb121 hb123 hb124
    omega
  · change a 0 + a 7 ≠ a 2 + a 3
    clear * - a hb122 hb124
    omega
  · exact hb123
  · change a 0 + a 7 ≠ a 2 + a 5
    clear * - a hzero h4 h5 hb119 hb122
    omega
  · change a 0 + a 7 ≠ a 2 + a 6
    clear * - a hzero hstep1 h4
    omega
  · change a 0 + a 7 ≠ a 3 + a 6
    clear * - a hzero hstep1 hstep2 h4
    omega
  · change a 1 + a 5 ≠ a 2 + a 3
    clear * - a hzero h4 hb119 hb122 hb123
    omega
  · change a 1 + a 5 ≠ a 2 + a 4
    clear * - a h5 hb118 hb122
    omega
  · change a 2 + a 7 ≠ a 3 + a 6
    clear hstep1 hstep2 h5 hb119 hb123 hb124
    omega
  · change a 2 + a 8 ≠ a 3 + a 6
    clear * - a hzero hstep0 h4 hb118 hb120 hb121
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase128 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (h3 : a 1 + a 4 ≠ a 5)
    (h4 : a 1 + a 6 = a 7)
    (h5 : a 1 + a 4 ≠ a 2 + a 3)
    (hb118 : a 4 + a 8 = a 5 + a 7)
    (hb119 : a 5 + a 8 = a 6 + a 7)
    (hb120 : a 3 + a 7 = a 5 + a 6)
    (hb121 : a 0 + a 4 = a 1 + a 2)
    (hb122 : a 3 + a 8 ≠ a 4 + a 7) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 4), (2, 3), (2, 4), (2, 5), (2, 6), (2,
    7), (2, 8), (3, 6), (3, 8), (4, 5), (4, 7), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (2, 3)), ((0, 5), (1, 4)), ((0, 5), (2, 3)), ((0, 5), (2, 4)), ((1, 4), (2,
    3)), ((2, 6), (4, 5)), ((2, 7), (3, 6)), ((2, 7), (4, 5)), ((2, 8), (3, 6)), ((2, 8),
    (4, 5)), ((2, 8), (4, 7)), ((3, 6), (4, 5)), ((3, 8), (4, 5)), ((3, 8), (4, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 2 + a 3
    clear * - a hstep1 hstep2 hb121
    omega
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · change a 0 + a 5 ≠ a 2 + a 3
    clear * - a hzero hstep1 h4 hb120
    omega
  · change a 0 + a 5 ≠ a 2 + a 4
    clear * - a hzero hstep1 hstep3 h4 hb120
    omega
  · exact h5
  · change a 2 + a 6 ≠ a 4 + a 5
    clear hstep0 hstep1 hstep2 hstep4 h3 h5 hb122
    omega
  · change a 2 + a 7 ≠ a 3 + a 6
    clear * - a hzero hstep3 h4 hb121
    omega
  · change a 2 + a 7 ≠ a 4 + a 5
    clear hstep0 hstep1 hstep3 hstep4 h3 h5 hb122
    omega
  · change a 2 + a 8 ≠ a 3 + a 6
    clear * - a hzero hstep0 h4 hb118 hb120 hb121
    omega
  · change a 2 + a 8 ≠ a 4 + a 5
    clear hstep0 hstep1 hstep3 hstep4 h3 h5 hb122
    omega
  · change a 2 + a 8 ≠ a 4 + a 7
    clear * - a hzero hstep3 h4 hb118 hb120 hb121
    omega
  · change a 3 + a 6 ≠ a 4 + a 5
    clear * - a hb119 hb122
    omega
  · change a 3 + a 8 ≠ a 4 + a 5
    clear * - a hstep4 hb118 hb119 hb120
    omega
  · exact hb122

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase129 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (h1 : a 1 + a 2 ≠ a 3)
    (h3 : a 1 + a 4 ≠ a 5)
    (h4 : a 1 + a 6 = a 7)
    (h5 : a 1 + a 4 ≠ a 2 + a 3)
    (hb118 : a 4 + a 8 = a 5 + a 7)
    (hb120 : a 3 + a 7 = a 5 + a 6)
    (hb121 : a 0 + a 4 ≠ a 1 + a 2) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 4), (2, 3), (2, 4), (2, 5), (2,
    6), (2, 7), (3, 6), (3, 7), (3, 8), (4, 6), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (2, 3)), ((0, 5), (1, 2)), ((0, 5), (1,
    4)), ((0, 5), (2, 3)), ((0, 5), (2, 4)), ((1, 4), (2, 3)), ((2, 7), (3, 6)), ((2, 7),
    (4, 6)), ((3, 7), (4, 6)), ((3, 8), (4, 6))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear * - a hzero h1
    omega
  · exact hb121
  · change a 0 + a 4 ≠ a 2 + a 3
    clear hstep2 hstep3 h1 h3 h5 hb118 hb121
    omega
  · change a 0 + a 5 ≠ a 1 + a 2
    clear * - a hzero hstep2 h4 hb120
    omega
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · change a 0 + a 5 ≠ a 2 + a 3
    clear * - a hzero hstep1 h4 hb120
    omega
  · change a 0 + a 5 ≠ a 2 + a 4
    clear hstep2 hstep4 h1 h3 h5 hb118 hb121
    omega
  · exact h5
  · change a 2 + a 7 ≠ a 3 + a 6
    clear * - a h1 h4
    omega
  · change a 2 + a 7 ≠ a 4 + a 6
    clear * - a hzero h4 hb121
    omega
  · change a 3 + a 7 ≠ a 4 + a 6
    clear * - a hstep4 hb120
    omega
  · change a 3 + a 8 ≠ a 4 + a 6
    clear * - a hstep4 hb118 hb120
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase130 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep0 : a 0 < a 1)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (hstep5 : a 5 < a 6)
    (hstep6 : a 6 < a 7)
    (h3 : a 1 + a 4 ≠ a 5)
    (h4 : a 1 + a 6 = a 7)
    (h5 : a 1 + a 4 ≠ a 2 + a 3)
    (hb118 : a 4 + a 8 = a 5 + a 7)
    (hb119 : a 5 + a 8 = a 6 + a 7)
    (hb120 : a 3 + a 7 ≠ a 5 + a 6)
    (hb125 : a 2 + a 6 = a 3 + a 5)
    (hb126 : a 1 + a 5 = a 2 + a 4)
    (hb127 : a 0 + a 5 = a 1 + a 2) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1,
    7), (1, 8), (2, 3), (2, 8), (3, 6), (3, 8), (4, 5), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (2, 3)), ((0, 5), (1, 4)), ((0, 5), (2, 3)), ((0, 6), (1, 4)), ((0, 6), (1,
    5)), ((0, 6), (2, 3)), ((0, 6), (4, 5)), ((0, 7), (1, 4)), ((0, 7), (1, 5)), ((0, 7),
    (2, 3)), ((0, 7), (3, 6)), ((0, 7), (4, 5)), ((0, 8), (1, 4)), ((0, 8), (1, 5)), ((0,
    8), (1, 7)), ((0, 8), (2, 3)), ((0, 8), (3, 6)), ((0, 8), (4, 5)), ((1, 4), (2, 3)),
    ((1, 5), (2, 3)), ((1, 7), (2, 3)), ((1, 7), (3, 6)), ((1, 7), (4, 5)), ((1, 8), (2,
    3)), ((1, 8), (3, 6)), ((1, 8), (4, 5)), ((2, 8), (3, 6)), ((2, 8), (4, 5)), ((3, 6),
    (4, 5)), ((3, 8), (4, 5))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 2 + a 3
    clear * - a hstep1 hb118 hb119 hb125 hb126 hb127
    omega
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · change a 0 + a 5 ≠ a 2 + a 3
    clear * - a hstep1 hstep2 hb127
    omega
  · change a 0 + a 6 ≠ a 1 + a 4
    clear * - a hstep3 hb125 hb127
    omega
  · change a 0 + a 6 ≠ a 1 + a 5
    clear * - a hstep1 hstep3 hb125 hb126 hb127
    omega
  · change a 0 + a 6 ≠ a 2 + a 3
    clear * - a hstep1 hb125 hb127
    omega
  · change a 0 + a 6 ≠ a 4 + a 5
    clear * - a hstep0 hstep3 hb118 hb119 hb125 hb126 hb127
    omega
  · change a 0 + a 7 ≠ a 1 + a 4
    clear * - a hzero hstep4 hstep5 h4
    omega
  · change a 0 + a 7 ≠ a 1 + a 5
    clear * - a hb120 hb125 hb127
    omega
  · change a 0 + a 7 ≠ a 2 + a 3
    clear * - a hzero hstep2 hstep3 h4 hb125 hb126
    omega
  · change a 0 + a 7 ≠ a 3 + a 6
    clear * - a hzero hstep1 h4 hb118 hb119 hb125 hb126
    omega
  · change a 0 + a 7 ≠ a 4 + a 5
    clear hstep0 hstep1 hstep2 hstep4 hstep5 hstep6 h3 h5 hb120
    omega
  · change a 0 + a 8 ≠ a 1 + a 4
    clear * - a hzero hstep1 h4 hb118 hb119 hb126
    omega
  · change a 0 + a 8 ≠ a 1 + a 5
    clear * - a hzero hstep1 h4 hb118 hb119 hb126
    omega
  · change a 0 + a 8 ≠ a 1 + a 7
    clear * - a hstep0 hstep3 hb118 hb119 hb125 hb127
    omega
  · change a 0 + a 8 ≠ a 2 + a 3
    clear * - a hstep6 hb118 hb125 hb126 hb127
    omega
  · change a 0 + a 8 ≠ a 3 + a 6
    clear * - a hzero hstep1 h4 hb119 hb125
    omega
  · change a 0 + a 8 ≠ a 4 + a 5
    clear * - a hzero hstep3 h4 hb118 hb125 hb126
    omega
  · exact h5
  · change a 1 + a 5 ≠ a 2 + a 3
    clear * - a hstep3 hb126
    omega
  · change a 1 + a 7 ≠ a 2 + a 3
    clear * - a hstep3 hstep5 hstep6 hb126
    omega
  · change a 1 + a 7 ≠ a 3 + a 6
    clear * - a hzero hstep3 h4 hb126 hb127
    omega
  · change a 1 + a 7 ≠ a 4 + a 5
    clear * - a hb120 hb125 hb126
    omega
  · change a 1 + a 8 ≠ a 2 + a 3
    clear * - a hstep0 hstep6 hb118 hb125 hb126 hb127
    omega
  · change a 1 + a 8 ≠ a 3 + a 6
    clear hstep0 hstep1 hstep2 hstep4 hstep5 hstep6 h3 h5 hb120
    omega
  · change a 1 + a 8 ≠ a 4 + a 5
    clear * - a hzero hstep1 h4 hb118 hb119 hb126 hb127
    omega
  · change a 2 + a 8 ≠ a 3 + a 6
    clear * - a hstep6 hb119 hb125
    omega
  · change a 2 + a 8 ≠ a 4 + a 5
    clear * - a hzero hstep1 h4 hb118 hb119 hb126 hb127
    omega
  · change a 3 + a 6 ≠ a 4 + a 5
    clear * - a h5 hb118 hb119 hb126
    omega
  · change a 3 + a 8 ≠ a 4 + a 5
    clear * - a hzero hstep1 h4 hb118 hb119 hb125 hb126 hb127
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase131 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep1 : a 1 < a 2)
    (hstep3 : a 3 < a 4)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h4 : a 1 + a 6 = a 7)
    (hb118 : a 4 + a 8 = a 5 + a 7)
    (hb119 : a 5 + a 8 = a 6 + a 7)
    (hb120 : a 3 + a 7 ≠ a 5 + a 6)
    (hb125 : a 2 + a 6 = a 3 + a 5)
    (hb126 : a 1 + a 5 = a 2 + a 4)
    (hb127 : a 0 + a 5 ≠ a 1 + a 2) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 7), (0, 8), (1, 2), (1, 3), (1, 4), (1,
    5), (1, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 6), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (1, 3)), ((0, 5), (1, 2)), ((0, 5), (1,
    3)), ((0, 5), (1, 4)), ((0, 7), (1, 2)), ((0, 7), (1, 3)), ((0, 7), (1, 4)), ((0, 7),
    (1, 5)), ((0, 7), (4, 5)), ((0, 7), (4, 6)), ((0, 7), (5, 6)), ((0, 8), (1, 2)), ((0,
    8), (1, 3)), ((0, 8), (1, 4)), ((0, 8), (1, 5)), ((0, 8), (4, 5)), ((0, 8), (4, 6)),
    ((0, 8), (4, 7)), ((0, 8), (5, 6)), ((1, 8), (4, 5)), ((1, 8), (4, 6)), ((1, 8), (4,
    7)), ((1, 8), (5, 6)), ((4, 7), (5, 6)), ((4, 8), (5, 6))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear * - a hzero h1
    omega
  · change a 0 + a 4 ≠ a 1 + a 2
    clear * - a hzero h4 hb118 hb119 hb120 hb125
    omega
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · exact hb127
  · change a 0 + a 5 ≠ a 1 + a 3
    clear * - a hzero h4 hb120
    omega
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · change a 0 + a 7 ≠ a 1 + a 2
    clear hstep0 hstep6 h1 h2 h3 hb120 hb127
    omega
  · change a 0 + a 7 ≠ a 1 + a 3
    clear hstep0 hstep6 h1 h2 h3 hb120 hb125 hb127
    omega
  · change a 0 + a 7 ≠ a 1 + a 4
    clear * - a hzero hstep1 h4 hb118 hb119 hb126
    omega
  · change a 0 + a 7 ≠ a 1 + a 5
    clear * - a hzero hstep1 h4 hb118 hb119 hb126
    omega
  · change a 0 + a 7 ≠ a 4 + a 5
    clear * - a hzero hstep1 hstep3 h4 hb125
    omega
  · change a 0 + a 7 ≠ a 4 + a 6
    clear hstep0 hstep6 h1 h2 h3 hb120 hb127
    omega
  · change a 0 + a 7 ≠ a 5 + a 6
    clear hstep0 hstep6 h1 h2 h3 hb120 hb127
    omega
  · change a 0 + a 8 ≠ a 1 + a 2
    clear hstep0 hstep6 h1 h2 h3 hb120 hb127
    omega
  · change a 0 + a 8 ≠ a 1 + a 3
    clear hstep0 hstep6 h1 h2 h3 hb120 hb125 hb127
    omega
  · change a 0 + a 8 ≠ a 1 + a 4
    clear * - a hzero hstep1 h4 hb118 hb119 hb126
    omega
  · change a 0 + a 8 ≠ a 1 + a 5
    clear * - a hzero hstep1 h4 hb118 hb119 hb126
    omega
  · change a 0 + a 8 ≠ a 4 + a 5
    clear * - a hzero hstep3 h4 hb118 hb125 hb126
    omega
  · change a 0 + a 8 ≠ a 4 + a 6
    clear * - a hzero hstep1 hstep3 h4 hb119 hb125
    omega
  · change a 0 + a 8 ≠ a 4 + a 7
    clear * - a hstep0 hstep1 hstep3 hb119 hb125
    omega
  · change a 0 + a 8 ≠ a 5 + a 6
    clear hstep0 hstep6 h1 h2 h3 hb118 hb120 hb127
    omega
  · change a 1 + a 8 ≠ a 4 + a 5
    clear * - a h2 h4 hb118 hb125 hb126
    omega
  · change a 1 + a 8 ≠ a 4 + a 6
    clear * - a hb119 hb120 hb125 hb126
    omega
  · change a 1 + a 8 ≠ a 4 + a 7
    clear * - a hstep1 hstep3 hb119 hb125
    omega
  · change a 1 + a 8 ≠ a 5 + a 6
    clear * - a hzero h4 hb118 hb126 hb127
    omega
  · change a 4 + a 7 ≠ a 5 + a 6
    clear * - a h1 h4 hb118 hb119 hb125
    omega
  · change a 4 + a 8 ≠ a 5 + a 6
    clear * - a hstep6 hb118
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase132 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep3 : a 3 < a 4)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h4 : a 1 + a 6 = a 7)
    (hb118 : a 4 + a 8 = a 5 + a 7)
    (hb119 : a 5 + a 8 = a 6 + a 7)
    (hb120 : a 3 + a 7 ≠ a 5 + a 6)
    (hb125 : a 2 + a 6 = a 3 + a 5)
    (hb126 : a 1 + a 5 ≠ a 2 + a 4) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (2, 4), (2, 5), (2,
    6), (2, 7), (2, 8), (3, 6), (4, 6), (4, 7), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (1, 3)), ((1, 5), (2, 4)), ((2, 7), (3,
    6)), ((2, 7), (4, 6)), ((2, 8), (3, 6)), ((2, 8), (4, 6)), ((2, 8), (4, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear * - a hzero h1
    omega
  · change a 0 + a 4 ≠ a 1 + a 2
    clear hstep3 hstep6 h1 h2 hb126
    omega
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · exact hb126
  · change a 2 + a 7 ≠ a 3 + a 6
    clear * - a h1 h4
    omega
  · change a 2 + a 7 ≠ a 4 + a 6
    clear * - a hb118 hb119 hb120 hb125
    omega
  · change a 2 + a 8 ≠ a 3 + a 6
    clear * - a hstep6 hb119 hb125
    omega
  · change a 2 + a 8 ≠ a 4 + a 6
    clear * - a h2 h4 hb119 hb125
    omega
  · change a 2 + a 8 ≠ a 4 + a 7
    clear * - a hstep3 hb119 hb125
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase133 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h4 : a 1 + a 6 = a 7)
    (h5 : a 1 + a 4 ≠ a 2 + a 3)
    (hb118 : a 4 + a 8 = a 5 + a 7)
    (hb120 : a 3 + a 7 ≠ a 5 + a 6)
    (hb125 : a 2 + a 6 ≠ a 3 + a 5) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (2, 5), (2, 6), (3,
    5), (3, 6), (3, 7), (4, 6), (4, 7), (4, 8), (5, 6), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((1, 4), (2, 3)), ((2, 6), (3, 5)), ((3, 7), (4, 6)), ((3, 7), (5,
    6)), ((4, 7), (5, 6)), ((4, 8), (5, 6))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear * - a hzero h1
    omega
  · exact h5
  · exact hb125
  · change a 3 + a 7 ≠ a 4 + a 6
    clear * - a h2 h4
    omega
  · exact hb120
  · change a 4 + a 7 ≠ a 5 + a 6
    clear * - a h3 h4
    omega
  · change a 4 + a 8 ≠ a 5 + a 6
    clear * - a hstep6 hb118
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase134 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep3 : a 3 < a 4)
    (hstep5 : a 5 < a 6)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h4 : a 1 + a 6 = a 7)
    (h5 : a 1 + a 4 ≠ a 2 + a 3)
    (hb118 : a 4 + a 8 = a 5 + a 7)
    (hb119 : a 5 + a 8 ≠ a 6 + a 7)
    (hb128 : a 3 + a 8 = a 4 + a 7) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (1, 4), (1, 5), (2, 4), (2, 5), (3, 5), (3,
    6), (3, 8), (4, 5), (4, 6), (4, 8), (5, 6), (5, 8), (6, 7), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((1, 5), (2, 4)), ((3, 6), (4, 5)), ((3, 8), (4, 5)), ((3, 8), (4,
    6)), ((3, 8), (5, 6)), ((3, 8), (6, 7)), ((4, 8), (5, 6)), ((4, 8), (6, 7)), ((5, 8),
    (6, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear * - a hzero h1
    omega
  · change a 1 + a 5 ≠ a 2 + a 4
    clear * - a h5 hb118 hb128
    omega
  · change a 3 + a 6 ≠ a 4 + a 5
    clear * - a hb119 hb128
    omega
  · change a 3 + a 8 ≠ a 4 + a 5
    clear * - a hstep5 hstep6 hb128
    omega
  · change a 3 + a 8 ≠ a 4 + a 6
    clear * - a hstep6 hb128
    omega
  · change a 3 + a 8 ≠ a 5 + a 6
    clear * - a h2 h4 hb118
    omega
  · change a 3 + a 8 ≠ a 6 + a 7
    clear * - a hstep3 hstep5 hb118
    omega
  · change a 4 + a 8 ≠ a 5 + a 6
    clear * - a hstep6 hb118
    omega
  · change a 4 + a 8 ≠ a 6 + a 7
    clear * - a hstep5 hb118
    omega
  · exact hb119

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase135 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep3 : a 3 < a 4)
    (hstep5 : a 5 < a 6)
    (h1 : a 1 + a 2 ≠ a 3)
    (h4 : a 1 + a 6 = a 7)
    (h5 : a 1 + a 4 ≠ a 2 + a 3)
    (hb118 : a 4 + a 8 = a 5 + a 7)
    (hb119 : a 5 + a 8 ≠ a 6 + a 7)
    (hb128 : a 3 + a 8 ≠ a 4 + a 7) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (2, 5), (2, 6), (2,
    7), (3, 6), (3, 7), (3, 8), (4, 7), (4, 8), (5, 8), (6, 7), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((1, 4), (2, 3)), ((2, 7), (3, 6)), ((3, 8), (4, 7)), ((3, 8), (6,
    7)), ((4, 8), (6, 7)), ((5, 8), (6, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear * - a hzero h1
    omega
  · exact h5
  · change a 2 + a 7 ≠ a 3 + a 6
    clear * - a h1 h4
    omega
  · exact hb128
  · change a 3 + a 8 ≠ a 6 + a 7
    clear * - a hstep3 hstep5 hb118
    omega
  · change a 4 + a 8 ≠ a 6 + a 7
    clear * - a hstep5 hb118
    omega
  · exact hb119

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase136 (a : ℕ → ℕ) (A : Finset ℕ) (hcommon : ∀ d : ℕ, (∀ i : Fin 9, d ∣ a i.val) → d ∣ (1 : ℕ))
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep2 : a 2 < a 3)
    (h4 : a 1 + a 6 = a 7)
    (hb129 : a 2 + a 7 = a 4 + a 6)
    (hb130 : a 3 + a 6 = a 4 + a 5)
    (hb131 : a 2 + a 6 = a 3 + a 5)
    (hb132 : a 2 + a 5 = a 3 + a 4)
    (hb133 : a 0 + a 7 = a 2 + a 4)
    (hb134 : a 2 + a 8 = a 4 + a 7) :
    20 ≤ (restrictedSumset A).card := by
  exfalso
  apply oma_freiman_size9_complement_impossible_scale (d := a 3 - a 2) hcommon hbig
  · intro i
    fin_cases i
    · refine ⟨0, ?_⟩
      change a 0 = (a 3 - a 2) * 0
      clear * - a hzero hstep2
      omega
    · refine ⟨2, ?_⟩
      change a 1 = (a 3 - a 2) * 2
      clear hzero hbig hb132 hb133 hb134
      omega
    · refine ⟨4, ?_⟩
      change a 2 = (a 3 - a 2) * 4
      clear hbig h4 hb134
      omega
    · refine ⟨5, ?_⟩
      change a 3 = (a 3 - a 2) * 5
      clear hbig h4 hb134
      omega
    · refine ⟨6, ?_⟩
      change a 4 = (a 3 - a 2) * 6
      clear hbig h4 hb134
      omega
    · refine ⟨7, ?_⟩
      change a 5 = (a 3 - a 2) * 7
      clear hbig h4 hb134
      omega
    · refine ⟨8, ?_⟩
      change a 6 = (a 3 - a 2) * 8
      clear hbig h4 hb134
      omega
    · refine ⟨10, ?_⟩
      change a 7 = (a 3 - a 2) * 10
      clear hbig h4 hb134
      omega
    · refine ⟨12, ?_⟩
      change a 8 = (a 3 - a 2) * 12
      clear hbig h4
      omega
  · change a 8 ≤ 15 * (a 3 - a 2)
    clear h4
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase137 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (hstep5 : a 5 < a 6)
    (h4 : a 1 + a 6 = a 7)
    (hb118 : a 4 + a 8 ≠ a 5 + a 7)
    (hb129 : a 2 + a 7 = a 4 + a 6)
    (hb130 : a 3 + a 6 = a 4 + a 5)
    (hb131 : a 2 + a 6 = a 3 + a 5)
    (hb132 : a 2 + a 5 = a 3 + a 4)
    (hb133 : a 0 + a 7 = a 2 + a 4)
    (hb134 : a 2 + a 8 ≠ a 4 + a 7) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (1, 5), (1, 7), (2, 5), (2,
    7), (3, 6), (3, 7), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    [((0, 6), (1, 5)), ((0, 6), (2, 5)), ((0, 7), (1, 5)), ((0, 7), (2, 5)), ((0, 7), (3,
    6)), ((1, 7), (2, 5)), ((1, 7), (3, 6)), ((2, 7), (3, 6)), ((4, 8), (5, 7)), ((4, 8),
    (6, 7)), ((5, 8), (6, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 6 ≠ a 1 + a 5
    clear * - a hzero hstep2 h4 hb129 hb130
    omega
  · change a 0 + a 6 ≠ a 2 + a 5
    clear * - a hstep2 hstep3 hb129 hb132 hb133
    omega
  · change a 0 + a 7 ≠ a 1 + a 5
    clear * - a hzero hstep5 h4
    omega
  · change a 0 + a 7 ≠ a 2 + a 5
    clear * - a hstep2 hb132 hb133
    omega
  · change a 0 + a 7 ≠ a 3 + a 6
    clear hzero hstep2 hstep4 hstep5 h4 hb118 hb134
    omega
  · change a 1 + a 7 ≠ a 2 + a 5
    clear * - a hzero hstep3 h4 hb129 hb132 hb133
    omega
  · change a 1 + a 7 ≠ a 3 + a 6
    clear * - a hzero hstep4 h4 hb129 hb130 hb133
    omega
  · change a 2 + a 7 ≠ a 3 + a 6
    clear * - a hstep5 hb129 hb130
    omega
  · exact hb118
  · change a 4 + a 8 ≠ a 6 + a 7
    clear * - a hb130 hb132 hb134
    omega
  · change a 5 + a 8 ≠ a 6 + a 7
    clear * - a hb118 hb131 hb132
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase138 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep5 : a 5 < a 6)
    (h4 : a 1 + a 6 = a 7)
    (h5 : a 1 + a 4 ≠ a 2 + a 3)
    (hb118 : a 4 + a 8 ≠ a 5 + a 7)
    (hb129 : a 2 + a 7 = a 4 + a 6)
    (hb130 : a 3 + a 6 = a 4 + a 5)
    (hb131 : a 2 + a 6 = a 3 + a 5)
    (hb132 : a 2 + a 5 = a 3 + a 4)
    (hb133 : a 0 + a 7 ≠ a 2 + a 4) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (1, 5), (2, 4), (2, 5), (2,
    6), (2, 7), (3, 6), (3, 7), (4, 7), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    [((0, 5), (2, 4)), ((0, 6), (1, 5)), ((0, 6), (2, 4)), ((0, 6), (2, 5)), ((0, 7), (1,
    5)), ((0, 7), (2, 4)), ((0, 7), (2, 5)), ((0, 7), (2, 6)), ((0, 7), (3, 6)), ((1, 5),
    (2, 4)), ((2, 7), (3, 6)), ((5, 8), (6, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 5 ≠ a 2 + a 4
    clear hstep2 hstep5 h5 hb118 hb133
    omega
  · change a 0 + a 6 ≠ a 1 + a 5
    clear * - a hzero hstep2 h4 hb129 hb130
    omega
  · change a 0 + a 6 ≠ a 2 + a 4
    clear * - a hzero hstep1 h4 hb129 hb130 hb132
    omega
  · change a 0 + a 6 ≠ a 2 + a 5
    clear hstep2 hstep5 h5 hb118 hb132 hb133
    omega
  · change a 0 + a 7 ≠ a 1 + a 5
    clear * - a hzero hstep5 h4
    omega
  · exact hb133
  · change a 0 + a 7 ≠ a 2 + a 5
    clear * - a hzero h4 h5 hb130
    omega
  · change a 0 + a 7 ≠ a 2 + a 6
    clear * - a hzero hstep1 h4
    omega
  · change a 0 + a 7 ≠ a 3 + a 6
    clear hstep2 hstep5 h5 hb118 hb132 hb133
    omega
  · change a 1 + a 5 ≠ a 2 + a 4
    clear * - a h5 hb130 hb131 hb132
    omega
  · change a 2 + a 7 ≠ a 3 + a 6
    clear * - a hstep5 hb129 hb130
    omega
  · change a 5 + a 8 ≠ a 6 + a 7
    clear * - a hb118 hb131 hb132
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase139 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep4 : a 4 < a 5)
    (hstep5 : a 5 < a 6)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h4 : a 1 + a 6 = a 7)
    (hb118 : a 4 + a 8 ≠ a 5 + a 7)
    (hb129 : a 2 + a 7 = a 4 + a 6)
    (hb130 : a 3 + a 6 = a 4 + a 5)
    (hb131 : a 2 + a 6 = a 3 + a 5)
    (hb132 : a 2 + a 5 ≠ a 3 + a 4) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (2, 5), (2,
    6), (2, 7), (3, 6), (3, 7), (4, 7), (4, 8), (5, 7), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 5), (1, 3)), ((0, 5), (1, 4)), ((0, 6), (1, 3)), ((0, 6), (1,
    4)), ((0, 6), (1, 5)), ((0, 6), (2, 5)), ((2, 7), (3, 6)), ((4, 8), (5, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · change a 0 + a 5 ≠ a 1 + a 3
    clear * - a hzero h4 hb129 hb132
    omega
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · change a 0 + a 6 ≠ a 1 + a 3
    clear * - a hzero hstep4 h4 hb129 hb131
    omega
  · change a 0 + a 6 ≠ a 1 + a 4
    clear * - a hzero h4 hb129 hb130 hb132
    omega
  · change a 0 + a 6 ≠ a 1 + a 5
    clear * - a hzero hstep2 h4 hb129 hb130
    omega
  · change a 0 + a 6 ≠ a 2 + a 5
    clear hstep2 hstep4 hstep5 h2 h3 hb118 hb132
    omega
  · change a 2 + a 7 ≠ a 3 + a 6
    clear * - a hstep5 hb129 hb130
    omega
  · exact hb118

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase140 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep5 : a 5 < a 6)
    (h2 : a 1 + a 3 ≠ a 4)
    (h4 : a 1 + a 6 = a 7)
    (h5 : a 1 + a 4 ≠ a 2 + a 3)
    (hb118 : a 4 + a 8 ≠ a 5 + a 7)
    (hb129 : a 2 + a 7 = a 4 + a 6)
    (hb130 : a 3 + a 6 = a 4 + a 5)
    (hb131 : a 2 + a 6 ≠ a 3 + a 5) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (1, 3), (1, 4), (2, 3), (2, 4), (2, 5), (2, 6), (2,
    7), (3, 5), (3, 6), (3, 7), (4, 7), (4, 8), (5, 7), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 4), (2, 3)), ((1, 4), (2, 3)), ((2, 6), (3, 5)), ((2, 7), (3,
    5)), ((2, 7), (3, 6)), ((4, 8), (5, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · change a 0 + a 4 ≠ a 2 + a 3
    clear * - a hzero hstep1 hstep2 h4 hb129
    omega
  · exact h5
  · exact hb131
  · change a 2 + a 7 ≠ a 3 + a 5
    clear * - a hstep3 hstep5 hb129
    omega
  · change a 2 + a 7 ≠ a 3 + a 6
    clear * - a hstep5 hb129 hb130
    omega
  · exact hb118

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase141 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep5 : a 5 < a 6)
    (h2 : a 1 + a 3 ≠ a 4)
    (h4 : a 1 + a 6 = a 7)
    (h5 : a 1 + a 4 ≠ a 2 + a 3)
    (hb118 : a 4 + a 8 ≠ a 5 + a 7)
    (hb129 : a 2 + a 7 = a 4 + a 6)
    (hb130 : a 3 + a 6 ≠ a 4 + a 5) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (1, 3), (1, 4), (2, 3), (2, 4), (2, 5), (2, 7), (3,
    5), (3, 6), (3, 7), (4, 5), (4, 7), (4, 8), (5, 7), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 4), (2, 3)), ((1, 4), (2, 3)), ((2, 7), (3, 5)), ((2, 7), (3,
    6)), ((2, 7), (4, 5)), ((3, 6), (4, 5)), ((3, 7), (4, 5)), ((4, 8), (5, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · change a 0 + a 4 ≠ a 2 + a 3
    clear hstep3 hstep5 h2 h5 hb118 hb130
    omega
  · exact h5
  · change a 2 + a 7 ≠ a 3 + a 5
    clear * - a hstep3 hstep5 hb129
    omega
  · change a 2 + a 7 ≠ a 3 + a 6
    clear * - a hstep3 hb129
    omega
  · change a 2 + a 7 ≠ a 4 + a 5
    clear * - a hstep5 hb129
    omega
  · exact hb130
  · change a 3 + a 7 ≠ a 4 + a 5
    clear * - a hstep2 hstep5 hb129
    omega
  · exact hb118

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase142 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h4 : a 1 + a 6 = a 7)
    (hb118 : a 4 + a 8 ≠ a 5 + a 7)
    (hb129 : a 2 + a 7 ≠ a 4 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 4), (2, 5), (2, 6), (2,
    7), (3, 6), (3, 7), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (1, 3)), ((2, 7), (3, 6)), ((2, 7), (4,
    6)), ((3, 7), (4, 6)), ((4, 8), (5, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear * - a hzero h1
    omega
  · change a 0 + a 4 ≠ a 1 + a 2
    clear h1 h2 hb118
    omega
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · change a 2 + a 7 ≠ a 3 + a 6
    clear * - a h1 h4
    omega
  · exact hb129
  · change a 3 + a 7 ≠ a 4 + a 6
    clear * - a h2 h4
    omega
  · exact hb118

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase143 (a : ℕ → ℕ) (A : Finset ℕ) (hcommon : ∀ d : ℕ, (∀ i : Fin 9, d ∣ a i.val) → d ∣ (1 : ℕ))
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep3 : a 3 < a 4)
    (h1 : a 1 + a 2 = a 3)
    (hb135 : a 0 + a 5 = a 1 + a 3)
    (hb136 : a 4 + a 8 = a 5 + a 7)
    (hb137 : a 5 + a 8 = a 6 + a 7)
    (hb138 : a 3 + a 8 = a 4 + a 7)
    (hb139 : a 1 + a 6 = a 2 + a 4)
    (hb140 : a 2 + a 7 = a 3 + a 5) :
    20 ≤ (restrictedSumset A).card := by
  exfalso
  apply oma_freiman_size9_complement_impossible_scale (d := a 4 - a 3) hcommon hbig
  · intro i
    fin_cases i
    · refine ⟨0, ?_⟩
      change a 0 = (a 4 - a 3) * 0
      clear * - a hzero hstep3
      omega
    · refine ⟨2, ?_⟩
      change a 1 = (a 4 - a 3) * 2
      clear hbig h1 hb137 hb139 hb140
      omega
    · refine ⟨4, ?_⟩
      change a 2 = (a 4 - a 3) * 4
      clear hbig h1 hb140
      omega
    · refine ⟨6, ?_⟩
      change a 3 = (a 4 - a 3) * 6
      clear hbig hb140
      omega
    · refine ⟨7, ?_⟩
      change a 4 = (a 4 - a 3) * 7
      clear hbig hb140
      omega
    · refine ⟨8, ?_⟩
      change a 5 = (a 4 - a 3) * 8
      clear hbig hb140
      omega
    · refine ⟨9, ?_⟩
      change a 6 = (a 4 - a 3) * 9
      clear hbig hb140
      omega
    · refine ⟨10, ?_⟩
      change a 7 = (a 4 - a 3) * 10
      clear hbig
      omega
    · refine ⟨11, ?_⟩
      change a 8 = (a 4 - a 3) * 11
      clear hbig
      omega
  · change a 8 ≤ 15 * (a 4 - a 3)
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase144 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep2 : a 2 < a 3)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 = a 3)
    (h4 : a 1 + a 6 ≠ a 7)
    (hb135 : a 0 + a 5 = a 1 + a 3)
    (hb136 : a 4 + a 8 = a 5 + a 7)
    (hb137 : a 5 + a 8 = a 6 + a 7)
    (hb138 : a 3 + a 8 = a 4 + a 7)
    (hb139 : a 1 + a 6 = a 2 + a 4)
    (hb140 : a 2 + a 7 ≠ a 3 + a 5) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 5), (1, 6), (2, 5), (2, 6), (2,
    8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 6), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 6), (1, 5)), ((0, 6), (2, 5)), ((0, 6), (3, 5)), ((1, 6), (2, 5)), ((1, 6), (3,
    5)), ((2, 6), (3, 5)), ((2, 8), (3, 5)), ((2, 8), (3, 6)), ((2, 8), (3, 7)), ((2, 8),
    (4, 6)), ((3, 7), (4, 6)), ((3, 8), (4, 6))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 6 ≠ a 1 + a 5
    clear * - a hstep0 hb135 hb136 hb137 hb138
    omega
  · change a 0 + a 6 ≠ a 2 + a 5
    clear * - a hstep0 hb135 hb136 hb138 hb139
    omega
  · change a 0 + a 6 ≠ a 3 + a 5
    clear hzero hstep6 h1 h4 hb137 hb140
    omega
  · change a 1 + a 6 ≠ a 2 + a 5
    clear * - a hstep0 hb135 hb136 hb138 hb139
    omega
  · change a 1 + a 6 ≠ a 3 + a 5
    clear hzero hstep6 h1 h4 hb137 hb140
    omega
  · change a 2 + a 6 ≠ a 3 + a 5
    clear hstep2 hstep6 h4 hb139 hb140
    omega
  · change a 2 + a 8 ≠ a 3 + a 5
    clear hstep0 hstep2 h4 hb139 hb140
    omega
  · change a 2 + a 8 ≠ a 3 + a 6
    clear * - a hb137 hb140
    omega
  · change a 2 + a 8 ≠ a 3 + a 7
    clear hstep2 hstep6 h4 hb137 hb139 hb140
    omega
  · change a 2 + a 8 ≠ a 4 + a 6
    clear * - a h1 h4 hb138
    omega
  · change a 3 + a 7 ≠ a 4 + a 6
    clear hstep0 hstep2 hstep6 h4 hb138 hb139
    omega
  · change a 3 + a 8 ≠ a 4 + a 6
    clear * - a hstep6 hb138
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase145 (a : ℕ → ℕ) (A : Finset ℕ) (hcommon : ∀ d : ℕ, (∀ i : Fin 9, d ∣ a i.val) → d ∣ (1 : ℕ))
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep3 : a 3 < a 4)
    (h1 : a 1 + a 2 = a 3)
    (hb135 : a 0 + a 5 = a 1 + a 3)
    (hb136 : a 4 + a 8 = a 5 + a 7)
    (hb137 : a 5 + a 8 = a 6 + a 7)
    (hb138 : a 3 + a 8 = a 4 + a 7)
    (hb141 : a 1 + a 6 = a 2 + a 3)
    (hb142 : a 2 + a 7 = a 3 + a 5) :
    20 ≤ (restrictedSumset A).card := by
  exfalso
  apply oma_freiman_size9_complement_impossible_scale (d := a 4 - a 3) hcommon hbig
  · intro i
    fin_cases i
    · refine ⟨0, ?_⟩
      change a 0 = (a 4 - a 3) * 0
      clear * - a hzero hstep3
      omega
    · refine ⟨2, ?_⟩
      change a 1 = (a 4 - a 3) * 2
      clear hbig h1 hb137 hb141 hb142
      omega
    · refine ⟨5, ?_⟩
      change a 2 = (a 4 - a 3) * 5
      clear hbig h1 hb142
      omega
    · refine ⟨7, ?_⟩
      change a 3 = (a 4 - a 3) * 7
      clear hbig hb142
      omega
    · refine ⟨8, ?_⟩
      change a 4 = (a 4 - a 3) * 8
      clear hbig hb142
      omega
    · refine ⟨9, ?_⟩
      change a 5 = (a 4 - a 3) * 9
      clear hbig hb142
      omega
    · refine ⟨10, ?_⟩
      change a 6 = (a 4 - a 3) * 10
      clear hbig hb142
      omega
    · refine ⟨11, ?_⟩
      change a 7 = (a 4 - a 3) * 11
      clear hbig
      omega
    · refine ⟨12, ?_⟩
      change a 8 = (a 4 - a 3) * 12
      clear hbig
      omega
  · change a 8 ≤ 15 * (a 4 - a 3)
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase146 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep2 : a 2 < a 3)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 = a 3)
    (h4 : a 1 + a 6 ≠ a 7)
    (hb135 : a 0 + a 5 = a 1 + a 3)
    (hb136 : a 4 + a 8 = a 5 + a 7)
    (hb137 : a 5 + a 8 = a 6 + a 7)
    (hb138 : a 3 + a 8 = a 4 + a 7)
    (hb139 : a 1 + a 6 ≠ a 2 + a 4)
    (hb141 : a 1 + a 6 = a 2 + a 3)
    (hb142 : a 2 + a 7 ≠ a 3 + a 5) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 5), (1, 6), (2, 4), (2, 5), (2,
    6), (2, 8), (3, 5), (3, 7), (3, 8), (4, 6), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 5), (2, 4)), ((0, 6), (1, 5)), ((0, 6), (2, 4)), ((0, 6), (2, 5)), ((0, 6), (3,
    5)), ((1, 5), (2, 4)), ((1, 6), (2, 4)), ((1, 6), (2, 5)), ((1, 6), (3, 5)), ((2, 6),
    (3, 5)), ((2, 8), (3, 5)), ((2, 8), (3, 7)), ((2, 8), (4, 6)), ((3, 7), (4, 6)), ((3,
    8), (4, 6))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 5 ≠ a 2 + a 4
    clear * - a hstep0 hb135 hb136 hb137 hb141
    omega
  · change a 0 + a 6 ≠ a 1 + a 5
    clear * - a hstep0 hb135 hb136 hb137 hb138
    omega
  · change a 0 + a 6 ≠ a 2 + a 4
    clear * - a hstep0 hb135 hb136 hb138 hb141
    omega
  · change a 0 + a 6 ≠ a 2 + a 5
    clear * - a hstep0 hb135 hb141
    omega
  · change a 0 + a 6 ≠ a 3 + a 5
    clear * - a hstep0 hstep2 hb135 hb141
    omega
  · change a 1 + a 5 ≠ a 2 + a 4
    clear * - a hstep0 hb135 hb136 hb137 hb141
    omega
  · exact hb139
  · change a 1 + a 6 ≠ a 2 + a 5
    clear * - a hstep0 hb135 hb141
    omega
  · change a 1 + a 6 ≠ a 3 + a 5
    clear * - a hstep0 hstep2 hb135 hb141
    omega
  · change a 2 + a 6 ≠ a 3 + a 5
    clear hstep2 hstep6 h4 hb139 hb141 hb142
    omega
  · change a 2 + a 8 ≠ a 3 + a 5
    clear hstep0 hstep2 h4 hb139 hb141 hb142
    omega
  · change a 2 + a 8 ≠ a 3 + a 7
    clear * - a hzero hstep0 h1 hb135 hb136 hb138
    omega
  · change a 2 + a 8 ≠ a 4 + a 6
    clear * - a h1 h4 hb138
    omega
  · change a 3 + a 7 ≠ a 4 + a 6
    clear * - a hzero h1 hb135 hb136 hb137 hb142
    omega
  · change a 3 + a 8 ≠ a 4 + a 6
    clear * - a hstep6 hb138
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase147 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep1 : a 1 < a 2)
    (h1 : a 1 + a 2 = a 3)
    (h5 : 3 * a 1 ≠ 2 * a 2)
    (hb135 : a 0 + a 5 = a 1 + a 3)
    (hb136 : a 4 + a 8 = a 5 + a 7)
    (hb137 : a 5 + a 8 = a 6 + a 7)
    (hb138 : a 3 + a 8 = a 4 + a 7)
    (hb139 : a 1 + a 6 ≠ a 2 + a 4)
    (hb141 : a 1 + a 6 ≠ a 2 + a 3) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 5), (1, 6), (2, 3), (2, 4), (2,
    5), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (2, 3)), ((0, 5), (2, 3)), ((0, 5), (2, 4)), ((0, 6), (1, 5)), ((0, 6), (2,
    3)), ((0, 6), (2, 4)), ((0, 6), (2, 5)), ((1, 5), (2, 3)), ((1, 5), (2, 4)), ((1, 6),
    (2, 3)), ((1, 6), (2, 4)), ((1, 6), (2, 5)), ((2, 8), (3, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 2 + a 3
    clear hzero h1 h5 hb137 hb139 hb141
    omega
  · change a 0 + a 5 ≠ a 2 + a 3
    clear * - a hstep1 hb135
    omega
  · change a 0 + a 5 ≠ a 2 + a 4
    clear hzero h1 h5 hb137 hb139 hb141
    omega
  · change a 0 + a 6 ≠ a 1 + a 5
    clear hzero hstep1 h1 h5 hb139 hb141
    omega
  · change a 0 + a 6 ≠ a 2 + a 3
    clear hstep0 hstep1 h1 hb139 hb141
    omega
  · change a 0 + a 6 ≠ a 2 + a 4
    clear * - a hstep1 hb135 hb137 hb138
    omega
  · change a 0 + a 6 ≠ a 2 + a 5
    clear hzero h1 h5 hb139 hb141
    omega
  · change a 1 + a 5 ≠ a 2 + a 3
    clear * - a hb137 hb138 hb139
    omega
  · change a 1 + a 5 ≠ a 2 + a 4
    clear * - a hzero h5 hb135 hb136 hb138
    omega
  · exact hb141
  · exact hb139
  · change a 1 + a 6 ≠ a 2 + a 5
    clear hstep0 hstep1 h1 hb139 hb141
    omega
  · change a 2 + a 8 ≠ a 3 + a 7
    clear hstep1 h5 hb137 hb139 hb141
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase148 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (h1 : a 1 + a 2 = a 3)
    (h3 : a 1 + a 4 ≠ a 5)
    (hb135 : a 0 + a 5 = a 1 + a 3)
    (hb136 : a 4 + a 8 = a 5 + a 7)
    (hb137 : a 5 + a 8 = a 6 + a 7)
    (hb138 : a 3 + a 8 ≠ a 4 + a 7) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 4), (1, 5), (2, 5), (2, 6), (3,
    4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 7), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 5), (1, 4)), ((0, 5), (3, 4)), ((0, 6), (1, 4)), ((0, 6), (1, 5)), ((0, 6), (2,
    5)), ((0, 6), (3, 4)), ((0, 6), (3, 5)), ((1, 5), (3, 4)), ((2, 5), (3, 4)), ((2, 6),
    (3, 4)), ((2, 6), (3, 5)), ((3, 8), (4, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · change a 0 + a 5 ≠ a 3 + a 4
    clear hzero h1 h3 hb136 hb137 hb138
    omega
  · change a 0 + a 6 ≠ a 1 + a 4
    clear * - a hb135 hb137 hb138
    omega
  · change a 0 + a 6 ≠ a 1 + a 5
    clear * - a hstep3 hb135 hb136 hb137
    omega
  · change a 0 + a 6 ≠ a 2 + a 5
    clear hzero hstep2 h1 h3 hb138
    omega
  · change a 0 + a 6 ≠ a 3 + a 4
    clear hstep2 h3 hb138
    omega
  · change a 0 + a 6 ≠ a 3 + a 5
    clear hzero h1 h3 hb138
    omega
  · change a 1 + a 5 ≠ a 3 + a 4
    clear hstep2 h3 hb136 hb137 hb138
    omega
  · change a 2 + a 5 ≠ a 3 + a 4
    clear * - a hzero hstep3 h1 hb135
    omega
  · change a 2 + a 6 ≠ a 3 + a 4
    clear hstep1 hstep2 hstep3 h3 hb136
    omega
  · change a 2 + a 6 ≠ a 3 + a 5
    clear hstep1 hstep2 h3 hb138
    omega
  · exact hb138

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase149 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep5 : a 5 < a 6)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 = a 3)
    (h3 : a 1 + a 4 ≠ a 5)
    (h5 : 3 * a 1 ≠ 2 * a 2)
    (hb135 : a 0 + a 5 = a 1 + a 3)
    (hb136 : a 4 + a 8 = a 5 + a 7)
    (hb137 : a 5 + a 8 ≠ a 6 + a 7)
    (hb143 : a 3 + a 8 = a 4 + a 7) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3,
    5), (3, 6), (3, 8), (4, 5), (4, 6), (4, 8), (5, 8), (6, 7), (6, 8), (7, 8)]
    [((0, 5), (1, 4)), ((0, 5), (2, 4)), ((0, 5), (3, 4)), ((1, 5), (2, 4)), ((1, 5), (3,
    4)), ((2, 5), (3, 4)), ((3, 6), (4, 5)), ((3, 8), (4, 5)), ((3, 8), (4, 6)), ((3, 8),
    (6, 7)), ((4, 8), (6, 7)), ((5, 8), (6, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · change a 0 + a 5 ≠ a 2 + a 4
    clear * - a hstep0 hstep1 hb135 hb136 hb143
    omega
  · change a 0 + a 5 ≠ a 3 + a 4
    clear hzero hstep5 hstep6 h1 h3 h5 hb137
    omega
  · change a 1 + a 5 ≠ a 2 + a 4
    clear * - a hzero h5 hb135 hb136 hb143
    omega
  · change a 1 + a 5 ≠ a 3 + a 4
    clear hstep2 hstep5 hstep6 h3 h5 hb137
    omega
  · change a 2 + a 5 ≠ a 3 + a 4
    clear hstep1 hstep2 hstep5 hstep6 h3 h5 hb137
    omega
  · change a 3 + a 6 ≠ a 4 + a 5
    clear * - a hb137 hb143
    omega
  · change a 3 + a 8 ≠ a 4 + a 5
    clear * - a hstep5 hstep6 hb143
    omega
  · change a 3 + a 8 ≠ a 4 + a 6
    clear * - a hstep6 hb143
    omega
  · change a 3 + a 8 ≠ a 6 + a 7
    clear * - a hstep0 hstep5 hb135 hb136 hb143
    omega
  · change a 4 + a 8 ≠ a 6 + a 7
    clear * - a hstep5 hb136
    omega
  · exact hb137

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase150 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (hstep5 : a 5 < a 6)
    (h1 : a 1 + a 2 = a 3)
    (h3 : a 1 + a 4 ≠ a 5)
    (hb135 : a 0 + a 5 = a 1 + a 3)
    (hb136 : a 4 + a 8 = a 5 + a 7)
    (hb137 : a 5 + a 8 ≠ a 6 + a 7)
    (hb143 : a 3 + a 8 ≠ a 4 + a 7)
    (hb144 : a 1 + a 5 = a 2 + a 4) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 4), (1, 5), (1, 6), (2, 3), (2, 5), (2,
    6), (2, 8), (3, 7), (3, 8), (4, 7), (4, 8), (5, 8), (6, 7), (6, 8), (7, 8)]
    [((0, 4), (2, 3)), ((0, 5), (1, 4)), ((0, 5), (2, 3)), ((1, 4), (2, 3)), ((1, 5), (2,
    3)), ((1, 6), (2, 3)), ((1, 6), (2, 5)), ((2, 8), (3, 7)), ((2, 8), (4, 7)), ((2, 8),
    (6, 7)), ((3, 8), (4, 7)), ((3, 8), (6, 7)), ((4, 8), (6, 7)), ((5, 8), (6, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 2 + a 3
    clear * - a hstep1 hstep4 hb135
    omega
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · change a 0 + a 5 ≠ a 2 + a 3
    clear * - a hstep1 hb135
    omega
  · change a 1 + a 4 ≠ a 2 + a 3
    clear * - a hb136 hb143 hb144
    omega
  · change a 1 + a 5 ≠ a 2 + a 3
    clear * - a hstep3 hb144
    omega
  · change a 1 + a 6 ≠ a 2 + a 3
    clear * - a hstep3 hstep5 hb144
    omega
  · change a 1 + a 6 ≠ a 2 + a 5
    clear * - a hb136 hb137 hb144
    omega
  · change a 2 + a 8 ≠ a 3 + a 7
    clear * - a hzero hstep3 h1 hb135 hb136
    omega
  · change a 2 + a 8 ≠ a 4 + a 7
    clear * - a hzero hstep3 h1 hb135 hb136
    omega
  · change a 2 + a 8 ≠ a 6 + a 7
    clear * - a hstep2 hstep3 hstep5 hb136
    omega
  · exact hb143
  · change a 3 + a 8 ≠ a 6 + a 7
    clear * - a hstep3 hstep5 hb136
    omega
  · change a 4 + a 8 ≠ a 6 + a 7
    clear * - a hstep5 hb136
    omega
  · exact hb137

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase151 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep5 : a 5 < a 6)
    (h1 : a 1 + a 2 = a 3)
    (h4 : a 1 + a 6 ≠ a 7)
    (hb135 : a 0 + a 5 = a 1 + a 3)
    (hb136 : a 4 + a 8 = a 5 + a 7)
    (hb137 : a 5 + a 8 ≠ a 6 + a 7)
    (hb143 : a 3 + a 8 ≠ a 4 + a 7)
    (hb144 : a 1 + a 5 ≠ a 2 + a 4) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (1, 6), (1, 7), (1, 8), (2,
    7), (2, 8), (3, 7), (3, 8), (4, 7), (4, 8), (5, 8), (6, 7), (6, 8), (7, 8)]
    [((0, 7), (1, 6)), ((1, 8), (2, 7)), ((1, 8), (3, 7)), ((1, 8), (4, 7)), ((1, 8), (6,
    7)), ((2, 8), (3, 7)), ((2, 8), (4, 7)), ((2, 8), (6, 7)), ((3, 8), (4, 7)), ((3, 8),
    (6, 7)), ((4, 8), (6, 7)), ((5, 8), (6, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 7 ≠ a 1 + a 6
    clear * - a hzero h4
    omega
  · change a 1 + a 8 ≠ a 2 + a 7
    clear * - a hb136 hb144
    omega
  · change a 1 + a 8 ≠ a 3 + a 7
    clear hstep2 hstep5 h4 hb137 hb143 hb144
    omega
  · change a 1 + a 8 ≠ a 4 + a 7
    clear hstep2 hstep5 h4 hb137 hb143 hb144
    omega
  · change a 1 + a 8 ≠ a 6 + a 7
    clear hzero h1 h4 hb135 hb137 hb143 hb144
    omega
  · change a 2 + a 8 ≠ a 3 + a 7
    clear * - a hzero hstep3 h1 hb135 hb136
    omega
  · change a 2 + a 8 ≠ a 4 + a 7
    clear * - a hzero hstep3 h1 hb135 hb136
    omega
  · change a 2 + a 8 ≠ a 6 + a 7
    clear * - a hstep2 hstep3 hstep5 hb136
    omega
  · exact hb143
  · change a 3 + a 8 ≠ a 6 + a 7
    clear * - a hstep3 hstep5 hb136
    omega
  · change a 4 + a 8 ≠ a 6 + a 7
    clear * - a hstep5 hb136
    omega
  · exact hb137

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase152 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (hstep5 : a 5 < a 6)
    (h1 : a 1 + a 2 = a 3)
    (h4 : a 1 + a 6 ≠ a 7)
    (h5 : 3 * a 1 ≠ 2 * a 2)
    (hb135 : a 0 + a 5 = a 1 + a 3)
    (hb136 : a 4 + a 8 ≠ a 5 + a 7)
    (hb145 : a 1 + a 5 = a 2 + a 4)
    (hb146 : a 3 + a 6 = a 4 + a 5) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 5), (1, 6), (2, 3), (2, 5), (2,
    6), (2, 7), (3, 6), (3, 7), (4, 7), (4, 8), (5, 7), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (2, 3)), ((0, 5), (2, 3)), ((0, 6), (1, 5)), ((0, 6), (2, 3)), ((0, 6), (2,
    5)), ((1, 5), (2, 3)), ((1, 6), (2, 3)), ((1, 6), (2, 5)), ((2, 7), (3, 6)), ((4, 8),
    (5, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 2 + a 3
    clear * - a hstep1 hstep4 hb135
    omega
  · change a 0 + a 5 ≠ a 2 + a 3
    clear * - a hstep1 hb135
    omega
  · change a 0 + a 6 ≠ a 1 + a 5
    clear * - a hstep1 hb135 hb145 hb146
    omega
  · change a 0 + a 6 ≠ a 2 + a 3
    clear * - a hzero h5 hb135 hb145 hb146
    omega
  · change a 0 + a 6 ≠ a 2 + a 5
    clear * - a hstep1 hstep4 hb135 hb146
    omega
  · change a 1 + a 5 ≠ a 2 + a 3
    clear * - a hstep3 hb145
    omega
  · change a 1 + a 6 ≠ a 2 + a 3
    clear * - a hstep3 hstep5 hb145
    omega
  · change a 1 + a 6 ≠ a 2 + a 5
    clear * - a hzero h5 hb135 hb145 hb146
    omega
  · change a 2 + a 7 ≠ a 3 + a 6
    clear * - a h1 h4
    omega
  · exact hb136

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase153 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (h1 : a 1 + a 2 = a 3)
    (h3 : a 1 + a 4 ≠ a 5)
    (h5 : 3 * a 1 ≠ 2 * a 2)
    (hb135 : a 0 + a 5 = a 1 + a 3)
    (hb136 : a 4 + a 8 ≠ a 5 + a 7)
    (hb145 : a 1 + a 5 = a 2 + a 4)
    (hb146 : a 3 + a 6 ≠ a 4 + a 5) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 4), (1, 5), (2, 3), (2, 5), (3, 4), (3,
    5), (3, 6), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (2, 3)), ((0, 5), (1, 4)), ((0, 5), (2, 3)), ((0, 5), (3, 4)), ((1, 4), (2,
    3)), ((1, 5), (2, 3)), ((1, 5), (3, 4)), ((2, 5), (3, 4)), ((3, 6), (4, 5)), ((4, 8),
    (5, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 2 + a 3
    clear * - a hstep1 hstep4 hb135
    omega
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · change a 0 + a 5 ≠ a 2 + a 3
    clear * - a hstep1 hb135
    omega
  · change a 0 + a 5 ≠ a 3 + a 4
    clear * - a hstep1 hstep2 hstep3 hb135
    omega
  · change a 1 + a 4 ≠ a 2 + a 3
    clear * - a hzero h5 hb135 hb145
    omega
  · change a 1 + a 5 ≠ a 2 + a 3
    clear * - a hstep3 hb145
    omega
  · change a 1 + a 5 ≠ a 3 + a 4
    clear * - a hstep2 hb145
    omega
  · change a 2 + a 5 ≠ a 3 + a 4
    clear * - a hzero hstep3 h1 hb135
    omega
  · exact hb146
  · exact hb136

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase154 (a : ℕ → ℕ) (A : Finset ℕ) (hcommon : ∀ d : ℕ, (∀ i : Fin 9, d ∣ a i.val) → d ∣ (1 : ℕ))
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep3 : a 3 < a 4)
    (h1 : a 1 + a 2 = a 3)
    (hb135 : a 0 + a 5 = a 1 + a 3)
    (hb147 : a 3 + a 6 = a 4 + a 5)
    (hb148 : a 2 + a 7 = a 3 + a 5)
    (hb149 : a 3 + a 7 = a 4 + a 6)
    (hb150 : a 4 + a 8 = a 6 + a 7)
    (hb151 : a 1 + a 6 = a 2 + a 4) :
    20 ≤ (restrictedSumset A).card := by
  exfalso
  apply oma_freiman_size9_complement_impossible_scale (d := a 4 - a 3) hcommon hbig
  · intro i
    fin_cases i
    · refine ⟨0, ?_⟩
      change a 0 = (a 4 - a 3) * 0
      clear * - a hzero hstep3
      omega
    · refine ⟨2, ?_⟩
      change a 1 = (a 4 - a 3) * 2
      clear hzero hbig hb135 hb150 hb151
      omega
    · refine ⟨4, ?_⟩
      change a 2 = (a 4 - a 3) * 4
      clear hbig hb150
      omega
    · refine ⟨6, ?_⟩
      change a 3 = (a 4 - a 3) * 6
      clear hbig hb150
      omega
    · refine ⟨7, ?_⟩
      change a 4 = (a 4 - a 3) * 7
      clear hbig hb150
      omega
    · refine ⟨8, ?_⟩
      change a 5 = (a 4 - a 3) * 8
      clear hbig hb150
      omega
    · refine ⟨9, ?_⟩
      change a 6 = (a 4 - a 3) * 9
      clear hbig hb150
      omega
    · refine ⟨10, ?_⟩
      change a 7 = (a 4 - a 3) * 10
      clear hbig hb150
      omega
    · refine ⟨12, ?_⟩
      change a 8 = (a 4 - a 3) * 12
      clear hbig
      omega
  · change a 8 ≤ 15 * (a 4 - a 3)
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase155 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep1 : a 1 < a 2)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (h1 : a 1 + a 2 = a 3)
    (h4 : a 1 + a 6 ≠ a 7)
    (h5 : 3 * a 1 ≠ 2 * a 2)
    (hb135 : a 0 + a 5 = a 1 + a 3)
    (hb145 : a 1 + a 5 ≠ a 2 + a 4)
    (hb147 : a 3 + a 6 = a 4 + a 5)
    (hb148 : a 2 + a 7 = a 3 + a 5)
    (hb149 : a 3 + a 7 = a 4 + a 6)
    (hb150 : a 4 + a 8 = a 6 + a 7)
    (hb151 : a 1 + a 6 ≠ a 2 + a 4) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (1, 6), (2, 4), (2, 5), (2,
    6), (2, 7), (2, 8), (3, 6), (3, 8), (4, 7), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 5), (2, 4)), ((0, 6), (2, 4)), ((0, 6), (2, 5)), ((0, 7), (1, 6)), ((0, 7), (2,
    4)), ((0, 7), (2, 5)), ((0, 7), (2, 6)), ((0, 7), (3, 6)), ((1, 6), (2, 4)), ((1, 6),
    (2, 5)), ((2, 7), (3, 6)), ((2, 8), (3, 6)), ((2, 8), (4, 7)), ((3, 8), (4, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 5 ≠ a 2 + a 4
    clear * - a hstep1 hstep3 hb135
    omega
  · change a 0 + a 6 ≠ a 2 + a 4
    clear * - a hstep1 hb135 hb147
    omega
  · change a 0 + a 6 ≠ a 2 + a 5
    clear * - a hstep1 hstep4 hb135 hb147
    omega
  · change a 0 + a 7 ≠ a 1 + a 6
    clear * - a hzero h4
    omega
  · change a 0 + a 7 ≠ a 2 + a 4
    clear * - a h1 h5 hb135 hb147 hb148 hb149
    omega
  · change a 0 + a 7 ≠ a 2 + a 5
    clear * - a hzero hstep1 h1 hb148
    omega
  · change a 0 + a 7 ≠ a 2 + a 6
    clear * - a hstep1 hstep4 hb135 hb149
    omega
  · change a 0 + a 7 ≠ a 3 + a 6
    clear * - a hstep1 hstep3 hstep4 hb135 hb147 hb148
    omega
  · exact hb151
  · change a 1 + a 6 ≠ a 2 + a 5
    clear * - a hzero h1 hb135 hb145 hb148 hb149
    omega
  · change a 2 + a 7 ≠ a 3 + a 6
    clear * - a hstep3 hb147 hb148
    omega
  · change a 2 + a 8 ≠ a 3 + a 6
    clear * - a hstep4 hb148 hb150
    omega
  · change a 2 + a 8 ≠ a 4 + a 7
    clear hstep1 hstep3 hstep4 h4 h5 hb145 hb151
    omega
  · change a 3 + a 8 ≠ a 4 + a 7
    clear * - a hstep4 hb147 hb150
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase156 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (h1 : a 1 + a 2 = a 3)
    (h5 : 3 * a 1 ≠ 2 * a 2)
    (hb135 : a 0 + a 5 = a 1 + a 3)
    (hb136 : a 4 + a 8 ≠ a 5 + a 7)
    (hb147 : a 3 + a 6 = a 4 + a 5)
    (hb148 : a 2 + a 7 = a 3 + a 5)
    (hb149 : a 3 + a 7 = a 4 + a 6)
    (hb150 : a 4 + a 8 ≠ a 6 + a 7) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (2, 4), (2, 5), (2, 6), (2,
    7), (3, 6), (3, 7), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    [((0, 5), (2, 4)), ((0, 6), (2, 4)), ((0, 6), (2, 5)), ((0, 7), (2, 4)), ((0, 7), (2,
    5)), ((0, 7), (2, 6)), ((0, 7), (3, 6)), ((2, 7), (3, 6)), ((4, 8), (5, 7)), ((4, 8),
    (6, 7)), ((5, 8), (6, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 5 ≠ a 2 + a 4
    clear * - a hstep1 hstep3 hb135
    omega
  · change a 0 + a 6 ≠ a 2 + a 4
    clear * - a hstep1 hb135 hb147
    omega
  · change a 0 + a 6 ≠ a 2 + a 5
    clear * - a hstep1 hstep4 hb135 hb147
    omega
  · change a 0 + a 7 ≠ a 2 + a 4
    clear * - a h1 h5 hb135 hb147 hb148 hb149
    omega
  · change a 0 + a 7 ≠ a 2 + a 5
    clear * - a hzero hstep1 h1 hb148
    omega
  · change a 0 + a 7 ≠ a 2 + a 6
    clear * - a hstep1 hstep4 hb135 hb149
    omega
  · change a 0 + a 7 ≠ a 3 + a 6
    clear hzero h1 h5 hb136 hb149 hb150
    omega
  · change a 2 + a 7 ≠ a 3 + a 6
    clear * - a hstep3 hb147 hb148
    omega
  · exact hb136
  · exact hb150
  · change a 5 + a 8 ≠ a 6 + a 7
    clear hstep1 hstep3 hstep4 h5 hb147 hb150
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase157 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (hstep5 : a 5 < a 6)
    (h1 : a 1 + a 2 = a 3)
    (hb135 : a 0 + a 5 = a 1 + a 3)
    (hb136 : a 4 + a 8 ≠ a 5 + a 7)
    (hb145 : a 1 + a 5 ≠ a 2 + a 4)
    (hb147 : a 3 + a 6 = a 4 + a 5)
    (hb148 : a 2 + a 7 = a 3 + a 5)
    (hb149 : a 3 + a 7 ≠ a 4 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (2, 4), (2, 5), (2, 6), (2,
    7), (3, 6), (3, 7), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 8), (7, 8)]
    [((0, 5), (2, 4)), ((0, 6), (2, 4)), ((0, 6), (2, 5)), ((0, 7), (2, 4)), ((0, 7), (2,
    5)), ((0, 7), (2, 6)), ((0, 7), (3, 6)), ((0, 7), (4, 6)), ((2, 7), (3, 6)), ((2, 7),
    (4, 6)), ((3, 7), (4, 6)), ((4, 8), (5, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 5 ≠ a 2 + a 4
    clear * - a hstep1 hstep3 hb135
    omega
  · change a 0 + a 6 ≠ a 2 + a 4
    clear * - a hstep1 hb135 hb147
    omega
  · change a 0 + a 6 ≠ a 2 + a 5
    clear * - a hstep1 hstep4 hb135 hb147
    omega
  · change a 0 + a 7 ≠ a 2 + a 4
    clear * - a hzero h1 hb145 hb148
    omega
  · change a 0 + a 7 ≠ a 2 + a 5
    clear * - a hzero hstep1 h1 hb148
    omega
  · change a 0 + a 7 ≠ a 2 + a 6
    clear * - a hzero hstep1 hstep5 h1 hb148
    omega
  · change a 0 + a 7 ≠ a 3 + a 6
    clear hzero hstep5 h1 hb136 hb145 hb149
    omega
  · change a 0 + a 7 ≠ a 4 + a 6
    clear hzero h1 hb136 hb145 hb147 hb149
    omega
  · change a 2 + a 7 ≠ a 3 + a 6
    clear * - a hstep3 hb147 hb148
    omega
  · change a 2 + a 7 ≠ a 4 + a 6
    clear * - a hstep3 hstep5 hb148
    omega
  · exact hb149
  · exact hb136

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase158 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (h1 : a 1 + a 2 = a 3)
    (h4 : a 1 + a 6 ≠ a 7)
    (hb135 : a 0 + a 5 = a 1 + a 3)
    (hb136 : a 4 + a 8 ≠ a 5 + a 7)
    (hb145 : a 1 + a 5 ≠ a 2 + a 4)
    (hb147 : a 3 + a 6 = a 4 + a 5)
    (hb148 : a 2 + a 7 ≠ a 3 + a 5) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 5), (2, 4), (2, 5), (2, 6), (2,
    7), (3, 5), (3, 6), (3, 7), (4, 7), (4, 8), (5, 7), (5, 8), (6, 8), (7, 8)]
    [((0, 5), (2, 4)), ((0, 6), (1, 5)), ((0, 6), (2, 4)), ((0, 6), (2, 5)), ((0, 6), (3,
    5)), ((1, 5), (2, 4)), ((2, 6), (3, 5)), ((2, 7), (3, 5)), ((2, 7), (3, 6)), ((4, 8),
    (5, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 5 ≠ a 2 + a 4
    clear * - a hstep1 hstep3 hb135
    omega
  · change a 0 + a 6 ≠ a 1 + a 5
    clear * - a hstep4 hb135 hb147
    omega
  · change a 0 + a 6 ≠ a 2 + a 4
    clear * - a hstep1 hb135 hb147
    omega
  · change a 0 + a 6 ≠ a 2 + a 5
    clear * - a hstep1 hstep4 hb135 hb147
    omega
  · change a 0 + a 6 ≠ a 3 + a 5
    clear hzero hstep3 h1 h4 hb136 hb145 hb148
    omega
  · exact hb145
  · change a 2 + a 6 ≠ a 3 + a 5
    clear * - a hzero hstep4 h1 hb135 hb147
    omega
  · exact hb148
  · change a 2 + a 7 ≠ a 3 + a 6
    clear * - a h1 h4
    omega
  · exact hb136

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase159 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (h1 : a 1 + a 2 = a 3)
    (h3 : a 1 + a 4 ≠ a 5)
    (hb135 : a 0 + a 5 = a 1 + a 3)
    (hb136 : a 4 + a 8 ≠ a 5 + a 7)
    (hb145 : a 1 + a 5 ≠ a 2 + a 4)
    (hb147 : a 3 + a 6 ≠ a 4 + a 5) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3,
    5), (3, 6), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 8), (7, 8)]
    [((0, 5), (1, 4)), ((0, 5), (2, 4)), ((0, 5), (3, 4)), ((1, 5), (2, 4)), ((1, 5), (3,
    4)), ((2, 5), (3, 4)), ((3, 6), (4, 5)), ((4, 8), (5, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · change a 0 + a 5 ≠ a 2 + a 4
    clear * - a hstep1 hstep3 hb135
    omega
  · change a 0 + a 5 ≠ a 3 + a 4
    clear hzero h1 h3 hb136 hb145 hb147
    omega
  · exact hb145
  · change a 1 + a 5 ≠ a 3 + a 4
    clear hstep2 h3 hb136 hb145 hb147
    omega
  · change a 2 + a 5 ≠ a 3 + a 4
    clear * - a hzero hstep3 h1 hb135
    omega
  · exact hb147
  · exact hb136

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase160 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep1 : a 1 < a 2)
    (hstep3 : a 3 < a 4)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 = a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (hb135 : a 0 + a 5 ≠ a 1 + a 3)
    (hb152 : a 3 + a 8 = a 4 + a 7)
    (hb153 : a 4 + a 8 = a 5 + a 7)
    (hb154 : a 5 + a 8 = a 6 + a 7)
    (hb155 : a 2 + a 8 = a 3 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (2, 4), (2, 5), (2, 6), (2,
    7), (2, 8), (3, 4), (3, 7), (3, 8), (4, 6), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 5), (1, 3)), ((0, 5), (1, 4)), ((0, 5), (2, 4)), ((0, 5), (3,
    4)), ((2, 5), (3, 4)), ((2, 6), (3, 4)), ((2, 7), (3, 4)), ((2, 7), (4, 6)), ((2, 8),
    (3, 4)), ((2, 8), (3, 7)), ((2, 8), (4, 6)), ((3, 7), (4, 6)), ((3, 8), (4, 6))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · exact hb135
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · change a 0 + a 5 ≠ a 2 + a 4
    clear hstep0 hstep3 h2 h3 hb135 hb152 hb154
    omega
  · change a 0 + a 5 ≠ a 3 + a 4
    clear * - a hstep0 hstep1 hstep6 hb153 hb155
    omega
  · change a 2 + a 5 ≠ a 3 + a 4
    clear * - a hstep6 hb153 hb155
    omega
  · change a 2 + a 6 ≠ a 3 + a 4
    clear * - a hzero h1 hb135 hb152 hb154
    omega
  · change a 2 + a 7 ≠ a 3 + a 4
    clear * - a hstep3 hb152 hb153 hb154 hb155
    omega
  · change a 2 + a 7 ≠ a 4 + a 6
    clear * - a hstep3 hb152 hb155
    omega
  · change a 2 + a 8 ≠ a 3 + a 4
    clear * - a hstep3 hb152 hb153 hb154 hb155
    omega
  · change a 2 + a 8 ≠ a 3 + a 7
    clear * - a hstep6 hb155
    omega
  · change a 2 + a 8 ≠ a 4 + a 6
    clear * - a hstep3 hb155
    omega
  · change a 3 + a 7 ≠ a 4 + a 6
    clear * - a hzero h1 hb135 hb153 hb155
    omega
  · change a 3 + a 8 ≠ a 4 + a 6
    clear * - a hstep6 hb152
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase161 (a : ℕ → ℕ) (A : Finset ℕ) (hcommon : ∀ d : ℕ, (∀ i : Fin 9, d ∣ a i.val) → d ∣ (1 : ℕ))
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep1 : a 1 < a 2)
    (h1 : a 1 + a 2 = a 3)
    (hb152 : a 3 + a 8 = a 4 + a 7)
    (hb153 : a 4 + a 8 = a 5 + a 7)
    (hb154 : a 5 + a 8 = a 6 + a 7)
    (hb156 : a 1 + a 6 = a 2 + a 5)
    (hb157 : a 0 + a 6 = a 1 + a 3)
    (hb158 : a 2 + a 8 = a 3 + a 5) :
    20 ≤ (restrictedSumset A).card := by
  exfalso
  apply oma_freiman_size9_complement_impossible_scale (d := a 2 - a 1) hcommon hbig
  · intro i
    fin_cases i
    · refine ⟨0, ?_⟩
      change a 0 = (a 2 - a 1) * 0
      clear * - a hzero hstep1
      omega
    · refine ⟨3, ?_⟩
      change a 1 = (a 2 - a 1) * 3
      clear hbig h1 hb158
      omega
    · refine ⟨4, ?_⟩
      change a 2 = (a 2 - a 1) * 4
      clear hbig h1 hb158
      omega
    · refine ⟨7, ?_⟩
      change a 3 = (a 2 - a 1) * 7
      clear hbig hb158
      omega
    · refine ⟨8, ?_⟩
      change a 4 = (a 2 - a 1) * 8
      clear hbig hb158
      omega
    · refine ⟨9, ?_⟩
      change a 5 = (a 2 - a 1) * 9
      clear hbig hb158
      omega
    · refine ⟨10, ?_⟩
      change a 6 = (a 2 - a 1) * 10
      clear hbig hb158
      omega
    · refine ⟨11, ?_⟩
      change a 7 = (a 2 - a 1) * 11
      clear hbig
      omega
    · refine ⟨12, ?_⟩
      change a 8 = (a 2 - a 1) * 12
      clear hbig
      omega
  · change a 8 ≤ 15 * (a 2 - a 1)
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase162 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep2 : a 2 < a 3)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 = a 3)
    (h3 : a 1 + a 4 ≠ a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (hb152 : a 3 + a 8 = a 4 + a 7)
    (hb153 : a 4 + a 8 = a 5 + a 7)
    (hb154 : a 5 + a 8 = a 6 + a 7)
    (hb156 : a 1 + a 6 = a 2 + a 5)
    (hb157 : a 0 + a 6 = a 1 + a 3)
    (hb158 : a 2 + a 8 ≠ a 3 + a 5) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 4), (1, 5), (1, 6), (2, 6), (2,
    8), (3, 4), (3, 5), (3, 7), (3, 8), (4, 6), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 5), (1, 4)), ((0, 5), (3, 4)), ((0, 6), (1, 4)), ((0, 6), (1, 5)), ((0, 6), (3,
    4)), ((0, 6), (3, 5)), ((1, 5), (3, 4)), ((1, 6), (3, 4)), ((1, 6), (3, 5)), ((2, 6),
    (3, 4)), ((2, 6), (3, 5)), ((2, 8), (3, 4)), ((2, 8), (3, 5)), ((2, 8), (3, 7)), ((2,
    8), (4, 6)), ((3, 7), (4, 6)), ((3, 8), (4, 6))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · change a 0 + a 5 ≠ a 3 + a 4
    clear * - a hstep0 hstep2 hb153 hb154 hb156
    omega
  · change a 0 + a 6 ≠ a 1 + a 4
    clear * - a hstep0 hb152 hb153 hb154 hb157
    omega
  · change a 0 + a 6 ≠ a 1 + a 5
    clear * - a hstep0 hb152 hb153 hb154 hb157
    omega
  · change a 0 + a 6 ≠ a 3 + a 4
    clear hzero hstep6 h1 h3 h4 hb158
    omega
  · change a 0 + a 6 ≠ a 3 + a 5
    clear * - a hstep0 hstep2 hb156
    omega
  · change a 1 + a 5 ≠ a 3 + a 4
    clear * - a hstep2 hb153 hb154 hb156
    omega
  · change a 1 + a 6 ≠ a 3 + a 4
    clear hstep2 hstep6 h3 h4 hb158
    omega
  · change a 1 + a 6 ≠ a 3 + a 5
    clear * - a hstep2 hb156
    omega
  · change a 2 + a 6 ≠ a 3 + a 4
    clear hstep2 hstep6 h3 h4 hb156 hb158
    omega
  · change a 2 + a 6 ≠ a 3 + a 5
    clear hstep2 hstep6 h3 h4 hb156 hb158
    omega
  · change a 2 + a 8 ≠ a 3 + a 4
    clear * - a hzero hstep6 h1 hb152 hb157
    omega
  · exact hb158
  · change a 2 + a 8 ≠ a 3 + a 7
    clear hstep2 hstep6 h3 h4 hb156 hb158
    omega
  · change a 2 + a 8 ≠ a 4 + a 6
    clear * - a h1 h4 hb152
    omega
  · change a 3 + a 7 ≠ a 4 + a 6
    clear * - a hzero h1 hb153 hb157 hb158
    omega
  · change a 3 + a 8 ≠ a 4 + a 6
    clear * - a hstep6 hb152
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase163 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep2 : a 2 < a 3)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 = a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (hb135 : a 0 + a 5 ≠ a 1 + a 3)
    (hb152 : a 3 + a 8 = a 4 + a 7)
    (hb154 : a 5 + a 8 = a 6 + a 7)
    (hb155 : a 2 + a 8 ≠ a 3 + a 6)
    (hb156 : a 1 + a 6 = a 2 + a 5)
    (hb157 : a 0 + a 6 ≠ a 1 + a 3) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (1,
    8), (2, 6), (2, 8), (3, 6), (3, 7), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 5), (1, 3)), ((0, 5), (1, 4)), ((0, 6), (1, 3)), ((0, 6), (1,
    4)), ((0, 6), (1, 5)), ((1, 8), (2, 6)), ((1, 8), (3, 6)), ((1, 8), (3, 7)), ((2, 8),
    (3, 6)), ((2, 8), (3, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · exact hb135
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · exact hb157
  · change a 0 + a 6 ≠ a 1 + a 4
    clear * - a hb135 hb152 hb154
    omega
  · change a 0 + a 6 ≠ a 1 + a 5
    clear * - a hzero h2 hb152 hb154
    omega
  · change a 1 + a 8 ≠ a 2 + a 6
    clear * - a hstep6 hb154 hb156
    omega
  · change a 1 + a 8 ≠ a 3 + a 6
    clear * - a h1 h4 hb154 hb156
    omega
  · change a 1 + a 8 ≠ a 3 + a 7
    clear * - a hstep2 hb154 hb156
    omega
  · exact hb155
  · change a 2 + a 8 ≠ a 3 + a 7
    clear * - a h1 h2 hb152
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase164 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (h1 : a 1 + a 2 = a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (hb135 : a 0 + a 5 ≠ a 1 + a 3)
    (hb152 : a 3 + a 8 = a 4 + a 7)
    (hb155 : a 2 + a 8 ≠ a 3 + a 6)
    (hb156 : a 1 + a 6 ≠ a 2 + a 5) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (1, 6), (2, 5), (2,
    6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 5), (1, 3)), ((0, 5), (1, 4)), ((1, 6), (2, 5)), ((2, 7), (3,
    6)), ((2, 8), (3, 6)), ((2, 8), (3, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · exact hb135
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · exact hb156
  · change a 2 + a 7 ≠ a 3 + a 6
    clear * - a h1 h4
    omega
  · exact hb155
  · change a 2 + a 8 ≠ a 3 + a 7
    clear * - a h1 h2 hb152
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase165 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep5 : a 5 < a 6)
    (h1 : a 1 + a 2 = a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (hb135 : a 0 + a 5 ≠ a 1 + a 3)
    (hb152 : a 3 + a 8 = a 4 + a 7)
    (hb153 : a 4 + a 8 = a 5 + a 7)
    (hb154 : a 5 + a 8 ≠ a 6 + a 7)
    (hb159 : a 3 + a 8 = a 5 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 5), (2, 6), (2,
    7), (2, 8), (3, 6), (3, 7), (3, 8), (4, 8), (5, 8), (6, 7), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 5), (1, 3)), ((0, 5), (1, 4)), ((2, 7), (3, 6)), ((2, 8), (3,
    6)), ((2, 8), (3, 7)), ((2, 8), (6, 7)), ((3, 8), (6, 7)), ((4, 8), (6, 7)), ((5, 8),
    (6, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · exact hb135
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · change a 2 + a 7 ≠ a 3 + a 6
    clear * - a h1 h2 hb153 hb159
    omega
  · change a 2 + a 8 ≠ a 3 + a 6
    clear * - a hzero h1 hb135 hb159
    omega
  · change a 2 + a 8 ≠ a 3 + a 7
    clear * - a h1 h2 hb152
    omega
  · change a 2 + a 8 ≠ a 6 + a 7
    clear * - a hstep2 hstep3 hstep5 hb153
    omega
  · change a 3 + a 8 ≠ a 6 + a 7
    clear * - a hstep3 hstep5 hb153
    omega
  · change a 4 + a 8 ≠ a 6 + a 7
    clear * - a hstep5 hb153
    omega
  · exact hb154

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase166 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep3 : a 3 < a 4)
    (hstep5 : a 5 < a 6)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 = a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (hb152 : a 3 + a 8 = a 4 + a 7)
    (hb153 : a 4 + a 8 = a 5 + a 7)
    (hb154 : a 5 + a 8 ≠ a 6 + a 7)
    (hb159 : a 3 + a 8 ≠ a 5 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (1, 3), (1, 4), (2, 4), (2, 5), (3, 4), (3, 5), (3,
    6), (3, 8), (4, 5), (4, 6), (4, 8), (5, 6), (5, 8), (6, 7), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((2, 5), (3, 4)), ((3, 6), (4, 5)), ((3, 8), (4, 5)), ((3, 8), (4,
    6)), ((3, 8), (5, 6)), ((3, 8), (6, 7)), ((4, 8), (5, 6)), ((4, 8), (6, 7)), ((5, 8),
    (6, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · change a 2 + a 5 ≠ a 3 + a 4
    clear * - a h1 h2 hb152 hb153
    omega
  · change a 3 + a 6 ≠ a 4 + a 5
    clear * - a hb152 hb154
    omega
  · change a 3 + a 8 ≠ a 4 + a 5
    clear * - a hstep5 hstep6 hb152
    omega
  · change a 3 + a 8 ≠ a 4 + a 6
    clear * - a hstep6 hb152
    omega
  · exact hb159
  · change a 3 + a 8 ≠ a 6 + a 7
    clear * - a hstep3 hstep5 hb153
    omega
  · change a 4 + a 8 ≠ a 5 + a 6
    clear * - a hstep6 hb153
    omega
  · change a 4 + a 8 ≠ a 6 + a 7
    clear * - a hstep5 hb153
    omega
  · exact hb154

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase167 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 = a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (hb135 : a 0 + a 5 ≠ a 1 + a 3)
    (hb152 : a 3 + a 8 = a 4 + a 7)
    (hb153 : a 4 + a 8 ≠ a 5 + a 7)
    (hb160 : a 2 + a 8 = a 3 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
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
    clear * - a hzero h2
    omega
  · exact hb135
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · change a 2 + a 7 ≠ a 4 + a 6
    clear * - a hstep3 hb152 hb160
    omega
  · change a 2 + a 7 ≠ a 5 + a 6
    clear * - a hstep3 hstep4 hb152 hb160
    omega
  · change a 2 + a 8 ≠ a 4 + a 6
    clear * - a hstep3 hb160
    omega
  · change a 2 + a 8 ≠ a 5 + a 6
    clear * - a hstep3 hstep4 hb160
    omega
  · change a 2 + a 8 ≠ a 5 + a 7
    clear * - a hstep2 hstep4 hb152
    omega
  · change a 3 + a 8 ≠ a 4 + a 6
    clear * - a hstep6 hb152
    omega
  · change a 3 + a 8 ≠ a 5 + a 6
    clear * - a hzero h1 hb135 hb160
    omega
  · change a 3 + a 8 ≠ a 5 + a 7
    clear * - a hstep4 hb152
    omega
  · change a 4 + a 8 ≠ a 5 + a 6
    clear * - a h1 h3 hb160
    omega
  · exact hb153

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase168 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep2 : a 2 < a 3)
    (hstep4 : a 4 < a 5)
    (h1 : a 1 + a 2 = a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (hb135 : a 0 + a 5 ≠ a 1 + a 3)
    (hb152 : a 3 + a 8 = a 4 + a 7)
    (hb153 : a 4 + a 8 ≠ a 5 + a 7)
    (hb160 : a 2 + a 8 ≠ a 3 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 5), (2, 6), (2,
    7), (2, 8), (3, 6), (3, 7), (3, 8), (4, 8), (5, 7), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 5), (1, 3)), ((0, 5), (1, 4)), ((2, 7), (3, 6)), ((2, 8), (3,
    6)), ((2, 8), (3, 7)), ((2, 8), (5, 7)), ((3, 8), (5, 7)), ((4, 8), (5, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · exact hb135
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · change a 2 + a 7 ≠ a 3 + a 6
    clear * - a h1 h4
    omega
  · exact hb160
  · change a 2 + a 8 ≠ a 3 + a 7
    clear * - a h1 h2 hb152
    omega
  · change a 2 + a 8 ≠ a 5 + a 7
    clear * - a hstep2 hstep4 hb152
    omega
  · change a 3 + a 8 ≠ a 5 + a 7
    clear * - a hstep4 hb152
    omega
  · exact hb153

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase169 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep5 : a 5 < a 6)
    (hstep6 : a 6 < a 7)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (hb135 : a 0 + a 5 ≠ a 1 + a 3)
    (hb161 : a 1 + a 6 = a 2 + a 5)
    (hb162 : a 0 + a 5 = a 2 + a 4)
    (hb163 : a 0 + a 6 = a 1 + a 5)
    (hb164 : a 0 + a 4 = a 2 + a 3)
    (hb165 : a 3 + a 8 = a 5 + a 7) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 8), (1, 3), (1, 4), (1, 6), (1,
    7), (1, 8), (2, 6), (2, 8), (3, 8), (4, 8), (5, 8), (6, 7), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 5), (1, 3)), ((0, 5), (1, 4)), ((0, 6), (1, 3)), ((0, 6), (1,
    4)), ((0, 8), (1, 3)), ((0, 8), (1, 4)), ((0, 8), (1, 6)), ((0, 8), (1, 7)), ((0, 8),
    (2, 6)), ((0, 8), (6, 7)), ((1, 7), (2, 6)), ((1, 8), (2, 6)), ((1, 8), (6, 7)), ((2,
    8), (6, 7)), ((3, 8), (6, 7)), ((4, 8), (6, 7)), ((5, 8), (6, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · exact hb135
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · change a 0 + a 6 ≠ a 1 + a 3
    clear * - a hstep0 hstep1 hstep5 hb162 hb164
    omega
  · change a 0 + a 6 ≠ a 1 + a 4
    clear * - a hstep1 hstep5 hb162
    omega
  · change a 0 + a 8 ≠ a 1 + a 3
    clear hzero hstep2 h2 h3 h4 hb135 hb161 hb163
    omega
  · change a 0 + a 8 ≠ a 1 + a 4
    clear hzero hstep2 h2 h3 h4 hb135 hb161 hb163
    omega
  · change a 0 + a 8 ≠ a 1 + a 6
    clear hzero hstep2 h2 h3 h4 hb135 hb163
    omega
  · change a 0 + a 8 ≠ a 1 + a 7
    clear * - a hstep0 hstep1 hb162 hb164 hb165
    omega
  · change a 0 + a 8 ≠ a 2 + a 6
    clear * - a hstep0 hstep1 hstep6 hb162 hb164 hb165
    omega
  · change a 0 + a 8 ≠ a 6 + a 7
    clear * - a hstep0 hstep1 hstep2 hstep5 hb165
    omega
  · change a 1 + a 7 ≠ a 2 + a 6
    clear * - a hzero h4 hb161 hb163
    omega
  · change a 1 + a 8 ≠ a 2 + a 6
    clear * - a hstep0 hstep1 hstep6 hb162 hb164 hb165
    omega
  · change a 1 + a 8 ≠ a 6 + a 7
    clear * - a hstep1 hstep2 hstep5 hb165
    omega
  · change a 2 + a 8 ≠ a 6 + a 7
    clear * - a hstep2 hstep5 hb165
    omega
  · change a 3 + a 8 ≠ a 6 + a 7
    clear * - a hstep5 hb165
    omega
  · change a 4 + a 8 ≠ a 6 + a 7
    clear * - a hstep0 hb161 hb164 hb165
    omega
  · change a 5 + a 8 ≠ a 6 + a 7
    clear * - a hstep0 hstep1 hb161 hb162 hb164 hb165
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase170 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep1 : a 1 < a 2)
    (hstep5 : a 5 < a 6)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (hb135 : a 0 + a 5 ≠ a 1 + a 3)
    (hb152 : a 3 + a 8 ≠ a 4 + a 7)
    (hb161 : a 1 + a 6 = a 2 + a 5)
    (hb162 : a 0 + a 5 = a 2 + a 4)
    (hb163 : a 0 + a 6 = a 1 + a 5)
    (hb164 : a 0 + a 4 = a 2 + a 3)
    (hb165 : a 3 + a 8 ≠ a 5 + a 7) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 6), (1, 7), (2,
    6), (2, 7), (3, 7), (3, 8), (4, 7), (4, 8), (5, 7), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 5), (1, 3)), ((0, 5), (1, 4)), ((0, 6), (1, 3)), ((0, 6), (1,
    4)), ((1, 7), (2, 6)), ((3, 8), (4, 7)), ((3, 8), (5, 7)), ((4, 8), (5, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · exact hb135
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · change a 0 + a 6 ≠ a 1 + a 3
    clear * - a hstep0 hstep1 hstep5 hb162 hb164
    omega
  · change a 0 + a 6 ≠ a 1 + a 4
    clear * - a hstep1 hstep5 hb162
    omega
  · change a 1 + a 7 ≠ a 2 + a 6
    clear * - a hzero h4 hb161 hb163
    omega
  · exact hb152
  · exact hb165
  · change a 4 + a 8 ≠ a 5 + a 7
    clear * - a hb152 hb162 hb164
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase171 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep1 : a 1 < a 2)
    (hstep3 : a 3 < a 4)
    (hstep5 : a 5 < a 6)
    (hstep6 : a 6 < a 7)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (hb135 : a 0 + a 5 ≠ a 1 + a 3)
    (hb152 : a 3 + a 8 ≠ a 4 + a 7)
    (hb161 : a 1 + a 6 = a 2 + a 5)
    (hb162 : a 0 + a 5 = a 2 + a 4)
    (hb163 : a 0 + a 6 = a 1 + a 5)
    (hb164 : a 0 + a 4 ≠ a 2 + a 3) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 6), (1, 7), (2,
    3), (2, 6), (2, 7), (3, 7), (3, 8), (4, 7), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 4), (2, 3)), ((0, 5), (1, 3)), ((0, 5), (1, 4)), ((0, 5), (2,
    3)), ((0, 6), (1, 3)), ((0, 6), (1, 4)), ((0, 6), (2, 3)), ((1, 4), (2, 3)), ((1, 6),
    (2, 3)), ((1, 7), (2, 3)), ((1, 7), (2, 6)), ((3, 8), (4, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · exact hb164
  · exact hb135
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · change a 0 + a 5 ≠ a 2 + a 3
    clear * - a hstep3 hb162
    omega
  · change a 0 + a 6 ≠ a 1 + a 3
    clear * - a hstep1 hstep3 hstep5 hb162
    omega
  · change a 0 + a 6 ≠ a 1 + a 4
    clear * - a hstep1 hstep5 hb162
    omega
  · change a 0 + a 6 ≠ a 2 + a 3
    clear * - a hstep3 hstep5 hb162
    omega
  · change a 1 + a 4 ≠ a 2 + a 3
    clear * - a hzero h2 hb161 hb163
    omega
  · change a 1 + a 6 ≠ a 2 + a 3
    clear * - a hstep0 hstep3 hstep5 hb162
    omega
  · change a 1 + a 7 ≠ a 2 + a 3
    clear * - a hstep0 hstep3 hstep5 hstep6 hb162
    omega
  · change a 1 + a 7 ≠ a 2 + a 6
    clear * - a hzero h4 hb161 hb163
    omega
  · exact hb152

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase172 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep3 : a 3 < a 4)
    (hstep5 : a 5 < a 6)
    (h1 : a 1 + a 2 = a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (hb135 : a 0 + a 5 ≠ a 1 + a 3)
    (hb152 : a 3 + a 8 ≠ a 4 + a 7)
    (hb162 : a 0 + a 5 = a 2 + a 4)
    (hb163 : a 0 + a 6 ≠ a 1 + a 5) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2,
    6), (2, 7), (3, 6), (3, 7), (3, 8), (4, 7), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 5), (1, 3)), ((0, 5), (1, 4)), ((0, 6), (1, 3)), ((0, 6), (1,
    4)), ((0, 6), (1, 5)), ((2, 7), (3, 6)), ((3, 8), (4, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · exact hb135
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · change a 0 + a 6 ≠ a 1 + a 3
    clear * - a hstep1 hstep3 hstep5 hb162
    omega
  · change a 0 + a 6 ≠ a 1 + a 4
    clear * - a hstep1 hstep5 hb162
    omega
  · exact hb163
  · change a 2 + a 7 ≠ a 3 + a 6
    clear * - a h1 h4
    omega
  · exact hb152

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase173 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep2 : a 2 < a 3)
    (h1 : a 1 + a 2 = a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h5 : 3 * a 1 ≠ 2 * a 2)
    (hb135 : a 0 + a 5 ≠ a 1 + a 3)
    (hb152 : a 3 + a 8 ≠ a 4 + a 7)
    (hb161 : a 1 + a 6 = a 2 + a 5)
    (hb166 : a 1 + a 5 = a 2 + a 4) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (1, 6), (2, 6), (3,
    4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 7), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 5), (1, 3)), ((0, 5), (1, 4)), ((0, 5), (3, 4)), ((1, 5), (3,
    4)), ((1, 6), (3, 4)), ((1, 6), (3, 5)), ((2, 6), (3, 4)), ((2, 6), (3, 5)), ((3, 8),
    (4, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · exact hb135
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · change a 0 + a 5 ≠ a 3 + a 4
    clear * - a hstep0 hstep2 hb166
    omega
  · change a 1 + a 5 ≠ a 3 + a 4
    clear * - a hstep2 hb166
    omega
  · change a 1 + a 6 ≠ a 3 + a 4
    clear * - a h1 h3 hb161
    omega
  · change a 1 + a 6 ≠ a 3 + a 5
    clear * - a hstep2 hb161
    omega
  · change a 2 + a 6 ≠ a 3 + a 4
    clear * - a h1 h5 hb161 hb166
    omega
  · change a 2 + a 6 ≠ a 3 + a 5
    clear * - a h1 h3 hb161 hb166
    omega
  · exact hb152

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase174 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep4 : a 4 < a 5)
    (h1 : a 1 + a 2 = a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (hb135 : a 0 + a 5 ≠ a 1 + a 3)
    (hb152 : a 3 + a 8 ≠ a 4 + a 7)
    (hb161 : a 1 + a 6 = a 2 + a 5)
    (hb162 : a 0 + a 5 ≠ a 2 + a 4)
    (hb166 : a 1 + a 5 ≠ a 2 + a 4) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2,
    6), (2, 7), (3, 6), (3, 7), (3, 8), (4, 7), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 5), (1, 3)), ((0, 5), (1, 4)), ((0, 5), (2, 4)), ((1, 5), (2,
    4)), ((1, 6), (2, 4)), ((2, 7), (3, 6)), ((3, 8), (4, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · exact hb135
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · exact hb162
  · exact hb166
  · change a 1 + a 6 ≠ a 2 + a 4
    clear * - a hstep4 hb161
    omega
  · change a 2 + a 7 ≠ a 3 + a 6
    clear * - a h1 h4
    omega
  · exact hb152

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase175 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (h1 : a 1 + a 2 = a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (hb135 : a 0 + a 5 ≠ a 1 + a 3)
    (hb152 : a 3 + a 8 ≠ a 4 + a 7)
    (hb161 : a 1 + a 6 ≠ a 2 + a 5) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (1, 6), (2, 5), (2,
    6), (2, 7), (3, 6), (3, 7), (3, 8), (4, 7), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 5), (1, 3)), ((0, 5), (1, 4)), ((1, 6), (2, 5)), ((2, 7), (3,
    6)), ((3, 8), (4, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · exact hb135
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · exact hb161
  · change a 2 + a 7 ≠ a 3 + a 6
    clear * - a h1 h4
    omega
  · exact hb152

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase176 (a : ℕ → ℕ) (A : Finset ℕ) (hcommon : ∀ d : ℕ, (∀ i : Fin 9, d ∣ a i.val) → d ∣ (1 : ℕ))
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep1 : a 1 < a 2)
    (h4 : a 1 + a 6 = a 7)
    (h5 : a 1 + a 4 = a 2 + a 3)
    (hb167 : a 0 + a 4 = a 1 + a 2)
    (hb168 : a 1 + a 5 = a 2 + a 4)
    (hb169 : a 0 + a 5 = a 1 + a 3)
    (hb170 : a 3 + a 8 = a 4 + a 7)
    (hb171 : a 5 + a 8 = a 6 + a 7) :
    20 ≤ (restrictedSumset A).card := by
  exfalso
  apply oma_freiman_size9_complement_impossible_scale (d := a 2 - a 1) hcommon hbig
  · intro i
    fin_cases i
    · refine ⟨0, ?_⟩
      change a 0 = (a 2 - a 1) * 0
      clear * - a hzero hstep1
      omega
    · refine ⟨2, ?_⟩
      change a 1 = (a 2 - a 1) * 2
      clear hbig h4 hb167 hb170 hb171
      omega
    · refine ⟨3, ?_⟩
      change a 2 = (a 2 - a 1) * 3
      clear hbig h4 hb167 hb170 hb171
      omega
    · refine ⟨4, ?_⟩
      change a 3 = (a 2 - a 1) * 4
      clear hbig h4 hb170 hb171
      omega
    · refine ⟨5, ?_⟩
      change a 4 = (a 2 - a 1) * 5
      clear hbig h4 hb170 hb171
      omega
    · refine ⟨6, ?_⟩
      change a 5 = (a 2 - a 1) * 6
      clear hbig h4 hb170 hb171
      omega
    · refine ⟨7, ?_⟩
      change a 6 = (a 2 - a 1) * 7
      clear hbig h4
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
private theorem freimanSizeNineCase177 (a : ℕ → ℕ) (A : Finset ℕ) (hcommon : ∀ d : ℕ, (∀ i : Fin 9, d ∣ a i.val) → d ∣ (1 : ℕ))
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep1 : a 1 < a 2)
    (h4 : a 1 + a 6 = a 7)
    (h5 : a 1 + a 4 = a 2 + a 3)
    (hb167 : a 0 + a 4 = a 1 + a 2)
    (hb168 : a 1 + a 5 = a 2 + a 4)
    (hb169 : a 0 + a 5 = a 1 + a 3)
    (hb170 : a 3 + a 8 = a 4 + a 7)
    (hb172 : a 0 + a 8 = a 4 + a 5) :
    20 ≤ (restrictedSumset A).card := by
  exfalso
  apply oma_freiman_size9_complement_impossible_scale (d := a 2 - a 1) hcommon hbig
  · intro i
    fin_cases i
    · refine ⟨0, ?_⟩
      change a 0 = (a 2 - a 1) * 0
      clear * - a hzero hstep1
      omega
    · refine ⟨2, ?_⟩
      change a 1 = (a 2 - a 1) * 2
      clear hbig h4 hb167 hb170 hb172
      omega
    · refine ⟨3, ?_⟩
      change a 2 = (a 2 - a 1) * 3
      clear hbig h4 hb167 hb170 hb172
      omega
    · refine ⟨4, ?_⟩
      change a 3 = (a 2 - a 1) * 4
      clear hbig h4 hb170 hb172
      omega
    · refine ⟨5, ?_⟩
      change a 4 = (a 2 - a 1) * 5
      clear hbig h4 hb170 hb172
      omega
    · refine ⟨6, ?_⟩
      change a 5 = (a 2 - a 1) * 6
      clear hbig h4 hb170 hb172
      omega
    · refine ⟨8, ?_⟩
      change a 6 = (a 2 - a 1) * 8
      clear hzero hbig
      omega
    · refine ⟨10, ?_⟩
      change a 7 = (a 2 - a 1) * 10
      clear hbig h4
      omega
    · refine ⟨11, ?_⟩
      change a 8 = (a 2 - a 1) * 11
      clear hbig h4 hb170
      omega
  · change a 8 ≤ 15 * (a 2 - a 1)
    clear h4 hb170
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase178 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (hstep5 : a 5 < a 6)
    (hstep6 : a 6 < a 7)
    (h3 : a 1 + a 4 ≠ a 5)
    (h4 : a 1 + a 6 = a 7)
    (h5 : a 1 + a 4 = a 2 + a 3)
    (hb167 : a 0 + a 4 = a 1 + a 2)
    (hb168 : a 1 + a 5 = a 2 + a 4)
    (hb169 : a 0 + a 5 = a 1 + a 3)
    (hb170 : a 3 + a 8 = a 4 + a 7)
    (hb171 : a 5 + a 8 ≠ a 6 + a 7)
    (hb172 : a 0 + a 8 ≠ a 4 + a 5) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 8), (1, 4), (1, 5), (1, 7), (1, 8), (2,
    5), (2, 8), (3, 5), (3, 8), (4, 5), (4, 8), (5, 8), (6, 7), (6, 8), (7, 8)]
    [((0, 5), (1, 4)), ((0, 8), (1, 4)), ((0, 8), (1, 5)), ((0, 8), (1, 7)), ((0, 8), (2,
    5)), ((0, 8), (3, 5)), ((0, 8), (4, 5)), ((0, 8), (6, 7)), ((1, 7), (2, 5)), ((1, 7),
    (3, 5)), ((1, 7), (4, 5)), ((1, 8), (2, 5)), ((1, 8), (3, 5)), ((1, 8), (4, 5)), ((1,
    8), (6, 7)), ((2, 8), (3, 5)), ((2, 8), (4, 5)), ((2, 8), (6, 7)), ((3, 8), (4, 5)),
    ((3, 8), (6, 7)), ((4, 8), (6, 7)), ((5, 8), (6, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · change a 0 + a 8 ≠ a 1 + a 4
    clear * - a hstep5 hstep6 hb169 hb170
    omega
  · change a 0 + a 8 ≠ a 1 + a 5
    clear hstep1 hstep2 hstep3 hstep4 hstep6 h3 hb171 hb172
    omega
  · change a 0 + a 8 ≠ a 1 + a 7
    clear * - a hstep2 hb167 hb170
    omega
  · change a 0 + a 8 ≠ a 2 + a 5
    clear * - a hzero hstep5 h4 h5 hb170
    omega
  · change a 0 + a 8 ≠ a 3 + a 5
    clear * - a hzero h4 h5 hb167 hb168 hb169 hb170 hb171
    omega
  · exact hb172
  · change a 0 + a 8 ≠ a 6 + a 7
    clear hzero hbig hstep6 h3 h4 h5 hb168 hb169 hb171 hb172
    omega
  · change a 1 + a 7 ≠ a 2 + a 5
    clear hstep1 hstep2 hstep3 hstep4 hstep6 h3 hb171 hb172
    omega
  · change a 1 + a 7 ≠ a 3 + a 5
    clear * - a hzero hstep5 h4 h5 hb167
    omega
  · change a 1 + a 7 ≠ a 4 + a 5
    clear * - a hzero h4 h5 hb167 hb170 hb171
    omega
  · change a 1 + a 8 ≠ a 2 + a 5
    clear * - a hstep5 hstep6 h5 hb170
    omega
  · change a 1 + a 8 ≠ a 3 + a 5
    clear hstep1 hstep2 hstep3 hstep4 hstep6 h3 hb171 hb172
    omega
  · change a 1 + a 8 ≠ a 4 + a 5
    clear * - a hzero hstep5 h4 h5 hb167 hb170
    omega
  · change a 1 + a 8 ≠ a 6 + a 7
    clear * - a hstep1 hstep2 hstep4 hstep5 hb170
    omega
  · change a 2 + a 8 ≠ a 3 + a 5
    clear * - a hstep5 hstep6 h5 hb167 hb168 hb169 hb170
    omega
  · change a 2 + a 8 ≠ a 4 + a 5
    clear hstep1 hstep2 hstep3 hstep4 hstep6 h3 hb171 hb172
    omega
  · change a 2 + a 8 ≠ a 6 + a 7
    clear * - a hstep2 hstep4 hstep5 hb170
    omega
  · change a 3 + a 8 ≠ a 4 + a 5
    clear * - a hstep5 hstep6 hb170
    omega
  · change a 3 + a 8 ≠ a 6 + a 7
    clear * - a hstep4 hstep5 hb170
    omega
  · change a 4 + a 8 ≠ a 6 + a 7
    clear * - a hstep5 h5 hb168 hb170
    omega
  · exact hb171

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase179 (a : ℕ → ℕ) (A : Finset ℕ) (hcommon : ∀ d : ℕ, (∀ i : Fin 9, d ∣ a i.val) → d ∣ (1 : ℕ))
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep1 : a 1 < a 2)
    (h4 : a 1 + a 6 = a 7)
    (h5 : a 1 + a 4 = a 2 + a 3)
    (hb167 : a 0 + a 4 = a 1 + a 2)
    (hb168 : a 1 + a 5 = a 2 + a 4)
    (hb169 : a 0 + a 5 = a 1 + a 3)
    (hb173 : a 2 + a 8 = a 4 + a 7)
    (hb174 : a 2 + a 6 = a 3 + a 5) :
    20 ≤ (restrictedSumset A).card := by
  exfalso
  apply oma_freiman_size9_complement_impossible_scale (d := a 2 - a 1) hcommon hbig
  · intro i
    fin_cases i
    · refine ⟨0, ?_⟩
      change a 0 = (a 2 - a 1) * 0
      clear * - a hzero hstep1
      omega
    · refine ⟨2, ?_⟩
      change a 1 = (a 2 - a 1) * 2
      clear hbig h4 hb167 hb173 hb174
      omega
    · refine ⟨3, ?_⟩
      change a 2 = (a 2 - a 1) * 3
      clear hbig h4 hb167 hb173 hb174
      omega
    · refine ⟨4, ?_⟩
      change a 3 = (a 2 - a 1) * 4
      clear hbig h4 hb173 hb174
      omega
    · refine ⟨5, ?_⟩
      change a 4 = (a 2 - a 1) * 5
      clear hbig h4 hb173 hb174
      omega
    · refine ⟨6, ?_⟩
      change a 5 = (a 2 - a 1) * 6
      clear hbig h4 hb173 hb174
      omega
    · refine ⟨7, ?_⟩
      change a 6 = (a 2 - a 1) * 7
      clear hbig h4 hb173
      omega
    · refine ⟨9, ?_⟩
      change a 7 = (a 2 - a 1) * 9
      clear hbig hb173
      omega
    · refine ⟨11, ?_⟩
      change a 8 = (a 2 - a 1) * 11
      clear hbig
      omega
  · change a 8 ≤ 15 * (a 2 - a 1)
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase180 (a : ℕ → ℕ) (A : Finset ℕ) (hcommon : ∀ d : ℕ, (∀ i : Fin 9, d ∣ a i.val) → d ∣ (1 : ℕ))
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep1 : a 1 < a 2)
    (h4 : a 1 + a 6 = a 7)
    (h5 : a 1 + a 4 = a 2 + a 3)
    (hb167 : a 0 + a 4 = a 1 + a 2)
    (hb168 : a 1 + a 5 = a 2 + a 4)
    (hb169 : a 0 + a 5 = a 1 + a 3)
    (hb173 : a 2 + a 8 = a 4 + a 7)
    (hb175 : a 5 + a 8 = a 6 + a 7) :
    20 ≤ (restrictedSumset A).card := by
  exfalso
  apply oma_freiman_size9_complement_impossible_scale (d := a 2 - a 1) hcommon hbig
  · intro i
    fin_cases i
    · refine ⟨0, ?_⟩
      change a 0 = (a 2 - a 1) * 0
      clear * - a hzero hstep1
      omega
    · refine ⟨2, ?_⟩
      change a 1 = (a 2 - a 1) * 2
      clear hbig h4 hb167 hb173 hb175
      omega
    · refine ⟨3, ?_⟩
      change a 2 = (a 2 - a 1) * 3
      clear hbig h4 hb167 hb173 hb175
      omega
    · refine ⟨4, ?_⟩
      change a 3 = (a 2 - a 1) * 4
      clear hbig h4 hb173 hb175
      omega
    · refine ⟨5, ?_⟩
      change a 4 = (a 2 - a 1) * 5
      clear hbig h4 hb173 hb175
      omega
    · refine ⟨6, ?_⟩
      change a 5 = (a 2 - a 1) * 6
      clear hbig h4 hb173 hb175
      omega
    · refine ⟨8, ?_⟩
      change a 6 = (a 2 - a 1) * 8
      clear hbig h4
      omega
    · refine ⟨10, ?_⟩
      change a 7 = (a 2 - a 1) * 10
      clear hbig
      omega
    · refine ⟨12, ?_⟩
      change a 8 = (a 2 - a 1) * 12
      clear hbig
      omega
  · change a 8 ≤ 15 * (a 2 - a 1)
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase181 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (hstep5 : a 5 < a 6)
    (hstep6 : a 6 < a 7)
    (h3 : a 1 + a 4 ≠ a 5)
    (h4 : a 1 + a 6 = a 7)
    (h5 : a 1 + a 4 = a 2 + a 3)
    (hb167 : a 0 + a 4 = a 1 + a 2)
    (hb168 : a 1 + a 5 = a 2 + a 4)
    (hb169 : a 0 + a 5 = a 1 + a 3)
    (hb173 : a 2 + a 8 = a 4 + a 7)
    (hb174 : a 2 + a 6 ≠ a 3 + a 5)
    (hb175 : a 5 + a 8 ≠ a 6 + a 7) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 8), (1, 4), (1, 5), (1, 8), (2, 5), (2,
    6), (2, 7), (2, 8), (3, 8), (4, 5), (4, 8), (5, 8), (6, 7), (6, 8), (7, 8)]
    [((0, 5), (1, 4)), ((0, 8), (1, 4)), ((0, 8), (1, 5)), ((0, 8), (2, 5)), ((0, 8), (2,
    6)), ((0, 8), (2, 7)), ((0, 8), (4, 5)), ((0, 8), (6, 7)), ((1, 8), (2, 5)), ((1, 8),
    (2, 6)), ((1, 8), (2, 7)), ((1, 8), (4, 5)), ((1, 8), (6, 7)), ((2, 6), (4, 5)), ((2,
    7), (4, 5)), ((2, 8), (4, 5)), ((2, 8), (6, 7)), ((3, 8), (4, 5)), ((3, 8), (6, 7)),
    ((4, 8), (6, 7)), ((5, 8), (6, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · change a 0 + a 8 ≠ a 1 + a 4
    clear * - a hstep3 hstep5 hstep6 h5 hb167 hb168 hb173
    omega
  · change a 0 + a 8 ≠ a 1 + a 5
    clear * - a hstep5 hstep6 hb167 hb173
    omega
  · change a 0 + a 8 ≠ a 2 + a 5
    clear hstep0 hstep1 hstep2 hstep3 hstep4 h3 hb174 hb175
    omega
  · change a 0 + a 8 ≠ a 2 + a 6
    clear * - a hzero hstep2 h4 h5 hb173
    omega
  · change a 0 + a 8 ≠ a 2 + a 7
    clear * - a hstep1 hb167 hb173
    omega
  · change a 0 + a 8 ≠ a 4 + a 5
    clear * - a hzero h4 hb167 hb168 hb169 hb173 hb174
    omega
  · change a 0 + a 8 ≠ a 6 + a 7
    clear hzero hstep0 hstep6 h3 h4 h5 hb168 hb169 hb174 hb175
    omega
  · change a 1 + a 8 ≠ a 2 + a 5
    clear hzero hstep1 hstep2 hstep3 hstep4 h3 h4 hb174 hb175
    omega
  · change a 1 + a 8 ≠ a 2 + a 6
    clear * - a hstep0 hstep6 h5 hb167 hb168 hb169 hb173
    omega
  · change a 1 + a 8 ≠ a 2 + a 7
    clear * - a hstep0 h5 hb167 hb168 hb169 hb173
    omega
  · change a 1 + a 8 ≠ a 4 + a 5
    clear * - a hzero hstep5 hstep6 h4 h5 hb168 hb169 hb173
    omega
  · change a 1 + a 8 ≠ a 6 + a 7
    clear * - a hstep1 hstep4 hstep5 hb173
    omega
  · change a 2 + a 6 ≠ a 4 + a 5
    clear * - a hb173 hb175
    omega
  · change a 2 + a 7 ≠ a 4 + a 5
    clear * - a hzero hstep5 h4 hb167
    omega
  · change a 2 + a 8 ≠ a 4 + a 5
    clear * - a hstep5 hstep6 hb173
    omega
  · change a 2 + a 8 ≠ a 6 + a 7
    clear * - a hstep4 hstep5 hb173
    omega
  · change a 3 + a 8 ≠ a 4 + a 5
    clear hzero hstep1 hstep2 hstep3 hstep4 h3 h4 hb174 hb175
    omega
  · change a 3 + a 8 ≠ a 6 + a 7
    clear * - a hstep5 hb167 hb169 hb173
    omega
  · change a 4 + a 8 ≠ a 6 + a 7
    clear * - a h5 hb168 hb173 hb174
    omega
  · exact hb175

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase182 (a : ℕ → ℕ) (A : Finset ℕ) (hcommon : ∀ d : ℕ, (∀ i : Fin 9, d ∣ a i.val) → d ∣ (1 : ℕ))
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep1 : a 1 < a 2)
    (h4 : a 1 + a 6 = a 7)
    (h5 : a 1 + a 4 = a 2 + a 3)
    (hb167 : a 0 + a 4 = a 1 + a 2)
    (hb168 : a 1 + a 5 = a 2 + a 4)
    (hb169 : a 0 + a 5 = a 1 + a 3)
    (hb176 : a 1 + a 7 = a 4 + a 5)
    (hb177 : a 3 + a 8 = a 6 + a 7) :
    20 ≤ (restrictedSumset A).card := by
  exfalso
  apply oma_freiman_size9_complement_impossible_scale (d := a 2 - a 1) hcommon hbig
  · intro i
    fin_cases i
    · refine ⟨0, ?_⟩
      change a 0 = (a 2 - a 1) * 0
      clear * - a hzero hstep1
      omega
    · refine ⟨2, ?_⟩
      change a 1 = (a 2 - a 1) * 2
      clear hbig h4 hb167 hb176 hb177
      omega
    · refine ⟨3, ?_⟩
      change a 2 = (a 2 - a 1) * 3
      clear hbig h4 hb167 hb176 hb177
      omega
    · refine ⟨4, ?_⟩
      change a 3 = (a 2 - a 1) * 4
      clear hbig h4 hb176 hb177
      omega
    · refine ⟨5, ?_⟩
      change a 4 = (a 2 - a 1) * 5
      clear hbig h4 hb176 hb177
      omega
    · refine ⟨6, ?_⟩
      change a 5 = (a 2 - a 1) * 6
      clear hbig h4 hb176 hb177
      omega
    · refine ⟨7, ?_⟩
      change a 6 = (a 2 - a 1) * 7
      clear hzero hbig hb177
      omega
    · refine ⟨9, ?_⟩
      change a 7 = (a 2 - a 1) * 9
      clear hbig h4 hb177
      omega
    · refine ⟨12, ?_⟩
      change a 8 = (a 2 - a 1) * 12
      clear hzero hbig
      omega
  · change a 8 ≤ 15 * (a 2 - a 1)
    clear hzero
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase183 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (hstep5 : a 5 < a 6)
    (h4 : a 1 + a 6 = a 7)
    (h5 : a 1 + a 4 = a 2 + a 3)
    (hb167 : a 0 + a 4 = a 1 + a 2)
    (hb168 : a 1 + a 5 = a 2 + a 4)
    (hb169 : a 0 + a 5 = a 1 + a 3)
    (hb170 : a 3 + a 8 ≠ a 4 + a 7)
    (hb173 : a 2 + a 8 ≠ a 4 + a 7)
    (hb176 : a 1 + a 7 = a 4 + a 5)
    (hb177 : a 3 + a 8 ≠ a 6 + a 7) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (1, 5), (1, 7), (2, 6), (2,
    7), (3, 7), (3, 8), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    [((0, 6), (1, 5)), ((0, 7), (1, 5)), ((0, 7), (2, 6)), ((1, 7), (2, 6)), ((3, 8), (4,
    7)), ((3, 8), (5, 7)), ((3, 8), (6, 7)), ((4, 8), (5, 7)), ((4, 8), (6, 7)), ((5, 8),
    (6, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 6 ≠ a 1 + a 5
    clear hstep2 hstep4 hstep5 h5 hb170 hb173 hb177
    omega
  · change a 0 + a 7 ≠ a 1 + a 5
    clear * - a hstep4 hb167 hb168 hb176
    omega
  · change a 0 + a 7 ≠ a 2 + a 6
    clear * - a hstep5 hb167 hb176
    omega
  · change a 1 + a 7 ≠ a 2 + a 6
    clear * - a hzero hstep2 h4 h5 hb167
    omega
  · exact hb170
  · change a 3 + a 8 ≠ a 5 + a 7
    clear * - a hb167 hb169 hb173
    omega
  · exact hb177
  · change a 4 + a 8 ≠ a 5 + a 7
    clear * - a h5 hb168 hb170
    omega
  · change a 4 + a 8 ≠ a 6 + a 7
    clear * - a hzero h4 h5 hb169 hb173 hb176
    omega
  · change a 5 + a 8 ≠ a 6 + a 7
    clear * - a hzero h4 h5 hb167 hb170 hb176
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase184 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep5 : a 5 < a 6)
    (hstep6 : a 6 < a 7)
    (h3 : a 1 + a 4 ≠ a 5)
    (h4 : a 1 + a 6 = a 7)
    (h5 : a 1 + a 4 = a 2 + a 3)
    (hb167 : a 0 + a 4 = a 1 + a 2)
    (hb168 : a 1 + a 5 = a 2 + a 4)
    (hb169 : a 0 + a 5 = a 1 + a 3)
    (hb170 : a 3 + a 8 ≠ a 4 + a 7)
    (hb173 : a 2 + a 8 ≠ a 4 + a 7)
    (hb176 : a 1 + a 7 ≠ a 4 + a 5) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 7), (1, 4), (1, 5), (1, 7), (2, 5), (2,
    6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 7), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 5), (1, 4)), ((0, 7), (1, 4)), ((0, 7), (1, 5)), ((0, 7), (2, 5)), ((0, 7), (2,
    6)), ((1, 7), (2, 5)), ((1, 7), (2, 6)), ((2, 8), (3, 7)), ((2, 8), (4, 7)), ((3, 8),
    (4, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · change a 0 + a 7 ≠ a 1 + a 4
    clear hstep1 hstep2 h3 hb167 hb170 hb173 hb176
    omega
  · change a 0 + a 7 ≠ a 1 + a 5
    clear * - a hzero hstep5 h4
    omega
  · change a 0 + a 7 ≠ a 2 + a 5
    clear * - a hb167 hb176
    omega
  · change a 0 + a 7 ≠ a 2 + a 6
    clear * - a hzero hstep1 h4
    omega
  · change a 1 + a 7 ≠ a 2 + a 5
    clear hstep1 hstep2 h3 hb167 hb170 hb173 hb176
    omega
  · change a 1 + a 7 ≠ a 2 + a 6
    clear * - a hzero hstep2 h4 h5 hb167
    omega
  · change a 2 + a 8 ≠ a 3 + a 7
    clear * - a h5 hb167 hb168 hb169 hb170
    omega
  · exact hb173
  · exact hb170

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase185 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (hstep5 : a 5 < a 6)
    (hstep7 : a 7 < a 8)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h4 : a 1 + a 6 = a 7)
    (h5 : a 1 + a 4 = a 2 + a 3)
    (hb167 : a 0 + a 4 = a 1 + a 2)
    (hb168 : a 1 + a 5 = a 2 + a 4)
    (hb169 : a 0 + a 5 ≠ a 1 + a 3) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 5), (2, 7), (3,
    4), (3, 5), (3, 7), (4, 5), (4, 7), (4, 8), (5, 6), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 5), (1, 3)), ((0, 5), (1, 4)), ((0, 5), (3, 4)), ((1, 5), (3,
    4)), ((2, 5), (3, 4)), ((2, 7), (3, 4)), ((2, 7), (3, 5)), ((2, 7), (4, 5)), ((2, 7),
    (5, 6)), ((3, 7), (4, 5)), ((3, 7), (5, 6)), ((4, 7), (5, 6)), ((4, 8), (5, 6))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · exact hb169
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · change a 0 + a 5 ≠ a 3 + a 4
    clear * - a hstep2 hstep3 hb167 hb168
    omega
  · change a 1 + a 5 ≠ a 3 + a 4
    clear * - a hstep2 hb168
    omega
  · change a 2 + a 5 ≠ a 3 + a 4
    clear * - a hb167 hb169
    omega
  · change a 2 + a 7 ≠ a 3 + a 4
    clear hstep2 hstep7 h2 h3 h5 hb168 hb169
    omega
  · change a 2 + a 7 ≠ a 3 + a 5
    clear * - a hzero hstep3 hstep5 h4 hb167
    omega
  · change a 2 + a 7 ≠ a 4 + a 5
    clear * - a hzero hstep5 h4 hb167
    omega
  · change a 2 + a 7 ≠ a 5 + a 6
    clear * - a hzero hstep4 h4 hb167
    omega
  · change a 3 + a 7 ≠ a 4 + a 5
    clear * - a hzero hstep2 hstep5 h4 hb167
    omega
  · change a 3 + a 7 ≠ a 5 + a 6
    clear * - a hzero h4 hb169
    omega
  · change a 4 + a 7 ≠ a 5 + a 6
    clear * - a hzero hstep2 h4 h5 hb167 hb168
    omega
  · change a 4 + a 8 ≠ a 5 + a 6
    clear hstep3 hstep4 hstep5 h2 h3 hb169
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase186 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep4 : a 4 < a 5)
    (hstep5 : a 5 < a 6)
    (hstep6 : a 6 < a 7)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h4 : a 1 + a 6 = a 7)
    (h5 : a 1 + a 4 = a 2 + a 3)
    (hb167 : a 0 + a 4 = a 1 + a 2)
    (hb168 : a 1 + a 5 ≠ a 2 + a 4)
    (hb178 : a 3 + a 8 = a 4 + a 7)
    (hb179 : a 2 + a 8 = a 3 + a 7) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (1, 3), (1, 4), (1, 5), (1, 8), (2, 4), (2, 5), (2,
    8), (3, 4), (3, 5), (3, 8), (4, 5), (4, 8), (5, 7), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((1, 5), (2, 4)), ((1, 5), (3, 4)), ((1, 8), (2, 4)), ((1, 8), (2,
    5)), ((1, 8), (3, 4)), ((1, 8), (3, 5)), ((1, 8), (4, 5)), ((1, 8), (5, 7)), ((2, 5),
    (3, 4)), ((2, 8), (3, 4)), ((2, 8), (3, 5)), ((2, 8), (4, 5)), ((2, 8), (5, 7)), ((3,
    8), (4, 5)), ((3, 8), (5, 7)), ((4, 8), (5, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · exact hb168
  · change a 1 + a 5 ≠ a 3 + a 4
    clear * - a hzero h3 h5 hb167
    omega
  · change a 1 + a 8 ≠ a 2 + a 4
    clear * - a hstep4 hstep5 hstep6 h5 hb178
    omega
  · change a 1 + a 8 ≠ a 2 + a 5
    clear * - a hstep5 hstep6 h5 hb178
    omega
  · change a 1 + a 8 ≠ a 3 + a 4
    clear hstep0 h2 h3 hb168
    omega
  · change a 1 + a 8 ≠ a 3 + a 5
    clear hstep4 hstep6 h2 h3 hb168
    omega
  · change a 1 + a 8 ≠ a 4 + a 5
    clear * - a hzero hstep5 h4 h5 hb167 hb178
    omega
  · change a 1 + a 8 ≠ a 5 + a 7
    clear * - a hstep0 hstep4 h5 hb167 hb178
    omega
  · change a 2 + a 5 ≠ a 3 + a 4
    clear * - a h5 hb168 hb178 hb179
    omega
  · change a 2 + a 8 ≠ a 3 + a 4
    clear * - a hstep4 hstep5 hstep6 hb179
    omega
  · change a 2 + a 8 ≠ a 3 + a 5
    clear * - a hstep5 hstep6 hb179
    omega
  · change a 2 + a 8 ≠ a 4 + a 5
    clear hstep4 hstep6 h2 h3 h5 hb168
    omega
  · change a 2 + a 8 ≠ a 5 + a 7
    clear hzero hstep5 hstep6 h2 h3 h4 h5 hb168
    omega
  · change a 3 + a 8 ≠ a 4 + a 5
    clear * - a hstep5 hstep6 hb178
    omega
  · change a 3 + a 8 ≠ a 5 + a 7
    clear * - a hstep4 hb178
    omega
  · change a 4 + a 8 ≠ a 5 + a 7
    clear * - a h5 hb168 hb178
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase187 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (hstep5 : a 5 < a 6)
    (hstep6 : a 6 < a 7)
    (h2 : a 1 + a 3 ≠ a 4)
    (h4 : a 1 + a 6 = a 7)
    (h5 : a 1 + a 4 = a 2 + a 3)
    (hb167 : a 0 + a 4 = a 1 + a 2)
    (hb168 : a 1 + a 5 ≠ a 2 + a 4)
    (hb178 : a 3 + a 8 = a 4 + a 7)
    (hb179 : a 2 + a 8 ≠ a 3 + a 7) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (1, 3), (1, 4), (1, 5), (1, 8), (2, 4), (2, 5), (2,
    8), (3, 5), (3, 7), (3, 8), (4, 5), (4, 8), (5, 7), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((1, 5), (2, 4)), ((1, 8), (2, 4)), ((1, 8), (2, 5)), ((1, 8), (3,
    5)), ((1, 8), (3, 7)), ((1, 8), (4, 5)), ((1, 8), (5, 7)), ((2, 8), (3, 5)), ((2, 8),
    (3, 7)), ((2, 8), (4, 5)), ((2, 8), (5, 7)), ((3, 7), (4, 5)), ((3, 8), (4, 5)), ((3,
    8), (5, 7)), ((4, 8), (5, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · exact hb168
  · change a 1 + a 8 ≠ a 2 + a 4
    clear * - a hstep4 hstep5 hstep6 h5 hb178
    omega
  · change a 1 + a 8 ≠ a 2 + a 5
    clear * - a hstep5 hstep6 h5 hb178
    omega
  · change a 1 + a 8 ≠ a 3 + a 5
    clear hstep2 hstep3 hstep4 hstep6 h2 hb168 hb179
    omega
  · change a 1 + a 8 ≠ a 3 + a 7
    clear * - a hstep2 h5 hb178
    omega
  · change a 1 + a 8 ≠ a 4 + a 5
    clear * - a hzero hstep5 h4 h5 hb167 hb178
    omega
  · change a 1 + a 8 ≠ a 5 + a 7
    clear * - a hstep1 hstep2 hstep4 hb178
    omega
  · change a 2 + a 8 ≠ a 3 + a 5
    clear hstep2 hstep3 hstep4 hstep6 h2 hb168 hb179
    omega
  · exact hb179
  · change a 2 + a 8 ≠ a 4 + a 5
    clear * - a hzero hstep3 hstep5 h4 hb167 hb178
    omega
  · change a 2 + a 8 ≠ a 5 + a 7
    clear * - a hstep2 hstep4 hb178
    omega
  · change a 3 + a 7 ≠ a 4 + a 5
    clear * - a hzero hstep2 hstep5 h4 hb167
    omega
  · change a 3 + a 8 ≠ a 4 + a 5
    clear * - a hstep5 hstep6 hb178
    omega
  · change a 3 + a 8 ≠ a 5 + a 7
    clear * - a hstep4 hb178
    omega
  · change a 4 + a 8 ≠ a 5 + a 7
    clear * - a h5 hb168 hb178
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase188 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (hstep5 : a 5 < a 6)
    (hstep6 : a 6 < a 7)
    (h4 : a 1 + a 6 = a 7)
    (h5 : a 1 + a 4 = a 2 + a 3)
    (hb167 : a 0 + a 4 = a 1 + a 2)
    (hb168 : a 1 + a 5 ≠ a 2 + a 4)
    (hb178 : a 3 + a 8 ≠ a 4 + a 7)
    (hb180 : a 1 + a 7 = a 4 + a 5)
    (hb181 : a 0 + a 7 = a 3 + a 4) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (1, 5), (1, 7), (2, 4), (2,
    6), (2, 7), (3, 5), (3, 7), (4, 7), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    [((0, 5), (2, 4)), ((0, 6), (1, 5)), ((0, 6), (2, 4)), ((0, 6), (3, 5)), ((0, 7), (1,
    5)), ((0, 7), (2, 4)), ((0, 7), (2, 6)), ((0, 7), (3, 5)), ((1, 5), (2, 4)), ((1, 7),
    (2, 4)), ((1, 7), (2, 6)), ((1, 7), (3, 5)), ((2, 6), (3, 5)), ((2, 7), (3, 5)), ((5,
    8), (6, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 5 ≠ a 2 + a 4
    clear * - a hstep1 hstep3 hb180 hb181
    omega
  · change a 0 + a 6 ≠ a 1 + a 5
    clear * - a hzero hstep2 h4 h5 hb167 hb180
    omega
  · change a 0 + a 6 ≠ a 2 + a 4
    clear * - a hzero hstep3 h4 hb167 hb181
    omega
  · change a 0 + a 6 ≠ a 3 + a 5
    clear * - a hstep2 hstep6 hb167 hb180
    omega
  · change a 0 + a 7 ≠ a 1 + a 5
    clear * - a hstep1 hb167 hb180
    omega
  · change a 0 + a 7 ≠ a 2 + a 4
    clear * - a hstep4 hb167 hb180
    omega
  · change a 0 + a 7 ≠ a 2 + a 6
    clear * - a hstep5 hb167 hb180
    omega
  · change a 0 + a 7 ≠ a 3 + a 5
    clear * - a hstep2 hb167 hb180
    omega
  · exact hb168
  · change a 1 + a 7 ≠ a 2 + a 4
    clear * - a hstep2 hstep3 hstep4 hb180
    omega
  · change a 1 + a 7 ≠ a 2 + a 6
    clear * - a hzero hstep2 h4 h5 hb167
    omega
  · change a 1 + a 7 ≠ a 3 + a 5
    clear * - a hstep3 hb180
    omega
  · change a 2 + a 6 ≠ a 3 + a 5
    clear * - a hzero h4 hb168 hb181
    omega
  · change a 2 + a 7 ≠ a 3 + a 5
    clear * - a hstep1 hstep3 hb180
    omega
  · change a 5 + a 8 ≠ a 6 + a 7
    clear * - a hzero h4 h5 hb167 hb178 hb180
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase189 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (hstep5 : a 5 < a 6)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h4 : a 1 + a 6 = a 7)
    (h5 : a 1 + a 4 = a 2 + a 3)
    (hb167 : a 0 + a 4 = a 1 + a 2)
    (hb168 : a 1 + a 5 ≠ a 2 + a 4)
    (hb178 : a 3 + a 8 ≠ a 4 + a 7)
    (hb180 : a 1 + a 7 = a 4 + a 5)
    (hb181 : a 0 + a 7 ≠ a 3 + a 4) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 7), (1, 3), (1, 4), (1, 5), (1, 7), (2, 4), (2,
    7), (3, 4), (3, 5), (3, 7), (4, 7), (5, 6), (5, 8), (6, 7), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 7), (1, 3)), ((0, 7), (1, 4)), ((0, 7), (1, 5)), ((0, 7), (2,
    4)), ((0, 7), (3, 4)), ((0, 7), (3, 5)), ((0, 7), (5, 6)), ((1, 5), (2, 4)), ((1, 5),
    (3, 4)), ((1, 7), (2, 4)), ((1, 7), (3, 4)), ((1, 7), (3, 5)), ((1, 7), (5, 6)), ((2,
    7), (3, 4)), ((2, 7), (3, 5)), ((2, 7), (5, 6)), ((3, 7), (5, 6)), ((4, 7), (5, 6)),
    ((5, 8), (6, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · change a 0 + a 7 ≠ a 1 + a 3
    clear * - a hstep1 hstep3 hstep4 hb167 hb180
    omega
  · change a 0 + a 7 ≠ a 1 + a 4
    clear * - a hstep3 hstep4 h5 hb167 hb180
    omega
  · change a 0 + a 7 ≠ a 1 + a 5
    clear * - a hstep1 hb167 hb180
    omega
  · change a 0 + a 7 ≠ a 2 + a 4
    clear * - a hstep4 hb167 hb180
    omega
  · exact hb181
  · change a 0 + a 7 ≠ a 3 + a 5
    clear * - a hstep2 hb167 hb180
    omega
  · change a 0 + a 7 ≠ a 5 + a 6
    clear hzero hstep1 h2 h3 h4 h5 hb168 hb178 hb181
    omega
  · exact hb168
  · change a 1 + a 5 ≠ a 3 + a 4
    clear * - a hzero h3 h5 hb167
    omega
  · change a 1 + a 7 ≠ a 2 + a 4
    clear * - a hstep2 hstep3 hstep4 hb180
    omega
  · change a 1 + a 7 ≠ a 3 + a 4
    clear * - a hstep3 hstep4 hb180
    omega
  · change a 1 + a 7 ≠ a 3 + a 5
    clear * - a hstep3 hb180
    omega
  · change a 1 + a 7 ≠ a 5 + a 6
    clear * - a hstep4 hstep5 hb180
    omega
  · change a 2 + a 7 ≠ a 3 + a 4
    clear * - a hstep1 hstep3 hstep4 hb180
    omega
  · change a 2 + a 7 ≠ a 3 + a 5
    clear * - a hstep1 hstep3 hb180
    omega
  · change a 2 + a 7 ≠ a 5 + a 6
    clear * - a hzero hstep4 h4 hb167
    omega
  · change a 3 + a 7 ≠ a 5 + a 6
    clear * - a hzero h4 hb180 hb181
    omega
  · change a 4 + a 7 ≠ a 5 + a 6
    clear * - a h3 h4
    omega
  · change a 5 + a 8 ≠ a 6 + a 7
    clear * - a hzero h4 h5 hb167 hb178 hb180
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase190 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (hstep5 : a 5 < a 6)
    (hstep7 : a 7 < a 8)
    (h2 : a 1 + a 3 ≠ a 4)
    (h4 : a 1 + a 6 = a 7)
    (h5 : a 1 + a 4 = a 2 + a 3)
    (hb167 : a 0 + a 4 = a 1 + a 2)
    (hb168 : a 1 + a 5 ≠ a 2 + a 4)
    (hb178 : a 3 + a 8 ≠ a 4 + a 7)
    (hb180 : a 1 + a 7 ≠ a 4 + a 5) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (1, 3), (1, 4), (1, 5), (1, 7), (2, 4), (2, 5), (2,
    7), (3, 5), (3, 7), (3, 8), (4, 5), (4, 7), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((1, 5), (2, 4)), ((1, 7), (2, 4)), ((1, 7), (2, 5)), ((1, 7), (3,
    5)), ((1, 7), (4, 5)), ((2, 7), (3, 5)), ((2, 7), (4, 5)), ((3, 7), (4, 5)), ((3, 8),
    (4, 5)), ((3, 8), (4, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · exact hb168
  · change a 1 + a 7 ≠ a 2 + a 4
    clear hstep3 hstep7 h2 hb168 hb178 hb180
    omega
  · change a 1 + a 7 ≠ a 2 + a 5
    clear * - a hzero hstep2 hstep5 h4 h5 hb167
    omega
  · change a 1 + a 7 ≠ a 3 + a 5
    clear * - a hzero hstep5 h4 h5 hb167
    omega
  · exact hb180
  · change a 2 + a 7 ≠ a 3 + a 5
    clear * - a hzero hstep3 hstep5 h4 hb167
    omega
  · change a 2 + a 7 ≠ a 4 + a 5
    clear * - a hzero hstep5 h4 hb167
    omega
  · change a 3 + a 7 ≠ a 4 + a 5
    clear * - a hzero hstep2 hstep5 h4 hb167
    omega
  · change a 3 + a 8 ≠ a 4 + a 5
    clear hstep3 hstep4 h2 h5 hb168 hb178 hb180
    omega
  · exact hb178

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase191 (a : ℕ → ℕ) (A : Finset ℕ) (hcommon : ∀ d : ℕ, (∀ i : Fin 9, d ∣ a i.val) → d ∣ (1 : ℕ))
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep1 : a 1 < a 2)
    (h4 : a 1 + a 6 = a 7)
    (h5 : a 1 + a 4 = a 2 + a 3)
    (hb182 : a 1 + a 5 = a 2 + a 4)
    (hb183 : a 3 + a 8 = a 4 + a 7)
    (hb184 : a 5 + a 8 = a 6 + a 7)
    (hb185 : a 1 + a 7 = a 4 + a 6)
    (hb186 : a 0 + a 6 = a 1 + a 3) :
    20 ≤ (restrictedSumset A).card := by
  exfalso
  apply oma_freiman_size9_complement_impossible_scale (d := a 2 - a 1) hcommon hbig
  · intro i
    fin_cases i
    · refine ⟨0, ?_⟩
      change a 0 = (a 2 - a 1) * 0
      clear * - a hzero hstep1
      omega
    · refine ⟨3, ?_⟩
      change a 1 = (a 2 - a 1) * 3
      clear hbig h4 hb185
      omega
    · refine ⟨4, ?_⟩
      change a 2 = (a 2 - a 1) * 4
      clear hbig h4 hb185
      omega
    · refine ⟨5, ?_⟩
      change a 3 = (a 2 - a 1) * 5
      clear hbig
      omega
    · refine ⟨6, ?_⟩
      change a 4 = (a 2 - a 1) * 6
      clear hbig
      omega
    · refine ⟨7, ?_⟩
      change a 5 = (a 2 - a 1) * 7
      clear hbig
      omega
    · refine ⟨8, ?_⟩
      change a 6 = (a 2 - a 1) * 8
      clear hbig
      omega
    · refine ⟨11, ?_⟩
      change a 7 = (a 2 - a 1) * 11
      clear hbig
      omega
    · refine ⟨12, ?_⟩
      change a 8 = (a 2 - a 1) * 12
      clear hbig
      omega
  · change a 8 ≤ 15 * (a 2 - a 1)
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase192 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep0 : a 0 < a 1)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (hstep5 : a 5 < a 6)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h4 : a 1 + a 6 = a 7)
    (h5 : a 1 + a 4 = a 2 + a 3)
    (hb182 : a 1 + a 5 = a 2 + a 4)
    (hb183 : a 3 + a 8 = a 4 + a 7)
    (hb184 : a 5 + a 8 = a 6 + a 7)
    (hb185 : a 1 + a 7 = a 4 + a 6)
    (hb186 : a 0 + a 6 ≠ a 1 + a 3) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (1, 3), (1, 4), (1, 5), (1,
    7), (1, 8), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 5), (1, 3)), ((0, 5), (1, 4)), ((0, 6), (1, 3)), ((0, 6), (1,
    4)), ((0, 6), (1, 5)), ((0, 6), (3, 5)), ((0, 7), (1, 3)), ((0, 7), (1, 4)), ((0, 7),
    (1, 5)), ((0, 7), (3, 5)), ((0, 7), (3, 6)), ((1, 7), (3, 5)), ((1, 7), (3, 6)), ((1,
    8), (3, 5)), ((1, 8), (3, 6)), ((1, 8), (3, 7)), ((2, 8), (3, 5)), ((2, 8), (3, 6)),
    ((2, 8), (3, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · change a 0 + a 5 ≠ a 1 + a 3
    clear * - a hzero hstep2 h4 hb182 hb185
    omega
  · change a 0 + a 5 ≠ a 1 + a 4
    clear * - a hzero h3
    omega
  · exact hb186
  · change a 0 + a 6 ≠ a 1 + a 4
    clear * - a hzero hstep2 h4 hb182 hb183 hb184 hb185
    omega
  · change a 0 + a 6 ≠ a 1 + a 5
    clear hstep0 hstep1 hstep3 hstep4 hstep5 h2 h3 hb186
    omega
  · change a 0 + a 6 ≠ a 3 + a 5
    clear * - a hstep0 hstep2 h5 hb183 hb184
    omega
  · change a 0 + a 7 ≠ a 1 + a 3
    clear * - a hzero hstep3 hstep4 hstep5 h4
    omega
  · change a 0 + a 7 ≠ a 1 + a 4
    clear * - a hzero hstep3 hstep5 h4 h5 hb182
    omega
  · change a 0 + a 7 ≠ a 1 + a 5
    clear * - a hzero hstep1 h4 h5 hb183 hb184
    omega
  · change a 0 + a 7 ≠ a 3 + a 5
    clear * - a hzero hstep2 h4 h5 hb183 hb184
    omega
  · change a 0 + a 7 ≠ a 3 + a 6
    clear hstep0 hstep1 hstep3 hstep4 hstep5 h2 h3 hb186
    omega
  · change a 1 + a 7 ≠ a 3 + a 5
    clear * - a hstep1 h5 hb183 hb184 hb185
    omega
  · change a 1 + a 7 ≠ a 3 + a 6
    clear * - a hstep1 h5 hb185
    omega
  · change a 1 + a 8 ≠ a 3 + a 5
    clear * - a hstep1 h5 hb183 hb184 hb185
    omega
  · change a 1 + a 8 ≠ a 3 + a 6
    clear * - a hstep1 h5 hb183 hb185
    omega
  · change a 1 + a 8 ≠ a 3 + a 7
    clear * - a hstep2 h5 hb183
    omega
  · change a 2 + a 8 ≠ a 3 + a 5
    clear * - a hstep1 h5 hb183 hb184 hb185
    omega
  · change a 2 + a 8 ≠ a 3 + a 6
    clear * - a hstep1 h5 hb183 hb185
    omega
  · change a 2 + a 8 ≠ a 3 + a 7
    clear * - a hzero h4 hb182 hb184 hb185 hb186
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase193 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h4 : a 1 + a 6 = a 7)
    (h5 : a 1 + a 4 = a 2 + a 3)
    (hb167 : a 0 + a 4 ≠ a 1 + a 2)
    (hb182 : a 1 + a 5 = a 2 + a 4)
    (hb183 : a 3 + a 8 = a 4 + a 7)
    (hb184 : a 5 + a 8 = a 6 + a 7)
    (hb185 : a 1 + a 7 ≠ a 4 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 7), (0, 8), (1, 2), (1, 3), (1, 4), (1, 5), (1,
    7), (1, 8), (3, 6), (3, 7), (3, 8), (4, 6), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (1, 3)), ((0, 7), (1, 2)), ((0, 7), (1,
    3)), ((0, 7), (1, 4)), ((0, 7), (1, 5)), ((0, 7), (3, 6)), ((0, 7), (4, 6)), ((0, 8),
    (1, 2)), ((0, 8), (1, 3)), ((0, 8), (1, 4)), ((0, 8), (1, 5)), ((0, 8), (1, 7)), ((0,
    8), (3, 6)), ((0, 8), (3, 7)), ((0, 8), (4, 6)), ((1, 7), (3, 6)), ((1, 7), (4, 6)),
    ((1, 8), (3, 6)), ((1, 8), (3, 7)), ((1, 8), (4, 6)), ((3, 7), (4, 6)), ((3, 8), (4,
    6))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear * - a hzero h1
    omega
  · exact hb167
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · change a 0 + a 7 ≠ a 1 + a 2
    clear hstep0 hstep6 h1 h2 hb167 hb185
    omega
  · change a 0 + a 7 ≠ a 1 + a 3
    clear hstep0 hstep2 hstep6 h1 h2 hb167 hb185
    omega
  · change a 0 + a 7 ≠ a 1 + a 4
    clear hstep0 hstep2 hstep6 h1 h2 hb167 hb185
    omega
  · change a 0 + a 7 ≠ a 1 + a 5
    clear * - a hzero hstep1 h4 h5 hb183 hb184
    omega
  · change a 0 + a 7 ≠ a 3 + a 6
    clear * - a hzero hstep1 hstep2 h4
    omega
  · change a 0 + a 7 ≠ a 4 + a 6
    clear * - a hzero hstep1 hstep2 h4 h5
    omega
  · change a 0 + a 8 ≠ a 1 + a 2
    clear hstep0 hstep6 h1 h2 hb167 hb185
    omega
  · change a 0 + a 8 ≠ a 1 + a 3
    clear hstep0 hstep2 hstep6 h1 h2 hb167 hb185
    omega
  · change a 0 + a 8 ≠ a 1 + a 4
    clear hstep0 hstep2 hstep6 h1 h2 hb167 hb185
    omega
  · change a 0 + a 8 ≠ a 1 + a 5
    clear * - a hzero hstep1 h4 h5 hb183 hb184
    omega
  · change a 0 + a 8 ≠ a 1 + a 7
    clear * - a hzero h2 hb183
    omega
  · change a 0 + a 8 ≠ a 3 + a 6
    clear * - a hzero hstep2 h4 h5 hb183
    omega
  · change a 0 + a 8 ≠ a 3 + a 7
    clear * - a hstep0 hstep2 h5 hb183
    omega
  · change a 0 + a 8 ≠ a 4 + a 6
    clear * - a hzero hstep1 hstep2 h4 hb183
    omega
  · change a 1 + a 7 ≠ a 3 + a 6
    clear * - a hzero h4 h5 hb167
    omega
  · exact hb185
  · change a 1 + a 8 ≠ a 3 + a 6
    clear * - a h1 h4 h5 hb183
    omega
  · change a 1 + a 8 ≠ a 3 + a 7
    clear * - a hstep2 h5 hb183
    omega
  · change a 1 + a 8 ≠ a 4 + a 6
    clear * - a hzero h4 h5 hb167 hb183
    omega
  · change a 3 + a 7 ≠ a 4 + a 6
    clear * - a h2 h4
    omega
  · change a 3 + a 8 ≠ a 4 + a 6
    clear * - a hstep6 hb183
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase194 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (hstep5 : a 5 < a 6)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 ≠ a 5)
    (h4 : a 1 + a 6 = a 7)
    (h5 : a 1 + a 4 = a 2 + a 3)
    (hb167 : a 0 + a 4 ≠ a 1 + a 2)
    (hb182 : a 1 + a 5 = a 2 + a 4)
    (hb183 : a 3 + a 8 = a 4 + a 7)
    (hb184 : a 5 + a 8 ≠ a 6 + a 7) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 7), (0, 8), (1, 2), (1, 3), (1, 4), (1, 5), (2,
    5), (3, 6), (3, 7), (3, 8), (4, 6), (4, 8), (5, 8), (6, 7), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (1, 3)), ((0, 7), (1, 2)), ((0, 7), (1,
    3)), ((0, 7), (1, 4)), ((0, 7), (1, 5)), ((0, 7), (2, 5)), ((0, 7), (3, 6)), ((0, 7),
    (4, 6)), ((0, 8), (1, 2)), ((0, 8), (1, 3)), ((0, 8), (1, 4)), ((0, 8), (1, 5)), ((0,
    8), (2, 5)), ((0, 8), (3, 6)), ((0, 8), (3, 7)), ((0, 8), (4, 6)), ((0, 8), (6, 7)),
    ((3, 7), (4, 6)), ((3, 8), (4, 6)), ((3, 8), (6, 7)), ((4, 8), (6, 7)), ((5, 8), (6,
    7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear * - a hzero h1
    omega
  · exact hb167
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · change a 0 + a 7 ≠ a 1 + a 2
    clear * - a hzero hstep2 hstep3 hstep4 hstep5 h4
    omega
  · change a 0 + a 7 ≠ a 1 + a 3
    clear * - a hzero hstep3 hstep4 hstep5 h4
    omega
  · change a 0 + a 7 ≠ a 1 + a 4
    clear * - a hzero hstep3 hstep5 h4 h5 hb182
    omega
  · change a 0 + a 7 ≠ a 1 + a 5
    clear * - a hzero hstep5 h4
    omega
  · change a 0 + a 7 ≠ a 2 + a 5
    clear * - a hzero h4 h5 hb183 hb184
    omega
  · change a 0 + a 7 ≠ a 3 + a 6
    clear * - a hzero hstep1 hstep2 h4
    omega
  · change a 0 + a 7 ≠ a 4 + a 6
    clear * - a hzero hstep1 hstep2 hstep3 h4
    omega
  · change a 0 + a 8 ≠ a 1 + a 2
    clear hstep0 hstep3 hstep4 hstep6 h1 h2 h3 hb167 hb184
    omega
  · change a 0 + a 8 ≠ a 1 + a 3
    clear * - a hzero hstep1 hstep5 h4 h5 hb182 hb183
    omega
  · change a 0 + a 8 ≠ a 1 + a 4
    clear * - a hzero hstep3 hstep5 h4 h5 hb182 hb183
    omega
  · change a 0 + a 8 ≠ a 1 + a 5
    clear * - a hzero hstep4 hstep5 h4 h5 hb182 hb183
    omega
  · change a 0 + a 8 ≠ a 2 + a 5
    clear * - a hzero hstep5 h4 h5 hb183
    omega
  · change a 0 + a 8 ≠ a 3 + a 6
    clear * - a hzero hstep2 h4 h5 hb183
    omega
  · change a 0 + a 8 ≠ a 3 + a 7
    clear * - a hstep0 hstep2 h5 hb183
    omega
  · change a 0 + a 8 ≠ a 4 + a 6
    clear * - a hzero hstep1 hstep2 h4 hb183
    omega
  · change a 0 + a 8 ≠ a 6 + a 7
    clear * - a hstep0 hstep1 hstep2 hstep5 hb182 hb183
    omega
  · change a 3 + a 7 ≠ a 4 + a 6
    clear * - a h3 h4 h5 hb182
    omega
  · change a 3 + a 8 ≠ a 4 + a 6
    clear * - a hstep6 hb183
    omega
  · change a 3 + a 8 ≠ a 6 + a 7
    clear * - a hstep1 hstep5 hb182 hb183
    omega
  · change a 4 + a 8 ≠ a 6 + a 7
    clear * - a hstep5 h5 hb182 hb183
    omega
  · exact hb184

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase195 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (hstep5 : a 5 < a 6)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h4 : a 1 + a 6 = a 7)
    (h5 : a 1 + a 4 = a 2 + a 3)
    (hb167 : a 0 + a 4 ≠ a 1 + a 2)
    (hb182 : a 1 + a 5 = a 2 + a 4)
    (hb183 : a 3 + a 8 ≠ a 4 + a 7) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 7), (1, 2), (1, 3), (1, 4), (1, 5), (1, 7), (2,
    6), (2, 7), (3, 6), (3, 7), (3, 8), (4, 7), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (1, 3)), ((0, 7), (1, 2)), ((0, 7), (1,
    3)), ((0, 7), (1, 4)), ((0, 7), (1, 5)), ((0, 7), (2, 6)), ((0, 7), (3, 6)), ((1, 7),
    (2, 6)), ((1, 7), (3, 6)), ((2, 7), (3, 6)), ((3, 8), (4, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear * - a hzero h1
    omega
  · exact hb167
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · change a 0 + a 7 ≠ a 1 + a 2
    clear hstep1 h1 h2 h5 hb167 hb182 hb183
    omega
  · change a 0 + a 7 ≠ a 1 + a 3
    clear * - a hzero hstep3 hstep4 hstep5 h4
    omega
  · change a 0 + a 7 ≠ a 1 + a 4
    clear * - a hzero hstep3 hstep5 h4 h5 hb182
    omega
  · change a 0 + a 7 ≠ a 1 + a 5
    clear * - a hzero hstep5 h4
    omega
  · change a 0 + a 7 ≠ a 2 + a 6
    clear * - a hzero hstep1 h4
    omega
  · change a 0 + a 7 ≠ a 3 + a 6
    clear * - a hzero hstep1 hstep2 h4
    omega
  · change a 1 + a 7 ≠ a 2 + a 6
    clear * - a h2 h4 h5
    omega
  · change a 1 + a 7 ≠ a 3 + a 6
    clear * - a hzero h4 h5 hb167
    omega
  · change a 2 + a 7 ≠ a 3 + a 6
    clear * - a h1 h4
    omega
  · exact hb183

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase196 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (h1 : a 1 + a 2 ≠ a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h4 : a 1 + a 6 = a 7)
    (hb167 : a 0 + a 4 ≠ a 1 + a 2)
    (hb182 : a 1 + a 5 ≠ a 2 + a 4) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (2, 4), (2, 5), (2,
    6), (2, 7), (3, 6), (3, 7), (4, 6), (4, 7), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 3), (1, 2)), ((0, 4), (1, 2)), ((0, 4), (1, 3)), ((1, 5), (2, 4)), ((2, 7), (3,
    6)), ((2, 7), (4, 6)), ((3, 7), (4, 6))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 3 ≠ a 1 + a 2
    clear * - a hzero h1
    omega
  · exact hb167
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · exact hb182
  · change a 2 + a 7 ≠ a 3 + a 6
    clear * - a h1 h4
    omega
  · change a 2 + a 7 ≠ a 4 + a 6
    clear h1 h2 hb182
    omega
  · change a 3 + a 7 ≠ a 4 + a 6
    clear * - a h2 h4
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase197 (a : ℕ → ℕ) (A : Finset ℕ) (hcommon : ∀ d : ℕ, (∀ i : Fin 9, d ∣ a i.val) → d ∣ (1 : ℕ))
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep0 : a 0 < a 1)
    (h1 : a 1 + a 2 = a 3)
    (h3 : a 1 + a 4 = a 5)
    (hb187 : a 4 + a 8 = a 5 + a 7)
    (hb188 : a 5 + a 8 = a 6 + a 7)
    (hb189 : a 0 + a 6 = a 2 + a 4)
    (hb190 : a 0 + a 4 = a 2 + a 3)
    (hb191 : a 1 + a 8 = a 4 + a 5) :
    20 ≤ (restrictedSumset A).card := by
  exfalso
  apply oma_freiman_size9_complement_impossible_scale (d := a 1 - a 0) hcommon hbig
  · intro i
    fin_cases i
    · refine ⟨0, ?_⟩
      change a 0 = (a 1 - a 0) * 0
      clear * - a hzero hstep0
      omega
    · refine ⟨1, ?_⟩
      change a 1 = (a 1 - a 0) * 1
      clear * - a hzero hstep0
      omega
    · refine ⟨2, ?_⟩
      change a 2 = (a 1 - a 0) * 2
      clear hbig h1 hb190 hb191
      omega
    · refine ⟨3, ?_⟩
      change a 3 = (a 1 - a 0) * 3
      clear hbig hb190 hb191
      omega
    · refine ⟨5, ?_⟩
      change a 4 = (a 1 - a 0) * 5
      clear hbig hb191
      omega
    · refine ⟨6, ?_⟩
      change a 5 = (a 1 - a 0) * 6
      clear hbig hb191
      omega
    · refine ⟨7, ?_⟩
      change a 6 = (a 1 - a 0) * 7
      clear hbig hb191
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
private theorem freimanSizeNineCase198 (a : ℕ → ℕ) (A : Finset ℕ) (hcommon : ∀ d : ℕ, (∀ i : Fin 9, d ∣ a i.val) → d ∣ (1 : ℕ))
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep0 : a 0 < a 1)
    (h1 : a 1 + a 2 = a 3)
    (h3 : a 1 + a 4 = a 5)
    (hb187 : a 4 + a 8 = a 5 + a 7)
    (hb188 : a 5 + a 8 = a 6 + a 7)
    (hb189 : a 0 + a 6 = a 2 + a 4)
    (hb190 : a 0 + a 4 = a 2 + a 3)
    (hb192 : a 1 + a 8 = a 4 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  exfalso
  apply oma_freiman_size9_complement_impossible_scale (d := a 1 - a 0) hcommon hbig
  · intro i
    fin_cases i
    · refine ⟨0, ?_⟩
      change a 0 = (a 1 - a 0) * 0
      clear * - a hzero hstep0
      omega
    · refine ⟨1, ?_⟩
      change a 1 = (a 1 - a 0) * 1
      clear * - a hzero hstep0
      omega
    · refine ⟨2, ?_⟩
      change a 2 = (a 1 - a 0) * 2
      clear hbig h1 hb190 hb192
      omega
    · refine ⟨3, ?_⟩
      change a 3 = (a 1 - a 0) * 3
      clear hbig hb190 hb192
      omega
    · refine ⟨5, ?_⟩
      change a 4 = (a 1 - a 0) * 5
      clear hbig hb192
      omega
    · refine ⟨6, ?_⟩
      change a 5 = (a 1 - a 0) * 6
      clear hbig hb192
      omega
    · refine ⟨7, ?_⟩
      change a 6 = (a 1 - a 0) * 7
      clear hbig hb192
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
private theorem freimanSizeNineCase199 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 = a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 = a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (hb187 : a 4 + a 8 = a 5 + a 7)
    (hb188 : a 5 + a 8 = a 6 + a 7)
    (hb189 : a 0 + a 6 = a 2 + a 4)
    (hb190 : a 0 + a 4 = a 2 + a 3)
    (hb191 : a 1 + a 8 ≠ a 4 + a 5)
    (hb192 : a 1 + a 8 ≠ a 4 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 6), (1, 8), (2, 6), (2,
    8), (3, 6), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 5), (1, 3)), ((0, 6), (1, 3)), ((0, 6), (4, 5)), ((1, 6), (4,
    5)), ((1, 8), (2, 6)), ((1, 8), (3, 6)), ((1, 8), (4, 5)), ((1, 8), (4, 6)), ((1, 8),
    (4, 7)), ((2, 6), (4, 5)), ((2, 8), (3, 6)), ((2, 8), (4, 5)), ((2, 8), (4, 6)), ((2,
    8), (4, 7)), ((3, 6), (4, 5)), ((3, 8), (4, 5)), ((3, 8), (4, 6)), ((3, 8), (4, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · change a 0 + a 5 ≠ a 1 + a 3
    clear hzero hstep2 hstep6 h1 h2 h3 h4 hb191 hb192
    omega
  · change a 0 + a 6 ≠ a 1 + a 3
    clear * - a hstep0 hstep1 hb189 hb190
    omega
  · change a 0 + a 6 ≠ a 4 + a 5
    clear hzero hstep6 h1 h2 h3 h4 hb191 hb192
    omega
  · change a 1 + a 6 ≠ a 4 + a 5
    clear hzero hstep6 h1 h2 h3 h4 hb191 hb192
    omega
  · change a 1 + a 8 ≠ a 2 + a 6
    clear * - a hzero hstep6 h3 hb188 hb189
    omega
  · change a 1 + a 8 ≠ a 3 + a 6
    clear * - a hzero h1 h3 h4 hb188 hb189
    omega
  · exact hb191
  · exact hb192
  · change a 1 + a 8 ≠ a 4 + a 7
    clear hzero hstep6 h1 h2 h3 h4 hb191 hb192
    omega
  · change a 2 + a 6 ≠ a 4 + a 5
    clear hzero hstep6 h1 h2 h3 h4 hb191 hb192
    omega
  · change a 2 + a 8 ≠ a 3 + a 6
    clear * - a hstep6 h1 h3 hb187
    omega
  · change a 2 + a 8 ≠ a 4 + a 5
    clear * - a h1 h4 hb187 hb189 hb190
    omega
  · change a 2 + a 8 ≠ a 4 + a 6
    clear * - a hzero h3 hb189 hb191
    omega
  · change a 2 + a 8 ≠ a 4 + a 7
    clear hzero hstep6 h1 h2 h3 h4 hb191 hb192
    omega
  · change a 3 + a 6 ≠ a 4 + a 5
    clear hzero hstep2 hstep6 h1 h2 h3 h4 hb191 hb192
    omega
  · change a 3 + a 8 ≠ a 4 + a 5
    clear * - a hstep6 hb187 hb189 hb190
    omega
  · change a 3 + a 8 ≠ a 4 + a 6
    clear * - a h3 h4 hb188 hb189 hb190
    omega
  · change a 3 + a 8 ≠ a 4 + a 7
    clear hzero hstep2 hstep6 h1 h2 h3 h4 hb191 hb192
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase200 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (h1 : a 1 + a 2 = a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 = a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (hb187 : a 4 + a 8 = a 5 + a 7)
    (hb188 : a 5 + a 8 = a 6 + a 7)
    (hb189 : a 0 + a 6 = a 2 + a 4)
    (hb190 : a 0 + a 4 ≠ a 2 + a 3)
    (hb193 : a 0 + a 8 = a 3 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (1, 3), (1, 6), (1,
    8), (2, 3), (2, 8), (3, 8), (4, 7), (4, 8), (5, 6), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 4), (2, 3)), ((0, 5), (1, 3)), ((0, 5), (2, 3)), ((0, 6), (1,
    3)), ((0, 6), (2, 3)), ((0, 7), (1, 3)), ((0, 7), (1, 6)), ((0, 7), (2, 3)), ((0, 7),
    (5, 6)), ((0, 8), (1, 3)), ((0, 8), (1, 6)), ((0, 8), (2, 3)), ((0, 8), (4, 7)), ((0,
    8), (5, 6)), ((1, 6), (2, 3)), ((1, 8), (2, 3)), ((1, 8), (4, 7)), ((1, 8), (5, 6)),
    ((2, 8), (4, 7)), ((2, 8), (5, 6)), ((3, 8), (4, 7)), ((3, 8), (5, 6)), ((4, 7), (5,
    6)), ((4, 8), (5, 6))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · exact hb190
  · change a 0 + a 5 ≠ a 1 + a 3
    clear * - a hzero hstep3 h3
    omega
  · change a 0 + a 5 ≠ a 2 + a 3
    clear * - a h2 h3 hb187 hb188 hb189
    omega
  · change a 0 + a 6 ≠ a 1 + a 3
    clear * - a hstep1 hstep3 hb189
    omega
  · change a 0 + a 6 ≠ a 2 + a 3
    clear * - a hstep3 hb189
    omega
  · change a 0 + a 7 ≠ a 1 + a 3
    clear hzero h1 h2 h3 h4 hb190
    omega
  · change a 0 + a 7 ≠ a 1 + a 6
    clear * - a hzero h4
    omega
  · change a 0 + a 7 ≠ a 2 + a 3
    clear hzero h1 h2 h3 h4 hb190
    omega
  · change a 0 + a 7 ≠ a 5 + a 6
    clear hzero hstep2 h1 h2 h3 h4 hb187 hb190
    omega
  · change a 0 + a 8 ≠ a 1 + a 3
    clear hzero h1 h2 h3 h4 hb187 hb188 hb190
    omega
  · change a 0 + a 8 ≠ a 1 + a 6
    clear * - a hstep1 hstep2 hb193
    omega
  · change a 0 + a 8 ≠ a 2 + a 3
    clear hzero h1 h2 h3 h4 hb187 hb188 hb190
    omega
  · change a 0 + a 8 ≠ a 4 + a 7
    clear hzero h1 h2 h3 h4 hb190 hb193
    omega
  · change a 0 + a 8 ≠ a 5 + a 6
    clear hzero hstep2 h1 h2 h3 h4 hb190
    omega
  · change a 1 + a 6 ≠ a 2 + a 3
    clear * - a hstep0 hstep3 hb189
    omega
  · change a 1 + a 8 ≠ a 2 + a 3
    clear hzero h1 h2 h3 h4 hb187 hb188 hb190
    omega
  · change a 1 + a 8 ≠ a 4 + a 7
    clear hstep0 h2 h3 h4 hb190 hb193
    omega
  · change a 1 + a 8 ≠ a 5 + a 6
    clear * - a hzero hstep3 h3 hb193
    omega
  · change a 2 + a 8 ≠ a 4 + a 7
    clear * - a hstep3 h1 h3 hb187
    omega
  · change a 2 + a 8 ≠ a 5 + a 6
    clear * - a h2 h3 hb187 hb188 hb189 hb193
    omega
  · change a 3 + a 8 ≠ a 4 + a 7
    clear * - a h2 h3 hb187
    omega
  · change a 3 + a 8 ≠ a 5 + a 6
    clear * - a h1 h3 hb190 hb193
    omega
  · change a 4 + a 7 ≠ a 5 + a 6
    clear * - a hstep2 hb188 hb189 hb193
    omega
  · change a 4 + a 8 ≠ a 5 + a 6
    clear hzero hstep3 h1 h2 h3 h4 hb190
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase201 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 = a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 = a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (hb187 : a 4 + a 8 = a 5 + a 7)
    (hb188 : a 5 + a 8 = a 6 + a 7)
    (hb189 : a 0 + a 6 = a 2 + a 4)
    (hb190 : a 0 + a 4 ≠ a 2 + a 3)
    (hb193 : a 0 + a 8 ≠ a 3 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (1, 3), (1, 6), (1,
    8), (2, 3), (2, 6), (2, 8), (3, 8), (4, 7), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 4), (2, 3)), ((0, 5), (1, 3)), ((0, 5), (2, 3)), ((0, 6), (1,
    3)), ((0, 6), (2, 3)), ((0, 7), (1, 3)), ((0, 7), (1, 6)), ((0, 7), (2, 3)), ((0, 7),
    (2, 6)), ((0, 8), (1, 3)), ((0, 8), (1, 6)), ((0, 8), (2, 3)), ((0, 8), (2, 6)), ((0,
    8), (4, 7)), ((1, 6), (2, 3)), ((1, 8), (2, 3)), ((1, 8), (2, 6)), ((1, 8), (4, 7)),
    ((2, 8), (4, 7)), ((3, 8), (4, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · exact hb190
  · change a 0 + a 5 ≠ a 1 + a 3
    clear * - a hzero hstep3 h3
    omega
  · change a 0 + a 5 ≠ a 2 + a 3
    clear * - a h2 h3 hb187 hb188 hb189
    omega
  · change a 0 + a 6 ≠ a 1 + a 3
    clear * - a hstep1 hstep3 hb189
    omega
  · change a 0 + a 6 ≠ a 2 + a 3
    clear * - a hstep3 hb189
    omega
  · change a 0 + a 7 ≠ a 1 + a 3
    clear * - a hstep1 hstep3 hstep6 hb189
    omega
  · change a 0 + a 7 ≠ a 1 + a 6
    clear * - a hzero h4
    omega
  · change a 0 + a 7 ≠ a 2 + a 3
    clear * - a hstep3 hstep6 hb189
    omega
  · change a 0 + a 7 ≠ a 2 + a 6
    clear * - a h1 h3 hb187 hb193
    omega
  · change a 0 + a 8 ≠ a 1 + a 3
    clear hzero hstep2 h1 h2 h3 h4 hb190 hb193
    omega
  · change a 0 + a 8 ≠ a 1 + a 6
    clear * - a hzero hstep6 h3 hb187
    omega
  · change a 0 + a 8 ≠ a 2 + a 3
    clear hzero hstep2 h1 h2 h3 h4 hb190 hb193
    omega
  · change a 0 + a 8 ≠ a 2 + a 6
    clear * - a h3 h4 hb188 hb189
    omega
  · change a 0 + a 8 ≠ a 4 + a 7
    clear hzero hstep6 h1 h2 h3 h4 hb190 hb193
    omega
  · change a 1 + a 6 ≠ a 2 + a 3
    clear * - a hstep0 hstep3 hb189
    omega
  · change a 1 + a 8 ≠ a 2 + a 3
    clear hzero hstep2 h1 h2 h3 h4 hb190 hb193
    omega
  · change a 1 + a 8 ≠ a 2 + a 6
    clear * - a hzero hstep6 h3 hb188 hb189
    omega
  · change a 1 + a 8 ≠ a 4 + a 7
    clear hstep0 hstep6 h2 h3 h4 hb190 hb193
    omega
  · change a 2 + a 8 ≠ a 4 + a 7
    clear * - a hstep3 h1 h3 hb187
    omega
  · change a 3 + a 8 ≠ a 4 + a 7
    clear * - a h2 h3 hb187
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase202 (a : ℕ → ℕ) (A : Finset ℕ) (hcommon : ∀ d : ℕ, (∀ i : Fin 9, d ∣ a i.val) → d ∣ (1 : ℕ))
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep0 : a 0 < a 1)
    (h1 : a 1 + a 2 = a 3)
    (h3 : a 1 + a 4 = a 5)
    (hb187 : a 4 + a 8 = a 5 + a 7)
    (hb188 : a 5 + a 8 = a 6 + a 7)
    (hb194 : a 1 + a 6 = a 2 + a 4)
    (hb195 : a 1 + a 8 = a 3 + a 6)
    (hb196 : a 2 + a 7 = a 4 + a 5) :
    20 ≤ (restrictedSumset A).card := by
  exfalso
  apply oma_freiman_size9_complement_impossible_scale (d := a 1 - a 0) hcommon hbig
  · intro i
    fin_cases i
    · refine ⟨0, ?_⟩
      change a 0 = (a 1 - a 0) * 0
      clear * - a hzero hstep0
      omega
    · refine ⟨1, ?_⟩
      change a 1 = (a 1 - a 0) * 1
      clear * - a hzero hstep0
      omega
    · refine ⟨3, ?_⟩
      change a 2 = (a 1 - a 0) * 3
      clear hbig h1 hb195 hb196
      omega
    · refine ⟨4, ?_⟩
      change a 3 = (a 1 - a 0) * 4
      clear hbig hb195 hb196
      omega
    · refine ⟨6, ?_⟩
      change a 4 = (a 1 - a 0) * 6
      clear hbig
      omega
    · refine ⟨7, ?_⟩
      change a 5 = (a 1 - a 0) * 7
      clear hbig
      omega
    · refine ⟨8, ?_⟩
      change a 6 = (a 1 - a 0) * 8
      clear hbig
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
private theorem freimanSizeNineCase203 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep0 : a 0 < a 1)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (h1 : a 1 + a 2 = a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 = a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (hb187 : a 4 + a 8 = a 5 + a 7)
    (hb188 : a 5 + a 8 = a 6 + a 7)
    (hb194 : a 1 + a 6 = a 2 + a 4)
    (hb195 : a 1 + a 8 = a 3 + a 6)
    (hb196 : a 2 + a 7 ≠ a 4 + a 5) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (1, 3), (1, 6), (1,
    8), (2, 7), (2, 8), (3, 8), (4, 7), (4, 8), (5, 6), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 5), (1, 3)), ((0, 6), (1, 3)), ((0, 7), (1, 3)), ((0, 7), (1,
    6)), ((0, 7), (5, 6)), ((0, 8), (1, 3)), ((0, 8), (1, 6)), ((0, 8), (2, 7)), ((0, 8),
    (4, 7)), ((0, 8), (5, 6)), ((1, 8), (2, 7)), ((1, 8), (4, 7)), ((1, 8), (5, 6)), ((2,
    7), (5, 6)), ((2, 8), (4, 7)), ((2, 8), (5, 6)), ((3, 8), (4, 7)), ((3, 8), (5, 6)),
    ((4, 7), (5, 6)), ((4, 8), (5, 6))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · change a 0 + a 5 ≠ a 1 + a 3
    clear * - a hzero hstep3 h3
    omega
  · change a 0 + a 6 ≠ a 1 + a 3
    clear hstep0 hstep1 hstep2 hstep4 h2 h4 hb196
    omega
  · change a 0 + a 7 ≠ a 1 + a 3
    clear hbig hstep0 hstep2 hstep4 h2 h3 h4 hb196
    omega
  · change a 0 + a 7 ≠ a 1 + a 6
    clear * - a hzero h4
    omega
  · change a 0 + a 7 ≠ a 5 + a 6
    clear * - a hstep0 hstep1 hstep3 hb188 hb194 hb195
    omega
  · change a 0 + a 8 ≠ a 1 + a 3
    clear * - a hzero hstep1 hstep3 h1 hb194 hb195
    omega
  · change a 0 + a 8 ≠ a 1 + a 6
    clear * - a hzero hstep4 h1 hb187 hb188 hb194 hb195
    omega
  · change a 0 + a 8 ≠ a 2 + a 7
    clear * - a hstep0 hstep1 hb187 hb188 hb194
    omega
  · change a 0 + a 8 ≠ a 4 + a 7
    clear hzero hbig hstep4 h1 h2 h3 h4 hb195 hb196
    omega
  · change a 0 + a 8 ≠ a 5 + a 6
    clear hzero hbig hstep2 hstep4 h1 h2 h3 h4 hb196
    omega
  · change a 1 + a 8 ≠ a 2 + a 7
    clear * - a hstep1 hb187 hb188 hb194
    omega
  · change a 1 + a 8 ≠ a 4 + a 7
    clear * - a hstep1 hstep2 hstep3 hb187 hb188 hb194
    omega
  · change a 1 + a 8 ≠ a 5 + a 6
    clear * - a hstep1 hstep3 hb187 hb188 hb194 hb195
    omega
  · change a 2 + a 7 ≠ a 5 + a 6
    clear * - a hstep3 hb188 hb194 hb195
    omega
  · change a 2 + a 8 ≠ a 4 + a 7
    clear * - a hstep3 h1 h3 hb187
    omega
  · change a 2 + a 8 ≠ a 5 + a 6
    clear * - a h2 h3 hb187 hb188 hb194 hb195
    omega
  · change a 3 + a 8 ≠ a 4 + a 7
    clear * - a h2 h3 hb187
    omega
  · change a 3 + a 8 ≠ a 5 + a 6
    clear * - a h1 h3 hb188 hb196
    omega
  · change a 4 + a 7 ≠ a 5 + a 6
    clear * - a hstep2 hb188 hb194 hb195
    omega
  · change a 4 + a 8 ≠ a 5 + a 6
    clear * - a hstep1 hstep2 hb187 hb188 hb194 hb195
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase204 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 = a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 = a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (hb187 : a 4 + a 8 = a 5 + a 7)
    (hb188 : a 5 + a 8 = a 6 + a 7)
    (hb194 : a 1 + a 6 = a 2 + a 4)
    (hb195 : a 1 + a 8 ≠ a 3 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 6), (1, 8), (2, 5), (2,
    6), (2, 7), (2, 8), (3, 6), (3, 8), (4, 7), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 5), (1, 3)), ((0, 6), (1, 3)), ((0, 6), (2, 5)), ((1, 6), (2,
    5)), ((1, 8), (2, 5)), ((1, 8), (2, 6)), ((1, 8), (2, 7)), ((1, 8), (3, 6)), ((1, 8),
    (4, 7)), ((2, 7), (3, 6)), ((2, 8), (3, 6)), ((2, 8), (4, 7)), ((3, 8), (4, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · change a 0 + a 5 ≠ a 1 + a 3
    clear * - a hzero hstep3 h3
    omega
  · change a 0 + a 6 ≠ a 1 + a 3
    clear * - a hzero hstep3 hstep4 h3 hb187 hb188
    omega
  · change a 0 + a 6 ≠ a 2 + a 5
    clear * - a hstep0 hstep1 hb187 hb188 hb194
    omega
  · change a 1 + a 6 ≠ a 2 + a 5
    clear * - a hstep1 hb187 hb188 hb194
    omega
  · change a 1 + a 8 ≠ a 2 + a 5
    clear * - a hstep6 hb187 hb194
    omega
  · change a 1 + a 8 ≠ a 2 + a 6
    clear * - a h3 h4 hb188 hb194
    omega
  · change a 1 + a 8 ≠ a 2 + a 7
    clear * - a hstep1 hb187 hb188 hb194
    omega
  · exact hb195
  · change a 1 + a 8 ≠ a 4 + a 7
    clear hzero hstep0 hstep4 hstep6 h1 h2 h3 h4 hb195
    omega
  · change a 2 + a 7 ≠ a 3 + a 6
    clear * - a h1 h4
    omega
  · change a 2 + a 8 ≠ a 3 + a 6
    clear * - a hstep6 h1 h3 hb187
    omega
  · change a 2 + a 8 ≠ a 4 + a 7
    clear * - a hstep3 h1 h3 hb187
    omega
  · change a 3 + a 8 ≠ a 4 + a 7
    clear * - a h2 h3 hb187
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase205 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 = a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 = a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (hb187 : a 4 + a 8 = a 5 + a 7)
    (hb188 : a 5 + a 8 = a 6 + a 7)
    (hb189 : a 0 + a 6 ≠ a 2 + a 4)
    (hb194 : a 1 + a 6 ≠ a 2 + a 4) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 6), (2, 4), (2, 5), (2,
    6), (3, 6), (4, 5), (4, 6), (4, 7), (4, 8), (5, 6), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 5), (1, 3)), ((0, 5), (2, 4)), ((0, 6), (1, 3)), ((0, 6), (2,
    4)), ((0, 6), (2, 5)), ((0, 6), (4, 5)), ((1, 6), (2, 4)), ((1, 6), (2, 5)), ((1, 6),
    (4, 5)), ((2, 6), (4, 5)), ((3, 6), (4, 5)), ((4, 7), (5, 6)), ((4, 8), (5, 6))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · change a 0 + a 5 ≠ a 1 + a 3
    clear * - a hzero hstep3 h3
    omega
  · change a 0 + a 5 ≠ a 2 + a 4
    clear * - a hzero hstep1 h3
    omega
  · change a 0 + a 6 ≠ a 1 + a 3
    clear * - a hzero hstep3 hstep4 h3 hb187 hb188
    omega
  · exact hb189
  · change a 0 + a 6 ≠ a 2 + a 5
    clear * - a hzero hstep1 h3 hb187 hb188
    omega
  · change a 0 + a 6 ≠ a 4 + a 5
    clear hstep4 hstep6 h1 h2 h4 hb189 hb194
    omega
  · exact hb194
  · change a 1 + a 6 ≠ a 2 + a 5
    clear * - a hzero h3 hb189
    omega
  · change a 1 + a 6 ≠ a 4 + a 5
    clear * - a hstep1 hstep3 h1 h3 hb187 hb188
    omega
  · change a 2 + a 6 ≠ a 4 + a 5
    clear * - a hstep3 h1 h3 hb187 hb188
    omega
  · change a 3 + a 6 ≠ a 4 + a 5
    clear * - a h2 h3 hb187 hb188
    omega
  · change a 4 + a 7 ≠ a 5 + a 6
    clear * - a h3 h4
    omega
  · change a 4 + a 8 ≠ a 5 + a 6
    clear * - a hstep6 hb187
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase206 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep5 : a 5 < a 6)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 = a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 = a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (hb187 : a 4 + a 8 = a 5 + a 7)
    (hb188 : a 5 + a 8 ≠ a 6 + a 7) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 5), (1, 6), (2, 6), (2,
    7), (2, 8), (3, 6), (3, 8), (4, 7), (4, 8), (5, 8), (6, 7), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 5), (1, 3)), ((0, 6), (1, 3)), ((0, 6), (1, 5)), ((2, 7), (3,
    6)), ((2, 8), (3, 6)), ((2, 8), (4, 7)), ((2, 8), (6, 7)), ((3, 8), (4, 7)), ((3, 8),
    (6, 7)), ((4, 8), (6, 7)), ((5, 8), (6, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · change a 0 + a 5 ≠ a 1 + a 3
    clear * - a hzero hstep3 h3
    omega
  · change a 0 + a 6 ≠ a 1 + a 3
    clear * - a hzero hstep3 hstep5 h3
    omega
  · change a 0 + a 6 ≠ a 1 + a 5
    clear * - a hzero h3 hb187 hb188
    omega
  · change a 2 + a 7 ≠ a 3 + a 6
    clear * - a h1 h4
    omega
  · change a 2 + a 8 ≠ a 3 + a 6
    clear * - a hstep6 h1 h3 hb187
    omega
  · change a 2 + a 8 ≠ a 4 + a 7
    clear * - a hstep3 h1 h3 hb187
    omega
  · change a 2 + a 8 ≠ a 6 + a 7
    clear hzero hstep6 h1 h2 h3 h4 hb188
    omega
  · change a 3 + a 8 ≠ a 4 + a 7
    clear * - a h2 h3 hb187
    omega
  · change a 3 + a 8 ≠ a 6 + a 7
    clear * - a hstep3 hstep5 hb187
    omega
  · change a 4 + a 8 ≠ a 6 + a 7
    clear * - a hstep5 hb187
    omega
  · exact hb188

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase207 (a : ℕ → ℕ) (A : Finset ℕ) (hcommon : ∀ d : ℕ, (∀ i : Fin 9, d ∣ a i.val) → d ∣ (1 : ℕ))
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep1 : a 1 < a 2)
    (h1 : a 1 + a 2 = a 3)
    (h3 : a 1 + a 4 = a 5)
    (hb197 : a 3 + a 8 = a 4 + a 7)
    (hb198 : a 5 + a 8 = a 6 + a 7)
    (hb199 : a 2 + a 8 = a 3 + a 6)
    (hb200 : a 3 + a 7 = a 4 + a 6)
    (hb201 : a 0 + a 8 = a 2 + a 5) :
    20 ≤ (restrictedSumset A).card := by
  exfalso
  apply oma_freiman_size9_complement_impossible_scale (d := a 2 - a 1) hcommon hbig
  · intro i
    fin_cases i
    · refine ⟨0, ?_⟩
      change a 0 = (a 2 - a 1) * 0
      clear * - a hzero hstep1
      omega
    · refine ⟨2, ?_⟩
      change a 1 = (a 2 - a 1) * 2
      clear hbig h3
      omega
    · refine ⟨3, ?_⟩
      change a 2 = (a 2 - a 1) * 3
      clear hbig h3
      omega
    · refine ⟨5, ?_⟩
      change a 3 = (a 2 - a 1) * 5
      clear hbig h3
      omega
    · refine ⟨6, ?_⟩
      change a 4 = (a 2 - a 1) * 6
      clear hbig h3
      omega
    · refine ⟨8, ?_⟩
      change a 5 = (a 2 - a 1) * 8
      clear hbig
      omega
    · refine ⟨9, ?_⟩
      change a 6 = (a 2 - a 1) * 9
      clear hbig
      omega
    · refine ⟨10, ?_⟩
      change a 7 = (a 2 - a 1) * 10
      clear hbig
      omega
    · refine ⟨11, ?_⟩
      change a 8 = (a 2 - a 1) * 11
      clear hbig
      omega
  · change a 8 ≤ 15 * (a 2 - a 1)
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase208 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (h1 : a 1 + a 2 = a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 = a 5)
    (hb187 : a 4 + a 8 ≠ a 5 + a 7)
    (hb197 : a 3 + a 8 = a 4 + a 7)
    (hb198 : a 5 + a 8 = a 6 + a 7)
    (hb199 : a 2 + a 8 = a 3 + a 6)
    (hb200 : a 3 + a 7 = a 4 + a 6)
    (hb201 : a 0 + a 8 ≠ a 2 + a 5) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (1, 3), (2, 5), (2,
    6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (5, 7), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 5), (1, 3)), ((0, 6), (1, 3)), ((0, 6), (2, 5)), ((0, 7), (1,
    3)), ((0, 7), (2, 5)), ((0, 7), (2, 6)), ((0, 8), (1, 3)), ((0, 8), (2, 5)), ((0, 8),
    (2, 6)), ((0, 8), (2, 7)), ((0, 8), (3, 7)), ((0, 8), (5, 7)), ((2, 8), (3, 7)), ((2,
    8), (5, 7)), ((3, 8), (5, 7)), ((4, 8), (5, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · change a 0 + a 5 ≠ a 1 + a 3
    clear * - a hzero hstep4 h1 h3 hb197 hb199 hb200
    omega
  · change a 0 + a 6 ≠ a 1 + a 3
    clear * - a hzero hstep4 h1 hb198 hb199 hb200
    omega
  · change a 0 + a 6 ≠ a 2 + a 5
    clear hstep2 hstep3 hstep4 h2 h3 hb187 hb201
    omega
  · change a 0 + a 7 ≠ a 1 + a 3
    clear hstep1 hstep2 hstep3 h2 h3 hb187 hb201
    omega
  · change a 0 + a 7 ≠ a 2 + a 5
    clear * - a hzero hstep1 h1 hb198 hb199
    omega
  · change a 0 + a 7 ≠ a 2 + a 6
    clear hstep2 hstep3 hstep4 h2 h3 hb187 hb198 hb201
    omega
  · change a 0 + a 8 ≠ a 1 + a 3
    clear hstep1 hstep2 hstep3 h2 h3 hb187 hb197 hb201
    omega
  · exact hb201
  · change a 0 + a 8 ≠ a 2 + a 6
    clear * - a hzero hstep1 h1 hb199
    omega
  · change a 0 + a 8 ≠ a 2 + a 7
    clear hstep2 hstep3 hstep4 h2 h3 hb187 hb198 hb201
    omega
  · change a 0 + a 8 ≠ a 3 + a 7
    clear * - a hstep0 hstep1 hstep3 hb199 hb200
    omega
  · change a 0 + a 8 ≠ a 5 + a 7
    clear * - a hstep0 hstep1 hstep2 hstep4 hb197
    omega
  · change a 2 + a 8 ≠ a 3 + a 7
    clear * - a hstep3 hb199 hb200
    omega
  · change a 2 + a 8 ≠ a 5 + a 7
    clear * - a hstep2 hstep4 hb197
    omega
  · change a 3 + a 8 ≠ a 5 + a 7
    clear * - a hstep4 hb197
    omega
  · exact hb187

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase209 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 = a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 = a 5)
    (hb187 : a 4 + a 8 ≠ a 5 + a 7)
    (hb197 : a 3 + a 8 = a 4 + a 7)
    (hb198 : a 5 + a 8 = a 6 + a 7)
    (hb199 : a 2 + a 8 = a 3 + a 6)
    (hb200 : a 3 + a 7 ≠ a 4 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (1, 3), (2, 5), (2, 6), (2,
    7), (2, 8), (3, 7), (3, 8), (4, 6), (4, 8), (5, 7), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 5), (1, 3)), ((0, 6), (1, 3)), ((0, 6), (2, 5)), ((0, 7), (1,
    3)), ((0, 7), (2, 5)), ((0, 7), (2, 6)), ((0, 7), (4, 6)), ((2, 7), (4, 6)), ((2, 8),
    (3, 7)), ((2, 8), (4, 6)), ((2, 8), (5, 7)), ((3, 7), (4, 6)), ((3, 8), (4, 6)), ((3,
    8), (5, 7)), ((4, 8), (5, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · change a 0 + a 5 ≠ a 1 + a 3
    clear * - a hzero hstep3 h3
    omega
  · change a 0 + a 6 ≠ a 1 + a 3
    clear * - a hzero hstep3 h3 hb197 hb198
    omega
  · change a 0 + a 6 ≠ a 2 + a 5
    clear * - a hzero hstep1 hstep6 h1 hb198 hb199
    omega
  · change a 0 + a 7 ≠ a 1 + a 3
    clear * - a hzero hstep3 hstep4 h1 hb198 hb199
    omega
  · change a 0 + a 7 ≠ a 2 + a 5
    clear * - a hzero hstep1 h1 hb198 hb199
    omega
  · change a 0 + a 7 ≠ a 2 + a 6
    clear * - a hzero hstep1 hstep3 h1 hb197 hb199
    omega
  · change a 0 + a 7 ≠ a 4 + a 6
    clear * - a hstep0 hstep1 hstep3 hb197 hb199
    omega
  · change a 2 + a 7 ≠ a 4 + a 6
    clear * - a hstep3 hb197 hb199
    omega
  · change a 2 + a 8 ≠ a 3 + a 7
    clear * - a hstep6 hb199
    omega
  · change a 2 + a 8 ≠ a 4 + a 6
    clear * - a hstep3 hb199
    omega
  · change a 2 + a 8 ≠ a 5 + a 7
    clear * - a hstep2 hstep4 hb197
    omega
  · exact hb200
  · change a 3 + a 8 ≠ a 4 + a 6
    clear * - a hstep6 hb197
    omega
  · change a 3 + a 8 ≠ a 5 + a 7
    clear * - a hstep4 hb197
    omega
  · exact hb187

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase210 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (h1 : a 1 + a 2 = a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 = a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (hb187 : a 4 + a 8 ≠ a 5 + a 7)
    (hb197 : a 3 + a 8 = a 4 + a 7)
    (hb198 : a 5 + a 8 = a 6 + a 7)
    (hb199 : a 2 + a 8 ≠ a 3 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 5), (1, 6), (2, 6), (2,
    7), (2, 8), (3, 6), (3, 7), (3, 8), (4, 8), (5, 7), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 5), (1, 3)), ((0, 6), (1, 3)), ((0, 6), (1, 5)), ((2, 7), (3,
    6)), ((2, 8), (3, 6)), ((2, 8), (3, 7)), ((2, 8), (5, 7)), ((3, 8), (5, 7)), ((4, 8),
    (5, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · change a 0 + a 5 ≠ a 1 + a 3
    clear * - a hzero hstep3 h3
    omega
  · change a 0 + a 6 ≠ a 1 + a 3
    clear * - a hzero hstep3 h3 hb197 hb198
    omega
  · change a 0 + a 6 ≠ a 1 + a 5
    clear * - a hzero h2 hb197 hb198
    omega
  · change a 2 + a 7 ≠ a 3 + a 6
    clear * - a h1 h4
    omega
  · exact hb199
  · change a 2 + a 8 ≠ a 3 + a 7
    clear * - a h1 h2 hb197
    omega
  · change a 2 + a 8 ≠ a 5 + a 7
    clear * - a hstep2 hstep4 hb197
    omega
  · change a 3 + a 8 ≠ a 5 + a 7
    clear * - a hstep4 hb197
    omega
  · exact hb187

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase211 (a : ℕ → ℕ) (A : Finset ℕ) (hcommon : ∀ d : ℕ, (∀ i : Fin 9, d ∣ a i.val) → d ∣ (1 : ℕ))
    (hzero : a 0 = 0)
    (hbig : 16 ≤ a 8)
    (hstep0 : a 0 < a 1)
    (h1 : a 1 + a 2 = a 3)
    (h3 : a 1 + a 4 = a 5)
    (hb197 : a 3 + a 8 = a 4 + a 7)
    (hb202 : a 4 + a 8 = a 6 + a 7)
    (hb203 : a 1 + a 5 = a 2 + a 4)
    (hb204 : a 0 + a 4 = a 2 + a 3)
    (hb205 : a 1 + a 8 = a 4 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  exfalso
  apply oma_freiman_size9_complement_impossible_scale (d := a 1 - a 0) hcommon hbig
  · intro i
    fin_cases i
    · refine ⟨0, ?_⟩
      change a 0 = (a 1 - a 0) * 0
      clear * - a hzero hstep0
      omega
    · refine ⟨1, ?_⟩
      change a 1 = (a 1 - a 0) * 1
      clear * - a hzero hstep0
      omega
    · refine ⟨2, ?_⟩
      change a 2 = (a 1 - a 0) * 2
      clear * - a hzero hstep0 h3 hb203
      omega
    · refine ⟨3, ?_⟩
      change a 3 = (a 1 - a 0) * 3
      clear hbig hb197 hb202 hb204 hb205
      omega
    · refine ⟨5, ?_⟩
      change a 4 = (a 1 - a 0) * 5
      clear hbig hb197 hb202 hb205
      omega
    · refine ⟨6, ?_⟩
      change a 5 = (a 1 - a 0) * 6
      clear hbig hb197 hb202 hb205
      omega
    · refine ⟨7, ?_⟩
      change a 6 = (a 1 - a 0) * 7
      clear hbig hb205
      omega
    · refine ⟨9, ?_⟩
      change a 7 = (a 1 - a 0) * 9
      clear hbig hb197
      omega
    · refine ⟨11, ?_⟩
      change a 8 = (a 1 - a 0) * 11
      clear hbig
      omega
  · change a 8 ≤ 15 * (a 1 - a 0)
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase212 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep4 : a 4 < a 5)
    (hstep5 : a 5 < a 6)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 = a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 = a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (hb187 : a 4 + a 8 ≠ a 5 + a 7)
    (hb197 : a 3 + a 8 = a 4 + a 7)
    (hb202 : a 4 + a 8 = a 6 + a 7)
    (hb203 : a 1 + a 5 = a 2 + a 4)
    (hb204 : a 0 + a 4 = a 2 + a 3)
    (hb205 : a 1 + a 8 ≠ a 4 + a 6) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 6), (1, 8), (2, 6), (2,
    8), (3, 6), (3, 8), (4, 5), (4, 6), (4, 8), (5, 7), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 5), (1, 3)), ((0, 6), (1, 3)), ((0, 6), (4, 5)), ((1, 6), (4,
    5)), ((1, 8), (2, 6)), ((1, 8), (3, 6)), ((1, 8), (4, 5)), ((1, 8), (4, 6)), ((1, 8),
    (5, 7)), ((2, 6), (4, 5)), ((2, 8), (3, 6)), ((2, 8), (4, 5)), ((2, 8), (4, 6)), ((2,
    8), (5, 7)), ((3, 6), (4, 5)), ((3, 8), (4, 5)), ((3, 8), (4, 6)), ((3, 8), (5, 7)),
    ((4, 8), (5, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · change a 0 + a 5 ≠ a 1 + a 3
    clear * - a hstep1 hstep4 hb204
    omega
  · change a 0 + a 6 ≠ a 1 + a 3
    clear * - a hstep0 hstep1 hb197 hb202 hb204
    omega
  · change a 0 + a 6 ≠ a 4 + a 5
    clear * - a hstep0 hstep1 hstep2 hb197 hb202 hb203
    omega
  · change a 1 + a 6 ≠ a 4 + a 5
    clear * - a hstep1 hstep2 hb197 hb202 hb203
    omega
  · change a 1 + a 8 ≠ a 2 + a 6
    clear * - a hstep0 hstep6 hb197 hb204
    omega
  · change a 1 + a 8 ≠ a 3 + a 6
    clear * - a hzero hstep6 h1 hb197 hb204
    omega
  · change a 1 + a 8 ≠ a 4 + a 5
    clear * - a hzero h1 h3 h4 hb197 hb202 hb204
    omega
  · exact hb205
  · change a 1 + a 8 ≠ a 5 + a 7
    clear * - a hstep1 hstep2 hstep4 hb197
    omega
  · change a 2 + a 6 ≠ a 4 + a 5
    clear * - a hstep1 hstep2 hb197 hb202 hb203
    omega
  · change a 2 + a 8 ≠ a 3 + a 6
    clear * - a hzero hstep1 hstep6 h1 hb197 hb204
    omega
  · change a 2 + a 8 ≠ a 4 + a 5
    clear * - a hzero hstep6 h1 hb197 hb202 hb203 hb204
    omega
  · change a 2 + a 8 ≠ a 4 + a 6
    clear * - a h1 h4 hb197
    omega
  · change a 2 + a 8 ≠ a 5 + a 7
    clear * - a hstep2 hstep4 hb197
    omega
  · change a 3 + a 6 ≠ a 4 + a 5
    clear * - a hstep1 hb197 hb202 hb203
    omega
  · change a 3 + a 8 ≠ a 4 + a 5
    clear * - a hstep5 hstep6 hb197
    omega
  · change a 3 + a 8 ≠ a 4 + a 6
    clear * - a hstep6 hb197
    omega
  · change a 3 + a 8 ≠ a 5 + a 7
    clear * - a hstep4 hb197
    omega
  · exact hb187

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase213 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (hstep5 : a 5 < a 6)
    (h1 : a 1 + a 2 = a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 = a 5)
    (hb187 : a 4 + a 8 ≠ a 5 + a 7)
    (hb197 : a 3 + a 8 = a 4 + a 7)
    (hb202 : a 4 + a 8 = a 6 + a 7)
    (hb203 : a 1 + a 5 = a 2 + a 4)
    (hb204 : a 0 + a 4 ≠ a 2 + a 3) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 5), (1, 6), (2, 3), (2,
    6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (5, 7), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 4), (2, 3)), ((0, 5), (1, 3)), ((0, 5), (2, 3)), ((0, 6), (1,
    3)), ((0, 6), (1, 5)), ((0, 6), (2, 3)), ((1, 5), (2, 3)), ((1, 6), (2, 3)), ((2, 8),
    (3, 7)), ((2, 8), (5, 7)), ((3, 8), (5, 7)), ((4, 8), (5, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · exact hb204
  · change a 0 + a 5 ≠ a 1 + a 3
    clear * - a hzero hstep3 h3
    omega
  · change a 0 + a 5 ≠ a 2 + a 3
    clear * - a hzero hstep5 h3 hb197 hb202 hb203
    omega
  · change a 0 + a 6 ≠ a 1 + a 3
    clear * - a hzero hstep0 hstep5 h3 hb197 hb202
    omega
  · change a 0 + a 6 ≠ a 1 + a 5
    clear * - a hb197 hb202 hb203 hb204
    omega
  · change a 0 + a 6 ≠ a 2 + a 3
    clear * - a hzero hstep5 h3 hb197 hb202 hb203
    omega
  · change a 1 + a 5 ≠ a 2 + a 3
    clear * - a hstep3 hb203
    omega
  · change a 1 + a 6 ≠ a 2 + a 3
    clear * - a hstep1 hstep5 hb197 hb202 hb203
    omega
  · change a 2 + a 8 ≠ a 3 + a 7
    clear * - a hstep5 h1 h3 hb202
    omega
  · change a 2 + a 8 ≠ a 5 + a 7
    clear * - a hstep2 hstep4 hb197
    omega
  · change a 3 + a 8 ≠ a 5 + a 7
    clear * - a hstep4 hb197
    omega
  · exact hb187

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase214 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (hstep5 : a 5 < a 6)
    (hstep6 : a 6 < a 7)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 = a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (hb187 : a 4 + a 8 ≠ a 5 + a 7)
    (hb197 : a 3 + a 8 = a 4 + a 7)
    (hb202 : a 4 + a 8 = a 6 + a 7)
    (hb203 : a 1 + a 5 ≠ a 2 + a 4) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 3), (1, 5), (2, 4), (2, 5), (2, 6), (3,
    6), (3, 8), (4, 5), (4, 6), (4, 8), (5, 6), (5, 7), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 5), (1, 3)), ((0, 5), (2, 4)), ((1, 5), (2, 4)), ((2, 6), (4,
    5)), ((3, 6), (4, 5)), ((3, 8), (4, 5)), ((3, 8), (4, 6)), ((3, 8), (5, 6)), ((3, 8),
    (5, 7)), ((4, 8), (5, 6)), ((4, 8), (5, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · change a 0 + a 5 ≠ a 1 + a 3
    clear * - a hzero hstep3 h3
    omega
  · change a 0 + a 5 ≠ a 2 + a 4
    clear * - a hzero hstep1 h3
    omega
  · exact hb203
  · change a 2 + a 6 ≠ a 4 + a 5
    clear * - a hstep2 hstep4 hb197 hb202
    omega
  · change a 3 + a 6 ≠ a 4 + a 5
    clear * - a hstep4 hb197 hb202
    omega
  · change a 3 + a 8 ≠ a 4 + a 5
    clear * - a hstep5 hstep6 hb197
    omega
  · change a 3 + a 8 ≠ a 4 + a 6
    clear * - a hstep6 hb197
    omega
  · change a 3 + a 8 ≠ a 5 + a 6
    clear * - a h3 h4 hb197
    omega
  · change a 3 + a 8 ≠ a 5 + a 7
    clear * - a hstep4 hb197
    omega
  · change a 4 + a 8 ≠ a 5 + a 6
    clear * - a hstep5 hstep6 hb202
    omega
  · exact hb187

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase215 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (hstep5 : a 5 < a 6)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 = a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 = a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (hb187 : a 4 + a 8 ≠ a 5 + a 7)
    (hb197 : a 3 + a 8 = a 4 + a 7)
    (hb198 : a 5 + a 8 ≠ a 6 + a 7)
    (hb202 : a 4 + a 8 ≠ a 6 + a 7) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (1, 3), (1, 6), (1, 7), (2,
    7), (2, 8), (3, 7), (3, 8), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 5), (1, 3)), ((0, 6), (1, 3)), ((0, 7), (1, 3)), ((0, 7), (1,
    6)), ((2, 8), (3, 7)), ((2, 8), (5, 7)), ((2, 8), (6, 7)), ((3, 8), (5, 7)), ((3, 8),
    (6, 7)), ((4, 8), (5, 7)), ((4, 8), (6, 7)), ((5, 8), (6, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · change a 0 + a 5 ≠ a 1 + a 3
    clear * - a hzero hstep3 h3
    omega
  · change a 0 + a 6 ≠ a 1 + a 3
    clear * - a hzero hstep3 hstep5 h3
    omega
  · change a 0 + a 7 ≠ a 1 + a 3
    clear * - a hzero hstep3 hstep5 hstep6 h3
    omega
  · change a 0 + a 7 ≠ a 1 + a 6
    clear * - a hzero h4
    omega
  · change a 2 + a 8 ≠ a 3 + a 7
    clear * - a h1 h2 hb197
    omega
  · change a 2 + a 8 ≠ a 5 + a 7
    clear * - a hstep2 hstep4 hb197
    omega
  · change a 2 + a 8 ≠ a 6 + a 7
    clear * - a hstep2 hstep4 hstep5 hb197
    omega
  · change a 3 + a 8 ≠ a 5 + a 7
    clear * - a hstep4 hb197
    omega
  · change a 3 + a 8 ≠ a 6 + a 7
    clear * - a hstep4 hstep5 hb197
    omega
  · exact hb187
  · exact hb202
  · exact hb198

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase216 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep4 : a 4 < a 5)
    (hstep5 : a 5 < a 6)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 = a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 = a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (hb206 : a 3 + a 8 = a 5 + a 7)
    (hb207 : a 1 + a 5 = a 2 + a 4)
    (hb208 : a 0 + a 4 = a 2 + a 3)
    (hb209 : a 1 + a 6 = a 2 + a 5) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 6), (1, 8), (2, 6), (2,
    8), (3, 6), (3, 8), (4, 5), (4, 6), (4, 8), (5, 8), (6, 7), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 5), (1, 3)), ((0, 6), (1, 3)), ((0, 6), (4, 5)), ((1, 6), (4,
    5)), ((1, 8), (2, 6)), ((1, 8), (3, 6)), ((1, 8), (4, 5)), ((1, 8), (4, 6)), ((1, 8),
    (6, 7)), ((2, 6), (4, 5)), ((2, 8), (3, 6)), ((2, 8), (4, 5)), ((2, 8), (4, 6)), ((2,
    8), (6, 7)), ((3, 6), (4, 5)), ((3, 8), (4, 5)), ((3, 8), (4, 6)), ((3, 8), (6, 7)),
    ((4, 8), (6, 7)), ((5, 8), (6, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · change a 0 + a 5 ≠ a 1 + a 3
    clear * - a hstep1 hstep4 hb208
    omega
  · change a 0 + a 6 ≠ a 1 + a 3
    clear * - a hstep1 hstep4 hstep5 hb208
    omega
  · change a 0 + a 6 ≠ a 4 + a 5
    clear * - a hstep0 hstep1 hstep2 hb208 hb209
    omega
  · change a 1 + a 6 ≠ a 4 + a 5
    clear * - a hstep0 hstep1 hstep2 hb208 hb209
    omega
  · change a 1 + a 8 ≠ a 2 + a 6
    clear * - a hstep0 hstep4 hstep6 hb206 hb208
    omega
  · change a 1 + a 8 ≠ a 3 + a 6
    clear * - a hzero hstep4 hstep6 h1 hb206 hb208
    omega
  · change a 1 + a 8 ≠ a 4 + a 5
    clear * - a hstep6 h1 h3 hb206 hb209
    omega
  · change a 1 + a 8 ≠ a 4 + a 6
    clear * - a h1 h4 hb206 hb207
    omega
  · change a 1 + a 8 ≠ a 6 + a 7
    clear * - a hstep1 hstep2 hstep5 hb206
    omega
  · change a 2 + a 6 ≠ a 4 + a 5
    clear * - a hstep0 hstep2 hb208 hb209
    omega
  · change a 2 + a 8 ≠ a 3 + a 6
    clear hstep0 hstep2 hstep5 h2 h3 h4 hb207 hb209
    omega
  · change a 2 + a 8 ≠ a 4 + a 5
    clear * - a hstep1 hstep6 h1 h3 hb206 hb209
    omega
  · change a 2 + a 8 ≠ a 4 + a 6
    clear * - a hstep6 h1 h3 hb206
    omega
  · change a 2 + a 8 ≠ a 6 + a 7
    clear * - a hstep2 hstep5 hb206
    omega
  · change a 3 + a 6 ≠ a 4 + a 5
    clear * - a hstep0 hb208 hb209
    omega
  · change a 3 + a 8 ≠ a 4 + a 5
    clear * - a hstep1 hstep6 hb206 hb207 hb209
    omega
  · change a 3 + a 8 ≠ a 4 + a 6
    clear * - a hstep1 hstep6 hb206 hb207
    omega
  · change a 3 + a 8 ≠ a 6 + a 7
    clear * - a hstep5 hb206
    omega
  · change a 4 + a 8 ≠ a 6 + a 7
    clear * - a hstep0 hb206 hb208 hb209
    omega
  · change a 5 + a 8 ≠ a 6 + a 7
    clear * - a hstep0 hstep4 hb206 hb208 hb209
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase217 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep0 : a 0 < a 1)
    (hstep1 : a 1 < a 2)
    (hstep4 : a 4 < a 5)
    (hstep5 : a 5 < a 6)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 = a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 = a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (hb206 : a 3 + a 8 = a 5 + a 7)
    (hb207 : a 1 + a 5 = a 2 + a 4)
    (hb208 : a 0 + a 4 = a 2 + a 3)
    (hb209 : a 1 + a 6 ≠ a 2 + a 5) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 8), (1, 3), (1, 5), (1, 6), (1, 8), (2,
    5), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 5), (1, 3)), ((0, 8), (1, 3)), ((0, 8), (1, 5)), ((0, 8), (1,
    6)), ((0, 8), (2, 5)), ((0, 8), (2, 6)), ((0, 8), (2, 7)), ((0, 8), (3, 6)), ((1, 6),
    (2, 5)), ((1, 8), (2, 5)), ((1, 8), (2, 6)), ((1, 8), (2, 7)), ((1, 8), (3, 6)), ((2,
    7), (3, 6)), ((2, 8), (3, 6))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · change a 0 + a 5 ≠ a 1 + a 3
    clear * - a hstep1 hstep4 hb208
    omega
  · change a 0 + a 8 ≠ a 1 + a 3
    clear hzero h1 h2 h3 h4 hb207 hb209
    omega
  · change a 0 + a 8 ≠ a 1 + a 5
    clear hzero hstep0 hstep1 h1 h2 h3 h4 hb209
    omega
  · change a 0 + a 8 ≠ a 1 + a 6
    clear * - a hstep1 hstep4 hstep6 hb206 hb208
    omega
  · change a 0 + a 8 ≠ a 2 + a 5
    clear * - a hstep4 hstep5 hstep6 hb206 hb208
    omega
  · change a 0 + a 8 ≠ a 2 + a 6
    clear * - a hstep4 hstep6 hb206 hb208
    omega
  · change a 0 + a 8 ≠ a 2 + a 7
    clear * - a hstep4 hb206 hb208
    omega
  · change a 0 + a 8 ≠ a 3 + a 6
    clear * - a hstep6 h1 h3 hb206 hb208
    omega
  · exact hb209
  · change a 1 + a 8 ≠ a 2 + a 5
    clear hzero hstep1 h1 h2 h3 h4 hb207 hb209
    omega
  · change a 1 + a 8 ≠ a 2 + a 6
    clear * - a hstep0 hstep4 hstep6 hb206 hb208
    omega
  · change a 1 + a 8 ≠ a 2 + a 7
    clear * - a hstep0 hstep4 hb206 hb208
    omega
  · change a 1 + a 8 ≠ a 3 + a 6
    clear * - a hzero hstep4 hstep6 h1 hb206 hb208
    omega
  · change a 2 + a 7 ≠ a 3 + a 6
    clear * - a h1 h4
    omega
  · change a 2 + a 8 ≠ a 3 + a 6
    clear hstep0 hstep5 h2 h3 h4 hb207 hb209
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase218 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep3 : a 3 < a 4)
    (hstep5 : a 5 < a 6)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 = a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 = a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (hb206 : a 3 + a 8 = a 5 + a 7)
    (hb207 : a 1 + a 5 = a 2 + a 4)
    (hb208 : a 0 + a 4 ≠ a 2 + a 3) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 3), (1, 5), (1, 6), (1, 7), (1, 8), (2,
    3), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 4), (2, 3)), ((0, 5), (1, 3)), ((0, 5), (2, 3)), ((1, 5), (2,
    3)), ((1, 6), (2, 3)), ((1, 7), (2, 3)), ((1, 7), (2, 6)), ((1, 8), (2, 3)), ((1, 8),
    (2, 6)), ((1, 8), (2, 7)), ((1, 8), (3, 7)), ((2, 8), (3, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · exact hb208
  · change a 0 + a 5 ≠ a 1 + a 3
    clear * - a hzero hstep3 h3
    omega
  · change a 0 + a 5 ≠ a 2 + a 3
    clear * - a hzero h2 hb207
    omega
  · change a 1 + a 5 ≠ a 2 + a 3
    clear * - a hstep3 hb207
    omega
  · change a 1 + a 6 ≠ a 2 + a 3
    clear * - a hstep3 hstep5 hb207
    omega
  · change a 1 + a 7 ≠ a 2 + a 3
    clear * - a hstep3 hstep5 hstep6 hb207
    omega
  · change a 1 + a 7 ≠ a 2 + a 6
    clear * - a h3 h4 hb207
    omega
  · change a 1 + a 8 ≠ a 2 + a 3
    clear hzero h1 h2 h3 h4 hb208
    omega
  · change a 1 + a 8 ≠ a 2 + a 6
    clear * - a hstep3 hstep6 hb206 hb207
    omega
  · change a 1 + a 8 ≠ a 2 + a 7
    clear * - a hstep3 hb206 hb207
    omega
  · change a 1 + a 8 ≠ a 3 + a 7
    clear * - a h1 h2 hb206 hb207
    omega
  · change a 2 + a 8 ≠ a 3 + a 7
    clear * - a hstep3 h1 h3 hb206
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase219 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (hstep5 : a 5 < a 6)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 = a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 = a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (hb206 : a 3 + a 8 = a 5 + a 7)
    (hb207 : a 1 + a 5 ≠ a 2 + a 4)
    (hb210 : a 3 + a 6 = a 4 + a 5) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 3), (1, 5), (2, 4), (2, 5), (2, 6), (2,
    8), (3, 5), (3, 6), (3, 8), (4, 6), (4, 8), (5, 6), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 5), (1, 3)), ((0, 5), (2, 4)), ((1, 5), (2, 4)), ((2, 6), (3,
    5)), ((2, 8), (3, 5)), ((2, 8), (3, 6)), ((2, 8), (4, 6)), ((2, 8), (5, 6)), ((3, 8),
    (4, 6)), ((3, 8), (5, 6)), ((4, 8), (5, 6))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · change a 0 + a 5 ≠ a 1 + a 3
    clear * - a hzero hstep3 h3
    omega
  · change a 0 + a 5 ≠ a 2 + a 4
    clear * - a hzero hstep1 h3
    omega
  · exact hb207
  · change a 2 + a 6 ≠ a 3 + a 5
    clear * - a h1 h2 hb210
    omega
  · change a 2 + a 8 ≠ a 3 + a 5
    clear hzero hstep1 hstep4 h2 h4 hb207 hb210
    omega
  · change a 2 + a 8 ≠ a 3 + a 6
    clear * - a hstep3 hstep6 h1 h3 hb206
    omega
  · change a 2 + a 8 ≠ a 4 + a 6
    clear * - a hstep6 h1 h3 hb206
    omega
  · change a 2 + a 8 ≠ a 5 + a 6
    clear * - a h1 h4 hb206
    omega
  · change a 3 + a 8 ≠ a 4 + a 6
    clear * - a hstep4 hstep6 hb206
    omega
  · change a 3 + a 8 ≠ a 5 + a 6
    clear * - a hstep6 hb206
    omega
  · change a 4 + a 8 ≠ a 5 + a 6
    clear * - a hstep3 hstep6 hb206
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase220 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (hstep5 : a 5 < a 6)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 = a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 = a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (hb206 : a 3 + a 8 = a 5 + a 7)
    (hb207 : a 1 + a 5 ≠ a 2 + a 4)
    (hb210 : a 3 + a 6 ≠ a 4 + a 5) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 3), (1, 5), (2, 4), (2, 5), (2, 8), (3,
    5), (3, 6), (3, 8), (4, 5), (4, 6), (4, 8), (5, 6), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 5), (1, 3)), ((0, 5), (2, 4)), ((1, 5), (2, 4)), ((2, 8), (3,
    5)), ((2, 8), (3, 6)), ((2, 8), (4, 5)), ((2, 8), (4, 6)), ((2, 8), (5, 6)), ((3, 6),
    (4, 5)), ((3, 8), (4, 5)), ((3, 8), (4, 6)), ((3, 8), (5, 6)), ((4, 8), (5, 6))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · change a 0 + a 5 ≠ a 1 + a 3
    clear * - a hzero hstep3 h3
    omega
  · change a 0 + a 5 ≠ a 2 + a 4
    clear * - a hzero hstep1 h3
    omega
  · exact hb207
  · change a 2 + a 8 ≠ a 3 + a 5
    clear hzero hstep1 hstep4 h2 h4 hb207 hb210
    omega
  · change a 2 + a 8 ≠ a 3 + a 6
    clear * - a hstep3 hstep6 h1 h3 hb206
    omega
  · change a 2 + a 8 ≠ a 4 + a 5
    clear * - a hstep5 hstep6 h1 h3 hb206
    omega
  · change a 2 + a 8 ≠ a 4 + a 6
    clear * - a hstep6 h1 h3 hb206
    omega
  · change a 2 + a 8 ≠ a 5 + a 6
    clear * - a h1 h4 hb206
    omega
  · exact hb210
  · change a 3 + a 8 ≠ a 4 + a 5
    clear * - a hstep4 hstep5 hstep6 hb206
    omega
  · change a 3 + a 8 ≠ a 4 + a 6
    clear * - a hstep4 hstep6 hb206
    omega
  · change a 3 + a 8 ≠ a 5 + a 6
    clear * - a hstep6 hb206
    omega
  · change a 4 + a 8 ≠ a 5 + a 6
    clear * - a hstep3 hstep6 hb206
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase221 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (hstep5 : a 5 < a 6)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 = a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 = a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (hb211 : a 2 + a 8 = a 5 + a 7)
    (hb212 : a 1 + a 5 = a 2 + a 4) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 8), (1, 3), (1, 5), (1, 6), (1, 7), (1,
    8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 5), (1, 3)), ((0, 8), (1, 3)), ((0, 8), (1, 5)), ((0, 8), (1,
    6)), ((0, 8), (1, 7)), ((0, 8), (2, 6)), ((0, 8), (2, 7)), ((0, 8), (3, 7)), ((1, 7),
    (2, 6)), ((1, 8), (2, 6)), ((1, 8), (2, 7)), ((1, 8), (3, 7)), ((2, 8), (3, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · change a 0 + a 5 ≠ a 1 + a 3
    clear * - a hzero hstep3 h3
    omega
  · change a 0 + a 8 ≠ a 1 + a 3
    clear hstep1 hstep2 h2 h3 h4 hb212
    omega
  · change a 0 + a 8 ≠ a 1 + a 5
    clear hstep2 hstep4 h2 h3 h4
    omega
  · change a 0 + a 8 ≠ a 1 + a 6
    clear hstep1 hstep2 hstep5 h2 h3 h4 hb212
    omega
  · change a 0 + a 8 ≠ a 1 + a 7
    clear * - a hzero hstep3 hstep4 h1 hb211
    omega
  · change a 0 + a 8 ≠ a 2 + a 6
    clear hstep1 hstep2 hstep4 hstep5 h2 h3 h4
    omega
  · change a 0 + a 8 ≠ a 2 + a 7
    clear * - a hzero hstep3 h1 hb211 hb212
    omega
  · change a 0 + a 8 ≠ a 3 + a 7
    clear * - a hzero h2 hb211 hb212
    omega
  · change a 1 + a 7 ≠ a 2 + a 6
    clear * - a h3 h4 hb212
    omega
  · change a 1 + a 8 ≠ a 2 + a 6
    clear hzero hstep1 hstep4 hstep5 h1 h2 h3 h4
    omega
  · change a 1 + a 8 ≠ a 2 + a 7
    clear * - a hstep2 hstep3 hb211 hb212
    omega
  · change a 1 + a 8 ≠ a 3 + a 7
    clear * - a hstep3 hb211 hb212
    omega
  · change a 2 + a 8 ≠ a 3 + a 7
    clear * - a hstep3 hstep4 hb211
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase222 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep1 : a 1 < a 2)
    (hstep2 : a 2 < a 3)
    (hstep3 : a 3 < a 4)
    (hstep4 : a 4 < a 5)
    (hstep5 : a 5 < a 6)
    (hstep6 : a 6 < a 7)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 = a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (hb197 : a 3 + a 8 ≠ a 4 + a 7)
    (hb211 : a 2 + a 8 = a 5 + a 7)
    (hb212 : a 1 + a 5 ≠ a 2 + a 4) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 3), (1, 5), (2, 4), (2, 5), (2, 8), (3,
    5), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 6), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 5), (1, 3)), ((0, 5), (2, 4)), ((1, 5), (2, 4)), ((2, 8), (3,
    5)), ((2, 8), (4, 5)), ((2, 8), (4, 6)), ((2, 8), (4, 7)), ((2, 8), (5, 6)), ((3, 8),
    (4, 5)), ((3, 8), (4, 6)), ((3, 8), (4, 7)), ((3, 8), (5, 6)), ((4, 7), (5, 6)), ((4,
    8), (5, 6))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · change a 0 + a 5 ≠ a 1 + a 3
    clear * - a hzero hstep3 h3
    omega
  · change a 0 + a 5 ≠ a 2 + a 4
    clear * - a hzero hstep1 h3
    omega
  · exact hb212
  · change a 2 + a 8 ≠ a 3 + a 5
    clear * - a hstep3 hstep4 hstep5 hstep6 hb211
    omega
  · change a 2 + a 8 ≠ a 4 + a 5
    clear * - a hstep4 hstep5 hstep6 hb211
    omega
  · change a 2 + a 8 ≠ a 4 + a 6
    clear * - a hstep4 hstep6 hb211
    omega
  · change a 2 + a 8 ≠ a 4 + a 7
    clear * - a hstep4 hb211
    omega
  · change a 2 + a 8 ≠ a 5 + a 6
    clear * - a hstep6 hb211
    omega
  · change a 3 + a 8 ≠ a 4 + a 5
    clear * - a hstep2 hstep4 hstep5 hstep6 hb211
    omega
  · change a 3 + a 8 ≠ a 4 + a 6
    clear * - a hstep2 hstep4 hstep6 hb211
    omega
  · exact hb197
  · change a 3 + a 8 ≠ a 5 + a 6
    clear * - a hstep2 hstep6 hb211
    omega
  · change a 4 + a 7 ≠ a 5 + a 6
    clear * - a h3 h4
    omega
  · change a 4 + a 8 ≠ a 5 + a 6
    clear * - a hstep2 hstep3 hstep6 hb211
    omega

set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
private theorem freimanSizeNineCase223 (a : ℕ → ℕ) (A : Finset ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (hm : ∀ i, i < 9 → a i ∈ A)
    (hzero : a 0 = 0)
    (hstep3 : a 3 < a 4)
    (hstep5 : a 5 < a 6)
    (hstep6 : a 6 < a 7)
    (h1 : a 1 + a 2 = a 3)
    (h2 : a 1 + a 3 ≠ a 4)
    (h3 : a 1 + a 4 = a 5)
    (h4 : a 1 + a 6 ≠ a 7)
    (hb187 : a 4 + a 8 ≠ a 5 + a 7)
    (hb197 : a 3 + a 8 ≠ a 4 + a 7)
    (hb206 : a 3 + a 8 ≠ a 5 + a 7)
    (hb211 : a 2 + a 8 ≠ a 5 + a 7) :
    20 ≤ (restrictedSumset A).card := by
  refine oma_freiman_size9_complement_twenty_sums ha hm
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (1, 3), (1, 6), (1, 7), (2,
    7), (2, 8), (3, 7), (3, 8), (4, 7), (4, 8), (5, 7), (5, 8), (6, 8), (7, 8)]
    [((0, 4), (1, 3)), ((0, 5), (1, 3)), ((0, 6), (1, 3)), ((0, 7), (1, 3)), ((0, 7), (1,
    6)), ((2, 8), (3, 7)), ((2, 8), (4, 7)), ((2, 8), (5, 7)), ((3, 8), (4, 7)), ((3, 8),
    (5, 7)), ((4, 8), (5, 7))]
    (by decide) (by decide) (by decide) (by decide) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a 0 + a 4 ≠ a 1 + a 3
    clear * - a hzero h2
    omega
  · change a 0 + a 5 ≠ a 1 + a 3
    clear * - a hzero hstep3 h3
    omega
  · change a 0 + a 6 ≠ a 1 + a 3
    clear * - a hzero hstep3 hstep5 h3
    omega
  · change a 0 + a 7 ≠ a 1 + a 3
    clear h1 h2 h4 hb187 hb197 hb206 hb211
    omega
  · change a 0 + a 7 ≠ a 1 + a 6
    clear * - a hzero h4
    omega
  · change a 2 + a 8 ≠ a 3 + a 7
    clear * - a h1 h3 hb187
    omega
  · change a 2 + a 8 ≠ a 4 + a 7
    clear * - a h1 h3 hb206
    omega
  · exact hb211
  · exact hb197
  · exact hb206
  · exact hb187

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_arxiv_2608_04760_R2_H2_R2_H4_R1.H4 := by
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
  rcases h with h | h | h | h | h | h | h | h | h | h
  · rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
    by_cases hb0 : a 0 + a 4 = a 1 + a 2
    · by_cases hb1 : a 2 + a 7 = a 3 + a 6
      · by_cases hb2 : a 3 + a 7 = a 4 + a 6
        · by_cases hb3 : a 4 + a 7 = a 5 + a 6
          · by_cases hb4 : a 4 + a 8 = a 5 + a 7
            · by_cases hb5 : a 0 + a 6 = a 2 + a 4
              · exact freimanSizeNineCase01 a A hcommon hzero hbig hstep1 h5 hb0 hb1 hb2 hb3 hb4 hb5
              · by_cases hb6 : a 0 + a 7 = a 2 + a 4
                · exact freimanSizeNineCase02 a A hcommon hzero hbig hstep2 h5 hb0 hb1 hb2 hb3 hb4 hb6
                · exact freimanSizeNineCase03 a A ha hm hzero hbig hstep0 hstep1 hstep3 hstep4 hstep5 h3 h5 hb0 hb1 hb2 hb3 hb4 hb5 hb6
            · by_cases hb7 : a 0 + a 6 = a 2 + a 4
              · by_cases hb8 : a 2 + a 8 = a 5 + a 7
                · exact freimanSizeNineCase04 a A hcommon hzero hbig hstep1 h5 hb0 hb1 hb2 hb3 hb7 hb8
                · exact freimanSizeNineCase05 a A ha hm hzero hstep1 hstep6 h3 h4 h5 h6 hb0 hb1 hb2 hb3 hb4 hb7 hb8
              · exact freimanSizeNineCase06 a A ha hm hzero hstep1 hstep2 hstep3 hstep4 hstep5 hstep7 h3 h5 h6 hb0 hb1 hb2 hb3 hb4 hb7
          · exact freimanSizeNineCase07 a A ha hm hzero hstep3 hstep4 hstep5 h2 h5 h6 hb0 hb1 hb2 hb3
        · by_cases hb9 : a 0 + a 6 = a 2 + a 4
          · by_cases hb10 : a 0 + a 5 = a 1 + a 3
            · exact freimanSizeNineCase08 a A ha hm hzero hstep1 hstep2 hstep3 hstep6 h3 h4 h5 h6 hb0 hb1 hb2 hb9 hb10
            · exact freimanSizeNineCase09 a A ha hm hzero hstep1 hstep2 hstep3 hstep4 hstep6 h2 h3 h4 h5 h6 hb0 hb1 hb9 hb10
          · exact freimanSizeNineCase10 a A ha hm hzero hstep1 hstep2 hstep3 hstep4 hstep5 h2 h5 h6 hb0 hb1 hb2 hb9
      · by_cases hb11 : a 0 + a 6 = a 2 + a 4
        · by_cases hb12 : a 0 + a 5 = a 1 + a 3
          · by_cases hb13 : a 1 + a 4 = a 2 + a 3
            · exact freimanSizeNineCase11 a A ha hm hzero hstep2 hstep3 h3 h4 h5 h6 hb0 hb1 hb11 hb12 hb13
            · exact freimanSizeNineCase12 a A ha hm hzero hstep1 hstep2 hstep3 hstep6 h3 h5 h6 hb0 hb1 hb11 hb12 hb13
          · exact freimanSizeNineCase13 a A ha hm hzero hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 h2 h3 h5 h6 hb0 hb11 hb12
        · exact freimanSizeNineCase14 a A ha hm hzero hstep1 hstep2 hstep3 hstep4 hstep6 h2 h5 h6 hb0 hb1 hb11
    · exact freimanSizeNineCase15 a A ha hm hzero h1 h2 h5 h6 hb0
  · rcases h with ⟨h1, h2, h3, h4, h5⟩
    by_cases hb14 : a 5 + a 8 = a 6 + a 7
    · by_cases hb15 : a 4 + a 8 = a 5 + a 7
      · by_cases hb16 : a 3 + a 7 = a 5 + a 6
        · by_cases hb17 : a 0 + a 8 = a 3 + a 5
          · exact freimanSizeNineCase16 a A hcommon hzero hbig hstep0 h2 h3 h5 hb14 hb15 hb16 hb17
          · by_cases hb18 : a 0 + a 8 = a 3 + a 4
            · exact freimanSizeNineCase17 a A hcommon hzero hbig hstep0 h2 h3 h5 hb14 hb15 hb16 hb18
            · exact freimanSizeNineCase18 a A ha hm hzero hbig hstep0 hstep1 hstep2 hstep4 h1 h2 h3 h4 h5 hb14 hb15 hb16 hb17 hb18
        · by_cases hb19 : a 2 + a 6 = a 3 + a 4
          · by_cases hb20 : a 1 + a 8 = a 4 + a 6
            · exact freimanSizeNineCase19 a A hcommon hzero hbig hstep0 h2 h3 h5 hb14 hb15 hb19 hb20
            · exact freimanSizeNineCase20 a A ha hm hzero hstep0 hstep1 hstep6 h1 h2 h3 h4 h5 hb14 hb15 hb16 hb19 hb20
          · exact freimanSizeNineCase21 a A ha hm hzero hstep0 hstep1 hstep2 hstep6 h1 h2 h3 h4 h5 hb14 hb15 hb16 hb19
      · by_cases hb21 : a 3 + a 8 = a 5 + a 7
        · exact freimanSizeNineCase22 a A ha hm hzero hstep0 hstep2 hstep3 hstep4 hstep6 h1 h2 h3 h4 h5 hb14 hb21
        · exact freimanSizeNineCase23 a A ha hm hzero hstep2 hstep4 hstep5 h1 h2 h3 h5 hb14 hb15 hb21
    · by_cases hb22 : a 3 + a 7 = a 5 + a 6
      · by_cases hb23 : a 3 + a 6 = a 4 + a 5
        · by_cases hb24 : a 4 + a 8 = a 6 + a 7
          · by_cases hb25 : a 0 + a 7 = a 3 + a 4
            · exact freimanSizeNineCase24 a A hcommon hzero hbig hstep0 h2 h3 h5 hb22 hb23 hb24 hb25
            · exact freimanSizeNineCase25 a A ha hm hzero hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 h1 h2 h3 h4 h5 hb22 hb23 hb24 hb25
          · exact freimanSizeNineCase26 a A ha hm hzero hstep0 hstep1 hstep2 hstep4 hstep5 h1 h2 h3 h5 hb14 hb22 hb23 hb24
        · exact freimanSizeNineCase27 a A ha hm hzero hstep0 hstep2 hstep3 hstep4 hstep5 h1 h2 h3 h4 h5 hb14 hb22 hb23
      · exact freimanSizeNineCase28 a A ha hm hzero hstep0 hstep2 hstep4 h1 h2 h3 h4 h5 hb14 hb22
  · rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    by_cases hb26 : a 4 + a 8 = a 5 + a 7
    · by_cases hb27 : a 5 + a 8 = a 6 + a 7
      · by_cases hb28 : a 0 + a 4 = a 1 + a 2
        · by_cases hb29 : a 3 + a 8 = a 4 + a 7
          · by_cases hb30 : a 1 + a 6 = a 2 + a 4
            · by_cases hb31 : a 0 + a 6 = a 1 + a 3
              · by_cases hb32 : a 2 + a 7 = a 3 + a 5
                · exact freimanSizeNineCase29 a A hcommon hzero hbig hstep3 hb26 hb27 hb28 hb29 hb30 hb31 hb32
                · exact freimanSizeNineCase30 a A ha hm hzero hstep0 hstep6 h3 h4 h5 h9 hb26 hb27 hb28 hb29 hb30 hb31 hb32
              · exact freimanSizeNineCase31 a A ha hm hzero hstep0 hstep1 hstep2 h2 h3 h5 h9 hb26 hb27 hb28 hb29 hb30 hb31
            · exact freimanSizeNineCase32 a A ha hm hzero hstep1 hstep2 h2 h3 h8 h9 hb26 hb27 hb28 hb29 hb30
          · exact freimanSizeNineCase33 a A ha hm hzero h2 h3 h5 h8 h9 hb26 hb27 hb28 hb29
        · by_cases hb33 : a 1 + a 6 = a 2 + a 4
          · by_cases hb34 : a 1 + a 8 = a 2 + a 6
            · by_cases hb35 : a 3 + a 6 = a 4 + a 5
              · by_cases hb36 : a 1 + a 8 = a 3 + a 4
                · exact freimanSizeNineCase34 a A ha hm hzero hstep1 h1 h2 h3 h5 h8 hb26 hb27 hb28 hb33 hb34 hb35 hb36
                · exact freimanSizeNineCase35 a A ha hm hzero hstep1 hstep2 hstep3 h1 h2 h8 h9 hb26 hb27 hb28 hb33 hb34 hb35 hb36
              · exact freimanSizeNineCase36 a A ha hm hzero hstep1 hstep2 hstep3 h1 h2 h7 hb26 hb27 hb28 hb33 hb34 hb35
            · exact freimanSizeNineCase37 a A ha hm hzero hstep1 hstep2 hstep6 h1 h2 h8 h9 hb26 hb27 hb28 hb33 hb34
          · exact freimanSizeNineCase38 a A ha hm hzero h1 h2 h8 h9 hb26 hb27 hb28 hb33
      · by_cases hb37 : a 0 + a 4 = a 1 + a 2
        · by_cases hb38 : a 3 + a 6 = a 4 + a 5
          · exact freimanSizeNineCase39 a A ha hm hzero hstep3 hstep5 h2 h8 h9 hb26 hb27 hb38
          · exact freimanSizeNineCase40 a A ha hm hzero hstep5 h2 h5 h8 h9 hb26 hb27 hb37 hb38
        · exact freimanSizeNineCase41 a A ha hm hzero hstep3 hstep5 h1 h2 h8 h9 hb26 hb27 hb37
    · by_cases hb39 : a 3 + a 7 = a 4 + a 6
      · by_cases hb40 : a 0 + a 4 = a 1 + a 2
        · by_cases hb41 : a 2 + a 7 = a 3 + a 5
          · exact freimanSizeNineCase42 a A ha hm hzero hstep1 hstep3 hstep5 hstep6 h4 h5 h7 hb26 hb39 hb40 hb41
          · exact freimanSizeNineCase43 a A ha hm hzero hstep1 hstep2 hstep5 h2 h5 h7 h9 hb26 hb39 hb40 hb41
        · by_cases hb42 : a 1 + a 5 = a 2 + a 4
          · by_cases hb43 : a 0 + a 4 = a 2 + a 3
            · exact freimanSizeNineCase44 a A ha hm hzero hstep0 hstep1 hstep2 hstep4 hstep5 hstep7 h1 h2 h3 hb39 hb40 hb42 hb43
            · exact freimanSizeNineCase45 a A ha hm hzero hstep3 h1 h2 h7 h9 hb26 hb40 hb42 hb43
          · exact freimanSizeNineCase46 a A ha hm hzero h1 h2 h9 hb26 hb40 hb42
      · exact freimanSizeNineCase47 a A ha hm hzero h1 h7 h9 hb26 hb39
  · rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    by_cases hb44 : a 0 + a 4 = a 1 + a 2
    · by_cases hb45 : a 4 + a 8 = a 5 + a 7
      · exact freimanSizeNineCase48 a A ha hm hzero hstep1 hstep2 hstep3 hstep5 hstep6 h2 h3 h7 h8 h9 hb44 hb45
      · by_cases hb46 : a 3 + a 8 = a 5 + a 7
        · exact freimanSizeNineCase49 a A ha hm hzero hstep0 hstep2 hstep3 hstep4 h2 h3 h8 h9 hb44 hb46
        · exact freimanSizeNineCase50 a A ha hm hzero hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 h2 h7 h8 hb44 hb45 hb46
    · by_cases hb47 : a 0 + a 4 = a 2 + a 3
      · by_cases hb48 : a 4 + a 8 = a 5 + a 7
        · exact freimanSizeNineCase51 a A ha hm hzero hstep0 hstep1 hstep2 hstep5 hstep6 h1 h2 h3 h8 h9 hb44 hb47 hb48
        · exact freimanSizeNineCase52 a A ha hm hzero hstep0 hstep4 h1 h2 h4 h8 hb44 hb47 hb48
      · exact freimanSizeNineCase53 a A ha hm hzero h1 h2 h7 h8 h9 hb44 hb47
  · rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    by_cases hb49 : a 4 + a 8 = a 5 + a 7
    · by_cases hb50 : a 5 + a 8 = a 6 + a 7
      · by_cases hb51 : a 0 + a 4 = a 1 + a 2
        · by_cases hb52 : a 0 + a 6 = a 1 + a 3
          · by_cases hb53 : a 1 + a 7 = a 2 + a 6
            · exact freimanSizeNineCase54 a A hcommon hzero hbig hstep1 h7 h8 hb49 hb50 hb51 hb52 hb53
            · by_cases hb54 : a 2 + a 8 = a 4 + a 6
              · exact freimanSizeNineCase55 a A hcommon hzero hbig hstep1 h7 h8 hb49 hb50 hb51 hb52 hb54
              · exact freimanSizeNineCase56 a A ha hm hzero hstep0 hstep1 hstep6 h3 h4 h5 h7 h8 hb49 hb50 hb51 hb52 hb53 hb54
          · exact freimanSizeNineCase57 a A ha hm hzero hstep0 hstep2 h2 h3 h5 h7 h8 h9 hb49 hb50 hb51 hb52
        · by_cases hb55 : a 3 + a 7 = a 4 + a 6
          · by_cases hb56 : a 0 + a 5 = a 1 + a 2
            · by_cases hb57 : a 0 + a 7 = a 1 + a 3
              · exact freimanSizeNineCase58 a A hcommon hzero hbig hstep1 h7 h8 hb49 hb50 hb55 hb56 hb57
              · exact freimanSizeNineCase59 a A ha hm hzero hstep0 hstep2 h2 h3 h4 h5 h7 h8 h9 hb49 hb50 hb55 hb56 hb57
            · by_cases hb58 : a 0 + a 5 = a 1 + a 3
              · by_cases hb59 : a 1 + a 8 = a 3 + a 4
                · exact freimanSizeNineCase60 a A hcommon hzero hbig hstep1 h7 h8 hb49 hb50 hb55 hb58 hb59
                · exact freimanSizeNineCase61 a A ha hm hzero hstep0 hstep2 h1 h6 h7 h8 hb49 hb50 hb51 hb55 hb56 hb58 hb59
              · by_cases hb60 : a 1 + a 7 = a 3 + a 4
                · exact freimanSizeNineCase62 a A ha hm hzero hstep1 h2 h3 h4 h5 h7 h8 hb49 hb50 hb51 hb55 hb56 hb58 hb60
                · exact freimanSizeNineCase63 a A ha hm hzero hstep0 hstep2 h1 h2 h3 h7 h8 h9 hb49 hb50 hb51 hb55 hb56 hb58 hb60
          · by_cases hb61 : a 3 + a 7 = a 5 + a 6
            · by_cases hb62 : a 0 + a 5 = a 1 + a 2
              · exact freimanSizeNineCase64 a A ha hm hzero hstep1 hstep2 h2 h3 h5 h7 h8 h9 hb49 hb50 hb55 hb61 hb62
              · exact freimanSizeNineCase65 a A ha hm hzero hstep1 hstep2 h1 h2 h3 h4 h7 h8 h9 hb49 hb51 hb55 hb61 hb62
            · exact freimanSizeNineCase66 a A ha hm hzero hstep2 hstep6 h1 h2 h7 h8 h9 hb49 hb50 hb51 hb55 hb61
      · by_cases hb63 : a 0 + a 4 = a 1 + a 2
        · exact freimanSizeNineCase67 a A ha hm hzero hstep0 hstep1 hstep2 hstep5 hstep6 h2 h3 h7 h8 h9 hb49 hb50 hb63
        · exact freimanSizeNineCase68 a A ha hm hzero hstep1 hstep2 hstep5 hstep6 h1 h2 h7 h8 h9 hb49 hb50 hb63
    · by_cases hb64 : a 0 + a 4 = a 1 + a 2
      · by_cases hb65 : a 3 + a 7 = a 4 + a 6
        · by_cases hb66 : a 4 + a 8 = a 5 + a 6
          · exact freimanSizeNineCase69 a A ha hm hzero hstep0 hstep1 hstep2 hstep5 h2 h3 h7 h8 h9 hb49 hb64 hb65 hb66
          · exact freimanSizeNineCase70 a A ha hm hzero hstep1 hstep4 hstep5 h2 h3 h7 h8 h9 hb49 hb64 hb65 hb66
        · exact freimanSizeNineCase71 a A ha hm hzero hstep4 hstep6 h2 h3 h7 h8 h9 hb49 hb64 hb65
      · by_cases hb67 : a 3 + a 7 = a 4 + a 6
        · by_cases hb68 : a 4 + a 8 = a 5 + a 6
          · by_cases hb69 : a 5 + a 8 = a 6 + a 7
            · by_cases hb70 : a 2 + a 8 = a 3 + a 7
              · by_cases hb71 : a 0 + a 5 = a 1 + a 2
                · exact freimanSizeNineCase72 a A hcommon hzero hbig hstep1 h7 h8 hb67 hb68 hb69 hb70 hb71
                · by_cases hb72 : a 0 + a 5 = a 1 + a 3
                  · exact freimanSizeNineCase73 a A hcommon hzero hbig hstep1 h7 h8 hb67 hb68 hb69 hb70 hb72
                  · exact freimanSizeNineCase74 a A ha hm hzero hstep1 h1 h2 h3 h5 h7 h8 hb49 hb64 hb67 hb68 hb69 hb70 hb71 hb72
              · exact freimanSizeNineCase75 a A ha hm hzero hstep1 hstep2 h1 h2 h7 h8 hb49 hb64 hb67 hb68 hb69 hb70
            · exact freimanSizeNineCase76 a A ha hm hzero hstep1 hstep2 hstep5 h1 h2 h7 h8 hb49 hb64 hb67 hb68 hb69
          · exact freimanSizeNineCase77 a A ha hm hzero hstep1 hstep4 hstep5 h1 h2 h7 h8 hb49 hb64 hb67 hb68
        · exact freimanSizeNineCase78 a A ha hm hzero hstep4 hstep6 h1 h2 h7 h8 hb49 hb64 hb67
  · rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    by_cases hb73 : a 0 + a 4 = a 1 + a 2
    · by_cases hb74 : a 0 + a 5 = a 1 + a 3
      · by_cases hb75 : a 4 + a 8 = a 5 + a 7
        · by_cases hb76 : a 5 + a 8 = a 6 + a 7
          · by_cases hb77 : a 2 + a 7 = a 3 + a 6
            · by_cases hb78 : a 3 + a 8 = a 4 + a 6
              · exact freimanSizeNineCase79 a A hcommon hzero hbig hstep2 h7 hb73 hb74 hb75 hb76 hb77 hb78
              · exact freimanSizeNineCase80 a A ha hm hzero hstep1 hstep3 h3 h5 h7 h8 hb73 hb74 hb75 hb76 hb77 hb78
            · exact freimanSizeNineCase81 a A ha hm hzero hstep0 hstep1 hstep3 hstep6 h3 h5 h7 h8 hb73 hb74 hb75 hb76 hb77
          · exact freimanSizeNineCase82 a A ha hm hzero hstep0 hstep1 hstep3 hstep5 hstep6 h3 h7 h8 hb73 hb74 hb75 hb76
        · by_cases hb79 : a 1 + a 5 = a 2 + a 4
          · by_cases hb80 : a 2 + a 8 = a 5 + a 7
            · by_cases hb81 : a 3 + a 7 = a 4 + a 6
              · by_cases hb82 : a 1 + a 7 = a 3 + a 5
                · exact freimanSizeNineCase83 a A hcommon hzero hbig hstep1 h7 hb73 hb74 hb79 hb80 hb81 hb82
                · exact freimanSizeNineCase84 a A ha hm hzero hstep0 hstep2 hstep3 hstep4 hstep5 hstep6 hstep7 h3 h5 h6 h7 hb73 hb74 hb79 hb80 hb81 hb82
              · exact freimanSizeNineCase85 a A ha hm hzero hstep0 hstep4 hstep5 hstep6 h3 h4 h7 hb73 hb74 hb79 hb80 hb81
            · by_cases hb83 : a 1 + a 8 = a 5 + a 7
              · by_cases hb84 : a 3 + a 6 = a 4 + a 5
                · by_cases hb85 : a 0 + a 8 = a 4 + a 6
                  · exact freimanSizeNineCase86 a A hcommon hzero hbig hstep1 h7 hb73 hb74 hb79 hb83 hb84 hb85
                  · exact freimanSizeNineCase87 a A ha hm hzero hstep0 hstep1 hstep3 hstep4 hstep5 hstep6 h5 h7 hb73 hb74 hb79 hb83 hb84 hb85
                · exact freimanSizeNineCase88 a A ha hm hzero hstep0 hstep1 hstep4 hstep5 hstep6 h3 h5 h7 hb73 hb74 hb79 hb83 hb84
              · exact freimanSizeNineCase89 a A ha hm hzero h3 h6 h7 h8 hb73 hb74 hb75 hb79 hb80 hb83
          · by_cases hb86 : a 2 + a 8 = a 5 + a 7
            · exact freimanSizeNineCase90 a A ha hm hzero hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 h3 h7 h8 hb73 hb74 hb79 hb86
            · exact freimanSizeNineCase91 a A ha hm hzero hstep1 hstep3 h3 h6 h7 h8 hb73 hb74 hb75 hb79 hb86
      · by_cases hb87 : a 1 + a 6 = a 2 + a 5
        · by_cases hb88 : a 1 + a 5 = a 2 + a 4
          · by_cases hb89 : a 0 + a 6 = a 1 + a 3
            · by_cases hb90 : a 4 + a 8 = a 6 + a 7
              · by_cases hb91 : a 2 + a 7 = a 3 + a 5
                · exact freimanSizeNineCase92 a A hcommon hzero hbig hstep1 h7 hb73 hb87 hb88 hb89 hb90 hb91
                · exact freimanSizeNineCase93 a A ha hm hzero hstep1 hstep3 hstep4 hstep5 hstep6 h3 h4 h5 h7 hb73 hb87 hb88 hb89 hb90 hb91
              · exact freimanSizeNineCase94 a A ha hm hzero hstep1 hstep3 hstep4 hstep5 h3 h5 h6 h7 h8 hb73 hb87 hb88 hb89 hb90
            · exact freimanSizeNineCase95 a A ha hm hzero hstep2 hstep3 h2 h3 h5 h7 h8 hb73 hb74 hb87 hb88 hb89
          · by_cases hb92 : a 3 + a 7 = a 4 + a 6
            · exact freimanSizeNineCase96 a A ha hm hzero hstep2 hstep4 h2 h3 h7 h8 hb73 hb74 hb87 hb88 hb92
            · exact freimanSizeNineCase97 a A ha hm hzero hstep2 hstep4 h2 h3 h7 h8 hb73 hb74 hb87 hb88 hb92
        · by_cases hb93 : a 2 + a 7 = a 3 + a 6
          · by_cases hb94 : a 1 + a 5 = a 2 + a 4
            · exact freimanSizeNineCase98 a A ha hm hzero hstep1 hstep3 h2 h3 h7 h8 hb73 hb74 hb93 hb94
            · exact freimanSizeNineCase99 a A ha hm hzero hstep3 hstep4 hstep5 h2 h3 h7 hb73 hb74 hb87 hb93 hb94
          · exact freimanSizeNineCase100 a A ha hm hzero h2 h3 h7 h8 hb74 hb87 hb93
    · by_cases hb95 : a 1 + a 5 = a 2 + a 4
      · by_cases hb96 : a 3 + a 8 = a 5 + a 7
        · by_cases hb97 : a 0 + a 5 = a 1 + a 2
          · by_cases hb98 : a 1 + a 6 = a 2 + a 5
            · by_cases hb99 : a 0 + a 6 = a 1 + a 3
              · by_cases hb100 : a 2 + a 7 = a 3 + a 6
                · exact freimanSizeNineCase101 a A hcommon hzero hbig hstep1 h7 hb95 hb96 hb97 hb98 hb99 hb100
                · by_cases hb101 : a 2 + a 7 = a 4 + a 6
                  · exact freimanSizeNineCase102 a A hcommon hzero hbig hstep1 h7 hb95 hb96 hb97 hb98 hb99 hb101
                  · exact freimanSizeNineCase103 a A ha hm hzero hstep2 hstep4 hstep6 h3 h4 h5 h7 h8 hb95 hb96 hb97 hb98 hb99 hb100 hb101
              · exact freimanSizeNineCase104 a A ha hm hzero hstep1 hstep2 hstep6 h2 h3 h5 h7 h8 hb95 hb96 hb97 hb98 hb99
            · by_cases hb102 : a 5 + a 8 = a 6 + a 7
              · by_cases hb103 : a 3 + a 7 = a 4 + a 6
                · by_cases hb104 : a 2 + a 8 = a 4 + a 7
                  · exact freimanSizeNineCase105 a A hcommon hzero hbig hstep1 h7 hb95 hb96 hb97 hb102 hb103 hb104
                  · exact freimanSizeNineCase106 a A ha hm hzero hstep1 hstep2 h2 h3 h7 hb95 hb96 hb97 hb98 hb102 hb103 hb104
                · exact freimanSizeNineCase107 a A ha hm hzero hstep1 hstep2 hstep6 h2 h3 h7 h8 hb95 hb96 hb97 hb98 hb102 hb103
              · exact freimanSizeNineCase108 a A ha hm hzero hstep1 hstep2 hstep5 hstep6 h2 h3 h7 hb95 hb96 hb97 hb98 hb102
          · by_cases hb105 : a 2 + a 8 = a 4 + a 7
            · by_cases hb106 : a 3 + a 6 = a 4 + a 5
              · by_cases hb107 : a 0 + a 6 = a 1 + a 2
                · by_cases hb108 : a 1 + a 8 = a 4 + a 6
                  · exact freimanSizeNineCase109 a A hcommon hzero hbig hstep1 h7 hb95 hb96 hb105 hb106 hb107 hb108
                  · exact freimanSizeNineCase110 a A ha hm hzero hstep0 hstep2 hstep4 hstep5 hstep6 h2 h3 h5 h7 h8 hb95 hb96 hb105 hb106 hb107 hb108
                · exact freimanSizeNineCase111 a A ha hm hzero hstep1 hstep5 hstep6 h1 h2 h3 h5 h7 hb73 hb95 hb96 hb97 hb105 hb106 hb107
              · exact freimanSizeNineCase112 a A ha hm hzero hstep1 hstep6 h1 h2 h3 h7 hb73 hb95 hb96 hb97 hb105 hb106
            · exact freimanSizeNineCase113 a A ha hm hzero hstep1 hstep2 hstep5 hstep6 h1 h2 h3 h6 h7 h8 hb73 hb95 hb96 hb97 hb105
        · by_cases hb109 : a 1 + a 6 = a 2 + a 5
          · by_cases hb110 : a 3 + a 8 = a 6 + a 7
            · by_cases hb111 : a 1 + a 7 = a 2 + a 6
              · by_cases hb112 : a 2 + a 7 = a 3 + a 6
                · exact freimanSizeNineCase114 a A ha hm hzero hstep1 h1 h2 h3 h6 h7 h8 hb73 hb95 hb109 hb110 hb111 hb112
                · exact freimanSizeNineCase115 a A ha hm hzero hstep1 hstep2 h1 h2 h7 hb73 hb95 hb96 hb109 hb110 hb111 hb112
              · exact freimanSizeNineCase116 a A ha hm hzero hstep1 h1 h2 h7 hb73 hb95 hb96 hb109 hb110 hb111
            · exact freimanSizeNineCase117 a A ha hm hzero h1 h2 h7 h8 hb73 hb95 hb96 hb109 hb110
          · exact freimanSizeNineCase118 a A ha hm hzero h1 h2 h7 h8 hb73 hb95 hb96 hb109
      · by_cases hb113 : a 2 + a 7 = a 3 + a 6
        · by_cases hb114 : a 2 + a 6 = a 3 + a 5
          · by_cases hb115 : a 1 + a 6 = a 2 + a 4
            · by_cases hb116 : a 1 + a 7 = a 2 + a 5
              · exact freimanSizeNineCase119 a A ha hm hzero hstep0 hstep4 h2 h3 h4 h5 h7 h8 hb73 hb113 hb114 hb115 hb116
              · exact freimanSizeNineCase120 a A ha hm hstep2 hstep4 hstep5 h7 hb113 hb114 hb115 hb116
            · by_cases hb117 : a 1 + a 6 = a 2 + a 5
              · exact freimanSizeNineCase121 a A ha hm hzero hstep1 hstep3 hstep4 hstep6 h1 h2 h7 h8 hb73 hb95 hb113 hb114 hb115 hb117
              · exact freimanSizeNineCase122 a A ha hm hzero h1 h2 h7 h8 hb73 hb95 hb115 hb117
          · exact freimanSizeNineCase123 a A ha hm hzero hstep5 h1 h2 h7 h8 hb73 hb95 hb113 hb114
        · exact freimanSizeNineCase124 a A ha hm hzero h1 h2 h7 h8 hb73 hb95 hb113
  · rcases h with ⟨h1, h2, h3, h4, h5⟩
    by_cases hb118 : a 4 + a 8 = a 5 + a 7
    · by_cases hb119 : a 5 + a 8 = a 6 + a 7
      · by_cases hb120 : a 3 + a 7 = a 5 + a 6
        · by_cases hb121 : a 0 + a 4 = a 1 + a 2
          · by_cases hb122 : a 3 + a 8 = a 4 + a 7
            · by_cases hb123 : a 0 + a 7 = a 2 + a 4
              · exact freimanSizeNineCase125 a A hcommon hzero hbig hstep2 h4 hb118 hb119 hb120 hb121 hb122 hb123
              · by_cases hb124 : a 0 + a 8 = a 2 + a 4
                · exact freimanSizeNineCase126 a A hcommon hzero hbig hstep2 h4 hb118 hb119 hb120 hb121 hb122 hb124
                · exact freimanSizeNineCase127 a A ha hm hzero hstep0 hstep1 hstep2 h4 h5 hb118 hb119 hb120 hb121 hb122 hb123 hb124
            · exact freimanSizeNineCase128 a A ha hm hzero hstep0 hstep1 hstep2 hstep3 hstep4 h3 h4 h5 hb118 hb119 hb120 hb121 hb122
          · exact freimanSizeNineCase129 a A ha hm hzero hstep1 hstep2 hstep3 hstep4 h1 h3 h4 h5 hb118 hb120 hb121
        · by_cases hb125 : a 2 + a 6 = a 3 + a 5
          · by_cases hb126 : a 1 + a 5 = a 2 + a 4
            · by_cases hb127 : a 0 + a 5 = a 1 + a 2
              · exact freimanSizeNineCase130 a A ha hm hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 h3 h4 h5 hb118 hb119 hb120 hb125 hb126 hb127
              · exact freimanSizeNineCase131 a A ha hm hzero hstep0 hstep1 hstep3 hstep6 h1 h2 h3 h4 hb118 hb119 hb120 hb125 hb126 hb127
            · exact freimanSizeNineCase132 a A ha hm hzero hstep3 hstep6 h1 h2 h4 hb118 hb119 hb120 hb125 hb126
          · exact freimanSizeNineCase133 a A ha hm hzero hstep6 h1 h2 h3 h4 h5 hb118 hb120 hb125
      · by_cases hb128 : a 3 + a 8 = a 4 + a 7
        · exact freimanSizeNineCase134 a A ha hm hzero hstep3 hstep5 hstep6 h1 h2 h4 h5 hb118 hb119 hb128
        · exact freimanSizeNineCase135 a A ha hm hzero hstep3 hstep5 h1 h4 h5 hb118 hb119 hb128
    · by_cases hb129 : a 2 + a 7 = a 4 + a 6
      · by_cases hb130 : a 3 + a 6 = a 4 + a 5
        · by_cases hb131 : a 2 + a 6 = a 3 + a 5
          · by_cases hb132 : a 2 + a 5 = a 3 + a 4
            · by_cases hb133 : a 0 + a 7 = a 2 + a 4
              · by_cases hb134 : a 2 + a 8 = a 4 + a 7
                · exact freimanSizeNineCase136 a A hcommon hzero hbig hstep2 h4 hb129 hb130 hb131 hb132 hb133 hb134
                · exact freimanSizeNineCase137 a A ha hm hzero hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 h4 hb118 hb129 hb130 hb131 hb132 hb133 hb134
              · exact freimanSizeNineCase138 a A ha hm hzero hstep0 hstep1 hstep2 hstep5 h4 h5 hb118 hb129 hb130 hb131 hb132 hb133
            · exact freimanSizeNineCase139 a A ha hm hzero hstep0 hstep1 hstep2 hstep4 hstep5 h2 h3 h4 hb118 hb129 hb130 hb131 hb132
          · exact freimanSizeNineCase140 a A ha hm hzero hstep1 hstep2 hstep3 hstep5 h2 h4 h5 hb118 hb129 hb130 hb131
        · exact freimanSizeNineCase141 a A ha hm hzero hstep1 hstep2 hstep3 hstep5 h2 h4 h5 hb118 hb129 hb130
      · exact freimanSizeNineCase142 a A ha hm hzero h1 h2 h4 hb118 hb129
  · rcases h with ⟨h1, h2, h3, h4, h5⟩
    by_cases hb135 : a 0 + a 5 = a 1 + a 3
    · by_cases hb136 : a 4 + a 8 = a 5 + a 7
      · by_cases hb137 : a 5 + a 8 = a 6 + a 7
        · by_cases hb138 : a 3 + a 8 = a 4 + a 7
          · by_cases hb139 : a 1 + a 6 = a 2 + a 4
            · by_cases hb140 : a 2 + a 7 = a 3 + a 5
              · exact freimanSizeNineCase143 a A hcommon hzero hbig hstep3 h1 hb135 hb136 hb137 hb138 hb139 hb140
              · exact freimanSizeNineCase144 a A ha hm hzero hstep0 hstep2 hstep6 h1 h4 hb135 hb136 hb137 hb138 hb139 hb140
            · by_cases hb141 : a 1 + a 6 = a 2 + a 3
              · by_cases hb142 : a 2 + a 7 = a 3 + a 5
                · exact freimanSizeNineCase145 a A hcommon hzero hbig hstep3 h1 hb135 hb136 hb137 hb138 hb141 hb142
                · exact freimanSizeNineCase146 a A ha hm hzero hstep0 hstep2 hstep6 h1 h4 hb135 hb136 hb137 hb138 hb139 hb141 hb142
              · exact freimanSizeNineCase147 a A ha hm hzero hstep0 hstep1 h1 h5 hb135 hb136 hb137 hb138 hb139 hb141
          · exact freimanSizeNineCase148 a A ha hm hzero hstep1 hstep2 hstep3 h1 h3 hb135 hb136 hb137 hb138
        · by_cases hb143 : a 3 + a 8 = a 4 + a 7
          · exact freimanSizeNineCase149 a A ha hm hzero hstep0 hstep1 hstep2 hstep5 hstep6 h1 h3 h5 hb135 hb136 hb137 hb143
          · by_cases hb144 : a 1 + a 5 = a 2 + a 4
            · exact freimanSizeNineCase150 a A ha hm hzero hstep1 hstep2 hstep3 hstep4 hstep5 h1 h3 hb135 hb136 hb137 hb143 hb144
            · exact freimanSizeNineCase151 a A ha hm hzero hstep1 hstep2 hstep3 hstep5 h1 h4 hb135 hb136 hb137 hb143 hb144
      · by_cases hb145 : a 1 + a 5 = a 2 + a 4
        · by_cases hb146 : a 3 + a 6 = a 4 + a 5
          · exact freimanSizeNineCase152 a A ha hm hzero hstep1 hstep3 hstep4 hstep5 h1 h4 h5 hb135 hb136 hb145 hb146
          · exact freimanSizeNineCase153 a A ha hm hzero hstep1 hstep2 hstep3 hstep4 h1 h3 h5 hb135 hb136 hb145 hb146
        · by_cases hb147 : a 3 + a 6 = a 4 + a 5
          · by_cases hb148 : a 2 + a 7 = a 3 + a 5
            · by_cases hb149 : a 3 + a 7 = a 4 + a 6
              · by_cases hb150 : a 4 + a 8 = a 6 + a 7
                · by_cases hb151 : a 1 + a 6 = a 2 + a 4
                  · exact freimanSizeNineCase154 a A hcommon hzero hbig hstep3 h1 hb135 hb147 hb148 hb149 hb150 hb151
                  · exact freimanSizeNineCase155 a A ha hm hzero hstep0 hstep1 hstep3 hstep4 h1 h4 h5 hb135 hb145 hb147 hb148 hb149 hb150 hb151
                · exact freimanSizeNineCase156 a A ha hm hzero hstep1 hstep3 hstep4 h1 h5 hb135 hb136 hb147 hb148 hb149 hb150
              · exact freimanSizeNineCase157 a A ha hm hzero hstep1 hstep3 hstep4 hstep5 h1 hb135 hb136 hb145 hb147 hb148 hb149
            · exact freimanSizeNineCase158 a A ha hm hzero hstep1 hstep2 hstep3 hstep4 h1 h4 hb135 hb136 hb145 hb147 hb148
          · exact freimanSizeNineCase159 a A ha hm hzero hstep1 hstep2 hstep3 h1 h3 hb135 hb136 hb145 hb147
    · by_cases hb152 : a 3 + a 8 = a 4 + a 7
      · by_cases hb153 : a 4 + a 8 = a 5 + a 7
        · by_cases hb154 : a 5 + a 8 = a 6 + a 7
          · by_cases hb155 : a 2 + a 8 = a 3 + a 6
            · exact freimanSizeNineCase160 a A ha hm hzero hstep0 hstep1 hstep3 hstep6 h1 h2 h3 hb135 hb152 hb153 hb154 hb155
            · by_cases hb156 : a 1 + a 6 = a 2 + a 5
              · by_cases hb157 : a 0 + a 6 = a 1 + a 3
                · by_cases hb158 : a 2 + a 8 = a 3 + a 5
                  · exact freimanSizeNineCase161 a A hcommon hzero hbig hstep1 h1 hb152 hb153 hb154 hb156 hb157 hb158
                  · exact freimanSizeNineCase162 a A ha hm hzero hstep0 hstep2 hstep6 h1 h3 h4 hb152 hb153 hb154 hb156 hb157 hb158
                · exact freimanSizeNineCase163 a A ha hm hzero hstep2 hstep6 h1 h2 h3 h4 hb135 hb152 hb154 hb155 hb156 hb157
              · exact freimanSizeNineCase164 a A ha hm hzero h1 h2 h3 h4 hb135 hb152 hb155 hb156
          · by_cases hb159 : a 3 + a 8 = a 5 + a 6
            · exact freimanSizeNineCase165 a A ha hm hzero hstep2 hstep3 hstep5 h1 h2 h3 hb135 hb152 hb153 hb154 hb159
            · exact freimanSizeNineCase166 a A ha hm hzero hstep3 hstep5 hstep6 h1 h2 hb152 hb153 hb154 hb159
        · by_cases hb160 : a 2 + a 8 = a 3 + a 6
          · exact freimanSizeNineCase167 a A ha hm hzero hstep2 hstep3 hstep4 hstep6 h1 h2 h3 hb135 hb152 hb153 hb160
          · exact freimanSizeNineCase168 a A ha hm hzero hstep2 hstep4 h1 h2 h3 h4 hb135 hb152 hb153 hb160
      · by_cases hb161 : a 1 + a 6 = a 2 + a 5
        · by_cases hb162 : a 0 + a 5 = a 2 + a 4
          · by_cases hb163 : a 0 + a 6 = a 1 + a 5
            · by_cases hb164 : a 0 + a 4 = a 2 + a 3
              · by_cases hb165 : a 3 + a 8 = a 5 + a 7
                · exact freimanSizeNineCase169 a A ha hm hzero hstep0 hstep1 hstep2 hstep5 hstep6 h2 h3 h4 hb135 hb161 hb162 hb163 hb164 hb165
                · exact freimanSizeNineCase170 a A ha hm hzero hstep0 hstep1 hstep5 h2 h3 h4 hb135 hb152 hb161 hb162 hb163 hb164 hb165
              · exact freimanSizeNineCase171 a A ha hm hzero hstep0 hstep1 hstep3 hstep5 hstep6 h2 h3 h4 hb135 hb152 hb161 hb162 hb163 hb164
            · exact freimanSizeNineCase172 a A ha hm hzero hstep1 hstep3 hstep5 h1 h2 h3 h4 hb135 hb152 hb162 hb163
          · by_cases hb166 : a 1 + a 5 = a 2 + a 4
            · exact freimanSizeNineCase173 a A ha hm hzero hstep0 hstep2 h1 h2 h3 h5 hb135 hb152 hb161 hb166
            · exact freimanSizeNineCase174 a A ha hm hzero hstep4 h1 h2 h3 h4 hb135 hb152 hb161 hb162 hb166
        · exact freimanSizeNineCase175 a A ha hm hzero h1 h2 h3 h4 hb135 hb152 hb161
  · rcases h with ⟨h1, h2, h3, h4, h5⟩
    by_cases hb167 : a 0 + a 4 = a 1 + a 2
    · by_cases hb168 : a 1 + a 5 = a 2 + a 4
      · by_cases hb169 : a 0 + a 5 = a 1 + a 3
        · by_cases hb170 : a 3 + a 8 = a 4 + a 7
          · by_cases hb171 : a 5 + a 8 = a 6 + a 7
            · exact freimanSizeNineCase176 a A hcommon hzero hbig hstep1 h4 h5 hb167 hb168 hb169 hb170 hb171
            · by_cases hb172 : a 0 + a 8 = a 4 + a 5
              · exact freimanSizeNineCase177 a A hcommon hzero hbig hstep1 h4 h5 hb167 hb168 hb169 hb170 hb172
              · exact freimanSizeNineCase178 a A ha hm hzero hbig hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 h3 h4 h5 hb167 hb168 hb169 hb170 hb171 hb172
          · by_cases hb173 : a 2 + a 8 = a 4 + a 7
            · by_cases hb174 : a 2 + a 6 = a 3 + a 5
              · exact freimanSizeNineCase179 a A hcommon hzero hbig hstep1 h4 h5 hb167 hb168 hb169 hb173 hb174
              · by_cases hb175 : a 5 + a 8 = a 6 + a 7
                · exact freimanSizeNineCase180 a A hcommon hzero hbig hstep1 h4 h5 hb167 hb168 hb169 hb173 hb175
                · exact freimanSizeNineCase181 a A ha hm hzero hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 h3 h4 h5 hb167 hb168 hb169 hb173 hb174 hb175
            · by_cases hb176 : a 1 + a 7 = a 4 + a 5
              · by_cases hb177 : a 3 + a 8 = a 6 + a 7
                · exact freimanSizeNineCase182 a A hcommon hzero hbig hstep1 h4 h5 hb167 hb168 hb169 hb176 hb177
                · exact freimanSizeNineCase183 a A ha hm hzero hstep2 hstep3 hstep4 hstep5 h4 h5 hb167 hb168 hb169 hb170 hb173 hb176 hb177
              · exact freimanSizeNineCase184 a A ha hm hzero hstep1 hstep2 hstep5 hstep6 h3 h4 h5 hb167 hb168 hb169 hb170 hb173 hb176
        · exact freimanSizeNineCase185 a A ha hm hzero hstep2 hstep3 hstep4 hstep5 hstep7 h2 h3 h4 h5 hb167 hb168 hb169
      · by_cases hb178 : a 3 + a 8 = a 4 + a 7
        · by_cases hb179 : a 2 + a 8 = a 3 + a 7
          · exact freimanSizeNineCase186 a A ha hm hzero hstep0 hstep4 hstep5 hstep6 h2 h3 h4 h5 hb167 hb168 hb178 hb179
          · exact freimanSizeNineCase187 a A ha hm hzero hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 h2 h4 h5 hb167 hb168 hb178 hb179
        · by_cases hb180 : a 1 + a 7 = a 4 + a 5
          · by_cases hb181 : a 0 + a 7 = a 3 + a 4
            · exact freimanSizeNineCase188 a A ha hm hzero hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 h4 h5 hb167 hb168 hb178 hb180 hb181
            · exact freimanSizeNineCase189 a A ha hm hzero hstep1 hstep2 hstep3 hstep4 hstep5 h2 h3 h4 h5 hb167 hb168 hb178 hb180 hb181
          · exact freimanSizeNineCase190 a A ha hm hzero hstep2 hstep3 hstep4 hstep5 hstep7 h2 h4 h5 hb167 hb168 hb178 hb180
    · by_cases hb182 : a 1 + a 5 = a 2 + a 4
      · by_cases hb183 : a 3 + a 8 = a 4 + a 7
        · by_cases hb184 : a 5 + a 8 = a 6 + a 7
          · by_cases hb185 : a 1 + a 7 = a 4 + a 6
            · by_cases hb186 : a 0 + a 6 = a 1 + a 3
              · exact freimanSizeNineCase191 a A hcommon hzero hbig hstep1 h4 h5 hb182 hb183 hb184 hb185 hb186
              · exact freimanSizeNineCase192 a A ha hm hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 h2 h3 h4 h5 hb182 hb183 hb184 hb185 hb186
            · exact freimanSizeNineCase193 a A ha hm hzero hstep0 hstep1 hstep2 hstep6 h1 h2 h4 h5 hb167 hb182 hb183 hb184 hb185
          · exact freimanSizeNineCase194 a A ha hm hzero hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 h1 h2 h3 h4 h5 hb167 hb182 hb183 hb184
        · exact freimanSizeNineCase195 a A ha hm hzero hstep1 hstep2 hstep3 hstep4 hstep5 h1 h2 h4 h5 hb167 hb182 hb183
      · exact freimanSizeNineCase196 a A ha hm hzero h1 h2 h4 hb167 hb182
  · rcases h with ⟨h1, h2, h3, h4⟩
    by_cases hb187 : a 4 + a 8 = a 5 + a 7
    · by_cases hb188 : a 5 + a 8 = a 6 + a 7
      · by_cases hb189 : a 0 + a 6 = a 2 + a 4
        · by_cases hb190 : a 0 + a 4 = a 2 + a 3
          · by_cases hb191 : a 1 + a 8 = a 4 + a 5
            · exact freimanSizeNineCase197 a A hcommon hzero hbig hstep0 h1 h3 hb187 hb188 hb189 hb190 hb191
            · by_cases hb192 : a 1 + a 8 = a 4 + a 6
              · exact freimanSizeNineCase198 a A hcommon hzero hbig hstep0 h1 h3 hb187 hb188 hb189 hb190 hb192
              · exact freimanSizeNineCase199 a A ha hm hzero hstep0 hstep1 hstep2 hstep6 h1 h2 h3 h4 hb187 hb188 hb189 hb190 hb191 hb192
          · by_cases hb193 : a 0 + a 8 = a 3 + a 6
            · exact freimanSizeNineCase200 a A ha hm hzero hstep0 hstep1 hstep2 hstep3 h1 h2 h3 h4 hb187 hb188 hb189 hb190 hb193
            · exact freimanSizeNineCase201 a A ha hm hzero hstep0 hstep1 hstep2 hstep3 hstep6 h1 h2 h3 h4 hb187 hb188 hb189 hb190 hb193
        · by_cases hb194 : a 1 + a 6 = a 2 + a 4
          · by_cases hb195 : a 1 + a 8 = a 3 + a 6
            · by_cases hb196 : a 2 + a 7 = a 4 + a 5
              · exact freimanSizeNineCase202 a A hcommon hzero hbig hstep0 h1 h3 hb187 hb188 hb194 hb195 hb196
              · exact freimanSizeNineCase203 a A ha hm hzero hbig hstep0 hstep1 hstep2 hstep3 hstep4 h1 h2 h3 h4 hb187 hb188 hb194 hb195 hb196
            · exact freimanSizeNineCase204 a A ha hm hzero hstep0 hstep1 hstep2 hstep3 hstep4 hstep6 h1 h2 h3 h4 hb187 hb188 hb194 hb195
          · exact freimanSizeNineCase205 a A ha hm hzero hstep1 hstep2 hstep3 hstep4 hstep6 h1 h2 h3 h4 hb187 hb188 hb189 hb194
      · exact freimanSizeNineCase206 a A ha hm hzero hstep2 hstep3 hstep5 hstep6 h1 h2 h3 h4 hb187 hb188
    · by_cases hb197 : a 3 + a 8 = a 4 + a 7
      · by_cases hb198 : a 5 + a 8 = a 6 + a 7
        · by_cases hb199 : a 2 + a 8 = a 3 + a 6
          · by_cases hb200 : a 3 + a 7 = a 4 + a 6
            · by_cases hb201 : a 0 + a 8 = a 2 + a 5
              · exact freimanSizeNineCase207 a A hcommon hzero hbig hstep1 h1 h3 hb197 hb198 hb199 hb200 hb201
              · exact freimanSizeNineCase208 a A ha hm hzero hstep0 hstep1 hstep2 hstep3 hstep4 h1 h2 h3 hb187 hb197 hb198 hb199 hb200 hb201
            · exact freimanSizeNineCase209 a A ha hm hzero hstep0 hstep1 hstep2 hstep3 hstep4 hstep6 h1 h2 h3 hb187 hb197 hb198 hb199 hb200
          · exact freimanSizeNineCase210 a A ha hm hzero hstep2 hstep3 hstep4 h1 h2 h3 h4 hb187 hb197 hb198 hb199
        · by_cases hb202 : a 4 + a 8 = a 6 + a 7
          · by_cases hb203 : a 1 + a 5 = a 2 + a 4
            · by_cases hb204 : a 0 + a 4 = a 2 + a 3
              · by_cases hb205 : a 1 + a 8 = a 4 + a 6
                · exact freimanSizeNineCase211 a A hcommon hzero hbig hstep0 h1 h3 hb197 hb202 hb203 hb204 hb205
                · exact freimanSizeNineCase212 a A ha hm hzero hstep0 hstep1 hstep2 hstep4 hstep5 hstep6 h1 h2 h3 h4 hb187 hb197 hb202 hb203 hb204 hb205
              · exact freimanSizeNineCase213 a A ha hm hzero hstep0 hstep1 hstep2 hstep3 hstep4 hstep5 h1 h2 h3 hb187 hb197 hb202 hb203 hb204
            · exact freimanSizeNineCase214 a A ha hm hzero hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 h2 h3 h4 hb187 hb197 hb202 hb203
          · exact freimanSizeNineCase215 a A ha hm hzero hstep2 hstep3 hstep4 hstep5 hstep6 h1 h2 h3 h4 hb187 hb197 hb198 hb202
      · by_cases hb206 : a 3 + a 8 = a 5 + a 7
        · by_cases hb207 : a 1 + a 5 = a 2 + a 4
          · by_cases hb208 : a 0 + a 4 = a 2 + a 3
            · by_cases hb209 : a 1 + a 6 = a 2 + a 5
              · exact freimanSizeNineCase216 a A ha hm hzero hstep0 hstep1 hstep2 hstep4 hstep5 hstep6 h1 h2 h3 h4 hb206 hb207 hb208 hb209
              · exact freimanSizeNineCase217 a A ha hm hzero hstep0 hstep1 hstep4 hstep5 hstep6 h1 h2 h3 h4 hb206 hb207 hb208 hb209
            · exact freimanSizeNineCase218 a A ha hm hzero hstep1 hstep3 hstep5 hstep6 h1 h2 h3 h4 hb206 hb207 hb208
          · by_cases hb210 : a 3 + a 6 = a 4 + a 5
            · exact freimanSizeNineCase219 a A ha hm hzero hstep1 hstep3 hstep4 hstep5 hstep6 h1 h2 h3 h4 hb206 hb207 hb210
            · exact freimanSizeNineCase220 a A ha hm hzero hstep1 hstep3 hstep4 hstep5 hstep6 h1 h2 h3 h4 hb206 hb207 hb210
        · by_cases hb211 : a 2 + a 8 = a 5 + a 7
          · by_cases hb212 : a 1 + a 5 = a 2 + a 4
            · exact freimanSizeNineCase221 a A ha hm hzero hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 h1 h2 h3 h4 hb211 hb212
            · exact freimanSizeNineCase222 a A ha hm hzero hstep1 hstep2 hstep3 hstep4 hstep5 hstep6 h2 h3 h4 hb197 hb211 hb212
          · exact freimanSizeNineCase223 a A ha hm hzero hstep3 hstep5 hstep6 h1 h2 h3 h4 hb187 hb197 hb206 hb211
