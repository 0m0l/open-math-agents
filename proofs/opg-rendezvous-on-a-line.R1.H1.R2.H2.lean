import OMAReductions.R_opg_rendezvous_on_a_line_R1_H1_R2
import Mathlib

/-!
# Grid comparison for two robots looking for each other on a line

Step H2 of the reduction opg-rendezvous-on-a-line.R1.H1.R2. It follows the proof of inequality (B.1) in Appendix B of
Steve Alpern, Donglei Du, Qiaoming Han and Pierre Leone, The exact value of the symmetric rendezvous on the line, v2,
11 December 2026, https://github.com/Duke1968/rendezvous-line-verification/releases/tag/v2.0.0

Shortened version. A countable supremum discretizes each path. Conversely, affine
interpolation makes each walk a route. After conditioning on a common prefix, we
apply the directed bound both before and after splitting by the next bit.
-/

namespace OMA.RendezvousGrid

open MeasureTheory OMA.S_opg_rendezvous_on_a_line Set
open scoped ENNReal NNReal
noncomputable section

abbrev Walk := ℕ → Bool
abbrev Word (n : ℕ) := Fin n → Bool

/-! ### Unit-step walks -/

/-- Position after k unit steps. -/
def walk (w : Walk) (k : ℕ) : ℤ := ∑ i ∈ Finset.range k, if w i then (1 : ℤ) else -1

/-- First meeting step of two walks with orientations a and b. -/
def gh (a b : ℤ) (w₁ w₂ : Walk) : ℝ≥0∞ :=
  ⨅ k : {k : ℕ // a * walk w₁ k = 2 + b * walk w₂ k}, (k.val : ℝ≥0∞)

/-- The two parallel orders together. -/
def dir (w₁ w₂ : Walk) : ℝ≥0∞ := gh 1 1 w₁ w₂ + gh (-1) (-1) w₁ w₂

/-- The two opposite orders together. -/
def opp (w₁ w₂ : Walk) : ℝ≥0∞ := gh 1 (-1) w₁ w₂ + gh (-1) 1 w₁ w₂

def flip (w : Walk) : Walk := fun i => !w i

def sh (l : ℕ) (w : Walk) : Walk := fun i => w (l + i)

/-- Absorb the first step into the orientation. -/
def canon (w : Walk) : Walk := if w 0 = true then w else flip w

lemma walk_zero (w : Walk) : walk w 0 = 0 := by simp [walk]

lemma walk_succ (w : Walk) (k : ℕ) : walk w (k + 1) = walk w k + if w k then 1 else -1 := by
  simp [walk, Finset.sum_range_succ]

lemma walk_flip (w : Walk) (k : ℕ) : walk (flip w) k = -walk w k := by
  induction k with
  | zero => simp [walk_zero]
  | succ k ih => rw [walk_succ, walk_succ, ih, flip]; cases w k <;> simp <;> ring

lemma walk_add (w : Walk) (l k : ℕ) : walk w (l + k) = walk w l + walk (sh l w) k := by
  induction k with
  | zero => simp [walk_zero]
  | succ k ih => rw [← add_assoc, walk_succ, walk_succ, ih, sh]; ring

lemma walk_congr {w₁ w₂ : Walk} {k : ℕ} (h : ∀ i < k, w₁ i = w₂ i) : walk w₁ k = walk w₂ k := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Finset.mem_range.1 hi)]

lemma walk_bound (w : Walk) (k : ℕ) : -(k : ℤ) ≤ walk w k ∧ walk w k ≤ k := by
  induction k with
  | zero => simp [walk_zero]
  | succ k ih => rw [walk_succ]; cases w k <;> simp <;> omega

lemma walk_diff (w : Walk) {i j : ℕ} (h : i ≤ j) :
    -(j - (i : ℤ)) ≤ walk w j - walk w i ∧ walk w j - walk w i ≤ j - (i : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [walk_add, add_sub_cancel_left, Nat.cast_add, add_sub_cancel_left]
  exact walk_bound (sh i w) m

lemma gh_le {a b : ℤ} {w₁ w₂ : Walk} {k : ℕ} (h : a * walk w₁ k = 2 + b * walk w₂ k) :
    gh a b w₁ w₂ ≤ k :=
  iInf_le (fun k : {k : ℕ // a * walk w₁ k = 2 + b * walk w₂ k} => (k.val : ℝ≥0∞)) ⟨k, h⟩

lemma gh_flip_left (a b : ℤ) (w₁ w₂ : Walk) : gh a b (flip w₁) w₂ = gh (-a) b w₁ w₂ := by
  simp only [gh, iInf_subtype, walk_flip, mul_neg, neg_mul]

lemma gh_flip_right (a b : ℤ) (w₁ w₂ : Walk) : gh a b w₁ (flip w₂) = gh a (-b) w₁ w₂ := by
  simp only [gh, iInf_subtype, walk_flip, mul_neg, neg_mul]

lemma canon_zero (w : Walk) : canon w 0 = true := by
  cases h : w 0 <;> simp [canon, flip, h]

lemma sum_canon (w₁ w₂ : Walk) :
    dir (canon w₁) (canon w₂) + opp (canon w₁) (canon w₂) = dir w₁ w₂ + opp w₁ w₂ := by
  unfold canon dir opp
  split_ifs <;> simp only [gh_flip_left, gh_flip_right, neg_neg] <;> ac_rfl

/-! ### From continuous paths to unit steps -/

-- In the rotated coordinates both components increase and their sum is time.
-- The staircase here uses a countable supremum to fill any skipped diagonals.
-- Related construction: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/opg-rendezvous-on-a-line.R1.H1.R1.lean

def rotU (s : Route) (t : ℝ≥0) : ℝ := ((t : ℝ) + s.val t) / 2
def rotV (s : Route) (t : ℝ≥0) : ℝ := ((t : ℝ) - s.val t) / 2

lemma rotUV_sum (s : Route) (t : ℝ≥0) : rotU s t + rotV s t = (t : ℝ) := by
  unfold rotU rotV
  ring

lemma rotUV_mono (s : Route) {t₁ t₂ : ℝ≥0} (hle : t₁ ≤ t₂) :
    rotU s t₁ ≤ rotU s t₂ ∧ rotV s t₁ ≤ rotV s t₂ := by
  have habs : |s.val t₂ - s.val t₁| ≤ |(t₂ : ℝ) - (t₁ : ℝ)| := by
    simpa [Real.dist_eq, NNReal.dist_eq] using s.prop.2.dist_le_mul t₂ t₁
  rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hle)), abs_le] at habs
  unfold rotU rotV
  constructor <;> linarith only [habs.1, habs.2]

lemma rotU_nonneg (s : Route) (t : ℝ≥0) : 0 ≤ rotU s t := by
  simpa [rotU, s.prop.1] using (rotUV_mono s (show (0 : ℝ≥0) ≤ t from bot_le)).1

lemma rotV_nonneg (s : Route) (t : ℝ≥0) : 0 ≤ rotV s t := by
  simpa [rotV, s.prop.1] using (rotUV_mono s (show (0 : ℝ≥0) ≤ t from bot_le)).2

/-- Each observed cell gives a candidate which increases by zero or one per step.
Taking the supremum preserves this and uses only countably many evaluations. -/
def gridTerm (s : Route) (k : ℕ) (q : ℚ≥0) : ℕ :=
  min ⌊rotU s (q : ℝ≥0)⌋₊ (k - ⌊rotV s (q : ℝ≥0)⌋₊)

def gridU (s : Route) (k : ℕ) : ℕ := ⨆ q : ℚ≥0, gridTerm s k q

lemma gridTerm_le (s : Route) (k : ℕ) (q : ℚ≥0) : gridTerm s k q ≤ gridU s k := by
  refine le_ciSup (f := gridTerm s k) ⟨k, ?_⟩ q
  rintro _ ⟨p, rfl⟩
  exact (min_le_right _ _).trans (Nat.sub_le _ _)

lemma hgridU_step (s : Route) (k : ℕ) :
    gridU s k ≤ gridU s (k + 1) ∧ gridU s (k + 1) ≤ gridU s k + 1 := by
  constructor
  · refine ciSup_le fun q => le_trans ?_ (gridTerm_le s (k + 1) q)
    exact min_le_min le_rfl (Nat.sub_le_sub_right (Nat.le_succ k) _)
  · refine ciSup_le fun q => le_trans ?_ (Nat.succ_le_succ (gridTerm_le s k q))
    unfold gridTerm
    omega

/-- On the diagonal of an observed cell the supremum recovers its first coordinate.
Earlier times bound the first coordinate, later times bound the second.
For the reverse inequality choose a rational time before the next increase of ⌊V⌋. -/
lemma hgridU_eq_of_hitsCell {s : Route} {a b : ℕ}
    (h : ∃ t : ℝ≥0, ⌊rotU s t⌋₊ = a ∧ ⌊rotV s t⌋₊ = b) : gridU s (a + b) = a := by
  obtain ⟨t, ha, hb⟩ := h
  apply le_antisymm
  · refine ciSup_le fun q => ?_
    rcases le_total (q : ℝ≥0) t with hqt | htq
    · exact (min_le_left _ _).trans ((Nat.floor_mono (rotUV_mono s hqt).1).trans_eq ha)
    · have hq : b ≤ ⌊rotV s (q : ℝ≥0)⌋₊ := hb ▸ Nat.floor_mono (rotUV_mono s htq).2
      unfold gridTerm
      omega
  · have hv : rotV s t < (b : ℝ) + 1 := by rw [← hb]; exact Nat.lt_floor_add_one _
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
      (show (t : ℝ) < rotU s t + ((b : ℝ) + 1) by linarith only [rotUV_sum s t, hv])
    have hq0 : (0 : ℚ) ≤ q := by
      have : (0 : ℝ) ≤ (q : ℝ) := le_trans t.coe_nonneg hq1.le
      exact_mod_cast this
    let r : ℚ≥0 := ⟨q, hq0⟩
    have hr : ((r : ℝ≥0) : ℝ) = (q : ℝ) := rfl
    have htr : t ≤ (r : ℝ≥0) := by rw [← NNReal.coe_le_coe, hr]; exact hq1.le
    have hu := (rotUV_mono s htr).1
    have hv' : ⌊rotV s (r : ℝ≥0)⌋₊ ≤ b := by
      apply Nat.le_of_lt_succ
      refine (Nat.floor_lt (rotV_nonneg s _)).mpr ?_
      rw [Nat.cast_succ]
      linarith only [rotUV_sum s (r : ℝ≥0), hr, hq2, hu]
    refine le_trans ?_ (gridTerm_le s (a + b) r)
    exact le_min (ha ▸ Nat.floor_mono hu) (by omega)

def gridBits (s : Route) (k : ℕ) : Bool := decide (gridU s (k + 1) = gridU s k + 1)

lemma hwalk_eq (s : Route) (k : ℕ) :
    walk (gridBits s) k = 2 * (gridU s k : ℤ) - k := by
  induction k with
  | zero =>
    have hz : gridU s 0 = 0 := Nat.eq_zero_of_le_zero (ciSup_le fun q => by simp [gridTerm])
    simp [walk_zero, hz]
  | succ k ih =>
    obtain ⟨h₁, h₂⟩ := hgridU_step s k
    simp only [walk_succ, ih, gridBits, decide_eq_true_eq]
    split <;> omega

lemma measurable_gridBits :
    let _ : MeasurableSpace Route := borel Route
    Measurable gridBits := by
  intro _
  have _ : BorelSpace Route := ⟨rfl⟩
  have hm : ∀ k : ℕ, Measurable (fun s : Route => gridU s k) := by
    intro k
    refine Measurable.iSup (f := fun q : ℚ≥0 => fun s : Route => gridTerm s k q) fun q => ?_
    have hu : Continuous (fun s : Route => rotU s (q : ℝ≥0)) :=
      (continuous_const.add ((continuous_eval_const (q : ℝ≥0)).comp continuous_subtype_val)).div_const 2
    have hv : Continuous (fun s : Route => rotV s (q : ℝ≥0)) :=
      (continuous_const.sub ((continuous_eval_const (q : ℝ≥0)).comp continuous_subtype_val)).div_const 2
    exact (measurable_of_countable (fun p : ℕ × ℕ => min p.1 (k - p.2))).comp
      ((Nat.measurable_floor.comp hu.measurable).prodMk (Nat.measurable_floor.comp hv.measurable))
  exact measurable_pi_lambda _ fun k =>
    (measurable_of_countable (fun p : ℕ × ℕ => decide (p.1 = p.2 + 1))).comp
      ((hm (k + 1)).prodMk (hm k))


/-- Reversing the orientation interchanges the two rotated coordinates. -/
def axis (a : ℤ) (s : Route) (t : ℝ≥0) : ℝ :=
  ((t : ℝ) + (a : ℝ) * s.val t) / 2

lemma walk_at_cell (s : Route) (t : ℝ≥0) :
    walk (gridBits s) (⌊rotU s t⌋₊ + ⌊rotV s t⌋₊) =
      (⌊rotU s t⌋₊ : ℤ) - (⌊rotV s t⌋₊ : ℤ) := by
  have h : gridU s (⌊rotU s t⌋₊ + ⌊rotV s t⌋₊) = ⌊rotU s t⌋₊ :=
    hgridU_eq_of_hitsCell ⟨t, rfl, rfl⟩
  rw [hwalk_eq, h]
  omega

lemma oriented_walk {a : ℤ} (ha : a = 1 ∨ a = -1) (s : Route) (t : ℝ≥0) :
    0 ≤ axis a s t ∧ 0 ≤ axis (-a) s t ∧
    a * walk (gridBits s) (⌊axis a s t⌋₊ + ⌊axis (-a) s t⌋₊) =
      (⌊axis a s t⌋₊ : ℤ) - (⌊axis (-a) s t⌋₊ : ℤ) := by
  have hu : axis 1 s t = rotU s t := by simp [axis, rotU]
  have hv : axis (-1) s t = rotV s t := by simp [axis, rotV, sub_eq_add_neg]
  rcases ha with rfl | rfl
  · rw [hu, hv, one_mul]
    exact ⟨rotU_nonneg s t, rotV_nonneg s t, walk_at_cell s t⟩
  · rw [neg_neg, hu, hv, neg_one_mul, Nat.add_comm, walk_at_cell, neg_sub]
    exact ⟨rotV_nonneg s t, rotU_nonneg s t, rfl⟩

/-- At a meeting the two forward coordinates differ by one, and the two
backward coordinates differ by one in the other direction. Taking floors
therefore puts both walks on the same diagonal, two units apart. -/
lemma grid_hit {a b : ℤ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (f g : Route) :
    gh a b (gridBits f) (gridBits g) ≤ firstHit (a : ℝ) (b : ℝ) f g := by
  refine le_iInf fun ⟨t, ht⟩ => ?_
  obtain ⟨huf, hvf, wf⟩ := oriented_walk ha f t
  obtain ⟨hug, _, wg⟩ := oriented_walk hb g t
  have hu : ⌊axis a f t⌋₊ = ⌊axis b g t⌋₊ + 1 := by
    rw [show axis a f t = axis b g t + 1 by unfold axis; linarith only [ht],
      Nat.floor_add_one hug]
  have hv : ⌊axis (-b) g t⌋₊ = ⌊axis (-a) f t⌋₊ + 1 := by
    rw [show axis (-b) g t = axis (-a) f t + 1 by
          unfold axis; push_cast; linarith only [ht], Nat.floor_add_one hvf]
  let k := ⌊axis a f t⌋₊ + ⌊axis (-a) f t⌋₊
  have hdiag : ⌊axis b g t⌋₊ + ⌊axis (-b) g t⌋₊ = k := by omega
  rw [hdiag] at wg
  have hmeet : a * walk (gridBits f) k = 2 + b * walk (gridBits g) k := by
    rw [wf, wg]
    omega
  have htime : (k : ℝ) ≤ t := by
    have hsum : axis a f t + axis (-a) f t = (t : ℝ) := by
      unfold axis; push_cast; ring
    dsimp only [k]
    rw [Nat.cast_add]
    exact (add_le_add (Nat.floor_le huf) (Nat.floor_le hvf)).trans_eq hsum
  exact (gh_le hmeet).trans (by exact_mod_cast (show (k : ℝ≥0) ≤ t by exact_mod_cast htime))

lemma grid_mean (f g : Route) :
    (dir (gridBits f) (gridBits g) + opp (gridBits f) (gridBits g)) / 4 ≤ orientationMean f g := by
  have pp := grid_hit (a := 1) (b := 1) (Or.inl rfl) (Or.inl rfl) f g
  have pn := grid_hit (a := 1) (b := -1) (Or.inl rfl) (Or.inr rfl) f g
  have np := grid_hit (a := -1) (b := 1) (Or.inr rfl) (Or.inl rfl) f g
  have nn := grid_hit (a := -1) (b := -1) (Or.inr rfl) (Or.inr rfl) f g
  push_cast at pp pn np nn
  unfold dir opp orientationMean
  refine ENNReal.div_le_div_right (le_trans (le_of_eq ?_)
    (add_le_add (add_le_add (add_le_add pp pn) np) nn)) 4
  ac_rfl

/-! ### Continuation after a common prefix -/

/-- After l common steps the parallel orders start afresh. -/
lemma gh_shift {a : ℤ} {l : ℕ} {w₁ w₂ : Walk} (h : ∀ i < l, w₁ i = w₂ i) :
    (l : ℝ≥0∞) + gh a a (sh l w₁) (sh l w₂) ≤ gh a a w₁ w₂ := by
  refine le_iInf fun ⟨k, hk⟩ => ?_
  rcases le_or_gt l k with hlk | hlt
  case inr =>
    rw [walk_congr (fun i hi => h i (hi.trans hlt))] at hk
    omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hlk
  rw [walk_add, walk_add, walk_congr h, mul_add, mul_add] at hk
  rw [Nat.cast_add]
  exact add_le_add le_rfl (gh_le (by omega))

lemma dir_shift {l : ℕ} {w₁ w₂ : Walk} (h : ∀ i < l, w₁ i = w₂ i) :
    (2 * l : ℝ≥0∞) + dir (sh l w₁) (sh l w₂) ≤ dir w₁ w₂ := by
  rw [two_mul, dir, add_add_add_comm]
  exact add_le_add (gh_shift h) (gh_shift h)

/-- For either order the first hit takes at least one step. The two
target differences are four units apart and the relative speed is at
most two, so the two hits are at least two steps apart. -/
lemma dir_lower (w₁ w₂ : Walk) : (4 : ℝ≥0∞) ≤ dir w₁ w₂ := by
  unfold dir gh
  rw [ENNReal.iInf_add]
  refine le_iInf fun ⟨k, hk⟩ => ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun ⟨l, hl⟩ => ?_
  simp only [one_mul, neg_one_mul] at hk hl
  have hk0 := walk_bound w₁ k
  have hk1 := walk_bound w₂ k
  have hl0 := walk_bound w₁ l
  have hl1 := walk_bound w₂ l
  have h : 4 ≤ k + l := by
    rcases le_total k l with h | h <;> have h₁ := walk_diff w₁ h <;> have h₂ := walk_diff w₂ h <;> omega
  exact_mod_cast h

/-! ### Measurability -/

lemma measurable_sh (l : ℕ) : Measurable (sh l) := measurable_pi_lambda _ fun i => measurable_pi_apply (l + i)

lemma measurable_canon : Measurable canon := by
  have h0 : MeasurableSet {w : Walk | w 0 = true} :=
    (measurable_pi_apply (X := fun _ : ℕ => Bool) 0) (measurableSet_singleton true)
  have hf : Measurable flip :=
    measurable_pi_lambda _ fun i => (measurable_of_countable (fun b : Bool => !b)).comp (measurable_pi_apply i)
  exact Measurable.ite h0 measurable_id hf

/-! ### A walk as a robot path -/

/-- Affine interpolation on the interval starting at n. -/
def segment (w : Walk) (n : ℕ) (t : ℝ) : ℝ :=
  walk w n + (if w n then 1 else -1 : ℝ) * (t - n)

def pathVal (w : Walk) (t : ℝ≥0) : ℝ := segment w ⌊(t : ℝ)⌋₊ t

lemma pathVal_nat (w : Walk) (k : ℕ) : pathVal w (k : ℝ≥0) = walk w k := by
  simp [pathVal, segment]

lemma segment_dist (w : Walk) (n : ℕ) (s t : ℝ) :
    |segment w n s - segment w n t| = |s - t| := by
  unfold segment
  rw [add_sub_add_left_eq_sub, ← mul_sub, sub_sub_sub_cancel_right, abs_mul]
  cases w n <;> simp

lemma path_lip (w : Walk) : LipschitzWith 1 (pathVal w) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  wlog h : s ≤ t generalizing s t
  · rw [dist_comm, dist_comm s]
    exact this t s (le_of_not_ge h)
  rw [NNReal.coe_one, one_mul, Real.dist_eq, NNReal.dist_eq]
  let i := ⌊(s : ℝ)⌋₊
  let j := ⌊(t : ℝ)⌋₊
  change |segment w i s - segment w j t| ≤ _
  rcases (Nat.floor_mono (NNReal.coe_le_coe.mpr h)).eq_or_lt with he | hl
  · exact le_of_eq (by rw [show i = j from he, segment_dist])
  have endpt : segment w i (i + 1) = walk w (i + 1) := by
    rw [walk_succ]; cases hb : w i <;> simp [segment, hb]
  have first := segment_dist w i s (i + 1)
  have last := segment_dist w j j t
  rw [endpt, abs_of_nonpos (sub_nonpos.mpr (Nat.lt_floor_add_one (s : ℝ)).le)] at first
  rw [show segment w j j = walk w j by simp [segment],
      abs_of_nonpos (sub_nonpos.mpr (Nat.floor_le t.coe_nonneg))] at last
  have mid : |(walk w (i+1) : ℝ) - walk w j| ≤ (j : ℝ) - ↑(i+1 : ℕ) := by
    rw [abs_sub_comm]; exact_mod_cast abs_le.mpr (walk_diff w (show i + 1 ≤ j from hl))
  rw [Nat.cast_add, Nat.cast_one] at mid
  exact (abs_sub_le _ (walk w (i+1) : ℝ) _).trans (by
    refine le_trans (add_le_add first.le ((abs_sub_le _ (walk w j : ℝ) _).trans
      (add_le_add mid last.le))) ?_
    exact le_trans (by linarith : _ ≤ -((s : ℝ) - t)) (neg_le_abs _))

def toRoute (w : Walk) : Route :=
  ⟨⟨pathVal w, (path_lip w).continuous⟩, by simpa [walk_zero] using pathVal_nat w 0, path_lip w⟩

lemma continuous_toRoute : Continuous toRoute := by
  apply Continuous.subtype_mk
  refine ContinuousMap.continuous_of_continuous_uncurry _
    (continuous_prod_of_continuous_lipschitzWith' (fun p : Walk × ℝ≥0 => pathVal p.1 p.2)
      1 path_lip ?_)
  intro t
  have step (i : ℕ) : Continuous fun w : Walk => if w i then (1 : ℝ) else -1 :=
    (continuous_of_discreteTopology (f := fun b : Bool => if b then (1 : ℝ) else -1)).comp
      (continuous_apply i)
  simp only [pathVal, segment, walk, Int.cast_sum, apply_ite Int.cast, Int.cast_one, Int.cast_neg]
  exact (continuous_finsetSum (Finset.range ⌊(t : ℝ)⌋₊) fun i _ => step i).add
    ((step ⌊(t : ℝ)⌋₊).mul continuous_const)

lemma firstHit_toRoute (a b : ℤ) (w₁ w₂ : Walk) :
    firstHit (a : ℝ) (b : ℝ) (toRoute w₁) (toRoute w₂) ≤ gh a b w₁ w₂ := by
  refine le_iInf fun ⟨k, hk⟩ => ?_
  have h : (a : ℝ) * (toRoute w₁).val (k : ℝ≥0) = 2 + (b : ℝ) * (toRoute w₂).val (k : ℝ≥0) := by
    show (a : ℝ) * pathVal w₁ k = 2 + (b : ℝ) * pathVal w₂ k
    rw [pathVal_nat, pathVal_nat]
    exact_mod_cast hk
  refine (iInf_le (fun t : {t : ℝ≥0 // (a : ℝ) * (toRoute w₁).val t = 2 + (b : ℝ) * (toRoute w₂).val t} =>
    (t.val : ℝ≥0∞)) ⟨(k : ℝ≥0), h⟩).trans ?_
  simp

/-! ### The directed price for a common prefix -/

/-- The hypothesis on the directed game: the mean of the two parallel orders is at least D. -/
def Price (D : ℝ) : Prop :=
  let _ : MeasurableSpace Route := borel Route
  ∀ ν : Measure Route, IsProbabilityMeasure ν → ENNReal.ofReal D ≤
    ∫⁻ z : Route × Route, (firstHit 1 1 z.1 z.2 + firstHit (-1) (-1) z.1 z.2) / 2 ∂(ν.prod ν)

lemma price_prob {D : ℝ} (hD : Price D) (ρ : Measure Walk) [IsProbabilityMeasure ρ] :
    2 * ENNReal.ofReal D ≤ ∫⁻ z, dir z.1 z.2 ∂(ρ.prod ρ) := by
  let _ : MeasurableSpace Route := borel Route
  have : BorelSpace Route := ⟨rfl⟩
  have hm : Measurable toRoute := continuous_toRoute.measurable
  have h1 := hD (ρ.map toRoute) (Measure.isProbabilityMeasure_map hm.aemeasurable)
  rw [Measure.map_prod_map ρ ρ hm hm] at h1
  have h2 := h1.trans (lintegral_map_le _ _)
  refine (mul_le_mul_right h2 2).trans ((lintegral_const_mul_le _ _).trans (lintegral_mono ?_))
  intro z
  beta_reduce
  rw [ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
  have a1 := firstHit_toRoute 1 1 z.1 z.2
  have a2 := firstHit_toRoute (-1) (-1) z.1 z.2
  push_cast at a1 a2
  exact add_le_add a1 a2

lemma price_finite {D : ℝ} (hD : Price D) (ρ : Measure Walk) [IsFiniteMeasure ρ] :
    2 * ENNReal.ofReal D * (ρ univ * ρ univ) ≤ ∫⁻ z, dir z.1 z.2 ∂(ρ.prod ρ) := by
  rcases eq_or_ne (ρ univ) 0 with h0 | h0
  · simp [h0]
  have ht : ρ univ ≠ ⊤ := measure_ne_top _ _
  set c := (ρ univ)⁻¹ with hc
  have hct : c ≠ ⊤ := ENNReal.inv_ne_top.2 h0
  have : IsProbabilityMeasure (c • ρ) := ⟨by
    rw [Measure.smul_apply, smul_eq_mul, hc, ENNReal.inv_mul_cancel h0 ht]⟩
  have h1 := price_prob hD (c • ρ)
  have : SFinite (c • ρ) := inferInstance
  rw [Measure.prod_smul_left, Measure.prod_smul_right, lintegral_smul_measure, lintegral_smul_measure,
    smul_eq_mul, smul_eq_mul] at h1
  calc 2 * ENNReal.ofReal D * (ρ univ * ρ univ)
      ≤ (c * (c * ∫⁻ z, dir z.1 z.2 ∂(ρ.prod ρ))) * (ρ univ * ρ univ) := by gcongr
    _ = (c * ρ univ) * (c * ρ univ) * ∫⁻ z, dir z.1 z.2 ∂(ρ.prod ρ) := by ring
    _ = _ := by rw [hc, ENNReal.inv_mul_cancel h0 ht, one_mul, one_mul]

variable {X : Type*} [MeasurableSpace X]

/-- Two draws from a class with l common first steps. -/
lemma class_low {D : ℝ} (hD : Price D) (κ : Measure X) [IsFiniteMeasure κ] {Φ : X → Walk} (hΦ : Measurable Φ)
    {A : Set X} (hA : MeasurableSet A) {l : ℕ} (hl : ∀ x ∈ A, ∀ y ∈ A, ∀ i < l, Φ x i = Φ y i) :
    (2 * l + 2 * ENNReal.ofReal D) * (κ A * κ A) ≤ ∫⁻ z in A ×ˢ A, dir (Φ z.1) (Φ z.2) ∂(κ.prod κ) := by
  have hm : Measurable fun x => sh l (Φ x) := (measurable_sh l).comp hΦ
  set ρ := (κ.restrict A).map fun x => sh l (Φ x) with hρ
  have hu : ρ univ = κ A := by
    rw [hρ, Measure.map_apply hm MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ]
  have h1 := price_finite hD ρ
  rw [hu, hρ, Measure.map_prod_map _ _ hm hm, Measure.prod_restrict] at h1
  have h2 := h1.trans (lintegral_map_le _ _)
  rw [add_mul, ← Measure.prod_prod, ← setLIntegral_const]
  refine (add_le_add le_rfl ?_).trans ((le_lintegral_add _ _).trans
    (setLIntegral_mono' (hA.prod hA) fun z hz => dir_shift (hl z.1 hz.1 z.2 hz.2)))
  rw [Measure.prod_prod]
  exact h2

/-- The same class, split by the next step. -/
lemma class_split {D : ℝ} (hD : Price D) (κ : Measure X) [IsFiniteMeasure κ] {Φ : X → Walk} (hΦ : Measurable Φ)
    {A : Set X} (hA : MeasurableSet A) {l : ℕ} (hl : ∀ x ∈ A, ∀ y ∈ A, ∀ i < l, Φ x i = Φ y i) :
    let A₁ := A ∩ {x | Φ x l = true}
    let A₀ := A ∩ {x | Φ x l = false}
    (2 * (l + 1 : ℕ) + 2 * ENNReal.ofReal D) * (κ A₁ * κ A₁) +
      (2 * (l + 1 : ℕ) + 2 * ENNReal.ofReal D) * (κ A₀ * κ A₀) + 2 * ((2 * l + 4) * (κ A₁ * κ A₀)) ≤
      ∫⁻ z in A ×ˢ A, dir (Φ z.1) (Φ z.2) ∂(κ.prod κ) := by
  intro A₁ A₀
  have hb : ∀ b : Bool, MeasurableSet {x | Φ x l = b} := fun b =>
    ((measurable_pi_apply (X := fun _ : ℕ => Bool) l).comp hΦ) (measurableSet_singleton b)
  let B (b : Bool) := A ∩ {x | Φ x l = b}
  have hB (b) : MeasurableSet (B b) := hA.inter (hb b)
  have hpart : κ.restrict A = κ.restrict A₁ + κ.restrict A₀ := by
    rw [show A₀ = A \ {x | Φ x l = true} by
      ext; simp only [A₀, mem_inter_iff, mem_sdiff, mem_ofPred_eq, Bool.not_eq_true]]
    exact (Measure.restrict_inter_add_sdiff A (hb true)).symm
  have same (b) : ∀ x ∈ B b, ∀ y ∈ B b, ∀ i < l + 1, Φ x i = Φ y i := by
    intro x hx y hy i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
    · exact hl x hx.1 y hy.1 i h
    · rw [hx.2, hy.2]
  have cross (b c) : (2 * l + 4) * (κ (B b) * κ (B c)) ≤
      ∫⁻ z in B b ×ˢ B c, dir (Φ z.1) (Φ z.2) ∂(κ.prod κ) := by
    rw [← Measure.prod_prod, ← setLIntegral_const]
    exact setLIntegral_mono' ((hB b).prod (hB c)) fun z hz =>
      (add_le_add le_rfl (dir_lower _ _)).trans (dir_shift (hl z.1 hz.1.1 z.2 hz.2.1))
  have diag (b) := class_low hD κ hΦ (hB b) (l := l + 1) (same b)
  -- Expand the restricted product measure into its four rectangles.
  rw [← Measure.prod_restrict, hpart, Measure.add_prod, Measure.prod_add, Measure.prod_add]
  simp only [lintegral_add_measure, Measure.prod_restrict]
  refine le_trans (le_of_eq ?_) (add_le_add (add_le_add (diag true) (cross true false))
    (add_le_add (cross false true) (diag false)))
  dsimp only [B, A₁, A₀]
  ring

/-! ### Meeting times cut off after n steps -/

/-- Position of a finite word after k steps. -/
def pos {n : ℕ} (w : Word n) (k : ℕ) : ℤ := ∑ a : Fin n, if a.val < k then (if w a then 1 else -1) else 0

def hit {n : ℕ} (a b : ℤ) (x y : Word n) : ℝ :=
  let gap (k : ℕ) := 2 + b * pos y k - a * pos x k
  Finset.univ.inf' Finset.univ_nonempty fun k : Fin (n + 1) =>
    if gap k.val = 0 then (k.val : ℝ) else n + (|gap n| : ℝ) / 2

def word (n : ℕ) (w : Walk) : Word n := fun i => w i

lemma pos_word {n k : ℕ} (hk : k ≤ n) (w : Walk) : pos (word n w) k = walk w k := by
  unfold pos walk word
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then (if w i then (1 : ℤ) else -1) else 0) n, ← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

lemma hit_le {n : ℕ} {a b : ℤ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (w₁ w₂ : Walk) :
    ENNReal.ofReal (hit a b (word n w₁) (word n w₂)) ≤ gh a b w₁ w₂ := by
  refine le_iInf fun ⟨k, hk⟩ => ?_
  have key : hit a b (word n w₁) (word n w₂) ≤ k := by
    unfold hit
    rcases le_or_gt k n with hkn | hkn
    · refine (Finset.inf'_le _ (Finset.mem_univ (⟨k, Nat.lt_succ_of_le hkn⟩ : Fin (n + 1)))).trans ?_
      rw [if_pos]
      show 2 + b * pos (word n w₂) k - a * pos (word n w₁) k = 0
      rw [pos_word hkn, pos_word hkn]
      exact sub_eq_zero.mpr hk.symm
    · refine (Finset.inf'_le _ (Finset.mem_univ (Fin.last n))).trans ?_
      split_ifs
      · exact Nat.cast_le.mpr hkn.le
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkn.le
        rw [walk_add, walk_add, mul_add, mul_add] at hk
        have bound {s : ℤ} (hs : s = 1 ∨ s = -1) (w : Walk) :
            |s * walk w m| ≤ m := by
          rcases hs with rfl | rfl <;> simpa using (abs_le.mpr (walk_bound w m))
        have h1 : |2 + b * walk w₂ n - a * walk w₁ n| ≤ 2 * m := by
          have b1 := abs_le.mp (bound ha (sh n w₁))
          have b2 := abs_le.mp (bound hb (sh n w₂))
          rw [abs_le]
          omega
        have h2 : |((2 + b * walk w₂ n - a * walk w₁ n : ℤ) : ℝ)| ≤ 2 * m := by exact_mod_cast h1
        beta_reduce
        rw [pos_word le_rfl, pos_word le_rfl, Nat.cast_add]
        exact add_le_add le_rfl ((div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (h2.trans_eq (mul_comm _ _)))
  calc ENNReal.ofReal (hit a b (word n w₁) (word n w₂)) ≤ ENNReal.ofReal (k : ℝ) := ENNReal.ofReal_le_ofReal key
    _ = k := ENNReal.ofReal_natCast k

/-! ### The finite sums -/

lemma sum_fiber {W ι : Type*} [Fintype W] [Fintype ι] [DecidableEq ι] (f : W → ι) (m : W → ℝ) (G : ι → ℝ) :
    ∑ i, (∑ x, if f x = i then m x else 0) * G i = ∑ x, m x * G (f x) := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

/-- Exchangeability lets us sum a single row of the price test, without assuming
that either of the two kernels is symmetric. -/
lemma sum_symmetrized {W : Type*} [Fintype W] (m : W → ℝ) (k c : W → W → ℝ) :
    ∑ x, ∑ y, m x * m y * ((k x y + k y x) / 2 + (c x y + c y x) / 4) =
      ∑ x, ∑ y, m x * m y * (k x y + c x y / 2) := by
  let r (x y : W) := m x * m y * (k x y + c x y / 2)
  have sw : ∑ x, ∑ y, r y x = ∑ x, ∑ y, r x y := by rw [Finset.sum_comm]
  calc _ = (∑ x, ∑ y, (r x y + r y x)) / 2 := by
            simp_rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            dsimp only [r]
            ring
    _ = _ := by
      simp_rw [Finset.sum_add_distrib]
      rw [sw, add_self_div_two]

lemma finite_sums {W ι : Type*} [Fintype W] [Fintype ι] [DecidableEq ι] (f : W → ι) (m : W → ℝ) (hm : ∀ x, 0 ≤ m x)
    (good : W → Prop) (hgood : ∀ x, ¬ good x → m x = 0) (bit : W → Bool) (len : ι → ℝ) (D : ℝ)
    (K U V : Matrix ι ι ℝ) (hh pp : W → W → ℝ) (p q : ι → ℝ)
    (hp : ∀ i, p i = ∑ x, if f x = i then m x else 0)
    (hq1 : ∀ i, q i * p i = ∑ x, if f x = i then (if bit x then m x else 0) else 0)
    (test : ∀ x y, good x → good y →
      let cost (a b : ι) (w : W) := (if bit w then V a b else U a b) / (3/16) - U a b - V a b
      (K (f x) (f y) + K (f y) (f x)) / 2 + (cost (f x) (f y) x + cost (f y) (f x) y) / 4 ≤
        hh x y / 4 + if f x = f y then (len (f x) + D) / 2 else pp x y / 4) (H : ι → ℝ) :
    ∑ i, (p i * (∑ j, K i j * p j) + (p i ^ 2 * H i +
        p i * (((1 - q i) * (∑ j, U i j * p j) + q i * (∑ j, V i j * p j)) / (3/16)
          - (∑ j, U i j * p j) - (∑ j, V i j * p j))) / 2) ≤
      (∑ x, ∑ y, m x * m y * (hh x y + if f x = f y then 0 else pp x y)) / 4 +
        ∑ i, p i ^ 2 * (len i + D + H i) / 2 := by
  let cost (a b : ι) (w : W) : ℝ := (if bit w then V a b else U a b) / (3/16) - U a b - V a b
  set u : ι → ℝ := fun i => ∑ j, U i j * p j with hu
  set v : ι → ℝ := fun i => ∑ j, V i j * p j with hv
  have fib : ∀ G : ι → ℝ, ∑ i, p i * G i = ∑ x, m x * G (f x) := fun G => by
    rw [← sum_fiber f m G]; simp_rw [hp]
  have t1 : ∑ x, ∑ y, m x * m y * (hh x y / 4 + if f x = f y then (len (f x) + D) / 2 else pp x y / 4) =
      (∑ x, ∑ y, m x * m y * (hh x y + if f x = f y then 0 else pp x y)) / 4 + ∑ i, p i * (p i * ((len i + D) / 2)) := by
    rw [fib (fun i => p i * ((len i + D) / 2)), Finset.sum_div, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    have h1 : p (f x) = ∑ y, if f x = f y then m y else 0 := by
      rw [hp]; apply Finset.sum_congr rfl; intro y _; simp only [eq_comm]
    rw [h1, Finset.sum_div, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    split_ifs <;> ring

  -- Integrate the second word first. The first word then contributes a base
  -- price plus one correction when its next bit is true.
  let price (i : ι) (t : ℝ) := (∑ j, K i j * p j) + (t / (3/16) - u i - v i) / 2
  let base (i : ι) := price i (u i)
  let delta (i : ι) := price i (v i) - price i (u i)
  have eval (i : ι) (M : Matrix ι ι ℝ) :
      ∑ j, p j * (K i j + (M i j / (3/16) - U i j - V i j) / 2) =
        price i (∑ j, M i j * p j) := by
    dsimp only [price, u, v]
    rw [Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      Finset.sum_div, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _; ring
  have row (x : W) : ∑ y, m x * m y * (K (f x) (f y) + cost (f x) (f y) x / 2) =
      m x * base (f x) + (if bit x then m x else 0) * delta (f x) := by
    simp_rw [mul_assoc (m x)]
    rw [← Finset.mul_sum, ← fib (fun j => K (f x) j + cost (f x) j x / 2)]
    dsimp only [cost, base, delta]
    cases bit x <;> simp only [Bool.false_eq_true, if_true, if_false, zero_mul, add_zero]
    · exact congrArg (fun z => m x * z) (eval (f x) U)
    · rw [eval (f x) V, ← mul_add, add_comm (price _ _), sub_add_cancel]
  have fd := sum_fiber f (fun x => if bit x then m x else 0) delta
  simp_rw [← hq1] at fd
  have main : ∑ x, ∑ y, m x * m y * ((K (f x) (f y) + K (f y) (f x)) / 2 + (cost (f x) (f y) x + cost (f y) (f x) y) / 4) ≤
      ∑ x, ∑ y, m x * m y * (hh x y / 4 + if f x = f y then (len (f x) + D) / 2 else pp x y / 4) := by
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    by_cases hx : good x
    · by_cases hy : good y
      · exact mul_le_mul_of_nonneg_left (test x y hx hy) (mul_nonneg (hm x) (hm y))
      · rw [hgood y hy]; simp
    · rw [hgood x hx]; simp
  rw [sum_symmetrized m (fun x y => K (f x) (f y)) (fun x y => cost (f x) (f y) x), t1] at main
  simp_rw [row] at main
  rw [Finset.sum_add_distrib, ← fib base, ← fd, ← Finset.sum_add_distrib] at main
  refine le_trans (le_of_eq ?_) ((add_le_add main (le_refl (∑ i, p i ^ 2 * H i / 2))).trans (le_of_eq ?_))
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [base, delta, price, u, v]
    ring
  · rw [add_assoc, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl; intro i _; ring


/-! ### Assembly -/

/-- Upper bounds for individual terms also bound the positive part of their sum. -/
lemma sum_bound {α : Type*} [Fintype α] {f : α → ℝ} {g : α → ℝ≥0∞}
    (h : ∀ i, ENNReal.ofReal (f i) ≤ g i) : ENNReal.ofReal (∑ i, f i) ≤ ∑ i, g i := by
  classical
  suffices ∀ s : Finset α, ENNReal.ofReal (∑ i ∈ s, f i) ≤ ∑ i ∈ s, g i from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ENNReal.ofReal_add_le.trans (add_le_add (h i) ih)

lemma sum_lintegral_le {ι α : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (g : ι → α → ℝ≥0∞) :
    ∑ i ∈ s, ∫⁻ x, g i x ∂μ ≤ ∫⁻ x, ∑ i ∈ s, g i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (add_le_add le_rfl ih).trans (le_lintegral_add _ _)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Real form of the two class bounds. -/
lemma class_real {D : ℝ} (hD1 : 1 < D) (hD : Price D) (κ : Measure X) [IsFiniteMeasure κ] {Φ : X → Walk}
    (hΦ : Measurable Φ) {A : Set X} (hA : MeasurableSet A) {l : ℕ}
    (hl : ∀ x ∈ A, ∀ y ∈ A, ∀ i < l, Φ x i = Φ y i) {p q : ℝ} (hp : p = κ.real A)
    (h1 : q * p = κ.real (A ∩ {x | Φ x l = true})) (h0 : (1 - q) * p = κ.real (A ∩ {x | Φ x l = false})) :
    ENNReal.ofReal (2 * (p ^ 2 * (l + D + max 0 (1 - 2 * (D - 1) * min q (1 - q) * (1 - min q (1 - q)))))) ≤
      ∫⁻ z in A ×ˢ A, dir (Φ z.1) (Φ z.2) ∂(κ.prod κ) := by
  have hD0 : 0 ≤ D := zero_le_one.trans hD1.le
  have hsym : min q (1 - q) * (1 - min q (1 - q)) = q * (1 - q) := by
    rcases min_choice q (1 - q) with h | h <;> rw [h]
    ring
  rw [mul_assoc (2 * (D - 1)), hsym]
  rcases max_choice (0 : ℝ) (1 - 2 * (D - 1) * (q * (1 - q))) with h | h
  · rw [h]
    refine le_trans (ENNReal.ofReal_le_of_le_toReal ?_) (class_low hD κ hΦ hA hl)
    rw [hp, measureReal_def]
    simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal hD0, ENNReal.toReal_ofNat]
    exact le_of_eq (by ring)
  · rw [h]
    refine le_trans (ENNReal.ofReal_le_of_le_toReal ?_) (class_split hD κ hΦ hA hl)
    simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal hD0, ENNReal.toReal_ofNat, ← measureReal_def, ← h1, ← h0]
    push_cast
    exact le_of_eq (by ring)

/-- The grid comparison for any probability space of canonical walks and any finite set of classes. -/
theorem comparison {n : ℕ} (hn : 0 < n) {D : ℝ} (hD1 : 1 < D) (hD : Price D) (κ : Measure X) [IsProbabilityMeasure κ]
    {Φ : X → Walk} (hΦ : Measurable Φ) (hΦ0 : ∀ x, Φ x 0 = true) (l : ι → Fin n) (f : Word n → ι)
    (K U V : Matrix ι ι ℝ)
    (test : ∀ x y : Word n, x ⟨0, hn⟩ = true → y ⟨0, hn⟩ = true →
      let cost (a b : ι) (w : Word n) := (if w (l a) then V a b else U a b) / (3/16) - U a b - V a b
      (f x = f y → ∀ k < l (f x), x k = y k) ∧
      (K (f x) (f y) + K (f y) (f x)) / 2 + (cost (f x) (f y) x + cost (f y) (f x) y) / 4 ≤
        (hit 1 (-1) x y + hit (-1) 1 x y) / 4 +
        if f x = f y then ((l (f x)).val + D) / 2 else (hit 1 1 x y + hit (-1) (-1) x y) / 4) :
    ∃ p q : ι → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ (∀ i, 0 ≤ q i ∧ q i ≤ 1) ∧
      ENNReal.ofReal (∑ i, (p i * (∑ j, K i j * p j) +
        (p i ^ 2 * max 0 (1 - 2 * (D - 1) * min (q i) (1 - q i) * (1 - min (q i) (1 - q i))) +
          p i * (((1 - q i) * (∑ j, U i j * p j) + q i * (∑ j, V i j * p j)) / (3/16)
            - (∑ j, U i j * p j) - (∑ j, V i j * p j))) / 2)) ≤
        ∫⁻ z, (dir (Φ z.1) (Φ z.2) + opp (Φ z.1) (Φ z.2)) / 4 ∂(κ.prod κ) := by
  have hw : Measurable fun x => word n (Φ x) :=
    measurable_pi_lambda _ fun i => (measurable_pi_apply (X := fun _ : ℕ => Bool) i.val).comp hΦ
  set lam := κ.map fun x => word n (Φ x) with hlam
  have : IsProbabilityMeasure lam := Measure.isProbabilityMeasure_map hw.aemeasurable
  have hms : ∀ S : Set (Word n), MeasurableSet S := fun S => S.toFinite.measurableSet
  have hreal : ∀ S : Set (Word n), lam.real S = κ.real ((fun x => word n (Φ x)) ⁻¹' S) := fun S => by
    rw [measureReal_def, measureReal_def, hlam, Measure.map_apply hw (hms S)]
  set m : Word n → ℝ := fun x => lam.real {x} with hm
  have hsum : ∀ (P : Word n → Prop) [DecidablePred P], lam.real {x | P x} = ∑ x, if P x then m x else 0 := by
    intro P _
    rw [← Finset.sum_filter, hm, sum_measureReal_singleton]
    congr 1
    ext x; simp
  let A : ι → Set X := fun i => {x | f (word n (Φ x)) = i}
  have hA : ∀ i, MeasurableSet (A i) := fun i => hw (hms {x | f x = i})
  let p : ι → ℝ := fun i => κ.real (A i)
  let p1 : ι → ℝ := fun i => κ.real (A i ∩ {x | Φ x (l i) = true})
  let p0 : ι → ℝ := fun i => κ.real (A i ∩ {x | Φ x (l i) = false})
  have hbit : ∀ (i : ι) (b : Bool), MeasurableSet {x | Φ x (l i) = b} := fun i b =>
    ((measurable_pi_apply (X := fun _ : ℕ => Bool) (l i).val).comp hΦ) (measurableSet_singleton b)
  have hp10 : ∀ i, p1 i + p0 i = p i := by
    intro i
    show κ.real _ + κ.real _ = κ.real _
    rw [← measureReal_inter_add_sdiff (μ := κ) (s := A i) (hbit i true)]
    congr 2
    ext x
    simp only [mem_inter_iff, mem_sdiff, mem_ofPred_eq, Bool.not_eq_true]
  have hp1 : ∀ i, 0 ≤ p1 i := fun i => measureReal_nonneg
  have hp : ∀ i, 0 ≤ p i := fun i => measureReal_nonneg
  have hp1le : ∀ i, p1 i ≤ p i := fun _ => measureReal_mono inter_subset_left
  let q : ι → ℝ := fun i => p1 i / p i
  have hq1 : ∀ i, q i * p i = p1 i := by
    intro i
    rcases eq_or_ne (p i) 0 with h | h
    · rw [h, mul_zero]; exact le_antisymm (hp1 i) ((hp1le i).trans h.le)
    · exact div_mul_cancel₀ _ h
  have hq0 : ∀ i, (1 - q i) * p i = p0 i := fun i => by
    rw [sub_mul, hq1, one_mul, ← hp10, add_sub_cancel_left]
  have hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1 := fun i =>
    ⟨div_nonneg (hp1 i) (hp i), div_le_one_of_le₀ (hp1le i) (hp i)⟩
  have fp : ∀ i, p i = ∑ x, if f x = i then m x else 0 := fun i => by
    rw [← hsum (fun x => f x = i), hreal]; rfl
  have fp1 : ∀ i, q i * p i = ∑ x, if f x = i then (if x (l (f x)) then m x else 0) else 0 := fun i => by
    rw [hq1]
    have h := hsum (fun x => f x = i ∧ x (l i) = true)
    rw [hreal] at h
    refine h.trans (Finset.sum_congr rfl fun x _ => ?_)
    by_cases e : f x = i <;> simp [e]
  have hgood : ∀ x : Word n, ¬ x ⟨0, hn⟩ = true → m x = 0 := by
    intro x hx
    show lam.real {x} = 0
    rw [hreal, show (fun y => word n (Φ y)) ⁻¹' {x} = ∅ from
      eq_empty_iff_forall_notMem.mpr fun y (hy : word n (Φ y) = x) =>
        hx (by rw [← hy]; exact hΦ0 y)]
    simp
  refine ⟨p, q, hp, ?_, hq, ?_⟩
  · have hs := sum_fiber f m (fun _ => (1 : ℝ))
    simp only [← fp, mul_one] at hs
    rw [hs, hm, sum_measureReal_singleton]
    simp
  let H : ι → ℝ := fun i => max 0 (1 - 2 * (D - 1) * min (q i) (1 - q i) * (1 - min (q i) (1 - q i)))
  let hh : Word n → Word n → ℝ := fun x y => hit 1 (-1) x y + hit (-1) 1 x y
  let pp : Word n → Word n → ℝ := fun x y => hit 1 1 x y + hit (-1) (-1) x y
  have hfin := finite_sums f m (fun _ => measureReal_nonneg) (fun x => x ⟨0, hn⟩ = true) hgood
    (fun x => x (l (f x))) (fun i => ((l i).val : ℝ)) D K U V hh pp p q fp fp1
    (fun x y hx hy => (test x y hx hy).2) H
  let c : Word n → Word n → ℝ := fun x y => hh x y + if f x = f y then 0 else pp x y
  have hm0 : ∀ x, 0 ≤ m x := fun _ => measureReal_nonneg
  -- the part read off from the first n steps
  have hcut : ENNReal.ofReal (∑ x, ∑ y, m x * m y * c x y) ≤
      ∫⁻ z, ENNReal.ofReal (c (word n (Φ z.1)) (word n (Φ z.2))) ∂(κ.prod κ) := by
    have h1 := lintegral_map_le (μ := κ.prod κ) (fun z : Word n × Word n => ENNReal.ofReal (c z.1 z.2))
      (Prod.map (fun x => word n (Φ x)) (fun x => word n (Φ x)))
    rw [← Measure.map_prod_map κ κ hw hw, lintegral_fintype, Fintype.sum_prod_type] at h1
    refine le_trans (sum_bound fun x => sum_bound fun y => ?_) h1
    rw [← singleton_prod_singleton, Measure.prod_prod, ← hlam, ENNReal.ofReal_mul (mul_nonneg (hm0 x) (hm0 y)),
      ENNReal.ofReal_mul (hm0 x), hm, ofReal_measureReal (measure_ne_top _ _), ofReal_measureReal (measure_ne_top _ _),
      mul_comm]
  -- the part from two draws of one class
  have hdiag : ∀ i, ENNReal.ofReal (2 * (p i ^ 2 * ((l i).val + D + H i))) ≤
      ∫⁻ z, (A i ×ˢ A i).indicator (fun z => dir (Φ z.1) (Φ z.2)) z ∂(κ.prod κ) := by
    intro i
    rw [lintegral_indicator ((hA i).prod (hA i))]
    refine class_real hD1 hD κ hΦ (hA i) ?_ rfl (hq1 i) (hq0 i)
    intro x hx y hy k hk
    have hx' : f (word n (Φ x)) = i := hx
    have hy' : f (word n (Φ y)) = i := hy
    have h := (test (word n (Φ x)) (word n (Φ y)) (hΦ0 x) (hΦ0 y)).1 (hx'.trans hy'.symm)
      ⟨k, hk.trans (l i).isLt⟩ (by rw [hx']; exact hk)
    exact h
  have hpoint : ∀ z : X × X, ENNReal.ofReal (c (word n (Φ z.1)) (word n (Φ z.2))) +
      ∑ i, (A i ×ˢ A i).indicator (fun z => dir (Φ z.1) (Φ z.2)) z ≤ dir (Φ z.1) (Φ z.2) + opp (Φ z.1) (Φ z.2) := by
    intro z
    let x := word n (Φ z.1)
    let y := word n (Φ z.2)
    have ho : ENNReal.ofReal (hh x y) ≤ opp (Φ z.1) (Φ z.2) :=
      ENNReal.ofReal_add_le.trans (add_le_add (hit_le (Or.inl rfl) (Or.inr rfl) _ _)
        (hit_le (Or.inr rfl) (Or.inl rfl) _ _))
    have hd : ENNReal.ofReal (pp x y) ≤ dir (Φ z.1) (Φ z.2) :=
      ENNReal.ofReal_add_le.trans (add_le_add (hit_le (Or.inl rfl) (Or.inl rfl) _ _)
        (hit_le (Or.inr rfl) (Or.inr rfl) _ _))
    rw [Finset.sum_eq_single_of_mem (f x) (Finset.mem_univ _)
      (fun i _ hi => indicator_of_notMem (fun h => hi h.1.symm) _), add_comm (dir _ _)]
    by_cases e : f x = f y
    · rw [show c x y = hh x y by simp [c, e]]
      exact add_le_add ho (indicator_le_self _ _ _)
    · rw [indicator_of_notMem (fun h => e (h.1.trans h.2.symm)), add_zero,
        show c x y = hh x y + pp x y by simp [c, e]]
      exact ENNReal.ofReal_add_le.trans (add_le_add ho hd)
  have htotal : ENNReal.ofReal (∑ x, ∑ y, m x * m y * c x y + ∑ i, 2 * (p i ^ 2 * ((l i).val + D + H i))) ≤
      ∫⁻ z, (dir (Φ z.1) (Φ z.2) + opp (Φ z.1) (Φ z.2)) ∂(κ.prod κ) :=
    ENNReal.ofReal_add_le.trans ((add_le_add hcut ((sum_bound hdiag).trans
      (sum_lintegral_le _ _ _))).trans ((le_lintegral_add _ _).trans (lintegral_mono hpoint)))
  refine (ENNReal.ofReal_le_ofReal hfin).trans ?_
  rw [← Finset.sum_div]
  simp_rw [ENNReal.div_eq_inv_mul]
  rw [lintegral_const_mul' _ _ (by norm_num)]
  refine le_trans (le_of_eq ?_) (mul_le_mul_right htotal _)
  rw [← ENNReal.ofReal_ofNat (n := 4), ← ENNReal.div_eq_inv_mul,
    ← ENNReal.ofReal_div_of_pos (by norm_num), ← Finset.mul_sum]
  congr 1
  ring

end
end OMA.RendezvousGrid

open OMA.RendezvousGrid MeasureTheory in
theorem OMA.solution : OMA.R_opg_rendezvous_on_a_line_R1_H1_R2.H2 := by
  intro D hD1 _ hD l f K U V htest μ hμ
  let _ : MeasurableSpace OMA.S_opg_rendezvous_on_a_line.Route :=
    borel OMA.S_opg_rendezvous_on_a_line.Route
  have hm : Measurable fun s => canon (gridBits s) := measurable_canon.comp measurable_gridBits
  obtain ⟨p, q, hp, hs, hq, h⟩ :=
    comparison (n := 22) (by decide) hD1 hD μ hm (fun s => canon_zero (gridBits s)) l f K U V htest.2
  refine ⟨p, q, hp, hs, hq, h.trans (lintegral_mono fun z => ?_)⟩
  beta_reduce
  rw [sum_canon]
  exact grid_mean z.1 z.2
