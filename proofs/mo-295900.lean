import OMAStatements.S_mo_295900
import Mathlib

noncomputable section

namespace OMA.mo_295900_proof

open Set Filter Topology Metric
open scoped ENNReal NNReal

/-! Generic facts on curves and path length -/

/-- A curve of speed at most one joining `x` (at time `0`) to `y` (at time `ℓ`). -/
def Joins {Y : Type} [PseudoMetricSpace Y] (x y : Y) (ℓ : ℝ) : Prop :=
  0 ≤ ℓ ∧ ∃ c : ℝ → Y, LipschitzWith 1 c ∧ c 0 = x ∧ c ℓ = y

lemma dist_le_of_lip {Y : Type} [PseudoMetricSpace Y] {c : ℝ → Y} (hc : LipschitzWith 1 c)
    (s t : ℝ) : dist (c s) (c t) ≤ |s - t| := by
  have := hc.dist_le_mul s t
  simpa [Real.dist_eq] using this

lemma lip_const {Y : Type} [PseudoMetricSpace Y] (y : Y) : LipschitzWith 1 (fun _ : ℝ => y) :=
  LipschitzWith.of_dist_le_mul fun _ _ => by simp

lemma Joins.trans {Y : Type} [PseudoMetricSpace Y] {x y z : Y} {a b : ℝ}
    (h1 : Joins x y a) (h2 : Joins y z b) : Joins x z (a + b) := by
  obtain ⟨ha, c1, hc1, h10, h1a⟩ := h1
  obtain ⟨hb, c2, hc2, h20, h2b⟩ := h2
  have key : ∀ s t, s ≤ a → a < t → dist (c1 s) (c2 (t - a)) ≤ |s - t| := by
    intro s t hs ht
    calc dist (c1 s) (c2 (t - a)) ≤ dist (c1 s) (c1 a) + dist (c1 a) (c2 (t - a)) :=
          dist_triangle _ _ _
      _ = dist (c1 s) (c1 a) + dist (c2 0) (c2 (t - a)) := by rw [h1a, h20]
      _ ≤ |s - a| + |0 - (t - a)| := add_le_add (dist_le_of_lip hc1 _ _) (dist_le_of_lip hc2 _ _)
      _ = |s - t| := by
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
          abs_of_nonpos (by linarith)]
        ring
  refine ⟨add_nonneg ha hb, fun t => if t ≤ a then c1 t else c2 (t - a), ?_, ?_, ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun s t => ?_
    simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    by_cases hs : s ≤ a <;> by_cases ht : t ≤ a <;> simp only [hs, ht, if_true, if_false]
    · exact dist_le_of_lip hc1 s t
    · exact key s t hs (lt_of_not_ge ht)
    · rw [dist_comm, abs_sub_comm]; exact key t s ht (lt_of_not_ge hs)
    · have := dist_le_of_lip hc2 (s - a) (t - a)
      rwa [show s - a - (t - a) = s - t by ring] at this
  · simp only [ha, if_true]; exact h10
  · by_cases hb0 : b = 0
    · subst hb0
      simp only [add_zero, le_refl, if_true]
      rw [h1a, ← h20]; exact h2b
    · have hn : ¬ (a + b ≤ a) := fun h => hb0 (le_antisymm (by linarith) hb)
      simp only [hn, if_false, add_sub_cancel_left]
      exact h2b

lemma Joins.symm {Y : Type} [PseudoMetricSpace Y] {x y : Y} {a : ℝ}
    (h : Joins x y a) : Joins y x a := by
  obtain ⟨ha, c, hc, h0, h1⟩ := h
  refine ⟨ha, fun t => c (a - t), ?_, ?_, ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun s t => ?_
    simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    have := dist_le_of_lip hc (a - s) (a - t)
    rwa [show a - s - (a - t) = -(s - t) by ring, abs_neg] at this
  · simpa using h1
  · simpa using h0

lemma Joins.congr {Y : Type} [PseudoMetricSpace Y] {x y x' y' : Y} {a b : ℝ}
    (h : Joins x y a) (hx : x = x') (hy : y = y') (hab : a = b) : Joins x' y' b := by
  subst hx hy hab; exact h

lemma iInf_le_of_joins {Y : Type} [MetricSpace Y] {x y : Y} {ℓ : ℝ} (h : Joins x y ℓ) :
    (⨅ γ : Path x y, OMA.S_mo_295900.pathLength γ) ≤ ENNReal.ofReal ℓ := by
  obtain ⟨hℓ, c, hc, hc0, hcℓ⟩ := h
  have hlip : LipschitzWith (Real.toNNReal ℓ) (fun s : ℝ => c (ℓ * s)) := by
    refine LipschitzWith.of_dist_le_mul fun s t => ?_
    rw [Real.coe_toNNReal _ hℓ, Real.dist_eq]
    calc dist (c (ℓ * s)) (c (ℓ * t)) ≤ |ℓ * s - ℓ * t| := dist_le_of_lip hc _ _
      _ = ℓ * |s - t| := by rw [← mul_sub, abs_mul, abs_of_nonneg hℓ]
  let γ : Path x y :=
    { toFun := fun t => c (ℓ * (t : ℝ))
      continuous_toFun := hlip.continuous.comp continuous_subtype_val
      source' := by simp [hc0]
      target' := by simp [hcℓ] }
  refine iInf_le_of_le γ ?_
  unfold OMA.S_mo_295900.pathLength
  have h2 := (hlip.lipschitzOnWith (s := Set.univ)).comp_eVariationOn_le
    (g := fun t : unitInterval => (t : ℝ)) (s := Set.univ) (Set.mapsTo_univ _ _)
  have hm : MonotoneOn (fun t : unitInterval => (t : ℝ)) Set.univ := fun a _ b _ hab => hab
  have h3 := hm.eVariationOn_eq (a := 0) (b := 1) (Set.mem_univ _) (Set.mem_univ _)
  have hI : (Set.univ : Set unitInterval) ∩ Set.Icc 0 1 = Set.univ := by
    ext t; simp [unitInterval.nonneg', unitInterval.le_one']
  rw [hI] at h3
  have h4 : eVariationOn (⇑γ) Set.univ =
      eVariationOn ((fun s : ℝ => c (ℓ * s)) ∘ fun t : unitInterval => (t : ℝ)) Set.univ := rfl
  rw [h4]
  refine h2.trans ?_
  rw [h3]
  simp [ENNReal.ofReal]

lemma isLength_of {Y : Type} [MetricSpace Y] (h : ∀ x y : Y, ∃ ℓ, ℓ ≤ dist x y ∧ Joins x y ℓ) :
    OMA.S_mo_295900.IsLengthSpace Y := by
  intro x y
  apply le_antisymm
  · refine le_iInf fun γ => ?_
    have := eVariationOn.edist_le (⇑γ) (Set.mem_univ (0 : unitInterval)) (Set.mem_univ 1)
    simpa [OMA.S_mo_295900.pathLength] using this
  · obtain ⟨ℓ, hℓ, hj⟩ := h x y
    calc (⨅ γ : Path x y, OMA.S_mo_295900.pathLength γ) ≤ ENNReal.ofReal ℓ := iInf_le_of_joins hj
      _ ≤ ENNReal.ofReal (dist x y) := ENNReal.ofReal_le_ofReal hℓ
      _ = edist x y := (edist_dist x y).symm

/-! Facts on circles -/

lemma norm_coe_le (p x : ℝ) : ‖(x : AddCircle p)‖ ≤ |x| := by
  have h : ‖((x : ℝ) : ℝ ⧸ AddSubgroup.zmultiples p)‖ ≤ ‖x‖ :=
    QuotientAddGroup.norm_mk_le_norm
  simpa [Real.norm_eq_abs] using h

lemma coe_round_mul (p y : ℝ) (r : ℤ) : (((r : ℝ) * p : ℝ) : AddCircle p) = 0 := by
  rw [AddCircle.coe_eq_zero_iff]
  exact ⟨r, by simp [zsmul_eq_mul]⟩

lemma exists_rep (p : ℝ) (a : AddCircle p) : ∃ x : ℝ, (x : AddCircle p) = a ∧ |x| = ‖a‖ := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective a
  refine ⟨y - round (p⁻¹ * y) * p, ?_, ?_⟩
  · show ((y - round (p⁻¹ * y) * p : ℝ) : AddCircle p) = (y : AddCircle p)
    rw [AddCircle.coe_sub, coe_round_mul p y, sub_zero]
  · show |y - round (p⁻¹ * y) * p| = ‖(y : AddCircle p)‖
    rw [AddCircle.norm_eq]

/-- A generic one-coordinate move in an `ℓ¹` sum of circles. -/
lemma move {ι : Type} [DecidableEq ι] (per : ι → ℝ)
    (S : Set (lp (fun i => AddCircle (per i)) 1))
    (B : lp (fun i => AddCircle (per i)) 1) (j : ι) (a a' : AddCircle (per j))
    (hS : ∀ b, B + lp.single 1 j b ∈ S) :
    Joins (⟨B + lp.single 1 j a, hS a⟩ : S) ⟨B + lp.single 1 j a', hS a'⟩ ‖a' - a‖ := by
  obtain ⟨d, hd, hdn⟩ := exists_rep (per j) (a' - a)
  by_cases hd0 : d = 0
  · have : a' = a := by
      have : a' - a = 0 := by rw [← hd, hd0]; simp
      exact sub_eq_zero.mp this
    refine ⟨norm_nonneg _, fun _ => ⟨B + lp.single 1 j a, hS a⟩, lip_const _, rfl, ?_⟩
    exact Subtype.ext (by rw [this])
  · set σ : ℝ := d / |d| with hσ
    have hσ1 : |σ| = 1 := by
      rw [hσ, abs_div, abs_abs, div_self (abs_ne_zero.mpr hd0)]
    have hd' : |d| ≠ 0 := abs_ne_zero.mpr hd0
    have hσd : |d| * σ = d := by
      rw [hσ]; field_simp
    refine ⟨norm_nonneg _,
      fun t => ⟨B + lp.single 1 j (a + ((t * σ : ℝ) : AddCircle (per j))), hS _⟩, ?_, ?_, ?_⟩
    · refine LipschitzWith.of_dist_le_mul fun s t => ?_
      simp only [NNReal.coe_one, one_mul, Subtype.dist_eq, dist_eq_norm, Real.norm_eq_abs]
      rw [add_sub_add_left_eq_sub, ← lp.single_sub, lp.norm_single (by norm_num),
        add_sub_add_left_eq_sub, ← AddCircle.coe_sub]
      calc ‖((s * σ - t * σ : ℝ) : AddCircle (per j))‖ ≤ |s * σ - t * σ| := norm_coe_le _ _
        _ = |s - t| := by rw [← sub_mul, abs_mul, hσ1, mul_one]
    · simp
    · apply Subtype.ext
      show B + lp.single 1 j (a + ((‖a' - a‖ * σ : ℝ) : AddCircle (per j))) = B + lp.single 1 j a'
      rw [← hdn, hσd, hd, add_sub_cancel]

/-! The construction -/

/-- Lengths of the circles. -/
def L (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

lemma L_pos (n : ℕ) : 0 < L n := by unfold L; positivity

lemma L_anti {m n : ℕ} (h : m ≤ n) : L n ≤ L m := by
  unfold L
  apply one_div_le_one_div_of_le (by positivity)
  have : (m : ℝ) ≤ n := by exact_mod_cast h
  linarith

abbrev J := ℕ ⊕ (ℕ × ℕ)

/-- Periods: bigons have length `2 L m`, the loop `(k, n)` has length `L n`. -/
abbrev T : J → ℝ
  | Sum.inl m => 2 * L m
  | Sum.inr p => L p.2

lemma T_pos (j : J) : 0 < T j := by
  cases j with
  | inl m => simp only [T]; have := L_pos m; linarith
  | inr p => simp only [T]; exact L_pos _

instance instFactT (j : J) : Fact (0 < T j) := ⟨T_pos j⟩
instance instFactL (n : ℕ) : Fact (0 < L n) := ⟨L_pos n⟩

abbrev CE (j : J) := AddCircle (T j)
abbrev WE := lp CE 1
abbrev WX := lp (fun n : ℕ => AddCircle (L n)) 1

/-- The point `L m` on the bigon `m`, i.e. the vertex `m + 1`. -/
def bL (m : ℕ) : CE (Sum.inl m) := ((L m : ℝ) : AddCircle (T (Sum.inl m)))

lemma norm_bL (m : ℕ) : ‖bL m‖ = L m := by
  unfold bL
  rw [(AddCircle.norm_coe_eq_abs_iff _ (T_pos _).ne').mpr, abs_of_pos (L_pos m)]
  show |L m| ≤ |2 * L m| / 2
  rw [abs_of_pos (L_pos m), abs_of_pos (by have := L_pos m; linarith)]
  linarith

lemma bL_ne (m : ℕ) : bL m ≠ 0 := by
  intro h
  have := norm_bL m
  rw [h, norm_zero] at this
  exact (L_pos m).ne' this.symm

/-- The vertex `k`. -/
def tk (k : ℕ) : WE := ∑ m ∈ Finset.range k, lp.single 1 (Sum.inl m) (bL m)

lemma tk_succ (k : ℕ) : tk (k + 1) = tk k + lp.single 1 (Sum.inl k) (bL k) :=
  Finset.sum_range_succ _ _

lemma tk_apply_inl (k m : ℕ) : tk k (Sum.inl m) = if m < k then bL m else 0 := by
  induction k with
  | zero => simp [tk]
  | succ k ih =>
    rw [tk_succ, lp.coeFn_add, Pi.add_apply, ih]
    by_cases h : m = k
    · subst h
      rw [lp.single_apply_self, if_neg (lt_irrefl m), if_pos (Nat.lt_succ_self m), zero_add]
    · rw [lp.single_apply_ne _ _ _ (by simpa using h), add_zero]
      by_cases h' : m < k
      · rw [if_pos h', if_pos (by omega)]
      · rw [if_neg h', if_neg (by omega)]

lemma tk_apply_inr (k : ℕ) (p : ℕ × ℕ) : tk k (Sum.inr p) = 0 := by
  induction k with
  | zero => simp [tk]
  | succ k ih =>
    rw [tk_succ, lp.coeFn_add, Pi.add_apply, ih, lp.single_apply_ne _ _ _ (by simp), add_zero]

def Allowed (k n : ℕ) : Prop := n ≠ k ∧ n + 1 ≠ k

/-- Membership condition for the total space. -/
def P (w : WE) : Prop :=
  (∀ m m' : ℕ, m < m' → w (Sum.inl m') = 0 ∨ w (Sum.inl m) = bL m) ∧
  (∀ k n : ℕ, w (Sum.inr (k, n)) = 0 ∨ ∀ j, j ≠ Sum.inr (k, n) → w j = tk k j) ∧
  (∀ k n : ℕ, ¬ Allowed k n → w (Sum.inr (k, n)) = 0)

def SE : Set WE := {w | P w}

abbrev E := ↥SE

lemma cont_eval (j : J) : Continuous (fun w : WE => w j) :=
  (lp.lipschitzWith_one_eval 1 j).continuous

lemma SE_closed : IsClosed SE := by
  have h1 : IsClosed {w : WE | ∀ m m' : ℕ, m < m' → w (Sum.inl m') = 0 ∨ w (Sum.inl m) = bL m} := by
    simp only [Set.setOf_forall, Set.setOf_or]
    exact isClosed_iInter fun m => isClosed_iInter fun m' => isClosed_iInter fun _ =>
      (isClosed_eq (cont_eval _) continuous_const).union (isClosed_eq (cont_eval _) continuous_const)
  have h2 : IsClosed {w : WE | ∀ k n : ℕ, w (Sum.inr (k, n)) = 0 ∨
      ∀ j, j ≠ Sum.inr (k, n) → w j = tk k j} := by
    simp only [Set.setOf_forall, Set.setOf_or]
    exact isClosed_iInter fun k => isClosed_iInter fun n =>
      (isClosed_eq (cont_eval _) continuous_const).union
        (isClosed_iInter fun j => isClosed_iInter fun _ =>
          isClosed_eq (cont_eval _) continuous_const)
  have h3 : IsClosed {w : WE | ∀ k n : ℕ, ¬ Allowed k n → w (Sum.inr (k, n)) = 0} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun k => isClosed_iInter fun n => isClosed_iInter fun _ =>
      isClosed_eq (cont_eval _) continuous_const
  have : SE = {w : WE | ∀ m m' : ℕ, m < m' → w (Sum.inl m') = 0 ∨ w (Sum.inl m) = bL m} ∩
      {w : WE | ∀ k n : ℕ, w (Sum.inr (k, n)) = 0 ∨ ∀ j, j ≠ Sum.inr (k, n) → w j = tk k j} ∩
      {w : WE | ∀ k n : ℕ, ¬ Allowed k n → w (Sum.inr (k, n)) = 0} := by
    ext w; simp [SE, P, and_assoc]
  rw [this]
  exact (h1.inter h2).inter h3

instance : CompleteSpace E := SE_closed.completeSpace_coe

/-! Coordinates of points of the form `tk i + single j a`. -/

lemma pt_apply (i : ℕ) (j : J) (a : CE j) (x : J) :
    (tk i + lp.single 1 j a) x = tk i x + lp.single 1 j a x := by
  rw [lp.coeFn_add, Pi.add_apply]

/-- `tk i + single j a` lies in the total space for all `a`. -/
def Good (i : ℕ) (j : J) : Prop := ∀ a : CE j, P (tk i + lp.single 1 j a)

lemma good_bigon (K : ℕ) : Good K (Sum.inl K) := by
  intro a
  refine ⟨?_, ?_, ?_⟩
  · intro m m' h
    rw [pt_apply, pt_apply, tk_apply_inl, tk_apply_inl]
    rcases lt_trichotomy m' K with h1 | h1 | h1
    · right
      rw [if_pos (by omega), lp.single_apply_ne _ _ _ (by simp; omega), add_zero]
    · right; subst h1
      rw [if_pos h, lp.single_apply_ne _ _ _ (by simp; omega), add_zero]
    · left
      rw [if_neg (by omega), lp.single_apply_ne _ _ _ (by simp; omega), add_zero]
  · intro k n; left
    rw [pt_apply, tk_apply_inr, lp.single_apply_ne _ _ _ (by simp), add_zero]
  · intro k n _
    rw [pt_apply, tk_apply_inr, lp.single_apply_ne _ _ _ (by simp), add_zero]

lemma tk_up (m : ℕ) (b : CE (Sum.inl m)) :
    tk (m + 1) + lp.single 1 (Sum.inl m) b = tk m + lp.single 1 (Sum.inl m) (bL m + b) := by
  rw [tk_succ, lp.single_add, add_assoc]

lemma good_bigon_up (m : ℕ) : Good (m + 1) (Sum.inl m) := by
  intro a
  rw [tk_up]
  exact good_bigon m _

lemma good_loop {k n : ℕ} (h : Allowed k n) : Good k (Sum.inr (k, n)) := by
  intro a
  refine ⟨?_, ?_, ?_⟩
  · intro m m' hm
    rw [pt_apply, pt_apply, tk_apply_inl, tk_apply_inl, lp.single_apply_ne _ _ _ (by simp),
      lp.single_apply_ne _ _ _ (by simp), add_zero, add_zero]
    by_cases h1 : m' < k
    · right; rw [if_pos (by omega)]
    · left; rw [if_neg h1]
  · intro k' n'
    by_cases he : (k', n') = (k, n)
    · right
      intro j hj
      rw [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      rw [pt_apply, lp.single_apply_ne _ _ _ hj, add_zero]
    · left
      rw [pt_apply, tk_apply_inr, lp.single_apply_ne _ _ _ (by simpa using he), add_zero]
  · intro k' n' hn
    have he : (k', n') ≠ (k, n) := by
      rintro he; rw [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he; exact hn h
    rw [pt_apply, tk_apply_inr, lp.single_apply_ne _ _ _ (by simpa using he), add_zero]

/-- A point of the total space given by its vertex, coordinate and value. -/
def mkE (i : ℕ) (j : J) (hg : Good i j) (a : CE j) : E := ⟨tk i + lp.single 1 j a, hg a⟩

lemma mkE_val (i : ℕ) (j : J) (hg : Good i j) (a : CE j) :
    (mkE i j hg a).1 = tk i + lp.single 1 j a := rfl

lemma mkE_zero (i : ℕ) (j j' : J) (hg : Good i j) (hg' : Good i j') :
    mkE i j hg 0 = mkE i j' hg' 0 := by
  apply Subtype.ext; simp [mkE]

lemma mkE_up (m : ℕ) (b : CE (Sum.inl m)) :
    mkE (m + 1) (Sum.inl m) (good_bigon_up m) b = mkE m (Sum.inl m) (good_bigon m) (bL m + b) := by
  apply Subtype.ext; exact tk_up m b

lemma dist_mkE (i : ℕ) (j j' : J) (hg : Good i j) (hg' : Good i j') (a : CE j) (a' : CE j') :
    dist (mkE i j hg a) (mkE i j' hg' a') = ‖lp.single 1 j a - lp.single 1 j' a'‖ := by
  rw [Subtype.dist_eq, dist_eq_norm, mkE_val, mkE_val, add_sub_add_left_eq_sub]

/-! Norm computations in `ℓ¹` -/

lemma coord_sum_le {ι : Type} {F : ι → Type} [∀ i, NormedAddCommGroup (F i)] (w : lp F 1)
    (s : Finset ι) : ∑ i ∈ s, ‖w i‖ ≤ ‖w‖ := by
  have := lp.sum_rpow_le_norm_rpow (p := 1) (by norm_num) w s
  simpa using this

lemma norm_single_sub_single_ne {ι : Type} [DecidableEq ι] {F : ι → Type}
    [∀ i, NormedAddCommGroup (F i)] {i i' : ι} (h : i ≠ i') (x : F i) (x' : F i') :
    ‖lp.single 1 i x - lp.single 1 i' x'‖ = ‖x‖ + ‖x'‖ := by
  apply le_antisymm
  · calc _ ≤ ‖lp.single 1 i x‖ + ‖lp.single 1 i' x'‖ := norm_sub_le _ _
      _ = ‖x‖ + ‖x'‖ := by rw [lp.norm_single (by norm_num), lp.norm_single (by norm_num)]
  · have hs := coord_sum_le (lp.single 1 i x - lp.single 1 i' x') {i, i'}
    rw [Finset.sum_pair h] at hs
    rw [lp.coeFn_sub, Pi.sub_apply, Pi.sub_apply, lp.single_apply_self,
      lp.single_apply_ne _ _ _ h, lp.single_apply_ne _ _ _ h.symm, lp.single_apply_self,
      sub_zero, zero_sub, norm_neg] at hs
    exact hs

lemma norm_single_sub_single_eq {ι : Type} [DecidableEq ι] {F : ι → Type}
    [∀ i, NormedAddCommGroup (F i)] (i : ι) (x x' : F i) :
    ‖lp.single 1 i x - lp.single 1 i x'‖ = ‖x - x'‖ := by
  rw [← lp.single_sub, lp.norm_single (by norm_num)]

/-- The basic lower bound for points on different pieces. -/
lemma lowerGL (i i' : ℕ) (hii : i ≤ i') (j j' : J) (hjj : j ≠ j')
    (hj : ∀ m, i ≤ m → m < i' → j ≠ Sum.inl m) (hj' : ∀ m, i ≤ m → m < i' → j' ≠ Sum.inl m)
    (a : CE j) (a' : CE j') :
    ‖a‖ + ‖a'‖ + ∑ m ∈ Finset.Ico i i', L m ≤
      ‖(tk i + lp.single 1 j a) - (tk i' + lp.single 1 j' a')‖ := by
  set D := (tk i + lp.single 1 j a) - (tk i' + lp.single 1 j' a') with hDdef
  have hD : ∀ x, D x = tk i x - tk i' x + (lp.single 1 j a x - lp.single 1 j' a' x) := by
    intro x
    rw [hDdef, lp.coeFn_sub, Pi.sub_apply, pt_apply, pt_apply]
    abel
  have htk0 : ∀ x : J, (∀ m, i ≤ m → m < i' → x ≠ Sum.inl m) → tk i x = tk i' x := by
    intro x hx
    rcases x with m | p
    · rw [tk_apply_inl, tk_apply_inl]
      by_cases h1 : m < i
      · rw [if_pos h1, if_pos (by omega)]
      · have : ¬ m < i' := fun h2 => hx m (by omega) h2 rfl
        rw [if_neg h1, if_neg this]
    · rw [tk_apply_inr, tk_apply_inr]
  have e1 : D j = a := by
    rw [hD, htk0 j hj, sub_self, zero_add, lp.single_apply_self, lp.single_apply_ne _ _ _ hjj,
      sub_zero]
  have e2 : ‖D j'‖ = ‖a'‖ := by
    rw [hD, htk0 j' hj', sub_self, zero_add, lp.single_apply_ne _ _ _ hjj.symm,
      lp.single_apply_self, zero_sub, norm_neg]
  have e3 : ∀ m ∈ Finset.Ico i i', ‖D (Sum.inl m)‖ = L m := by
    intro m hm
    rw [Finset.mem_Ico] at hm
    rw [hD, tk_apply_inl, tk_apply_inl, if_neg (by omega), if_pos hm.2,
      lp.single_apply_ne _ _ _ (hj m hm.1 hm.2).symm,
      lp.single_apply_ne _ _ _ (hj' m hm.1 hm.2).symm, sub_zero, zero_sub, add_zero, norm_neg,
      norm_bL]
  have hj'm : j' ∉ (Finset.Ico i i').map ⟨Sum.inl, Sum.inl_injective⟩ := by
    rw [Finset.mem_map]
    rintro ⟨m, hm, hmj⟩
    rw [Finset.mem_Ico] at hm
    exact hj' m hm.1 hm.2 hmj.symm
  have hjm : j ∉ insert j' ((Finset.Ico i i').map ⟨Sum.inl, Sum.inl_injective⟩) := by
    rw [Finset.mem_insert, not_or]
    refine ⟨hjj, ?_⟩
    rw [Finset.mem_map]
    rintro ⟨m, hm, hmj⟩
    rw [Finset.mem_Ico] at hm
    exact hj m hm.1 hm.2 hmj.symm
  have hs := coord_sum_le D (insert j (insert j' ((Finset.Ico i i').map ⟨Sum.inl, Sum.inl_injective⟩)))
  rw [Finset.sum_insert hjm, Finset.sum_insert hj'm, Finset.sum_map] at hs
  simp only [Function.Embedding.coeFn_mk] at hs
  rw [e1, e2, Finset.sum_congr rfl e3] at hs
  linarith

/-! Length structure of the total space -/

lemma Joins.refl' {Y : Type} [PseudoMetricSpace Y] (x : Y) : Joins x x 0 :=
  ⟨le_rfl, fun _ => x, lip_const x, rfl, rfl⟩

lemma moveE (i : ℕ) (j : J) (hg : Good i j) (a a' : CE j) :
    Joins (mkE i j hg a) (mkE i j hg a') ‖a' - a‖ := move T SE (tk i) j a a' hg

lemma chain (i : ℕ) : ∀ n : ℕ, Joins (mkE i (Sum.inl i) (good_bigon i) 0)
    (mkE (i + n) (Sum.inl (i + n)) (good_bigon (i + n)) 0) (∑ m ∈ Finset.range n, L (i + m)) := by
  intro n
  induction n with
  | zero => simpa using Joins.refl' (mkE i (Sum.inl i) (good_bigon i) 0)
  | succ n ih =>
    rw [Finset.sum_range_succ]
    refine ih.trans ?_
    have hm := moveE (i + n) (Sum.inl (i + n)) (good_bigon (i + n)) 0 (bL (i + n))
    refine Joins.congr hm rfl ?_ ?_
    · apply Subtype.ext
      show tk (i + n) + lp.single 1 (Sum.inl (i + n)) (bL (i + n)) =
        tk (i + (n + 1)) + lp.single 1 (Sum.inl (i + (n + 1))) 0
      rw [lp.single_zero, add_zero, ← tk_succ, Nat.add_assoc]
    · rw [sub_zero, norm_bL]

lemma cross (i i' : ℕ) (hii : i ≤ i') (j j' : J) (hjj : j ≠ j')
    (hj : ∀ m, i ≤ m → m < i' → j ≠ Sum.inl m) (hj' : ∀ m, i ≤ m → m < i' → j' ≠ Sum.inl m)
    (hg : Good i j) (hg' : Good i' j') (a : CE j) (a' : CE j') :
    ∃ ℓ, ℓ ≤ dist (mkE i j hg a) (mkE i' j' hg' a') ∧ Joins (mkE i j hg a) (mkE i' j' hg' a') ℓ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hii
  refine ⟨‖a‖ + ∑ m ∈ Finset.range n, L (i + m) + ‖a'‖, ?_, ?_⟩
  · have := lowerGL i (i + n) hii j j' hjj hj hj' a a'
    rw [Finset.sum_Ico_eq_sum_range, show i + n - i = n by omega] at this
    rw [Subtype.dist_eq, dist_eq_norm, mkE_val, mkE_val]
    linarith
  · have h1 := moveE i j hg a 0
    have h2 := chain i n
    have h3 := moveE (i + n) j' hg' 0 a'
    rw [sub_zero] at h3
    rw [zero_sub, norm_neg] at h1
    have h2' : Joins (mkE i j hg 0) (mkE (i + n) j' hg' 0) (∑ m ∈ Finset.range n, L (i + m)) :=
      Joins.congr h2 (mkE_zero _ _ _ _ _) (mkE_zero _ _ _ _ _) rfl
    exact (h1.trans h2').trans h3

lemma same (i : ℕ) (j : J) (hg : Good i j) (a a' : CE j) :
    ∃ ℓ, ℓ ≤ dist (mkE i j hg a) (mkE i j hg a') ∧ Joins (mkE i j hg a) (mkE i j hg a') ℓ :=
  ⟨‖a' - a‖, le_of_eq (by rw [dist_mkE, norm_single_sub_single_eq, norm_sub_rev]),
    moveE i j hg a a'⟩

lemma sym_ok {p q : E} (h : ∃ ℓ, ℓ ≤ dist q p ∧ Joins q p ℓ) :
    ∃ ℓ, ℓ ≤ dist p q ∧ Joins p q ℓ := by
  obtain ⟨ℓ, h1, h2⟩ := h
  exact ⟨ℓ, by rwa [dist_comm], h2.symm⟩

lemma classE (w : WE) (hw : P w) :
    (∃ K a, w = tk K + lp.single 1 (Sum.inl K) a) ∨
    (∃ k n a, Allowed k n ∧ a ≠ 0 ∧ w = tk k + lp.single 1 (Sum.inr (k, n)) a) := by
  by_cases hl : ∃ k n, w (Sum.inr (k, n)) ≠ 0
  · obtain ⟨k, n, hne⟩ := hl
    right
    have hal : Allowed k n := by
      by_contra h; exact hne (hw.2.2 k n h)
    refine ⟨k, n, w (Sum.inr (k, n)), hal, hne, ?_⟩
    have hrest := (hw.2.1 k n).resolve_left hne
    apply lp.ext; funext x
    rw [pt_apply]
    by_cases hx : x = Sum.inr (k, n)
    · subst hx; rw [tk_apply_inr, lp.single_apply_self, zero_add]
    · rw [hrest x hx, lp.single_apply_ne _ _ _ hx, add_zero]
  · push_neg at hl
    left
    have hfin : ∃ N, ∀ m, N ≤ m → w (Sum.inl m) = 0 := by
      by_contra hcon
      push_neg at hcon
      have hall : ∀ m, w (Sum.inl m) = bL m := by
        intro m
        obtain ⟨m', hm', hne⟩ := hcon (m + 1)
        exact (hw.1 m m' (by omega)).resolve_left hne
      obtain ⟨N, hN⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_gt_atTop ‖w‖).exists
      have hs := coord_sum_le w ((Finset.range N).map ⟨Sum.inl, Sum.inl_injective⟩)
      have key : ∀ x, ‖w (Sum.inl x)‖ = L x := fun x => by rw [hall x]; exact norm_bL x
      rw [Finset.sum_map] at hs
      simp only [Function.Embedding.coeFn_mk] at hs
      rw [Finset.sum_congr rfl (fun x _ => key x)] at hs
      have : ∑ i ∈ Finset.range N, L i = ∑ i ∈ Finset.range N, (1 / ((i : ℝ) + 1)) := rfl
      linarith
    obtain ⟨N, hN⟩ := hfin
    have hQ : ∃ K, ∀ m, K < m → w (Sum.inl m) = 0 := ⟨N, fun m hm => hN m hm.le⟩
    classical
    obtain ⟨K, hK, hmin⟩ : ∃ K, (∀ m, K < m → w (Sum.inl m) = 0) ∧
        ∀ K', (∀ m, K' < m → w (Sum.inl m) = 0) → K ≤ K' :=
      ⟨Nat.find hQ, Nat.find_spec hQ, fun K' hK' => Nat.find_min' hQ hK'⟩
    refine ⟨K, w (Sum.inl K), ?_⟩
    apply lp.ext; funext x
    rw [pt_apply]
    rcases x with m | ⟨k, n⟩
    · rw [tk_apply_inl]
      rcases lt_trichotomy m K with h | rfl | h
      · rw [if_pos h, lp.single_apply_ne _ _ _ (by simp; omega), add_zero]
        have hKne : w (Sum.inl K) ≠ 0 := by
          intro h0
          have := hmin (K - 1) (fun m' hm' => by
            rcases Nat.lt_or_ge K m' with h1 | h1
            · exact hK m' h1
            · have : m' = K := by omega
              rw [this]; exact h0)
          omega
        exact (hw.1 m K h).resolve_left hKne
      · rw [if_neg (lt_irrefl _), lp.single_apply_self, zero_add]
      · rw [if_neg (by omega), lp.single_apply_ne _ _ _ (by simp; omega), add_zero]
        exact hK m h
    · rw [tk_apply_inr, lp.single_apply_ne _ _ _ (by simp), add_zero]
      exact hl k n

lemma repE (p : E) :
    (∃ K a, p = mkE K (Sum.inl K) (good_bigon K) a) ∨
    (∃ k n, ∃ h : Allowed k n, ∃ a, p = mkE k (Sum.inr (k, n)) (good_loop h) a) := by
  obtain ⟨w, hw⟩ := p
  rcases classE w hw with ⟨K, a, rfl⟩ | ⟨k, n, a, h, _, rfl⟩
  · exact Or.inl ⟨K, a, rfl⟩
  · exact Or.inr ⟨k, n, h, a, rfl⟩

lemma lenE (p q : E) : ∃ ℓ, ℓ ≤ dist p q ∧ Joins p q ℓ := by
  rcases repE p with ⟨K, a, rfl⟩ | ⟨k, n, hal, a, rfl⟩ <;>
    rcases repE q with ⟨K', a', rfl⟩ | ⟨k', n', hal', a', rfl⟩
  · rcases lt_trichotomy K K' with h | rfl | h
    · have e : mkE K (Sum.inl K) (good_bigon K) a =
          mkE (K + 1) (Sum.inl K) (good_bigon_up K) (a - bL K) := by
        rw [mkE_up, add_sub_cancel]
      rw [e]
      exact cross (K + 1) K' (by omega) _ _ (by simp; omega) (fun m h1 _ => by simp; omega)
        (fun m _ h2 => by simp; omega) _ _ _ _
    · exact same _ _ _ _ _
    · apply sym_ok
      have e : mkE K' (Sum.inl K') (good_bigon K') a' =
          mkE (K' + 1) (Sum.inl K') (good_bigon_up K') (a' - bL K') := by
        rw [mkE_up, add_sub_cancel]
      rw [e]
      exact cross (K' + 1) K (by omega) _ _ (by simp; omega) (fun m h1 _ => by simp; omega)
        (fun m _ h2 => by simp; omega) _ _ _ _
  · by_cases h : K < k'
    · have e : mkE K (Sum.inl K) (good_bigon K) a =
          mkE (K + 1) (Sum.inl K) (good_bigon_up K) (a - bL K) := by
        rw [mkE_up, add_sub_cancel]
      rw [e]
      exact cross (K + 1) k' (by omega) _ _ (by simp) (fun m h1 _ => by simp; omega)
        (fun m _ _ => by simp) _ _ _ _
    · apply sym_ok
      exact cross k' K (by omega) _ _ (by simp) (fun m _ _ => by simp)
        (fun m _ h2 => by simp; omega) _ _ _ _
  · by_cases h : k ≤ K'
    · exact cross k K' h _ _ (by simp) (fun m _ _ => by simp)
        (fun m _ h2 => by simp; omega) _ _ _ _
    · apply sym_ok
      have e : mkE K' (Sum.inl K') (good_bigon K') a' =
          mkE (K' + 1) (Sum.inl K') (good_bigon_up K') (a' - bL K') := by
        rw [mkE_up, add_sub_cancel]
      rw [e]
      exact cross (K' + 1) k (by omega) _ _ (by simp) (fun m h1 _ => by simp; omega)
        (fun m _ _ => by simp) _ _ _ _
  · by_cases he : (k, n) = (k', n')
    · rw [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact same _ _ _ _ _
    · have hne : (Sum.inr (k, n) : J) ≠ Sum.inr (k', n') := by simpa using he
      rcases le_total k k' with h | h
      · exact cross k k' h _ _ hne (fun m _ _ => by simp) (fun m _ _ => by simp) _ _ _ _
      · apply sym_ok
        exact cross k' k h _ _ hne.symm (fun m _ _ => by simp) (fun m _ _ => by simp) _ _ _ _

/-! The base space -/

def SX : Set WX := {y | ∀ n m, n ≠ m → y n = 0 ∨ y m = 0}

abbrev X := ↥SX

lemma SX_closed : IsClosed SX := by
  simp only [SX, Set.setOf_forall, Set.setOf_or]
  exact isClosed_iInter fun n => isClosed_iInter fun m => isClosed_iInter fun _ =>
    (isClosed_eq (lp.lipschitzWith_one_eval 1 n).continuous continuous_const).union
      (isClosed_eq (lp.lipschitzWith_one_eval 1 m).continuous continuous_const)

instance : CompleteSpace X := SX_closed.completeSpace_coe

lemma single_mem_SX (n : ℕ) (b : AddCircle (L n)) : lp.single 1 n b ∈ SX := by
  intro m m' hmm
  by_cases h : m = n
  · subst h; right; exact lp.single_apply_ne _ _ _ (Ne.symm hmm)
  · left; exact lp.single_apply_ne _ _ _ h

lemma classX (y : WX) (hy : y ∈ SX) : ∃ n b, y = lp.single 1 n b := by
  by_cases h : ∃ n, y n ≠ 0
  · obtain ⟨n, hn⟩ := h
    refine ⟨n, y n, ?_⟩
    apply lp.ext; funext m
    by_cases hm : m = n
    · subst hm; rw [lp.single_apply_self]
    · rw [lp.single_apply_ne _ _ _ hm]
      exact (hy n m (Ne.symm hm)).resolve_left hn
  · push_neg at h
    refine ⟨0, 0, ?_⟩
    apply lp.ext; funext m
    rw [lp.single_zero, lp.coeFn_zero, Pi.zero_apply]; exact h m

def mkX (n : ℕ) (b : AddCircle (L n)) : X := ⟨lp.single 1 n b, single_mem_SX n b⟩

lemma mkX_val (n : ℕ) (b : AddCircle (L n)) : (mkX n b).1 = (lp.single 1 n b : WX) := rfl

lemma moveX (n : ℕ) (a a' : AddCircle (L n)) : Joins (mkX n a) (mkX n a') ‖a' - a‖ := by
  have h := move L SX 0 n a a' (fun b => by rw [zero_add]; exact single_mem_SX n b)
  exact Joins.congr h (Subtype.ext (zero_add _)) (Subtype.ext (zero_add _)) rfl

lemma dist_mkX_eq (n : ℕ) (b c : AddCircle (L n)) : dist (mkX n b) (mkX n c) = ‖b - c‖ := by
  rw [Subtype.dist_eq, dist_eq_norm, mkX_val, mkX_val, ← lp.single_sub,
    lp.norm_single (by norm_num)]

lemma dist_mkX_ne {n m : ℕ} (h : n ≠ m) (b : AddCircle (L n)) (c : AddCircle (L m)) :
    dist (mkX n b) (mkX m c) = ‖b‖ + ‖c‖ := by
  rw [Subtype.dist_eq, dist_eq_norm, mkX_val, mkX_val, norm_single_sub_single_ne h]

lemma lenX (x y : X) : ∃ ℓ, ℓ ≤ dist x y ∧ Joins x y ℓ := by
  obtain ⟨n, b, hx⟩ := classX x.1 x.2
  obtain ⟨m, c, hy⟩ := classX y.1 y.2
  have ex : x = mkX n b := Subtype.ext hx
  have ey : y = mkX m c := Subtype.ext hy
  subst ex ey
  by_cases hnm : n = m
  · subst hnm
    exact ⟨‖c - b‖, le_of_eq (by rw [dist_mkX_eq, norm_sub_rev]), moveX n b c⟩
  · refine ⟨‖b‖ + ‖c‖, le_of_eq (dist_mkX_ne hnm b c).symm, ?_⟩
    have h1 := moveX n b 0
    have h2 := moveX m 0 c
    rw [zero_sub, norm_neg] at h1
    rw [sub_zero] at h2
    have e : mkX n 0 = mkX m 0 := Subtype.ext (by simp [mkX])
    exact h1.trans (Joins.congr h2 e.symm rfl rfl)

/-! The projection -/

def red (m : ℕ) : CE (Sum.inl m) →+ AddCircle (L m) :=
  QuotientAddGroup.lift (AddSubgroup.zmultiples (T (Sum.inl m)))
    (QuotientAddGroup.mk' (AddSubgroup.zmultiples (L m))) (by
      intro x hx
      obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
      rw [AddMonoidHom.mem_ker, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff,
        AddSubgroup.mem_zmultiples_iff]
      exact ⟨2 * k, by simp only [T, zsmul_eq_mul]; push_cast; ring⟩)

lemma red_coe (m : ℕ) (x : ℝ) : red m (x : CE (Sum.inl m)) = (x : AddCircle (L m)) := rfl

lemma red_bL (m : ℕ) : red m (bL m) = 0 := by
  rw [bL, red_coe, AddCircle.coe_period]

lemma norm_red_le (m : ℕ) (a : CE (Sum.inl m)) : ‖red m a‖ ≤ ‖a‖ := by
  obtain ⟨x, hx, hxn⟩ := exists_rep _ a
  subst hx
  rw [red_coe, ← hxn]
  exact norm_coe_le _ _

lemma norm_red_small (m : ℕ) (a : CE (Sum.inl m)) (h : ‖a‖ ≤ L m / 2) : ‖red m a‖ = ‖a‖ := by
  obtain ⟨x, hx, hxn⟩ := exists_rep _ a
  subst hx
  rw [red_coe, ← hxn, AddCircle.norm_coe_eq_abs_iff _ (L_pos m).ne', abs_of_pos (L_pos m)]
  rw [← hxn] at h
  exact h

lemma red_small_inv (m : ℕ) (a : CE (Sum.inl m)) {r : ℝ} (h : ‖red m a‖ < r) :
    ‖a‖ < r ∨ ‖a - bL m‖ < r := by
  obtain ⟨x, hx, hxn⟩ := exists_rep _ a
  subst hx
  have hL := L_pos m
  have hxle : |x| ≤ L m := by
    rw [hxn]
    have := AddCircle.norm_le_half_period (p := T (Sum.inl m)) (x := ((x : ℝ) : CE (Sum.inl m)))
      (T_pos _).ne'
    have hT : |T (Sum.inl m)| / 2 = L m := by
      show |2 * L m| / 2 = L m
      rw [abs_of_pos (by linarith)]; ring
    linarith
  rw [red_coe, AddCircle.norm_eq] at h
  set k := round ((L m)⁻¹ * x) with hk
  have h1 := abs_sub_round ((L m)⁻¹ * x)
  rw [← hk] at h1
  have h2 : |(L m)⁻¹ * x| ≤ 1 := by
    rw [abs_mul, abs_inv, abs_of_pos hL, inv_mul_le_iff₀ hL]; linarith
  obtain ⟨a1, a2⟩ := abs_le.mp h1
  obtain ⟨b1, b2⟩ := abs_le.mp h2
  have hk1' : k ≤ 1 := by
    have : (k : ℝ) < 2 := by linarith
    have : k < 2 := by exact_mod_cast this
    omega
  have hk2' : -1 ≤ k := by
    have : (-2 : ℝ) < k := by linarith
    have : (-2 : ℤ) < k := by exact_mod_cast this
    omega
  have hcases : k = -1 ∨ k = 0 ∨ k = 1 := by omega
  rcases hcases with hk0 | hk0 | hk0 <;> rw [hk0] at h
  · right
    simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, sub_neg_eq_add] at h
    have e : ((x : ℝ) : CE (Sum.inl m)) - bL m = ((x + L m : ℝ) : CE (Sum.inl m)) := by
      rw [bL, ← AddCircle.coe_sub]
      have : ((x + L m : ℝ) : CE (Sum.inl m)) = ((x - L m : ℝ) : CE (Sum.inl m)) +
          ((T (Sum.inl m) : ℝ) : CE (Sum.inl m)) := by
        rw [← AddCircle.coe_add]; congr 1; show x + L m = x - L m + 2 * L m; ring
      rw [this, AddCircle.coe_period, add_zero]
    rw [e]
    exact lt_of_le_of_lt (norm_coe_le _ _) h
  · left
    simp only [Int.cast_zero, zero_mul, sub_zero] at h
    rw [← hxn]; exact h
  · right
    simp only [Int.cast_one, one_mul] at h
    rw [bL, ← AddCircle.coe_sub]
    exact lt_of_le_of_lt (norm_coe_le _ _) h

abbrev τ : J → ℕ
  | Sum.inl m => m
  | Sum.inr p => p.2

abbrev rH : (j : J) → CE j →+ AddCircle (L (τ j))
  | Sum.inl m => red m
  | Sum.inr _ => AddMonoidHom.id _

lemma norm_rH_le (j : J) (b : CE j) : ‖rH j b‖ ≤ ‖b‖ := by
  cases j with
  | inl m => exact norm_red_le m b
  | inr p => exact le_rfl

def π0 (w : WE) : WX :=
  (∑' p : ℕ × ℕ, lp.single 1 p.2 (w (Sum.inr p))) + ∑' m : ℕ, lp.single 1 m (red m (w (Sum.inl m)))

lemma red_tk (i m : ℕ) : red m (tk i (Sum.inl m)) = 0 := by
  rw [tk_apply_inl]
  split_ifs
  · exact red_bL m
  · exact map_zero _

lemma pi0_inl (i m : ℕ) (a : CE (Sum.inl m)) :
    π0 (tk i + lp.single 1 (Sum.inl m) a) = lp.single 1 m (red m a) := by
  unfold π0
  have h1 : ∑' p : ℕ × ℕ, lp.single 1 p.2 ((tk i + lp.single 1 (Sum.inl m) a) (Sum.inr p)) = 0 :=
    (tsum_congr (g := fun _ => (0 : WX)) fun p => by
      rw [pt_apply, tk_apply_inr, lp.single_apply_ne _ _ _ (by simp), add_zero,
        lp.single_zero]).trans tsum_zero
  have h2 : ∑' m' : ℕ, lp.single 1 m' (red m' ((tk i + lp.single 1 (Sum.inl m) a) (Sum.inl m'))) =
      lp.single 1 m (red m a) := by
    rw [tsum_eq_single m]
    · rw [pt_apply, lp.single_apply_self, map_add, red_tk, zero_add]
    · intro m' hm'
      rw [pt_apply, lp.single_apply_ne _ _ _ (by simpa using hm'), add_zero, red_tk,
        lp.single_zero]
  rw [h1, h2, zero_add]

lemma pi0_inr (i k n : ℕ) (a : CE (Sum.inr (k, n))) :
    π0 (tk i + lp.single 1 (Sum.inr (k, n)) a) = (lp.single 1 n (a : AddCircle (L n)) : WX) := by
  unfold π0
  have h1 : ∑' p : ℕ × ℕ, lp.single 1 p.2 ((tk i + lp.single 1 (Sum.inr (k, n)) a) (Sum.inr p)) =
      (lp.single 1 n (a : AddCircle (L n)) : WX) := by
    rw [tsum_eq_single (k, n)]
    · rw [pt_apply, tk_apply_inr, lp.single_apply_self, zero_add]
    · intro p hp
      rw [pt_apply, tk_apply_inr, lp.single_apply_ne _ _ _ (by simpa using hp), add_zero,
        lp.single_zero]
  have h2 : ∑' m : ℕ, lp.single 1 m (red m ((tk i + lp.single 1 (Sum.inr (k, n)) a) (Sum.inl m)))
      = 0 :=
    (tsum_congr (g := fun _ => (0 : WX)) fun m => by
      rw [pt_apply, lp.single_apply_ne _ _ _ (by simp), add_zero, red_tk,
        lp.single_zero]).trans tsum_zero
  rw [h1, h2, add_zero]

lemma pi0_mk (i : ℕ) (j : J) (a : CE j) :
    π0 (tk i + lp.single 1 j a) = lp.single 1 (τ j) (rH j a) := by
  cases j with
  | inl m => exact pi0_inl i m a
  | inr p => obtain ⟨k, n⟩ := p; exact pi0_inr i k n a

lemma pi0_mem (p : E) : π0 p.1 ∈ SX := by
  rcases repE p with ⟨K, a, rfl⟩ | ⟨k, n, h, a, rfl⟩
  · rw [mkE_val, pi0_mk]; exact single_mem_SX _ _
  · rw [mkE_val, pi0_mk]; exact single_mem_SX _ _

def π (p : E) : X := ⟨π0 p.1, pi0_mem p⟩

lemma π_mk (i : ℕ) (j : J) (hg : Good i j) (a : CE j) :
    π (mkE i j hg a) = mkX (τ j) (rH j a) := Subtype.ext (pi0_mk i j a)

lemma π_mk_inl (i m : ℕ) (hg : Good i (Sum.inl m)) (b : CE (Sum.inl m)) :
    π (mkE i (Sum.inl m) hg b) = mkX m (red m b) := π_mk i _ hg b

lemma π_mk_inr (i k n : ℕ) (hg : Good i (Sum.inr (k, n))) (b : CE (Sum.inr (k, n))) :
    π (mkE i (Sum.inr (k, n)) hg b) = mkX n b := π_mk i _ hg b

lemma π_surj : Function.Surjective π := by
  intro y
  obtain ⟨n, b, hy⟩ := classX y.1 y.2
  have hal : Allowed (n + 2) n := ⟨by omega, by omega⟩
  refine ⟨mkE (n + 2) (Sum.inr (n + 2, n)) (good_loop hal) b, ?_⟩
  rw [π_mk_inr]; exact Subtype.ext hy.symm


/-! Local isometry -/

def vtx (k : ℕ) : E := mkE k (Sum.inl k) (good_bigon k) 0

lemma vtx_val (k : ℕ) : (vtx k).1 = tk k := by
  simp [vtx, mkE_val]

def x0 : X := ⟨0, fun n m _ => Or.inl (by simp)⟩

lemma x0_val : x0.1 = 0 := rfl

lemma dist_vtx (k : ℕ) (j : J) (hg : Good k j) (b : CE j) : dist (mkE k j hg b) (vtx k) = ‖b‖ := by
  rw [Subtype.dist_eq, dist_eq_norm, mkE_val, vtx_val, add_sub_cancel_left,
    lp.norm_single (by norm_num)]

lemma dist_x0 (n : ℕ) (c : AddCircle (L n)) : dist (mkX n c) x0 = ‖c‖ := by
  rw [Subtype.dist_eq, dist_eq_norm, mkX_val, x0_val, sub_zero, lp.norm_single (by norm_num)]

lemma coord_le (p q : E) (x : J) : ‖p.1 x - q.1 x‖ ≤ dist p q := by
  have := lp.norm_apply_le_norm (p := 1) (by norm_num) (p.1 - q.1) x
  rw [lp.coeFn_sub, Pi.sub_apply] at this
  rwa [Subtype.dist_eq, dist_eq_norm]

def Loc (k : ℕ) (j : J) : Prop :=
  j = Sum.inl k ∨ (∃ m, m + 1 = k ∧ j = Sum.inl m) ∨ (∃ n, Allowed k n ∧ j = Sum.inr (k, n))

lemma good_loc {k : ℕ} {j : J} (h : Loc k j) : Good k j := by
  rcases h with rfl | ⟨m, rfl, rfl⟩ | ⟨n, hn, rfl⟩
  · exact good_bigon k
  · exact good_bigon_up m
  · exact good_loop hn

lemma norm_rH_loc {k : ℕ} {j : J} (h : Loc k j) (c : CE j) (hc : ‖c‖ ≤ L k / 2) :
    ‖rH j c‖ = ‖c‖ := by
  rcases h with rfl | ⟨m, rfl, rfl⟩ | ⟨n, hn, rfl⟩
  · exact norm_red_small k c hc
  · exact norm_red_small m c (hc.trans (by have := L_anti (Nat.le_succ m); linarith))
  · rfl

lemma loc_tau_inj {k : ℕ} {j j' : J} (h : Loc k j) (h' : Loc k j') (he : τ j = τ j') : j = j' := by
  rcases h with rfl | ⟨m, rfl, rfl⟩ | ⟨n, ⟨hn1, hn2⟩, rfl⟩ <;>
    rcases h' with rfl | ⟨m', hm', rfl⟩ | ⟨n', ⟨hn1', hn2'⟩, rfl⟩ <;>
    simp only [τ] at he <;>
    first | rfl | (subst he; rfl) | (exfalso; omega)

lemma vc_class (k : ℕ) (q : E) (hq : dist q (vtx k) < L k / 8) :
    ∃ j, ∃ h : Loc k j, ∃ b, q = mkE k j (good_loc h) b := by
  have hc : ∀ x : J, ‖q.1 x - (vtx k).1 x‖ < L k / 8 := fun x => (coord_le q (vtx k) x).trans_lt hq
  have hLk := L_pos k
  rcases repE q with ⟨K, a, rfl⟩ | ⟨k', n, hal, a, rfl⟩
  · rcases lt_trichotomy K k with h | rfl | h
    · by_cases hK : K + 1 = k
      · subst hK
        refine ⟨Sum.inl K, Or.inr (Or.inl ⟨K, rfl, rfl⟩), a - bL K, ?_⟩
        rw [mkE_up, add_sub_cancel]
      · exfalso
        have := hc (Sum.inl (k - 1))
        rw [mkE_val, vtx_val, pt_apply, tk_apply_inl, tk_apply_inl, if_neg (by omega),
          if_pos (by omega), lp.single_apply_ne _ _ _ (by simp; omega), add_zero, zero_sub,
          norm_neg, norm_bL] at this
        have := L_anti (show k - 1 ≤ k by omega)
        linarith
    · exact ⟨_, Or.inl rfl, _, rfl⟩
    · exfalso
      have := hc (Sum.inl k)
      rw [mkE_val, vtx_val, pt_apply, tk_apply_inl, tk_apply_inl, if_pos h, if_neg (lt_irrefl k),
        lp.single_apply_ne _ _ _ (by simp; omega), add_zero, sub_zero, norm_bL] at this
      linarith
  · rcases lt_trichotomy k' k with h | rfl | h
    · exfalso
      have := hc (Sum.inl (k - 1))
      rw [mkE_val, vtx_val, pt_apply, tk_apply_inl, tk_apply_inl, if_neg (by omega),
        if_pos (by omega), lp.single_apply_ne _ _ _ (by simp), add_zero, zero_sub, norm_neg,
        norm_bL] at this
      have := L_anti (show k - 1 ≤ k by omega)
      linarith
    · exact ⟨_, Or.inr (Or.inr ⟨_, hal, rfl⟩), _, rfl⟩
    · exfalso
      have := hc (Sum.inl k)
      rw [mkE_val, vtx_val, pt_apply, tk_apply_inl, tk_apply_inl, if_pos h, if_neg (lt_irrefl k),
        lp.single_apply_ne _ _ _ (by simp), add_zero, sub_zero, norm_bL] at this
      linarith

lemma dist_loc (k : ℕ) (j j' : J) (h : Loc k j) (h' : Loc k j') (b : CE j) (b' : CE j')
    (hb : ‖b‖ < L k / 8) (hb' : ‖b'‖ < L k / 8) :
    dist (π (mkE k j (good_loc h) b)) (π (mkE k j' (good_loc h') b')) =
      dist (mkE k j (good_loc h) b) (mkE k j' (good_loc h') b') := by
  have hLk := L_pos k
  rw [π_mk, π_mk, dist_mkE, Subtype.dist_eq, dist_eq_norm, mkX_val, mkX_val]
  by_cases hjj : j = j'
  · subst hjj
    rw [norm_single_sub_single_eq, norm_single_sub_single_eq, ← map_sub]
    apply norm_rH_loc h
    have := norm_sub_le b b'
    linarith
  · have hτ : τ j ≠ τ j' := fun he => hjj (loc_tau_inj h h' he)
    rw [norm_single_sub_single_ne hτ, norm_single_sub_single_ne hjj,
      norm_rH_loc h b (by linarith), norm_rH_loc h' b' (by linarith)]

lemma vc_isom (k : ℕ) : ∀ x ∈ Metric.ball (vtx k) (L k / 8), ∀ y ∈ Metric.ball (vtx k) (L k / 8),
    dist (π x) (π y) = dist x y := by
  intro x hx y hy
  rw [Metric.mem_ball] at hx hy
  obtain ⟨j, h, b, rfl⟩ := vc_class k x hx
  obtain ⟨j', h', b', rfl⟩ := vc_class k y hy
  rw [dist_vtx] at hx hy
  exact dist_loc k j j' h h' b b' hx hy

lemma vc_image (k : ℕ) : π '' Metric.ball (vtx k) (L k / 8) = Metric.ball x0 (L k / 8) := by
  ext y; constructor
  · rintro ⟨q, hq, rfl⟩
    rw [Metric.mem_ball] at hq ⊢
    obtain ⟨j, h, b, rfl⟩ := vc_class k q hq
    rw [dist_vtx] at hq
    rw [π_mk, dist_x0]
    exact lt_of_le_of_lt (norm_rH_le j b) hq
  · intro hy
    rw [Metric.mem_ball] at hy
    obtain ⟨n, c, hc⟩ := classX y.1 y.2
    have ey : y = mkX n c := Subtype.ext hc
    subst ey
    rw [dist_x0] at hy
    obtain ⟨x, hx, hxn⟩ := exists_rep (L n) c
    have hxc : ‖((x : ℝ) : CE (Sum.inl n))‖ ≤ ‖c‖ := by rw [← hxn]; exact norm_coe_le _ _
    by_cases h1 : n = k
    · subst h1
      refine ⟨mkE n (Sum.inl n) (good_bigon n) ((x : ℝ) : CE (Sum.inl n)), ?_, ?_⟩
      · rw [Metric.mem_ball, dist_vtx]; linarith
      · rw [π_mk_inl]; apply Subtype.ext
        show (lp.single 1 n (red n ((x : ℝ) : CE (Sum.inl n))) : WX) = lp.single 1 n c
        rw [red_coe, hx]
    · by_cases h2 : n + 1 = k
      · subst h2
        refine ⟨mkE (n + 1) (Sum.inl n) (good_bigon_up n) ((x : ℝ) : CE (Sum.inl n)), ?_, ?_⟩
        · rw [Metric.mem_ball, dist_vtx]; linarith
        · rw [π_mk_inl]; apply Subtype.ext
          show (lp.single 1 n (red n ((x : ℝ) : CE (Sum.inl n))) : WX) = lp.single 1 n c
          rw [red_coe, hx]
      · have hal : Allowed k n := ⟨h1, h2⟩
        refine ⟨mkE k (Sum.inr (k, n)) (good_loop hal) c, ?_, ?_⟩
        · rw [Metric.mem_ball, dist_vtx]; exact hy
        · exact π_mk_inr _ _ _ _ _

lemma coordK (q : E) (K : ℕ) :
    (∃ b, q = mkE K (Sum.inl K) (good_bigon K) b) ∨ q.1 (Sum.inl K) = 0 ∨
      q.1 (Sum.inl K) = bL K := by
  rcases repE q with ⟨K', a, rfl⟩ | ⟨k, n, hal, a, rfl⟩
  · by_cases h : K' = K
    · subst h; exact Or.inl ⟨a, rfl⟩
    · right
      rw [mkE_val, pt_apply, tk_apply_inl, lp.single_apply_ne _ _ _ (by simpa using Ne.symm h),
        add_zero]
      split_ifs
      · right; rfl
      · left; rfl
  · right
    rw [mkE_val, pt_apply, tk_apply_inl, lp.single_apply_ne _ _ _ (by simp), add_zero]
    split_ifs
    · right; rfl
    · left; rfl

lemma bc (K : ℕ) (a : CE (Sum.inl K)) (ha1 : L K / 8 ≤ ‖a‖) (ha2 : L (K + 1) / 8 ≤ ‖a - bL K‖) :
    ∃ U : Set E, IsOpen U ∧ mkE K (Sum.inl K) (good_bigon K) a ∈ U ∧ IsOpen (π '' U) ∧
      ∀ x ∈ U, ∀ y ∈ U, dist (π x) (π y) = dist x y := by
  set p := mkE K (Sum.inl K) (good_bigon K) a with hp
  set r := L (K + 1) / 16 with hr
  have hLK := L_anti (Nat.le_succ K)
  have hL1 := L_pos (K + 1)
  have hcl : ∀ q ∈ Metric.ball p r, ∃ b, q = mkE K (Sum.inl K) (good_bigon K) b ∧ ‖b - a‖ < r := by
    intro q hq
    rw [Metric.mem_ball] at hq
    have hc := (coord_le q p (Sum.inl K)).trans_lt hq
    rw [hp, mkE_val, pt_apply, tk_apply_inl, if_neg (lt_irrefl K), lp.single_apply_self,
      zero_add] at hc
    rcases coordK q K with ⟨b, rfl⟩ | h0 | h0
    · refine ⟨b, rfl, ?_⟩
      rw [mkE_val, pt_apply, tk_apply_inl, if_neg (lt_irrefl K), lp.single_apply_self,
        zero_add] at hc
      exact hc
    · rw [h0, zero_sub, norm_neg] at hc; linarith
    · rw [h0, norm_sub_rev] at hc; linarith
  have hdist : ∀ b, dist (mkE K (Sum.inl K) (good_bigon K) b) p = ‖b - a‖ := by
    intro b
    rw [hp, dist_mkE, norm_single_sub_single_eq]
  refine ⟨Metric.ball p r, Metric.isOpen_ball, Metric.mem_ball_self (by rw [hr]; positivity),
    ?_, ?_⟩
  · have : π '' Metric.ball p r = Metric.ball (π p) r := by
      ext y; constructor
      · rintro ⟨q, hq, rfl⟩
        obtain ⟨b, rfl, hb⟩ := hcl q hq
        rw [Metric.mem_ball, hp, π_mk_inl, π_mk_inl, dist_mkX_eq]
        rw [← map_sub]; exact lt_of_le_of_lt (norm_red_le _ _) hb
      · intro hy
        rw [Metric.mem_ball] at hy
        obtain ⟨n, c, hc⟩ := classX y.1 y.2
        have ey : y = mkX n c := Subtype.ext hc
        subst ey
        rw [hp, π_mk_inl] at hy
        by_cases hn : n = K
        · subst hn
          rw [dist_mkX_eq] at hy
          obtain ⟨x, hx, hxn⟩ := exists_rep (L n) (c - red n a)
          refine ⟨mkE n (Sum.inl n) (good_bigon n) (a + ((x : ℝ) : CE (Sum.inl n))), ?_, ?_⟩
          · rw [Metric.mem_ball, hdist, add_sub_cancel_left]
            calc _ ≤ |x| := norm_coe_le _ _
              _ < r := by rw [hxn]; exact hy
          · rw [π_mk_inl]; apply Subtype.ext
            show (lp.single 1 n (red n (a + ((x : ℝ) : CE (Sum.inl n)))) : WX) = lp.single 1 n c
            rw [map_add, red_coe, hx, add_sub_cancel]
        · exfalso
          rw [dist_mkX_ne hn] at hy
          have h3 : ‖red K a‖ < r := by
            have := norm_nonneg c
            linarith
          rcases red_small_inv K a h3 with h4 | h4 <;> linarith
    rw [this]; exact Metric.isOpen_ball
  · intro x hx y hy
    obtain ⟨b, rfl, hb⟩ := hcl x hx
    obtain ⟨b', rfl, hb'⟩ := hcl y hy
    rw [π_mk_inl, π_mk_inl, dist_mkX_eq, dist_mkE, norm_single_sub_single_eq, ← map_sub]
    apply norm_red_small
    have := norm_sub_le (b - a) (b' - a)
    rw [sub_sub_sub_cancel_right] at this
    linarith

lemma coordL (q : E) (k n : ℕ) (hal : Allowed k n) :
    (∃ b, q = mkE k (Sum.inr (k, n)) (good_loop hal) b) ∨ q.1 (Sum.inr (k, n)) = 0 := by
  rcases repE q with ⟨K', a, rfl⟩ | ⟨k', n', hal', a, rfl⟩
  · right
    rw [mkE_val, pt_apply, tk_apply_inr, lp.single_apply_ne _ _ _ (by simp), add_zero]
  · by_cases h : (k', n') = (k, n)
    · rw [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Or.inl ⟨a, rfl⟩
    · right
      rw [mkE_val, pt_apply, tk_apply_inr, lp.single_apply_ne _ _ _ (by simpa using Ne.symm h),
        add_zero]

lemma lc (k n : ℕ) (hal : Allowed k n) (a : CE (Sum.inr (k, n))) (ha : L k / 8 ≤ ‖a‖) :
    ∃ U : Set E, IsOpen U ∧ mkE k (Sum.inr (k, n)) (good_loop hal) a ∈ U ∧ IsOpen (π '' U) ∧
      ∀ x ∈ U, ∀ y ∈ U, dist (π x) (π y) = dist x y := by
  set p := mkE k (Sum.inr (k, n)) (good_loop hal) a with hp
  set r := L k / 16 with hr
  have hL := L_pos k
  have hcl : ∀ q ∈ Metric.ball p r, ∃ b, q = mkE k (Sum.inr (k, n)) (good_loop hal) b := by
    intro q hq
    rw [Metric.mem_ball] at hq
    have hc := (coord_le q p (Sum.inr (k, n))).trans_lt hq
    rw [hp, mkE_val, pt_apply, tk_apply_inr, lp.single_apply_self, zero_add] at hc
    rcases coordL q k n hal with ⟨b, rfl⟩ | h0
    · exact ⟨b, rfl⟩
    · rw [h0, zero_sub, norm_neg] at hc; linarith
  have hdist : ∀ b, dist (mkE k (Sum.inr (k, n)) (good_loop hal) b) p = ‖b - a‖ := by
    intro b
    rw [hp, dist_mkE, norm_single_sub_single_eq]
  refine ⟨Metric.ball p r, Metric.isOpen_ball, Metric.mem_ball_self (by rw [hr]; positivity),
    ?_, ?_⟩
  · have : π '' Metric.ball p r = Metric.ball (π p) r := by
      ext y; constructor
      · rintro ⟨q, hq, rfl⟩
        have hq' := hq
        obtain ⟨b, rfl⟩ := hcl q hq
        rw [Metric.mem_ball, hdist] at hq'
        rw [Metric.mem_ball, hp, π_mk_inr, π_mk_inr, dist_mkX_eq]
        exact hq'
      · intro hy
        rw [Metric.mem_ball] at hy
        obtain ⟨n', c, hc⟩ := classX y.1 y.2
        have ey : y = mkX n' c := Subtype.ext hc
        subst ey
        rw [hp, π_mk_inr] at hy
        by_cases hn : n' = n
        · subst hn
          rw [dist_mkX_eq] at hy
          refine ⟨mkE k (Sum.inr (k, n')) (good_loop hal) c, ?_, ?_⟩
          · rw [Metric.mem_ball, hdist]; exact hy
          · exact π_mk_inr _ _ _ _ _
        · exfalso
          rw [dist_mkX_ne hn] at hy
          have := norm_nonneg c
          linarith
    rw [this]; exact Metric.isOpen_ball
  · intro x hx y hy
    obtain ⟨b, rfl⟩ := hcl x hx
    obtain ⟨b', rfl⟩ := hcl y hy
    rw [π_mk_inr, π_mk_inr, dist_mkX_eq, dist_mkE, norm_single_sub_single_eq]

lemma π_loc : OMA.S_mo_295900.IsLocalIsometry π := by
  intro p
  rcases repE p with ⟨K, a, rfl⟩ | ⟨k, n, hal, a, rfl⟩
  · by_cases h1 : ‖a‖ < L K / 8
    · refine ⟨Metric.ball (vtx K) (L K / 8), Metric.isOpen_ball, ?_, ?_, vc_isom K⟩
      · rw [Metric.mem_ball, dist_vtx]; exact h1
      · rw [vc_image]; exact Metric.isOpen_ball
    · by_cases h2 : ‖a - bL K‖ < L (K + 1) / 8
      · have e : mkE K (Sum.inl K) (good_bigon K) a =
            mkE (K + 1) (Sum.inl K) (good_bigon_up K) (a - bL K) := by
          rw [mkE_up, add_sub_cancel]
        rw [e]
        refine ⟨Metric.ball (vtx (K + 1)) (L (K + 1) / 8), Metric.isOpen_ball, ?_, ?_,
          vc_isom (K + 1)⟩
        · rw [Metric.mem_ball, dist_vtx]; exact h2
        · rw [vc_image]; exact Metric.isOpen_ball
      · exact bc K a (le_of_not_gt h1) (le_of_not_gt h2)
  · by_cases h1 : ‖a‖ < L k / 8
    · refine ⟨Metric.ball (vtx k) (L k / 8), Metric.isOpen_ball, ?_, ?_, vc_isom k⟩
      · rw [Metric.mem_ball, dist_vtx]; exact h1
      · rw [vc_image]; exact Metric.isOpen_ball
    · exact lc k n hal a (le_of_not_gt h1)

/-! Not a covering map -/

lemma not_cov : ¬ IsCoveringMap π := by
  intro hc
  obtain ⟨hdisc, U, hxU, hU, _, H, hH⟩ := hc x0
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x0 hxU
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have hLn : L n < ε := hn
  have hLp := L_pos n
  let γ : ℝ → E := fun t => mkE n (Sum.inl n) (good_bigon n) ((t : ℝ) : CE (Sum.inl n))
  have hγ : Continuous γ := by
    refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun s t => ?_)
    show dist (mkE n (Sum.inl n) (good_bigon n) ((s : ℝ) : CE (Sum.inl n)))
      (mkE n (Sum.inl n) (good_bigon n) ((t : ℝ) : CE (Sum.inl n))) ≤ _
    rw [dist_mkE, norm_single_sub_single_eq, ← AddCircle.coe_sub, NNReal.coe_one, one_mul,
      Real.dist_eq]
    exact norm_coe_le _ _
  have hγU : ∀ t, π (γ t) ∈ U := by
    intro t
    apply hball
    rw [Metric.mem_ball]
    show dist (π (mkE n (Sum.inl n) (good_bigon n) ((t : ℝ) : CE (Sum.inl n)))) x0 < ε
    rw [π_mk_inl, dist_x0, red_coe]
    calc ‖((t : ℝ) : AddCircle (L n))‖ ≤ |L n| / 2 := AddCircle.norm_le_half_period _ hLp.ne'
      _ < ε := by rw [abs_of_pos hLp]; linarith
  let g : ℝ → ↥(π ⁻¹' U) := fun t => ⟨γ t, hγU t⟩
  have hg : Continuous g := hγ.subtype_mk _
  haveI := hdisc
  let f2 : ℝ → ↥(π ⁻¹' {x0}) := fun t => (H (g t)).2
  have hf2 : Continuous f2 := continuous_snd.comp (H.continuous.comp hg)
  have hc2 : f2 0 = f2 (L n) := PreconnectedSpace.constant inferInstance hf2
  have hc1 : (H (g 0)).1 = (H (g (L n))).1 := by
    apply Subtype.ext
    rw [hH, hH]
    show π (γ 0) = π (γ (L n))
    show π (mkE n (Sum.inl n) (good_bigon n) ((0 : ℝ) : CE (Sum.inl n))) =
      π (mkE n (Sum.inl n) (good_bigon n) ((L n : ℝ) : CE (Sum.inl n)))
    rw [π_mk_inl, π_mk_inl]
    apply Subtype.ext
    show (lp.single 1 n (red n ((0 : ℝ) : CE (Sum.inl n))) : WX) =
      lp.single 1 n (red n ((L n : ℝ) : CE (Sum.inl n)))
    rw [red_coe, red_coe, AddCircle.coe_period]
    simp
  have hHe : H (g 0) = H (g (L n)) := Prod.ext hc1 hc2
  have hge := H.injective hHe
  have h3 : (γ 0).1 = (γ (L n)).1 := congrArg (fun z : ↥(π ⁻¹' U) => z.1.1) hge
  have h4 := congrArg (fun w : WE => w (Sum.inl n)) h3
  simp only [γ, mkE_val] at h4
  rw [pt_apply, pt_apply, tk_apply_inl, if_neg (lt_irrefl n), lp.single_apply_self,
    lp.single_apply_self, zero_add, zero_add] at h4
  apply bL_ne n
  rw [bL, ← h4]
  simp

theorem disproof_aux :
    ¬ (∀ (E X : Type) [MetricSpace E] [MetricSpace X] [CompleteSpace E] [CompleteSpace X]
      (π : E → X),
      OMA.S_mo_295900.IsLengthSpace E → OMA.S_mo_295900.IsLengthSpace X →
      Function.Surjective π → OMA.S_mo_295900.IsLocalIsometry π →
      IsCoveringMap π) := by
  intro h
  exact not_cov (h E X π (isLength_of lenE) (isLength_of lenX) π_surj π_loc)

end OMA.mo_295900_proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_295900.main) :=
  OMA.mo_295900_proof.disproof_aux
