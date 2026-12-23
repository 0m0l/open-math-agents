import OMAStatements.S_mo_471281
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Martingale.OptionalStopping

open OMA.S_mo_471281
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace OMA.P_mo_471281

section NormHelpers

lemma euclidSq_nonneg {d : ℕ} (v : Fin d → ℝ) : 0 ≤ euclidSq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma frobSq_nonneg {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) : 0 ≤ frobSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma sq_sub_le_two_sq {a b c : ℝ} : (a - b) ^ 2 ≤ 2 * (a - c) ^ 2 + 2 * (c - b) ^ 2 := by
  nlinarith [sq_nonneg ((a - c) - (c - b))]

lemma sq_add_three_le {a b c : ℝ} : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

lemma frobSq_sub_le {d m : ℕ} (A B M : Matrix (Fin d) (Fin m) ℝ) :
    frobSq (A - B) ≤ 2 * frobSq (A - M) + 2 * frobSq (M - B) := by
  simp only [frobSq, Matrix.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  exact sq_sub_le_two_sq

lemma euclidSq_sub_le {d : ℕ} (u v w : Fin d → ℝ) :
    euclidSq (u - v) ≤ 2 * euclidSq (u - w) + 2 * euclidSq (w - v) := by
  simp only [euclidSq, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  exact sq_sub_le_two_sq

lemma list_map_sum_eq_fin_sum {α M : Type*} [AddCommMonoid M] (l : List α) (f : α → M) :
    (l.map f).sum = ∑ idx : Fin l.length, f (l[idx]) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons, ih]
    have h_len : (∑ idx : Fin (a :: t).length, f (a :: t)[idx]) =
        ∑ idx : Fin (t.length + 1),
          f ((a :: t)[idx.1]'(by rw [List.length_cons]; exact idx.isLt)) :=
      Fintype.sum_equiv (finCongr List.length_cons) _ _ fun _ => rfl
    rw [h_len, Fin.sum_univ_succ]
    simp

lemma list_finRange_map_sum {M : Type*} [AddCommMonoid M] (N : ℕ) (f : Fin N → M) :
    ((List.finRange N).map f).sum = ∑ k : Fin N, f k := by
  rw [list_map_sum_eq_fin_sum]
  exact Fintype.sum_equiv (finCongr List.length_finRange) _ f fun idx => by simp

lemma list_map_sum_matrix_apply {α : Type*} {d m : ℕ} (l : List α)
    (F : α → Matrix (Fin d) (Fin m) ℝ) (i : Fin d) (j : Fin m) :
    (l.map F).sum i j = (l.map fun a => F a i j).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]

lemma simple_eval_entry_eq {T : ℝ} {d m : ℕ} (g : SimpleIntegrand T d m)
    (u : ℝ) (i : Fin d) (j : Fin m) :
    g.eval u i j = ∑ idx : Fin g.pieces.length,
      if g.pieces[idx].1 < u ∧ u ≤ g.pieces[idx].2.1 then g.pieces[idx].2.2 i j else 0 := by
  unfold SimpleIntegrand.eval
  rw [list_map_sum_matrix_apply, list_map_sum_eq_fin_sum]
  refine Finset.sum_congr rfl fun idx _ => ?_
  split_ifs <;> rfl

lemma sigma_entry_sq_le {T C : ℝ} {d m : ℕ}
    (σ : Set.Icc (0 : ℝ) T → (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (hEllip : ∀ (t : Set.Icc (0 : ℝ) T) (x y : Fin d → ℝ),
      (1 / C) * euclidSq y ≤ ∑ i : Fin d, y i * ((σ t x * (σ t x).transpose).mulVec y i) ∧
      ∑ i : Fin d, y i * ((σ t x * (σ t x).transpose).mulVec y i) ≤ C * euclidSq y)
    (t : Set.Icc (0 : ℝ) T) (x : Fin d → ℝ) (i : Fin d) (j : Fin m) :
    (σ t x i j) ^ 2 ≤ C := by
  let y : Fin d → ℝ := Pi.single i 1
  have hy_norm : euclidSq y = 1 := by
    simp only [euclidSq]
    rw [Finset.sum_eq_single i]
    · simp [y]
    · intro b _ hb; simp [y, hb]
    · simp
  have hy_quad : ∑ k : Fin d, y k * ((σ t x * (σ t x).transpose).mulVec y k) =
      ∑ l : Fin m, (σ t x i l) ^ 2 := by
    have h1 : ∀ k : Fin d, y k * ((σ t x * (σ t x).transpose).mulVec y k) =
        if k = i then (σ t x * (σ t x).transpose).mulVec y i else 0 := by
      intro k
      by_cases hk : k = i
      · subst hk; simp [y]
      · simp [y, hk]
    rw [Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, Matrix.mulVec, dotProduct]
    have h2 : ∀ k : Fin d, (σ t x * (σ t x).transpose) i k * y k =
        if k = i then (σ t x * (σ t x).transpose) i i else 0 := by
      intro k
      by_cases hk : k = i
      · subst hk; simp [y]
      · simp [y, hk]
    rw [Finset.sum_congr rfl fun k _ => h2 k, Finset.sum_ite_eq']
    simp [Matrix.mul_apply, Matrix.transpose_apply, sq]
  have hle := (hEllip t x y).2
  rw [hy_norm, mul_one, hy_quad] at hle
  exact le_trans (Finset.single_le_sum (fun l _ => sq_nonneg (σ t x i l)) (Finset.mem_univ j)) hle

lemma sigma_entry_abs_le {T C : ℝ} {d m : ℕ}
    (σ : Set.Icc (0 : ℝ) T → (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (hEllip : ∀ (t : Set.Icc (0 : ℝ) T) (x y : Fin d → ℝ),
      (1 / C) * euclidSq y ≤ ∑ i : Fin d, y i * ((σ t x * (σ t x).transpose).mulVec y i) ∧
      ∑ i : Fin d, y i * ((σ t x * (σ t x).transpose).mulVec y i) ≤ C * euclidSq y)
    (t : Set.Icc (0 : ℝ) T) (x : Fin d → ℝ) (i : Fin d) (j : Fin m) :
    |σ t x i j| ≤ Real.sqrt C := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (sigma_entry_sq_le σ hEllip t x i j)

end NormHelpers

section DyadicApproximation

def clampIcc {T : ℝ} (hT : 0 < T) (s : ℝ) : Set.Icc (0 : ℝ) T :=
  ⟨max 0 (min T s), le_max_left _ _, max_le hT.le (min_le_left _ _)⟩

lemma continuous_clampIcc {T : ℝ} (hT : 0 < T) : Continuous (clampIcc hT) :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _

lemma clampIcc_eq_of_mem {T : ℝ} (hT : 0 < T) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) :
    clampIcc hT s = ⟨s, hs⟩ := by
  ext
  simp [clampIcc, min_eq_right hs.2, max_eq_right hs.1]

noncomputable def sigmaExt {T : ℝ} (hT : 0 < T) {d m : ℕ}
    (σ : Set.Icc (0 : ℝ) T → (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (s : ℝ) (x : Fin d → ℝ) : Matrix (Fin d) (Fin m) ℝ :=
  if s ∈ Set.Icc (0 : ℝ) T then σ (clampIcc hT s) x else 0

lemma sigmaExt_eq {T : ℝ} (hT : 0 < T) {d m : ℕ}
    (σ : Set.Icc (0 : ℝ) T → (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (s : ℝ) (x : Fin d → ℝ) :
    sigmaExt hT σ s x = if hs : s ∈ Set.Icc (0 : ℝ) T then σ ⟨s, hs⟩ x else 0 := by
  by_cases hs : s ∈ Set.Icc (0 : ℝ) T
  · simp [sigmaExt, hs, clampIcc_eq_of_mem hT hs]
  · simp [sigmaExt, hs]

lemma measurable_sigmaExt {T : ℝ} (hT : 0 < T) {d m : ℕ}
    (σ : Set.Icc (0 : ℝ) T → (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (hσ : ∀ (i : Fin d) (j : Fin m),
      Measurable (fun p : Set.Icc (0 : ℝ) T × (Fin d → ℝ) => σ p.1 p.2 i j))
    (i : Fin d) (j : Fin m) :
    Measurable (fun p : ℝ × (Fin d → ℝ) => sigmaExt hT σ p.1 p.2 i j) := by
  have h1 : Measurable (fun p : ℝ × (Fin d → ℝ) => σ (clampIcc hT p.1) p.2 i j) :=
    (hσ i j).comp ((continuous_clampIcc hT).measurable.prodMap measurable_id)
  have hset : MeasurableSet {p : ℝ × (Fin d → ℝ) | p.1 ∈ Set.Icc (0 : ℝ) T} :=
    measurableSet_Icc.preimage measurable_fst
  have h_eq : (fun p : ℝ × (Fin d → ℝ) => sigmaExt hT σ p.1 p.2 i j) =
      fun p => if p.1 ∈ Set.Icc (0 : ℝ) T then σ (clampIcc hT p.1) p.2 i j else 0 := by
    ext p
    simp only [sigmaExt]
    split_ifs <;> rfl
  rw [h_eq]
  exact Measurable.ite hset h1 measurable_const

noncomputable def gridPt (T : ℝ) (n k : ℕ) : ℝ := (k : ℝ) * T / (2 ^ n : ℝ)

lemma gridPt_mono {T : ℝ} (hT : 0 < T) (n : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    gridPt T n k₁ ≤ gridPt T n k₂ := by
  unfold gridPt
  gcongr

lemma gridPt_nonneg {T : ℝ} (hT : 0 < T) (n k : ℕ) : 0 ≤ gridPt T n k := by
  unfold gridPt; positivity

lemma gridPt_le_T {T : ℝ} (hT : 0 < T) (n : ℕ) {k : ℕ} (hk : k ≤ 2 ^ n) :
    gridPt T n k ≤ T := by
  unfold gridPt
  rw [div_le_iff₀ (by positivity)]
  calc (k : ℝ) * T ≤ ((2 ^ n : ℕ) : ℝ) * T := by gcongr
    _ = T * (2 ^ n : ℝ) := by push_cast; ring

lemma gridPt_sub_gridPt (T : ℝ) (n k : ℕ) :
    gridPt T n (k + 1) - gridPt T n k = T / (2 ^ n : ℝ) := by
  unfold gridPt
  push_cast
  ring

lemma gridIoc_subset {T : ℝ} (hT : 0 < T) (n : ℕ) (k : Fin (2 ^ n)) :
    Set.Ioc (gridPt T n k.1) (gridPt T n (k.1 + 1)) ⊆ Set.Ioc 0 T := by
  intro s hs
  exact ⟨lt_of_le_of_lt (gridPt_nonneg hT n k.1) hs.1,
    le_trans hs.2 (gridPt_le_T hT n k.isLt)⟩

lemma gridIoc_pairwise_disjoint {T : ℝ} (hT : 0 < T) (n : ℕ) :
    ((Finset.univ : Finset (Fin (2 ^ n))) : Set (Fin (2 ^ n))).PairwiseDisjoint
      (fun k : Fin (2 ^ n) => Set.Ioc (gridPt T n k.1) (gridPt T n (k.1 + 1))) := by
  intro k₁ _ k₂ _ hne
  rw [Function.onFun, Set.disjoint_iff_inter_eq_empty]
  ext s
  simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false, not_and]
  rintro ⟨h11, h12⟩ h21 h22
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have := gridPt_mono hT n (Nat.succ_le_of_lt hlt)
    linarith
  · have := gridPt_mono hT n (Nat.succ_le_of_lt hgt)
    linarith

lemma iUnion_gridIoc {T : ℝ} (hT : 0 < T) (n : ℕ) :
    (⋃ k : Fin (2 ^ n), Set.Ioc (gridPt T n k.1) (gridPt T n (k.1 + 1))) = Set.Ioc 0 T := by
  apply Set.Subset.antisymm
  · exact Set.iUnion_subset fun k => gridIoc_subset hT n k
  · intro s hs
    have hs0 : 0 < s := hs.1
    have hy_pos : 0 < s * (2 ^ n : ℝ) / T := by positivity
    have hy_le : s * (2 ^ n : ℝ) / T ≤ ((2 ^ n : ℕ) : ℝ) := by
      rw [div_le_iff₀ hT]
      push_cast
      calc s * (2 ^ n : ℝ) ≤ T * (2 ^ n : ℝ) := by gcongr; exact hs.2
        _ = (2 ^ n : ℝ) * T := mul_comm _ _
    let c := Nat.ceil (s * (2 ^ n : ℝ) / T)
    have hc_pos : 1 ≤ c := Nat.one_le_ceil_iff.2 hy_pos
    have hc_le : c ≤ 2 ^ n := Nat.ceil_le.2 hy_le
    let k : Fin (2 ^ n) := ⟨c - 1, by omega⟩
    refine Set.mem_iUnion.2 ⟨k, ?_⟩
    have hk1 : ((c - 1 : ℕ) : ℝ) < s * (2 ^ n : ℝ) / T := by
      rw [← Nat.lt_ceil]
      exact Nat.sub_lt hc_pos zero_lt_one
    have hk2 : s * (2 ^ n : ℝ) / T ≤ (c : ℝ) := Nat.le_ceil _
    have hk_succ : k.1 + 1 = c := Nat.sub_add_cancel hc_pos
    constructor
    · unfold gridPt
      rw [div_lt_iff₀ (by positivity)]
      rw [lt_div_iff₀ hT] at hk1
      linarith
    · unfold gridPt
      rw [hk_succ, le_div_iff₀ (by positivity)]
      rw [div_le_iff₀ hT] at hk2
      linarith

noncomputable def avgMat {T : ℝ} (hT : 0 < T) {d m : ℕ}
    (σ : Set.Icc (0 : ℝ) T → (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (n k : ℕ) (x : Fin d → ℝ) : Matrix (Fin d) (Fin m) ℝ :=
  Matrix.of fun i j =>
    ((2 ^ n : ℝ) / T) * ∫ s in Set.Ioc (gridPt T n k) (gridPt T n (k + 1)),
      sigmaExt hT σ s x i j ∂volume

lemma measurable_avgMat {T : ℝ} (hT : 0 < T) {d m : ℕ}
    (σ : Set.Icc (0 : ℝ) T → (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (hσ : ∀ (i : Fin d) (j : Fin m),
      Measurable (fun p : Set.Icc (0 : ℝ) T × (Fin d → ℝ) => σ p.1 p.2 i j))
    (n k : ℕ) (i : Fin d) (j : Fin m) :
    Measurable (fun x : Fin d → ℝ => avgMat hT σ n k x i j) := by
  have hmeas := measurable_sigmaExt hT σ hσ i j
  have hsm : StronglyMeasurable (fun p : ℝ × (Fin d → ℝ) => sigmaExt hT σ p.1 p.2 i j) :=
    hmeas.stronglyMeasurable
  have hint := hsm.integral_prod_left'
    (μ := volume.restrict (Set.Ioc (gridPt T n k) (gridPt T n (k + 1))))
  exact measurable_const.mul hint.measurable

noncomputable def dyadicSimple {T : ℝ} (hT : 0 < T) {d m : ℕ}
    (σ : Set.Icc (0 : ℝ) T → (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (n : ℕ) (x : Fin d → ℝ) : SimpleIntegrand T d m where
  pieces := (List.finRange (2 ^ n)).map fun k =>
    (gridPt T n k.1, gridPt T n (k.1 + 1), avgMat hT σ n k.1 x)
  valid := by
    intro p hp
    simp only [List.mem_map, List.mem_finRange, true_and] at hp
    rcases hp with ⟨k, rfl⟩
    exact ⟨gridPt_nonneg hT n k.1, gridPt_mono hT n (Nat.le_succ k.1), gridPt_le_T hT n k.isLt⟩

noncomputable def dyadicAvg (T : ℝ) (n : ℕ) (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∑ k : Fin (2 ^ n),
    if gridPt T n k.1 < s ∧ s ≤ gridPt T n (k.1 + 1)
    then ((2 ^ n : ℝ) / T) * ∫ u in Set.Ioc (gridPt T n k.1) (gridPt T n (k.1 + 1)), f u ∂volume
    else 0

lemma dyadicSimple_eval_eq {T : ℝ} (hT : 0 < T) {d m : ℕ}
    (σ : Set.Icc (0 : ℝ) T → (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (n : ℕ) (x : Fin d → ℝ) (s : ℝ) (i : Fin d) (j : Fin m) :
    (dyadicSimple hT σ n x).eval s i j =
      dyadicAvg T n (fun u => sigmaExt hT σ u x i j) s := by
  simp only [SimpleIntegrand.eval, dyadicSimple, dyadicAvg]
  rw [list_map_sum_matrix_apply, List.map_map]
  erw [list_finRange_map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only [Function.comp_apply]
  split_ifs <;> simp [avgMat]

lemma dyadicAvg_eq_on_piece {T : ℝ} (hT : 0 < T) (n : ℕ) (f : ℝ → ℝ)
    (k : Fin (2 ^ n)) {s : ℝ} (hs : s ∈ Set.Ioc (gridPt T n k.1) (gridPt T n (k.1 + 1))) :
    dyadicAvg T n f s =
      ((2 ^ n : ℝ) / T) * ∫ u in Set.Ioc (gridPt T n k.1) (gridPt T n (k.1 + 1)), f u ∂volume := by
  unfold dyadicAvg
  rw [Finset.sum_eq_single k]
  · simp [hs.1, hs.2]
  · intro l _ hl
    have hdisj := gridIoc_pairwise_disjoint hT n (Finset.mem_coe.2 (Finset.mem_univ k))
      (Finset.mem_coe.2 (Finset.mem_univ l)) hl.symm
    have hnot : ¬ (gridPt T n l.1 < s ∧ s ≤ gridPt T n (l.1 + 1)) := by
      intro h
      exact Set.disjoint_left.1 hdisj hs h
    simp [hnot]
  · intro hk; exact absurd (Finset.mem_univ k) hk

lemma dyadicAvg_sub {T : ℝ} (n : ℕ) (f g : ℝ → ℝ)
    (hf : IntegrableOn f (Set.Ioc 0 T) volume) (hg : IntegrableOn g (Set.Ioc 0 T) volume)
    (hT : 0 < T) (s : ℝ) :
    dyadicAvg T n (fun u => f u - g u) s = dyadicAvg T n f s - dyadicAvg T n g s := by
  simp only [dyadicAvg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with hs
  · have hsub := gridIoc_subset hT n k
    rw [integral_sub (hf.mono_set hsub) (hg.mono_set hsub), mul_sub]
  · ring

lemma dyadicAvg_L2_le {T : ℝ} (hT : 0 < T) (n : ℕ) (f : ℝ → ℝ)
    (hf1 : IntegrableOn f (Set.Ioc 0 T) volume)
    (hf2 : IntegrableOn (fun s => (f s) ^ 2) (Set.Ioc 0 T) volume) :
    ∫ s in Set.Ioc 0 T, (dyadicAvg T n f s) ^ 2 ∂volume ≤
      ∫ s in Set.Ioc 0 T, (f s) ^ 2 ∂volume := by
  have hiU : (⋃ k ∈ (Finset.univ : Finset (Fin (2 ^ n))),
      Set.Ioc (gridPt T n k.1) (gridPt T n (k.1 + 1))) = Set.Ioc 0 T := by
    simpa using iUnion_gridIoc hT n
  have hmeas_piece : ∀ k : Fin (2 ^ n),
      MeasurableSet (Set.Ioc (gridPt T n k.1) (gridPt T n (k.1 + 1))) :=
    fun _ => measurableSet_Ioc
  have h_eq_rhs : ∫ s in Set.Ioc 0 T, (f s) ^ 2 ∂volume =
      ∑ k : Fin (2 ^ n), ∫ s in Set.Ioc (gridPt T n k.1) (gridPt T n (k.1 + 1)), (f s) ^ 2 ∂volume := by
    rw [← hiU]
    exact integral_biUnion_finset Finset.univ (fun k _ => hmeas_piece k)
      (gridIoc_pairwise_disjoint hT n) (fun k _ => hf2.mono_set (gridIoc_subset hT n k))
  have h_eq_lhs : ∫ s in Set.Ioc 0 T, (dyadicAvg T n f s) ^ 2 ∂volume =
      ∑ k : Fin (2 ^ n),
        ∫ s in Set.Ioc (gridPt T n k.1) (gridPt T n (k.1 + 1)), (dyadicAvg T n f s) ^ 2 ∂volume := by
    rw [← hiU]
    refine integral_biUnion_finset Finset.univ (fun k _ => hmeas_piece k)
      (gridIoc_pairwise_disjoint hT n) fun k _ => ?_
    refine IntegrableOn.congr_fun
      (integrableOn_const (C := (((2 ^ n : ℝ) / T) *
        ∫ u in Set.Ioc (gridPt T n k.1) (gridPt T n (k.1 + 1)), f u ∂volume) ^ 2)
        measure_Ioc_lt_top.ne)
      (fun s hs => by rw [dyadicAvg_eq_on_piece hT n f k hs]) measurableSet_Ioc
  rw [h_eq_lhs, h_eq_rhs]
  refine Finset.sum_le_sum fun k _ => ?_
  let I := Set.Ioc (gridPt T n k.1) (gridPt T n (k.1 + 1))
  let c := ((2 ^ n : ℝ) / T) * ∫ u in I, f u ∂volume
  have hlen : (volume I).toReal = T / (2 ^ n : ℝ) := by
    simp [I, Real.volume_Ioc, gridPt_sub_gridPt]
    positivity
  have h_lhs_k : ∫ s in I, (dyadicAvg T n f s) ^ 2 ∂volume = (T / (2 ^ n : ℝ)) * c ^ 2 := by
    rw [setIntegral_congr_fun measurableSet_Ioc (fun s hs => by
      rw [dyadicAvg_eq_on_piece hT n f k hs])]
    rw [setIntegral_const, smul_eq_mul, measureReal_def, hlen]
  have h_int_nonneg : 0 ≤ ∫ u in I, (f u - c) ^ 2 ∂volume :=
    setIntegral_nonneg measurableSet_Ioc fun _ _ => sq_nonneg _
  have hf1_k : IntegrableOn f I volume := hf1.mono_set (gridIoc_subset hT n k)
  have hf2_k : IntegrableOn (fun u => (f u) ^ 2) I volume := hf2.mono_set (gridIoc_subset hT n k)
  have h_expand : (fun u => (f u - c) ^ 2) =
      fun u => ((f u) ^ 2 - 2 * c * f u) + c ^ 2 := by
    ext u; ring
  have h_int_sub : IntegrableOn (fun u => (f u) ^ 2 - 2 * c * f u) I volume :=
    hf2_k.sub (hf1_k.const_mul (2 * c))
  rw [h_expand, integral_add h_int_sub (integrableOn_const (C := c ^ 2) measure_Ioc_lt_top.ne),
    integral_sub hf2_k (hf1_k.const_mul (2 * c)), integral_const_mul,
    setIntegral_const, smul_eq_mul, measureReal_def, hlen] at h_int_nonneg
  have h_c_mul : 2 * c * ∫ u in I, f u ∂volume = 2 * (T / (2 ^ n : ℝ)) * c ^ 2 := by
    have h_int_f : ∫ u in I, f u ∂volume = (T / (2 ^ n : ℝ)) * c := by
      simp only [c]
      rw [← mul_assoc]
      have hne : (T / (2 ^ n : ℝ)) * ((2 ^ n : ℝ) / T) = 1 := by
        field_simp [hT.ne']
      rw [hne, one_mul]
    rw [h_int_f]; ring
  rw [h_c_mul] at h_int_nonneg
  rw [h_lhs_k]
  linarith

lemma dyadicAvg_continuous_tendsto {T : ℝ} (hT : 0 < T) (g : ℝ → ℝ) (hg : Continuous g) :
    Filter.Tendsto (fun n => ∫ s in Set.Ioc 0 T, (dyadicAvg T n g s - g s) ^ 2 ∂volume)
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have huc : UniformContinuousOn g (Set.Icc 0 T) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg.continuousOn
  let η : ℝ := Real.sqrt (ε / (2 * T))
  have hη_pos : 0 < η := Real.sqrt_pos.2 (by positivity)
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc η hη_pos
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show 0 < δ / T by positivity)
  have hN_pow : ∀ n ≥ N, T / (2 ^ n : ℝ) < δ := by
    intro n hn
    have h2 : (N : ℝ) + 1 ≤ (2 ^ n : ℝ) := by
      have : N + 1 ≤ 2 ^ n := le_trans (Nat.succ_le_succ hn) (Nat.lt_pow_self (by norm_num))
      exact_mod_cast this
    have h1 : 1 / (2 ^ n : ℝ) < δ / T :=
      lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) h2) hN
    rw [lt_div_iff₀ hT] at h1
    simpa [one_div, mul_comm, div_eq_mul_inv] using h1
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (setIntegral_nonneg measurableSet_Ioc fun _ _ => sq_nonneg _)]
  have hpt : ∀ s ∈ Set.Ioc 0 T, (dyadicAvg T n g s - g s) ^ 2 ≤ ε / (2 * T) := by
    intro s hs
    have hs_mem : s ∈ ⋃ k : Fin (2 ^ n), Set.Ioc (gridPt T n k.1) (gridPt T n (k.1 + 1)) := by
      rw [iUnion_gridIoc hT n]; exact hs
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hs_mem
    rw [dyadicAvg_eq_on_piece hT n g k hk]
    let I := Set.Ioc (gridPt T n k.1) (gridPt T n (k.1 + 1))
    have hlen : (volume I).toReal = T / (2 ^ n : ℝ) := by
      simp [I, Real.volume_Ioc, gridPt_sub_gridPt]
      positivity
    have hsub_gs : g s = ((2 ^ n : ℝ) / T) * ∫ _ in I, g s ∂volume := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, hlen]
      have : ((2 ^ n : ℝ) / T) * (T / (2 ^ n : ℝ)) = 1 := by field_simp [hT.ne']
      rw [← mul_assoc, this, one_mul]
    rw [hsub_gs, ← mul_sub, ← integral_sub (hg.continuousOn.integrableOn_Icc.mono_set
      (Set.Subset.trans (gridIoc_subset hT n k) Set.Ioc_subset_Icc_self))
      (integrableOn_const (C := g s) measure_Ioc_lt_top.ne)]
    have h_abs_int : |((2 ^ n : ℝ) / T) * ∫ u in I, (g u - g s) ∂volume| ≤ η := by
      rw [abs_mul, abs_of_pos (by positivity)]
      calc ((2 ^ n : ℝ) / T) * |∫ u in I, (g u - g s) ∂volume|
          ≤ ((2 ^ n : ℝ) / T) * ∫ u in I, |g u - g s| ∂volume := by
            gcongr; exact abs_integral_le_integral_abs
        _ ≤ ((2 ^ n : ℝ) / T) * ∫ _ in I, η ∂volume := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hη_int : IntegrableOn (fun _ => η) I volume :=
              integrableOn_const measure_Ioc_lt_top.ne
            refine setIntegral_mono_on ?_ hη_int measurableSet_Ioc fun u hu => ?_
            · exact (hg.continuousOn.sub continuousOn_const).abs.integrableOn_Icc.mono_set
                (Set.Subset.trans (gridIoc_subset hT n k) Set.Ioc_subset_Icc_self)
            · have hu_icc : u ∈ Set.Icc 0 T :=
                Set.Ioc_subset_Icc_self (gridIoc_subset hT n k hu)
              have hs_icc : s ∈ Set.Icc 0 T := Set.Ioc_subset_Icc_self hs
              have hdist : dist u s < δ := by
                rw [Real.dist_eq]
                have ha := gridPt_sub_gridPt T n k.1
                have h1 : |u - s| ≤ gridPt T n (k.1 + 1) - gridPt T n k.1 :=
                  abs_sub_le_iff.2 ⟨by linarith [hu.2, hk.1], by linarith [hu.1, hk.2]⟩
                linarith [hN_pow n hn]
              exact (hδ u hu_icc s hs_icc hdist).le
        _ = η := by
            rw [setIntegral_const, smul_eq_mul, measureReal_def, hlen]
            have : ((2 ^ n : ℝ) / T) * (T / (2 ^ n : ℝ)) = 1 := by field_simp [hT.ne']
            rw [← mul_assoc, this, one_mul]
    calc (((2 ^ n : ℝ) / T) * ∫ u in I, (g u - g s) ∂volume) ^ 2
        = |((2 ^ n : ℝ) / T) * ∫ u in I, (g u - g s) ∂volume| ^ 2 := (sq_abs _).symm
      _ ≤ η ^ 2 := by gcongr
      _ = ε / (2 * T) := Real.sq_sqrt (by positivity)
  calc ∫ s in Set.Ioc 0 T, (dyadicAvg T n g s - g s) ^ 2 ∂volume
      ≤ ∫ _ in Set.Ioc 0 T, (ε / (2 * T)) ∂volume := by
        have h_const_int : IntegrableOn (fun _ : ℝ => ε / (2 * T)) (Set.Ioc 0 T) volume :=
          integrableOn_const measure_Ioc_lt_top.ne
        refine setIntegral_mono_on ?_ h_const_int measurableSet_Ioc hpt
        have hiU : (⋃ k : Fin (2 ^ n), Set.Ioc (gridPt T n k.1) (gridPt T n (k.1 + 1))) = Set.Ioc 0 T :=
          iUnion_gridIoc hT n
        rw [← hiU, integrableOn_finite_iUnion]
        intro k
        have h_piece_int : IntegrableOn
            (fun s => (((2 ^ n : ℝ) / T) *
              ∫ u in Set.Ioc (gridPt T n k.1) (gridPt T n (k.1 + 1)), g u ∂volume - g s) ^ 2)
            (Set.Ioc (gridPt T n k.1) (gridPt T n (k.1 + 1))) volume :=
          (((continuousOn_const (c := ((2 ^ n : ℝ) / T) *
              ∫ u in Set.Ioc (gridPt T n k.1) (gridPt T n (k.1 + 1)), g u ∂volume)).sub
            hg.continuousOn).pow 2).integrableOn_Icc.mono_set
            (Set.Subset.trans (gridIoc_subset hT n k) Set.Ioc_subset_Icc_self)
        exact h_piece_int.congr_fun
          (fun s hs => by rw [dyadicAvg_eq_on_piece hT n g k hs]) measurableSet_Ioc
    _ = ε / 2 := by
        rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal hT.le]
        field_simp [hT.ne']
    _ < ε := by linarith

lemma integrableOn_dyadicAvg_sub {T : ℝ} (hT : 0 < T) (n : ℕ) (h : ℝ → ℝ)
    (hh : IntegrableOn h (Set.Ioc 0 T) volume) (hh2 : IntegrableOn (fun s => (h s) ^ 2) (Set.Ioc 0 T) volume) :
    IntegrableOn (fun s => (dyadicAvg T n h s - h s) ^ 2) (Set.Ioc 0 T) volume := by
  have hiU : (⋃ k : Fin (2 ^ n), Set.Ioc (gridPt T n k.1) (gridPt T n (k.1 + 1))) = Set.Ioc 0 T :=
    iUnion_gridIoc hT n
  rw [← hiU, integrableOn_finite_iUnion]
  intro k
  let I := Set.Ioc (gridPt T n k.1) (gridPt T n (k.1 + 1))
  let c := ((2 ^ n : ℝ) / T) * ∫ u in I, h u ∂volume
  have h1 : IntegrableOn (fun s => (c ^ 2 - 2 * c * h s) + (h s) ^ 2) I volume := by
    refine (((integrableOn_const (C := c ^ 2) measure_Ioc_lt_top.ne).sub
      ((hh.mono_set (gridIoc_subset hT n k)).const_mul (2 * c))).add
      (hh2.mono_set (gridIoc_subset hT n k))).congr_fun (fun s _ => ?_) measurableSet_Ioc
    simp [Pi.sub_apply, Pi.add_apply]
  have h2 : IntegrableOn (fun s => (c - h s) ^ 2) I volume :=
    h1.congr_fun (fun s _ => by ring) measurableSet_Ioc
  exact h2.congr_fun (fun s hs => by rw [dyadicAvg_eq_on_piece hT n h k hs]) measurableSet_Ioc

lemma dyadicAvg_tendsto {T : ℝ} (hT : 0 < T) (f : ℝ → ℝ) (hf_meas : Measurable f)
    {M : ℝ} (hf_bd : ∀ s ∈ Set.Icc (0 : ℝ) T, |f s| ≤ M) :
    Filter.Tendsto (fun n => ∫ s in Set.Icc 0 T, (dyadicAvg T n f s - f s) ^ 2 ∂volume)
      Filter.atTop (nhds 0) := by
  have h_icc_ioc : ∀ n,
      ∫ s in Set.Icc 0 T, (dyadicAvg T n f s - f s) ^ 2 ∂volume =
      ∫ s in Set.Ioc 0 T, (dyadicAvg T n f s - f s) ^ 2 ∂volume :=
    fun _ => integral_Icc_eq_integral_Ioc
  simp_rw [h_icc_ioc]
  rw [Metric.tendsto_atTop]
  intro ε hε
  let f_ind : ℝ → ℝ := (Set.Icc 0 T).indicator f
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg _) (hf_bd 0 ⟨le_rfl, hT.le⟩)
  have hf_ind_meas : Measurable f_ind := hf_meas.indicator measurableSet_Icc
  have hf_memLp : MemLp f_ind (ENNReal.ofReal 2) volume := by
    refine ⟨hf_ind_meas.aestronglyMeasurable, ?_⟩
    have h1 : eLpNorm f_ind (ENNReal.ofReal 2) volume ≤
        eLpNorm ((Set.Icc 0 T).indicator (fun _ => M)) (ENNReal.ofReal 2) volume := by
      refine eLpNorm_mono_enorm fun s => ?_
      by_cases hs : s ∈ Set.Icc 0 T
      · simp [f_ind, hs, Real.enorm_eq_ofReal_abs, abs_of_nonneg hM_nonneg]
        exact ENNReal.ofReal_le_ofReal (hf_bd s hs)
      · simp [f_ind, hs]
    refine lt_of_le_of_lt h1 ?_
    have h2 : eLpNorm ((Set.Icc 0 T).indicator (fun _ => M)) (ENNReal.ofReal 2) volume ≤
        ‖M‖ₑ * (volume (Set.Icc (0 : ℝ) T)) ^ (1 / (ENNReal.ofReal 2).toReal) :=
      eLpNorm_indicator_const_le _ _
    refine lt_of_le_of_lt h2 (ENNReal.mul_lt_top ENNReal.coe_lt_top ?_)
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) (by simp)
  have hη : 0 < ε / 10 := by positivity
  obtain ⟨g, _, hg_int, hg_cont, hg_memLp⟩ :=
    hf_memLp.exists_hasCompactSupport_integral_rpow_sub_le (by norm_num) hη
  have hg_L2 : ∫ s in Set.Ioc 0 T, (f s - g s) ^ 2 ∂volume ≤ ε / 10 := by
    rw [← integral_Icc_eq_integral_Ioc]
    have h_le : ∫ s in Set.Icc 0 T, (f s - g s) ^ 2 ∂volume =
        ∫ s in Set.Icc 0 T, ‖f_ind s - g s‖ ^ (2 : ℝ) ∂volume := by
      refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
      simp [f_ind, hs, Real.norm_eq_abs, sq_abs]
    rw [h_le]
    have h_sub_mem : MemLp (fun s => f_ind s - g s) (ENNReal.ofReal 2) volume :=
      hf_memLp.sub hg_memLp
    have h_int_sq : Integrable (fun s => ‖f_ind s - g s‖ ^ (2 : ℝ)) volume := by
      have h_int_nat : Integrable (fun s => ‖f_ind s - g s‖ ^ (2 : ℕ)) volume := by
        rw [← memLp_two_iff_integrable_sq_norm (h_sub_mem.aestronglyMeasurable)]
        simpa using h_sub_mem
      simpa only [Real.rpow_two] using h_int_nat
    calc ∫ s in Set.Icc 0 T, ‖f_ind s - g s‖ ^ (2 : ℝ) ∂volume
        ≤ ∫ s, ‖f_ind s - g s‖ ^ (2 : ℝ) ∂volume :=
          setIntegral_le_integral h_int_sq (Filter.Eventually.of_forall fun _ => by positivity)
      _ ≤ ε / 10 := hg_int
  have hf_int1 : IntegrableOn f (Set.Ioc 0 T) volume := by
    refine (integrableOn_const (C := M) measure_Ioc_lt_top.ne).mono'
      hf_meas.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_eq_abs]
    exact hf_bd s (Set.Ioc_subset_Icc_self hs)
  have hf_int2 : IntegrableOn (fun s => (f s) ^ 2) (Set.Ioc 0 T) volume := by
    refine (integrableOn_const (C := M ^ 2) measure_Ioc_lt_top.ne).mono'
      (hf_meas.pow_const 2).aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hf_bd s (Set.Ioc_subset_Icc_self hs)) 2
  have hg_int1 : IntegrableOn g (Set.Ioc 0 T) volume :=
    hg_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hg_int2 : IntegrableOn (fun s => (g s) ^ 2) (Set.Ioc 0 T) volume :=
    (hg_cont.continuousOn.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hfg_int1 : IntegrableOn (fun s => f s - g s) (Set.Ioc 0 T) volume := hf_int1.sub hg_int1
  have hfg_int2 : IntegrableOn (fun s => (f s - g s) ^ 2) (Set.Ioc 0 T) volume := by
    refine ((hf_int2.add hg_int2).const_mul 2).mono'
      ((hf_meas.sub hg_cont.measurable).pow_const 2).aestronglyMeasurable.restrict ?_
    filter_upwards with s
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Pi.add_apply]
    nlinarith [sq_nonneg (f s + g s)]
  have hg_tend := dyadicAvg_continuous_tendsto hT g hg_cont
  rw [Metric.tendsto_atTop] at hg_tend
  obtain ⟨N, hN⟩ := hg_tend (ε / 10) hη
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (setIntegral_nonneg measurableSet_Ioc fun _ _ => sq_nonneg _)]
  have h_diff_eq : ∀ s, (dyadicAvg T n f s - f s) ^ 2 ≤
      3 * ((dyadicAvg T n (fun u => f u - g u) s) ^ 2 +
        (dyadicAvg T n g s - g s) ^ 2 + (g s - f s) ^ 2) := by
    intro s
    have h_id : dyadicAvg T n f s - f s =
        dyadicAvg T n (fun u => f u - g u) s + (dyadicAvg T n g s - g s) + (g s - f s) := by
      rw [dyadicAvg_sub n f g hf_int1 hg_int1 hT s]
      ring
    rw [h_id]
    exact sq_add_three_le
  have h_int_a : IntegrableOn (fun s => (dyadicAvg T n (fun u => f u - g u) s) ^ 2)
      (Set.Ioc 0 T) volume := by
    have hiU : (⋃ k : Fin (2 ^ n), Set.Ioc (gridPt T n k.1) (gridPt T n (k.1 + 1))) = Set.Ioc 0 T :=
      iUnion_gridIoc hT n
    rw [← hiU, integrableOn_finite_iUnion]
    intro k
    exact IntegrableOn.congr_fun
      (integrableOn_const (C := (((2 ^ n : ℝ) / T) *
        ∫ u in Set.Ioc (gridPt T n k.1) (gridPt T n (k.1 + 1)), (f u - g u) ∂volume) ^ 2)
        measure_Ioc_lt_top.ne)
      (fun s hs => by rw [dyadicAvg_eq_on_piece hT n _ k hs]) measurableSet_Ioc
  have h_int_b : IntegrableOn (fun s => (dyadicAvg T n g s - g s) ^ 2) (Set.Ioc 0 T) volume :=
    integrableOn_dyadicAvg_sub hT n g hg_int1 hg_int2
  have h_int_c : IntegrableOn (fun s => (g s - f s) ^ 2) (Set.Ioc 0 T) volume := by
    simpa only [neg_sub, sub_sq] using hfg_int2.congr_fun (fun s _ => by ring) measurableSet_Ioc
  have h_int_f : IntegrableOn (fun s => (dyadicAvg T n f s - f s) ^ 2) (Set.Ioc 0 T) volume :=
    integrableOn_dyadicAvg_sub hT n f hf_int1 hf_int2
  have h_n := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (setIntegral_nonneg measurableSet_Ioc fun _ _ => sq_nonneg _)] at h_n
  have h_int_ab : IntegrableOn (fun s => (dyadicAvg T n (fun u => f u - g u) s) ^ 2 +
      (dyadicAvg T n g s - g s) ^ 2) (Set.Ioc 0 T) volume := h_int_a.add h_int_b
  have h_int_abc : IntegrableOn (fun s => (dyadicAvg T n (fun u => f u - g u) s) ^ 2 +
      (dyadicAvg T n g s - g s) ^ 2 + (g s - f s) ^ 2) (Set.Ioc 0 T) volume :=
    h_int_ab.add h_int_c
  calc ∫ s in Set.Ioc 0 T, (dyadicAvg T n f s - f s) ^ 2 ∂volume
      ≤ ∫ s in Set.Ioc 0 T, 3 * ((dyadicAvg T n (fun u => f u - g u) s) ^ 2 +
          (dyadicAvg T n g s - g s) ^ 2 + (g s - f s) ^ 2) ∂volume :=
        setIntegral_mono_on h_int_f (h_int_abc.const_mul 3)
          measurableSet_Ioc fun s _ => h_diff_eq s
    _ = 3 * (∫ s in Set.Ioc 0 T, (dyadicAvg T n (fun u => f u - g u) s) ^ 2 ∂volume +
          ∫ s in Set.Ioc 0 T, (dyadicAvg T n g s - g s) ^ 2 ∂volume +
          ∫ s in Set.Ioc 0 T, (g s - f s) ^ 2 ∂volume) := by
        rw [integral_const_mul, integral_add h_int_ab h_int_c,
          integral_add h_int_a h_int_b]
    _ ≤ 3 * (ε / 10 + ε / 10 + ε / 10) := by
        have h1 : ∫ s in Set.Ioc 0 T, (dyadicAvg T n (fun u => f u - g u) s) ^ 2 ∂volume ≤
            ε / 10 := le_trans (dyadicAvg_L2_le hT n _ hfg_int1 hfg_int2) hg_L2
        have h3 : ∫ s in Set.Ioc 0 T, (g s - f s) ^ 2 ∂volume ≤ ε / 10 := by
          simpa only [sub_sq] using hg_L2.trans_eq' (setIntegral_congr_fun measurableSet_Ioc
            fun s _ => by ring)
        linarith [h_n]
    _ < ε := by linarith

end DyadicApproximation

section MeasurableSubsequence

noncomputable def err {T : ℝ} (hT : 0 < T) {d m : ℕ}
    (σ : Set.Icc (0 : ℝ) T → (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (x : Fin d → ℝ) (n : ℕ) : ℝ :=
  ∫ s in Set.Icc 0 T, frobSq ((dyadicSimple hT σ n x).eval s - sigmaExt hT σ s x) ∂volume

lemma measurable_dyadicSimple_eval {T : ℝ} (hT : 0 < T) {d m : ℕ}
    (σ : Set.Icc (0 : ℝ) T → (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (hσ : ∀ (i : Fin d) (j : Fin m),
      Measurable (fun p : Set.Icc (0 : ℝ) T × (Fin d → ℝ) => σ p.1 p.2 i j))
    (n : ℕ) (i : Fin d) (j : Fin m) :
    Measurable (fun p : ℝ × (Fin d → ℝ) => (dyadicSimple hT σ n p.2).eval p.1 i j) := by
  simp_rw [dyadicSimple_eval_eq, dyadicAvg]
  refine Finset.measurable_sum _ fun k _ => ?_
  have hset : MeasurableSet {p : ℝ × (Fin d → ℝ) |
      gridPt T n k.1 < p.1 ∧ p.1 ≤ gridPt T n (k.1 + 1)} :=
    measurableSet_Ioc.preimage measurable_fst
  have havg : Measurable (fun p : ℝ × (Fin d → ℝ) => avgMat hT σ n k.1 p.2 i j) :=
    (measurable_avgMat hT σ hσ n k.1 i j).comp measurable_snd
  have h_eq : (fun p : ℝ × (Fin d → ℝ) =>
      if gridPt T n k.1 < p.1 ∧ p.1 ≤ gridPt T n (k.1 + 1) then
        ((2 ^ n : ℝ) / T) * ∫ u in Set.Ioc (gridPt T n k.1) (gridPt T n (k.1 + 1)),
          sigmaExt hT σ u p.2 i j ∂volume else 0) =
      fun p : ℝ × (Fin d → ℝ) =>
        if gridPt T n k.1 < p.1 ∧ p.1 ≤ gridPt T n (k.1 + 1) then
          avgMat hT σ n k.1 p.2 i j else 0 := rfl
  rw [h_eq]
  exact Measurable.ite hset havg measurable_const

lemma measurable_err {T : ℝ} (hT : 0 < T) {d m : ℕ}
    (σ : Set.Icc (0 : ℝ) T → (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (hσ : ∀ (i : Fin d) (j : Fin m),
      Measurable (fun p : Set.Icc (0 : ℝ) T × (Fin d → ℝ) => σ p.1 p.2 i j))
    (n : ℕ) :
    Measurable (fun x : Fin d → ℝ => err hT σ x n) := by
  have h_meas : Measurable (fun p : ℝ × (Fin d → ℝ) =>
      frobSq ((dyadicSimple hT σ n p.2).eval p.1 - sigmaExt hT σ p.1 p.2)) := by
    refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
    exact ((measurable_dyadicSimple_eval hT σ hσ n i j).sub
      (measurable_sigmaExt hT σ hσ i j)).pow_const 2
  exact (h_meas.stronglyMeasurable.integral_prod_left'
    (μ := volume.restrict (Set.Icc 0 T))).measurable

lemma integrableOn_dyadicAvg_sigmaExt_Icc {T C : ℝ} (hT : 0 < T) {d m : ℕ}
    (σ : Set.Icc (0 : ℝ) T → (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (hσ : ∀ (i : Fin d) (j : Fin m),
      Measurable (fun p : Set.Icc (0 : ℝ) T × (Fin d → ℝ) => σ p.1 p.2 i j))
    (hEllip : ∀ (t : Set.Icc (0 : ℝ) T) (x y : Fin d → ℝ),
      (1 / C) * euclidSq y ≤ ∑ i : Fin d, y i * ((σ t x * (σ t x).transpose).mulVec y i) ∧
      ∑ i : Fin d, y i * ((σ t x * (σ t x).transpose).mulVec y i) ≤ C * euclidSq y)
    (x : Fin d → ℝ) (n : ℕ) (i : Fin d) (j : Fin m) :
    IntegrableOn
      (fun s => (dyadicAvg T n (fun u => sigmaExt hT σ u x i j) s - sigmaExt hT σ s x i j) ^ 2)
      (Set.Icc 0 T) volume := by
  rw [IntegrableOn, (Measure.restrict_congr_set Ioc_ae_eq_Icc.symm)]
  refine integrableOn_dyadicAvg_sub hT n _ ?_ ?_
  · refine (integrableOn_const (C := Real.sqrt C) measure_Ioc_lt_top.ne).mono'
      ((measurable_sigmaExt hT σ hσ i j).comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_eq_abs, sigmaExt_eq, dif_pos (Set.Ioc_subset_Icc_self hs)]
    exact sigma_entry_abs_le σ hEllip ⟨s, Set.Ioc_subset_Icc_self hs⟩ x i j
  · refine (integrableOn_const (C := C) measure_Ioc_lt_top.ne).mono'
      (((measurable_sigmaExt hT σ hσ i j).comp
        (measurable_id.prodMk measurable_const)).pow_const 2).aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sigmaExt_eq,
      dif_pos (Set.Ioc_subset_Icc_self hs)]
    exact sigma_entry_sq_le σ hEllip ⟨s, Set.Ioc_subset_Icc_self hs⟩ x i j

lemma err_tendsto {T C : ℝ} (hT : 0 < T) {d m : ℕ}
    (σ : Set.Icc (0 : ℝ) T → (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (hσ : ∀ (i : Fin d) (j : Fin m),
      Measurable (fun p : Set.Icc (0 : ℝ) T × (Fin d → ℝ) => σ p.1 p.2 i j))
    (hEllip : ∀ (t : Set.Icc (0 : ℝ) T) (x y : Fin d → ℝ),
      (1 / C) * euclidSq y ≤ ∑ i : Fin d, y i * ((σ t x * (σ t x).transpose).mulVec y i) ∧
      ∑ i : Fin d, y i * ((σ t x * (σ t x).transpose).mulVec y i) ≤ C * euclidSq y)
    (x : Fin d → ℝ) :
    Filter.Tendsto (err hT σ x) Filter.atTop (nhds 0) := by
  have h_sum_eq : ∀ n, err hT σ x n = ∑ i : Fin d, ∑ j : Fin m,
      ∫ s in Set.Icc 0 T,
        (dyadicAvg T n (fun u => sigmaExt hT σ u x i j) s - sigmaExt hT σ s x i j) ^ 2 ∂volume := by
    intro n
    unfold err frobSq
    simp only [Matrix.sub_apply, dyadicSimple_eval_eq]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum]
      intro j _
      exact integrableOn_dyadicAvg_sigmaExt_Icc hT σ hσ hEllip x n i j
    · intro i _
      exact integrable_finsetSum _ fun j _ =>
        integrableOn_dyadicAvg_sigmaExt_Icc hT σ hσ hEllip x n i j
  change Filter.Tendsto (fun n => err hT σ x n) Filter.atTop (nhds 0)
  simp_rw [h_sum_eq]
  rw [show (nhds (0 : ℝ)) = nhds (∑ _i : Fin d, ∑ _j : Fin m, (0 : ℝ)) by simp]
  refine tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j _ => ?_
  refine dyadicAvg_tendsto hT (fun s => sigmaExt hT σ s x i j)
    ((measurable_sigmaExt hT σ hσ i j).comp (measurable_id.prodMk measurable_const))
    (M := Real.sqrt C) fun s hs => ?_
  rw [sigmaExt_eq, dif_pos hs]
  exact sigma_entry_abs_le σ hEllip ⟨s, hs⟩ x i j

lemma exists_err_le {T C : ℝ} (hT : 0 < T) {d m : ℕ}
    (σ : Set.Icc (0 : ℝ) T → (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (hσ : ∀ (i : Fin d) (j : Fin m),
      Measurable (fun p : Set.Icc (0 : ℝ) T × (Fin d → ℝ) => σ p.1 p.2 i j))
    (hEllip : ∀ (t : Set.Icc (0 : ℝ) T) (x y : Fin d → ℝ),
      (1 / C) * euclidSq y ≤ ∑ i : Fin d, y i * ((σ t x * (σ t x).transpose).mulVec y i) ∧
      ∑ i : Fin d, y i * ((σ t x * (σ t x).transpose).mulVec y i) ≤ C * euclidSq y)
    (r : ℕ) (x : Fin d → ℝ) :
    ∃ n : ℕ, err hT σ x n ≤ (1 / 16 : ℝ) ^ (r + 1) := by
  have ht := err_tendsto hT σ hσ hEllip x
  rw [Metric.tendsto_atTop] at ht
  obtain ⟨N, hN⟩ := ht ((1 / 16 : ℝ) ^ (r + 1)) (by positivity)
  refine ⟨N, ?_⟩
  have h1 := hN N le_rfl
  rw [Real.dist_eq, sub_zero] at h1
  exact (le_abs_self _).trans h1.le

noncomputable def N_idx {T C : ℝ} (hT : 0 < T) {d m : ℕ}
    (σ : Set.Icc (0 : ℝ) T → (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (hσ : ∀ (i : Fin d) (j : Fin m),
      Measurable (fun p : Set.Icc (0 : ℝ) T × (Fin d → ℝ) => σ p.1 p.2 i j))
    (hEllip : ∀ (t : Set.Icc (0 : ℝ) T) (x y : Fin d → ℝ),
      (1 / C) * euclidSq y ≤ ∑ i : Fin d, y i * ((σ t x * (σ t x).transpose).mulVec y i) ∧
      ∑ i : Fin d, y i * ((σ t x * (σ t x).transpose).mulVec y i) ≤ C * euclidSq y)
    (r : ℕ) (x : Fin d → ℝ) : ℕ :=
  @Nat.find (fun n => err hT σ x n ≤ (1 / 16 : ℝ) ^ (r + 1)) (Classical.decPred _)
    (exists_err_le hT σ hσ hEllip r x)

lemma measurable_N_idx {T C : ℝ} (hT : 0 < T) {d m : ℕ}
    (σ : Set.Icc (0 : ℝ) T → (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (hσ : ∀ (i : Fin d) (j : Fin m),
      Measurable (fun p : Set.Icc (0 : ℝ) T × (Fin d → ℝ) => σ p.1 p.2 i j))
    (hEllip : ∀ (t : Set.Icc (0 : ℝ) T) (x y : Fin d → ℝ),
      (1 / C) * euclidSq y ≤ ∑ i : Fin d, y i * ((σ t x * (σ t x).transpose).mulVec y i) ∧
      ∑ i : Fin d, y i * ((σ t x * (σ t x).transpose).mulVec y i) ≤ C * euclidSq y)
    (r : ℕ) :
    Measurable (N_idx hT σ hσ hEllip r) := by
  refine measurable_to_countable' fun n => ?_
  have hpre : N_idx hT σ hσ hEllip r ⁻¹' {n} =
      {x | err hT σ x n ≤ (1 / 16 : ℝ) ^ (r + 1)} ∩
      ⋂ k ∈ Finset.range n, {x | (1 / 16 : ℝ) ^ (r + 1) < err hT σ x k} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_iInter, Finset.mem_range, N_idx, Nat.find_eq_iff, not_le]
  rw [hpre]
  refine (measurableSet_le (measurable_err hT σ hσ n) measurable_const).inter ?_
  exact Finset.measurableSet_biInter _ fun k _ =>
    measurableSet_lt measurable_const (measurable_err hT σ hσ k)

noncomputable def h_simple {T C : ℝ} (hT : 0 < T) {d m : ℕ}
    (σ : Set.Icc (0 : ℝ) T → (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (hσ : ∀ (i : Fin d) (j : Fin m),
      Measurable (fun p : Set.Icc (0 : ℝ) T × (Fin d → ℝ) => σ p.1 p.2 i j))
    (hEllip : ∀ (t : Set.Icc (0 : ℝ) T) (x y : Fin d → ℝ),
      (1 / C) * euclidSq y ≤ ∑ i : Fin d, y i * ((σ t x * (σ t x).transpose).mulVec y i) ∧
      ∑ i : Fin d, y i * ((σ t x * (σ t x).transpose).mulVec y i) ≤ C * euclidSq y)
    (r : ℕ) (x : Fin d → ℝ) : SimpleIntegrand T d m :=
  dyadicSimple hT σ (N_idx hT σ hσ hEllip r x) x

lemma err_h_simple_le {T C : ℝ} (hT : 0 < T) {d m : ℕ}
    (σ : Set.Icc (0 : ℝ) T → (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (hσ : ∀ (i : Fin d) (j : Fin m),
      Measurable (fun p : Set.Icc (0 : ℝ) T × (Fin d → ℝ) => σ p.1 p.2 i j))
    (hEllip : ∀ (t : Set.Icc (0 : ℝ) T) (x y : Fin d → ℝ),
      (1 / C) * euclidSq y ≤ ∑ i : Fin d, y i * ((σ t x * (σ t x).transpose).mulVec y i) ∧
      ∑ i : Fin d, y i * ((σ t x * (σ t x).transpose).mulVec y i) ≤ C * euclidSq y)
    (r : ℕ) (x : Fin d → ℝ) :
    ∫ s in Set.Icc 0 T,
      frobSq ((h_simple hT σ hσ hEllip r x).eval s - sigmaExt hT σ s x) ∂volume ≤
      (1 / 16 : ℝ) ^ (r + 1) :=
  @Nat.find_spec (fun n => err hT σ x n ≤ (1 / 16 : ℝ) ^ (r + 1)) (Classical.decPred _)
    (exists_err_le hT σ hσ hEllip r x)

end MeasurableSubsequence

section JointMeasurability

lemma measurable_B_uncurry {T : ℝ} {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ℱ : ℝ → MeasurableSpace Ω) (hF : UsualConditions P ℱ)
    (B : ℝ → Ω → (Fin m → ℝ)) (hB : IsBrownianMotion P ℱ m B) :
    Measurable (fun p : Set.Icc (0 : ℝ) T × Ω => B p.1.1 p.2) := by
  have hsm := stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
    (u := fun (t : Set.Icc (0 : ℝ) T) ω => B t.1 ω)
    (fun ω => (hB.continuous_paths ω).comp continuous_subtype_val)
    (fun t => ((hB.adapted t.1 t.2.1).mono (hF.le t.1) le_rfl).stronglyMeasurable)
  exact hsm.measurable

lemma measurable_dyadicSimple_itoSum {T : ℝ} (hT : 0 < T) {d m : ℕ}
    (σ : Set.Icc (0 : ℝ) T → (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (hσ : ∀ (i : Fin d) (j : Fin m),
      Measurable (fun p : Set.Icc (0 : ℝ) T × (Fin d → ℝ) => σ p.1 p.2 i j))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ℱ : ℝ → MeasurableSpace Ω) (hF : UsualConditions P ℱ)
    (B : ℝ → Ω → (Fin m → ℝ)) (hB : IsBrownianMotion P ℱ m B)
    (n : ℕ) :
    Measurable (fun p : Set.Icc (0 : ℝ) T × (Fin d → ℝ) × Ω =>
      (dyadicSimple hT σ n p.2.1).itoSum B p.1.1 p.2.2) := by
  have hB_meas := measurable_B_uncurry (T := T) P ℱ hF B hB
  rw [measurable_pi_iff]
  intro i
  have h_eq : ∀ p : Set.Icc (0 : ℝ) T × (Fin d → ℝ) × Ω,
      (dyadicSimple hT σ n p.2.1).itoSum B p.1.1 p.2.2 i =
      ∑ k : Fin (2 ^ n), ∑ j : Fin m,
        avgMat hT σ n k.1 p.2.1 i j *
          (B (clampIcc hT (min p.1.1 (gridPt T n (k.1 + 1)))).1 p.2.2 j -
           B (clampIcc hT (min p.1.1 (gridPt T n k.1))).1 p.2.2 j) := by
    intro p
    trans (∑ k : Fin (2 ^ n), (avgMat hT σ n k.1 p.2.1).mulVec
      (B (min p.1.1 (gridPt T n (k.1 + 1))) p.2.2 - B (min p.1.1 (gridPt T n k.1)) p.2.2) i)
    · simp only [SimpleIntegrand.itoSum, dyadicSimple, List.map_map]
      erw [list_finRange_map_sum]
      rw [Finset.sum_apply]
      rfl
    · refine Finset.sum_congr rfl fun k _ => ?_
      have hk1 : min p.1.1 (gridPt T n (k.1 + 1)) ∈ Set.Icc (0 : ℝ) T :=
        ⟨le_min p.1.2.1 (gridPt_nonneg hT n _), le_trans (min_le_left _ _) p.1.2.2⟩
      have hk0 : min p.1.1 (gridPt T n k.1) ∈ Set.Icc (0 : ℝ) T :=
        ⟨le_min p.1.2.1 (gridPt_nonneg hT n _), le_trans (min_le_left _ _) p.1.2.2⟩
      simp [clampIcc_eq_of_mem hT hk1, clampIcc_eq_of_mem hT hk0, Matrix.mulVec, dotProduct]
  simp_rw [h_eq]
  refine Finset.measurable_sum _ fun k _ => Finset.measurable_sum _ fun j _ => ?_
  have havg : Measurable (fun p : Set.Icc (0 : ℝ) T × (Fin d → ℝ) × Ω =>
      avgMat hT σ n k.1 p.2.1 i j) :=
    (measurable_avgMat hT σ hσ n k.1 i j).comp (measurable_fst.comp measurable_snd)
  have hB1 : Measurable (fun p : Set.Icc (0 : ℝ) T × (Fin d → ℝ) × Ω =>
      B (clampIcc hT (min p.1.1 (gridPt T n (k.1 + 1)))).1 p.2.2 j) := by
    have hcomp : Measurable (fun p : Set.Icc (0 : ℝ) T × (Fin d → ℝ) × Ω =>
        (clampIcc hT (min p.1.1 (gridPt T n (k.1 + 1))), p.2.2)) :=
      ((continuous_clampIcc hT).measurable.comp
        ((continuous_subtype_val.min continuous_const).measurable.comp measurable_fst)).prodMk
        (measurable_snd.comp measurable_snd)
    exact ((measurable_pi_apply j).comp hB_meas).comp hcomp
  have hB0 : Measurable (fun p : Set.Icc (0 : ℝ) T × (Fin d → ℝ) × Ω =>
      B (clampIcc hT (min p.1.1 (gridPt T n k.1))).1 p.2.2 j) := by
    have hcomp : Measurable (fun p : Set.Icc (0 : ℝ) T × (Fin d → ℝ) × Ω =>
        (clampIcc hT (min p.1.1 (gridPt T n k.1)), p.2.2)) :=
      ((continuous_clampIcc hT).measurable.comp
        ((continuous_subtype_val.min continuous_const).measurable.comp measurable_fst)).prodMk
        (measurable_snd.comp measurable_snd)
    exact ((measurable_pi_apply j).comp hB_meas).comp hcomp
  exact havg.mul (hB1.sub hB0)

lemma measurable_h_simple_itoSum {T C : ℝ} (hT : 0 < T) {d m : ℕ}
    (σ : Set.Icc (0 : ℝ) T → (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (hσ : ∀ (i : Fin d) (j : Fin m),
      Measurable (fun p : Set.Icc (0 : ℝ) T × (Fin d → ℝ) => σ p.1 p.2 i j))
    (hEllip : ∀ (t : Set.Icc (0 : ℝ) T) (x y : Fin d → ℝ),
      (1 / C) * euclidSq y ≤ ∑ i : Fin d, y i * ((σ t x * (σ t x).transpose).mulVec y i) ∧
      ∑ i : Fin d, y i * ((σ t x * (σ t x).transpose).mulVec y i) ≤ C * euclidSq y)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ℱ : ℝ → MeasurableSpace Ω) (hF : UsualConditions P ℱ)
    (B : ℝ → Ω → (Fin m → ℝ)) (hB : IsBrownianMotion P ℱ m B)
    (r : ℕ) :
    Measurable (fun p : Set.Icc (0 : ℝ) T × (Fin d → ℝ) × Ω =>
      (h_simple hT σ hσ hEllip r p.2.1).itoSum B p.1.1 p.2.2) := by
  intro s hs
  have hpre : (fun p : Set.Icc (0 : ℝ) T × (Fin d → ℝ) × Ω =>
      (h_simple hT σ hσ hEllip r p.2.1).itoSum B p.1.1 p.2.2) ⁻¹' s =
      ⋃ n : ℕ, {p | N_idx hT σ hσ hEllip r p.2.1 = n} ∩
        ((fun p : Set.Icc (0 : ℝ) T × (Fin d → ℝ) × Ω =>
          (dyadicSimple hT σ n p.2.1).itoSum B p.1.1 p.2.2) ⁻¹' s) := by
    ext p
    simp [h_simple]
  rw [hpre]
  refine MeasurableSet.iUnion fun n => ?_
  have hN_meas : Measurable (fun p : Set.Icc (0 : ℝ) T × (Fin d → ℝ) × Ω =>
      N_idx hT σ hσ hEllip r p.2.1) :=
    (measurable_N_idx hT σ hσ hEllip r).comp (measurable_fst.comp measurable_snd)
  refine (hN_meas (measurableSet_singleton n)).inter ?_
  exact (measurable_dyadicSimple_itoSum hT σ hσ P ℱ hF B hB n) hs

end JointMeasurability

section ItoIsometry

def simpleSub {T : ℝ} {d m : ℕ} (g₁ g₂ : SimpleIntegrand T d m) : SimpleIntegrand T d m where
  pieces := g₁.pieces ++ g₂.pieces.map fun p => (p.1, p.2.1, -p.2.2)
  valid := by
    intro p hp
    simp only [List.mem_append, List.mem_map] at hp
    rcases hp with h | ⟨q, hq, rfl⟩
    · exact g₁.valid p h
    · exact g₂.valid q hq

lemma simpleSub_eval {T : ℝ} {d m : ℕ} (g₁ g₂ : SimpleIntegrand T d m) (s : ℝ) :
    (simpleSub g₁ g₂).eval s = g₁.eval s - g₂.eval s := by
  simp only [SimpleIntegrand.eval, simpleSub, List.map_append, List.sum_append, List.map_map,
    Function.comp_def]
  have hneg : (g₂.pieces.map fun x => if x.1 < s ∧ s ≤ x.2.1 then -x.2.2 else 0).sum =
      -(g₂.pieces.map fun x => if x.1 < s ∧ s ≤ x.2.1 then x.2.2 else 0).sum := by
    induction g₂.pieces with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      split_ifs <;> abel
  rw [hneg, sub_eq_add_neg]

lemma simpleSub_itoSum {Ω : Type*} {T : ℝ} {d m : ℕ}
    (g₁ g₂ : SimpleIntegrand T d m) (B : ℝ → Ω → (Fin m → ℝ)) (t : ℝ) (ω : Ω) :
    (simpleSub g₁ g₂).itoSum B t ω = g₁.itoSum B t ω - g₂.itoSum B t ω := by
  simp only [SimpleIntegrand.itoSum, simpleSub, List.map_append, List.sum_append, List.map_map,
    Function.comp_def]
  have hneg : (g₂.pieces.map fun x =>
      (-x.2.2).mulVec (B (min t x.2.1) ω - B (min t x.1) ω)).sum =
      -(g₂.pieces.map fun x =>
        x.2.2.mulVec (B (min t x.2.1) ω - B (min t x.1) ω)).sum := by
    induction g₂.pieces with
    | nil => simp
    | cons a t ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih,
        Matrix.neg_mulVec, ← neg_add]
  rw [hneg, sub_eq_add_neg]

lemma integrable_B_diff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : ℝ → MeasurableSpace Ω) (hF : UsualConditions P ℱ)
    {m : ℕ} (B : ℝ → Ω → (Fin m → ℝ)) (hB : IsBrownianMotion P ℱ m B)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (j : Fin m) :
    Integrable (fun ω => B b ω j - B a ω j) P := by
  have hb : 0 ≤ b := le_trans ha hab
  have hmeas : Measurable (fun ω => B b ω j - B a ω j) :=
    ((measurable_pi_apply j).comp ((hB.adapted b hb).mono (hF.le b) le_rfl)).sub
      ((measurable_pi_apply j).comp ((hB.adapted a ha).mono (hF.le a) le_rfl))
  have hint_sq := hB.integrable_increment_mul a b ha hab j j
  have hint_bd : Integrable (fun ω => 1 + (B b ω j - B a ω j) * (B b ω j - B a ω j)) P :=
    (integrable_const 1).add hint_sq
  refine hint_bd.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs]
  nlinarith [abs_nonneg (B b ω j - B a ω j), sq_abs (B b ω j - B a ω j)]

lemma integrable_B_diff_mul {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : ℝ → MeasurableSpace Ω) (hF : UsualConditions P ℱ)
    {m : ℕ} (B : ℝ → Ω → (Fin m → ℝ)) (hB : IsBrownianMotion P ℱ m B)
    {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : 0 ≤ a₁) (hab₁ : a₁ ≤ b₁) (ha₂ : 0 ≤ a₂) (hab₂ : a₂ ≤ b₂)
    (j k : Fin m) :
    Integrable (fun ω => (B b₁ ω j - B a₁ ω j) * (B b₂ ω k - B a₂ ω k)) P := by
  have hb₁ : 0 ≤ b₁ := le_trans ha₁ hab₁
  have hb₂ : 0 ≤ b₂ := le_trans ha₂ hab₂
  have hmeas : Measurable (fun ω => (B b₁ ω j - B a₁ ω j) * (B b₂ ω k - B a₂ ω k)) :=
    (((measurable_pi_apply j).comp ((hB.adapted b₁ hb₁).mono (hF.le b₁) le_rfl)).sub
      ((measurable_pi_apply j).comp ((hB.adapted a₁ ha₁).mono (hF.le a₁) le_rfl))).mul
    (((measurable_pi_apply k).comp ((hB.adapted b₂ hb₂).mono (hF.le b₂) le_rfl)).sub
      ((measurable_pi_apply k).comp ((hB.adapted a₂ ha₂).mono (hF.le a₂) le_rfl)))
  have hint_bd := (hB.integrable_increment_mul a₁ b₁ ha₁ hab₁ j j).add
    (hB.integrable_increment_mul a₂ b₂ ha₂ hab₂ k k)
  refine hint_bd.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_mul, Pi.add_apply]
  nlinarith [sq_nonneg (|B b₁ ω j - B a₁ ω j| - |B b₂ ω k - B a₂ ω k|),
    sq_abs (B b₁ ω j - B a₁ ω j), sq_abs (B b₂ ω k - B a₂ ω k)]

lemma integral_B_diff_mul_eq_zero_of_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : ℝ → MeasurableSpace Ω) (hF : UsualConditions P ℱ)
    {m : ℕ} (B : ℝ → Ω → (Fin m → ℝ)) (hB : IsBrownianMotion P ℱ m B)
    {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : 0 ≤ a₁) (hab₁ : a₁ ≤ b₁) (hb₁a₂ : b₁ ≤ a₂) (hab₂ : a₂ ≤ b₂)
    (j k : Fin m) :
    ∫ ω, (B b₁ ω j - B a₁ ω j) * (B b₂ ω k - B a₂ ω k) ∂P = 0 := by
  have ha₂ : 0 ≤ a₂ := le_trans ha₁ (le_trans hab₁ hb₁a₂)
  let X : Ω → ℝ := fun ω => B b₁ ω j - B a₁ ω j
  let Y : Ω → ℝ := fun ω => B b₂ ω k - B a₂ ω k
  have hX_meas_Fa₂ : Measurable[ℱ a₂] X := by
    have h1 := ((measurable_pi_apply j).comp (hB.adapted b₁ (le_trans ha₁ hab₁))).mono
      (hF.mono b₁ a₂ hb₁a₂) le_rfl
    have h2 := ((measurable_pi_apply j).comp (hB.adapted a₁ ha₁)).mono
      (hF.mono a₁ a₂ (le_trans hab₁ hb₁a₂)) le_rfl
    exact h1.sub h2
  have hY_meas_comap : Measurable[MeasurableSpace.comap (fun ω => B b₂ ω - B a₂ ω) inferInstance] Y :=
    (measurable_pi_apply k).comp (comap_measurable (fun ω => B b₂ ω - B a₂ ω))
  have hind_raw := (hB.indep_increments a₂ b₂ ha₂ hab₂).symm
  have hind : IndepFun X Y P :=
    indep_of_indep_of_le hind_raw hX_meas_Fa₂.comap_le hY_meas_comap.comap_le
  have hX_meas : Measurable X := hX_meas_Fa₂.mono (hF.le a₂) le_rfl
  have hY_meas : Measurable Y :=
    ((measurable_pi_apply k).comp ((hB.adapted b₂ (le_trans ha₂ hab₂)).mono (hF.le b₂) le_rfl)).sub
      ((measurable_pi_apply k).comp ((hB.adapted a₂ ha₂).mono (hF.le a₂) le_rfl))
  change ∫ ω, X ω * Y ω ∂P = 0
  rw [hind.integral_fun_mul_eq_mul_integral hX_meas.aestronglyMeasurable hY_meas.aestronglyMeasurable]
  have hY_mean : ∫ ω, Y ω ∂P = 0 := hB.mean_zero a₂ b₂ ha₂ hab₂ k
  rw [hY_mean, mul_zero]

lemma integral_B_diff_mul_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : ℝ → MeasurableSpace Ω) (hF : UsualConditions P ℱ)
    {m : ℕ} (B : ℝ → Ω → (Fin m → ℝ)) (hB : IsBrownianMotion P ℱ m B)
    {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : 0 ≤ a₁) (hab₁ : a₁ ≤ b₁) (ha₂ : 0 ≤ a₂) (hab₂ : a₂ ≤ b₂)
    (j k : Fin m) :
    ∫ ω, (B b₁ ω j - B a₁ ω j) * (B b₂ ω k - B a₂ ω k) ∂P =
      if j = k then max 0 (min b₁ b₂ - max a₁ a₂) else 0 := by
  by_cases h1 : b₁ ≤ a₂
  · rw [integral_B_diff_mul_eq_zero_of_le P ℱ hF B hB ha₁ hab₁ h1 hab₂ j k]
    have hmax : min b₁ b₂ - max a₁ a₂ ≤ 0 := by
      have := min_le_left b₁ b₂
      have := le_max_right a₁ a₂
      linarith
    simp [max_eq_left hmax]
  · by_cases h2 : b₂ ≤ a₁
    · have hswap : (fun ω => (B b₁ ω j - B a₁ ω j) * (B b₂ ω k - B a₂ ω k)) =
          fun ω => (B b₂ ω k - B a₂ ω k) * (B b₁ ω j - B a₁ ω j) := by
        ext ω; ring
      rw [hswap, integral_B_diff_mul_eq_zero_of_le P ℱ hF B hB ha₂ hab₂ h2 hab₁ k j]
      have hmax : min b₁ b₂ - max a₁ a₂ ≤ 0 := by
        have := min_le_right b₁ b₂
        have := le_max_left a₁ a₂
        linarith
      simp [max_eq_left hmax]
    · push Not at h1 h2
      let u := max a₁ a₂
      let v := min b₁ b₂
      have hu_nonneg : 0 ≤ u := le_trans ha₁ (le_max_left _ _)
      have huv : u ≤ v := le_min (max_le hab₁ h1.le) (max_le h2.le hab₂)
      have ha₁u : a₁ ≤ u := le_max_left _ _
      have ha₂u : a₂ ≤ u := le_max_right _ _
      have hvb₁ : v ≤ b₁ := min_le_left _ _
      have hvb₂ : v ≤ b₂ := min_le_right _ _
      let D₁ := fun ω => B u ω j - B a₁ ω j
      let C₁ := fun ω => B v ω j - B u ω j
      let E₁ := fun ω => B b₁ ω j - B v ω j
      let D₂ := fun ω => B u ω k - B a₂ ω k
      let C₂ := fun ω => B v ω k - B u ω k
      let E₂ := fun ω => B b₂ ω k - B v ω k
      have hsplit₁ : ∀ ω, B b₁ ω j - B a₁ ω j = D₁ ω + C₁ ω + E₁ ω := fun ω => by
        simp only [D₁, C₁, E₁]; ring
      have hsplit₂ : ∀ ω, B b₂ ω k - B a₂ ω k = D₂ ω + C₂ ω + E₂ ω := fun ω => by
        simp only [D₂, C₂, E₂]; ring
      have h_int_split : (fun ω => (B b₁ ω j - B a₁ ω j) * (B b₂ ω k - B a₂ ω k)) =
          fun ω => D₁ ω * D₂ ω + D₁ ω * C₂ ω + D₁ ω * E₂ ω +
                   C₁ ω * D₂ ω + C₁ ω * C₂ ω + C₁ ω * E₂ ω +
                   E₁ ω * D₂ ω + E₁ ω * C₂ ω + E₁ ω * E₂ ω := by
        ext ω; rw [hsplit₁ ω, hsplit₂ ω]; ring
      have hI_DD := integrable_B_diff_mul P ℱ hF B hB ha₁ ha₁u ha₂ ha₂u j k
      have hI_DC := integrable_B_diff_mul P ℱ hF B hB ha₁ ha₁u hu_nonneg huv j k
      have hI_DE := integrable_B_diff_mul P ℱ hF B hB ha₁ ha₁u (le_trans hu_nonneg huv) hvb₂ j k
      have hI_CD := integrable_B_diff_mul P ℱ hF B hB hu_nonneg huv ha₂ ha₂u j k
      have hI_CC := integrable_B_diff_mul P ℱ hF B hB hu_nonneg huv hu_nonneg huv j k
      have hI_CE := integrable_B_diff_mul P ℱ hF B hB hu_nonneg huv (le_trans hu_nonneg huv) hvb₂ j k
      have hI_ED := integrable_B_diff_mul P ℱ hF B hB (le_trans hu_nonneg huv) hvb₁ ha₂ ha₂u j k
      have hI_EC := integrable_B_diff_mul P ℱ hF B hB (le_trans hu_nonneg huv) hvb₁ hu_nonneg huv j k
      have hI_EE := integrable_B_diff_mul P ℱ hF B hB (le_trans hu_nonneg huv) hvb₁
        (le_trans hu_nonneg huv) hvb₂ j k
      have hDD : ∫ ω, D₁ ω * D₂ ω ∂P = 0 := by
        rcases max_choice a₁ a₂ with h | h <;> simp [D₁, D₂, u, h]
      have hDC : ∫ ω, D₁ ω * C₂ ω ∂P = 0 :=
        integral_B_diff_mul_eq_zero_of_le P ℱ hF B hB ha₁ ha₁u le_rfl huv j k
      have hDE : ∫ ω, D₁ ω * E₂ ω ∂P = 0 :=
        integral_B_diff_mul_eq_zero_of_le P ℱ hF B hB ha₁ ha₁u huv hvb₂ j k
      have hCD : ∫ ω, C₁ ω * D₂ ω ∂P = 0 := by
        have hswap : (fun ω => C₁ ω * D₂ ω) = fun ω => D₂ ω * C₁ ω := by ext ω; ring
        rw [hswap]
        exact integral_B_diff_mul_eq_zero_of_le P ℱ hF B hB ha₂ ha₂u le_rfl huv k j
      have hCE : ∫ ω, C₁ ω * E₂ ω ∂P = 0 :=
        integral_B_diff_mul_eq_zero_of_le P ℱ hF B hB hu_nonneg huv le_rfl hvb₂ j k
      have hED : ∫ ω, E₁ ω * D₂ ω ∂P = 0 := by
        have hswap : (fun ω => E₁ ω * D₂ ω) = fun ω => D₂ ω * E₁ ω := by ext ω; ring
        rw [hswap]
        exact integral_B_diff_mul_eq_zero_of_le P ℱ hF B hB ha₂ ha₂u (le_trans le_rfl huv) hvb₁ k j
      have hEC : ∫ ω, E₁ ω * C₂ ω ∂P = 0 := by
        have hswap : (fun ω => E₁ ω * C₂ ω) = fun ω => C₂ ω * E₁ ω := by ext ω; ring
        rw [hswap]
        exact integral_B_diff_mul_eq_zero_of_le P ℱ hF B hB hu_nonneg huv le_rfl hvb₁ k j
      have hEE : ∫ ω, E₁ ω * E₂ ω ∂P = 0 := by
        rcases min_choice b₁ b₂ with h | h <;> simp [E₁, E₂, v, h]
      have hCC : ∫ ω, C₁ ω * C₂ ω ∂P = if j = k then v - u else 0 :=
        hB.cov_increment u v hu_nonneg huv j k
      have h12 : Integrable (fun ω => D₁ ω * D₂ ω + D₁ ω * C₂ ω) P := hI_DD.add hI_DC
      have h13 : Integrable (fun ω => D₁ ω * D₂ ω + D₁ ω * C₂ ω + D₁ ω * E₂ ω) P := h12.add hI_DE
      have h14 : Integrable (fun ω => D₁ ω * D₂ ω + D₁ ω * C₂ ω + D₁ ω * E₂ ω + C₁ ω * D₂ ω) P :=
        h13.add hI_CD
      have h15 : Integrable (fun ω => D₁ ω * D₂ ω + D₁ ω * C₂ ω + D₁ ω * E₂ ω + C₁ ω * D₂ ω +
          C₁ ω * C₂ ω) P := h14.add hI_CC
      have h16 : Integrable (fun ω => D₁ ω * D₂ ω + D₁ ω * C₂ ω + D₁ ω * E₂ ω + C₁ ω * D₂ ω +
          C₁ ω * C₂ ω + C₁ ω * E₂ ω) P := h15.add hI_CE
      have h17 : Integrable (fun ω => D₁ ω * D₂ ω + D₁ ω * C₂ ω + D₁ ω * E₂ ω + C₁ ω * D₂ ω +
          C₁ ω * C₂ ω + C₁ ω * E₂ ω + E₁ ω * D₂ ω) P := h16.add hI_ED
      have h18 : Integrable (fun ω => D₁ ω * D₂ ω + D₁ ω * C₂ ω + D₁ ω * E₂ ω + C₁ ω * D₂ ω +
          C₁ ω * C₂ ω + C₁ ω * E₂ ω + E₁ ω * D₂ ω + E₁ ω * C₂ ω) P := h17.add hI_EC
      rw [h_int_split]
      rw [integral_add h18 hI_EE, integral_add h17 hI_EC, integral_add h16 hI_ED,
        integral_add h15 hI_CE, integral_add h14 hI_CC, integral_add h13 hI_CD,
        integral_add h12 hI_DE, integral_add hI_DD hI_DC]
      rw [hDD, hDC, hDE, hCD, hCC, hCE, hED, hEC, hEE]
      simp [u, v, max_eq_right (sub_nonneg.2 huv)]

lemma itoSum_integrable_sq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : ℝ → MeasurableSpace Ω) (hF : UsualConditions P ℱ)
    {T : ℝ} {d m : ℕ} (B : ℝ → Ω → (Fin m → ℝ)) (hB : IsBrownianMotion P ℱ m B)
    (g : SimpleIntegrand T d m) {t : ℝ} (ht0 : 0 ≤ t) :
    Integrable (fun ω => euclidSq (g.itoSum B t ω)) P := by
  have h_eq : ∀ ω, euclidSq (g.itoSum B t ω) =
      ∑ i : Fin d, ∑ idx₁ : Fin g.pieces.length, ∑ idx₂ : Fin g.pieces.length,
        ∑ j : Fin m, ∑ k : Fin m,
          (g.pieces[idx₁].2.2 i j * g.pieces[idx₂].2.2 i k) *
          ((B (min t g.pieces[idx₁].2.1) ω j - B (min t g.pieces[idx₁].1) ω j) *
           (B (min t g.pieces[idx₂].2.1) ω k - B (min t g.pieces[idx₂].1) ω k)) := by
    intro ω
    unfold euclidSq SimpleIntegrand.itoSum
    simp_rw [list_map_sum_eq_fin_sum, Finset.sum_apply, Matrix.mulVec, dotProduct, sq, Pi.sub_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun idx₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun idx₂ _ => ?_
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  simp_rw [h_eq]
  refine integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun idx₁ _ =>
    integrable_finsetSum _ fun idx₂ _ =>
    integrable_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun k _ => ?_
  have hv₁ := g.valid _ (List.getElem_mem idx₁.isLt)
  have hv₂ := g.valid _ (List.getElem_mem idx₂.isLt)
  refine (integrable_B_diff_mul P ℱ hF B hB
    (le_min ht0 hv₁.1) (min_le_min_left t hv₁.2.1)
    (le_min ht0 hv₂.1) (min_le_min_left t hv₂.2.1) j k).const_mul _

lemma indicator_one_mul (S₁ S₂ : Set ℝ) (s : ℝ) :
    S₁.indicator (fun _ => (1 : ℝ)) s * S₂.indicator (fun _ => (1 : ℝ)) s =
    (S₁ ∩ S₂).indicator (fun _ => (1 : ℝ)) s := by
  by_cases h1 : s ∈ S₁ <;> by_cases h2 : s ∈ S₂ <;> simp [h1, h2]

set_option maxHeartbeats 400000 in
lemma itoSum_isometry {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : ℝ → MeasurableSpace Ω) (hF : UsualConditions P ℱ)
    {T : ℝ} {d m : ℕ} (B : ℝ → Ω → (Fin m → ℝ)) (hB : IsBrownianMotion P ℱ m B)
    (g : SimpleIntegrand T d m) {t : ℝ} (ht0 : 0 ≤ t) :
    ∫ ω, euclidSq (g.itoSum B t ω) ∂P = ∫ s in Set.Icc 0 t, frobSq (g.eval s) ∂volume := by
  have h_lhs_eq : ∀ ω, euclidSq (g.itoSum B t ω) =
      ∑ idx₁ : Fin g.pieces.length, ∑ idx₂ : Fin g.pieces.length,
        ∑ i : Fin d, ∑ j : Fin m, ∑ k : Fin m,
          (g.pieces[idx₁].2.2 i j * g.pieces[idx₂].2.2 i k) *
          ((B (min t g.pieces[idx₁].2.1) ω j - B (min t g.pieces[idx₁].1) ω j) *
           (B (min t g.pieces[idx₂].2.1) ω k - B (min t g.pieces[idx₂].1) ω k)) := by
    intro ω
    unfold euclidSq SimpleIntegrand.itoSum
    simp_rw [list_map_sum_eq_fin_sum, Finset.sum_apply, Matrix.mulVec, dotProduct, sq, Pi.sub_apply,
      Finset.sum_mul, Finset.mul_sum]
    calc ∑ i : Fin d, ∑ idx₁ : Fin g.pieces.length, ∑ j : Fin m, ∑ idx₂ : Fin g.pieces.length,
          ∑ k : Fin m,
            g.pieces[idx₁].2.2 i j * (B (min t g.pieces[idx₁].2.1) ω j - B (min t g.pieces[idx₁].1) ω j) *
              (g.pieces[idx₂].2.2 i k * (B (min t g.pieces[idx₂].2.1) ω k - B (min t g.pieces[idx₂].1) ω k))
        = ∑ idx₁ : Fin g.pieces.length, ∑ i : Fin d, ∑ j : Fin m, ∑ idx₂ : Fin g.pieces.length,
            ∑ k : Fin m,
              g.pieces[idx₁].2.2 i j * (B (min t g.pieces[idx₁].2.1) ω j - B (min t g.pieces[idx₁].1) ω j) *
                (g.pieces[idx₂].2.2 i k * (B (min t g.pieces[idx₂].2.1) ω k - B (min t g.pieces[idx₂].1) ω k)) :=
          Finset.sum_comm
      _ = ∑ idx₁ : Fin g.pieces.length, ∑ i : Fin d, ∑ idx₂ : Fin g.pieces.length, ∑ j : Fin m,
            ∑ k : Fin m,
              g.pieces[idx₁].2.2 i j * (B (min t g.pieces[idx₁].2.1) ω j - B (min t g.pieces[idx₁].1) ω j) *
                (g.pieces[idx₂].2.2 i k * (B (min t g.pieces[idx₂].2.1) ω k - B (min t g.pieces[idx₂].1) ω k)) :=
          Finset.sum_congr rfl fun idx₁ _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ idx₁ : Fin g.pieces.length, ∑ idx₂ : Fin g.pieces.length, ∑ i : Fin d, ∑ j : Fin m,
            ∑ k : Fin m,
              g.pieces[idx₁].2.2 i j * (B (min t g.pieces[idx₁].2.1) ω j - B (min t g.pieces[idx₁].1) ω j) *
                (g.pieces[idx₂].2.2 i k * (B (min t g.pieces[idx₂].2.1) ω k - B (min t g.pieces[idx₂].1) ω k)) :=
          Finset.sum_congr rfl fun idx₁ _ => Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun idx₁ _ => Finset.sum_congr rfl fun idx₂ _ =>
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun k _ => by ring
  have h_term_int : ∀ idx₁ idx₂ : Fin g.pieces.length, ∀ (i : Fin d) (j k : Fin m),
      Integrable (fun ω => (g.pieces[idx₁].2.2 i j * g.pieces[idx₂].2.2 i k) *
        ((B (min t g.pieces[idx₁].2.1) ω j - B (min t g.pieces[idx₁].1) ω j) *
         (B (min t g.pieces[idx₂].2.1) ω k - B (min t g.pieces[idx₂].1) ω k))) P := by
    intro idx₁ idx₂ i j k
    have hv₁ := g.valid _ (List.getElem_mem idx₁.isLt)
    have hv₂ := g.valid _ (List.getElem_mem idx₂.isLt)
    exact (integrable_B_diff_mul P ℱ hF B hB
      (le_min ht0 hv₁.1) (min_le_min_left t hv₁.2.1)
      (le_min ht0 hv₂.1) (min_le_min_left t hv₂.2.1) j k).const_mul _
  have h_lhs : ∫ ω, euclidSq (g.itoSum B t ω) ∂P =
      ∑ idx₁ : Fin g.pieces.length, ∑ idx₂ : Fin g.pieces.length,
        (∑ i : Fin d, ∑ j : Fin m, g.pieces[idx₁].2.2 i j * g.pieces[idx₂].2.2 i j) *
          max 0 (min (min t g.pieces[idx₁].2.1) (min t g.pieces[idx₂].2.1) -
            max (min t g.pieces[idx₁].1) (min t g.pieces[idx₂].1)) := by
    simp_rw [h_lhs_eq]
    rw [integral_finsetSum _ fun idx₁ _ => integrable_finsetSum _ fun idx₂ _ =>
      integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun k _ => h_term_int idx₁ idx₂ i j k]
    refine Finset.sum_congr rfl fun idx₁ _ => ?_
    rw [integral_finsetSum _ fun idx₂ _ => integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => h_term_int idx₁ idx₂ i j k]
    refine Finset.sum_congr rfl fun idx₂ _ => ?_
    have hv₁ := g.valid _ (List.getElem_mem idx₁.isLt)
    have hv₂ := g.valid _ (List.getElem_mem idx₂.isLt)
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun k _ => h_term_int idx₁ idx₂ i j k]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => h_term_int idx₁ idx₂ i j k]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun k _ => h_term_int idx₁ idx₂ i j k]
    have h_k : ∀ k : Fin m,
        ∫ ω, g.pieces[idx₁].2.2 i j * g.pieces[idx₂].2.2 i k *
            ((B (min t g.pieces[idx₁].2.1) ω j - B (min t g.pieces[idx₁].1) ω j) *
             (B (min t g.pieces[idx₂].2.1) ω k - B (min t g.pieces[idx₂].1) ω k)) ∂P =
          g.pieces[idx₁].2.2 i j * g.pieces[idx₂].2.2 i k *
            (if j = k then max 0 (min (min t g.pieces[idx₁].2.1) (min t g.pieces[idx₂].2.1) -
              max (min t g.pieces[idx₁].1) (min t g.pieces[idx₂].1)) else 0) := by
      intro k
      rw [integral_const_mul]
      congr 1
      exact integral_B_diff_mul_eq P ℱ hF B hB
        (le_min ht0 hv₁.1) (min_le_min_left t hv₁.2.1)
        (le_min ht0 hv₂.1) (min_le_min_left t hv₂.2.1) j k
    simp_rw [h_k]
    simp
  rw [h_lhs, integral_Icc_eq_integral_Ioc]
  have h_rhs_eq : ∀ s ∈ Set.Ioc 0 t, frobSq (g.eval s) =
      ∑ idx₁ : Fin g.pieces.length, ∑ idx₂ : Fin g.pieces.length,
        (∑ i : Fin d, ∑ j : Fin m, g.pieces[idx₁].2.2 i j * g.pieces[idx₂].2.2 i j) *
          (Set.Ioc (max (min t g.pieces[idx₁].1) (min t g.pieces[idx₂].1))
            (min (min t g.pieces[idx₁].2.1) (min t g.pieces[idx₂].2.1))).indicator (fun _ => (1 : ℝ)) s := by
    intro s hs
    unfold frobSq
    simp_rw [simple_eval_entry_eq, sq]
    have h_ind : ∀ (idx : Fin g.pieces.length) (i : Fin d) (j : Fin m),
        (if g.pieces[idx].1 < s ∧ s ≤ g.pieces[idx].2.1 then g.pieces[idx].2.2 i j else 0) =
        if s ∈ Set.Ioc (min t g.pieces[idx].1) (min t g.pieces[idx].2.1) then g.pieces[idx].2.2 i j else 0 := by
      intro idx i j
      have h_iff : (g.pieces[idx].1 < s ∧ s ≤ g.pieces[idx].2.1) ↔
          (min t g.pieces[idx].1 < s ∧ s ≤ min t g.pieces[idx].2.1) := by
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨lt_of_le_of_lt (min_le_right _ _) h1, le_min hs.2 h2⟩
        · rintro ⟨h1, h2⟩
          rw [min_lt_iff] at h1
          rcases h1 with h1t | h1a
          · exact absurd hs.2 (not_le.2 h1t)
          · exact ⟨h1a, le_trans h2 (min_le_right _ _)⟩
      simp only [Set.mem_Ioc, h_iff]
    simp_rw [h_ind]
    have h_entry : ∀ (idx : Fin g.pieces.length) (i : Fin d) (j : Fin m),
        (if s ∈ Set.Ioc (min t g.pieces[idx].1) (min t g.pieces[idx].2.1) then g.pieces[idx].2.2 i j else 0) =
        g.pieces[idx].2.2 i j *
          (Set.Ioc (min t g.pieces[idx].1) (min t g.pieces[idx].2.1)).indicator (fun _ => (1 : ℝ)) s := by
      intro idx i j
      by_cases h : s ∈ Set.Ioc (min t g.pieces[idx].1) (min t g.pieces[idx].2.1)
      · rw [if_pos h, Set.indicator_of_mem h, mul_one]
      · rw [if_neg h, Set.indicator_of_notMem h, mul_zero]
    simp_rw [h_entry, Finset.sum_mul, Finset.mul_sum]
    calc ∑ i : Fin d, ∑ j : Fin m, ∑ idx₁ : Fin g.pieces.length, ∑ idx₂ : Fin g.pieces.length,
          g.pieces[idx₁].2.2 i j *
            (Set.Ioc (min t g.pieces[idx₁].1) (min t g.pieces[idx₁].2.1)).indicator (fun _ => (1 : ℝ)) s *
            (g.pieces[idx₂].2.2 i j *
              (Set.Ioc (min t g.pieces[idx₂].1) (min t g.pieces[idx₂].2.1)).indicator (fun _ => (1 : ℝ)) s)
        = ∑ i : Fin d, ∑ idx₁ : Fin g.pieces.length, ∑ j : Fin m, ∑ idx₂ : Fin g.pieces.length,
            g.pieces[idx₁].2.2 i j *
              (Set.Ioc (min t g.pieces[idx₁].1) (min t g.pieces[idx₁].2.1)).indicator (fun _ => (1 : ℝ)) s *
              (g.pieces[idx₂].2.2 i j *
                (Set.Ioc (min t g.pieces[idx₂].1) (min t g.pieces[idx₂].2.1)).indicator (fun _ => (1 : ℝ)) s) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ idx₁ : Fin g.pieces.length, ∑ i : Fin d, ∑ j : Fin m, ∑ idx₂ : Fin g.pieces.length,
            g.pieces[idx₁].2.2 i j *
              (Set.Ioc (min t g.pieces[idx₁].1) (min t g.pieces[idx₁].2.1)).indicator (fun _ => (1 : ℝ)) s *
              (g.pieces[idx₂].2.2 i j *
                (Set.Ioc (min t g.pieces[idx₂].1) (min t g.pieces[idx₂].2.1)).indicator (fun _ => (1 : ℝ)) s) :=
          Finset.sum_comm
      _ = ∑ idx₁ : Fin g.pieces.length, ∑ i : Fin d, ∑ idx₂ : Fin g.pieces.length, ∑ j : Fin m,
            g.pieces[idx₁].2.2 i j *
              (Set.Ioc (min t g.pieces[idx₁].1) (min t g.pieces[idx₁].2.1)).indicator (fun _ => (1 : ℝ)) s *
              (g.pieces[idx₂].2.2 i j *
                (Set.Ioc (min t g.pieces[idx₂].1) (min t g.pieces[idx₂].2.1)).indicator (fun _ => (1 : ℝ)) s) :=
          Finset.sum_congr rfl fun idx₁ _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ idx₁ : Fin g.pieces.length, ∑ idx₂ : Fin g.pieces.length, ∑ i : Fin d, ∑ j : Fin m,
            g.pieces[idx₁].2.2 i j *
              (Set.Ioc (min t g.pieces[idx₁].1) (min t g.pieces[idx₁].2.1)).indicator (fun _ => (1 : ℝ)) s *
              (g.pieces[idx₂].2.2 i j *
                (Set.Ioc (min t g.pieces[idx₂].1) (min t g.pieces[idx₂].2.1)).indicator (fun _ => (1 : ℝ)) s) :=
          Finset.sum_congr rfl fun idx₁ _ => Finset.sum_comm
      _ = ∑ idx₁ : Fin g.pieces.length, ∑ idx₂ : Fin g.pieces.length,
            (∑ i : Fin d, ∑ j : Fin m, g.pieces[idx₁].2.2 i j * g.pieces[idx₂].2.2 i j) *
            ((Set.Ioc (min t g.pieces[idx₁].1) (min t g.pieces[idx₁].2.1)).indicator (fun _ => (1 : ℝ)) s *
             (Set.Ioc (min t g.pieces[idx₂].1) (min t g.pieces[idx₂].2.1)).indicator (fun _ => (1 : ℝ)) s) := by
          refine Finset.sum_congr rfl fun idx₁ _ => Finset.sum_congr rfl fun idx₂ _ => ?_
          simp_rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by
          refine Finset.sum_congr rfl fun idx₁ _ => Finset.sum_congr rfl fun idx₂ _ => ?_
          rw [← Set.Ioc_inter_Ioc, indicator_one_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
  have h_term_int2 : ∀ idx₁ idx₂ : Fin g.pieces.length,
      IntegrableOn (fun s =>
        (∑ i : Fin d, ∑ j : Fin m, g.pieces[idx₁].2.2 i j * g.pieces[idx₂].2.2 i j) *
          (Set.Ioc (max (min t g.pieces[idx₁].1) (min t g.pieces[idx₂].1))
            (min (min t g.pieces[idx₁].2.1) (min t g.pieces[idx₂].2.1))).indicator (fun _ => (1 : ℝ)) s)
        (Set.Ioc 0 t) volume := fun idx₁ idx₂ =>
    ((integrable_const (1 : ℝ)).indicator measurableSet_Ioc).const_mul _
  rw [setIntegral_congr_fun measurableSet_Ioc h_rhs_eq]
  rw [integral_finsetSum _ fun idx₁ _ => integrable_finsetSum _ fun idx₂ _ => h_term_int2 idx₁ idx₂]
  refine Finset.sum_congr rfl fun idx₁ _ => ?_
  rw [integral_finsetSum _ fun idx₂ _ => h_term_int2 idx₁ idx₂]
  refine Finset.sum_congr rfl fun idx₂ _ => ?_
  rw [integral_const_mul]
  congr 1
  have hv₁ := g.valid _ (List.getElem_mem idx₁.isLt)
  have hv₂ := g.valid _ (List.getElem_mem idx₂.isLt)
  have hsub : Set.Ioc (max (min t g.pieces[idx₁].1) (min t g.pieces[idx₂].1))
      (min (min t g.pieces[idx₁].2.1) (min t g.pieces[idx₂].2.1)) ⊆ Set.Ioc 0 t := by
    intro s hs
    exact ⟨lt_of_le_of_lt (le_trans (le_min ht0 hv₁.1) (le_max_left _ _)) hs.1,
      le_trans hs.2 (le_trans (min_le_left _ _) (min_le_left _ _))⟩
  rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.2 hsub,
    setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Real.volume_Ioc,
    ENNReal.toReal_ofReal', max_comm]

end ItoIsometry

section MaximalInequality

lemma B_min_sub_min {Ω : Type*} {m : ℕ} (B : ℝ → Ω → (Fin m → ℝ))
    {s t a b : ℝ} (hst : s ≤ t) (hab : a ≤ b) (ω : Ω) :
    (B (min t b) ω - B (min t a) ω) - (B (min s b) ω - B (min s a) ω) =
      B (max s (min t b)) ω - B (max s (min t a)) ω := by
  ext j
  simp only [Pi.sub_apply]
  by_cases hb : b ≤ s
  · have ha : a ≤ s := le_trans hab hb
    rw [min_eq_right (le_trans hb hst), min_eq_right (le_trans ha hst),
      min_eq_right hb, min_eq_right ha, max_eq_left hb, max_eq_left ha]
    ring
  · push Not at hb
    have hsb : min s b = s := min_eq_left hb.le
    have hstb : s ≤ min t b := le_min hst hb.le
    rw [hsb, max_eq_right hstb]
    by_cases ha : a ≤ s
    · rw [min_eq_right (le_trans ha hst), min_eq_right ha, max_eq_left ha]
      ring
    · push Not at ha
      rw [min_eq_left ha.le, max_eq_right (le_min hst ha.le)]
      ring

lemma itoSum_continuous {Ω : Type*} {T : ℝ} {d m : ℕ}
    (g : SimpleIntegrand T d m) (B : ℝ → Ω → (Fin m → ℝ)) (ω : Ω)
    (hB_cont : Continuous (fun t => B t ω)) :
    Continuous (fun t => g.itoSum B t ω) := by
  unfold SimpleIntegrand.itoSum
  simp_rw [list_map_sum_eq_fin_sum]
  refine continuous_finsetSum _ fun idx _ => ?_
  refine Continuous.matrix_mulVec continuous_const ?_
  exact (hB_cont.comp (continuous_id.min continuous_const)).sub
    (hB_cont.comp (continuous_id.min continuous_const))

lemma submartingale_itoSum_sq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : ℝ → MeasurableSpace Ω) (hF : UsualConditions P ℱ)
    {T : ℝ} (hT : 0 < T) {d m : ℕ}
    (B : ℝ → Ω → (Fin m → ℝ)) (hB : IsBrownianMotion P ℱ m B)
    (g : SimpleIntegrand T d m) (i : Fin d) (N : ℕ) :
    let q : ℕ → ℝ := fun k => min ((k : ℝ) * T / (2 ^ N : ℝ)) T
    let 𝒢 : Filtration ℕ inferInstance := {
      seq := fun k => ℱ (q k)
      mono' := fun k₁ k₂ hk => hF.mono _ _ (min_le_min_right T (by gcongr))
      le' := fun k => hF.le (q k)
    }
    Submartingale (fun k ω => (g.itoSum B (q k) ω i) ^ 2) 𝒢 P := by
  intro q 𝒢
  have hq_nonneg : ∀ k, 0 ≤ q k := fun k => le_min (by positivity) hT.le
  have hq_mono : ∀ k₁ k₂, k₁ ≤ k₂ → q k₁ ≤ q k₂ :=
    fun k₁ k₂ hk => min_le_min_right T (by gcongr)
  have h_adp_lin : ∀ k, Measurable[𝒢 k] (fun ω => g.itoSum B (q k) ω i) := by
    intro k
    have h_term : ∀ (idx : Fin g.pieces.length) (j : Fin m),
        Measurable[𝒢 k] (fun ω =>
          g.pieces[idx].2.2 i j *
            (B (min (q k) g.pieces[idx].2.1) ω j - B (min (q k) g.pieces[idx].1) ω j)) := by
      intro idx j
      have hv := g.valid _ (List.getElem_mem idx.isLt)
      have h1 : Measurable[𝒢 k] (fun ω => B (min (q k) g.pieces[idx].2.1) ω j) :=
        ((measurable_pi_apply j).comp
          (hB.adapted (min (q k) g.pieces[idx].2.1) (le_min (hq_nonneg k) (le_trans hv.1 hv.2.1)))).mono
          (hF.mono _ _ (min_le_left _ _)) le_rfl
      have h0 : Measurable[𝒢 k] (fun ω => B (min (q k) g.pieces[idx].1) ω j) :=
        ((measurable_pi_apply j).comp
          (hB.adapted (min (q k) g.pieces[idx].1) (le_min (hq_nonneg k) hv.1))).mono
          (hF.mono _ _ (min_le_left _ _)) le_rfl
      let _ := 𝒢 k
      exact (h1.sub h0).const_mul _
    let _ := 𝒢 k
    unfold SimpleIntegrand.itoSum
    simp_rw [list_map_sum_eq_fin_sum, Finset.sum_apply, Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum _ fun idx _ => Finset.measurable_sum _ fun j _ => h_term idx j
  have h_adp : StronglyAdapted 𝒢 (fun k ω => (g.itoSum B (q k) ω i) ^ 2) := by
    intro k
    let _ := 𝒢 k
    exact ((h_adp_lin k).pow_const 2).stronglyMeasurable
  have h_int : ∀ k, Integrable (fun ω => (g.itoSum B (q k) ω i) ^ 2) P := by
    intro k
    refine (itoSum_integrable_sq P ℱ hF B hB g (hq_nonneg k)).mono'
      (((h_adp_lin k).mono (𝒢.le k) le_rfl).pow_const 2).aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  refine submartingale_of_setIntegral_le_succ h_adp h_int fun k s hs => ?_
  let M_k : Ω → ℝ := fun ω => g.itoSum B (q k) ω i
  let M_succ : Ω → ℝ := fun ω => g.itoSum B (q (k + 1)) ω i
  let Δ : Ω → ℝ := fun ω => M_succ ω - M_k ω
  have h_sq_diff : ∀ ω, M_k ω ^ 2 + 2 * (M_k ω * Δ ω) ≤ M_succ ω ^ 2 := by
    intro ω
    have : M_succ ω = M_k ω + Δ ω := by simp [Δ]
    rw [this]
    nlinarith [sq_nonneg (Δ ω)]
  have h_Δ_eq : ∀ ω, Δ ω = ∑ idx : Fin g.pieces.length, ∑ j : Fin m,
      g.pieces[idx].2.2 i j *
        (B (max (q k) (min (q (k + 1)) g.pieces[idx].2.1)) ω j -
         B (max (q k) (min (q (k + 1)) g.pieces[idx].1)) ω j) := by
    intro ω
    simp only [Δ, M_succ, M_k, SimpleIntegrand.itoSum, list_map_sum_eq_fin_sum, Finset.sum_apply,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun idx _ => ?_
    have hv := g.valid _ (List.getElem_mem idx.isLt)
    have hvec := B_min_sub_min B (hq_mono k (k + 1) (Nat.le_succ k)) hv.2.1 ω
    simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_sub]
    congr 1
    exact congrFun hvec j
  have h_orth : ∀ (idx : Fin g.pieces.length) (j : Fin m),
      ∫ ω in s, M_k ω *
        (B (max (q k) (min (q (k + 1)) g.pieces[idx].2.1)) ω j -
         B (max (q k) (min (q (k + 1)) g.pieces[idx].1)) ω j) ∂P = 0 := by
    intro idx j
    let u := max (q k) (min (q (k + 1)) g.pieces[idx].1)
    let v := max (q k) (min (q (k + 1)) g.pieces[idx].2.1)
    have hv := g.valid _ (List.getElem_mem idx.isLt)
    have hku : q k ≤ u := le_max_left _ _
    have hu_nonneg : 0 ≤ u := le_trans (hq_nonneg k) hku
    have huv : u ≤ v := max_le (le_max_left _ _) (le_trans (min_le_min_left _ hv.2.1) (le_max_right _ _))
    let X : Ω → ℝ := s.indicator M_k
    let Y : Ω → ℝ := fun ω => B v ω j - B u ω j
    have hX_Fu : Measurable[ℱ u] X :=
      ((h_adp_lin k).indicator hs).mono (hF.mono _ _ hku) le_rfl
    have hY_comap : Measurable[MeasurableSpace.comap (fun ω => B v ω - B u ω) inferInstance] Y :=
      (measurable_pi_apply j).comp (comap_measurable (fun ω => B v ω - B u ω))
    have hind : IndepFun X Y P :=
      indep_of_indep_of_le (hB.indep_increments u v hu_nonneg huv).symm
        hX_Fu.comap_le hY_comap.comap_le
    have hX_meas : Measurable X := hX_Fu.mono (hF.le u) le_rfl
    have hY_meas : Measurable Y :=
      ((measurable_pi_apply j).comp ((hB.adapted v (le_trans hu_nonneg huv)).mono (hF.le v) le_rfl)).sub
        ((measurable_pi_apply j).comp ((hB.adapted u hu_nonneg).mono (hF.le u) le_rfl))
    have h_ind_eq : ∫ ω in s, M_k ω * Y ω ∂P = ∫ ω, X ω * Y ω ∂P := by
      rw [← integral_indicator (𝒢.le k s hs)]
      congr 1
      ext ω
      by_cases hω : ω ∈ s <;> simp [X, hω]
    rw [h_ind_eq,
      hind.integral_fun_mul_eq_mul_integral hX_meas.aestronglyMeasurable hY_meas.aestronglyMeasurable,
      hB.mean_zero u v hu_nonneg huv j, mul_zero]
  have h_prod_int : ∀ (idx : Fin g.pieces.length) (j : Fin m),
      IntegrableOn (fun ω => g.pieces[idx].2.2 i j * (M_k ω *
        (B (max (q k) (min (q (k + 1)) g.pieces[idx].2.1)) ω j -
         B (max (q k) (min (q (k + 1)) g.pieces[idx].1)) ω j))) s P := by
    intro idx j
    have h_le : ∀ ω, |M_k ω * (B (max (q k) (min (q (k + 1)) g.pieces[idx].2.1)) ω j -
         B (max (q k) (min (q (k + 1)) g.pieces[idx].1)) ω j)| ≤
        M_k ω ^ 2 + (B (max (q k) (min (q (k + 1)) g.pieces[idx].2.1)) ω j -
         B (max (q k) (min (q (k + 1)) g.pieces[idx].1)) ω j) ^ 2 := by
      intro ω
      rw [abs_mul]
      nlinarith [sq_nonneg (|M_k ω| - |B (max (q k) (min (q (k + 1)) g.pieces[idx].2.1)) ω j -
         B (max (q k) (min (q (k + 1)) g.pieces[idx].1)) ω j|),
        sq_abs (M_k ω), sq_abs (B (max (q k) (min (q (k + 1)) g.pieces[idx].2.1)) ω j -
         B (max (q k) (min (q (k + 1)) g.pieces[idx].1)) ω j)]
    have hv := g.valid _ (List.getElem_mem idx.isLt)
    have hku : q k ≤ max (q k) (min (q (k + 1)) g.pieces[idx].1) := le_max_left _ _
    have hu0 : 0 ≤ max (q k) (min (q (k + 1)) g.pieces[idx].1) := le_trans (hq_nonneg k) hku
    have huv : max (q k) (min (q (k + 1)) g.pieces[idx].1) ≤
        max (q k) (min (q (k + 1)) g.pieces[idx].2.1) :=
      max_le (le_max_left _ _) (le_trans (min_le_min_left _ hv.2.1) (le_max_right _ _))
    have hv0 : 0 ≤ max (q k) (min (q (k + 1)) g.pieces[idx].2.1) := le_trans hu0 huv
    have h_meas_Y : Measurable (fun ω =>
        B (max (q k) (min (q (k + 1)) g.pieces[idx].2.1)) ω j -
        B (max (q k) (min (q (k + 1)) g.pieces[idx].1)) ω j) :=
      ((measurable_pi_apply j).comp ((hB.adapted _ hv0).mono (hF.le _) le_rfl)).sub
        ((measurable_pi_apply j).comp ((hB.adapted _ hu0).mono (hF.le _) le_rfl))
    have h_int_Y2 : Integrable (fun ω => (B (max (q k) (min (q (k + 1)) g.pieces[idx].2.1)) ω j -
        B (max (q k) (min (q (k + 1)) g.pieces[idx].1)) ω j) ^ 2) P := by
      simpa only [sq] using hB.integrable_increment_mul _ _ hu0 huv j j
    have h_int_MY : Integrable (fun ω => M_k ω *
        (B (max (q k) (min (q (k + 1)) g.pieces[idx].2.1)) ω j -
         B (max (q k) (min (q (k + 1)) g.pieces[idx].1)) ω j)) P := by
      refine ((h_int k).add h_int_Y2).mono'
        (((h_adp_lin k).mono (𝒢.le k) le_rfl).mul h_meas_Y).aestronglyMeasurable ?_
      filter_upwards with ω
      rw [Real.norm_eq_abs]
      exact h_le ω
    exact (h_int_MY.const_mul _).integrableOn
  have h_eq_cross : (fun ω => 2 * (M_k ω * Δ ω)) = fun ω => 2 * ∑ idx : Fin g.pieces.length,
      ∑ j : Fin m, g.pieces[idx].2.2 i j * (M_k ω *
        (B (max (q k) (min (q (k + 1)) g.pieces[idx].2.1)) ω j -
         B (max (q k) (min (q (k + 1)) g.pieces[idx].1)) ω j)) := by
    ext ω
    rw [h_Δ_eq ω, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have h_cross_zero : ∫ ω in s, 2 * (M_k ω * Δ ω) ∂P = 0 := by
    rw [h_eq_cross, integral_const_mul]
    rw [integral_finsetSum _ fun idx _ => integrable_finsetSum _ fun j _ => h_prod_int idx j]
    simp_rw [integral_finsetSum _ fun j _ => h_prod_int _ j, integral_const_mul]
    have h_sum_z : ∑ idx : Fin g.pieces.length, ∑ j : Fin m,
        g.pieces[idx].2.2 i j * ∫ ω in s, M_k ω *
          (B (max (q k) (min (q (k + 1)) g.pieces[idx].2.1)) ω j -
           B (max (q k) (min (q (k + 1)) g.pieces[idx].1)) ω j) ∂P = 0 := by
      refine Finset.sum_eq_zero fun idx _ => Finset.sum_eq_zero fun j _ => ?_
      rw [h_orth idx j, mul_zero]
    rw [h_sum_z, mul_zero]
  have h_int_cross : IntegrableOn (fun ω => 2 * (M_k ω * Δ ω)) s P := by
    rw [h_eq_cross]
    exact (integrable_finsetSum _ fun idx _ => integrable_finsetSum _ fun j _ => h_prod_int idx j).const_mul 2
  calc ∫ ω in s, M_k ω ^ 2 ∂P
      = ∫ ω in s, (M_k ω ^ 2 + 2 * (M_k ω * Δ ω)) ∂P := by
        rw [integral_add (h_int k).integrableOn h_int_cross, h_cross_zero, add_zero]
    _ ≤ ∫ ω in s, M_succ ω ^ 2 ∂P :=
        setIntegral_mono_on ((h_int k).integrableOn.add h_int_cross) (h_int (k + 1)).integrableOn
          (𝒢.le k s hs) fun ω _ => h_sq_diff ω

lemma prob_sup_itoSum_gt_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : ℝ → MeasurableSpace Ω) (hF : UsualConditions P ℱ)
    {T : ℝ} (hT : 0 < T) {d m : ℕ}
    (B : ℝ → Ω → (Fin m → ℝ)) (hB : IsBrownianMotion P ℱ m B)
    (g : SimpleIntegrand T d m) (i : Fin d) {δ : ℝ} (hδ : 0 < δ) :
    P {ω | ∃ t : Set.Icc (0 : ℝ) T, δ < |g.itoSum B t.1 ω i|} ≤
      ENNReal.ofReal ((∫ s in Set.Icc 0 T, frobSq (g.eval s) ∂volume) / δ ^ 2) := by
  let q : ℕ → ℕ → ℝ := fun N k => min ((k : ℝ) * T / (2 ^ N : ℝ)) T
  let E : ℕ → Set Ω := fun N => {ω | ∃ k ≤ 2 ^ N, δ < |g.itoSum B (q N k) ω i|}
  have hE_bound : ∀ N, P (E N) ≤
      ENNReal.ofReal ((∫ s in Set.Icc 0 T, frobSq (g.eval s) ∂volume) / δ ^ 2) := by
    intro N
    let 𝒢 : Filtration ℕ inferInstance := {
      seq := fun k => ℱ (q N k)
      mono' := fun k₁ k₂ hk => hF.mono _ _ (min_le_min_right T (by gcongr))
      le' := fun k => hF.le (q N k)
    }
    let X : ℕ → Ω → ℝ := fun k ω => (g.itoSum B (q N k) ω i) ^ 2
    have hsub := submartingale_itoSum_sq P ℱ hF hT B hB g i N
    have hmax := maximal_ineq hsub (fun k ω => sq_nonneg _) (ε := ⟨δ ^ 2, sq_nonneg δ⟩) (2 ^ N)
    have hsub_set : E N ⊆ {ω | ((⟨δ ^ 2, sq_nonneg δ⟩ : ℝ≥0) : ℝ) ≤
        (Finset.range (2 ^ N + 1)).sup' Finset.nonempty_range_add_one fun k => X k ω} := by
      intro ω hω
      rcases hω with ⟨k, hk, hgt⟩
      have h_mem : k ∈ Finset.range (2 ^ N + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hk)
      refine le_trans ?_ (Finset.le_sup' (fun k => X k ω) h_mem)
      change δ ^ 2 ≤ (g.itoSum B (q N k) ω i) ^ 2
      calc δ ^ 2 ≤ |g.itoSum B (q N k) ω i| ^ 2 := pow_le_pow_left₀ hδ.le hgt.le 2
        _ = (g.itoSum B (q N k) ω i) ^ 2 := sq_abs _
    have hq_end : q N (2 ^ N) = T := by
      simp only [q]
      have h_eq : ((2 ^ N : ℕ) : ℝ) * T / (2 ^ N : ℝ) = T := by
        push_cast; field_simp
      rw [h_eq, min_self]
    have h_int_le : ∫ ω in {ω | ((⟨δ ^ 2, sq_nonneg δ⟩ : ℝ≥0) : ℝ) ≤
        (Finset.range (2 ^ N + 1)).sup' Finset.nonempty_range_add_one fun k => X k ω},
          X (2 ^ N) ω ∂P ≤ ∫ s in Set.Icc 0 T, frobSq (g.eval s) ∂volume := by
      calc ∫ ω in {ω | ((⟨δ ^ 2, sq_nonneg δ⟩ : ℝ≥0) : ℝ) ≤
            (Finset.range (2 ^ N + 1)).sup' Finset.nonempty_range_add_one fun k => X k ω},
              X (2 ^ N) ω ∂P
          ≤ ∫ ω, X (2 ^ N) ω ∂P :=
            setIntegral_le_integral (hsub.integrable _) (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        _ ≤ ∫ ω, euclidSq (g.itoSum B T ω) ∂P := by
            refine integral_mono (hsub.integrable _) (itoSum_integrable_sq P ℱ hF B hB g hT.le) ?_
            intro ω
            simp only [X, hq_end]
            exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        _ = ∫ s in Set.Icc 0 T, frobSq (g.eval s) ∂volume :=
            itoSum_isometry P ℱ hF B hB g hT.le
    have h_mul_le : ENNReal.ofReal (δ ^ 2) * P (E N) ≤
        ENNReal.ofReal (∫ s in Set.Icc 0 T, frobSq (g.eval s) ∂volume) := by
      calc ENNReal.ofReal (δ ^ 2) * P (E N)
          ≤ ENNReal.ofReal (δ ^ 2) * P {ω | ((⟨δ ^ 2, sq_nonneg δ⟩ : ℝ≥0) : ℝ) ≤
              (Finset.range (2 ^ N + 1)).sup' Finset.nonempty_range_add_one fun k => X k ω} := by
            gcongr
        _ ≤ ENNReal.ofReal (∫ s in Set.Icc 0 T, frobSq (g.eval s) ∂volume) := by
            rw [ENNReal.ofReal_eq_coe_nnreal (sq_nonneg δ)]
            exact hmax.trans (ENNReal.ofReal_le_ofReal h_int_le)
    have hδ2_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (δ ^ 2) := ENNReal.ofReal_pos.2 (sq_pos_of_pos hδ)
    rw [mul_comm] at h_mul_le
    rw [← ENNReal.le_div_iff_mul_le (Or.inl hδ2_pos.ne') (Or.inl ENNReal.ofReal_ne_top)] at h_mul_le
    refine h_mul_le.trans_eq ?_
    rw [← ENNReal.ofReal_div_of_pos (sq_pos_of_pos hδ)]
  have hE_mono : Monotone E := by
    refine monotone_nat_of_le_succ fun N ω hω => ?_
    rcases hω with ⟨k, hk, hgt⟩
    refine ⟨2 * k, by omega, ?_⟩
    have hq_eq : q (N + 1) (2 * k) = q N k := by
      simp only [q]
      congr 1
      push_cast
      ring
    rwa [hq_eq]
  have h_sub_union : {ω | ∃ t : Set.Icc (0 : ℝ) T, δ < |g.itoSum B t.1 ω i|} ⊆ ⋃ N, E N := by
    intro ω hω
    rcases hω with ⟨t, ht⟩
    have hcont : Continuous (fun s => |g.itoSum B s ω i|) :=
      ((continuous_apply i).comp (itoSum_continuous g B ω (hB.continuous_paths ω))).abs
    rw [Metric.continuous_iff] at hcont
    obtain ⟨r, hr_pos, hr⟩ := hcont t.1 (|g.itoSum B t.1 ω i| - δ) (sub_pos.2 ht)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show 0 < r / T by positivity)
    have hN_pow : T / (2 ^ N : ℝ) < r := by
      have h2 : (N : ℝ) + 1 ≤ (2 ^ N : ℝ) := by
        have : N + 1 ≤ 2 ^ N := Nat.lt_pow_self (by norm_num)
        exact_mod_cast this
      have h1 : 1 / (2 ^ N : ℝ) < r / T :=
        lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) h2) hN
      rw [lt_div_iff₀ hT] at h1
      simpa only [one_div, inv_mul_eq_div] using h1
    let k := Nat.floor (t.1 * (2 ^ N : ℝ) / T)
    have hk_le : k ≤ 2 ^ N := by
      refine Nat.floor_le_of_le ?_
      rw [div_le_iff₀ hT]
      calc t.1 * (2 ^ N : ℝ) ≤ T * (2 ^ N : ℝ) := by gcongr; exact t.2.2
        _ = ((2 ^ N : ℕ) : ℝ) * T := by push_cast; ring
    have hq_eq : q N k = (k : ℝ) * T / (2 ^ N : ℝ) := by
      apply min_eq_left
      rw [div_le_iff₀ (by positivity)]
      calc (k : ℝ) * T ≤ ((2 ^ N : ℕ) : ℝ) * T := by gcongr
        _ = T * (2 ^ N : ℝ) := by push_cast; ring
    have hdist : dist (q N k) t.1 < r := by
      rw [Real.dist_eq, hq_eq]
      have hk1 : (k : ℝ) ≤ t.1 * (2 ^ N : ℝ) / T :=
        Nat.floor_le (div_nonneg (mul_nonneg t.2.1 (by positivity)) hT.le)
      have hk2 : t.1 * (2 ^ N : ℝ) / T < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [le_div_iff₀ hT] at hk1
      rw [div_lt_iff₀ hT] at hk2
      have h_nonneg : 0 ≤ t.1 - (k : ℝ) * T / (2 ^ N : ℝ) := by
        rw [sub_nonneg, div_le_iff₀ (by positivity)]
        linarith
      have h_lt : t.1 - (k : ℝ) * T / (2 ^ N : ℝ) < T / (2 ^ N : ℝ) := by
        have h_num : t.1 * (2 ^ N : ℝ) - (k : ℝ) * T < T := by linarith
        have h_eq : t.1 - (k : ℝ) * T / (2 ^ N : ℝ) =
            (t.1 * (2 ^ N : ℝ) - (k : ℝ) * T) / (2 ^ N : ℝ) := by
          field_simp
        rw [h_eq]
        exact div_lt_div_of_pos_right h_num (by positivity)
      rw [abs_sub_comm, abs_of_nonneg h_nonneg]
      exact lt_trans h_lt hN_pow
    have hr_q := hr (q N k) hdist
    rw [Real.dist_eq] at hr_q
    have hgt_q : δ < |g.itoSum B (q N k) ω i| := by
      linarith [(abs_lt.1 hr_q).1]
    exact Set.mem_iUnion.2 ⟨N, k, hk_le, hgt_q⟩
  calc P {ω | ∃ t : Set.Icc (0 : ℝ) T, δ < |g.itoSum B t.1 ω i|}
      ≤ P (⋃ N, E N) := measure_mono h_sub_union
    _ = ⨆ N, P (E N) := hE_mono.measure_iUnion
    _ ≤ ENNReal.ofReal ((∫ s in Set.Icc 0 T, frobSq (g.eval s) ∂volume) / δ ^ 2) :=
        iSup_le hE_bound

lemma ae_uniform_cauchy_itoSum {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : ℝ → MeasurableSpace Ω) (hF : UsualConditions P ℱ)
    {T C : ℝ} (hT : 0 < T) {d m : ℕ}
    (σ : Set.Icc (0 : ℝ) T → (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (hσ : ∀ (i : Fin d) (j : Fin m),
      Measurable (fun p : Set.Icc (0 : ℝ) T × (Fin d → ℝ) => σ p.1 p.2 i j))
    (hEllip : ∀ (t : Set.Icc (0 : ℝ) T) (x y : Fin d → ℝ),
      (1 / C) * euclidSq y ≤ ∑ i : Fin d, y i * ((σ t x * (σ t x).transpose).mulVec y i) ∧
      ∑ i : Fin d, y i * ((σ t x * (σ t x).transpose).mulVec y i) ≤ C * euclidSq y)
    (B : ℝ → Ω → (Fin m → ℝ)) (hB : IsBrownianMotion P ℱ m B)
    (x : Fin d → ℝ) :
    ∀ᵐ ω ∂P, ∃ R : ℕ, ∀ r ≥ R, ∀ t : Set.Icc (0 : ℝ) T, ∀ i : Fin d,
      |(h_simple hT σ hσ hEllip (r + 1) x).itoSum B t.1 ω i -
       (h_simple hT σ hσ hEllip r x).itoSum B t.1 ω i| ≤ (1 / 2 : ℝ) ^ r := by
  let S_bad : ℕ → Set Ω := fun r =>
    ⋃ i : Fin d, {ω | ∃ t : Set.Icc (0 : ℝ) T,
      (1 / 2 : ℝ) ^ r <
        |(h_simple hT σ hσ hEllip (r + 1) x).itoSum B t.1 ω i -
         (h_simple hT σ hσ hEllip r x).itoSum B t.1 ω i|}
  have hS_bound : ∀ r, P (S_bad r) ≤ (d : ℝ≥0∞) * ENNReal.ofReal ((1 / 4 : ℝ) ^ r) := by
    intro r
    let g_diff := simpleSub (h_simple hT σ hσ hEllip (r + 1) x) (h_simple hT σ hσ hEllip r x)
    have h_frob : ∫ s in Set.Icc 0 T, frobSq (g_diff.eval s) ∂volume ≤ (1 / 4 : ℝ) * (1 / 16 : ℝ) ^ r := by
      have h1 : ∀ s, frobSq (g_diff.eval s) ≤
          2 * frobSq ((h_simple hT σ hσ hEllip (r + 1) x).eval s - sigmaExt hT σ s x) +
          2 * frobSq (sigmaExt hT σ s x - (h_simple hT σ hσ hEllip r x).eval s) := fun s => by
        rw [simpleSub_eval]
        exact frobSq_sub_le _ _ _
      have h_int_r : ∀ k, IntegrableOn (fun s =>
          frobSq ((h_simple hT σ hσ hEllip k x).eval s - sigmaExt hT σ s x)) (Set.Icc 0 T) volume := by
        intro k
        refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
        simp only [Matrix.sub_apply, h_simple, dyadicSimple_eval_eq]
        exact integrableOn_dyadicAvg_sigmaExt_Icc hT σ hσ hEllip x _ i j
      have h_frob_symm : ∀ A B : Matrix (Fin d) (Fin m) ℝ, frobSq (A - B) = frobSq (B - A) := by
        intro A B
        simp only [frobSq, Matrix.sub_apply]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have h_int_diff : IntegrableOn (fun s => frobSq (g_diff.eval s)) (Set.Icc 0 T) volume := by
        have h_nonneg : ∀ s, 0 ≤ frobSq (g_diff.eval s) := fun s => frobSq_nonneg _
        -- g_diff.eval is a finite sum of bounded piecewise constant functions on Icc 0 T
        rw [IntegrableOn, (Measure.restrict_congr_set Ioc_ae_eq_Icc.symm)]
        have h_eval_eq : ∀ s, g_diff.eval s =
            (h_simple hT σ hσ hEllip (r + 1) x).eval s - (h_simple hT σ hσ hEllip r x).eval s :=
          simpleSub_eval _ _
        have h_bd_int : IntegrableOn (fun s =>
            2 * frobSq ((h_simple hT σ hσ hEllip (r + 1) x).eval s - sigmaExt hT σ s x) +
            2 * frobSq ((h_simple hT σ hσ hEllip r x).eval s - sigmaExt hT σ s x))
            (Set.Ioc 0 T) volume :=
          IntegrableOn.mono_set (((h_int_r (r + 1)).const_mul 2).add ((h_int_r r).const_mul 2))
            Set.Ioc_subset_Icc_self
        refine h_bd_int.mono' ?_ ?_
        · have h_meas : Measurable (fun s => frobSq (g_diff.eval s)) := by
            simp_rw [h_eval_eq]
            refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
            have h_pair : Measurable (fun s : ℝ => (s, x)) := measurable_id.prodMk measurable_const
            have hm1 := (measurable_dyadicSimple_eval hT σ hσ (N_idx hT σ hσ hEllip (r + 1) x) i j).comp h_pair
            have hm0 := (measurable_dyadicSimple_eval hT σ hσ (N_idx hT σ hσ hEllip r x) i j).comp h_pair
            exact (hm1.sub hm0).pow_const 2
          exact h_meas.aestronglyMeasurable.restrict
        · filter_upwards with s
          rw [Real.norm_eq_abs, abs_of_nonneg (frobSq_nonneg _)]
          simpa only [h_frob_symm (sigmaExt hT σ s x)] using h1 s
      have h_int_r_symm : IntegrableOn (fun s =>
          frobSq (sigmaExt hT σ s x - (h_simple hT σ hσ hEllip r x).eval s)) (Set.Icc 0 T) volume := by
        simpa only [h_frob_symm] using h_int_r r
      calc ∫ s in Set.Icc 0 T, frobSq (g_diff.eval s) ∂volume
          ≤ ∫ s in Set.Icc 0 T,
              (2 * frobSq ((h_simple hT σ hσ hEllip (r + 1) x).eval s - sigmaExt hT σ s x) +
               2 * frobSq (sigmaExt hT σ s x - (h_simple hT σ hσ hEllip r x).eval s)) ∂volume :=
            setIntegral_mono_on h_int_diff (((h_int_r (r + 1)).const_mul 2).add
              (h_int_r_symm.const_mul 2)) measurableSet_Icc fun s _ => h1 s
        _ = 2 * ∫ s in Set.Icc 0 T,
              frobSq ((h_simple hT σ hσ hEllip (r + 1) x).eval s - sigmaExt hT σ s x) ∂volume +
            2 * ∫ s in Set.Icc 0 T,
              frobSq ((h_simple hT σ hσ hEllip r x).eval s - sigmaExt hT σ s x) ∂volume := by
            rw [integral_add ((h_int_r (r + 1)).const_mul 2) (h_int_r_symm.const_mul 2),
              integral_const_mul, integral_const_mul]
            simp_rw [h_frob_symm (sigmaExt hT σ _ x)]
        _ ≤ 2 * ((1 / 16 : ℝ) ^ (r + 2)) + 2 * ((1 / 16 : ℝ) ^ (r + 1)) := by
            have hb1 := err_h_simple_le hT σ hσ hEllip (r + 1) x
            have hb0 := err_h_simple_le hT σ hσ hEllip r x
            linarith
        _ ≤ (1 / 4 : ℝ) * (1 / 16 : ℝ) ^ r := by
            have : (1 / 16 : ℝ) ^ (r + 2) ≤ (1 / 16 : ℝ) ^ (r + 1) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            calc 2 * (1 / 16 : ℝ) ^ (r + 2) + 2 * (1 / 16 : ℝ) ^ (r + 1)
                ≤ 4 * (1 / 16 : ℝ) ^ (r + 1) := by linarith
              _ = (1 / 4 : ℝ) * (1 / 16 : ℝ) ^ r := by rw [pow_succ]; ring
    have h_each : ∀ i : Fin d,
        P {ω | ∃ t : Set.Icc (0 : ℝ) T, (1 / 2 : ℝ) ^ r < |g_diff.itoSum B t.1 ω i|} ≤
        ENNReal.ofReal ((1 / 4 : ℝ) ^ r) := by
      intro i
      refine (prob_sup_itoSum_gt_le P ℱ hF hT B hB g_diff i (by positivity)).trans ?_
      refine ENNReal.ofReal_le_ofReal ?_
      have hdiv : ((∫ s in Set.Icc 0 T, frobSq (g_diff.eval s) ∂volume) / ((1 / 2 : ℝ) ^ r) ^ 2) ≤
          ((1 / 4 : ℝ) * (1 / 16 : ℝ) ^ r) / ((1 / 2 : ℝ) ^ r) ^ 2 := by
        gcongr
      refine hdiv.trans ?_
      have h16 : (1 / 16 : ℝ) ^ r = ((1 / 4 : ℝ) ^ r) * ((1 / 2 : ℝ) ^ r) ^ 2 := by
        calc (1 / 16 : ℝ) ^ r = ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ 2) ^ r := by norm_num
          _ = (1 / 4 : ℝ) ^ r * ((1 / 2 : ℝ) ^ 2) ^ r := mul_pow _ _ _
          _ = (1 / 4 : ℝ) ^ r * ((1 / 2 : ℝ) ^ r) ^ 2 := by rw [← pow_mul, mul_comm 2 r, pow_mul]
      rw [h16]
      have hpow_ne : ((1 / 2 : ℝ) ^ r) ^ 2 ≠ 0 := by positivity
      calc ((1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ r * ((1 / 2 : ℝ) ^ r) ^ 2)) / ((1 / 2 : ℝ) ^ r) ^ 2
          = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ r := by field_simp [hpow_ne]
        _ ≤ (1 / 4 : ℝ) ^ r := by
            nlinarith [show (0 : ℝ) ≤ (1 / 4 : ℝ) ^ r by positivity]
    have hS_eq : S_bad r = ⋃ i : Fin d,
        {ω | ∃ t : Set.Icc (0 : ℝ) T, (1 / 2 : ℝ) ^ r < |g_diff.itoSum B t.1 ω i|} := by
      ext ω
      simp only [S_bad, Set.mem_iUnion, Set.mem_ofPred_eq, g_diff, simpleSub_itoSum, Pi.sub_apply]
    rw [hS_eq]
    calc P (⋃ i : Fin d, {ω | ∃ t : Set.Icc (0 : ℝ) T, (1 / 2 : ℝ) ^ r < |g_diff.itoSum B t.1 ω i|})
        ≤ ∑ i : Fin d, P {ω | ∃ t : Set.Icc (0 : ℝ) T, (1 / 2 : ℝ) ^ r < |g_diff.itoSum B t.1 ω i|} :=
          measure_iUnion_fintype_le _ _
      _ ≤ ∑ _i : Fin d, ENNReal.ofReal ((1 / 4 : ℝ) ^ r) := Finset.sum_le_sum fun i _ => h_each i
      _ = (d : ℝ≥0∞) * ENNReal.ofReal ((1 / 4 : ℝ) ^ r) := by simp
  have h_summable : (∑' r, P (S_bad r)) ≠ ∞ := by
    have h_tsum_le : ∑' r, P (S_bad r) ≤
        (d : ℝ≥0∞) * ∑' r : ℕ, ((1 / 4 : ℝ≥0) : ℝ≥0∞) ^ r := by
      rw [← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun r => (hS_bound r).trans_eq ?_
      congr 1
      rw [← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal]
      congr 1
    refine ne_top_of_le_ne_top ?_ h_tsum_le
    refine ENNReal.mul_ne_top (ENNReal.natCast_ne_top d) ?_
    rw [ENNReal.tsum_geometric]
    refine ENNReal.inv_ne_top.2 (ne_of_gt (tsub_pos_of_lt ?_))
    exact ENNReal.coe_lt_one_iff.2 (by norm_num)
  have h_bc := measure_limsup_atTop_eq_zero h_summable
  rw [ae_iff]
  refine measure_mono_null ?_ h_bc
  intro ω hω
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_forall, not_le] at hω
  rw [Filter.limsup_eq_iInf_iSup_of_nat]
  simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion,
    Set.mem_ofPred_eq]
  intro R
  obtain ⟨r, hr_ge, t, i, hgt⟩ := hω R
  exact ⟨r, hr_ge, Set.mem_iUnion.2 ⟨i, t, hgt⟩⟩

end MaximalInequality

section MainConstruction

noncomputable def F_seq {T C : ℝ} (hT : 0 < T) {d m : ℕ}
    (σ : Set.Icc (0 : ℝ) T → (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (hσ : ∀ (i : Fin d) (j : Fin m),
      Measurable (fun p : Set.Icc (0 : ℝ) T × (Fin d → ℝ) => σ p.1 p.2 i j))
    (hEllip : ∀ (t : Set.Icc (0 : ℝ) T) (x y : Fin d → ℝ),
      (1 / C) * euclidSq y ≤ ∑ i : Fin d, y i * ((σ t x * (σ t x).transpose).mulVec y i) ∧
      ∑ i : Fin d, y i * ((σ t x * (σ t x).transpose).mulVec y i) ≤ C * euclidSq y)
    {Ω : Type*} (B : ℝ → Ω → (Fin m → ℝ))
    (r : ℕ) (t : Set.Icc (0 : ℝ) T) (x : Fin d → ℝ) (ω : Ω) : Fin d → ℝ :=
  x + (h_simple hT σ hσ hEllip r x).itoSum B t.1 ω

noncomputable def F_sol {T C : ℝ} (hT : 0 < T) {d m : ℕ}
    (σ : Set.Icc (0 : ℝ) T → (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (hσ : ∀ (i : Fin d) (j : Fin m),
      Measurable (fun p : Set.Icc (0 : ℝ) T × (Fin d → ℝ) => σ p.1 p.2 i j))
    (hEllip : ∀ (t : Set.Icc (0 : ℝ) T) (x y : Fin d → ℝ),
      (1 / C) * euclidSq y ≤ ∑ i : Fin d, y i * ((σ t x * (σ t x).transpose).mulVec y i) ∧
      ∑ i : Fin d, y i * ((σ t x * (σ t x).transpose).mulVec y i) ≤ C * euclidSq y)
    {Ω : Type*} (B : ℝ → Ω → (Fin m → ℝ))
    (t : Set.Icc (0 : ℝ) T) (x : Fin d → ℝ) (ω : Ω) (i : Fin d) : ℝ :=
  @ite _ (∀ q : ℕ, ∃ K : ℕ, ∀ r ≥ K, ∀ s ≥ K,
      |F_seq hT σ hσ hEllip B r t x ω i - F_seq hT σ hσ hEllip B s t x ω i| <
        1 / ((q : ℝ) + 1)) (Classical.propDecidable _)
    (Filter.liminf (fun r => F_seq hT σ hσ hEllip B r t x ω i) Filter.atTop)
    (x i)

lemma cauchy_iff_rat {u : ℕ → ℝ} :
    CauchySeq u ↔ ∀ q : ℕ, ∃ K : ℕ, ∀ r ≥ K, ∀ s ≥ K, |u r - u s| < 1 / ((q : ℝ) + 1) := by
  rw [Metric.cauchySeq_iff]
  constructor
  · intro h q
    exact h (1 / ((q : ℝ) + 1)) (by positivity)
  · intro h ε hε
    obtain ⟨q, hq⟩ := exists_nat_one_div_lt hε
    obtain ⟨K, hK⟩ := h q
    exact ⟨K, fun r hr s hs => lt_trans (hK r hr s hs) hq⟩

lemma F_sol_eq_lim_of_tendsto {T C : ℝ} (hT : 0 < T) {d m : ℕ}
    (σ : Set.Icc (0 : ℝ) T → (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (hσ : ∀ (i : Fin d) (j : Fin m),
      Measurable (fun p : Set.Icc (0 : ℝ) T × (Fin d → ℝ) => σ p.1 p.2 i j))
    (hEllip : ∀ (t : Set.Icc (0 : ℝ) T) (x y : Fin d → ℝ),
      (1 / C) * euclidSq y ≤ ∑ i : Fin d, y i * ((σ t x * (σ t x).transpose).mulVec y i) ∧
      ∑ i : Fin d, y i * ((σ t x * (σ t x).transpose).mulVec y i) ≤ C * euclidSq y)
    {Ω : Type*} (B : ℝ → Ω → (Fin m → ℝ))
    {t : Set.Icc (0 : ℝ) T} {x : Fin d → ℝ} {ω : Ω} {i : Fin d} {l : ℝ}
    (hl : Filter.Tendsto (fun r => F_seq hT σ hσ hEllip B r t x ω i) Filter.atTop (nhds l)) :
    F_sol hT σ hσ hEllip B t x ω i = l := by
  have hcauchy : ∀ q : ℕ, ∃ K : ℕ, ∀ r ≥ K, ∀ s ≥ K,
      |F_seq hT σ hσ hEllip B r t x ω i - F_seq hT σ hσ hEllip B s t x ω i| <
        1 / ((q : ℝ) + 1) :=
    cauchy_iff_rat.1 hl.cauchySeq
  dsimp only [F_sol]
  rw [if_pos hcauchy]
  exact hl.liminf_eq

lemma measurable_F_sol_of_seq {α : Type*} (m : MeasurableSpace α) {d : ℕ}
    (seq : ℕ → α → (Fin d → ℝ)) (base : α → (Fin d → ℝ))
    (h_seq : ∀ r i, @Measurable α ℝ m _ (fun a => seq r a i))
    (h_base : ∀ i, @Measurable α ℝ m _ (fun a => base a i)) :
    @Measurable α (Fin d → ℝ) m _ (fun a i =>
      @ite _ (∀ q : ℕ, ∃ K : ℕ, ∀ r ≥ K, ∀ s ≥ K,
          |seq r a i - seq s a i| < 1 / ((q : ℝ) + 1))
        (Classical.propDecidable _)
        (Filter.liminf (fun r => seq r a i) Filter.atTop)
        (base a i)) := by
  let _ := m
  rw [measurable_pi_iff]
  intro i
  have h_set : MeasurableSet {a : α |
      ∀ q : ℕ, ∃ K : ℕ, ∀ r ≥ K, ∀ s ≥ K,
        |seq r a i - seq s a i| < 1 / ((q : ℝ) + 1)} := by
    have h_eq : {a : α | ∀ q : ℕ, ∃ K : ℕ, ∀ r ≥ K, ∀ s ≥ K,
          |seq r a i - seq s a i| < 1 / ((q : ℝ) + 1)} =
        ⋂ q : ℕ, ⋃ K : ℕ, ⋂ r : ℕ, ⋂ (_ : r ≥ K), ⋂ s : ℕ, ⋂ (_ : s ≥ K),
          {a | |seq r a i - seq s a i| < 1 / ((q : ℝ) + 1)} := by
      ext a; simp
    rw [h_eq]
    refine MeasurableSet.iInter fun q => MeasurableSet.iUnion fun K =>
      MeasurableSet.iInter fun r => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun s => MeasurableSet.iInter fun _ => ?_
    exact measurableSet_lt (continuous_abs.measurable.comp ((h_seq r i).sub (h_seq s i)))
      measurable_const
  exact Measurable.ite h_set (Measurable.liminf fun r => h_seq r i) (h_base i)

lemma measurable_F_sol_joint {T C : ℝ} (hT : 0 < T) {d m : ℕ}
    (σ : Set.Icc (0 : ℝ) T → (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (hσ : ∀ (i : Fin d) (j : Fin m),
      Measurable (fun p : Set.Icc (0 : ℝ) T × (Fin d → ℝ) => σ p.1 p.2 i j))
    (hEllip : ∀ (t : Set.Icc (0 : ℝ) T) (x y : Fin d → ℝ),
      (1 / C) * euclidSq y ≤ ∑ i : Fin d, y i * ((σ t x * (σ t x).transpose).mulVec y i) ∧
      ∑ i : Fin d, y i * ((σ t x * (σ t x).transpose).mulVec y i) ≤ C * euclidSq y)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ℱ : ℝ → MeasurableSpace Ω) (hF : UsualConditions P ℱ)
    (B : ℝ → Ω → (Fin m → ℝ)) (hB : IsBrownianMotion P ℱ m B) :
    Measurable (fun p : Set.Icc (0 : ℝ) T × (Fin d → ℝ) × Ω =>
      F_sol hT σ hσ hEllip B p.1 p.2.1 p.2.2) := by
  refine measurable_F_sol_of_seq inferInstance
    (fun r (p : Set.Icc (0 : ℝ) T × (Fin d → ℝ) × Ω) => F_seq hT σ hσ hEllip B r p.1 p.2.1 p.2.2)
    (fun p => p.2.1) ?_ ?_
  · intro r i
    have h_x : Measurable (fun p : Set.Icc (0 : ℝ) T × (Fin d → ℝ) × Ω => p.2.1 i) :=
      (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
    have h_ito : Measurable (fun p : Set.Icc (0 : ℝ) T × (Fin d → ℝ) × Ω =>
        (h_simple hT σ hσ hEllip r p.2.1).itoSum B p.1.1 p.2.2 i) :=
      (measurable_pi_apply i).comp (measurable_h_simple_itoSum hT σ hσ hEllip P ℱ hF B hB r)
    exact h_x.add h_ito
  · intro i
    exact (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)

lemma measurable_F_sol_adapted {T C : ℝ} (hT : 0 < T) {d m : ℕ}
    (σ : Set.Icc (0 : ℝ) T → (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (hσ : ∀ (i : Fin d) (j : Fin m),
      Measurable (fun p : Set.Icc (0 : ℝ) T × (Fin d → ℝ) => σ p.1 p.2 i j))
    (hEllip : ∀ (t : Set.Icc (0 : ℝ) T) (x y : Fin d → ℝ),
      (1 / C) * euclidSq y ≤ ∑ i : Fin d, y i * ((σ t x * (σ t x).transpose).mulVec y i) ∧
      ∑ i : Fin d, y i * ((σ t x * (σ t x).transpose).mulVec y i) ≤ C * euclidSq y)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ℱ : ℝ → MeasurableSpace Ω) (hF : UsualConditions P ℱ)
    (B : ℝ → Ω → (Fin m → ℝ)) (hB : IsBrownianMotion P ℱ m B)
    (t : Set.Icc (0 : ℝ) T) (x : Fin d → ℝ) :
    Measurable[ℱ t.1] (fun ω => F_sol hT σ hσ hEllip B t x ω) := by
  refine measurable_F_sol_of_seq (ℱ t.1)
    (fun r ω => F_seq hT σ hσ hEllip B r t x ω)
    (fun _ => x) ?_ ?_
  · intro r i
    have h_term : ∀ (idx : Fin (h_simple hT σ hσ hEllip r x).pieces.length) (j : Fin m),
        Measurable[ℱ t.1] (fun ω =>
          (h_simple hT σ hσ hEllip r x).pieces[idx].2.2 i j *
            (B (min t.1 (h_simple hT σ hσ hEllip r x).pieces[idx].2.1) ω j -
             B (min t.1 (h_simple hT σ hσ hEllip r x).pieces[idx].1) ω j)) := by
      intro idx j
      have hv := (h_simple hT σ hσ hEllip r x).valid _ (List.getElem_mem idx.isLt)
      have h1 : Measurable[ℱ t.1] (fun ω =>
          B (min t.1 (h_simple hT σ hσ hEllip r x).pieces[idx].2.1) ω j) :=
        ((measurable_pi_apply j).comp
          (hB.adapted (min t.1 (h_simple hT σ hσ hEllip r x).pieces[idx].2.1)
            (le_min t.2.1 (le_trans hv.1 hv.2.1)))).mono
          (hF.mono _ _ (min_le_left _ _)) le_rfl
      have h0 : Measurable[ℱ t.1] (fun ω =>
          B (min t.1 (h_simple hT σ hσ hEllip r x).pieces[idx].1) ω j) :=
        ((measurable_pi_apply j).comp
          (hB.adapted (min t.1 (h_simple hT σ hσ hEllip r x).pieces[idx].1)
            (le_min t.2.1 hv.1))).mono
          (hF.mono _ _ (min_le_left _ _)) le_rfl
      let _ := ℱ t.1
      exact (h1.sub h0).const_mul _
    let _ := ℱ t.1
    refine measurable_const.add ?_
    unfold SimpleIntegrand.itoSum
    simp_rw [list_map_sum_eq_fin_sum, Finset.sum_apply, Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum _ fun idx _ => Finset.measurable_sum _ fun j _ => h_term idx j
  · intro i
    exact @measurable_const ℝ Ω _ (ℱ t.1) (x i)

lemma seq_diff_bound_of_step {u : ℕ → ℝ} {R : ℕ}
    (hu : ∀ r ≥ R, |u (r + 1) - u r| ≤ (1 / 2 : ℝ) ^ r)
    {r₀ s₀ : ℕ} (hr₀ : R ≤ r₀) (hrs : r₀ ≤ s₀) :
    |u s₀ - u r₀| ≤ 2 * (1 / 2 : ℝ) ^ r₀ - 2 * (1 / 2 : ℝ) ^ s₀ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hrs
  clear hrs
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : |u (r₀ + (k + 1)) - u (r₀ + k)| ≤ (1 / 2 : ℝ) ^ (r₀ + k) := by
      simpa only [Nat.add_assoc] using hu (r₀ + k) (by omega)
    have htri := abs_add_le (u (r₀ + (k + 1)) - u (r₀ + k)) (u (r₀ + k) - u r₀)
    have h_eq : (u (r₀ + (k + 1)) - u (r₀ + k)) + (u (r₀ + k) - u r₀) =
        u (r₀ + (k + 1)) - u r₀ := by ring
    rw [h_eq] at htri
    have h_geom : (1 / 2 : ℝ) ^ (r₀ + k) +
        (2 * (1 / 2 : ℝ) ^ r₀ - 2 * (1 / 2 : ℝ) ^ (r₀ + k)) =
        2 * (1 / 2 : ℝ) ^ r₀ - 2 * (1 / 2 : ℝ) ^ (r₀ + (k + 1)) := by
      rw [← Nat.add_assoc, pow_succ]; ring
    linarith

lemma cauchySeq_of_step_bound {u : ℕ → ℝ} {R : ℕ}
    (hu : ∀ r ≥ R, |u (r + 1) - u r| ≤ (1 / 2 : ℝ) ^ r) :
    CauchySeq u := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt (show 0 < ε / 5 by positivity)
  have hK_pow : 4 * (1 / 2 : ℝ) ^ K < ε := by
    have h1 : (1 / 2 : ℝ) ^ K ≤ 1 / ((K : ℝ) + 1) := by
      rw [one_div_pow, one_div_le_one_div (by positivity) (by positivity)]
      have : K + 1 ≤ 2 ^ K := Nat.lt_pow_self (by norm_num)
      exact_mod_cast this
    linarith
  let N := max R K
  refine ⟨N, fun r hr s hs => ?_⟩
  rw [Real.dist_eq]
  have hr1 := seq_diff_bound_of_step hu (le_max_left R K) hr
  have hs1 := seq_diff_bound_of_step hu (le_max_left R K) hs
  have hN1 : (1 / 2 : ℝ) ^ N ≤ (1 / 2 : ℝ) ^ K :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_right R K)
  have htri := abs_sub_le (u r) (u N) (u s)
  rw [abs_sub_comm (u N) (u s)] at htri
  have hr_nonneg : 0 ≤ (1 / 2 : ℝ) ^ r := by positivity
  have hs_nonneg : 0 ≤ (1 / 2 : ℝ) ^ s := by positivity
  linarith

lemma F_sol_ae_continuous {T C : ℝ} (hT : 0 < T) {d m : ℕ}
    (σ : Set.Icc (0 : ℝ) T → (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (hσ : ∀ (i : Fin d) (j : Fin m),
      Measurable (fun p : Set.Icc (0 : ℝ) T × (Fin d → ℝ) => σ p.1 p.2 i j))
    (hEllip : ∀ (t : Set.Icc (0 : ℝ) T) (x y : Fin d → ℝ),
      (1 / C) * euclidSq y ≤ ∑ i : Fin d, y i * ((σ t x * (σ t x).transpose).mulVec y i) ∧
      ∑ i : Fin d, y i * ((σ t x * (σ t x).transpose).mulVec y i) ≤ C * euclidSq y)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : ℝ → MeasurableSpace Ω) (hF : UsualConditions P ℱ)
    (B : ℝ → Ω → (Fin m → ℝ)) (hB : IsBrownianMotion P ℱ m B)
    (x : Fin d → ℝ) :
    ∀ᵐ ω ∂P, Continuous (fun t : Set.Icc (0 : ℝ) T => F_sol hT σ hσ hEllip B t x ω) := by
  filter_upwards [ae_uniform_cauchy_itoSum P ℱ hF hT σ hσ hEllip B hB x] with ω hω
  rcases hω with ⟨R, hR⟩
  have h_unif_bd : ∀ r₀ ≥ R, ∀ (t : Set.Icc (0 : ℝ) T) (i : Fin d),
      |F_sol hT σ hσ hEllip B t x ω i - F_seq hT σ hσ hEllip B r₀ t x ω i| ≤
        2 * (1 / 2 : ℝ) ^ r₀ := by
    intro r₀ hr₀ t i
    have hu : ∀ k ≥ R, |F_seq hT σ hσ hEllip B (k + 1) t x ω i -
        F_seq hT σ hσ hEllip B k t x ω i| ≤ (1 / 2 : ℝ) ^ k := by
      intro k hk
      simpa only [F_seq, Pi.add_apply, add_sub_add_left_eq_sub] using hR k hk t i
    obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete
      (cauchySeq_of_step_bound (u := fun k => F_seq hT σ hσ hEllip B k t x ω i) hu)
    have hl_eq : F_sol hT σ hσ hEllip B t x ω i = l :=
      F_sol_eq_lim_of_tendsto hT σ hσ hEllip B hl
    rw [hl_eq]
    have h_tend_abs : Filter.Tendsto
        (fun s => |F_seq hT σ hσ hEllip B s t x ω i - F_seq hT σ hσ hEllip B r₀ t x ω i|)
        Filter.atTop (nhds |l - F_seq hT σ hσ hEllip B r₀ t x ω i|) :=
      continuous_abs.continuousAt.tendsto.comp (hl.sub tendsto_const_nhds)
    refine le_of_tendsto h_tend_abs ?_
    filter_upwards [Filter.eventually_ge_atTop r₀] with s hs
    have h1 := seq_diff_bound_of_step (u := fun k => F_seq hT σ hσ hEllip B k t x ω i) hu hr₀ hs
    have h2 : (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ s := by positivity
    linarith
  rw [Metric.continuous_iff]
  intro t₀ ε hε
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt (show 0 < ε / 7 by positivity)
  let r := max R K
  have hr_bd : 2 * (1 / 2 : ℝ) ^ r < ε / 3 := by
    have h1 : (1 / 2 : ℝ) ^ r ≤ (1 / 2 : ℝ) ^ K :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_right R K)
    have h2 : (1 / 2 : ℝ) ^ K ≤ 1 / ((K : ℝ) + 1) := by
      rw [one_div_pow, one_div_le_one_div (by positivity) (by positivity)]
      have : K + 1 ≤ 2 ^ K := Nat.lt_pow_self (by norm_num)
      exact_mod_cast this
    linarith
  have hcont_r : Continuous (fun t : Set.Icc (0 : ℝ) T =>
      F_seq hT σ hσ hEllip B r t x ω) := by
    unfold F_seq
    exact continuous_const.add
      ((itoSum_continuous _ B ω (hB.continuous_paths ω)).comp continuous_subtype_val)
  rw [Metric.continuous_iff] at hcont_r
  obtain ⟨δ, hδ_pos, hδ⟩ := hcont_r t₀ (ε / 3) (by positivity)
  refine ⟨δ, hδ_pos, fun t ht => ?_⟩
  rw [dist_pi_lt_iff hε]
  intro i
  rw [Real.dist_eq]
  have h_mid : dist (F_seq hT σ hσ hEllip B r t x ω i)
      (F_seq hT σ hσ hEllip B r t₀ x ω i) < ε / 3 :=
    (dist_pi_lt_iff (by positivity)).1 (hδ t ht) i
  rw [Real.dist_eq] at h_mid
  have h_t := h_unif_bd r (le_max_left R K) t i
  have h_t0 := h_unif_bd r (le_max_left R K) t₀ i
  have htri := abs_sub_le
    (F_sol hT σ hσ hEllip B t x ω i)
    (F_seq hT σ hσ hEllip B r t x ω i)
    (F_sol hT σ hσ hEllip B t₀ x ω i)
  have htri2 := abs_sub_le
    (F_seq hT σ hσ hEllip B r t x ω i)
    (F_seq hT σ hσ hEllip B r t₀ x ω i)
    (F_sol hT σ hσ hEllip B t₀ x ω i)
  rw [abs_sub_comm (F_seq hT σ hσ hEllip B r t₀ x ω i)] at htri2
  linarith

lemma measurable_simple_eval_entry {T : ℝ} {d m : ℕ} (g : SimpleIntegrand T d m)
    (i : Fin d) (j : Fin m) :
    Measurable (fun u => g.eval u i j) := by
  simp_rw [simple_eval_entry_eq]
  refine Finset.measurable_sum _ fun idx _ => ?_
  exact Measurable.ite
    ((measurableSet_Ioi.preimage measurable_id).inter (measurableSet_Iic.preimage measurable_id))
    measurable_const measurable_const

lemma err_h_simple_le_t {T C : ℝ} (hT : 0 < T) {d m : ℕ}
    (σ : Set.Icc (0 : ℝ) T → (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (hσ : ∀ (i : Fin d) (j : Fin m),
      Measurable (fun p : Set.Icc (0 : ℝ) T × (Fin d → ℝ) => σ p.1 p.2 i j))
    (hEllip : ∀ (t : Set.Icc (0 : ℝ) T) (x y : Fin d → ℝ),
      (1 / C) * euclidSq y ≤ ∑ i : Fin d, y i * ((σ t x * (σ t x).transpose).mulVec y i) ∧
      ∑ i : Fin d, y i * ((σ t x * (σ t x).transpose).mulVec y i) ≤ C * euclidSq y)
    (t : Set.Icc (0 : ℝ) T) (x : Fin d → ℝ) (r : ℕ) :
    ∫ u in Set.Icc 0 t.1,
      frobSq ((h_simple hT σ hσ hEllip r x).eval u - sigmaExt hT σ u x) ∂volume ≤
      (1 / 16 : ℝ) ^ (r + 1) := by
  have h_int_r : IntegrableOn (fun u =>
      frobSq ((h_simple hT σ hσ hEllip r x).eval u - sigmaExt hT σ u x)) (Set.Icc 0 T) volume := by
    refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
    simp only [Matrix.sub_apply, h_simple, dyadicSimple_eval_eq]
    exact integrableOn_dyadicAvg_sigmaExt_Icc hT σ hσ hEllip x _ i j
  calc ∫ u in Set.Icc 0 t.1,
        frobSq ((h_simple hT σ hσ hEllip r x).eval u - sigmaExt hT σ u x) ∂volume
      ≤ ∫ u in Set.Icc 0 T,
          frobSq ((h_simple hT σ hσ hEllip r x).eval u - sigmaExt hT σ u x) ∂volume :=
        setIntegral_mono_set h_int_r (Filter.Eventually.of_forall fun _ => frobSq_nonneg _)
          (LE.le.eventuallyLE (Set.Icc_subset_Icc_right t.2.2))
    _ ≤ (1 / 16 : ℝ) ^ (r + 1) := err_h_simple_le hT σ hσ hEllip r x

lemma F_sol_itoSum_ae_tendsto {T C : ℝ} (hT : 0 < T) {d m : ℕ}
    (σ : Set.Icc (0 : ℝ) T → (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (hσ : ∀ (i : Fin d) (j : Fin m),
      Measurable (fun p : Set.Icc (0 : ℝ) T × (Fin d → ℝ) => σ p.1 p.2 i j))
    (hEllip : ∀ (t : Set.Icc (0 : ℝ) T) (x y : Fin d → ℝ),
      (1 / C) * euclidSq y ≤ ∑ i : Fin d, y i * ((σ t x * (σ t x).transpose).mulVec y i) ∧
      ∑ i : Fin d, y i * ((σ t x * (σ t x).transpose).mulVec y i) ≤ C * euclidSq y)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : ℝ → MeasurableSpace Ω) (hF : UsualConditions P ℱ)
    (B : ℝ → Ω → (Fin m → ℝ)) (hB : IsBrownianMotion P ℱ m B)
    (t : Set.Icc (0 : ℝ) T) (x : Fin d → ℝ) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun k => (h_simple hT σ hσ hEllip k x).itoSum B t.1 ω)
      Filter.atTop (nhds (F_sol hT σ hσ hEllip B t x ω - x)) := by
  filter_upwards [ae_uniform_cauchy_itoSum P ℱ hF hT σ hσ hEllip B hB x] with ω hω
  rcases hω with ⟨R, hR⟩
  rw [tendsto_pi_nhds]
  intro i
  have hu : ∀ k ≥ R, |F_seq hT σ hσ hEllip B (k + 1) t x ω i -
      F_seq hT σ hσ hEllip B k t x ω i| ≤ (1 / 2 : ℝ) ^ k := by
    intro k hk
    simpa only [F_seq, Pi.add_apply, add_sub_add_left_eq_sub] using hR k hk t i
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_step_bound (u := fun k => F_seq hT σ hσ hEllip B k t x ω i) hu)
  have h_fsol : F_sol hT σ hσ hEllip B t x ω i = l :=
    F_sol_eq_lim_of_tendsto hT σ hσ hEllip B hl
  simp only [Pi.sub_apply, h_fsol]
  have h_zr : (fun k => (h_simple hT σ hσ hEllip k x).itoSum B t.1 ω i) =
      fun k => F_seq hT σ hσ hEllip B k t x ω i - x i := by
    ext k; simp [F_seq]
  rw [h_zr]
  exact hl.sub tendsto_const_nhds

lemma h_simple_sub_eval_bound {T C : ℝ} (hT : 0 < T) {d m : ℕ}
    (σ : Set.Icc (0 : ℝ) T → (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (hσ : ∀ (i : Fin d) (j : Fin m),
      Measurable (fun p : Set.Icc (0 : ℝ) T × (Fin d → ℝ) => σ p.1 p.2 i j))
    (hEllip : ∀ (t : Set.Icc (0 : ℝ) T) (x y : Fin d → ℝ),
      (1 / C) * euclidSq y ≤ ∑ i : Fin d, y i * ((σ t x * (σ t x).transpose).mulVec y i) ∧
      ∑ i : Fin d, y i * ((σ t x * (σ t x).transpose).mulVec y i) ≤ C * euclidSq y)
    (t : Set.Icc (0 : ℝ) T) (x : Fin d → ℝ) (r s : ℕ) :
    ∫ u in Set.Icc 0 t.1,
      frobSq ((simpleSub (h_simple hT σ hσ hEllip r x) (h_simple hT σ hσ hEllip s x)).eval u) ∂volume ≤
      2 * (1 / 16 : ℝ) ^ (r + 1) + 2 * (1 / 16 : ℝ) ^ (s + 1) := by
  have h_frob_symm : ∀ A B : Matrix (Fin d) (Fin m) ℝ, frobSq (A - B) = frobSq (B - A) := by
    intro A B
    simp only [frobSq, Matrix.sub_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  let g_rs := simpleSub (h_simple hT σ hσ hEllip r x) (h_simple hT σ hσ hEllip s x)
  have h_int_r : IntegrableOn (fun u =>
      frobSq ((h_simple hT σ hσ hEllip r x).eval u - sigmaExt hT σ u x)) (Set.Icc 0 t.1) volume := by
    refine IntegrableOn.mono_set (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_)
      (Set.Icc_subset_Icc_right t.2.2)
    simp only [Matrix.sub_apply, h_simple, dyadicSimple_eval_eq]
    exact integrableOn_dyadicAvg_sigmaExt_Icc hT σ hσ hEllip x _ i j
  have h_int_s : IntegrableOn (fun u =>
      frobSq (sigmaExt hT σ u x - (h_simple hT σ hσ hEllip s x).eval u)) (Set.Icc 0 t.1) volume := by
    simp_rw [h_frob_symm (sigmaExt hT σ _ x)]
    refine IntegrableOn.mono_set (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_)
      (Set.Icc_subset_Icc_right t.2.2)
    simp only [Matrix.sub_apply, h_simple, dyadicSimple_eval_eq]
    exact integrableOn_dyadicAvg_sigmaExt_Icc hT σ hσ hEllip x _ i j
  have h_int_g_eval : IntegrableOn (fun u => frobSq (g_rs.eval u)) (Set.Icc 0 t.1) volume := by
    have h_meas : Measurable (fun u => frobSq (g_rs.eval u)) := by
      refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
      exact (measurable_simple_eval_entry g_rs i j).pow_const 2
    refine (IntegrableOn.mono_set ((h_int_r.const_mul 2).add (h_int_s.const_mul 2))
      le_rfl).mono' h_meas.aestronglyMeasurable.restrict ?_
    filter_upwards with u
    rw [Real.norm_eq_abs, abs_of_nonneg (frobSq_nonneg _), simpleSub_eval]
    exact frobSq_sub_le _ _ _
  calc ∫ u in Set.Icc 0 t.1, frobSq (g_rs.eval u) ∂volume
      ≤ ∫ u in Set.Icc 0 t.1,
          (2 * frobSq ((h_simple hT σ hσ hEllip r x).eval u - sigmaExt hT σ u x) +
           2 * frobSq (sigmaExt hT σ u x - (h_simple hT σ hσ hEllip s x).eval u)) ∂volume := by
        refine setIntegral_mono_on h_int_g_eval ((h_int_r.const_mul 2).add (h_int_s.const_mul 2))
          measurableSet_Icc fun u _ => ?_
        rw [simpleSub_eval]
        exact frobSq_sub_le _ _ _
    _ = 2 * ∫ u in Set.Icc 0 t.1,
          frobSq ((h_simple hT σ hσ hEllip r x).eval u - sigmaExt hT σ u x) ∂volume +
        2 * ∫ u in Set.Icc 0 t.1,
          frobSq ((h_simple hT σ hσ hEllip s x).eval u - sigmaExt hT σ u x) ∂volume := by
        rw [integral_add (h_int_r.const_mul 2) (h_int_s.const_mul 2),
          integral_const_mul, integral_const_mul]
        simp_rw [h_frob_symm (sigmaExt hT σ _ x)]
    _ ≤ 2 * (1 / 16 : ℝ) ^ (r + 1) + 2 * (1 / 16 : ℝ) ^ (s + 1) := by
        linarith [err_h_simple_le_t hT σ hσ hEllip t x r, err_h_simple_le_t hT σ hσ hEllip t x s]

set_option maxHeartbeats 400000 in
lemma F_sol_Z_r_diff {T C : ℝ} (hT : 0 < T) {d m : ℕ}
    (σ : Set.Icc (0 : ℝ) T → (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (hσ : ∀ (i : Fin d) (j : Fin m),
      Measurable (fun p : Set.Icc (0 : ℝ) T × (Fin d → ℝ) => σ p.1 p.2 i j))
    (hEllip : ∀ (t : Set.Icc (0 : ℝ) T) (x y : Fin d → ℝ),
      (1 / C) * euclidSq y ≤ ∑ i : Fin d, y i * ((σ t x * (σ t x).transpose).mulVec y i) ∧
      ∑ i : Fin d, y i * ((σ t x * (σ t x).transpose).mulVec y i) ≤ C * euclidSq y)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : ℝ → MeasurableSpace Ω) (hF : UsualConditions P ℱ)
    (B : ℝ → Ω → (Fin m → ℝ)) (hB : IsBrownianMotion P ℱ m B)
    (t : Set.Icc (0 : ℝ) T) (x : Fin d → ℝ) (r : ℕ) :
    Integrable (fun ω => euclidSq ((h_simple hT σ hσ hEllip r x).itoSum B t.1 ω -
      (F_sol hT σ hσ hEllip B t x ω - x))) P ∧
    ∫ ω, euclidSq ((h_simple hT σ hσ hEllip r x).itoSum B t.1 ω -
      (F_sol hT σ hσ hEllip B t x ω - x)) ∂P ≤ 2 * (1 / 16 : ℝ) ^ (r + 1) := by
  let Z : Ω → (Fin d → ℝ) := fun ω => F_sol hT σ hσ hEllip B t x ω - x
  let Z_r : ℕ → Ω → (Fin d → ℝ) := fun k ω => (h_simple hT σ hσ hEllip k x).itoSum B t.1 ω
  have hZ_meas : Measurable Z :=
    ((measurable_F_sol_adapted hT σ hσ hEllip P ℱ hF B hB t x).mono
      (hF.le t.1) le_rfl).sub measurable_const
  have h_pair : Measurable (fun ω : Ω => (t, x, ω)) :=
    measurable_const.prodMk (measurable_const.prodMk measurable_id)
  have hZr_meas : ∀ k, Measurable (Z_r k) := fun k =>
    (measurable_h_simple_itoSum hT σ hσ hEllip P ℱ hF B hB k).comp h_pair
  have hZ_ae_tend : ∀ᵐ ω ∂P, Filter.Tendsto (fun k => Z_r k ω) Filter.atTop (nhds (Z ω)) :=
    F_sol_itoSum_ae_tendsto hT σ hσ hEllip P ℱ hF B hB t x
  let φ : ℕ → Ω → ℝ≥0∞ := fun s ω => ENNReal.ofReal (euclidSq (Z_r r ω - Z_r s ω))
  have hφ_meas : ∀ s, Measurable (φ s) := by
    intro s
    refine ENNReal.measurable_ofReal.comp ?_
    refine Finset.measurable_sum _ fun i _ => ?_
    exact (((measurable_pi_apply i).comp (hZr_meas r)).sub
      ((measurable_pi_apply i).comp (hZr_meas s))).pow_const 2
  have h_ae_lim : ∀ᵐ ω ∂P,
      ENNReal.ofReal (euclidSq (Z_r r ω - Z ω)) = Filter.liminf (fun s => φ s ω) Filter.atTop := by
    filter_upwards [hZ_ae_tend] with ω hω
    have h_cont : Continuous (fun v : Fin d → ℝ => ENNReal.ofReal (euclidSq (Z_r r ω - v))) := by
      refine ENNReal.continuous_ofReal.comp ?_
      refine continuous_finsetSum _ fun i _ => ?_
      exact (continuous_const.sub (continuous_apply i)).pow 2
    exact (h_cont.continuousAt.tendsto.comp hω).liminf_eq.symm
  have h_step : ∀ s : ℕ, ∫⁻ ω, φ s ω ∂P ≤
      ENNReal.ofReal (2 * (1 / 16 : ℝ) ^ (r + 1) + 2 * (1 / 16 : ℝ) ^ (s + 1)) := by
    intro s
    let g_rs := simpleSub (h_simple hT σ hσ hEllip r x) (h_simple hT σ hσ hEllip s x)
    have h_eq_g : ∀ ω, Z_r r ω - Z_r s ω = g_rs.itoSum B t.1 ω := fun ω =>
      (simpleSub_itoSum _ _ B t.1 ω).symm
    have h_int_g := itoSum_integrable_sq P ℱ hF B hB g_rs t.2.1
    have h_iso_g := itoSum_isometry P ℱ hF B hB g_rs t.2.1
    simp_rw [φ, h_eq_g]
    rw [← ofReal_integral_eq_lintegral_ofReal h_int_g
      (Filter.Eventually.of_forall fun _ => euclidSq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [h_iso_g]
    exact h_simple_sub_eval_bound hT σ hσ hEllip t x r s
  have h_fatou : ∫⁻ ω, ENNReal.ofReal (euclidSq (Z_r r ω - Z ω)) ∂P ≤
      ENNReal.ofReal (2 * (1 / 16 : ℝ) ^ (r + 1)) := by
    calc ∫⁻ ω, ENNReal.ofReal (euclidSq (Z_r r ω - Z ω)) ∂P
        = ∫⁻ ω, Filter.liminf (fun s => φ s ω) Filter.atTop ∂P := lintegral_congr_ae h_ae_lim
      _ ≤ Filter.liminf (fun s => ∫⁻ ω, φ s ω ∂P) Filter.atTop := lintegral_liminf_le hφ_meas
      _ ≤ Filter.liminf (fun s =>
            ENNReal.ofReal (2 * (1 / 16 : ℝ) ^ (r + 1) + 2 * (1 / 16 : ℝ) ^ (s + 1))) Filter.atTop :=
          Filter.liminf_le_liminf (Filter.Eventually.of_forall h_step)
            (by isBoundedDefault) (by isBoundedDefault)
      _ = ENNReal.ofReal (2 * (1 / 16 : ℝ) ^ (r + 1)) := by
          have h_tend : Filter.Tendsto
              (fun s : ℕ => ENNReal.ofReal (2 * (1 / 16 : ℝ) ^ (r + 1) + 2 * (1 / 16 : ℝ) ^ (s + 1)))
              Filter.atTop (nhds (ENNReal.ofReal (2 * (1 / 16 : ℝ) ^ (r + 1)))) := by
            refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
            have h_geom : Filter.Tendsto (fun s : ℕ => (1 / 16 : ℝ) ^ (s + 1)) Filter.atTop (nhds 0) :=
              (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
                (Filter.tendsto_add_atTop_nat 1)
            simpa using tendsto_const_nhds.add (h_geom.const_mul 2)
          exact h_tend.liminf_eq
  have h_meas_diff : Measurable (fun ω => euclidSq (Z_r r ω - Z ω)) := by
    refine Finset.measurable_sum _ fun i _ => ?_
    exact (((measurable_pi_apply i).comp (hZr_meas r)).sub
      ((measurable_pi_apply i).comp hZ_meas)).pow_const 2
  have h_int_diff : Integrable (fun ω => euclidSq (Z_r r ω - Z ω)) P := by
    refine ⟨h_meas_diff.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have h_eq_enorm : ∀ ω, ‖euclidSq (Z_r r ω - Z ω)‖ₑ =
        ENNReal.ofReal (euclidSq (Z_r r ω - Z ω)) := fun ω => by
      rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (euclidSq_nonneg _)]
    simp_rw [h_eq_enorm]
    exact lt_of_le_of_lt h_fatou ENNReal.ofReal_lt_top
  refine ⟨h_int_diff, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun ω => euclidSq_nonneg _)
    h_meas_diff.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h_fatou

lemma F_sol_isItoIntegral {T C : ℝ} (hT : 0 < T) {d m : ℕ}
    (σ : Set.Icc (0 : ℝ) T → (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (hσ : ∀ (i : Fin d) (j : Fin m),
      Measurable (fun p : Set.Icc (0 : ℝ) T × (Fin d → ℝ) => σ p.1 p.2 i j))
    (hEllip : ∀ (t : Set.Icc (0 : ℝ) T) (x y : Fin d → ℝ),
      (1 / C) * euclidSq y ≤ ∑ i : Fin d, y i * ((σ t x * (σ t x).transpose).mulVec y i) ∧
      ∑ i : Fin d, y i * ((σ t x * (σ t x).transpose).mulVec y i) ≤ C * euclidSq y)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : ℝ → MeasurableSpace Ω) (hF : UsualConditions P ℱ)
    (B : ℝ → Ω → (Fin m → ℝ)) (hB : IsBrownianMotion P ℱ m B)
    (t : Set.Icc (0 : ℝ) T) (x : Fin d → ℝ) :
    IsItoIntegral T B P (fun s => if hs : s ∈ Set.Icc 0 T then σ ⟨s, hs⟩ x else 0)
      t.1 (fun ω => F_sol hT σ hσ hEllip B t x ω - x) := by
  let Z : Ω → (Fin d → ℝ) := fun ω => F_sol hT σ hσ hEllip B t x ω - x
  have hZ_meas : Measurable Z :=
    ((measurable_F_sol_adapted hT σ hσ hEllip P ℱ hF B hB t x).mono
      (hF.le t.1) le_rfl).sub measurable_const
  have h_frob_symm : ∀ A B : Matrix (Fin d) (Fin m) ℝ, frobSq (A - B) = frobSq (B - A) := by
    intro A B
    simp only [frobSq, Matrix.sub_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  constructor
  · have h0 := (F_sol_Z_r_diff hT σ hσ hEllip P ℱ hF B hB t x 0).1
    have hZ0 := itoSum_integrable_sq P ℱ hF B hB (h_simple hT σ hσ hEllip 0 x) t.2.1
    have h_meas_Zsq : Measurable (fun ω => euclidSq (Z ω)) :=
      Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp hZ_meas).pow_const 2
    refine ((hZ0.const_mul 2).add (h0.const_mul 2)).mono' h_meas_Zsq.aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (euclidSq_nonneg _)]
    have h_le := euclidSq_sub_le (Z ω) 0 ((h_simple hT σ hσ hEllip 0 x).itoSum B t.1 ω)
    have h_eq2 : euclidSq (Z ω - (h_simple hT σ hσ hEllip 0 x).itoSum B t.1 ω) =
        euclidSq ((h_simple hT σ hσ hEllip 0 x).itoSum B t.1 ω - Z ω) := by
      simp only [euclidSq, Pi.sub_apply]
      refine Finset.sum_congr rfl fun i _ => by ring
    simp only [sub_zero] at h_le
    rw [h_eq2, add_comm] at h_le
    simpa only [Z, Pi.add_apply] using h_le
  · intro g_n hg_n
    rw [Metric.tendsto_atTop] at hg_n ⊢
    intro ε hε
    obtain ⟨r, hr⟩ : ∃ r : ℕ, 8 * (1 / 16 : ℝ) ^ (r + 1) < ε / 2 := by
      have h_geom : Filter.Tendsto (fun r : ℕ => 8 * (1 / 16 : ℝ) ^ (r + 1))
          Filter.atTop (nhds 0) := by
        have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 16 : ℝ) < 1)).comp
          (Filter.tendsto_add_atTop_nat 1)
        simpa using this.const_mul 8
      rw [Metric.tendsto_atTop] at h_geom
      obtain ⟨r, hr⟩ := h_geom (ε / 2) (by positivity)
      have hrr := hr r le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hrr
      exact ⟨r, hrr⟩
    obtain ⟨N, hN⟩ := hg_n (ε / 8) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have hn_err := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg measurableSet_Icc
      fun _ _ => frobSq_nonneg _)] at hn_err
    let g_nr := simpleSub (g_n n) (h_simple hT σ hσ hEllip r x)
    have h_int_gnr := itoSum_integrable_sq P ℱ hF B hB g_nr t.2.1
    have h_iso_gnr := itoSum_isometry P ℱ hF B hB g_nr t.2.1
    have h_int_diff := (F_sol_Z_r_diff hT σ hσ hEllip P ℱ hF B hB t x r).1
    have h_bound_diff := (F_sol_Z_r_diff hT σ hσ hEllip P ℱ hF B hB t x r).2
    have h_eq_gnr : ∀ ω, (g_n n).itoSum B t.1 ω -
        (h_simple hT σ hσ hEllip r x).itoSum B t.1 ω = g_nr.itoSum B t.1 ω := fun ω =>
      (simpleSub_itoSum _ _ B t.1 ω).symm
    have h_int_gnr' : Integrable (fun ω => euclidSq ((g_n n).itoSum B t.1 ω -
        (h_simple hT σ hσ hEllip r x).itoSum B t.1 ω)) P := by
      simpa only [h_eq_gnr] using h_int_gnr
    have h_int_gn_Z : Integrable (fun ω => euclidSq ((g_n n).itoSum B t.1 ω - Z ω)) P := by
      have h_meas_gn : Measurable (fun ω => (g_n n).itoSum B t.1 ω) := by
        rw [measurable_pi_iff]
        intro i
        unfold SimpleIntegrand.itoSum
        simp_rw [list_map_sum_eq_fin_sum, Finset.sum_apply, Matrix.mulVec, dotProduct]
        refine Finset.measurable_sum _ fun idx _ => Finset.measurable_sum _ fun j _ => ?_
        have hv := (g_n n).valid _ (List.getElem_mem idx.isLt)
        refine (((measurable_pi_apply j).comp ((hB.adapted _
          (le_min t.2.1 (le_trans hv.1 hv.2.1))).mono (hF.le _) le_rfl)).sub
          ((measurable_pi_apply j).comp ((hB.adapted _ (le_min t.2.1 hv.1)).mono (hF.le _) le_rfl))).const_mul _
      have h_meas_sq : Measurable (fun ω => euclidSq ((g_n n).itoSum B t.1 ω - Z ω)) :=
        Finset.measurable_sum _ fun i _ =>
          (((measurable_pi_apply i).comp h_meas_gn).sub ((measurable_pi_apply i).comp hZ_meas)).pow_const 2
      refine ((h_int_gnr'.const_mul 2).add (h_int_diff.const_mul 2)).mono'
        h_meas_sq.aestronglyMeasurable ?_
      filter_upwards with ω
      rw [Real.norm_eq_abs, abs_of_nonneg (euclidSq_nonneg _)]
      exact euclidSq_sub_le _ _ _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => euclidSq_nonneg _)]
    have h_step1 : ∫ ω, euclidSq ((g_n n).itoSum B t.1 ω - Z ω) ∂P ≤
        2 * ∫ ω, euclidSq ((g_n n).itoSum B t.1 ω -
          (h_simple hT σ hσ hEllip r x).itoSum B t.1 ω) ∂P +
        2 * ∫ ω, euclidSq ((h_simple hT σ hσ hEllip r x).itoSum B t.1 ω - Z ω) ∂P := by
      calc ∫ ω, euclidSq ((g_n n).itoSum B t.1 ω - Z ω) ∂P
          ≤ ∫ ω, (2 * euclidSq ((g_n n).itoSum B t.1 ω -
                (h_simple hT σ hσ hEllip r x).itoSum B t.1 ω) +
              2 * euclidSq ((h_simple hT σ hσ hEllip r x).itoSum B t.1 ω - Z ω)) ∂P :=
            integral_mono h_int_gn_Z ((h_int_gnr'.const_mul 2).add (h_int_diff.const_mul 2))
              fun ω => euclidSq_sub_le _ _ _
        _ = 2 * ∫ ω, euclidSq ((g_n n).itoSum B t.1 ω -
                (h_simple hT σ hσ hEllip r x).itoSum B t.1 ω) ∂P +
            2 * ∫ ω, euclidSq ((h_simple hT σ hσ hEllip r x).itoSum B t.1 ω - Z ω) ∂P := by
            rw [integral_add (h_int_gnr'.const_mul 2) (h_int_diff.const_mul 2),
              integral_const_mul, integral_const_mul]
    have h_eval_step : ∫ ω, euclidSq ((g_n n).itoSum B t.1 ω -
          (h_simple hT σ hσ hEllip r x).itoSum B t.1 ω) ∂P ≤
        2 * ∫ s in Set.Icc 0 t.1, frobSq ((g_n n).eval s - sigmaExt hT σ s x) ∂volume +
        2 * (1 / 16 : ℝ) ^ (r + 1) := by
      have h_eq1 : ∫ ω, euclidSq ((g_n n).itoSum B t.1 ω -
            (h_simple hT σ hσ hEllip r x).itoSum B t.1 ω) ∂P =
          ∫ u in Set.Icc 0 t.1, frobSq (g_nr.eval u) ∂volume := by
        simp_rw [h_eq_gnr]
        exact h_iso_gnr
      rw [h_eq1]
      have h_int_r : IntegrableOn (fun u =>
          frobSq (sigmaExt hT σ u x - (h_simple hT σ hσ hEllip r x).eval u)) (Set.Icc 0 t.1) volume := by
        simp_rw [h_frob_symm (sigmaExt hT σ _ x)]
        refine IntegrableOn.mono_set (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_)
          (Set.Icc_subset_Icc_right t.2.2)
        simp only [Matrix.sub_apply, h_simple, dyadicSimple_eval_eq]
        exact integrableOn_dyadicAvg_sigmaExt_Icc hT σ hσ hEllip x _ i j
      have h_int_gn_eval : IntegrableOn (fun u =>
          frobSq ((g_n n).eval u - sigmaExt hT σ u x)) (Set.Icc 0 t.1) volume := by
        let M₁ := ∑ idx : Fin (g_n n).pieces.length, ∑ i : Fin d, ∑ j : Fin m,
          |(g_n n).pieces[idx].2.2 i j|
        let M := 2 * ((d : ℝ) * (m : ℝ) * M₁ ^ 2 + (d : ℝ) * (m : ℝ) * C)
        have h_bd : ∀ u ∈ Set.Icc 0 t.1, frobSq ((g_n n).eval u - sigmaExt hT σ u x) ≤ M := by
          intro u hu
          have h_eval_bd : ∀ i j, |(g_n n).eval u i j| ≤ M₁ := by
            intro i j
            rw [simple_eval_entry_eq]
            calc |∑ idx : Fin (g_n n).pieces.length,
                  if (g_n n).pieces[idx].1 < u ∧ u ≤ (g_n n).pieces[idx].2.1
                  then (g_n n).pieces[idx].2.2 i j else 0|
                ≤ ∑ idx : Fin (g_n n).pieces.length,
                    |if (g_n n).pieces[idx].1 < u ∧ u ≤ (g_n n).pieces[idx].2.1
                     then (g_n n).pieces[idx].2.2 i j else 0| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ idx : Fin (g_n n).pieces.length, |(g_n n).pieces[idx].2.2 i j| := by
                    refine Finset.sum_le_sum fun idx _ => ?_
                    split_ifs <;> simp
              _ ≤ M₁ := by
                    refine Finset.sum_le_sum fun idx _ => ?_
                    refine le_trans (Finset.single_le_sum
                      (fun (j' : Fin m) _ => abs_nonneg ((g_n n).pieces[idx].2.2 i j'))
                      (Finset.mem_univ j)) ?_
                    exact Finset.single_le_sum
                      (fun (i' : Fin d) _ => Finset.sum_nonneg
                        fun (j' : Fin m) _ => abs_nonneg ((g_n n).pieces[idx].2.2 i' j'))
                      (Finset.mem_univ i)
          calc frobSq ((g_n n).eval u - sigmaExt hT σ u x)
              ≤ 2 * frobSq ((g_n n).eval u - 0) + 2 * frobSq (0 - sigmaExt hT σ u x) :=
                frobSq_sub_le _ _ _
            _ ≤ M := by
                simp only [M, sub_zero, zero_sub, frobSq, Matrix.neg_apply, neg_sq]
                have h1 : ∑ i : Fin d, ∑ j : Fin m, ((g_n n).eval u i j) ^ 2 ≤
                    (d : ℝ) * (m : ℝ) * M₁ ^ 2 := by
                  calc ∑ i : Fin d, ∑ j : Fin m, ((g_n n).eval u i j) ^ 2
                      ≤ ∑ _i : Fin d, ∑ _j : Fin m, M₁ ^ 2 := by
                        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
                        rw [← sq_abs]
                        exact pow_le_pow_left₀ (abs_nonneg _) (h_eval_bd i j) 2
                    _ = (d : ℝ) * (m : ℝ) * M₁ ^ 2 := by simp; ring
                have h2 : ∑ i : Fin d, ∑ j : Fin m, (sigmaExt hT σ u x i j) ^ 2 ≤
                    (d : ℝ) * (m : ℝ) * C := by
                  calc ∑ i : Fin d, ∑ j : Fin m, (sigmaExt hT σ u x i j) ^ 2
                      ≤ ∑ _i : Fin d, ∑ _j : Fin m, C := by
                        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
                        rw [sigmaExt_eq, dif_pos (Set.Icc_subset_Icc_right t.2.2 hu)]
                        exact sigma_entry_sq_le σ hEllip
                          ⟨u, Set.Icc_subset_Icc_right t.2.2 hu⟩ x i j
                    _ = (d : ℝ) * (m : ℝ) * C := by simp; ring
                linarith
        have h_meas_fn : Measurable (fun u => frobSq ((g_n n).eval u - sigmaExt hT σ u x)) := by
          refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
          have h_pair : Measurable (fun u : ℝ => (u, x)) := measurable_id.prodMk measurable_const
          exact ((measurable_simple_eval_entry (g_n n) i j).sub
            ((measurable_sigmaExt hT σ hσ i j).comp h_pair)).pow_const 2
        refine (integrableOn_const (by simp) (by simp) :
            IntegrableOn (fun _ => M) (Set.Icc 0 t.1) volume).mono'
          h_meas_fn.aestronglyMeasurable.restrict ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
        rw [Real.norm_eq_abs, abs_of_nonneg (frobSq_nonneg _)]
        exact h_bd u hu
      have h_int_gnr_eval : IntegrableOn (fun u => frobSq (g_nr.eval u)) (Set.Icc 0 t.1) volume := by
        have h_meas_fn : Measurable (fun u => frobSq (g_nr.eval u)) := by
          refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
          exact (measurable_simple_eval_entry g_nr i j).pow_const 2
        refine (IntegrableOn.mono_set ((h_int_gn_eval.const_mul 2).add (h_int_r.const_mul 2))
          le_rfl).mono' h_meas_fn.aestronglyMeasurable.restrict ?_
        filter_upwards with u
        rw [Real.norm_eq_abs, abs_of_nonneg (frobSq_nonneg _), simpleSub_eval]
        exact frobSq_sub_le _ _ _
      calc ∫ u in Set.Icc 0 t.1, frobSq (g_nr.eval u) ∂volume
          ≤ ∫ u in Set.Icc 0 t.1,
              (2 * frobSq ((g_n n).eval u - sigmaExt hT σ u x) +
               2 * frobSq (sigmaExt hT σ u x - (h_simple hT σ hσ hEllip r x).eval u)) ∂volume := by
            refine setIntegral_mono_on h_int_gnr_eval ((h_int_gn_eval.const_mul 2).add (h_int_r.const_mul 2))
              measurableSet_Icc fun u _ => ?_
            rw [simpleSub_eval]
            exact frobSq_sub_le _ _ _
        _ = 2 * ∫ u in Set.Icc 0 t.1, frobSq ((g_n n).eval u - sigmaExt hT σ u x) ∂volume +
            2 * ∫ u in Set.Icc 0 t.1,
              frobSq ((h_simple hT σ hσ hEllip r x).eval u - sigmaExt hT σ u x) ∂volume := by
            rw [integral_add (h_int_gn_eval.const_mul 2) (h_int_r.const_mul 2),
              integral_const_mul, integral_const_mul]
            simp_rw [h_frob_symm (sigmaExt hT σ _ x)]
        _ ≤ 2 * ∫ u in Set.Icc 0 t.1, frobSq ((g_n n).eval u - sigmaExt hT σ u x) ∂volume +
            2 * (1 / 16 : ℝ) ^ (r + 1) := by
            linarith [err_h_simple_le_t hT σ hσ hEllip t x r]
    have h_ext_eq : (fun s => if hs : s ∈ Set.Icc 0 T then σ ⟨s, hs⟩ x else 0) =
        fun s => sigmaExt hT σ s x := by
      ext s i j; rw [sigmaExt_eq]
    rw [h_ext_eq] at hn_err
    linarith

end MainConstruction

end OMA.P_mo_471281

theorem OMA.solution : type_of% @OMA.S_mo_471281.main := by
  intro T hT d m σ hσ hEllipEx Ω _ P _ ℱ hF B hB
  rcases hEllipEx with ⟨C, _, hEllip⟩
  refine ⟨OMA.P_mo_471281.F_sol hT σ hσ hEllip B, ?_, ?_, ?_, ?_⟩
  · exact OMA.P_mo_471281.measurable_F_sol_joint hT σ hσ hEllip P ℱ hF B hB
  · exact fun t x => OMA.P_mo_471281.measurable_F_sol_adapted hT σ hσ hEllip P ℱ hF B hB t x
  · exact fun x => OMA.P_mo_471281.F_sol_ae_continuous hT σ hσ hEllip P ℱ hF B hB x
  · exact fun t x => OMA.P_mo_471281.F_sol_isItoIntegral hT σ hσ hEllip P ℱ hF B hB t x

