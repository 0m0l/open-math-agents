import OMAStatements.S_mo_47918
import Mathlib

-- Exact registered target. The related MathOverflow answers discuss heuristics;
-- the proof here establishes the global minimizer and its finite-grid bound.

namespace OMA.S_mo_47918

open scoped BigOperators
noncomputable section

private lemma coordinate_bound (a c : Plane) (B : ℝ) (h : dist c a ≤ B) (i : Fin 2) :
    |c i - a i| ≤ B := by
  have hsq := EuclideanSpace.dist_sq_eq c a
  rw [Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs] at hsq
  have h₀ : 0 ≤ dist c a := dist_nonneg
  have h₁ : 0 ≤ B := h₀.trans h
  have h₂ : dist c a ^ 2 ≤ B ^ 2 := (sq_le_sq₀ h₀ h₁).mpr h
  apply abs_le_of_sq_le_sq _ h₁
  fin_cases i
  · change (c 0 - a 0) ^ 2 ≤ B ^ 2
    nlinarith [sq_nonneg (c 1 - a 1)]
  · change (c 1 - a 1) ^ 2 ≤ B ^ 2
    nlinarith [sq_nonneg (c 0 - a 0)]

private lemma exists_near_mesh (a c : Plane) (B : ℝ) (h : dist c a ≤ B) (n : ℕ) (hn : 0 < n) :
    ∃ j ∈ meshIndices B n, dist (meshPoint a n j) c ≤ 2 / (n : ℝ) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let j : Fin 2 → ℤ := fun i => ⌊(c i - a i) * n⌋
  have bounds (i : Fin 2) :
      ⌊-B * (n : ℝ)⌋ ≤ j i ∧ j i ≤ ⌊B * (n : ℝ)⌋ := by
    obtain ⟨hL, hU⟩ := abs_le.mp (coordinate_bound a c B h i)
    exact ⟨Int.floor_mono (mul_le_mul_of_nonneg_right hL hn'.le),
      Int.floor_mono (mul_le_mul_of_nonneg_right hU hn'.le)⟩
  have rounding (i : Fin 2) : |a i + (j i : ℝ) / n - c i| ≤ 1 / (n : ℝ) := by
    have lo := Int.floor_le ((c i - a i) * (n : ℝ))
    have hi := Int.lt_floor_add_one ((c i - a i) * (n : ℝ))
    change (j i : ℝ) ≤ _ at lo
    change _ < (j i : ℝ) + 1 at hi
    have up : (j i : ℝ) / n ≤ c i - a i := (div_le_iff₀ hn').mpr lo
    have dn : c i - a i - 1 / (n : ℝ) ≤ (j i : ℝ) / n := by
      apply (le_div_iff₀ hn').mpr
      rw [sub_mul, div_mul_cancel₀ _ hn'.ne']
      linarith
    apply abs_le.mpr
    constructor <;> have hpos : 0 ≤ 1 / (n : ℝ) := by positivity
    · linarith
    · linarith
  refine ⟨(j 0, j 1), ?_, ?_⟩
  · simpa [meshIndices, Finset.mem_product, Finset.mem_Icc] using
      And.intro (bounds 0) (bounds 1)
  · have hsq := EuclideanSpace.dist_sq_eq (meshPoint a n (j 0, j 1)) c
    rw [Fin.sum_univ_two, Real.dist_eq, Real.dist_eq] at hsq
    change dist (meshPoint a n (j 0, j 1)) c ^ 2 =
      |a 0 + (j 0 : ℝ) / n - c 0| ^ 2 + |a 1 + (j 1 : ℝ) / n - c 1| ^ 2 at hsq
    have h0 := mul_self_le_mul_self (abs_nonneg _) (rounding 0)
    have h1 := mul_self_le_mul_self (abs_nonneg _) (rounding 1)
    have he : 0 ≤ 2 / (n : ℝ) := by positivity
    apply (sq_le_sq₀ dist_nonneg he).mp
    rw [hsq, show (2 / (n : ℝ)) ^ 2 = 4 * (1 / (n : ℝ)) ^ 2 by ring]
    nlinarith [sq_nonneg (1 / (n : ℝ))]

private lemma term_bound (a c t q : Plane) (B r δ : ℝ)
    (hc : dist c a ≤ B) (ht : dist t c ≤ δ) (hδ : 0 ≤ δ) (hδ2 : δ ≤ 2) (hr : 0 ≤ r) :
    (dist t q - r)^2 ≤ (dist c q - r)^2 + δ * (2 * (B + 1 + dist a q + r)) := by
  have hcq : dist c q ≤ B + dist a q := (dist_triangle c a q).trans (by linarith)
  have htq : dist t q ≤ δ + B + dist a q := by
    linarith [dist_triangle t c q]
  have hsub : |dist t q - dist c q| ≤ δ := by
    apply abs_le.mpr
    have one := dist_triangle t c q
    have two := dist_triangle c t q
    rw [dist_comm c t] at two
    constructor <;> linarith
  have hsum : |(dist t q - r) + (dist c q - r)| ≤ 2 * (B + 1 + dist a q + r) := by
    have hC := dist_nonneg (x := c) (y := q)
    have hT := dist_nonneg (x := t) (y := q)
    have hB : 0 ≤ B := dist_nonneg.trans hc
    have hA := dist_nonneg (x := a) (y := q)
    apply abs_le.mpr
    constructor <;> linarith
  calc
    (dist t q - r)^2 = (dist c q - r)^2 +
        (dist t q - dist c q) * ((dist t q - r) + (dist c q - r)) := by ring
    _ ≤ (dist c q - r)^2 + δ * (2 * (B + 1 + dist a q + r)) := by
      apply add_le_add_right
      exact (le_abs_self _).trans (by
        rw [abs_mul]
        exact mul_le_mul hsub hsum (abs_nonneg _) hδ)

private theorem checked_registered_target : type_of% @_root_.OMA.S_mo_47918.main := by
  intro m p k r hr
  let a := p k
  let B := r + Real.sqrt (loss p r a)
  let A := 4 * ∑ i, (B + 1 + dist a (p i) + r)
  change (∃ c : Plane, dist c a ≤ B ∧ ∀ x : Plane, loss p r c ≤ loss p r x) ∧
    ∀ n : ℕ, 0 < n → ∃ j ∈ meshIndices B n,
      (∀ l ∈ meshIndices B n, loss p r (meshPoint a n j) ≤ loss p r (meshPoint a n l)) ∧
      ∀ x : Plane, loss p r (meshPoint a n j) ≤ loss p r x + A / n
  have hLoss : 0 ≤ loss p r a := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB : 0 ≤ B := add_nonneg hr.le (Real.sqrt_nonneg _)
  have ha : a ∈ Metric.closedBall a B := Metric.mem_closedBall_self hB
  have hcont : Continuous (loss p r) := by
    unfold loss
    exact continuous_finsetSum _ (fun i _ => ((continuous_id.dist continuous_const).sub continuous_const).pow 2)
  obtain ⟨c, hc, hmin⟩ := (isCompact_closedBall a B).exists_isMinOn ⟨a, ha⟩ hcont.continuousOn
  have hGlobal (x : Plane) : loss p r c ≤ loss p r x := by
    by_cases hx : x ∈ Metric.closedBall a B
    · exact hmin hx
    · have hdist : B < dist x a := lt_of_not_ge (fun h => hx (Metric.mem_closedBall.mpr h))
      have hq : (dist x a - r)^2 ≤ loss p r x :=
        Finset.single_le_sum (f := fun i => (dist x (p i) - r)^2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
      have hs := Real.sq_sqrt hLoss
      have hs0 := Real.sqrt_nonneg (loss p r a)
      have ht : Real.sqrt (loss p r a) ≤ dist x a - r := by linarith [show B = r + Real.sqrt (loss p r a) by rfl]
      have hprod := mul_self_le_mul_self hs0 ht
      exact (hmin ha).trans (by nlinarith)
  refine ⟨⟨c, Metric.mem_closedBall.mp hc, hGlobal⟩, ?_⟩
  intro n hn
  obtain ⟨q, hq, hnear⟩ := exists_near_mesh a c B (Metric.mem_closedBall.mp hc) n hn
  obtain ⟨j, hj, hbest⟩ := Finset.exists_min_image (meshIndices B n)
    (fun j => loss p r (meshPoint a n j)) ⟨q, hq⟩
  refine ⟨j, hj, hbest, fun x => (hbest q hq).trans ?_⟩
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hδ : (0 : ℝ) ≤ 2 / n := by positivity
  have hδ2 : (2 : ℝ) / n ≤ 2 := (div_le_iff₀ hn0).mpr (by linarith)
  have hSum := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    term_bound a c (meshPoint a n q) (p i) B r (2 / n) (Metric.mem_closedBall.mp hc) hnear hδ hδ2 hr.le)
  calc
    loss p r (meshPoint a n q) ≤
        ∑ i, ((dist c (p i) - r)^2 + (2 / (n : ℝ)) * (2 * (B + 1 + dist a (p i) + r))) := hSum
    _ = loss p r c + A / n := by
      simp only [loss, Finset.sum_add_distrib, ← Finset.mul_sum, A]
      ring
    _ ≤ loss p r x + A / n := add_le_add_left (hGlobal x) _

end
end OMA.S_mo_47918

theorem OMA.solution : type_of% @OMA.S_mo_47918.main :=
  OMA.S_mo_47918.checked_registered_target
