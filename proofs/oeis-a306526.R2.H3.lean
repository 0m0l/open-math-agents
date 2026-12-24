import OMAReductions.R_oeis_a306526_R2

open Finset Filter
open scoped Topology

theorem OMA.solution : OMA.R_oeis_a306526_R2.H3 := by
  classical
  intro f P E uniform bracket sparse
  let count (Q : ℕ → Prop) (n : ℕ) := ((Icc 2 n).filter Q).card
  let strip (x y : ℝ) (b : ℕ) := x ≤ f b ∧ f b < y
  have equi (x y : ℝ) (hx : 0 ≤ x) (h : x < y) (hy : y ≤ 1) :
      Tendsto (fun n => (count (strip x y) n : ℝ)/n) atTop (𝓝 (y-x)) := by
    have eq (n : ℕ) : count (strip x y) n =
        ((Icc 2 n).filter (fun b => x ≤ f b ∧ f b < y)).card := by
      unfold count strip
      congr 1
      exact filter_congr_decidable _ _ _
    simp_rw [eq]
    exact uniform _ _ hx h hy
  rw [Metric.tendsto_nhds]
  intro ε pos
  let δ := min (ε/8) (1/16)
  have dp : 0 < δ := lt_min (by positivity) (by norm_num)
  have d1 : δ ≤ ε/8 := min_le_left _ _
  have d2 : δ ≤ 1/16 := min_le_right _ _
  let A := strip (1/2+δ) (3/4-δ)
  let B := strip (1/2-δ) (3/4+δ)
  obtain ⟨K,bk⟩ := eventually_atTop.1 (bracket δ dp (by linarith))
  have small : Tendsto (fun n : ℕ => (K:ℝ)/n) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have hA := equi (1/2+δ) (3/4-δ) (by linarith) (by linarith) (by linarith)
  have hB := equi (1/2-δ) (3/4+δ) (by linarith) (by linarith) (by linarith)
  have ep : 0 < ε/5 := by positivity
  filter_upwards [Metric.tendsto_nhds.mp hA _ ep,Metric.tendsto_nhds.mp hB _ ep,
    Metric.tendsto_nhds.mp sparse _ ep,Metric.tendsto_nhds.mp small _ ep] with n a b e k
  letI : DecidablePred A := Classical.decPred _
  letI : DecidablePred B := Classical.decPred _
  have subA : (@Finset.filter ℕ A (Classical.decPred A) (Icc 2 n)) ⊆
      ((Icc 2 n).filter P ∪ (Icc 2 n).filter E) ∪ range K := by
    intro i hi
    obtain ⟨h,q⟩ := mem_filter.mp hi
    by_cases ki : K ≤ i
    · apply mem_union_left
      rcases (bk i ki).1 q with r|r
      · exact mem_union_left _ (mem_filter.mpr ⟨h,r⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨h,r⟩)
    · exact mem_union_right _ (mem_range.mpr (by omega))
  have subB : (Icc 2 n).filter P ⊆ (@Finset.filter ℕ B (Classical.decPred B) (Icc 2 n)) ∪ range K := by
    intro i hi
    obtain ⟨h,q⟩ := mem_filter.mp hi
    by_cases ki : K ≤ i
    · exact mem_union_left _ (mem_filter.mpr ⟨h,(bk i ki).2 q⟩)
    · exact mem_union_right _ (mem_range.mpr (by omega))
  have la : count A n ≤ count P n + count E n + K := by
    have q := (card_le_card subA).trans (card_union_le _ _)
    rw [card_range] at q
    exact q.trans (Nat.add_le_add_right (card_union_le _ _) K)
  have lb : count P n ≤ count B n + K := by
    have q := (card_le_card subB).trans (card_union_le _ _)
    rw [card_range] at q
    exact q
  have low : (count A n:ℝ)/n ≤ (count P n:ℝ)/n + (count E n:ℝ)/n + (K:ℝ)/n := by
    rw [← add_div,← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast la) (by positivity)
  have high : (count P n:ℝ)/n ≤ (count B n:ℝ)/n + (K:ℝ)/n := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast lb) (by positivity)
  change dist ((count P n : ℝ)/n) (1/4) < ε
  change dist ((count E n : ℝ)/n) 0 < ε/5 at e
  change dist ((count A n : ℝ)/n) _ < ε/5 at a
  change dist ((count B n : ℝ)/n) _ < ε/5 at b
  rw [Real.dist_eq,abs_lt] at a b k e ⊢
  constructor <;> linarith
