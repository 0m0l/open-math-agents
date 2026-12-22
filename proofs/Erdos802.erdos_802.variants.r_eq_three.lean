import FormalConjectures.ErdosProblems.«802»

/-!
Erdős Problem 802, case r = 3 (Ajtai–Komlós–Szemerédi bound for triangle-free graphs).

Shearer-style induction, as in the incumbent proof credited to @senamakel: the potential
f(d) = log(d+8)/(20(d+8)) with derivative f', Shearer's differential inequality, removal of a
vertex v together with its neighbourhood, the choice of v by averaging plus Cauchy-Schwarz
(`sq_sum_le_card_mul_sum_sq`), the double-counting identity `sum_S`, the edge-count bound
`e2_remove`, the final constant 1/180 and the comparison log t / t ≤ 9 log(t+8)/(t+8) are all
reused from the incumbent.

New here: the tangent-line (convexity) inequality for f is proved purely algebraically from
log x ≤ x - 1 and log ≥ 2 on [8, ∞) (two nlinarith certificates), replacing the mean value
theorem and monotonicity of the derivative; `e2` is defined as a degree sum and `e2_remove` is
proved by a pointwise per-vertex inequality; the averaging step is inlined into a strong
induction on finsets, and the vertex count uses a ≤ bound instead of an exact partition.
-/

open Real

namespace E802

lemma l2 {y : ℝ} (hy : 8 ≤ y) : 2 ≤ log y := by
  have := Real.log_two_gt_d9
  have : log 8 ≤ log y := Real.log_le_log (by norm_num) hy
  rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow] at this
  push_cast at this
  linarith

noncomputable def f (d : ℝ) : ℝ := log (d + 8) / (d + 8) / 20
noncomputable def f' (d : ℝ) : ℝ := (1 - log (d + 8)) / (d + 8) ^ 2 / 20

lemma f_tangent {d x : ℝ} (hd : 0 ≤ d) (hx : 0 ≤ x) : f d + f' d * (x - d) ≤ f x := by
  have hL := l2 (y := d + 8) (by linarith)
  have hM := l2 (y := x + 8) (by linarith)
  have hu : d + 8 ≠ 0 := by linarith
  have hw : 0 < x + 8 := by linarith
  have h1 := Real.log_le_sub_one_of_pos (show 0 < (d + 8) / (x + 8) by positivity)
  rw [Real.log_div hu hw.ne', div_sub_one hw.ne', le_div_iff₀ hw] at h1
  have h1' : 0 ≤ (log (x + 8) - log (d + 8)) * (x + 8) - (x - d) := by linarith
  have key : 0 ≤ log (x + 8) * (d + 8) ^ 2 - log (d + 8) * (d + 8) * (x + 8) +
      (log (d + 8) - 1) * (x - d) * (x + 8) := by
    rcases le_total d x with h | h
    · nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hL) (sq_nonneg (x - d))) hw.le,
        mul_nonneg (sq_nonneg (d + 8)) h1', pow_nonneg (sub_nonneg.2 h) 3]
    · nlinarith [mul_nonneg (sub_nonneg.2 hM) (sq_nonneg (x - d)),
        mul_nonneg h1' (by linarith : (0 : ℝ) ≤ 2 * d - x + 8)]
  rw [← sub_nonneg]
  exact (div_nonneg key (by positivity : (0 : ℝ) ≤ 20 * (d + 8) ^ 2 * (x + 8))).trans_eq (by unfold f f'; field_simp; ring)

lemma fs {d : ℝ} (hd : 0 ≤ d) : 0 ≤ f d ∧ f' d ≤ 0 := by
  have := l2 (y := d + 8) (by linarith)
  exact ⟨div_nonneg (div_nonneg (by linarith) (by linarith)) (by norm_num),
    div_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)) (by norm_num)⟩

lemma f_ode {d : ℝ} (hd : 0 ≤ d) : 0 ≤ 1 - (d + 1) * f d + f' d * (d - d ^ 2) := by
  have hLy := Real.log_le_sub_one_of_pos (show 0 < d + 8 by linarith)
  have key : 0 ≤ 20 * (d + 8) ^ 2 - (log (d + 8) * (10 * d + 8) + d ^ 2 - d) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hLy) (by linarith : (0 : ℝ) ≤ 10 * d + 8)]
  exact (div_nonneg key (by positivity : (0 : ℝ) ≤ 20 * (d + 8) ^ 2)).trans_eq (by unfold f f'; field_simp; ring)

open Finset

section Graph

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def deg (W : Finset V) (x : V) : ℕ := #(W.filter (G.Adj x))

def e2 (W : Finset V) : ℕ := ∑ x ∈ W, deg G W x

lemma sum_S (W : Finset V) :
    ∑ v ∈ W, ∑ w ∈ W.filter (G.Adj v), (deg G W w : ℝ) = ∑ w ∈ W, (deg G W w : ℝ) ^ 2 := by
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, sq]
  congr 1
  unfold deg
  congr 2
  ext v; simp [G.adj_comm]

lemma sw (A B : Finset V) : ∑ x ∈ A, deg G B x = ∑ x ∈ B, deg G A x := by
  simp only [deg, card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by simp [G.adj_comm]

lemma e2_remove (hG : G.CliqueFree 3) (W : Finset V) (v : V) :
    e2 G (W.filter (fun x => x ≠ v ∧ ¬ G.Adj v x)) +
      2 * ∑ w ∈ W.filter (G.Adj v), deg G W w ≤ e2 G W := by
  rw [two_mul]
  nth_rw 2 [sw]
  rw [e2, e2, sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  by_cases h : G.Adj v x
  · have : deg G (W.filter (G.Adj v)) x = 0 := card_eq_zero.2 (filter_eq_empty_iff.2 fun y hy hxy =>
      hG {v, x, y} (SimpleGraph.is3Clique_triple_iff.2 ⟨h, (mem_filter.1 hy).2, hxy⟩))
    simp [h, this]
  rw [if_neg h, zero_add]
  split_ifs
  · exact (card_union_of_disjoint (disjoint_filter_filter (disjoint_filter.2 fun y _ h1 => h1.2))).symm.trans_le
      (card_le_card (union_subset (filter_subset_filter _ (filter_subset _ _)) (filter_subset_filter _ (filter_subset _ _))))
  · rw [zero_add]
    exact card_le_card (filter_subset_filter _ (filter_subset _ _))

lemma ind (hG : G.CliqueFree 3) (W : Finset V) :
    ∃ I ⊆ W, G.IsIndepSet (I : Set V) ∧ (#W : ℝ) * f ((e2 G W : ℝ) / #W) ≤ #I := by
  induction W using Finset.strongInduction with
  | H W ih =>
  rcases W.eq_empty_or_nonempty with hW | hW
  · exact ⟨∅, empty_subset _, by simp, by simp [hW]⟩
  have hn : (0 : ℝ) < #W := by exact_mod_cast hW.card_pos
  set d : ℝ := (e2 G W : ℝ) / #W with hd
  have hd0 : 0 ≤ d := by positivity
  have he : (e2 G W : ℝ) = #W * d := by rw [hd]; field_simp
  have hsumdeg : ∑ x ∈ W, (deg G W x : ℝ) = #W * d := by rw [← he, e2]; push_cast; rfl
  obtain ⟨hf, hf'⟩ := fs hd0
  obtain ⟨v, hvW, hgood⟩ : ∃ v ∈ W, 0 ≤ 1 - ((deg G W v : ℝ) + 1) * f d +
      f' d * (((deg G W v : ℝ) + 1) * d - 2 * ∑ w ∈ W.filter (G.Adj v), (deg G W w : ℝ)) := by
    by_contra hcon
    push Not at hcon
    have hsum := sum_lt_sum_of_nonempty hW hcon
    have hCS : (∑ x ∈ W, (deg G W x : ℝ)) ^ 2 ≤ #W * ∑ x ∈ W, (deg G W x : ℝ) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    rw [hsumdeg] at hCS
    simp only [sum_const_zero, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, sum_const,
      nsmul_eq_mul, mul_one, hsumdeg, sum_S] at hsum
    have := le_of_mul_le_mul_left (by nlinarith : (#W : ℝ) * (#W * d ^ 2) ≤ #W * ∑ x ∈ W, (deg G W x : ℝ) ^ 2) hn
    nlinarith [mul_nonneg hn.le (f_ode hd0), mul_nonneg_of_nonpos_of_nonpos hf' (sub_nonpos.2 this)]
  set W' := W.filter (fun x => x ≠ v ∧ ¬ G.Adj v x)
  set N := W.filter (G.Adj v)
  have hsub : W ⊆ insert v (W' ∪ N) := fun x hx => by
    simp only [mem_insert, mem_union, mem_filter, hx, true_and, W', N]; tauto
  have hcard : (#W : ℝ) ≤ #W' + #N + 1 := by
    exact_mod_cast (card_le_card hsub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) 1))
  obtain ⟨I', hI'W', hI'ind, hI'⟩ := ih W' (filter_ssubset.2 ⟨v, hvW, by simp⟩)
  refine ⟨insert v I', insert_subset hvW (hI'W'.trans (filter_subset _ _)), ?_, ?_⟩
  · rw [coe_insert]
    exact hI'ind.insert fun u hu _ => ⟨(mem_filter.1 (hI'W' hu)).2.2, fun h => (mem_filter.1 (hI'W' hu)).2.2 h.symm⟩
  rw [card_insert_of_notMem fun h => (mem_filter.1 (hI'W' h)).2.1 rfl]
  push_cast
  have hrem : (e2 G W' : ℝ) + 2 * ∑ w ∈ N, (deg G W w : ℝ) ≤ e2 G W := by
    exact_mod_cast e2_remove G hG W v
  have he' : (#W' : ℝ) * (e2 G W' / #W') ≤ e2 G W' := by
    rcases eq_or_ne (#W' : ℝ) 0 with h | h
    · rw [h, zero_mul]; positivity
    · rw [← mul_div_assoc, mul_div_cancel_left₀ _ h]
  have htan := mul_le_mul_of_nonneg_left (f_tangent (x := e2 G W' / #W') hd0 (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
    (Nat.cast_nonneg #W')
  rw [show deg G W v = #N from rfl] at hgood
  nlinarith [mul_le_mul_of_nonneg_right hcard hf,
    mul_nonpos_of_nonpos_of_nonneg hf' (by nlinarith : 0 ≤ ((#W' : ℝ) + #N + 1) * d - 2 * ∑ w ∈ N, (deg G W w : ℝ) - #W' * (e2 G W' / #W'))]

end Graph

open scoped Classical in
theorem main : ∃ c > (0 : ℝ), ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
    G.CliqueFree 3 →
      c * (log G.averageDegree / G.averageDegree) * n ≤ G.indepNum := by
  refine ⟨1 / 180, by norm_num, fun n G hG => ?_⟩
  obtain ⟨I, -, hI, hIc⟩ := ind G hG (univ : Finset (Fin n))
  have hα : (#I : ℝ) ≤ G.indepNum := by exact_mod_cast hI.card_le_indepNum
  set t : ℝ := ((G.averageDegree : ℚ) : ℝ) with ht
  have hdeg : ∀ x, deg G univ x = G.degree x := by
    intro x
    unfold deg
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  have hdt : (e2 G (univ : Finset (Fin n)) : ℝ) / #(univ : Finset (Fin n)) = t := by
    simp [e2, hdeg, ht, SimpleGraph.averageDegree]
  have ht0 : 0 ≤ t := by rw [← hdt]; positivity
  rw [hdt, card_univ, Fintype.card_fin] at hIc
  have key : log t / t / 180 ≤ f t := by
    have hlog := l2 (y := t + 8) (by linarith)
    rcases le_total t 1 with h1 | h1
    · exact (div_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos ht0 h1) ht0) (by norm_num)).trans
        (fs ht0).1
    · have := Real.log_le_log (by linarith) (by linarith : t ≤ t + 8)
      unfold f
      rw [div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.2 this) (by linarith : (0 : ℝ) ≤ t + 8),
        mul_nonneg (by linarith : (0 : ℝ) ≤ log (t + 8)) (sub_nonneg.2 h1)]
  nlinarith [mul_le_mul_of_nonneg_right key (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

end E802

theorem OMA.solution : type_of% @Erdos802.erdos_802.variants.r_eq_three :=
  E802.main
