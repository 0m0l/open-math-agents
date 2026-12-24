import OMAStatements.S_mo_290467
-- Upstream: lefttosolve statements/mo-290467.lean (declaration OMA.S_mo_290467.main)
-- Credit: @TataSatyaPratheek
-- Products of exponentials are continuous in the times; `hit` at radius r is closure of the image of
-- a compact ball, so it yields an exact solution; the centres move by < 2·radius and converge.

namespace OMA.Mo290467
open OMA.S_mo_290467 Filter Topology
open scoped Matrix.Norms.Operator

variable {n m : ℕ}

lemma exp_cont : Continuous (fun A : Mat n => NormedSpace.exp A) :=
  continuous_iff_continuousAt.2 fun x => (NormedSpace.exp_analytic (𝕂 := ℂ) x).continuousAt

lemma product_cont (a b : Mat n) (w : Fin m → Bool) : Continuous (product a b w) := by
  show Continuous fun t : Times m =>
    ((List.finRange m).map fun i => NormedSpace.exp (t i • (if w i then a else b))).prod
  apply continuous_list_prod
  intro i _
  exact exp_cont.comp ((continuous_apply i).smul continuous_const)

lemma probe_dense (x : Times m) {δ : ℝ} (hδ : 0 < δ) : ∃ j, dist (probe m j) x < δ := by
  have : ∀ i, ∃ q : ℚ, |x i - q| < δ / 2 := fun i => exists_rat_near (x i) (by linarith)
  choose q hq using this
  refine ⟨Encodable.encode q, ?_⟩
  have hp : probe m (Encodable.encode q) = fun i => (q i : ℝ) := by
    funext i; simp [probe]
  rw [hp]
  refine lt_of_le_of_lt ((dist_pi_le_iff (by linarith)).2 fun i => ?_) (by linarith : δ / 2 < δ)
  rw [Real.dist_eq, abs_sub_comm]; exact (hq i).le

lemma hit_exact {F : Times m → Mat n} (hF : Continuous F) {G : Mat n} {c : Times m} {r : ℝ}
    (h : hit F G c r) : ∃ t, F t = G ∧ dist t c ≤ r := by
  choose j hj using h
  have hmem : ∀ k, probe m (j k) ∈ Metric.closedBall c r :=
    fun k => Metric.mem_closedBall.2 (hj k).1.le
  obtain ⟨t, ht, φ, hφ, hlim⟩ := (isCompact_closedBall c r).tendsto_subseq hmem
  refine ⟨t, ?_, Metric.mem_closedBall.1 ht⟩
  have h1 : Tendsto (fun k => F (probe m (j (φ k)))) atTop (𝓝 (F t)) := (hF.tendsto t).comp hlim
  have h2 : Tendsto (fun k => F (probe m (j (φ k)))) atTop (𝓝 G) := by
    refine tendsto_iff_dist_tendsto_zero.2 ?_
    refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [dist_comm]
    calc dist G (F (probe m (j (φ k)))) ≤ 1 / ((φ k : ℝ) + 1) := (hj (φ k)).2.le
      _ ≤ 1 / ((k : ℝ) + 1) := by
        have := hφ.id_le k
        gcongr
        exact_mod_cast this
  exact tendsto_nhds_unique h1 h2

lemma hit_of_exact {F : Times m → Mat n} (hF : Continuous F) {G : Mat n} {c t : Times m} {r : ℝ}
    (ht : F t = G) (hd : dist t c < r) : hit F G c r := by
  intro k
  obtain ⟨δ, hδ, hδF⟩ := Metric.continuous_iff.1 hF t (1 / (k + 1 : ℝ)) (by positivity)
  obtain ⟨j, hj⟩ := probe_dense t (lt_min hδ (sub_pos.2 hd))
  refine ⟨j, ?_, ?_⟩
  · have h1 := lt_of_lt_of_le hj (min_le_right _ _)
    linarith [dist_triangle (probe m j) t c]
  · rw [← ht, dist_comm]
    exact hδF _ (lt_of_lt_of_le hj (min_le_left _ _))

lemma radius_pos (R k : ℕ) : 0 < radius R k := by unfold radius; positivity

lemma radius_succ (R k : ℕ) : radius R (k + 1) = radius R k / 2 := by
  unfold radius; rw [pow_succ]; ring

lemma centres_succ (F : Times m → Mat n) (G : Mat n) (R k : ℕ) :
    centres F G R (k + 1) = probe m (sInf {j : ℕ | dist (centres F G R k) (probe m j) <
      2 * radius R k ∧ hit F G (probe m j) (radius R (k + 1))}) := rfl

lemma step_nonempty {F : Times m → Mat n} (hF : Continuous F) {G : Mat n} {c : Times m}
    {R k : ℕ} (h : hit F G c (radius R k)) :
    {j : ℕ | dist c (probe m j) < 2 * radius R k ∧
      hit F G (probe m j) (radius R (k + 1))}.Nonempty := by
  obtain ⟨t, ht, hd⟩ := hit_exact hF h
  have hr := radius_pos R (k + 1)
  have hrk := radius_pos R k
  have e := radius_succ R k
  obtain ⟨j, hj⟩ := probe_dense t (half_pos hr)
  refine ⟨j, ?_, hit_of_exact hF ht ?_⟩
  · have h1 : dist c t ≤ radius R k := by rw [dist_comm]; exact hd
    have h2 : dist t (probe m j) < radius R (k + 1) / 2 := by rw [dist_comm]; exact hj
    linarith [dist_triangle c t (probe m j)]
  · rw [dist_comm]; linarith

lemma conv {F : Times m → Mat n} (hF : Continuous F) {G : Mat n} {R : ℕ}
    (h : hit F G 0 (radius R 0)) :
    ∃ t, F t = G ∧ Tendsto (centres F G R) atTop (𝓝 t) ∧
      ∀ k, dist (centres F G R k) t ≤ 4 * radius R k := by
  have hk : ∀ k, hit F G (centres F G R k) (radius R k) := by
    intro k
    induction k with
    | zero => exact h
    | succ k ih => rw [centres_succ]; exact (Nat.sInf_mem (step_nonempty hF ih)).2
  have hd : ∀ k, dist (centres F G R k) (centres F G R (k + 1)) ≤
      4 * ((R : ℝ) + 1) / 2 / 2 ^ k := by
    intro k
    have := (Nat.sInf_mem (step_nonempty hF (hk k))).1
    rw [centres_succ]
    refine le_of_lt (lt_of_lt_of_le this (le_of_eq ?_))
    unfold radius; rw [one_div, inv_pow]; field_simp; ring
  obtain ⟨t, htl⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two hd)
  refine ⟨t, ?_, htl, fun k => ?_⟩
  · choose s hs using fun k => hit_exact hF (hk k)
    have h1 : Tendsto (fun k : ℕ => ((1 : ℝ) / 2) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hlim := (h1.const_mul ((R : ℝ) + 1)).add (h1.const_mul (4 * ((R : ℝ) + 1)))
    rw [mul_zero, mul_zero, add_zero] at hlim
    have hst : Tendsto s atTop (𝓝 t) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) hlim
      have a1 := (hs k).2
      have a2 := dist_le_of_le_geometric_two_of_tendsto hd htl k
      have e1 : radius R k = ((R : ℝ) + 1) * (1 / 2) ^ k := rfl
      have e2 : 4 * ((R : ℝ) + 1) / 2 ^ k = 4 * ((R : ℝ) + 1) * (1 / 2) ^ k := by
        rw [one_div, inv_pow]; ring
      linarith [dist_triangle (s k) (centres F G R k) t]
    have hclosed : IsClosed {x : Times m | F x = G} := isClosed_eq hF continuous_const
    exact hclosed.mem_of_tendsto hst (Eventually.of_forall fun k => (hs k).1)
  · have := dist_le_of_le_geometric_two_of_tendsto hd htl k
    refine this.trans (le_of_eq ?_)
    unfold radius; rw [one_div, inv_pow]; field_simp

lemma answer_all (a b G : Mat n) (W : Patterns) : answer a b G W := by
  have hc : ∀ l (w : Fin l → Bool), Continuous (product a b w) := fun l w => product_cont a b w
  have hlen : lengths a b G W = {l | ∃ w ∈ W l, ∃ t : Times l, product a b w t = G} := by
    ext l
    simp only [lengths, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨w, hw, R, h⟩
      obtain ⟨t, ht, -⟩ := hit_exact (hc l w) h
      exact ⟨w, hw, t, ht⟩
    · rintro ⟨w, hw, t, ht⟩
      refine ⟨w, hw, ⌈‖t‖⌉₊, hit_of_exact (hc l w) ht ?_⟩
      rw [dist_zero_right]
      unfold radius
      have := Nat.le_ceil ‖t‖
      simp only [pow_zero, mul_one]
      linarith
  unfold answer
  intro S
  refine ⟨hlen, ?_, ?_⟩
  · intro hne
    rw [hlen]
    exact ⟨Nat.sInf_mem hne, fun l hl => Nat.sInf_le hl⟩
  · intro l w _ R h
    exact conv (hc l w) h

end OMA.Mo290467

open OMA.S_mo_290467 in
theorem OMA.solution : type_of% @OMA.S_mo_290467.main := by
  intro n a b G _ _
  exact ⟨OMA.Mo290467.answer_all a b G paired, OMA.Mo290467.answer_all a b G _⟩
