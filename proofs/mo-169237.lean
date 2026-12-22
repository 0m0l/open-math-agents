import OMAStatements.S_mo_169237
import Mathlib

namespace W169

noncomputable def u : ℕ → ℝ := TopologicalSpace.denseSeq ℝ

noncomputable def w (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n / (1 + |u n|)

lemma w_pos (n : ℕ) : 0 < w n := by unfold w; positivity

lemma w_le (n : ℕ) : w n ≤ (1 / 2 : ℝ) ^ n := by
  unfold w
  exact div_le_self (by positivity) (by linarith [abs_nonneg (u n)])

lemma term_le (t : ℝ) (n : ℕ) : w n * |t - u n| ≤ (1 / 2 : ℝ) ^ n * (|t| + 1) := by
  unfold w
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have h1 : |t - u n| ≤ |t| + |u n| := abs_sub _ _
  have h2 : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
  have h3 : |t| + |u n| ≤ (|t| + 1) * (1 + |u n|) := by
    nlinarith [abs_nonneg t, abs_nonneg (u n)]
  calc (1 / 2 : ℝ) ^ n * |t - u n| ≤ (1 / 2) ^ n * (|t| + |u n|) :=
        mul_le_mul_of_nonneg_left h1 h2
    _ ≤ (1 / 2) ^ n * ((|t| + 1) * (1 + |u n|)) := mul_le_mul_of_nonneg_left h3 h2
    _ = _ := by ring

lemma summ_w : Summable w :=
  Summable.of_nonneg_of_le (fun n => (w_pos n).le) w_le summable_geometric_two

lemma tsum_w_le : ∑' n, w n ≤ 2 := by
  rw [← tsum_geometric_two]
  exact summ_w.tsum_le_tsum w_le summable_geometric_two

lemma summ (t : ℝ) : Summable (fun n => w n * |t - u n|) :=
  Summable.of_nonneg_of_le (fun n => mul_nonneg (w_pos n).le (abs_nonneg _)) (term_le t)
    (summable_geometric_two.mul_right _)

noncomputable def f (t : ℝ) : ℝ := ∑' n, w n * |t - u n|

lemma f_nonneg (t : ℝ) : 0 ≤ f t :=
  tsum_nonneg (fun n => mul_nonneg (w_pos n).le (abs_nonneg _))

lemma f_le (t : ℝ) (ht : |t| ≤ 1) : f t ≤ 4 := by
  have : f t ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ n * (|t| + 1) :=
    (summ t).tsum_le_tsum (term_le t) (summable_geometric_two.mul_right _)
  rw [tsum_mul_right, tsum_geometric_two] at this
  linarith

lemma f_sub_le (t s : ℝ) : f t - f s ≤ 2 * |t - s| := by
  have h : f t ≤ ∑' n, (w n * |s - u n| + w n * |t - s|) := by
    apply (summ t).tsum_le_tsum _ ((summ s).add (summ_w.mul_right _))
    intro n
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (w_pos n).le
    calc |t - u n| = |(s - u n) + (t - s)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  rw [(summ s).tsum_add (summ_w.mul_right _), tsum_mul_right] at h
  have := tsum_w_le
  have h2 : (∑' n, w n) * |t - s| ≤ 2 * |t - s| := mul_le_mul_of_nonneg_right this (abs_nonneg _)
  unfold f at *
  linarith

lemma f_abs_sub_le (t s : ℝ) : |f t - f s| ≤ 2 * |t - s| := by
  rw [abs_le]
  constructor
  · have := f_sub_le s t
    rw [abs_sub_comm] at this
    linarith
  · exact f_sub_le t s

lemma f_cont : Continuous f := by
  apply LipschitzWith.continuous (K := 2)
  apply LipschitzWith.of_dist_le_mul
  intro t s
  rw [Real.dist_eq, Real.dist_eq]
  exact_mod_cast f_abs_sub_le t s

lemma f_convex (x y a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    f (a * x + b * y) ≤ a * f x + b * f y := by
  have h : f (a * x + b * y) ≤ ∑' n, (a * (w n * |x - u n|) + b * (w n * |y - u n|)) := by
    apply (summ _).tsum_le_tsum _ (((summ x).mul_left a).add ((summ y).mul_left b))
    intro n
    have hw := (w_pos n).le
    have : |a * x + b * y - u n| ≤ a * |x - u n| + b * |y - u n| := by
      calc |a * x + b * y - u n| = |a * (x - u n) + b * (y - u n)| := by
            congr 1; linear_combination (u n) * hab
        _ ≤ |a * (x - u n)| + |b * (y - u n)| := abs_add_le _ _
        _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    calc w n * |a * x + b * y - u n| ≤ w n * (a * |x - u n| + b * |y - u n|) :=
          mul_le_mul_of_nonneg_left this hw
      _ = _ := by ring
  rw [((summ x).mul_left a).tsum_add ((summ y).mul_left b), (summ x).tsum_mul_left,
    (summ y).tsum_mul_left] at h
  exact h

lemma f_corner (m : ℕ) (h : ℝ) (hh : 0 < h) :
    2 * w m * h ≤ f (u m + h) + f (u m - h) - 2 * f (u m) := by
  set c := u m
  have s1 := summ (c + h)
  have s2 := summ (c - h)
  have s3 := (summ c).mul_left 2
  have e : f (c + h) + f (c - h) - 2 * f c =
      ∑' n, (w n * |c + h - u n| + w n * |c - h - u n| - 2 * (w n * |c - u n|)) := by
    rw [(s1.add s2).tsum_sub s3, s1.tsum_add s2, (summ c).tsum_mul_left]
    rfl
  rw [e]
  have hs : Summable (fun n => w n * |c + h - u n| + w n * |c - h - u n| - 2 * (w n * |c - u n|)) :=
    (s1.add s2).sub s3
  have key := hs.le_tsum m (fun j _ => by
    have hw := (w_pos j).le
    have : 2 * |c - u j| ≤ |c + h - u j| + |c - h - u j| := by
      calc 2 * |c - u j| = |(c + h - u j) + (c - h - u j)| := by
            rw [← abs_two, ← abs_mul]; congr 1; ring
        _ ≤ _ := abs_add_le _ _
    nlinarith)
  refine le_trans (le_of_eq ?_) key
  have e1 : c + h - u m = h := by simp [c]
  have e2 : c - h - u m = -h := by simp [c]
  have e3 : c - u m = 0 := by simp [c]
  rw [e1, e2, e3, abs_neg, abs_of_pos hh, abs_zero]
  ring

end W169
namespace W169

def U : Set (Fin 2 → ℝ) := {p | f (p 0) < p 1 ∧ p 1 < 10 ∧ -1 < p 0 ∧ p 0 < 1}

noncomputable def P (t : ℝ) : Fin 2 → ℝ := ![t, f t]

lemma U_open : IsOpen U := by
  have c0 : Continuous (fun p : Fin 2 → ℝ => p 0) := continuous_apply 0
  have c1 : Continuous (fun p : Fin 2 → ℝ => p 1) := continuous_apply 1
  exact (isOpen_lt (f_cont.comp c0) c1).inter ((isOpen_lt c1 continuous_const).inter
    ((isOpen_lt continuous_const c0).inter (isOpen_lt c0 continuous_const)))

lemma U_bdd : Bornology.IsBounded U := by
  refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨10, fun p hp => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hp
  have h0 := f_nonneg (p 0)
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
  intro j
  fin_cases j
  · simp only [Fin.zero_eta, Real.norm_eq_abs, abs_le]; constructor <;> linarith
  · simp only [Fin.mk_one, Real.norm_eq_abs, abs_le]; constructor <;> linarith

lemma cvx_lt (a b x y X Y : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : x < X) (hy : y < Y) : a * x + b * y < a * X + b * Y := by
  rcases ha.eq_or_lt with h | h
  · subst h
    have : b = 1 := by linarith
    subst this; linarith
  · have := mul_lt_mul_of_pos_left hx h
    have := mul_le_mul_of_nonneg_left hy.le hb
    linarith

lemma U_convex : Convex ℝ U := by
  intro p hp q hq a b ha hb hab
  obtain ⟨p1, p2, p3, p4⟩ := hp
  obtain ⟨q1, q2, q3, q4⟩ := hq
  simp only [U, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hc := f_convex (p 0) (q 0) a b ha hb hab
  have k1 := cvx_lt a b _ _ _ _ ha hb hab p1 q1
  have k2 := cvx_lt a b _ _ _ _ ha hb hab p2 q2
  have k3 := cvx_lt a b _ _ _ _ ha hb hab p3 q3
  have k4 := cvx_lt a b _ _ _ _ ha hb hab p4 q4
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · have : a * 10 + b * 10 = 10 := by linear_combination 10 * hab
    linarith
  · have : a * (-1) + b * (-1) = -1 := by linear_combination (-1) * hab
    linarith
  · have : a * 1 + b * 1 = 1 := by linear_combination hab
    linarith

lemma P_cont : Continuous P := by
  unfold P
  refine continuous_pi fun j => ?_
  fin_cases j <;> simp <;> first | exact continuous_id | exact f_cont

lemma P_frontier (t : ℝ) (ht : t ∈ Set.Ioo (-1 : ℝ) 1) : P t ∈ frontier U := by
  rw [U_open.frontier_eq]
  have hf4 : f t ≤ 4 := f_le t (abs_le.2 ⟨ht.1.le, ht.2.le⟩)
  constructor
  · rw [Metric.mem_closure_iff]
    intro ε hε
    have hm : 0 < min (ε / 2) 1 := lt_min (by linarith) one_pos
    refine ⟨![t, f t + min (ε / 2) 1], ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · simp; linarith
    · simp; linarith [min_le_right (ε / 2) 1]
    · simpa using ht.1
    · simpa using ht.2
    · rw [dist_pi_lt_iff hε]
      intro j
      fin_cases j
      · simp [P]; exact hε
      · simp [P]
        rw [abs_of_pos hm]
        linarith [min_le_left (ε / 2) 1]
  · intro h
    have := h.1
    simp [P] at this

lemma P_sub_norm (t c : ℝ) : ‖P t - P c‖ ≤ 2 * |t - c| := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  fin_cases j
  · simp [P]; linarith [abs_nonneg (t - c)]
  · simp [P]; exact f_abs_sub_le t c

noncomputable def e0 : Fin 2 → ℝ := ![1, 0]
noncomputable def e1 : Fin 2 → ℝ := ![0, 1]

lemma L_P (L : (Fin 2 → ℝ) →L[ℝ] ℝ) (t c : ℝ) :
    L (P t - P c) = (t - c) * L e0 + (f t - f c) * L e1 := by
  have : P t - P c = (t - c) • e0 + (f t - f c) • e1 := by
    ext j; fin_cases j <;> simp [P, e0, e1]
  rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

lemma L_zero (L : (Fin 2 → ℝ) →L[ℝ] ℝ) (h0 : L e0 = 0) (h1 : L e1 = 0) : L = 0 := by
  ext z
  have : z = z 0 • e0 + z 1 • e1 := by
    ext j; fin_cases j <;> simp [e0, e1]
  rw [this, map_add, map_smul, map_smul, h0, h1]
  simp

end W169
theorem OMA.solution : type_of% @OMA.S_mo_169237.main := by
  intro H
  obtain ⟨M, hM, hcov⟩ := H 2 W169.U W169.U_open W169.U_bdd W169.U_convex
  set A : ℕ → Set ℝ := fun i => W169.P ⁻¹' M i with hA
  set F : Option ℕ → Set ℝ := fun j => match j with
    | none => (Set.Ioo (-1 : ℝ) 1)ᶜ
    | some i => closure (A i) with hF
  have hFc : ∀ j, IsClosed (F j) := by
    intro j
    cases j with
    | none => exact isOpen_Ioo.isClosed_compl
    | some i => exact isClosed_closure
  have hFU : ⋃ j, F j = Set.univ := by
    apply Set.eq_univ_of_forall
    intro t
    by_cases ht : t ∈ Set.Ioo (-1 : ℝ) 1
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcov (W169.P_frontier t ht))
      exact Set.mem_iUnion.2 ⟨some i, subset_closure hi⟩
    · exact Set.mem_iUnion.2 ⟨none, ht⟩
  have hd := dense_iUnion_interior_of_closed hFc hFU
  obtain ⟨t0, ht0I, ht0U⟩ := hd.inter_open_nonempty (Set.Ioo (-1 : ℝ) 1) isOpen_Ioo
    ⟨0, by norm_num, by norm_num⟩
  obtain ⟨j, hj⟩ := Set.mem_iUnion.1 ht0U
  cases j with
  | none =>
    exact (interior_subset hj : t0 ∈ (Set.Ioo (-1 : ℝ) 1)ᶜ) ht0I
  | some i =>
  have hj' : t0 ∈ interior (closure (A i)) := hj
  set O1 := Set.Ioo (-1 : ℝ) 1 ∩ interior (closure (A i)) with hO1
  have hO1o : IsOpen O1 := isOpen_Ioo.inter isOpen_interior
  obtain ⟨a, haO1, haA⟩ : (O1 ∩ A i).Nonempty :=
    (mem_closure_iff.1 (interior_subset hj')) O1 hO1o ⟨ht0I, hj'⟩
  obtain ⟨V, g, hV, haV, hg, -, hiff⟩ := hM i (W169.P a) haA
  set O2 := O1 ∩ W169.P ⁻¹' V with hO2
  have hO2o : IsOpen O2 := hO1o.inter (hV.preimage W169.P_cont)
  have hO2 : ∀ t ∈ O2, W169.P t ∈ M i := by
    intro t ht
    rw [hiff _ ht.2]
    by_contra hne
    have hgc : ContinuousAt g (W169.P t) :=
      (hg.continuousOn).continuousAt (hV.mem_nhds ht.2)
    have hφ : ContinuousAt (fun s => g (W169.P s)) t :=
      hgc.comp W169.P_cont.continuousAt
    obtain ⟨N, hN, hNo, htN⟩ := eventually_nhds_iff.1 (hφ.eventually_ne hne)
    obtain ⟨s, ⟨hsN, hsO2⟩, hsA⟩ :=
      (mem_closure_iff.1 (interior_subset ht.1.2)) (N ∩ O2) (hNo.inter hO2o) ⟨htN, ht⟩
    exact hN s hsN ((hiff _ hsO2.2).1 hsA)
  obtain ⟨m, hm⟩ := (TopologicalSpace.denseRange_denseSeq (α := ℝ)).exists_mem_open hO2o ⟨a, haO1, haV⟩
  set c := W169.u m with hc
  have hcO2 : c ∈ O2 := hm
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO2o c hcO2
  obtain ⟨V', g', hV', hcV', hg', hfd, hiff'⟩ := hM i (W169.P c) (hO2 c hcO2)
  have hdiff : DifferentiableAt ℝ g' (W169.P c) :=
    (hg'.differentiableOn (by norm_num)).differentiableAt (hV'.mem_nhds hcV')
  set L := fderiv ℝ g' (W169.P c) with hLdef
  have hL : HasFDerivAt g' L (W169.P c) := hdiff.hasFDerivAt
  have hL0 : L ≠ 0 := hfd _ hcV'
  have hgc0 : g' (W169.P c) = 0 := (hiff' _ hcV').1 (hO2 c hcO2)
  set l1 := L W169.e0
  set l2 := L W169.e1
  have hκ : 0 < W169.w m := W169.w_pos m
  -- the estimate
  have est : ∀ η : ℝ, 0 < η → ∃ δ > 0, ∀ t, dist t c < δ →
      |(t - c) * l1 + (W169.f t - W169.f c) * l2| ≤ 2 * η * |t - c| := by
    intro η hη
    have e1 := (W169.P_cont.tendsto c).eventually (hL.isLittleO.def hη)
    have e2 : ∀ᶠ t in nhds c, W169.P t ∈ V' :=
      W169.P_cont.continuousAt.preimage_mem_nhds (hV'.mem_nhds hcV')
    have e3 : ∀ᶠ t in nhds c, t ∈ Metric.ball c ε := Metric.ball_mem_nhds c hε
    obtain ⟨δ, hδ, hδall⟩ := Metric.eventually_nhds_iff.1 (e1.and (e2.and e3))
    refine ⟨δ, hδ, fun t ht => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hδall ht
    have hgt : g' (W169.P t) = 0 := (hiff' _ h2).1 (hO2 t (hball h3))
    rw [hgt, hgc0, sub_zero, zero_sub, norm_neg, W169.L_P, Real.norm_eq_abs] at h1
    calc _ ≤ η * ‖W169.P t - W169.P c‖ := h1
      _ ≤ η * (2 * |t - c|) := mul_le_mul_of_nonneg_left (W169.P_sub_norm t c) hη.le
      _ = _ := by ring
  have hcorner := W169.f_corner m
  by_cases hl2 : l2 = 0
  · have hl1 : l1 ≠ 0 := by
      intro hl1
      exact hL0 (W169.L_zero L hl1 hl2)
    have hη : 0 < |l1| / 4 := by positivity
    obtain ⟨δ, hδ, hest⟩ := est _ hη
    have hh : 0 < δ / 2 := by linarith
    have := hest (c + δ / 2) (by rw [Real.dist_eq]; simp; rw [abs_of_pos hh]; linarith)
    rw [hl2] at this
    simp only [add_sub_cancel_left, mul_zero, add_zero, abs_mul, abs_of_pos hh] at this
    have h1 : 0 < |l1| := abs_pos.2 hl1
    nlinarith
  · have hη : 0 < |l2| * W169.w m / 4 := by
      have := abs_pos.2 hl2
      positivity
    obtain ⟨δ, hδ, hest⟩ := est _ hη
    have hh : 0 < δ / 2 := by linarith
    have r1 := hest (c + δ / 2) (by rw [Real.dist_eq]; simp; rw [abs_of_pos hh]; linarith)
    have r2 := hest (c - δ / 2) (by rw [Real.dist_eq]; simp; rw [abs_of_pos hh]; linarith)
    have hcor := hcorner (δ / 2) hh
    simp only [add_sub_cancel_left] at r1
    have e2 : c - δ / 2 - c = -(δ / 2) := by ring
    rw [e2, abs_neg] at r2
    rw [abs_of_pos hh] at r1 r2
    set X := W169.f (c + δ / 2) - W169.f c
    set Y := W169.f (c - δ / 2) - W169.f c
    have hsum : |(X + Y) * l2| ≤ 2 * (|l2| * W169.w m / 4) * (δ / 2) * 2 := by
      calc |(X + Y) * l2| = |(δ / 2 * l1 + X * l2) + (-(δ / 2) * l1 + Y * l2)| := by ring_nf
        _ ≤ |δ / 2 * l1 + X * l2| + |-(δ / 2) * l1 + Y * l2| := abs_add_le _ _
        _ ≤ _ := by linarith
    have hXY : 2 * W169.w m * (δ / 2) ≤ X + Y := by
      simp only [X, Y]; linarith
    rw [abs_mul, abs_of_nonneg (by nlinarith)] at hsum
    have h1 : 0 < |l2| := abs_pos.2 hl2
    nlinarith [mul_pos h1 hκ, mul_pos (mul_pos h1 hκ) hh]
