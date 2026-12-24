import OMAReductions.R_wp_opaque_forest_problem_on_finding_opaque_sets_for_various_planar_shapes_R2
import Mathlib

open OMA.S_wp_opaque_forest_problem_on_finding_opaque_sets_for_various_planar_shapes
open scoped ENNReal

namespace OMA.H1Proof

private def t0 : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
private def t1 : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩

private lemma inner_plane (x y : Plane) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma norm_sq_plane (x : Plane) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  have h := real_inner_self_eq_norm_sq x; rw [inner_plane] at h; linarith

private lemma exists_frame (p q : Plane) :
    ∃ e₁ e₂ : Plane, ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ inner ℝ e₁ e₂ = 0 ∧ q - p = dist p q • e₁ ∧
      (∀ v : Plane, v = inner ℝ v e₁ • e₁ + inner ℝ v e₂ • e₂) ∧
      (∀ v : Plane, ‖v‖ ^ 2 = inner ℝ v e₁ ^ 2 + inner ℝ v e₂ ^ 2) := by
  have mk : ∀ e₁ : Plane, ‖e₁‖ = 1 →
      ∃ e₂ : Plane, ‖e₂‖ = 1 ∧ inner ℝ e₁ e₂ = 0 ∧
        (∀ v : Plane, v = inner ℝ v e₁ • e₁ + inner ℝ v e₂ • e₂) ∧
        (∀ v : Plane, ‖v‖ ^ 2 = inner ℝ v e₁ ^ 2 + inner ℝ v e₂ ^ 2) := fun e₁ he₁ => by
    have hsq : e₁ 0 ^ 2 + e₁ 1 ^ 2 = 1 := by have := norm_sq_plane e₁; rw [he₁] at this; linarith
    let e₂ : Plane := WithLp.toLp 2 ![-e₁ 1, e₁ 0]
    have h0 : e₂ 0 = -e₁ 1 := rfl; have h1 : e₂ 1 = e₁ 0 := rfl
    refine ⟨e₂, by nlinarith [norm_nonneg e₂, show ‖e₂‖ ^ 2 = 1 by rw [norm_sq_plane, h0, h1]; nlinarith],
      by rw [inner_plane, h0, h1]; ring, fun v => ?_, fun v => by rw [norm_sq_plane, inner_plane, inner_plane, h0, h1]; nlinarith⟩
    ext i; fin_cases i
    · simp [inner_plane, h0, h1]; linear_combination -(v 0) * hsq
    · simp [inner_plane, h0, h1]; linear_combination -(v 1) * hsq
  by_cases h : p = q
  · subst h; let e₁ : Plane := WithLp.toLp 2 ![1, 0]
    have he₁ : ‖e₁‖ = 1 := by nlinarith [norm_nonneg e₁, show ‖e₁‖ ^ 2 = 1 by rw [norm_sq_plane]; norm_num [e₁]]
    obtain ⟨e₂, h2, h12, hd, hn⟩ := mk e₁ he₁; exact ⟨e₁, e₂, he₁, h2, h12, by simp, hd, hn⟩
  · have hd : 0 < dist p q := dist_pos.mpr h
    let e₁ : Plane := (dist p q)⁻¹ • (q - p)
    have he₁ : ‖e₁‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd), ← dist_eq_norm, dist_comm q p, inv_mul_cancel₀ hd.ne']
    obtain ⟨e₂, h2, h12, hdec, hn⟩ := mk e₁ he₁
    exact ⟨e₁, e₂, he₁, h2, h12, by simp [e₁, smul_smul, mul_inv_cancel₀ hd.ne'], hdec, hn⟩

private lemma ellipse_box {α β d V : ℝ}
    (h : Real.sqrt (α ^ 2 + β ^ 2) + Real.sqrt ((d - α) ^ 2 + β ^ 2) ≤ V) :
    -(V - d) / 2 ≤ α ∧ α ≤ d + (V - d) / 2 ∧ |β| ≤ Real.sqrt (V ^ 2 - d ^ 2) / 2 := by
  set r1 := Real.sqrt (α ^ 2 + β ^ 2); set r2 := Real.sqrt ((d - α) ^ 2 + β ^ 2)
  have hr1 : 0 ≤ r1 := Real.sqrt_nonneg _; have hr2 : 0 ≤ r2 := Real.sqrt_nonneg _
  have ha1 : |α| ≤ r1 := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  have ha2 : |d - α| ≤ r2 := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  have hr1sq : r1 ^ 2 = α ^ 2 + β ^ 2 := Real.sq_sqrt (by positivity)
  have hr2sq : r2 ^ 2 = (d - α) ^ 2 + β ^ 2 := Real.sq_sqrt (by positivity)
  have hcs_sq : (α * (d - α) + β ^ 2) ^ 2 ≤ (r1 * r2) ^ 2 := by
    have : (r1 * r2) ^ 2 = (α ^ 2 + β ^ 2) * ((d - α) ^ 2 + β ^ 2) := by rw [mul_pow, hr1sq, hr2sq]
    nlinarith [sq_nonneg (β * (2 * α - d))]
  have hcs : α * (d - α) + β ^ 2 ≤ r1 * r2 := le_of_sq_le_sq hcs_sq (mul_nonneg hr1 hr2)
  have h4b : (2 * |β|) ^ 2 ≤ V ^ 2 - d ^ 2 := by
    nlinarith [hr1sq, hr2sq, hcs, sq_abs β, show (r1 + r2) ^ 2 ≤ V ^ 2 by nlinarith]
  have ha2' := le_abs_self (α - d); rw [abs_sub_comm] at ha2'
  exact ⟨by linarith [neg_le_abs α, le_abs_self (d - α)],
    by linarith [le_abs_self α], by linarith [Real.le_sqrt_of_sq_le h4b]⟩

private lemma mem_segment_h {p e₁ e₂ z : Plane} {xL xR : ℝ} (hx : xL < xR)
    (hdec : z - p = inner ℝ (z - p) e₁ • e₁ + inner ℝ (z - p) e₂ • e₂)
    (hα : inner ℝ (z - p) e₁ ∈ Set.Icc xL xR) (hβ : inner ℝ (z - p) e₂ = 0) :
    z ∈ segment ℝ (p + xL • e₁) (p + xR • e₁) := by
  set α := inner ℝ (z - p) e₁; set θ := (α - xL) / (xR - xL)
  rw [segment_eq_image]
  refine ⟨θ, ⟨div_nonneg (by linarith [hα.1]) (by linarith), (div_le_one (by linarith)).mpr (by linarith [hα.2])⟩, ?_⟩
  have hc : (1 - θ) * xL + θ * xR = α := by dsimp [θ]; field_simp [show xR - xL ≠ 0 by linarith]; ring
  dsimp only
  rw [show (1 - θ) • (p + xL • e₁) + θ • (p + xR • e₁) = ((1 - θ) + θ) • p + ((1 - θ) * xL + θ * xR) • e₁ by module,
    sub_add_cancel, one_smul, hc]
  have := eq_add_of_sub_eq' hdec; rw [this, hβ, zero_smul, add_zero]

private lemma mem_segment_v {p e₁ e₂ z : Plane} {x0 w : ℝ} (hw : 0 < w)
    (hdec : z - p = inner ℝ (z - p) e₁ • e₁ + inner ℝ (z - p) e₂ • e₂)
    (hα : inner ℝ (z - p) e₁ = x0) (hβ : inner ℝ (z - p) e₂ ∈ Set.Icc (-w) w) :
    z ∈ segment ℝ (p + x0 • e₁ - w • e₂) (p + x0 • e₁ + w • e₂) := by
  set β := inner ℝ (z - p) e₂; set θ := (β + w) / (2 * w)
  rw [segment_eq_image]
  refine ⟨θ, ⟨div_nonneg (by linarith [hβ.1]) (by linarith), (div_le_one (by linarith)).mpr (by linarith [hβ.2])⟩, ?_⟩
  have hc : -(1 - θ) * w + θ * w = β := by dsimp [θ]; field_simp [show 2 * w ≠ 0 by linarith]; ring
  dsimp only
  rw [show (1 - θ) • (p + x0 • e₁ - w • e₂) + θ • (p + x0 • e₁ + w • e₂) =
    ((1 - θ) + θ) • (p + x0 • e₁) + (-(1 - θ) * w + θ * w) • e₂ by module, sub_add_cancel, one_smul, hc]
  have := eq_add_of_sub_eq' hdec; rw [this, hα, add_assoc]

private lemma line_hits_hfence {p e₁ e₂ x v : Plane} {xL xR w t₀ : ℝ}
    (hx : xL < xR) (hw : 0 < w) (hv : v ≠ 0)
    (hdec : ∀ u : Plane, u = inner ℝ u e₁ • e₁ + inner ℝ u e₂ • e₂)
    (hα₀ : inner ℝ (x + t₀ • v - p) e₁ ∈ Set.Ioo xL xR)
    (hβ₀ : inner ℝ (x + t₀ • v - p) e₂ ∈ Set.Ioo (-w) w) :
    ∃ t : ℝ,
      x + t • v ∈ segment ℝ (p + xL • e₁) (p + xR • e₁) ∨
      x + t • v ∈ segment ℝ (p + xL • e₁ - w • e₂) (p + xL • e₁ + w • e₂) ∨
      x + t • v ∈ segment ℝ (p + xR • e₁ - w • e₂) (p + xR • e₁ + w • e₂) := by
  set α₀ := inner ℝ (x + t₀ • v - p) e₁; set β₀ := inner ℝ (x + t₀ • v - p) e₂
  set v₁ := inner ℝ v e₁; set v₂ := inner ℝ v e₂
  have hcoord : ∀ s : ℝ, inner ℝ (x + (t₀ + s) • v - p) e₁ = α₀ + s * v₁ ∧
      inner ℝ (x + (t₀ + s) • v - p) e₂ = β₀ + s * v₂ := fun s => by
    rw [show x + (t₀ + s) • v - p = (x + t₀ • v - p) + s • v by simp [add_smul]; abel,
      inner_add_left, inner_smul_left, inner_add_left, inner_smul_left]; simp [α₀, β₀, v₁, v₂]
  by_cases hv₁ : v₁ = 0
  · have hv₂ : v₂ ≠ 0 := fun h0 => hv <| by
      have hdv := hdec v; change v = v₁ • e₁ + v₂ • e₂ at hdv
      rw [hv₁, h0, zero_smul, zero_smul, add_zero] at hdv; exact hdv
    have hc := hcoord (-β₀ / v₂)
    exact ⟨t₀ + (-β₀ / v₂), Or.inl <| mem_segment_h hx (hdec _)
      (by rw [hc.1, hv₁, mul_zero, add_zero]; exact ⟨hα₀.1.le, hα₀.2.le⟩)
      (by rw [hc.2, div_mul_cancel₀ _ hv₂, add_neg_cancel])⟩
  · set sL := (xL - α₀) / v₁; set sR := (xR - α₀) / v₁
    set βL := β₀ + sL * v₂; set βR := β₀ + sR * v₂
    by_cases hL : βL ∈ Set.Icc (-w) w
    · have hc := hcoord sL
      exact ⟨t₀ + sL, Or.inr <| Or.inl <|
        mem_segment_v hw (hdec _) (by rw [hc.1]; simp [sL, div_mul_cancel₀ _ hv₁]) (by rw [hc.2]; exact hL)⟩
    · by_cases hR : βR ∈ Set.Icc (-w) w
      · have hc := hcoord sR
        exact ⟨t₀ + sR, Or.inr <| Or.inr <|
          mem_segment_v hw (hdec _) (by rw [hc.1]; simp [sR, div_mul_cancel₀ _ hv₁]) (by rw [hc.2]; exact hR)⟩
      · have hv₂ : v₂ ≠ 0 := fun h0 => hL <| by
          have : βL = β₀ := by simp [βL, h0]
          rw [this]; exact ⟨hβ₀.1.le, hβ₀.2.le⟩
        have hc := hcoord (-β₀ / v₂)
        refine ⟨t₀ + (-β₀ / v₂), Or.inl <| mem_segment_h hx (hdec _) ?_
          (by rw [hc.2, div_mul_cancel₀ _ hv₂, add_neg_cancel])⟩
        rw [hc.1]; set k := v₂ / v₁; have hk : k ≠ 0 := div_ne_zero hv₂ hv₁
        have hβL_eq : βL = β₀ + k * (xL - α₀) := by simp only [βL, sL, k]; ring
        have hβR_eq : βR = β₀ + k * (xR - α₀) := by simp only [βR, sR, k]; ring
        have hdiffL : α₀ + -β₀ / v₂ * v₁ - xL = -βL / k := by simp only [hβL_eq, k]; field_simp [hv₁, hv₂]; ring
        have hdiffR : xR - (α₀ + -β₀ / v₂ * v₁) = βR / k := by simp only [hβR_eq, k]; field_simp [hv₁, hv₂]; ring
        rcases lt_or_gt_of_ne hk with hkneg | hkpos
        · have hβL_gt : -w < βL := by linarith [hβ₀.1, hβL_eq, mul_pos_of_neg_of_neg hkneg (sub_neg.mpr hα₀.1)]
          have hβL_pos : 0 < βL := by by_contra h; exact hL ⟨hβL_gt.le, by linarith⟩
          have hβR_lt : βR < w := by linarith [hβ₀.2, hβR_eq, mul_neg_of_neg_of_pos hkneg (sub_pos.mpr hα₀.2)]
          have hβR_neg : βR < 0 := by by_contra h; exact hR ⟨by linarith, hβR_lt.le⟩
          exact ⟨by linarith [show 0 < α₀ + -β₀ / v₂ * v₁ - xL by rw [hdiffL]; exact div_pos_of_neg_of_neg (by linarith) hkneg],
            by linarith [show 0 < xR - (α₀ + -β₀ / v₂ * v₁) by rw [hdiffR]; exact div_pos_of_neg_of_neg hβR_neg hkneg]⟩
        · have hβL_lt : βL < w := by linarith [hβ₀.2, hβL_eq, mul_neg_of_pos_of_neg hkpos (sub_neg.mpr hα₀.1)]
          have hβL_neg : βL < 0 := by by_contra h; exact hL ⟨by linarith, hβL_lt.le⟩
          have hβR_gt : -w < βR := by linarith [hβ₀.1, hβR_eq, mul_pos hkpos (sub_pos.mpr hα₀.2)]
          have hβR_pos : 0 < βR := by by_contra h; exact hR ⟨hβR_gt.le, by linarith⟩
          exact ⟨by linarith [show 0 < α₀ + -β₀ / v₂ * v₁ - xL by rw [hdiffL]; exact div_pos (by linarith) hkpos],
            by linarith [show 0 < xR - (α₀ + -β₀ / v₂ * v₁) by rw [hdiffR]; exact div_pos hβR_pos hkpos]⟩

private lemma exists_mem_Icc_step {α : Type*} [LinearOrder α] (u : ℕ → α) :
    ∀ n : ℕ, 0 < n → ∀ x : α, u 0 ≤ x → x ≤ u n → ∃ k : Fin n, x ∈ Set.Icc (u k.1) (u (k.1 + 1))
  | 0, h, _, _, _ => absurd h (lt_irrefl 0)
  | 1, _, x, h0, h1 => ⟨⟨0, Nat.zero_lt_one⟩, h0, h1⟩
  | n + 2, _, x, h0, h1 => by
    rcases le_total x (u (n + 1)) with hle | hge
    · obtain ⟨⟨k, hk⟩, hm⟩ := exists_mem_Icc_step u (n + 1) (Nat.succ_pos n) x h0 hle
      exact ⟨⟨k, Nat.lt_succ_of_lt hk⟩, hm⟩
    · exact ⟨⟨n + 1, Nat.lt_succ_self (n + 1)⟩, hge, h1⟩

private lemma sum_eVariationOn_Icc (c : Arc) (u : ℕ → Set.Icc (0 : ℝ) 1) (hu : Monotone u) :
    ∀ n : ℕ, ∑ k ∈ Finset.range n, eVariationOn c (Set.Icc (u k) (u (k + 1))) =
      eVariationOn c (Set.Icc (u 0) (u n))
  | 0 => by simp [eVariationOn.subsingleton]
  | n + 1 => by
    rw [Finset.sum_range_succ, sum_eVariationOn_Icc c u hu n]
    simpa only [Set.univ_inter] using eVariationOn.Icc_add_Icc c (s := Set.univ)
      (hu (Nat.zero_le n)) (hu (Nat.le_succ n)) (Set.mem_univ (u n))

private lemma exists_partition (c : Arc) (hfin : eVariationOn c Set.univ < ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (v : ℕ → Set.Icc (0 : ℝ) 1), 0 < N ∧ Monotone v ∧ v 0 = t0 ∧ v N = t1 ∧
      (eVariationOn c Set.univ).toReal - ε ≤ ∑ k : Fin N, dist (c (v k.1)) (c (v (k.1 + 1))) := by
  set L := (eVariationOn c Set.univ).toReal
  have hL : ENNReal.ofReal L = eVariationOn c Set.univ := ENNReal.ofReal_toReal hfin.ne
  by_cases hLe : L ≤ ε
  · refine ⟨1, fun k => if k = 0 then t0 else t1, Nat.zero_lt_one, ?_, by simp, by simp,
      (by linarith : L - ε ≤ 0).trans (Finset.sum_nonneg fun _ _ => dist_nonneg)⟩
    intro a b hab; by_cases ha : a = 0
    · subst ha; simp only [ite_true]; split_ifs
      · exact le_rfl
      · exact show (0 : ℝ) ≤ 1 by norm_num
    · simp [ha, show b ≠ 0 by omega]
  · push Not at hLe
    have hlt : ENNReal.ofReal (L - ε) < eVariationOn c Set.univ := by
      rw [← hL]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    unfold eVariationOn at hlt; rw [lt_iSup_iff] at hlt
    obtain ⟨⟨n, ⟨u, hu, _⟩⟩, hsum⟩ := hlt
    let v : ℕ → Set.Icc (0 : ℝ) 1 := fun j => match j with | 0 => t0 | i + 1 => if i ≤ n then u i else t1
    have hv_mono : Monotone v := fun a b hab => by
      cases a with
      | zero => exact (v b).2.1
      | succ i =>
        cases b with
        | zero => omega
        | succ m =>
          change (if i ≤ n then u i else t1) ≤ (if m ≤ n then u m else t1)
          split_ifs with h1 h2 h2
          · exact hu (Nat.le_of_succ_le_succ hab)
          · exact (u i).2.2
          · omega
          · exact le_rfl
    refine ⟨n + 2, v, Nat.succ_pos _, hv_mono, rfl, by simp [v], ?_⟩
    have hsum_le : ∑ i ∈ Finset.range n, edist (c (u (i + 1))) (c (u i)) ≤
        ∑ j ∈ Finset.range (n + 2), edist (c (v (j + 1))) (c (v j)) := by
      rw [Finset.sum_range_succ']
      refine le_trans ?_ (le_add_of_nonneg_right zero_le)
      rw [Finset.sum_range_succ]
      refine le_trans ?_ (le_add_of_nonneg_right zero_le)
      refine Finset.sum_le_sum fun i hi => ?_
      have hin : i < n := Finset.mem_range.mp hi
      rw [show v (i + 1) = u i by simp [v, hin.le], show v (i + 2) = u (i + 1) by simp [v, hin]]
    have hlt2 := hsum.le.trans hsum_le
    rw [show ∑ j ∈ Finset.range (n + 2), edist (c (v (j + 1))) (c (v j)) =
        ENNReal.ofReal (∑ k : Fin (n + 2), dist (c (v k.1)) (c (v (k.1 + 1)))) by
      rw [Fin.sum_univ_eq_sum_range (f := fun j => dist (c (v j)) (c (v (j + 1)))),
        ENNReal.ofReal_sum_of_nonneg (fun _ _ => dist_nonneg)]
      exact Finset.sum_congr rfl fun j _ => by rw [edist_dist, dist_comm]] at hlt2
    exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun _ _ => dist_nonneg)).mp hlt2

private lemma sum_biUnion_le_ennreal {ι α : Type*} [DecidableEq α]
    (I : Finset ι) (s : ι → Finset α) (f : α → ℝ≥0∞) :
    (∑ p ∈ I.biUnion s, f p) ≤ ∑ i ∈ I, ∑ p ∈ s i, f p := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    exact le_trans (le_trans (le_add_of_nonneg_right zero_le)
      (Finset.sum_union_inter (s₁ := s i) (s₂ := I.biUnion s) (f := f)).le) (add_le_add le_rfl ih)

private lemma sum_triple_le_ennreal {α : Type*} [DecidableEq α] (a b c : α) (f : α → ℝ≥0∞) :
    (∑ p ∈ ({a, b, c} : Finset α), f p) ≤ f a + f b + f c := by
  have h1 : ∀ x (t : Finset α), ∑ p ∈ insert x t, f p ≤ f x + ∑ p ∈ t, f p := fun x t => by
    by_cases hx : x ∈ t
    · rw [Finset.insert_eq_of_mem hx]; exact le_add_of_nonneg_left zero_le
    · rw [Finset.sum_insert hx]
  calc ∑ p ∈ ({a, b, c} : Finset α), f p ≤ f a + ∑ p ∈ ({b, c} : Finset α), f p := h1 a {b, c}
    _ ≤ f a + (f b + ∑ p ∈ ({c} : Finset α), f p) := add_le_add le_rfl (h1 b {c})
    _ = f a + f b + f c := by simp [add_assoc]

private lemma dist_vseg (q e : Plane) (he : ‖e‖ = 1) {w : ℝ} (hw : 0 < w) :
    dist (q - w • e) (q + w • e) = 2 * w := by
  rw [dist_eq_norm, show q - w • e - (q + w • e) = (-(2 * w)) • e by module,
    norm_smul, he, mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith)]

private lemma isOpen_box (p e₁ e₂ : Plane) (xL xR w : ℝ) :
    IsOpen {y : Plane | inner ℝ (y - p) e₁ ∈ Set.Ioo xL xR ∧ inner ℝ (y - p) e₂ ∈ Set.Ioo (-w) w} :=
  (isOpen_Ioo.preimage (by fun_prop)).inter (isOpen_Ioo.preimage (by fun_prop))

private lemma isOpen_line_set {N : ℕ} (B : Fin N → Set Plane) (hB : ∀ k, IsOpen (B k)) :
    IsOpen {r : Plane × Plane | r.2 ≠ 0 ∧ ∃ k : Fin N, ∃ t : ℝ, r.1 + t • r.2 ∈ B k} := by
  rw [show {r : Plane × Plane | r.2 ≠ 0 ∧ ∃ k : Fin N, ∃ t : ℝ, r.1 + t • r.2 ∈ B k} =
    {r : Plane × Plane | r.2 ≠ 0} ∩ ⋃ k : Fin N, ⋃ t : ℝ, (fun r : Plane × Plane => r.1 + t • r.2) ⁻¹' (B k) by
    ext ⟨x, v⟩; simp]
  exact (isOpen_ne_fun continuous_snd continuous_const).inter
    (isOpen_iUnion fun k => isOpen_iUnion fun t => (hB k).preimage (by fun_prop))

end OMA.H1Proof

open OMA.H1Proof

theorem OMA.solution : OMA.R_wp_opaque_forest_problem_on_finding_opaque_sets_for_various_planar_shapes_R2.H1 := by
  classical
  intro c _hc hfin δ hδ
  set L := (eVariationOn c Set.univ).toReal
  have hL_nonneg : 0 ≤ L := ENNReal.toReal_nonneg
  have hL_eq : ENNReal.ofReal L = eVariationOn c Set.univ := ENNReal.ofReal_toReal hfin.ne
  set δ₀ := (min δ 1).toReal
  have hmin_ne_top : min δ 1 ≠ ⊤ := ((min_le_right δ 1).trans_lt ENNReal.one_lt_top).ne
  have hδ₀_pos : 0 < δ₀ := ENNReal.toReal_pos (lt_min hδ zero_lt_one).ne' hmin_ne_top
  have hδ₀_le : ENNReal.ofReal δ₀ ≤ δ := by rw [ENNReal.ofReal_toReal hmin_ne_top]; exact min_le_left δ 1
  set ε := δ₀ ^ 2 / (64 * (L + 1)); have hε_pos : 0 < ε := by positivity
  obtain ⟨N, v, hN_pos, hv_mono, hv0, hvN, hsum_d⟩ := exists_partition c hfin hε_pos
  set η := δ₀ / (12 * (N : ℝ))
  have hN_posR : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos; have hη_pos : 0 < η := by positivity
  let p : Fin N → Plane := fun k => c (v k.1); let q : Fin N → Plane := fun k => c (v (k.1 + 1))
  let d : Fin N → ℝ := fun k => dist (p k) (q k)
  let V : Fin N → ℝ := fun k => (eVariationOn c (Set.Icc (v k.1) (v (k.1 + 1)))).toReal
  have hV_nonneg : ∀ k : Fin N, 0 ≤ V k := fun _ => ENNReal.toReal_nonneg
  have hV_eq : ∀ k : Fin N, ENNReal.ofReal (V k) = eVariationOn c (Set.Icc (v k.1) (v (k.1 + 1))) :=
    fun k => ENNReal.ofReal_toReal ((eVariationOn.mono c (Set.subset_univ _)).trans_lt hfin).ne
  have hV_sum : ∑ k : Fin N, V k = L := by
    have hIcc_univ : Set.Icc (v 0) (v N) = Set.univ := by
      ext x; simp only [Set.mem_Icc, Set.mem_univ, iff_true, hv0, hvN]; exact ⟨x.2.1, x.2.2⟩
    have hsum_enn : ∑ k : Fin N, ENNReal.ofReal (V k) = ENNReal.ofReal L := by
      simp_rw [hV_eq]; rw [hL_eq, ← hIcc_univ, ← sum_eVariationOn_Icc c v hv_mono N,
        Fin.sum_univ_eq_sum_range (f := fun k => eVariationOn c (Set.Icc (v k) (v (k + 1))))]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => hV_nonneg k)] at hsum_enn
    exact (ENNReal.ofReal_eq_ofReal_iff (Finset.sum_nonneg fun k _ => hV_nonneg k) hL_nonneg).mp hsum_enn
  have hd_le_V : ∀ k : Fin N, d k ≤ V k := fun k => by
    have hle := eVariationOn.edist_le c (s := Set.Icc (v k.1) (v (k.1 + 1)))
      (Set.left_mem_Icc.mpr (hv_mono (Nat.le_succ k.1))) (Set.right_mem_Icc.mpr (hv_mono (Nat.le_succ k.1)))
    rw [edist_dist, ← hV_eq k] at hle; exact (ENNReal.ofReal_le_ofReal_iff (hV_nonneg k)).mp hle
  choose e₁ e₂ he₁ he₂ he₁₂ hqp hdec hnorm using fun k : Fin N => exists_frame (p k) (q k)
  let a : Fin N → ℝ := fun k => (V k - d k) / 2 + η
  let w : Fin N → ℝ := fun k => Real.sqrt (V k ^ 2 - d k ^ 2) / 2 + η
  have ha_pos : ∀ k : Fin N, 0 < a k := fun k => by dsimp [a]; linarith [hd_le_V k]
  have hw_pos : ∀ k : Fin N, 0 < w k := fun k => by dsimp [w]; linarith [Real.sqrt_nonneg (V k ^ 2 - d k ^ 2)]
  let B : Fin N → Set Plane := fun k =>
    {y : Plane | inner ℝ (y - p k) (e₁ k) ∈ Set.Ioo (-a k) (d k + a k) ∧ inner ℝ (y - p k) (e₂ k) ∈ Set.Ioo (-w k) (w k)}
  let segSpine : Fin N → Plane × Plane := fun k => (p k + (-a k) • e₁ k, p k + (d k + a k) • e₁ k)
  let segLeft : Fin N → Plane × Plane := fun k => (p k + (-a k) • e₁ k - w k • e₂ k, p k + (-a k) • e₁ k + w k • e₂ k)
  let segRight : Fin N → Plane × Plane := fun k => (p k + (d k + a k) • e₁ k - w k • e₂ k, p k + (d k + a k) • e₁ k + w k • e₂ k)
  let s_k : Fin N → Finset (Plane × Plane) := fun k => {segSpine k, segLeft k, segRight k}
  refine ⟨Finset.univ.biUnion s_k, {r : Plane × Plane | r.2 ≠ 0 ∧ ∃ k : Fin N, ∃ t : ℝ, r.1 + t • r.2 ∈ B k},
    isOpen_line_set B (fun k => isOpen_box _ _ _ _ _ _), ?_, ?_, ?_⟩
  · rintro x dir hdir ⟨t, u, hu⟩
    have hdir0 : dir ≠ 0 := fun h0 => by rw [h0, norm_zero] at hdir; exact zero_ne_one hdir
    obtain ⟨k, hk⟩ := exists_mem_Icc_step v N hN_pos u (by rw [hv0]; exact u.2.1) (by rw [hvN]; exact u.2.2)
    refine ⟨hdir0, k, t, ?_⟩; rw [← hu]
    have htri : dist (p k) (c u) + dist (c u) (q k) ≤ V k := by
      have hadd := eVariationOn.Icc_add_Icc c (s := Set.univ) hk.1 hk.2 (Set.mem_univ u)
      simp only [Set.univ_inter] at hadd
      have hsum_e : edist (p k) (c u) + edist (c u) (q k) ≤ ENNReal.ofReal (V k) := by
        rw [hV_eq k, ← hadd]
        exact add_le_add (eVariationOn.edist_le c (Set.left_mem_Icc.mpr hk.1) (Set.right_mem_Icc.mpr hk.1))
          (eVariationOn.edist_le c (Set.left_mem_Icc.mpr hk.2) (Set.right_mem_Icc.mpr hk.2))
      rw [edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg] at hsum_e
      exact (ENNReal.ofReal_le_ofReal_iff (hV_nonneg k)).mp hsum_e
    set α := inner ℝ (c u - p k) (e₁ k); set β := inner ℝ (c u - p k) (e₂ k)
    have hdist1 : dist (p k) (c u) = Real.sqrt (α ^ 2 + β ^ 2) := by
      rw [dist_comm, dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), hnorm k (c u - p k)]
    have hdist2 : dist (c u) (q k) = Real.sqrt ((d k - α) ^ 2 + β ^ 2) := by
      rw [dist_comm, dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), hnorm k (q k - c u),
        show q k - c u = d k • e₁ k - (c u - p k) by rw [← hqp k]; abel,
        show inner ℝ (d k • e₁ k - (c u - p k)) (e₁ k) = d k - α by
          rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, he₁ k]; simp [α],
        show inner ℝ (d k • e₁ k - (c u - p k)) (e₂ k) = -β by
          rw [inner_sub_left, inner_smul_left, he₁₂ k]; simp [β], neg_sq]
    rw [hdist1, hdist2] at htri
    obtain ⟨h1, h2, h3⟩ := ellipse_box htri; have h3' := abs_le.mp h3
    exact ⟨⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩, ⟨by dsimp [w]; linarith, by dsimp [w]; linarith⟩⟩
  · rintro x dir ⟨hdir0, k, t₀, hy₀⟩
    obtain ⟨t, ht⟩ := line_hits_hfence (by linarith [dist_nonneg (x := p k) (y := q k), ha_pos k])
      (hw_pos k) hdir0 (hdec k) hy₀.1 hy₀.2
    rcases ht with h1 | h2 | h3
    · exact ⟨t, segSpine k, Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, by simp [s_k]⟩, h1⟩
    · exact ⟨t, segLeft k, Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, by simp [s_k]⟩, h2⟩
    · exact ⟨t, segRight k, Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, by simp [s_k]⟩, h3⟩
  · have hstep1 : ∑ r ∈ Finset.univ.biUnion s_k, edist r.1 r.2 ≤
        ∑ k : Fin N, (edist (segSpine k).1 (segSpine k).2 +
          edist (segLeft k).1 (segLeft k).2 + edist (segRight k).1 (segRight k).2) :=
      (sum_biUnion_le_ennreal Finset.univ s_k _).trans (Finset.sum_le_sum fun k _ => sum_triple_le_ennreal _ _ _ _)
    have hlen_k : ∀ k : Fin N, edist (segSpine k).1 (segSpine k).2 +
        edist (segLeft k).1 (segLeft k).2 + edist (segRight k).1 (segRight k).2 =
        ENNReal.ofReal (V k + 2 * Real.sqrt (V k ^ 2 - d k ^ 2) + 6 * η) := fun k => by
      have h1 : dist (segSpine k).1 (segSpine k).2 = V k + 2 * η := by
        rw [dist_eq_norm, show (segSpine k).1 - (segSpine k).2 = (-(d k + 2 * a k)) • e₁ k by
          dsimp [segSpine]; module, norm_smul, he₁ k, mul_one, Real.norm_eq_abs, abs_neg,
          abs_of_nonneg (by linarith [dist_nonneg (x := p k) (y := q k), ha_pos k])]; dsimp [a]; ring
      rw [edist_dist, edist_dist, edist_dist, h1, dist_vseg _ _ (he₂ k) (hw_pos k), dist_vseg _ _ (he₂ k) (hw_pos k),
        ← ENNReal.ofReal_add (by linarith [hV_nonneg k]) (by linarith [hw_pos k]),
        ← ENNReal.ofReal_add (by linarith [hV_nonneg k, hw_pos k]) (by linarith [hw_pos k])]
      congr 1; dsimp [w]; ring
    have hreal_bound : ∑ k : Fin N, (V k + 2 * Real.sqrt (V k ^ 2 - d k ^ 2) + 6 * η) ≤ L + δ₀ := by
      have hcs : ∑ k : Fin N, Real.sqrt (V k ^ 2 - d k ^ 2) ≤ δ₀ / 4 := by
        simp_rw [show ∀ k : Fin N, Real.sqrt (V k ^ 2 - d k ^ 2) = Real.sqrt (V k - d k) * Real.sqrt (V k + d k) from
          fun k => by rw [show V k ^ 2 - d k ^ 2 = (V k - d k) * (V k + d k) by ring,
            Real.sqrt_mul (sub_nonneg.mpr (hd_le_V k))]]
        have h1 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
          (fun k : Fin N => Real.sqrt (V k - d k)) (fun k : Fin N => Real.sqrt (V k + d k))
        rw [Finset.sum_congr rfl fun k _ => Real.sq_sqrt (sub_nonneg.mpr (hd_le_V k)),
          Finset.sum_congr rfl fun k _ => Real.sq_sqrt (by linarith [hd_le_V k, dist_nonneg (x := p k) (y := q k)])] at h1
        have hsub : ∑ k : Fin N, (V k - d k) ≤ ε := by rw [Finset.sum_sub_distrib, hV_sum]; linarith
        have hadd : ∑ k : Fin N, (V k + d k) ≤ 2 * L := by
          rw [Finset.sum_add_distrib, hV_sum]
          have hd_sum : ∑ k : Fin N, d k ≤ L := by rw [← hV_sum]; exact Finset.sum_le_sum fun k _ => hd_le_V k
          linarith
        have h3 : Real.sqrt ε * Real.sqrt (2 * L) ≤ δ₀ / 4 := by
          rw [← Real.sqrt_mul hε_pos.le]; refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
          have : ε * (2 * L) ≤ δ₀ ^ 2 / 16 := by
            dsimp [ε]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity : 0 < 64 * (L + 1)) (by norm_num)]
            nlinarith [sq_nonneg δ₀]
          linarith
        exact h1.trans ((mul_le_mul (Real.sqrt_le_sqrt hsub) (Real.sqrt_le_sqrt hadd)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans h3)
      calc ∑ k : Fin N, (V k + 2 * Real.sqrt (V k ^ 2 - d k ^ 2) + 6 * η)
          = (∑ k : Fin N, V k) + 2 * (∑ k : Fin N, Real.sqrt (V k ^ 2 - d k ^ 2)) + (N : ℝ) * (6 * η) := by
              simp [Finset.sum_add_distrib, Finset.mul_sum]
        _ ≤ L + 2 * (δ₀ / 4) + (N : ℝ) * (6 * η) := by rw [hV_sum]; linarith
        _ = L + δ₀ := by dsimp [η]; field_simp [hN_posR.ne']; ring
    refine hstep1.trans ?_; simp_rw [hlen_k]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => by linarith [hV_nonneg k, Real.sqrt_nonneg (V k ^ 2 - d k ^ 2), hη_pos])]
    refine (ENNReal.ofReal_le_ofReal hreal_bound).trans ?_
    rw [ENNReal.ofReal_add hL_nonneg hδ₀_pos.le, hL_eq]; exact add_le_add le_rfl hδ₀_le
