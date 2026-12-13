import OMAReductions.R_oeis_a390642_R1
import Mathlib

/-! Relative gaps extend the asymptotic at support points to the full pair count.
The generating series then gives the Laplace asymptotic, and Karamata's polynomial
approximation argument with Gaussian moments yields the counting asymptotic. -/

open Filter Set Finset MeasureTheory
open scoped Topology

namespace OMA.OeisA390642

private def support (v : ℕ → ℕ) (x : ℕ) : Finset ℕ :=
  (range x).filter (fun i => v i ≤ x)

private def ordered (v : ℕ → ℕ) (x : ℕ) : Finset (ℕ × ℕ) :=
  (range x ×ˢ range x).filter (fun p => v p.1 + v p.2 ≤ x)

private def unordered (v : ℕ → ℕ) (x : ℕ) : Finset (ℕ × ℕ) :=
  (ordered v x).filter (fun p => p.1 ≤ p.2)

private lemma mem_support {v : ℕ → ℕ} (hv : ∀ i, i < v i) {x i : ℕ} :
    i ∈ support v x ↔ v i ≤ x := by
  simp only [support, Finset.mem_filter, Finset.mem_range]
  exact ⟨And.right, fun h => ⟨(hv i).trans_le h, h⟩⟩

private lemma mem_ordered {v : ℕ → ℕ} (hv : ∀ i, i < v i) {x : ℕ} {p : ℕ × ℕ} :
    p ∈ ordered v x ↔ v p.1 + v p.2 ≤ x := by
  simp only [ordered, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  exact ⟨And.right, fun h => ⟨⟨by have := hv p.1; omega, by have := hv p.2; omega⟩, h⟩⟩

private lemma support_at_term {v : ℕ → ℕ} (hv : ∀ i, i < v i) (hm : StrictMono v)
    (n : ℕ) : support v (v n) = range (n+1) := by
  ext i
  rw [mem_support hv, hm.le_iff_le, Finset.mem_range]
  omega

private lemma unordered_at_term {v : ℕ → ℕ} (hv : ∀ i, i < v i) (hm : StrictMono v)
    (n : ℕ) : unordered v (v n) =
      (range n ×ˢ range n).filter (fun p : ℕ × ℕ => p.1 ≤ p.2 ∧ v p.1 + v p.2 ≤ v n) := by
  ext p
  simp only [unordered, Finset.mem_filter, mem_ordered hv, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨hs, hle⟩
    have h₁ : v p.1 < v n := by have := hv p.2; omega
    have h₂ : v p.2 < v n := by have := hv p.1; omega
    exact ⟨⟨hm.lt_iff_lt.mp h₁, hm.lt_iff_lt.mp h₂⟩, hle, hs⟩
  · rintro ⟨_, hle, hs⟩
    exact ⟨hs, hle⟩

private lemma counts_compare (v : ℕ → ℕ) (hv : ∀ i, i < v i) (x : ℕ) :
    (ordered v x).card ≤ 2 * (unordered v x).card ∧
    2 * (unordered v x).card ≤ (ordered v x).card + (support v x).card := by
  let upper := unordered v x
  let lower := (ordered v x).filter (fun p => p.2 ≤ p.1)
  have hc : upper.card = lower.card := by
    refine Finset.card_bij (fun p _ => p.swap) ?_ ?_ ?_
    · intro p hp
      simp only [upper, unordered, Finset.mem_filter, mem_ordered hv] at hp
      simpa [lower, Finset.mem_filter, mem_ordered hv, add_comm] using hp
    · intro p _ q _ h
      exact Prod.swap_injective h
    · intro p hp
      refine ⟨p.swap, ?_, by simp⟩
      simp only [lower, Finset.mem_filter, mem_ordered hv] at hp
      simpa [upper, unordered, Finset.mem_filter, mem_ordered hv, add_comm] using hp
  have hu : upper ∪ lower = ordered v x := by
    ext p
    simp only [upper, unordered, lower, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · exact fun h => (le_total p.1 p.2).imp (fun h' => ⟨h, h'⟩) (fun h' => ⟨h, h'⟩)
  have hi : (upper ∩ lower).card ≤ (support v x).card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro p hp
      simp only [coe_inter, Finset.mem_coe, Set.mem_inter_iff, upper, unordered, lower,
        Finset.mem_filter, mem_ordered hv] at hp
      exact (mem_support hv).mpr (by omega)
    · intro p hp q hq heq
      simp only [coe_inter, Finset.mem_coe, Set.mem_inter_iff, upper, unordered, lower,
        Finset.mem_filter, mem_ordered hv] at hp hq
      exact Prod.ext heq (by omega)
  have he := Finset.card_union_add_card_inter upper lower
  rw [hu, ← hc] at he
  change (ordered v x).card ≤ 2 * upper.card ∧
    2 * upper.card ≤ (ordered v x).card + (support v x).card
  omega

private lemma counts_square_le (v : ℕ → ℕ) (hv : ∀ i, i < v i) (x : ℕ) :
    (support v x).card ^ 2 ≤ (ordered v (2*x)).card := by
  rw [pow_two, ← Finset.card_product]
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_product, mem_support hv] at hp
  exact (mem_ordered hv).mpr (by omega)

private lemma tendsto_mono_between_terms {v b : ℕ → ℕ} (hv : ∀ i, i < v i)
    (hb : Monotone b)
    (hg : Tendsto (fun n : ℕ => (v (n+1) : ℝ) / (v n : ℝ)) atTop (𝓝 1))
    (hl : Tendsto (fun n : ℕ => (b (v n) : ℝ) / (v n : ℝ)) atTop (𝓝 1)) :
    Tendsto (fun x : ℕ => (b x : ℝ) / (x : ℝ)) atTop (𝓝 1) := by
  let k (x : ℕ) := Nat.findGreatest (fun i => v i ≤ x) x
  have hk : Tendsto k atTop atTop := by
    refine tendsto_atTop.2 fun i => ?_
    filter_upwards [eventually_ge_atTop (v i)] with x hx
    exact Nat.le_findGreatest ((hv i).le.trans hx) hx
  have hlo : Tendsto (fun n => (b (v n) : ℝ) / (v (n+1) : ℝ)) atTop (𝓝 1) := by
    have ht := hl.div hg (by norm_num : (1 : ℝ) ≠ 0)
    rw [div_one] at ht
    refine ht.congr fun n => ?_
    have hn : (0 : ℝ) < v n := by exact_mod_cast (show 0 < v n by have := hv n; omega)
    have hn' : (0 : ℝ) < v (n+1) := by
      exact_mod_cast (show 0 < v (n+1) by have := hv (n+1); omega)
    change (b (v n) : ℝ) / (v n : ℝ) / ((v (n+1) : ℝ) / (v n : ℝ)) = _
    field_simp
  have hhi : Tendsto (fun n => (b (v (n+1)) : ℝ) / (v n : ℝ)) atTop (𝓝 1) := by
    have ht := ((tendsto_add_atTop_iff_nat 1).2 hl).mul hg
    rw [one_mul] at ht
    refine ht.congr fun n => ?_
    have hn' : (0 : ℝ) < v (n+1) := by
      exact_mod_cast (show 0 < v (n+1) by have := hv (n+1); omega)
    field_simp
  have hx : ∀ᶠ x in atTop, v (k x) ≤ x ∧ x < v (k x+1) := by
    filter_upwards [eventually_ge_atTop (v 0)] with x hx
    refine ⟨Nat.findGreatest_spec (P := fun i => v i ≤ x) (Nat.zero_le x) hx, ?_⟩
    by_contra! h
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self (k x)) ((hv _).le.trans h) h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlo.comp hk) (hhi.comp hk) ?_ ?_
  · filter_upwards [hx] with x hx
    change (b (v (k x)) : ℝ) / (v (k x+1) : ℝ) ≤ (b x : ℝ) / (x : ℝ)
    have hxpos : (0 : ℝ) < (x : ℝ) := by
      exact_mod_cast (show 0 < x by have := hv (k x); omega)
    exact div_le_div₀ (by positivity) (by exact_mod_cast hb hx.1) hxpos
      (by exact_mod_cast hx.2.le)
  · filter_upwards [hx] with x hx
    change (b x : ℝ) / (x : ℝ) ≤ (b (v (k x+1)) : ℝ) / (v (k x) : ℝ)
    have hkpos : (0 : ℝ) < v (k x) := by
      exact_mod_cast (show 0 < v (k x) by have := hv (k x); omega)
    exact div_le_div₀ (by positivity) (by exact_mod_cast hb hx.2.le) hkpos
      (by exact_mod_cast hx.1)

private lemma tendsto_ordered_count {v : ℕ → ℕ} (hv : ∀ i, i < v i)
    (h : Tendsto (fun x : ℕ =>
      (((unordered v x).card + (support v x).card : ℕ) : ℝ) / (x : ℝ)) atTop (𝓝 1)) :
    Tendsto (fun x : ℕ => ((ordered v x).card : ℝ) / (x : ℝ)) atTop (𝓝 2) := by
  have hdouble : Tendsto (fun x : ℕ => 2*x) atTop atTop :=
    tendsto_atTop_mono (fun x => by change x ≤ 2*x; omega) tendsto_id
  have hsmall : Tendsto (fun x : ℕ => ((support v x).card : ℝ) / (x : ℝ)) atTop (𝓝 0) := by
    have ht : Tendsto (fun x : ℕ => Real.sqrt (8 / (x : ℝ))) atTop (𝓝 0) := by
      have hzero := tendsto_const_nhds (x := (8 : ℝ)) |>.div_atTop
        (tendsto_natCast_atTop_atTop (R := ℝ))
      simpa only [Function.comp_def, Real.sqrt_zero] using
        Real.continuous_sqrt.continuousAt.tendsto.comp hzero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun x => by positivity) ?_
    filter_upwards [(h.comp hdouble).eventually_lt_const (show (1 : ℝ) < 2 by norm_num),
      eventually_gt_atTop (0 : ℕ)] with x hx hxpos
    have hxp : 0 < (x : ℝ) := by exact_mod_cast hxpos
    change (((unordered v (2*x)).card + (support v (2*x)).card : ℕ) : ℝ) /
      ((2*x : ℕ) : ℝ) < (2 : ℝ) at hx
    push_cast at hx
    have hub := (div_lt_iff₀ (show 0 < 2*(x : ℝ) by positivity)).mp hx
    have hle : ((ordered v (2*x)).card : ℝ) ≤ 2 * ((unordered v (2*x)).card : ℝ) := by
      exact_mod_cast (counts_compare v hv (2*x)).1
    have hsq : ((support v x).card : ℝ)^2 ≤ ((ordered v (2*x)).card : ℝ) := by
      exact_mod_cast counts_square_le v hv x
    have hbound : ((support v x).card : ℝ)^2 ≤ 8*(x : ℝ) := by
      linarith [show 0 ≤ ((support v (2*x)).card : ℝ) by positivity]
    apply (Real.le_sqrt (by positivity) (by positivity)).2
    rw [div_pow]
    apply (div_le_iff₀ (sq_pos_of_pos hxp)).2
    calc
      _ ≤ 8*(x : ℝ) := hbound
      _ = (8 / (x : ℝ)) * (x : ℝ)^2 := by field_simp
  have hlo := (h.const_mul 2).sub (hsmall.const_mul 3)
  have hhi := h.const_mul 2
  rw [mul_one, mul_zero, sub_zero] at hlo
  rw [mul_one] at hhi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with x hx
    change 2 * (_ / (x : ℝ)) - 3 * (_ / (x : ℝ)) ≤ _
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div, div_le_div_iff_of_pos_right
      (show 0 < (x : ℝ) by exact_mod_cast hx)]
    push_cast
    have hle : 2 * ((unordered v x).card : ℝ) ≤
        ((ordered v x).card : ℝ) + ((support v x).card : ℝ) := by
      exact_mod_cast (counts_compare v hv x).2
    linarith
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with x hx
    change _ ≤ 2 * (_ / (x : ℝ))
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right (show 0 < (x : ℝ) by exact_mod_cast hx)]
    push_cast
    have hle : ((ordered v x).card : ℝ) ≤ 2 * ((unordered v x).card : ℝ) := by
      exact_mod_cast (counts_compare v hv x).1
    linarith [show 0 ≤ ((support v x).card : ℝ) by positivity]

private lemma ordered_limit_of_contact {v : ℕ → ℕ} (hv : ∀ i, i < v i) (hm : StrictMono v)
    (hg : Tendsto (fun n : ℕ => (v (n+1) : ℝ) / (v n : ℝ)) atTop (𝓝 1))
    (hc : Tendsto (fun n : ℕ => (((((range n ×ˢ range n).filter
      (fun p : ℕ × ℕ => p.1 ≤ p.2 ∧ v p.1 + v p.2 ≤ v n)).card + (n+1) : ℕ) : ℝ)) /
      (v n : ℝ)) atTop (𝓝 1)) :
    Tendsto (fun x : ℕ => ((ordered v x).card : ℝ) / (x : ℝ)) atTop (𝓝 2) := by
  apply tendsto_ordered_count hv
  refine tendsto_mono_between_terms hv ?_ hg ?_
  · intro x y hxy
    apply Nat.add_le_add
    · apply Finset.card_le_card
      intro p hp
      simp only [unordered, Finset.mem_filter, mem_ordered hv] at hp ⊢
      exact ⟨hp.1.trans hxy, hp.2⟩
    · apply Finset.card_le_card
      intro i hi
      exact (mem_support hv).mpr (((mem_support hv).mp hi).trans hxy)
  · simpa only [unordered_at_term hv hm, support_at_term hv hm, card_range] using hc

set_option maxHeartbeats 1200000 in
/-- The generating series of the ordered count is the square of the support series
times the geometric series. -/
private lemma pair_series {v : ℕ → ℕ} (hv : ∀ i, i < v i) {r : ℝ} (hr : 0 ≤ r)
    (hr₁ : r < 1) :
    Summable (fun x : ℕ => ((ordered v x).card : ℝ) * r^x) ∧
    (1-r) * (∑' x : ℕ, ((ordered v x).card : ℝ) * r^x) = (∑' i : ℕ, r^(v i))^2 := by
  let F (z : (ℕ × ℕ) × ℕ) := if v z.1.1 + v z.1.2 ≤ z.2 then r^z.2 else 0
  have hn : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hr]
  have hg := summable_geometric_of_norm_lt_one hn
  have hrowSum (a : ℕ) : Summable (fun x : ℕ => if a ≤ x then r^x else 0) :=
    .of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
      (fun _ => by split_ifs <;> first | exact le_rfl | positivity) hg
  have hrow (p : ℕ × ℕ) : (∑' x, F (p,x)) = r^(v p.1 + v p.2) * (1-r)⁻¹ := by
    let a := v p.1 + v p.2
    have h := (hrowSum a).sum_add_tsum_nat_add a
    have hzero : (∑ i ∈ range a, if a ≤ i then r^i else 0) = 0 := by
      exact Finset.sum_eq_zero fun i hi => if_neg (not_le_of_gt (mem_range.mp hi))
    rw [hzero, zero_add] at h
    change (∑' x : ℕ, if a ≤ x then r^x else 0) = _
    rw [← h]
    simp only [Nat.le_add_left, ite_true, pow_add, tsum_mul_right, tsum_geometric_of_lt_one hr hr₁]
    rw [show a = v p.1 + v p.2 by rfl, pow_add, mul_comm]
  have hsingle : Summable (fun i : ℕ => r^(v i)) :=
    .of_nonneg_of_le (fun _ => by positivity) (fun i => pow_le_pow_of_le_one hr hr₁.le (hv i).le) hg
  have hprod : Summable (fun p : ℕ × ℕ => r^(v p.1) * r^(v p.2)) :=
    hsingle.mul_of_nonneg hsingle (fun _ => pow_nonneg hr _) (fun _ => pow_nonneg hr _)
  have hsF : Summable F := by
    apply (summable_prod_of_nonneg (f := F)
      (fun z => by dsimp [F]; split_ifs <;> positivity)).2
    constructor
    · intro p
      exact hrowSum (v p.1 + v p.2)
    · change Summable (fun p : ℕ × ℕ => ∑' x : ℕ, F (p,x))
      simp_rw [hrow, pow_add]
      exact hprod.mul_right ((1-r)⁻¹)
  have hcol (x : ℕ) : (∑' p : ℕ × ℕ, F (p,x)) = ((ordered v x).card : ℝ) * r^x := by
    rw [tsum_eq_sum (s := ordered v x)]
    · calc
        _ = ∑ _p ∈ ordered v x, r^x :=
          Finset.sum_congr rfl fun p hp => if_pos ((mem_ordered hv).mp hp)
        _ = _ := by simp [nsmul_eq_mul]
    · intro p hp
      exact if_neg (fun h => hp ((mem_ordered hv).mpr h))
  have hsF' : Summable (fun z : ℕ × (ℕ × ℕ) => F z.swap) :=
    (Equiv.prodComm _ _).summable_iff.mpr hsF
  have htotal : (∑' x : ℕ, ((ordered v x).card : ℝ) * r^x) =
      (∑' p : ℕ × ℕ, r^(v p.1) * r^(v p.2)) * (1-r)⁻¹ := by
    calc
      _ = ∑' x : ℕ, ∑' p : ℕ × ℕ, F (p,x) := tsum_congr fun x => (hcol x).symm
      _ = ∑' z : ℕ × (ℕ × ℕ), F z.swap := hsF'.tsum_prod.symm
      _ = ∑' z : (ℕ × ℕ) × ℕ, F z := (Equiv.prodComm _ _).tsum_eq F
      _ = ∑' p : ℕ × ℕ, ∑' x : ℕ, F (p,x) := hsF.tsum_prod
      _ = _ := by simp_rw [hrow, pow_add, tsum_mul_right]
  refine ⟨?_, ?_⟩
  · simpa only [Prod.swap_prod_mk, hcol] using hsF'.prod
  · rw [htotal, pow_two, hsingle.tsum_mul_tsum hsingle hprod]
    field_simp [show 1-r ≠ 0 by linarith]

private lemma linear_error_bound (f : ℕ → ℝ) (L : ℝ)
    (hf : Tendsto (fun n : ℕ => f n / (n : ℝ)) atTop (𝓝 L)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, |f n - L * n| ≤ C + ε * n := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hf ε hε)
  let C := ∑ n ∈ range (N+1), |f n - L * n|
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨C, hC, fun n => ?_⟩
  by_cases hn : n ≤ N
  · have hb : |f n - L * n| ≤ C := Finset.single_le_sum (f := fun i : ℕ => |f i - L * i|)
      (fun i _ => abs_nonneg _) (mem_range.mpr (Nat.lt_succ_of_le hn))
    exact hb.trans (le_add_of_nonneg_right (by positivity))
  · have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have h := hN n (by omega)
    rw [Real.dist_eq] at h
    calc
      |f n - L * n| = |f n / (n : ℝ) - L| * n := by
        rw [← abs_of_nonneg hnpos.le, ← abs_mul, sub_mul, abs_of_nonneg hnpos.le,
          div_mul_cancel₀ _ hnpos.ne']
      _ ≤ ε * n := mul_le_mul_of_nonneg_right h.le hnpos.le
      _ ≤ C + ε * n := le_add_of_nonneg_left hC

/-- Abelian asymptotics for a series with asymptotically linear coefficients. -/
private lemma abel_linear (f : ℕ → ℝ) (L : ℝ)
    (hf : Tendsto (fun n : ℕ => f n / (n : ℝ)) atTop (𝓝 L))
    (hs : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun n : ℕ => f n * r^n)) :
    Tendsto (fun r : ℝ => (1-r)^2 * (∑' n : ℕ, f n * r^n)) (𝓝[<] 1) (𝓝 L) := by
  have herror {r ε C : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1)
      (hbd : ∀ n : ℕ, |f n - L * n| ≤ C + ε * n) :
      |(1-r)^2 * (∑' n : ℕ, f n * r^n) - L*r| ≤ C*(1-r) + ε*r := by
    have hn : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hr]
    have hg := summable_geometric_of_norm_lt_one hn
    have hl := hasSum_coe_mul_geometric_of_norm_lt_one hn
    have hsL := hl.summable.mul_left L
    have he : Summable (fun n : ℕ => (f n - L*n) * r^n) := by
      simpa only [sub_mul, mul_assoc] using (hs r hr hr₁).sub hsL
    have hb : Summable (fun n : ℕ => (C + ε*n) * r^n) := by
      simpa only [add_mul, mul_assoc] using (hg.mul_left C).add (hl.summable.mul_left ε)
    have hnorm : |∑' n : ℕ, (f n - L*n) * r^n| ≤ ∑' n : ℕ, |(f n - L*n) * r^n| := by
      simpa only [Real.norm_eq_abs] using (norm_tsum_le_tsum_norm
        (f := fun n : ℕ => (f n - L*n) * r^n) (by simpa only [Real.norm_eq_abs] using he.abs))
    have hle : |∑' n : ℕ, (f n - L*n) * r^n| ≤ ∑' n : ℕ, (C + ε*n) * r^n := by
      refine hnorm.trans (Summable.tsum_le_tsum ?_ he.abs hb)
      intro n
      rw [abs_mul, abs_of_nonneg (pow_nonneg hr _)]
      exact mul_le_mul_of_nonneg_right (hbd n) (pow_nonneg hr _)
    have hleft : (1-r)^2 * (∑' n : ℕ, (f n - L*n) * r^n) =
        (1-r)^2 * (∑' n : ℕ, f n * r^n) - L*r := by
      simp_rw [sub_mul, mul_assoc L, Summable.tsum_sub (hs r hr hr₁) hsL,
        tsum_mul_left, hl.tsum_eq]
      field_simp [show 1-r ≠ 0 by linarith]
    have hright : (1-r)^2 * (∑' n : ℕ, (C + ε*n) * r^n) = C*(1-r) + ε*r := by
      simp_rw [add_mul, mul_assoc ε,
        Summable.tsum_add (hg.mul_left C) (hl.summable.mul_left ε), tsum_mul_left,
        tsum_geometric_of_lt_one hr hr₁, hl.tsum_eq]
      field_simp [show 1-r ≠ 0 by linarith]
    rw [← hleft, ← hright, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left hle (sq_nonneg _)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨C, _, hbd⟩ := linear_error_bound f L hf (half_pos hε)
  have he : Tendsto (fun r : ℝ => (C + |L|) * (1-r)) (𝓝[<] 1) (𝓝 0) := by
    have ht : Continuous (fun r : ℝ => (1 : ℝ)-r) := by fun_prop
    simpa only [sub_self, mul_zero] using
      ((ht.continuousAt (x := 1)).tendsto.const_mul (C + |L|)).mono_left nhdsWithin_le_nhds
  filter_upwards [he.eventually_lt_const (half_pos hε),
    self_mem_nhdsWithin, (eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono
      (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 1)] with r hsmall hr₁ hr
  change r < 1 at hr₁
  rw [Real.dist_eq]
  have hb := herror hr.le hr₁ hbd
  have hl : |L*r - L| = |L| * (1-r) := by
    rw [show L*r-L = -(L*(1-r)) by ring, abs_neg, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1-r)]
  calc
    _ ≤ |(1-r)^2 * (∑' n : ℕ, f n * r^n) - L*r| + |L*r-L| := abs_sub_le _ _ _
    _ ≤ C*(1-r) + ε/2*r + |L| * (1-r) := by rw [hl]; gcongr
    _ < ε := by nlinarith

private noncomputable def point (v : ℕ → ℕ) (t : ℝ) (i : ℕ) : ℝ :=
  Real.exp (-t * (v i : ℝ))

private lemma point_pos (v : ℕ → ℕ) (t : ℝ) (i : ℕ) : 0 < point v t i :=
  Real.exp_pos _

private lemma point_mem (v : ℕ → ℕ) {t : ℝ} (ht : 0 ≤ t) (i : ℕ) :
    point v t i ∈ Icc (0 : ℝ) 1 :=
  ⟨(point_pos v t i).le, Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (Nat.cast_nonneg _))⟩

private lemma point_eq_pow (v : ℕ → ℕ) (t : ℝ) (i : ℕ) :
    point v t i = (Real.exp (-t))^(v i) := by
  rw [point, ← Real.exp_nat_mul, mul_comm]

private lemma summable_point {v : ℕ → ℕ} (hv : ∀ i, i < v i) {t : ℝ} (ht : 0 < t) :
    Summable (point v t) := by
  have hq : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)
  refine .of_nonneg_of_le (fun i => (point_pos v t i).le) ?_
    (summable_geometric_of_lt_one (Real.exp_nonneg _) hq)
  intro i
  rw [point_eq_pow]
  exact pow_le_pow_of_le_one (Real.exp_nonneg _) hq.le (hv i).le

private lemma tendsto_laplace {v : ℕ → ℕ} (hv : ∀ i, i < v i)
    (hc : Tendsto (fun x : ℕ => ((ordered v x).card : ℝ) / (x : ℝ)) atTop (𝓝 2)) :
    Tendsto (fun t : ℝ => Real.sqrt t * ∑' i : ℕ, point v t i) (𝓝[>] 0) (𝓝 (Real.sqrt 2)) := by
  have hab := abel_linear (fun x => ((ordered v x).card : ℝ)) 2 hc
    (fun _ hr hr₁ => (pair_series hv hr hr₁).1)
  have he : Tendsto (fun t : ℝ => Real.exp (-t)) (𝓝[>] 0) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous (fun t : ℝ => Real.exp (-t)) := by fun_prop
      simpa only [neg_zero, Real.exp_zero] using
        (hcont.continuousAt (x := 0)).tendsto.mono_left
          (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)
  have hs : Tendsto (fun t : ℝ => (1-Real.exp (-t)) * (∑' i : ℕ, point v t i)^2)
      (𝓝[>] 0) (𝓝 2) := by
    refine (hab.comp he).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    dsimp only [Function.comp_def]
    simp_rw [point_eq_pow]
    rw [← (pair_series hv (Real.exp_nonneg (-t))
      (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht))).2]
    ring
  have hd : HasDerivAt (fun t : ℝ => 1 - Real.exp (-t)) 1 0 := by
    have hid := (hasDerivAt_id (0 : ℝ)).neg
    have hexp := (Real.hasDerivAt_exp (-(0 : ℝ))).comp 0 hid
    simpa [Function.comp_def] using hexp.const_sub (1 : ℝ)
  have hr : Tendsto (fun t : ℝ => (1-Real.exp (-t)) / t) (𝓝[>] 0) (𝓝 1) := by
    simpa only [zero_add, neg_zero, Real.exp_zero, sub_self, sub_zero, smul_eq_mul, div_eq_mul_inv,
      mul_comm] using hd.tendsto_slope_zero_right
  have hsq : Tendsto (fun t : ℝ => t * (∑' i : ℕ, point v t i)^2) (𝓝[>] 0) (𝓝 2) := by
    have h := hs.div hr (one_ne_zero : (1 : ℝ) ≠ 0)
    rw [div_one] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < t at ht
    change (1-Real.exp (-t)) * (∑' i : ℕ, point v t i)^2 / ((1-Real.exp (-t)) / t) = _
    have hne : 1-Real.exp (-t) ≠ 0 :=
      ne_of_gt (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)))
    field_simp
  refine (Real.continuous_sqrt.continuousAt.tendsto.comp hsq).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  dsimp only [Function.comp_def]
  rw [Real.sqrt_mul ht.le, Real.sqrt_sq (tsum_nonneg fun i => (point_pos v t i).le)]

private noncomputable def gauss (x : ℝ) : ℝ := Real.exp (-x^2)

private lemma gauss_pos (x : ℝ) : 0 < gauss x := Real.exp_pos _

private lemma gauss_mem (x : ℝ) : gauss x ∈ Icc (0 : ℝ) 1 :=
  ⟨(gauss_pos x).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))⟩

private lemma continuous_gauss : Continuous gauss := by unfold gauss; fun_prop

private lemma integrable_gauss :
    Integrable gauss ((volume : Measure ℝ).restrict (Ioi 0)) := by
  have h := integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 by norm_num)
  change IntegrableOn (fun x : ℝ => Real.exp (-x^2)) (Ioi 0)
  simpa only [one_mul, neg_mul] using h.integrableOn (s := Ioi (0 : ℝ))

private noncomputable def gaussianConstant : ℝ := 2 * Real.sqrt 2 / Real.sqrt Real.pi

private lemma gaussianConstant_pos : 0 < gaussianConstant := by
  unfold gaussianConstant
  exact div_pos (by positivity) (Real.sqrt_pos.mpr Real.pi_pos)

private noncomputable def testSum (v : ℕ → ℕ) (t : ℝ) (f : ℝ → ℝ) : ℝ :=
  Real.sqrt t * ∑' i : ℕ, point v t i * f (point v t i)

private noncomputable def testIntegral (f : ℝ → ℝ) : ℝ :=
  gaussianConstant * ∫ x in Ioi (0 : ℝ), gauss x * f (gauss x)

private lemma abs_bound_on_unit {f : ℝ → ℝ} (hf : Continuous f) :
    ∃ C : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image (K := Icc (0 : ℝ) 1) hf.abs.continuousOn
  exact ⟨C, fun x hx => hC (mem_image_of_mem _ hx)⟩

private lemma summable_weighted {v : ℕ → ℕ} (hv : ∀ i, i < v i) {t : ℝ} (ht : 0 < t)
    {f : ℝ → ℝ} {C : ℝ} (hf : ∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ C) :
    Summable (fun i => point v t i * f (point v t i)) := by
  refine ((summable_point hv ht).mul_right C).of_norm_bounded fun i => ?_
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (point_pos v t i).le]
  exact mul_le_mul_of_nonneg_left (hf _ (point_mem v ht.le i)) (point_pos v t i).le

private lemma summable_continuous_test {v : ℕ → ℕ} (hv : ∀ i, i < v i) {t : ℝ} (ht : 0 < t)
    {f : ℝ → ℝ} (hf : Continuous f) :
    Summable (fun i => point v t i * f (point v t i)) :=
  let ⟨_, hC⟩ := abs_bound_on_unit hf
  summable_weighted hv ht hC

private lemma integrable_continuous_test {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun x => gauss x * f (gauss x)) ((volume : Measure ℝ).restrict (Ioi 0)) := by
  obtain ⟨C, hC⟩ := abs_bound_on_unit hf
  refine (integrable_gauss.mul_const C).mono'
    (continuous_gauss.mul (hf.comp continuous_gauss)).aestronglyMeasurable ?_
  exact ae_of_all _ fun x => by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (gauss_pos x).le]
    exact mul_le_mul_of_nonneg_left (hC _ (gauss_mem x)) (gauss_pos x).le

private lemma tendsto_pos_scale {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ => c*t) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa only [id_eq, mul_zero] using
      (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul c |>.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_pos hc ht

private lemma testIntegral_power (k : ℕ) :
    testIntegral (fun z => z^k) = Real.sqrt 2 / Real.sqrt ((k : ℝ)+1) := by
  have hfun (x : ℝ) : gauss x * gauss x^k = Real.exp (-((k : ℝ)+1) * x^2) := by
    rw [← pow_succ', gauss, ← Real.exp_nat_mul, Nat.cast_succ]
    congr 1
    ring
  simp only [testIntegral, hfun, integral_gaussian_Ioi]
  rw [Real.sqrt_div Real.pi_pos.le]
  unfold gaussianConstant
  have hpi := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hk : Real.sqrt ((k : ℝ)+1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp

private lemma tendsto_test_power {v : ℕ → ℕ}
    (h : Tendsto (fun t : ℝ => Real.sqrt t * ∑' i : ℕ, point v t i) (𝓝[>] 0) (𝓝 (Real.sqrt 2)))
    (k : ℕ) :
    Tendsto (fun t : ℝ => testSum v t (fun z => z^k)) (𝓝[>] 0)
      (𝓝 (testIntegral (fun z => z^k))) := by
  rw [testIntegral_power]
  have hk : 0 < (k : ℝ)+1 := by positivity
  refine ((h.comp (tendsto_pos_scale hk)).div_const (Real.sqrt ((k : ℝ)+1))).congr ?_
  intro t
  change (Real.sqrt (((k : ℝ)+1)*t) * ∑' i : ℕ, point v (((k : ℝ)+1)*t) i) /
    Real.sqrt ((k : ℝ)+1) = _
  have hp (i : ℕ) : point v (((k : ℝ)+1)*t) i = point v t i * (point v t i)^k := by
    rw [← pow_succ', point, point, ← Real.exp_nat_mul, Nat.cast_succ]
    congr 1
    ring
  simp only [testSum, hp, Real.sqrt_mul hk.le]
  have hne := (Real.sqrt_pos.mpr hk).ne'
  field_simp

private lemma tendsto_test_polynomial {v : ℕ → ℕ} (hv : ∀ i, i < v i)
    (h : Tendsto (fun t : ℝ => Real.sqrt t * ∑' i : ℕ, point v t i) (𝓝[>] 0) (𝓝 (Real.sqrt 2)))
    (p : Polynomial ℝ) :
    Tendsto (fun t : ℝ => testSum v t p.eval) (𝓝[>] 0) (𝓝 (testIntegral p.eval)) := by
  have he (z : ℝ) : z * p.eval z =
      ∑ k ∈ range (p.natDegree+1), p.coeff k * (z * z^k) := by
    rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hsum (t : ℝ) (ht : 0 < t) : testSum v t p.eval =
      ∑ k ∈ range (p.natDegree+1), p.coeff k * testSum v t (fun x => x^k) := by
    have hs : ∀ k ∈ range (p.natDegree+1),
        Summable (fun i : ℕ => p.coeff k * (point v t i * (point v t i)^k)) :=
      fun k _ => (summable_continuous_test hv ht (continuous_id.pow k)).mul_left _
    simp_rw [testSum, he, Summable.tsum_finsetSum hs, tsum_mul_left, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hint : testIntegral p.eval =
      ∑ k ∈ range (p.natDegree+1), p.coeff k * testIntegral (fun x => x^k) := by
    have hi : ∀ k ∈ range (p.natDegree+1),
        Integrable (fun x => p.coeff k * (gauss x * gauss x^k))
          ((volume : Measure ℝ).restrict (Ioi 0)) :=
      fun k _ => (integrable_continuous_test (continuous_id.pow k)).const_mul _
    simp_rw [testIntegral, he, integral_finsetSum _ hi, integral_const_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hint]
  refine (tendsto_finsetSum _ fun k _ => (tendsto_test_power h k).const_mul (p.coeff k)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (hsum t ht).symm

private lemma testSum_close {v : ℕ → ℕ} (hv : ∀ i, i < v i) {t : ℝ} (ht : 0 < t)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {δ : ℝ}
    (hδ : ∀ z ∈ Icc (0 : ℝ) 1, |f z - g z| ≤ δ) :
    |testSum v t f - testSum v t g| ≤ δ * (Real.sqrt t * ∑' i : ℕ, point v t i) := by
  let a := point v t
  have hf' := summable_continuous_test hv ht hf
  have hg' := summable_continuous_test hv ht hg
  have hs : Summable (fun i => a i * (f (a i) - g (a i))) :=
    summable_continuous_test hv ht (hf.sub hg)
  have he : |∑' i, a i * (f (a i) - g (a i))| ≤ ∑' i, |a i * (f (a i) - g (a i))| := by
    simpa only [Real.norm_eq_abs] using
      (norm_tsum_le_tsum_norm (f := fun i => a i * (f (a i) - g (a i)))
        (by simpa only [Real.norm_eq_abs] using hs.abs))
  have hb : (∑' i, |a i * (f (a i) - g (a i))|) ≤ ∑' i, a i * δ := by
    apply Summable.tsum_le_tsum _ hs.abs ((summable_point hv ht).mul_right _)
    intro i
    rw [abs_mul, abs_of_nonneg (point_pos v t i).le]
    exact mul_le_mul_of_nonneg_left (hδ _ (point_mem v ht.le i)) (point_pos v t i).le
  unfold testSum
  rw [← mul_sub, ← Summable.tsum_sub hf' hg', abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  simp_rw [← mul_sub]
  calc
    _ ≤ Real.sqrt t * (∑' i, a i * δ) :=
      mul_le_mul_of_nonneg_left (he.trans hb) (Real.sqrt_nonneg _)
    _ = _ := by rw [tsum_mul_right]; dsimp only [a]; ring

private lemma testIntegral_one : testIntegral (fun _ => 1) = Real.sqrt 2 := by
  simpa only [pow_zero, Nat.cast_zero, zero_add, Real.sqrt_one, div_one] using testIntegral_power 0

private lemma testIntegral_close {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {δ : ℝ}
    (hδ : ∀ z ∈ Icc (0 : ℝ) 1, |f z - g z| ≤ δ) :
    |testIntegral f - testIntegral g| ≤ δ * Real.sqrt 2 := by
  have he : |∫ x in Ioi (0 : ℝ), gauss x * (f (gauss x) - g (gauss x))| ≤
      ∫ x in Ioi (0 : ℝ), gauss x * δ := by
    refine abs_integral_le_integral_abs.trans ?_
    apply integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
      (integrable_gauss.mul_const δ)
    exact ae_of_all _ fun x => by
      change |gauss x * (f (gauss x) - g (gauss x))| ≤ gauss x * δ
      rw [abs_mul, abs_of_nonneg (gauss_pos x).le]
      exact mul_le_mul_of_nonneg_left (hδ _ (gauss_mem x)) (gauss_pos x).le
  unfold testIntegral
  rw [← mul_sub, ← integral_sub (integrable_continuous_test hf) (integrable_continuous_test hg),
    abs_mul, abs_of_nonneg gaussianConstant_pos.le]
  simp_rw [← mul_sub]
  calc
    _ ≤ gaussianConstant * ∫ x in Ioi (0 : ℝ), gauss x * δ :=
      mul_le_mul_of_nonneg_left he gaussianConstant_pos.le
    _ = δ * testIntegral (fun _ => 1) := by
      rw [testIntegral, integral_mul_const]
      simp only [mul_one]
      ring
    _ = _ := by rw [testIntegral_one]

/-- Weierstrass approximation extends the convergence of monomial tests to continuous tests. -/
private lemma tendsto_test_continuous {v : ℕ → ℕ} (hv : ∀ i, i < v i)
    (h : Tendsto (fun t : ℝ => Real.sqrt t * ∑' i : ℕ, point v t i) (𝓝[>] 0) (𝓝 (Real.sqrt 2)))
    {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun t : ℝ => testSum v t f) (𝓝[>] 0) (𝓝 (testIntegral f)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε / (3 * (Real.sqrt 2 + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδeq : δ * (Real.sqrt 2+1) = ε/3 := by
    dsimp [δ]
    field_simp [show Real.sqrt 2+1 ≠ 0 by positivity]
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f hf.continuousOn δ hδ
  have hbound : ∀ z ∈ Icc (0 : ℝ) 1, |f z - p.eval z| ≤ δ :=
    fun z hz => (abs_sub_comm _ _).trans_le (hp z hz).le
  have hpoly := Metric.tendsto_nhds.mp (tendsto_test_polynomial hv h p)
    (ε/3) (by positivity)
  have href : |testIntegral f - testIntegral p.eval| ≤ ε/3 :=
    (testIntegral_close hf p.continuous hbound).trans <|
      hδeq ▸ mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hδ.le
  filter_upwards [self_mem_nhdsWithin, hpoly, h.eventually_lt_const (lt_add_one (Real.sqrt 2))]
    with t ht hnear hmass
  rw [Real.dist_eq] at hnear ⊢
  have hsum : |testSum v t f - testSum v t p.eval| ≤ ε/3 :=
    (testSum_close hv ht hf p.continuous hbound).trans <|
      hδeq ▸ mul_le_mul_of_nonneg_left hmass.le hδ.le
  calc
    _ ≤ |testSum v t f - testSum v t p.eval| + |testSum v t p.eval - testIntegral f| :=
      abs_sub_le _ _ _
    _ ≤ |testSum v t f - testSum v t p.eval| +
          (|testSum v t p.eval - testIntegral p.eval| +
           |testIntegral p.eval - testIntegral f|) :=
      add_le_add_right (abs_sub_le _ _ _) _
    _ < ε := by rw [abs_sub_comm (testIntegral p.eval)]; linarith

private lemma gauss_le_gauss {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    gauss x ≤ gauss y ↔ y ≤ x := by
  rw [gauss, gauss, Real.exp_le_exp, neg_le_neg_iff, sq_le_sq₀ hy hx]

/-- These continuous tests equal the weighted indicator outside a transition interval. -/
private noncomputable def cutoffTest (a b z : ℝ) : ℝ :=
  max 0 (min 1 ((z - gauss b) / (gauss a - gauss b))) / max (gauss b) z

private lemma continuous_cutoffTest (a b : ℝ) : Continuous (cutoffTest a b) := by
  unfold cutoffTest
  refine Continuous.div (by fun_prop) (by fun_prop) fun z => ?_
  exact ne_of_gt ((gauss_pos b).trans_le (le_max_left _ _))

private lemma cutoffTest_bounds {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    {z : ℝ} (hz : 0 < z) :
    (0 ≤ z * cutoffTest a b z ∧ z * cutoffTest a b z ≤ 1) ∧
    (gauss a ≤ z → z * cutoffTest a b z = 1) ∧
    (z ≤ gauss b → z * cutoffTest a b z = 0) := by
  have hb : 0 ≤ b := ha.trans hab.le
  have hba : gauss b < gauss a :=
    lt_of_not_ge (fun h => hab.not_ge ((gauss_le_gauss ha hb).mp h))
  have hd : 0 < gauss a - gauss b := sub_pos.mpr hba
  let w := (z - gauss b) / (gauss a - gauss b)
  let c := max 0 (min 1 w)
  have hc : 0 ≤ c := le_max_left _ _
  have hc₁ : c ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hm : 0 < max (gauss b) z := hz.trans_le (le_max_right _ _)
  change (0 ≤ z * (c / max (gauss b) z) ∧ z * (c / max (gauss b) z) ≤ 1) ∧ _
  refine ⟨⟨mul_nonneg hz.le (div_nonneg hc hm.le), ?_⟩, ?_, ?_⟩
  · rw [← mul_div_assoc, div_le_one hm]
    calc
      z*c ≤ z*1 := mul_le_mul_of_nonneg_left hc₁ hz.le
      _ ≤ max (gauss b) z := by rw [mul_one]; exact le_max_right _ _
  · intro h
    have hw : 1 ≤ w := (one_le_div hd).mpr (sub_le_sub_right h _)
    have hc' : c = 1 := by simp [c, min_eq_left hw]
    change z * (c / max (gauss b) z) = 1
    rw [hc', max_eq_right (hba.le.trans h), mul_one_div, div_self hz.ne']
  · intro h
    have hw : w ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hd.le
    have hc' : c = 0 := max_eq_left ((min_le_right 1 w).trans hw)
    change z * (c / max (gauss b) z) = 0
    rw [hc', zero_div, mul_zero]

private lemma indicator_integrable_on_pos (a : ℝ) :
    Integrable ((Iic a).indicator (fun _ => (1 : ℝ))) ((volume : Measure ℝ).restrict (Ioi 0)) := by
  rw [integrable_indicator_iff measurableSet_Iic]
  refine integrableOn_const ?_
  rw [Measure.restrict_apply measurableSet_Iic, Iic_inter_Ioi, Real.volume_Ioc]
  exact ENNReal.ofReal_ne_top

private lemma integral_indicator_on_pos {a : ℝ} (ha : 0 ≤ a) :
    (∫ x in Ioi (0 : ℝ), (Iic a).indicator (fun _ => (1 : ℝ)) x) = a := by
  rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    Iic_inter_Ioi]
  simp [Real.volume_real_Ioc, ha]

private lemma testIntegral_cutoff_bounds {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    gaussianConstant * a ≤ testIntegral (cutoffTest a b) ∧
    testIntegral (cutoffTest a b) ≤ gaussianConstant * b := by
  have hb : 0 ≤ b := ha.trans hab.le
  have hi := integrable_continuous_test (continuous_cutoffTest a b)
  constructor
  · unfold testIntegral
    apply mul_le_mul_of_nonneg_left _ gaussianConstant_pos.le
    conv_lhs => rw [← integral_indicator_on_pos ha]
    apply integral_mono_ae (indicator_integrable_on_pos a) hi
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    change 0 < x at hx
    change (Iic a).indicator (fun _ => (1 : ℝ)) x ≤ gauss x * cutoffTest a b (gauss x)
    have h := cutoffTest_bounds ha hab (gauss_pos x)
    by_cases hxa : x ∈ Iic a
    · rw [indicator_of_mem hxa, h.2.1 ((gauss_le_gauss ha hx.le).mpr (mem_Iic.mp hxa))]
    · rw [indicator_of_notMem hxa]
      exact h.1.1
  · unfold testIntegral
    apply mul_le_mul_of_nonneg_left _ gaussianConstant_pos.le
    conv_rhs => rw [← integral_indicator_on_pos hb]
    apply integral_mono_ae hi (indicator_integrable_on_pos b)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    change 0 < x at hx
    change gauss x * cutoffTest a b (gauss x) ≤ (Iic b).indicator (fun _ => (1 : ℝ)) x
    have h := cutoffTest_bounds ha hab (gauss_pos x)
    by_cases hxb : x ∈ Iic b
    · rw [indicator_of_mem hxb]
      exact h.1.2
    · rw [indicator_of_notMem hxb,
        h.2.2 ((gauss_le_gauss hx.le hb).mpr (le_of_not_ge (hxb ∘ mem_Iic.mpr)))]

private lemma testSum_cutoff_bounds {v : ℕ → ℕ} (hv : ∀ i, i < v i) (hm : StrictMono v)
    {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (n : ℕ) :
    let t := (v n : ℝ)⁻¹
    testSum v t (cutoffTest (1-δ) 1) ≤ Real.sqrt t * ((n : ℝ)+1) ∧
    Real.sqrt t * ((n : ℝ)+1) ≤ testSum v t (cutoffTest 1 (1+δ)) := by
  intro t
  have hn : 0 < (v n : ℝ) := by
    exact_mod_cast (show 0 < v n by have := hv n; omega)
  have ht : 0 < t := inv_pos.mpr hn
  have hpoint (i : ℕ) : gauss 1 ≤ point v t i ↔ i ≤ n := by
    have he : t * (v i : ℝ) = (v i : ℝ) / (v n : ℝ) := by
      dsimp [t]
      rw [div_eq_mul_inv, mul_comm]
    rw [gauss, one_pow, point, Real.exp_le_exp, neg_mul, neg_le_neg_iff, he, div_le_one hn,
      Nat.cast_le, hm.le_iff_le]
  let e (i : ℕ) : ℝ := if i ≤ n then 1 else 0
  have he (i : ℕ) (hi : i ∉ range (n+1)) : e i = 0 := by
    rw [Finset.mem_range, Nat.lt_succ_iff] at hi
    exact if_neg hi
  have hsum : (∑' i : ℕ, e i) = (n : ℝ)+1 := by
    rw [tsum_eq_sum he]
    calc
      _ = ∑ _i ∈ range (n+1), (1 : ℝ) :=
        Finset.sum_congr rfl fun i hi => if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      _ = _ := by simp
  have hs : Summable e := summable_of_ne_finset_zero he
  rw [← hsum]
  constructor
  · apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    refine Summable.tsum_le_tsum ?_ (summable_continuous_test hv ht (continuous_cutoffTest _ _)) hs
    intro i
    have h := cutoffTest_bounds (show 0 ≤ 1-δ by linarith) (show 1-δ < 1 by linarith)
      (point_pos v t i)
    by_cases hi : i ≤ n
    · rw [show e i = 1 by exact if_pos hi]
      exact h.1.2
    · rw [show e i = 0 by exact if_neg hi,
        h.2.2 (le_of_not_ge (fun hp => hi ((hpoint i).mp hp)))]
  · apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    refine Summable.tsum_le_tsum ?_ hs (summable_continuous_test hv ht (continuous_cutoffTest _ _))
    intro i
    have h := cutoffTest_bounds (zero_le_one : (0 : ℝ) ≤ 1) (lt_add_of_pos_right _ hδ)
      (point_pos v t i)
    by_cases hi : i ≤ n
    · rw [show e i = 1 by exact if_pos hi, h.2.1 ((hpoint i).mpr hi)]
    · rw [show e i = 0 by exact if_neg hi]
      exact h.1.1

/-- Continuous upper and lower bounds on the cutoff recover the counting asymptotic. -/
private lemma tendsto_normalized_count {v : ℕ → ℕ} (hv : ∀ i, i < v i) (hm : StrictMono v)
    (h : Tendsto (fun t : ℝ => Real.sqrt t * ∑' i : ℕ, point v t i) (𝓝[>] 0) (𝓝 (Real.sqrt 2))) :
    Tendsto (fun n : ℕ => Real.sqrt ((v n : ℝ)⁻¹) * ((n : ℝ)+1)) atTop
      (𝓝 gaussianConstant) := by
  have hvtop : Tendsto (fun n : ℕ => (v n : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n => by exact_mod_cast (hv n).le) tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ => (v n : ℝ)⁻¹) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_inv_atTop_nhdsGT_zero.comp hvtop
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := min (1/2 : ℝ) (ε / (2 * gaussianConstant))
  have hδ : 0 < δ := lt_min (by norm_num)
    (div_pos hε (mul_pos (by norm_num) gaussianConstant_pos))
  have hδ₁ : δ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hδε : gaussianConstant * δ ≤ ε/2 := by
    calc
      _ ≤ gaussianConstant * (ε / (2 * gaussianConstant)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) gaussianConstant_pos.le
      _ = _ := by field_simp [gaussianConstant_pos.ne']
  let lo := cutoffTest (1-δ) 1
  let hi := cutoffTest 1 (1+δ)
  have hlo : gaussianConstant - ε < testIntegral lo :=
    (show gaussianConstant-ε < gaussianConstant*(1-δ) by nlinarith).trans_le
      (testIntegral_cutoff_bounds (by linarith) (show 1-δ < 1 by linarith)).1
  have hhi : testIntegral hi < gaussianConstant + ε :=
    (testIntegral_cutoff_bounds zero_le_one (show 1 < 1+δ by linarith)).2.trans_lt
      (show gaussianConstant*(1+δ) < gaussianConstant+ε by nlinarith)
  have hl := ((tendsto_test_continuous hv h (continuous_cutoffTest (1-δ) 1)).comp ht)
    |>.eventually_const_lt hlo
  have hu := ((tendsto_test_continuous hv h (continuous_cutoffTest 1 (1+δ))).comp ht)
    |>.eventually_lt_const hhi
  filter_upwards [hl, hu] with n hn hm'
  have hb := testSum_cutoff_bounds hv hm hδ hδ₁ n
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hn.trans_le hb.1], by linarith [hb.2.trans_lt hm']⟩

private lemma gaussianConstant_sq : gaussianConstant^2 = 8 / Real.pi := by
  rw [gaussianConstant, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    Real.sq_sqrt Real.pi_pos.le]
  norm_num

private lemma tendsto_quadratic_of_count {v : ℕ → ℕ} (hv : ∀ i, i < v i)
    (h : Tendsto (fun n : ℕ => Real.sqrt ((v n : ℝ)⁻¹) * ((n : ℝ)+1)) atTop
      (𝓝 gaussianConstant)) :
    Tendsto (fun n : ℕ => (v n : ℝ) / (Real.pi / 8 * ((n : ℝ)+1)^2)) atTop (𝓝 1) := by
  have hs : Tendsto (fun n : ℕ => ((n : ℝ)+1)^2 / (v n : ℝ)) atTop
      (𝓝 (gaussianConstant^2)) := by
    refine (h.pow 2).congr fun n => ?_
    rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr (Nat.cast_nonneg _)), div_eq_mul_inv, mul_comm]
  have hnz : gaussianConstant^2 ≠ 0 := pow_ne_zero _ gaussianConstant_pos.ne'
  have hr := (tendsto_const_nhds (x := gaussianConstant^2)).div hs hnz
  rw [div_self hnz] at hr
  refine hr.congr fun n => ?_
  change gaussianConstant^2 / (((n : ℝ)+1)^2 / (v n : ℝ)) = _
  rw [gaussianConstant_sq]
  have hn : (v n : ℝ) ≠ 0 := by
    exact_mod_cast (show v n ≠ 0 by have := hv n; omega)
  have hn' : (n : ℝ)+1 ≠ 0 := by positivity
  field_simp [Real.pi_pos.ne', hn, hn']

end OMA.OeisA390642

open OMA.OeisA390642 in
theorem OMA.solution : OMA.R_oeis_a390642_R1.H2 := by
  unfold OMA.R_oeis_a390642_R1.H2
  dsimp only
  intro u _ hu hgap hcontact
  let v (i : ℕ) := u (i+1)
  have hv (i : ℕ) : i < v i := (Nat.lt_succ_self i).trans_le (hu.id_le (i+1))
  have hm : StrictMono v := fun _ _ h => hu (Nat.add_lt_add_right h 1)
  have hc := ordered_limit_of_contact hv hm hgap hcontact
  have hq := tendsto_quadratic_of_count hv (tendsto_normalized_count hv hm (tendsto_laplace hv hc))
  have hne : ∀ᶠ n : ℕ in atTop, Real.pi / 8 * (n : ℝ)^2 ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    exact (mul_pos (div_pos Real.pi_pos (by norm_num)) (sq_pos_of_pos hn')).ne'
  apply (Asymptotics.isEquivalent_iff_tendsto_one hne).2
  change Tendsto (fun n : ℕ => (u n : ℝ) / (Real.pi / 8 * (n : ℝ)^2)) atTop (𝓝 1)
  rw [← tendsto_add_atTop_iff_nat 1]
  simpa only [Nat.cast_add, Nat.cast_one, v] using hq
