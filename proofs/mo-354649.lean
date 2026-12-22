import OMAStatements.S_mo_354649
import Mathlib

namespace OMA.W234
open OMA.S_mo_354649

noncomputable def G (c p q : ℝ) : ℝ := p * Real.log (1 + q / (c * p))

theorem child (c P D p q : ℝ) (hc : 0 < c) (hP : 0 < P) (hD : 0 < D) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    G c p q ≤ p * Real.log (D / (c * P)) -
      2 * P * (p / P - Real.sqrt (p / P) * Real.sqrt ((c * p + q) / D)) := by
  rcases hp.eq_or_lt with rfl | hp'
  · simp [G]
  · have hr : 0 < p / P := div_pos hp' hP
    have hs : 0 < (c * p + q) / D := div_pos (by positivity) hD
    set r := p / P with hrdef
    set s := (c * p + q) / D with hsdef
    have hsr : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
    have hss : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
    have e : 1 + q / (c * p) = D / (c * P) * ((Real.sqrt s / Real.sqrt r) ^ 2) := by
      rw [div_pow, Real.sq_sqrt hs.le, Real.sq_sqrt hr.le, hrdef, hsdef]
      field_simp
    have hlog : Real.log (1 + q / (c * p)) =
        Real.log (D / (c * P)) + 2 * Real.log (Real.sqrt s / Real.sqrt r) := by
      rw [e, Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast; ring
    have h1 : Real.log (Real.sqrt s / Real.sqrt r) ≤ Real.sqrt s / Real.sqrt r - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hss hsr)
    have h4 : P * r = p := by rw [hrdef]; field_simp
    have h5 : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr.le
    have h2 : p * (Real.sqrt s / Real.sqrt r) = P * (Real.sqrt r * Real.sqrt s) := by
      have h6 : p * (Real.sqrt s / Real.sqrt r) =
          P * (Real.sqrt r * Real.sqrt r) * (Real.sqrt s / Real.sqrt r) := by rw [h5, h4]
      rw [h6]; field_simp
    have h3 := mul_le_mul_of_nonneg_left h1 hp
    unfold G
    rw [hlog]
    linarith

set_option maxHeartbeats 2000000 in
theorem node (c P Q p0 p1 q0 q1 : ℝ) (hc : 0 < c) (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1)
    (hq0 : 0 ≤ q0) (hq1 : 0 ≤ q1) (hP : P = p0 + p1) (hQ : Q = q0 + q1) :
    G c p0 q0 + G c p1 q1 ≤ G c P Q ∧
    (c * P ≤ Q → G c p0 q0 + G c p1 q1 + P * (p0 / P - q0 / Q) ^ 2 / 16 ≤ G c P Q) := by
  have hP0 : 0 ≤ P := by linarith
  have hQ0 : 0 ≤ Q := by linarith
  rcases hP0.eq_or_lt with hPz | hPpos
  · have h0 : p0 = 0 := by linarith
    have h1 : p1 = 0 := by linarith
    simp [G, h0, h1, ← hPz]
  · have hD : 0 < c * P + Q := by positivity
    have hDdef : c * p0 + q0 + (c * p1 + q1) = c * P + Q := by rw [hP, hQ]; ring
    set D := c * P + Q with hDD
    have c0 := child c P D p0 q0 hc hPpos hD hp0 hq0
    have c1 := child c P D p1 q1 hc hPpos hD hp1 hq1
    have hG : G c P Q = P * Real.log (D / (c * P)) := by
      unfold G; congr 2; rw [hDD]; field_simp
    have hr0 : 0 ≤ p0 / P := div_nonneg hp0 hPpos.le
    have hr1 : 0 ≤ p1 / P := div_nonneg hp1 hPpos.le
    have hs0 : 0 ≤ (c * p0 + q0) / D := div_nonneg (by positivity) hD.le
    have hs1 : 0 ≤ (c * p1 + q1) / D := div_nonneg (by positivity) hD.le
    have hr : p0 / P + p1 / P = 1 := by rw [← add_div, ← hP, div_self hPpos.ne']
    have hs : (c * p0 + q0) / D + (c * p1 + q1) / D = 1 := by
      rw [← add_div, hDdef, div_self hD.ne']
    have ha0 := Real.mul_self_sqrt hr0
    have ha1 := Real.mul_self_sqrt hr1
    have hb0 := Real.mul_self_sqrt hs0
    have hb1 := Real.mul_self_sqrt hs1
    have hrs : p0 / P - (c * p0 + q0) / D = Q / D * (p0 / P - q0 / Q) ∨ Q = 0 := by
      by_cases hQz : Q = 0
      · exact Or.inr hQz
      · left; rw [hDD]; field_simp; ring
    set L := Real.log (D / (c * P)) with hL
    set r0 := p0 / P with hr0d
    set r1 := p1 / P with hr1d
    set s0 := (c * p0 + q0) / D with hs0d
    set s1 := (c * p1 + q1) / D with hs1d
    set a0 := Real.sqrt r0 with ha0d
    set a1 := Real.sqrt r1 with ha1d
    set b0 := Real.sqrt s0 with hb0d
    set b1 := Real.sqrt s1 with hb1d
    have hPL : P * L = p0 * L + p1 * L := by rw [← add_mul, ← hP]
    have hPr0 : P * r0 = p0 := by rw [hr0d]; field_simp
    have hPr1 : P * r1 = p1 := by rw [hr1d]; field_simp
    have hPs : P * s0 + P * s1 = P := by rw [← mul_add, hs, mul_one]
    have hPa0 : P * (a0 * a0) = p0 := by rw [ha0, hPr0]
    have hPa1 : P * (a1 * a1) = p1 := by rw [ha1, hPr1]
    have hPb0 : P * (b0 * b0) = P * s0 := by rw [hb0]
    have hPb1 : P * (b1 * b1) = P * s1 := by rw [hb1]
    have key : G c p0 q0 + G c p1 q1 + P * ((a0 - b0) ^ 2 + (a1 - b1) ^ 2) ≤ G c P Q := by
      rw [hG]
      have e : P * ((a0 - b0) ^ 2 + (a1 - b1) ^ 2) =
          P * (a0 * a0) + P * (a1 * a1) + P * (b0 * b0) + P * (b1 * b1)
            - 2 * P * (a0 * b0) - 2 * P * (a1 * b1) := by ring
      rw [e, hPa0, hPa1, hPb0, hPb1]
      have e0 : 2 * P * (r0 - a0 * b0) = 2 * (P * r0) - 2 * P * (a0 * b0) := by ring
      have e1 : 2 * P * (r1 - a1 * b1) = 2 * (P * r1) - 2 * P * (a1 * b1) := by ring
      rw [e0, hPr0] at c0
      rw [e1, hPr1] at c1
      linarith
    refine ⟨?_, fun hcPQ => ?_⟩
    · have : 0 ≤ P * ((a0 - b0) ^ 2 + (a1 - b1) ^ 2) := by positivity
      linarith
    · have hQpos : 0 < Q := lt_of_lt_of_le (mul_pos hc hPpos) hcPQ
      rcases hrs with hrs | hQz
      swap
      · exact absurd hQz hQpos.ne'
      set x := p0 / P - q0 / Q with hx
      set w := Q / D with hw
      have hw1 : 1 / 2 ≤ w := by
        rw [hw, le_div_iff₀ hD, hDD]; linarith
      have ha0n : 0 ≤ a0 := Real.sqrt_nonneg _
      have hb0n : 0 ≤ b0 := Real.sqrt_nonneg _
      have ha0le : a0 ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
      have hb0le : b0 ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
      have e1 : (w * x) ^ 2 = (a0 - b0) ^ 2 * (a0 + b0) ^ 2 := by
        rw [← hrs, ← ha0, ← hb0]; ring
      have e2 : (a0 + b0) ^ 2 ≤ 4 := by nlinarith
      have e3 : x ^ 2 / 4 ≤ (w * x) ^ 2 := by
        rw [mul_pow]
        have hw2 : 1 / 4 ≤ w ^ 2 := by nlinarith
        have := mul_le_mul_of_nonneg_right hw2 (sq_nonneg x)
        linarith
      have e4 : (w * x) ^ 2 ≤ 4 * (a0 - b0) ^ 2 := by
        rw [e1]
        have := mul_le_mul_of_nonneg_left e2 (sq_nonneg (a0 - b0))
        linarith
      have e5 : x ^ 2 / 16 ≤ (a0 - b0) ^ 2 + (a1 - b1) ^ 2 := by
        have := sq_nonneg (a1 - b1); linarith
      have e6 := mul_le_mul_of_nonneg_left e5 hPpos.le
      have e7 : P * x ^ 2 / 16 = P * (x ^ 2 / 16) := by ring
      rw [e7]
      linarith

def lev : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n + 1 => (lev n).image (fun x => x ++ [false]) ∪ (lev n).image (fun x => x ++ [true])

theorem sum_lev_succ (h : List Bool → ℝ) (n : ℕ) :
    ∑ x ∈ lev (n + 1), h x = ∑ x ∈ lev n, (h (x ++ [false]) + h (x ++ [true])) := by
  have disj : Disjoint ((lev n).image (fun x => x ++ [false]))
      ((lev n).image (fun x => x ++ [true])) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, -, hy⟩ := Finset.mem_image.mp hb
    have := (List.append_inj' hy rfl).2
    simp at this
  have inj : ∀ b : Bool, ∀ x ∈ lev n, ∀ y ∈ lev n, x ++ [b] = y ++ [b] → x = y :=
    fun b x _ y _ hxy => List.append_cancel_right hxy
  rw [lev, Finset.sum_union disj, Finset.sum_image (inj false), Finset.sum_image (inj true),
    ← Finset.sum_add_distrib]

theorem mem_lev (x : List Bool) : x ∈ lev x.length := by
  induction x using List.reverseRecOn with
  | nil => simp [lev]
  | append_singleton l a ih =>
    rw [List.length_append, List.length_singleton, lev, Finset.mem_union]
    cases a
    · exact Or.inl (Finset.mem_image.mpr ⟨l, ih, rfl⟩)
    · exact Or.inr (Finset.mem_image.mpr ⟨l, ih, rfl⟩)

theorem bound_small (c : ℝ) (hc : 0 < c) (hc2 : c < 1 / 2) : Bound 32 c := by
  classical
  intro P Q T hP hQ hT
  set F : List Bool → ℝ := fun x => if x ∈ T then term P Q x else 0 with hF
  set g : List Bool → ℝ := fun x => G c (P x) (Q x) with hg
  have ht0 : ∀ x, 0 ≤ term P Q x := fun x => mul_nonneg (hP.2.1 x) (sq_nonneg _)
  have hF0 : ∀ x, 0 ≤ F x := by
    intro x; simp only [hF]; split_ifs
    · exact ht0 x
    · exact le_refl _
  have hg0 : ∀ x, 0 ≤ g x := by
    intro x
    refine mul_nonneg (hP.2.1 x) (Real.log_nonneg ?_)
    have : 0 ≤ Q x / (c * P x) := div_nonneg (hQ.2.1 x) (mul_nonneg hc.le (hP.2.1 x))
    linarith
  have step : ∀ x, g (x ++ [false]) + g (x ++ [true]) + F x / 16 ≤ g x := by
    intro x
    obtain ⟨n1, n2⟩ := node c (P x) (Q x) (P (x ++ [false])) (P (x ++ [true]))
      (Q (x ++ [false])) (Q (x ++ [true])) hc (hP.2.1 _) (hP.2.1 _) (hQ.2.1 _) (hQ.2.1 _)
      (hP.2.2 x) (hQ.2.2 x)
    by_cases hx : x ∈ T
    · simp only [hF, hg, if_pos hx]
      have := n2 (hT x hx).1
      unfold term
      linarith
    · simp only [hF, hg, if_neg hx]
      linarith
  have lvl : ∀ n, ∑ x ∈ lev (n + 1), g x + (∑ x ∈ lev n, F x) / 16 ≤ ∑ x ∈ lev n, g x := by
    intro n
    rw [sum_lev_succ, Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun x _ => step x
  have tele : ∀ N, ∑ m ∈ Finset.range N, ∑ x ∈ lev m, F x ≤ 16 * (g [] - ∑ x ∈ lev N, g x) := by
    intro N
    induction N with
    | zero => simp [lev]
    | succ N ih => rw [Finset.sum_range_succ]; linarith [lvl N]
  have hg1 : g [] ≤ 2 * (-Real.log c) := by
    simp only [hg, G]
    rw [hP.1, hQ.1, mul_one, one_mul, one_div]
    have hi : 0 < c⁻¹ := inv_pos.mpr hc
    have hci : c * c⁻¹ = 1 := mul_inv_cancel₀ hc.ne'
    have hi2 : 2 < c⁻¹ := by nlinarith
    have : Real.log (1 + c⁻¹) ≤ Real.log (c⁻¹ ^ 2) :=
      Real.log_le_log (by positivity) (by nlinarith)
    rw [Real.log_pow, Real.log_inv] at this
    push_cast at this
    linarith
  have fin : ∀ u : Finset (List Bool), ∑ x ∈ u, F x ≤ 32 * (-Real.log c) := by
    intro u
    have hmaps : ∀ x ∈ u, x.length ∈ Finset.range (u.sup List.length + 1) :=
      fun x hx => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hx))
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have h1 : ∑ m ∈ Finset.range (u.sup List.length + 1), ∑ x ∈ u with x.length = m, F x ≤
        ∑ m ∈ Finset.range (u.sup List.length + 1), ∑ x ∈ lev m, F x := by
      refine Finset.sum_le_sum fun m _ => Finset.sum_le_sum_of_subset_of_nonneg ?_
        (fun x _ _ => hF0 x)
      intro x hx
      rw [Finset.mem_filter] at hx
      rw [← hx.2]; exact mem_lev x
    have h2 := tele (u.sup List.length + 1)
    have h3 : 0 ≤ ∑ x ∈ lev (u.sup List.length + 1), g x := Finset.sum_nonneg fun x _ => hg0 x
    linarith
  have fin2 : ∀ u : Finset T, ∑ x ∈ u, term P Q x ≤ 32 * (-Real.log c) := by
    intro u
    have e1 : ∑ x ∈ u, term P Q x = ∑ x ∈ u, F x :=
      Finset.sum_congr rfl fun x _ => by simp [hF, x.2]
    have e2 : ∑ x ∈ u, F x = ∑ y ∈ u.map (Function.Embedding.subtype _), F y :=
      (Finset.sum_map u (Function.Embedding.subtype _) F).symm
    rw [e1, e2]; exact fin _
  exact ⟨summable_of_sum_le (fun x => ht0 x) fin2, Real.tsum_le_of_sum_le (fun x => ht0 x) fin2⟩

noncomputable def P0 (x : List Bool) : ℝ := if x.all (fun b => !b) then 1 else 0
noncomputable def Q0 (x : List Bool) : ℝ := if x.all (fun b => b) then 1 else 0

theorem tP0 : IsTreeMeasure P0 :=
  ⟨by simp [P0], fun x => by unfold P0; split_ifs <;> norm_num, fun x => by simp [P0]⟩
theorem tQ0 : IsTreeMeasure Q0 :=
  ⟨by simp [Q0], fun x => by unfold Q0; split_ifs <;> norm_num, fun x => by simp [Q0]⟩

theorem not_unif : ¬ (∃ C : ℝ, ∀ c : ℝ, 0 < c → c < 1 → Bound C c) := by
  rintro ⟨C, hC⟩
  have key : ∀ c : ℝ, 0 < c → c < 1 → 1 ≤ C * (-Real.log c) := by
    intro c h0 h1
    obtain ⟨hs, hb⟩ := hC c h0 h1 P0 Q0 {[]} tP0 tQ0 (by
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      simp [P0, Q0]; exact h1.le)
    have h2 := hs.le_tsum ⟨[], rfl⟩ (fun j _ => mul_nonneg (tP0.2.1 _) (sq_nonneg _))
    have e : term P0 Q0 [] = 1 := by simp [term, P0, Q0]
    simp only [e] at h2
    linarith
  by_cases hCpos : C ≤ 0
  · have h := key (1 / 2) (by norm_num) (by norm_num)
    have hl : Real.log (1 / 2) < 0 := Real.log_neg (by norm_num) (by norm_num)
    nlinarith
  · have hCpos : 0 < C := lt_of_not_ge hCpos
    have h := key (Real.exp (-(1 / (2 * C)))) (Real.exp_pos _)
      (by
        have h0 : 0 < 1 / (2 * C) := by positivity
        have := Real.exp_lt_exp.mpr (show -(1 / (2 * C)) < 0 by linarith)
        rwa [Real.exp_zero] at this)
    rw [Real.log_exp, neg_neg] at h
    have : C * (1 / (2 * C)) = 1 / 2 := by field_simp
    linarith

end OMA.W234

theorem OMA.solution : type_of% @OMA.S_mo_354649.main :=
  ⟨⟨32, 1 / 2, by norm_num, fun c h0 h1 => OMA.W234.bound_small c h0 h1⟩, OMA.W234.not_unif⟩
