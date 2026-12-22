import OMAReductions.R_opg_bounding_the_chromatic_number_of_triangle_free_graphs_with_fixed_maximum_degree_R2
import Mathlib

/-!
# Degrees 89 through 92 by a retuned occupancy price

The parent step asks for `(p+2)`-colorings of triangle-free `2p`-regular
graphs for `4 ≤ p ≤ 46`. We settle `p = 45` and `p = 46`, so the
target bound `⌈Δ/2⌉ + 2` now holds for every maximum degree
`Δ ≥ 89` (and `Δ ≤ 5`).

The proof reuses the conditional occupancy machinery of the parent
(resampling, negative dependence of missing colors, extension counts),
but with a new score function
`R n = min 2.96 (min (0.56 + 7.75·0.31ⁿ) (min (0.55 + 4.39·0.55ⁿ) (0.55 + 3.71·0.65ⁿ)))`,
price `0.31` instead of `0.325`, tangent cap `2.96` instead of `3`,
and a new affine envelope with multiplier `0.0564`. The envelope is
certified by convex chords on seven intervals, rational endpoint
checks with a twelve term Taylor sum, and six verified upper bounds
for `exp t`. The result is a coloring from arbitrary correspondence
lists of size `q ∈ {47, 48}` whenever every degree is at most `2q - 4`.

What remains is `p = 4` (degree 8) and the range `5 ≤ p ≤ 44`.
-/

namespace OMA.R_opg_bounding_the_chromatic_number_of_triangle_free_graphs_with_fixed_maximum_degree_R2_H2_R1

open Finset Function SimpleGraph
open OMA.R_opg_bounding_the_chromatic_number_of_triangle_free_graphs_with_fixed_maximum_degree_R2
noncomputable section

variable {V C : Type} [DecidableEq V] [DecidableEq C]

section Scores
variable (R : ℕ → ℝ) (hR : ∀ n, R n = min 2.96 (min (0.56 + 7.75 * (0.31 : ℝ)^n)
  (min (0.55 + 4.39 * (0.55 : ℝ)^n) (0.55 + 3.71 * (0.65 : ℝ)^n))))

include hR in
lemma k_floor (n : ℕ) : 0.55 ≤ R n := by
  rw [hR]
  refine le_min (by norm_num) (le_min ?_ (le_min ?_ ?_)) <;>
    linarith [show (0 : ℝ) ≤ (0.31 : ℝ)^n by positivity, show (0 : ℝ) ≤ (0.55 : ℝ)^n by positivity,
      show (0 : ℝ) ≤ (0.65 : ℝ)^n by positivity]

include hR in
lemma k_one : R 1 = 2.96 := by
  rw [hR]
  norm_num [min_def]

include hR in
lemma k_factor (n : ℕ) (hn : 2 ≤ n) :
    let p := (n : ℝ)⁻¹
    Real.exp (-(p + R n * p^2)) ≤ 1 - p := by
  intro p
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
  by_cases hn9 : n < 9
  · have hn0 : 0 ≤ p := by dsimp [p]; positivity
    have hn1 : p ≤ 1 := by
      exact inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ n by omega))
    have hs : 0 ≤ R n := by linarith [k_floor R hR n]
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (Real.sum_le_exp_of_nonneg (show 0 ≤ p + R n * p^2 by positivity) 8)
      (sub_nonneg.mpr hn1))
    rw [hR]
    dsimp only [p]
    interval_cases n <;> norm_num [Finset.sum_range_succ, Nat.factorial, min_def]
  have hn' : 9 ≤ (n : ℝ) := by exact_mod_cast (show 9 ≤ n by omega)
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hs : p ≤ 1/9 := by
    dsimp only [p]
    rw [inv_eq_one_div, one_div_le_one_div (by linarith : (0 : ℝ) < n) (by norm_num)]
    exact hn'
  have hsq : p^2 ≤ 1/81 := by nlinarith
  have hcube : p^3 ≤ 1/729 := by
    nlinarith [mul_le_mul_of_nonneg_left hsq hp]
  have hquart : p^4 ≤ 1/6561 := by
    nlinarith [mul_le_mul_of_nonneg_left hcube hp]
  have hw : 0 ≤ 0.05 - p/3 - (0.55/2 + 1/6)*p^2 - (0.55/3)*p^3 - (0.55/6)*p^4 := by
    linarith
  have h3 : 1 + p + p^2/2 + p^3/6 ≤ Real.exp p := by
    have h := Real.sum_le_exp_of_nonneg hp 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have he : (1+p+p^2/2+p^3/6) * (1 + 0.55*p^2) ≤ Real.exp (p + R n*p^2) := by
    rw [Real.exp_add]
    apply mul_le_mul h3 _ (by positivity) (Real.exp_pos _).le
    apply le_trans _ (Real.add_one_le_exp _)
    linarith [mul_le_mul_of_nonneg_right (k_floor R hR n) (sq_nonneg p)]
  apply le_trans _ (mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ 1-p))
  nlinarith [mul_nonneg (sq_nonneg p) hw]

include hR in
lemma k_tangent {I : Type} (N : Finset I) (p : I → ℝ) (l : I → ℕ) (t : ℝ)
    (ht : t ≤ 2.96) (hp : ∀ i ∈ N, 0 < l i ∧ (p i = 0 ∨ p i = (l i : ℝ)⁻¹)) :
    1 + t - (∑ i ∈ N, (p i + R (l i) * (p i)^2)) ≤
      Real.exp t * ∏ i ∈ N, (1 - p i) := by
  have hn (j : I) (hj : j ∈ N) : 0 ≤ p j + R (l j)*(p j)^2 := by
    have hp' : 0 ≤ p j := by
      rcases (hp j hj).2 with h|h
      · exact h.ge
      · rw [h]; positivity
    have hR' : 0 ≤ R (l j) := by linarith [k_floor R hR (l j)]
    positivity
  by_cases h : ∃ i ∈ N, l i = 1 ∧ p i = 1
  · obtain ⟨i, hi, hi1, hi2⟩ := h
    rw [prod_eq_zero hi (by rw [hi2, sub_self]), mul_zero]
    have hsum := single_le_sum hn hi
    rw [hi1, hi2, k_one R hR] at hsum
    norm_num at hsum
    linarith
  have hs (i : I) (hi : i ∈ N) :
      Real.exp (-(p i + R (l i)*(p i)^2)) ≤ 1 - p i := by
    obtain ⟨hl, h0|h0⟩ := hp i hi
    · simp [h0]
    have hni : l i ≠ 1 := by
      intro e
      exact h ⟨i,hi,e,by rw [h0,e]; norm_num⟩
    rw [h0]
    exact k_factor R hR _ (by omega)
  calc
    _ ≤ Real.exp (t + ∑ i ∈ N, -(p i + R (l i)*(p i)^2)) := by
      apply le_trans _ (Real.add_one_le_exp _)
      rw [Finset.sum_neg_distrib]
      linarith
    _ = Real.exp t * ∏ i ∈ N, Real.exp (-(p i + R (l i)*(p i)^2)) := by
      rw [Real.exp_add, Real.exp_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) hs) (Real.exp_pos _).le

include hR in
lemma k_one_price (B L : Finset C) (a : C → C) (ha : Injective a) (hL : L.Nonempty) :
    let p (c : C) := if a c ∈ L then (L.card : ℝ)⁻¹ else 0
    (∑ c ∈ B, (p c + R L.card * (p c)^2)) ≤
      1 + R L.card * (L.card : ℝ)⁻¹ := by
  intro p
  let r := (L.card : ℝ)⁻¹
  let z := r + R L.card * r^2
  have hp : (0 : ℝ) < L.card := by exact_mod_cast card_pos.mpr hL
  have hz : 0 ≤ z := by
    have : 0 ≤ R L.card := by linarith [k_floor R hR L.card]
    dsimp only [z, r]
    positivity
  calc
    _ = ∑ c ∈ B.image a, (if c ∈ L then z else 0) := by
      rw [Finset.sum_image ha.injOn]
      refine sum_congr rfl fun c _ => ?_
      by_cases h : a c ∈ L <;> simp [p, h, z, r]
    _ = ∑ _c ∈ B.image a ∩ L, z := Finset.sum_ite_mem _ _ _
    _ ≤ ∑ _c ∈ L, z :=
      Finset.sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => hz)
    _ = _ := by
      rw [sum_const, nsmul_eq_mul]
      dsimp only [z, r]
      field_simp

omit [DecidableEq V] in
include hR in
lemma k_local_price (N : Finset V) (B : Finset C) (L : V → Finset C)
    (a : V → C → C) (ha : ∀ u, Injective (a u)) (hne : ∀ u ∈ N, (L u).Nonempty)
    (t : ℝ) (ht : t ≤ 2.96) :
    let p (c : C) (u : V) := if a u c ∈ L u then ((L u).card : ℝ)⁻¹ else 0
    (1+t) * B.card - Real.exp t * (∑ c ∈ B, ∏ u ∈ N, (1 - p c u)) ≤
    ∑ u ∈ N, (1 + R (L u).card * ((L u).card : ℝ)⁻¹) := by
  intro p
  let cost (c : C) (u : V) := p c u + R (L u).card * (p c u)^2
  have hcost : (∑ c ∈ B, ∑ u ∈ N, cost c u) ≤
      ∑ u ∈ N, (1 + R (L u).card * ((L u).card : ℝ)⁻¹) := by
    rw [sum_comm]
    exact sum_le_sum fun u hu => k_one_price R hR B (L u) (a u) (ha u) (hne u hu)
  apply le_trans _ hcost
  rw [mul_comm (1+t), ← nsmul_eq_mul, ← Finset.sum_const, Finset.mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun c _ => ?_
  apply sub_le_comm.mp
  refine k_tangent R hR N (p c) (fun u => (L u).card) t ht ?_
  intro u hu
  exact ⟨card_pos.mpr (hne u hu), by dsimp only [p]; split <;> simp⟩

include hR in
lemma k_score_sum (A : Finset (V → C)) (N : Finset V) (B : Finset C)
    (L : (V → C) → V → Finset C) (a : V → C → C) (ha : ∀ u, Injective (a u))
    (hmem : ∀ f ∈ A, ∀ u ∈ N, f u ∈ L f u)
    (hupd : ∀ f ∈ A, ∀ u ∈ N, ∀ c ∈ L f u, update f u c ∈ A)
    (hL : ∀ u ∈ N, ∀ w ∈ N, ∀ f c, L (update f u c) w = L f w)
    (P : (V → C) → C → ℝ)
    (hP : ∀ f c, P f c = ∏ u ∈ N,
      (1 - if a u c ∈ L f u then ((L f u).card : ℝ)⁻¹ else 0)) :
    let l (f : V → C) := (B.filter fun c => ∀ u ∈ N, f u ≠ a u c).card
    let m (f : V → C) := ∑ c ∈ B, P f c
    (∑ f ∈ A, R (l f)) ≤ ∑ f ∈ A, min 2.96 (min (0.56 + 7.75 * Real.exp ((0.31-1) * m f))
      (min (0.55 + 4.39 * Real.exp ((0.55-1) * m f)) (0.55 + 3.71 * Real.exp ((0.65-1) * m f)))) := by
  intro l m
  have hm (u : V) (hu : u ∈ N) (f : V → C) (c : C) : m (update f u c) = m f := by
    refine sum_congr rfl fun d _ => ?_
    rw [hP, hP]
    refine prod_congr rfl fun w hw => ?_
    rw [hL u hu w hw]
  have hpow (s z w : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 1) (hw : 0 ≤ w)
      (X : (V → C) → ℝ) (hx : ∀ f, 0 ≤ X f)
      (hxi : ∀ u ∈ N, ∀ f c, X (update f u c) = X f) :
      (∑ f ∈ A, X f * (s + w * z^(l f))) ≤
        ∑ f ∈ A, X f * (s + w * Real.exp ((z-1)*m f)) := by
    have he := occupancy A N B L a ha hmem hupd hL P hP X hx hxi z hz hz1
    simp_rw [mul_add, Finset.sum_add_distrib]
    apply add_le_add le_rfl
    simp_rw [mul_left_comm (X _) w, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left he hw
  have h23 := transfer_min A N _ _ _ _
    (fun u hu f c => by rw [hm u hu]) (fun u hu f c => by rw [hm u hu])
    (hpow 0.55 0.55 4.39 (by norm_num) (by norm_num) (by norm_num))
    (hpow 0.55 0.65 3.71 (by norm_num) (by norm_num) (by norm_num))
  have h123 := transfer_min A N _ _ _ _
    (fun u hu f c => by rw [hm u hu]) (fun u hu f c => by rw [hm u hu])
    (hpow 0.56 0.31 7.75 (by norm_num) (by norm_num) (by norm_num)) h23
  have hall := transfer_min A N (fun _ => 2.96) _ (fun _ => 2.96) _
    (fun _ _ _ _ => rfl) (fun u hu f c => by rw [hm u hu])
    (fun _ _ _ => le_rfl) h123 (fun _ => 1) (by simp) (fun _ _ _ _ => rfl)
  simp_rw [hR]
  simpa only [one_mul] using hall

end Scores

/-- Convex interpolation of an exponential by a straight line. -/
lemma k_exp_segment (x a b t c w u v : ℝ) (hab : a < b) (hax : a ≤ x) (hxb : x ≤ b)
    (hw : 0 ≤ w)
    (hl : c + w * Real.exp (t*a) ≤ u + v*a)
    (hr : c + w * Real.exp (t*b) ≤ u + v*b) :
    c + w * Real.exp (t*x) ≤ u + v*x := by
  let l := (b-x)/(b-a)
  let r := (x-a)/(b-a)
  have hd : 0 < b-a := by linarith
  have hlo : 0 ≤ l := div_nonneg (by linarith) hd.le
  have hro : 0 ≤ r := div_nonneg (by linarith) hd.le
  have hsum : l+r = 1 := by dsimp [l,r]; field_simp; ring
  have hx : l*a+r*b = x := by dsimp [l,r]; field_simp; ring
  have h := convexOn_exp.2 (Set.mem_univ (t*a)) (Set.mem_univ (t*b)) hlo hro hsum
  simp only [smul_eq_mul] at h
  rw [show l*(t*a)+r*(t*b) = t*x by rw [← hx]; ring] at h
  have h1 := mul_le_mul_of_nonneg_left h hw
  have h2 := mul_le_mul_of_nonneg_left hl hlo
  have h3 := mul_le_mul_of_nonneg_left hr hro
  linarith only [h1,h2,h3,hsum,congrArg (fun z : ℝ => u*z) hsum,
    congrArg (fun z : ℝ => v*z) hx, congrArg (fun z : ℝ => c*z) hsum]

/-- A twelve term Taylor sum certifies each negative exponent at a
rational endpoint. -/
lemma k_endpoint (c x w y : ℝ) (hx : 0 ≤ -x) (hy : c ≤ y)
    (hc : w ≤ (y-c) * ∑ i ∈ Finset.range 12, (-x)^i / (i.factorial : ℝ)) :
    c + w * Real.exp x ≤ y := by
  rw [← le_sub_iff_add_le', show Real.exp x = (Real.exp (-x))⁻¹ by rw [Real.exp_neg, inv_inv],
    ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  exact hc.trans (mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hx _)
    (sub_nonneg.mpr hy))

/-- The affine envelope for the retuned charging argument. -/
lemma k_close (q m x y : ℝ) (hq1 : 47 ≤ q) (hq2 : q ≤ 48) (hm : m ≤ 2*q - 5) (hx : 0 ≤ x)
    (hp : ∀ t : ℝ, t ≤ 2.96 → (1+t)*q - Real.exp t * x ≤ y) :
    min 2.96 (min (0.56 + 7.75 * Real.exp ((0.31-1)*x)) (min (0.55 + 4.39 * Real.exp ((0.55-1)*x))
      (0.55 + 3.71 * Real.exp ((0.65-1)*x)))) ≤ 0.31*x + 0.0564*(y - 1.31*m) := by
  have e0 : Real.exp 0.5 ≤ 1.64874 :=
    exp_upper _ _ 50 25 (by decide) (by norm_num) (by norm_num) (by norm_num)
  have p0 : -47.21 - 1.64874*x ≤ y - 1.31*m := by
    linarith only [hp 0.5 (by norm_num), mul_le_mul_of_nonneg_right e0 hx, hq1, hq2, hm]
  have e59 : Real.exp 1.68 ≤ 5.36557 :=
    exp_upper _ _ 50 84 (by decide) (by norm_num) (by norm_num) (by norm_num)
  have p59 : 9.37 - 5.36557*x ≤ y - 1.31*m := by
    linarith only [hp 1.68 (by norm_num), mul_le_mul_of_nonneg_right e59 hx, hq1, hq2, hm]
  have e66 : Real.exp 1.82 ≤ 6.17187 :=
    exp_upper _ _ 50 91 (by decide) (by norm_num) (by norm_num) (by norm_num)
  have p66 : 15.95 - 6.17187*x ≤ y - 1.31*m := by
    linarith only [hp 1.82 (by norm_num), mul_le_mul_of_nonneg_right e66 hx, hq1, hq2, hm]
  have e81 : Real.exp 2.12 ≤ 8.33115 :=
    exp_upper _ _ 50 106 (by decide) (by norm_num) (by norm_num) (by norm_num)
  have p81 : 30.05 - 8.33115*x ≤ y - 1.31*m := by
    linarith only [hp 2.12 (by norm_num), mul_le_mul_of_nonneg_right e81 hx, hq1, hq2, hm]
  have e114 : Real.exp 2.78 ≤ 16.11904 :=
    exp_upper _ _ 50 139 (by decide) (by norm_num) (by norm_num) (by norm_num)
  have p114 : 61.07 - 16.11904*x ≤ y - 1.31*m := by
    linarith only [hp 2.78 (by norm_num), mul_le_mul_of_nonneg_right e114 hx, hq1, hq2, hm]
  have e123 : Real.exp 2.96 ≤ 19.2981 :=
    exp_upper _ _ 25 74 (by decide) (by norm_num) (by norm_num) (by norm_num)
  have p123 : 69.53 - 19.2981*x ≤ y - 1.31*m := by
    linarith only [hp 2.96 (by norm_num), mul_le_mul_of_nonneg_right e123 hx, hq1, hq2, hm]
  by_cases h0 : x ≤ 1.23
  · apply (min_le_left _ _).trans
    linarith only [p123, h0, hx]
  by_cases h1 : x ≤ 1.72
  · apply (min_le_right _ _).trans
    apply (min_le_right _ _).trans
    apply (min_le_right _ _).trans
    have hc := k_exp_segment x 1.23 1.72 (0.65-1) 0.55 3.71 (0.0564 * 69.53)
      (0.31 - 0.0564 * 19.2981) (by norm_num) (le_of_not_ge h0) h1 (by norm_num)
      (by apply k_endpoint <;> norm_num [Finset.sum_range_succ, Nat.factorial])
      (by apply k_endpoint <;> norm_num [Finset.sum_range_succ, Nat.factorial])
    linarith only [hc, p123]
  by_cases h2 : x ≤ 2.5
  · apply (min_le_right _ _).trans
    apply (min_le_right _ _).trans
    apply (min_le_left _ _).trans
    have hc := k_exp_segment x 1.72 2.5 (0.55-1) 0.55 4.39 (0.0564 * 69.53)
      (0.31 - 0.0564 * 19.2981) (by norm_num) (le_of_not_ge h1) h2 (by norm_num)
      (by apply k_endpoint <;> norm_num [Finset.sum_range_succ, Nat.factorial])
      (by apply k_endpoint <;> norm_num [Finset.sum_range_succ, Nat.factorial])
    linarith only [hc, p123]
  by_cases h3 : x ≤ 3.98
  · apply (min_le_right _ _).trans
    apply (min_le_left _ _).trans
    have hc := k_exp_segment x 2.5 3.98 (0.31-1) 0.56 7.75 (0.0564 * 61.07)
      (0.31 - 0.0564 * 16.11904) (by norm_num) (le_of_not_ge h2) h3 (by norm_num)
      (by apply k_endpoint <;> norm_num [Finset.sum_range_succ, Nat.factorial])
      (by apply k_endpoint <;> norm_num [Finset.sum_range_succ, Nat.factorial])
    linarith only [hc, p114]
  by_cases h4 : x ≤ 6.57
  · apply (min_le_right _ _).trans
    apply (min_le_left _ _).trans
    have hc := k_exp_segment x 3.98 6.57 (0.31-1) 0.56 7.75 (0.0564 * 30.05)
      (0.31 - 0.0564 * 8.33115) (by norm_num) (le_of_not_ge h3) h4 (by norm_num)
      (by apply k_endpoint <;> norm_num [Finset.sum_range_succ, Nat.factorial])
      (by apply k_endpoint <;> norm_num [Finset.sum_range_succ, Nat.factorial])
    linarith only [hc, p81]
  by_cases h5 : x ≤ 8.18
  · apply (min_le_right _ _).trans
    apply (min_le_left _ _).trans
    have hc := k_exp_segment x 6.57 8.18 (0.31-1) 0.56 7.75 (0.0564 * 15.95)
      (0.31 - 0.0564 * 6.17187) (by norm_num) (le_of_not_ge h4) h5 (by norm_num)
      (by apply k_endpoint <;> norm_num [Finset.sum_range_succ, Nat.factorial])
      (by apply k_endpoint <;> norm_num [Finset.sum_range_succ, Nat.factorial])
    linarith only [hc, p66]
  by_cases h6 : x ≤ 30.01
  · apply (min_le_right _ _).trans
    apply (min_le_left _ _).trans
    have hc := k_exp_segment x 8.18 30.01 (0.31-1) 0.56 7.75 (0.0564 * 9.37)
      (0.31 - 0.0564 * 5.36557) (by norm_num) (le_of_not_ge h5) h6 (by norm_num)
      (by apply k_endpoint <;> norm_num [Finset.sum_range_succ, Nat.factorial])
      (by apply k_endpoint <;> norm_num [Finset.sum_range_succ, Nat.factorial])
    linarith only [hc, p59]
  apply (min_le_right _ _).trans
  apply (min_le_left _ _).trans
  have he : Real.exp ((0.31-1)*x) ≤ Real.exp ((0.31-1)*30.01) :=
    Real.exp_le_exp.mpr (by nlinarith [le_of_not_ge h6])
  have hX : 0.56 + 7.75 * Real.exp ((0.31-1)*30.01) ≤ 0.0564 * -47.21 + (0.31 - 0.0564 * 1.64874) * 30.01 := by
    apply k_endpoint <;> norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith only [he, hX, p0, le_of_not_ge h6]

section Prices
variable (R : ℕ → ℝ) (hR : ∀ n, R n = min 2.96 (min (0.56 + 7.75 * (0.31 : ℝ)^n)
  (min (0.55 + 4.39 * (0.55 : ℝ)^n) (0.55 + 3.71 * (0.65 : ℝ)^n))))

include hR in
/-- The inductive estimate compares expected price with the number
of colors. It is required only when the center has a free neighbor. -/
lemma k_star_prices (A : Finset (V → C)) (N : Finset V) (B : Finset C)
    (L : (V → C) → V → Finset C) (a : V → C → C) (ha : ∀ u, Injective (a u))
    (hmem : ∀ f ∈ A, ∀ u ∈ N, f u ∈ L f u)
    (hupd : ∀ f ∈ A, ∀ u ∈ N, ∀ c ∈ L f u, update f u c ∈ A)
    (hL : ∀ u ∈ N, ∀ w ∈ N, ∀ f c, L (update f u c) w = L f w)
    (hpay : ∀ u ∈ N, (∑ f ∈ A, R (L f u).card * ((L f u).card : ℝ)⁻¹) ≤
      0.31 * A.card) :
    let l (f : V → C) := (B.filter fun c => ∀ u ∈ N, f u ≠ a u c).card
    ((3.96 * (B.card : ℝ) - 1.31 * N.card) * A.card ≤
      Real.exp 2.96 * ∑ f ∈ A, (l f : ℝ)) ∧
    (47 ≤ (B.card : ℝ) → (B.card : ℝ) ≤ 48 → (N.card : ℝ) ≤ 2 * (B.card : ℝ) - 5 →
      (∑ f ∈ A, R (l f)) ≤ 0.31 * (∑ f ∈ A, (l f : ℝ))) := by
  intro l
  let P (f : V → C) (c : C) := ∏ u ∈ N,
    (1 - if a u c ∈ L f u then ((L f u).card : ℝ)⁻¹ else 0)
  let m (f : V → C) := ∑ c ∈ B, P f c
  let y (f : V → C) := ∑ u ∈ N, (1 + R (L f u).card * ((L f u).card : ℝ)⁻¹)
  have hsum : (∑ f ∈ A, y f) ≤ 1.31 * N.card * A.card := by
    dsimp only [y]
    rw [sum_comm]
    calc
      _ ≤ ∑ _u ∈ N, 1.31 * (A.card : ℝ) := by
        refine sum_le_sum fun u hu => ?_
        rw [sum_add_distrib, sum_const, nsmul_eq_mul]
        linarith only [hpay u hu]
      _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
  have hmean : (∑ f ∈ A, m f) = ∑ f ∈ A, (l f : ℝ) := by
    dsimp only [m,l]
    simp_rw [← Finset.sum_boole]
    rw [sum_comm, sum_comm (s := A) (t := B)]
    refine sum_congr rfl fun c _ => ?_
    have h := resample A N L hmem hupd hL (fun u => a u c)
    simpa only [P, Finset.prod_boole] using h.symm
  have hnon (f : V → C) : 0 ≤ m f := by
    apply sum_nonneg
    intro c _
    apply prod_nonneg
    intro u _
    split
    next h =>
      have h1 : (1 : ℝ) ≤ (L f u).card := by exact_mod_cast card_pos.mpr ⟨_, h⟩
      exact sub_nonneg.mpr (inv_le_one_of_one_le₀ h1)
    · norm_num
  have hlocal (f : V → C) (hf : f ∈ A) (t : ℝ) (ht : t ≤ 2.96) :
      (1+t)*B.card - Real.exp t * m f ≤ y f :=
    k_local_price R hR N B (L f) a ha (fun u hu => ⟨_, hmem f hf u hu⟩) t ht
  constructor
  · have h := (sum_le_sum (fun f hf => hlocal f hf 2.96 le_rfl)).trans hsum
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum, hmean] at h
    linarith only [h]
  · intro h0 h1 h2
    have he := k_score_sum R hR A N B L a ha hmem hupd hL P (fun _ _ => rfl)
    apply he.trans
    calc
      _ ≤ ∑ f ∈ A, (0.31 * m f + 0.0564 * (y f - 1.31*N.card)) := by
        exact sum_le_sum fun f hf =>
          k_close _ _ _ _ h0 h1 h2 (hnon f) (hlocal f hf)
      _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib, sum_const,
          nsmul_eq_mul, hmean]
        linarith only [hsum]

end Prices

variable [Fintype C]

section Counts
variable [Fintype V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : V → Finset C) (a : V → V → C → C)
    (hsym : ∀ v w, G.Adj v w → ∀ c d, d = a v w c ↔ c = a w v d)
    (A : Finset V → Finset (V → C))
    (hA : ∀ S f, f ∈ A S ↔ (∀ u ∈ S, f u ∈ B u) ∧
      ∀ v ∈ S, ∀ w ∈ S, G.Adj v w → f w ≠ a v w (f v))
    (L : Finset V → (V → C) → V → Finset C)
    (hL : ∀ S f v, L S f v =
      (B v).filter (fun c => ∀ u ∈ S ∩ G.neighborFinset v, f u ≠ a v u c))

variable [Nonempty C] (R : ℕ → ℝ) (hR : ∀ n, R n = min 2.96 (min (0.56 + 7.75 * (0.31 : ℝ)^n)
  (min (0.55 + 4.39 * (0.55 : ℝ)^n) (0.55 + 3.71 * (0.65 : ℝ)^n))))

include hA hL hsym hR in
lemma k_price_step (hG : G.CliqueFree 3) (ha : ∀ v u, Injective (a v u))
    (S : Finset V) (v : V) (hv : v ∉ S)
    (hi : ∀ u ∈ S, G.Adj v u →
      (∑ f ∈ A S, R (L S f u).card * ((L S f u).card : ℝ)⁻¹) ≤ 0.31 * (A S).card) :
    let n : ℝ := (S ∩ G.neighborFinset v).card
    ((3.96 * ((B v).card : ℝ) - 1.31 * n) * (A S).card ≤
      Real.exp 2.96 * ((Fintype.card C : ℝ) * (A (insert v S)).card)) ∧
    (47 ≤ ((B v).card : ℝ) → ((B v).card : ℝ) ≤ 48 → n ≤ 2 * ((B v).card : ℝ) - 5 →
      (∑ f ∈ A (insert v S), R (L S f v).card * ((L S f v).card : ℝ)⁻¹) ≤
        0.31 * (A (insert v S)).card) := by
  intro n
  let N := S ∩ G.neighborFinset v
  have sub (u : V) (hu : u ∈ N) := (mem_inter.mp hu).1
  have adj (u : V) (hu : u ∈ N) : G.Adj v u :=
    (G.mem_neighborFinset v u).mp (mem_inter.mp hu).2
  have ind (u : V) (hu : u ∈ N) (w : V) (hw : w ∈ N) : ¬ G.Adj w u := by
    intro h
    exact hG {v,w,u} (is3Clique_iff.mpr ⟨v,w,u,adj _ hw,adj _ hu,h,rfl⟩)
  have mem (f : V → C) (hf : f ∈ A S) (u : V) (hu : u ∈ N) : f u ∈ L S f u := by
    apply (recolor G B a hsym A hA L hL S f hf u (sub u hu) _).mp
    rwa [update_eq_self]
  have upd (f : V → C) (hf : f ∈ A S) (u : V) (hu : u ∈ N) :
      ∀ c ∈ L S f u, update f u c ∈ A S :=
    fun c hc => (recolor G B a hsym A hA L hL S f hf u (sub u hu) c).mpr hc
  have hs := k_star_prices R hR (A S) N (B v) (L S) (a v) (ha v) mem upd
    (fun u hu w hw => list_update G B a L hL S u w (ind u hu w hw))
    (fun u hu => hi u (sub u hu) (adj u hu))
  have hl (f : V → C) : @Finset.filter C (fun c => ∀ u ∈ N, f u ≠ a v u c)
      (fun _ => Finset.decidableDforallFinset) (B v) = L S f v := by
    rw [hL]
    ext c
    simp only [mem_filter]
    exact Iff.rfl
  dsimp only at hs
  simp_rw [hl] at hs
  have hext := (insert_counts G B a hsym A hA L hL S v hv).1
  constructor
  · rw [hext]
    exact hs.1
  · intro h0 h1 h2
    have hw := extension_weight (A S) (A (insert v S)) v (fun f => L S f v)
      (restrict_good G B a A hA (subset_insert v S))
      (free_update G B a A hA S v hv) (insert_iff G B a hsym A hA L hL S v hv)
      (fun f => R (L S f v).card * ((L S f v).card : ℝ)⁻¹)
      (fun f c => by rw [list_update G B a L hL S v v (G.loopless.irrefl v)])
    have hc : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
    apply (mul_le_mul_iff_right₀ hc).mp
    rw [hw, mul_left_comm _ (0.31 : ℝ), hext]
    apply le_trans _ (hs.2 h0 h1 h2)
    apply sum_le_sum
    intro f _
    by_cases hz : ((L S f v).card : ℝ) = 0
    · rw [hz, zero_mul]
      linarith [k_floor R hR (L S f v).card]
    · rw [mul_left_comm, mul_inv_cancel₀ hz, mul_one]

include hA hL hsym hR in
/-- The weighted estimate propagates at vertices with a free neighbor.
We use just the positivity estimate for the final vertex. -/
lemma k_grow (hG : G.CliqueFree 3) (ha : ∀ v u, Injective (a v u))
    (hfront : ∀ v, 47 ≤ (B v).card ∧ (B v).card ≤ 48 ∧ G.degree v + 4 ≤ 2 * (B v).card) :
    ∀ S : Finset V, (A S).Nonempty := by
  have step := k_price_step G B a hsym A hA L hL R hR hG ha
  have hq (v : V) : (47 : ℝ) ≤ (B v).card ∧ ((B v).card : ℝ) ≤ 48 ∧
      (G.degree v : ℝ) + 4 ≤ 2 * ((B v).card : ℝ) := by
    obtain ⟨e0, e1, e2⟩ := hfront v
    exact ⟨by exact_mod_cast e0, by exact_mod_cast e1, by exact_mod_cast e2⟩
  have ratio (S : Finset V) : ∀ v ∉ S, ∀ w ∉ S, G.Adj v w →
      (∑ f ∈ A (insert v S), R (L S f v).card * ((L S f v).card : ℝ)⁻¹) ≤
        0.31 * (A (insert v S)).card := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      intro v hv w hw hadj
      have smaller (u : V) (hu : u ∈ S) (he : G.Adj v u) :
          (∑ f ∈ A S, R (L S f u).card * ((L S f u).card : ℝ)⁻¹) ≤ 0.31 * (A S).card := by
        have h := ih _ (erase_ssubset hu) u (notMem_erase _ _) v
          (fun hm => hv (mem_of_mem_erase hm)) he.symm
        simp_rw [insert_erase hu, list_erase G B a L hL] at h
        exact h
      have hlt : (S ∩ G.neighborFinset v).card < G.degree v := by
        rw [← G.card_neighborFinset_eq_degree]
        apply card_lt_card
        refine ⟨inter_subset_right, fun h => hw ?_⟩
        exact (mem_inter.mp (h ((G.mem_neighborFinset v _).mpr hadj))).1
      have hdeg : ((S ∩ G.neighborFinset v).card : ℝ) ≤ (G.degree v : ℝ) - 1 := by
        rw [le_sub_iff_add_le]
        exact_mod_cast hlt
      obtain ⟨e0, e1, e2⟩ := hq v
      exact (step S v hv smaller).2 e0 e1 (by linarith only [hdeg, e2])
  intro S
  induction S using Finset.induction_on with
  | empty =>
    classical
    obtain ⟨c⟩ := (inferInstance : Nonempty C)
    exact ⟨fun _ => c, (hA _ _).mpr (by simp)⟩
  | @insert v S hv ih =>
    have smaller (u : V) (hu : u ∈ S) (he : G.Adj v u) :
        (∑ f ∈ A S, R (L S f u).card * ((L S f u).card : ℝ)⁻¹) ≤ 0.31 * (A S).card := by
      have h := ratio (S.erase u) u (notMem_erase _ _) v
        (fun hm => hv (mem_of_mem_erase hm)) he.symm
      simp_rw [insert_erase hu, list_erase G B a L hL] at h
      exact h
    have hdeg : ((S ∩ G.neighborFinset v).card : ℝ) ≤ G.degree v := by
      rw [← G.card_neighborFinset_eq_degree]
      exact_mod_cast Finset.card_le_card (inter_subset_right (s₁ := S))
    have hcoef : 0 < 3.96 * ((B v).card : ℝ) - 1.31 * (S ∩ G.neighborFinset v).card := by
      obtain ⟨e0, -, e2⟩ := hq v
      linarith only [hdeg, e0, e2]
    have hp : (0 : ℝ) < (A S).card := by exact_mod_cast card_pos.mpr ih
    have h := (mul_pos hcoef hp).trans_le (step S v hv smaller).1
    by_contra h0
    have he : A (insert v S) = ∅ := not_nonempty_iff_eq_empty.mp h0
    simp [he] at h

end Counts

/-- Every triangle-free graph whose degrees are all at most `2q - 4`
is `q`-colorable for `q = 47` and `q = 48`. In particular the target
bound holds for maximum degree `89`, `90`, `91` and `92`. -/
theorem k_colorable {W : Type} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) (q : ℕ) (hq1 : 47 ≤ q) (hq2 : q ≤ 48)
    (hd : ∀ v, G.degree v + 4 ≤ 2 * q) : G.Colorable q := by
  classical
  let _ : NeZero q := ⟨by omega⟩
  let B : W → Finset (Fin q) := fun _ => Finset.univ
  let a : W → W → Fin q → Fin q := fun _ _ => id
  let A (S : Finset W) := Finset.univ.filter fun f : W → Fin q =>
    (∀ u ∈ S, f u ∈ B u) ∧ ∀ v ∈ S, ∀ w ∈ S, G.Adj v w → f w ≠ a v w (f v)
  let L (S : Finset W) (f : W → Fin q) (v : W) :=
    (B v).filter (fun c => ∀ u ∈ S ∩ G.neighborFinset v, f u ≠ a v u c)
  have hA (S : Finset W) (f : W → Fin q) : f ∈ A S ↔ (∀ u ∈ S, f u ∈ B u) ∧
      ∀ v ∈ S, ∀ w ∈ S, G.Adj v w → f w ≠ a v w (f v) := by
    simp only [A, mem_filter, mem_univ, true_and]
  let R (n : ℕ) : ℝ := min 2.96 (min (0.56 + 7.75 * (0.31 : ℝ)^n)
    (min (0.55 + 4.39 * (0.55 : ℝ)^n) (0.55 + 3.71 * (0.65 : ℝ)^n)))
  have hB (v : W) : (B v).card = q := by simp [B]
  obtain ⟨f, hf⟩ := k_grow G B a (fun _ _ _ _ _ => eq_comm) A hA L (fun _ _ _ => rfl) R
    (fun _ => rfl) hG (fun _ _ => Function.injective_id)
    (fun v => by rw [hB v]; exact ⟨hq1, hq2, hd v⟩) Finset.univ
  obtain ⟨-, hf⟩ := (hA _ f).mp hf
  exact ⟨SimpleGraph.Coloring.mk f fun {v w} h =>
    (hf v (mem_univ _) w (mem_univ _) h).symm⟩

end

/-- The next open degree: triangle-free `8`-regular graphs are `6`-colorable. -/
def H1 : Prop :=
  ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
    H.CliqueFree 3 → H.IsRegularOfDegree 8 → H.Colorable 6

/-- The remaining even regular degrees `10` through `88`. -/
def H2 : Prop :=
  ∀ p : ℕ, 5 ≤ p → p ≤ 44 →
    ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      H.CliqueFree 3 → H.IsRegularOfDegree (2*p) → H.Colorable (p+2)

theorem main : H1 → H2 →
    OMA.R_opg_bounding_the_chromatic_number_of_triangle_free_graphs_with_fixed_maximum_degree_R2.H2 := by
  intro h1 h2 p hp4 hp46 W _ H _ hcf hreg
  by_cases hp : p = 4
  · subst hp
    exact h1 W H hcf hreg
  by_cases hp44 : p ≤ 44
  · exact h2 p (by omega) hp44 W H hcf hreg
  exact k_colorable H hcf (p+2) (by omega) (by omega) (fun v => by rw [hreg v]; omega)

end OMA.R_opg_bounding_the_chromatic_number_of_triangle_free_graphs_with_fixed_maximum_degree_R2_H2_R1
