/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @romechenko (upstream commit 59f9680b192550152219d32cea08965ec5f9a935).
Proof from @bufoproover (PR #226799, commit 4c9b1b201496237c8ae07e54b1cfd899a20ffa60).
Source: https://github.com/bufoproover/open-math-agents/blob/4c9b1b201496237c8ae07e54b1cfd899a20ffa60/proofs/oeis-a332101.lean
Changes: added source attribution, normalized line endings, and addressed Lean warnings.
-/

import OMAStatements.S_oeis_a332101

open Finset Filter
open scoped BigOperators Topology

namespace OMA.A332Check

def twoPow (n : ℕ) : ℕ := 1 <<< n

lemma twoPow_eq (n : ℕ) : twoPow n = 2^n := by simp [twoPow, Nat.shiftLeft_eq]

def od : ℕ := twoPow 4200
def ob : ℕ → ℕ → ℕ
  | 0, i => twoPow (4200-(i+1))/(i+1)
  | d+1, i => ob d i + ob d (i+2^d)
def os : ℕ := ob 12 0
def oe : ℕ := 2^106
def ocf : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, a, b => (a/b, 1)
  | d+1, a, b =>
      let pq := ocf d b (a%b)
      ((a/b)*pq.1+pq.2, pq.1)
def om : ℕ := ((ocf 658 os od).2+3)/2
def on : ℕ := (ocf 658 os od).1/2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
lemma onum : 10^9 ≤ om ∧ 2*on*od < (2*om-3)*os ∧
    1000*om*(2*om-3)*(os+oe) < 2*od + 2000*om*on*od := by
  decide

lemma ob_bound (d i : ℕ) (hi : i + 2^d ≤ 4200) :
    (ob d i : ℝ) ≤ (od : ℝ) * ∑ j ∈ range (2^d), (1/2 : ℝ)^(i+j+1)/((i+j : ℕ)+1) ∧
    (od : ℝ) * (∑ j ∈ range (2^d), (1/2 : ℝ)^(i+j+1)/((i+j : ℕ)+1)) ≤ (ob d i : ℝ) + (2 : ℝ)^d := by
  induction d generalizing i with
  | zero =>
    have h : i+1 ≤ 4200 := by simpa using hi
    have hp : (2 : ℝ)^4200 = (2 : ℝ)^(4200-(i+1)) * 2^(i+1) := by rw [← pow_add, Nat.sub_add_cancel h]
    have he : (od : ℝ) * ((1/2 : ℝ)^(i+1)/((i:ℝ)+1)) = (↑(2^(4200-(i+1)) : ℕ) : ℝ) / ↑(i+1) := by
      simp only [od, twoPow_eq, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, one_div, inv_pow]
      rw [hp]
      field_simp
    simp only [pow_zero, sum_range_one, add_zero, ob, twoPow_eq, he]
    constructor
    · rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self (2^(4200-(i+1))) (i+1)
    · rw [div_le_iff₀ (by positivity)]
      exact_mod_cast (by rw [Nat.add_mul, Nat.one_mul]; exact (Nat.lt_div_mul_add (a := 2^(4200-(i+1))) (by omega : 0 < i+1)).le :
        2^(4200-(i+1)) ≤ (2^(4200-(i+1))/(i+1)+1)*(i+1))
  | succ d ih =>
    rw [pow_succ] at hi
    have h1 : i + 2^d ≤ 4200 := by omega
    have h2 : (i + 2^d) + 2^d ≤ 4200 := by omega
    have H1 := ih i h1
    have H2 := ih (i+2^d) h2
    simp only [ob, Nat.cast_add, pow_succ, mul_two, sum_range_add, add_assoc, mul_add] at H1 H2 ⊢
    exact ⟨by linarith [H1.1, H2.1], by linarith [H1.2, H2.2]⟩

lemma ologPartial (x : ℝ) (hx : 0 ≤ x) (hx1 : x < 1) (k : ℕ) :
    ∑ i ∈ range k, x^(i+1)/((i:ℝ)+1) ≤ -Real.log (1-x) := by
  have H := Real.hasSum_pow_div_log_of_abs_lt_one (x := x) (by rwa [abs_of_nonneg hx])
  rw [← H.tsum_eq]
  exact H.summable.sum_le_tsum _ (fun i hi => by positivity)

lemma ologhalf : Real.log (1-(1/2 : ℝ)) = -Real.log 2 := by
  rw [show 1-(1/2:ℝ) = (2:ℝ)⁻¹ by norm_num, Real.log_inv]

lemma odpos : 0 < od := by rw [od, twoPow_eq]; positivity

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma olog : (os : ℝ) / od ≤ Real.log 2 ∧ Real.log 2 ≤ ((os+oe : ℕ) : ℝ) / od := by
  have ht := ob_bound 12 0 (by norm_num)
  have h := Real.abs_log_sub_add_sum_range_le (x := (1/2 : ℝ)) (by norm_num) 4096
  have hL := ologPartial (1/2) (by norm_num) (by norm_num) 4096
  rw [ologhalf, neg_neg] at hL
  rw [ologhalf] at h
  have hd : (0 : ℝ) < od := by exact_mod_cast odpos
  have hU : Real.log 2 ≤ (∑ i ∈ range 4096, (1/2 : ℝ)^(i+1)/((i:ℝ)+1)) + (2 : ℝ)⁻¹^4096 := by
    have ht := (abs_le.mp h).1
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1/2)] at ht
    rw [pow_succ] at ht
    simp only [one_div] at ht ⊢
    have hh : 1 - (2:ℝ)⁻¹ = (2:ℝ)⁻¹ := by norm_num
    rw [hh, mul_div_cancel_right₀ _ (by positivity : (2:ℝ)⁻¹ ≠ 0)] at ht
    generalize (2 : ℝ)⁻¹ ^ (4096 : ℕ) = r at ht ⊢
    linarith only [ht]
  have hb : (od : ℝ) * (2 : ℝ)⁻¹^4096 = (2 : ℝ)^104 := by
    rw [od, twoPow_eq, Nat.cast_pow, Nat.cast_ofNat, show 4200 = 104+4096 by decide, pow_add, inv_pow]
    have H : (2 : ℝ)^4096 ≠ 0 := by positivity
    field_simp
  have he : (2 : ℝ)^12 + 2^104 ≤ (oe : ℝ) := by
    rw [oe, Nat.cast_pow, Nat.cast_ofNat, show 106 = 104+2 by decide, pow_add]
    have H : (2 : ℝ)^12 ≤ 2^104 := by gcongr <;> norm_num
    linarith [show (2:ℝ)^2 = 4 by norm_num, show 0 ≤ (2:ℝ)^104 by positivity]
  simp only [show (2:ℕ)^12 = 4096 by decide, zero_add] at ht
  constructor
  · rw [div_le_iff₀ hd, os, mul_comm (Real.log 2)]
    exact ht.1.trans (mul_le_mul_of_nonneg_left hL hd.le)
  · rw [le_div_iff₀ hd, Nat.cast_add, os, mul_comm (Real.log 2)]
    have hh := mul_le_mul_of_nonneg_left hU hd.le
    rw [mul_add, hb] at hh
    linarith [ht.2]

lemma ol3 {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) : Real.log (1-x) ≤ -(x+x^2/2+x^3/3) := by
  have H := ologPartial x h0 h1 3
  norm_num [sum_range_succ] at H
  linarith

set_option maxRecDepth 3000 in
lemma ocoarse : (693147/1000000 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ 693148/1000000 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (1/2 : ℝ)) (by norm_num) 24
  rw [ologhalf] at h
  norm_num [sum_range_succ] at h
  constructor <;> linarith [(abs_le.mp h).1, (abs_le.mp h).2]

lemma oexp {x : ℝ} (hx : x ≤ 1/10^9) : Real.exp x ≤ 1+x+(1/2+1/10^9)*x^2 := by
  by_cases h0 : x ≤ 0
  · have H : Antitone (fun t : ℝ => 1+t+t^2/2-Real.exp t) := by
      apply antitone_of_hasDerivAt_nonpos (f' := fun t => 1+t-Real.exp t)
      · intro t
        convert (((hasDerivAt_id t).const_add 1).add (((hasDerivAt_id t).pow 2).div_const 2)).sub (Real.hasDerivAt_exp t) using 1
        all_goals first | rfl | (simp only [id_eq]; ring)
      · intro t
        exact sub_nonpos.mpr (by simpa [add_comm] using Real.add_one_le_exp t)
    have hh := H h0
    dsimp at hh
    norm_num at hh
    nlinarith [sq_nonneg x]
  · have h0' : 0 ≤ x := le_of_not_ge h0
    have H := Real.exp_bound' h0' (by linarith : x ≤ 1) (n := 3) (by decide)
    norm_num [sum_range_succ, Nat.factorial] at H
    nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1/10^9-x by linarith), pow_nonneg h0' 3]

lemma oquad (a b U h : ℝ) (h0 : 0 ≤ h) (hh : h ≤ 1/10^9) (hu : 0 ≤ U)
    (ha : |a| ≤ 2*U) (hb : |b| ≤ 2*U) :
    (1/2+1/10^9)*(a+h*b)^2 ≤ a^2/2 + U^2/10^7 := by
  have H (v w : ℝ) (hv : |v| ≤ 2*U) (hw : |w| ≤ 2*U) : v*w ≤ 4*U^2 := by
    calc
      _ ≤ |v*w| := le_abs_self _
      _ = |v| * |w| := abs_mul ..
      _ ≤ (2*U)*(2*U) := mul_le_mul hv hw (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have h4 : a^2 ≤ 4*U^2 := by simpa [pow_two] using H a a ha ha
  have h5 : b^2 ≤ 4*U^2 := by simpa [pow_two] using H b b hb hb
  have h6 : h^2 ≤ 1/10^9 := by
    nlinarith [mul_nonneg h0 (show 0 ≤ 1-h by linarith)]
  have hbnd : (a+h*b)^2 ≤ a^2 + (12/10^9)*U^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left (H a b ha hb) h0, mul_le_mul_of_nonneg_left h5 (sq_nonneg h),
      mul_le_mul_of_nonneg_right hh (sq_nonneg U), mul_le_mul_of_nonneg_right h6 (sq_nonneg U)]
  calc
    _ ≤ (1/2+1/10^9)*(a^2+(12/10^9)*U^2) := mul_le_mul_of_nonneg_left hbnd (by positivity)
    _ ≤ _ := by nlinarith [sq_nonneg U]

noncomputable abbrev oa (l j : ℝ) := l*(3*j-j^2)/2
noncomputable abbrev obb (l j : ℝ) := l*(3*j^2/4-j^3/3)+j/1000+(j^2+j^3)/10^8
noncomputable abbrev ou (j : ℝ) := j+j^2+j^3
noncomputable abbrev op (l h j : ℝ) := 1+h*oa l j+h^2*(obb l j+(oa l j)^2/2+(ou j)^2/10^7)

lemma oab (l j : ℝ) (hl : 69/100 ≤ l) (hL : l ≤ 7/10) (hj : 0 ≤ j) :
    oa l j ≤ 4/5 ∧ obb l j ≤ 10 ∧ |oa l j| ≤ 2*ou j ∧ |obb l j| ≤ 2*ou j := by
  unfold oa obb ou
  have hj2 := sq_nonneg j
  have hj3 := pow_nonneg hj 3
  have l0 : 0 ≤ l := by linarith
  have H1 := mul_le_mul_of_nonneg_left (show 3*j-j^2 ≤ 9/4 by nlinarith [sq_nonneg (j-3/2)]) l0
  constructor
  · linarith
  constructor
  · by_cases h : j ≤ 3
    · have h2 : j^2 ≤ 9 := by nlinarith [mul_nonneg hj (show 0 ≤ 3-j by linarith)]
      have h3 : j^3 ≤ 27 := by nlinarith [mul_nonneg hj2 (show 0 ≤ 3-j by linarith)]
      nlinarith [mul_le_mul_of_nonneg_right hL hj2, mul_nonneg l0 hj3]
    · have hb : (-l/3+1/10^8)*j+(3*l/4+1/10^8) ≤ -1/10 := by
        have := mul_nonneg (show 0 ≤ l/3-1/10^8 by linarith) (show 0 ≤ j-3 by linarith)
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hb hj2, mul_nonneg hj (show 0 ≤ j-3 by linarith)]
  have H2 := mul_le_mul_of_nonneg_right hL hj
  have H3 := mul_le_mul_of_nonneg_right hL hj2
  have H4 := mul_le_mul_of_nonneg_right hL hj3
  constructor <;> rw [abs_le] <;> constructor <;>
    nlinarith [mul_nonneg l0 hj, mul_nonneg l0 hj2, mul_nonneg l0 hj3]

lemma op_bound (l h j : ℝ) (hl : 69/100 ≤ l) (hL : l ≤ 7/10) (h0 : 0 ≤ h) (hh : h ≤ 1/10^9) (hj : 0 ≤ j) :
    Real.exp (h*(oa l j+h*obb l j)) ≤ op l h j := by
  obtain ⟨ha, hb, hA, hB⟩ := oab l j hl hL hj
  have hx : h*(oa l j+h*obb l j) ≤ 1/10^9 := by
    have h1 := mul_le_mul_of_nonneg_left hb h0
    have h2 : oa l j+h*obb l j ≤ 1 := by linarith
    nlinarith only [mul_le_mul_of_nonneg_left h2 h0, hh]
  have H := oexp hx
  have Hq := mul_le_mul_of_nonneg_left (oquad (oa l j) (obb l j) (ou j) h h0 hh (by unfold ou; positivity) hA hB) (sq_nonneg h)
  unfold op
  linear_combination (norm := ring_nf) H + Hq
  exact le_rfl

lemma oterm (h e : ℝ) (j n : ℕ) (h0 : 0 ≤ h) (hh : h ≤ 1/10^9) (he : e ≤ 1/1000)
    (hl : 69/100 ≤ Real.log 2) (hL : Real.log 2 ≤ 7/10) (hj : (j:ℝ)*h < 1)
    (hnh : (n:ℝ)*h = Real.log 2 - 3*Real.log 2*h/2-e*h^2) :
    (1-(j:ℝ)*h)^n ≤ (1/2:ℝ)^j * op (Real.log 2) h j := by
  let l := Real.log 2
  have j0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
  have hj2 := sq_nonneg (j:ℝ)
  have hj3 := pow_nonneg j0 3
  have h1 : 0 ≤ 1/1000-e := by linarith
  have h2 : 0 ≤ 1/10^8-e*h/2 := by
    nlinarith only [mul_le_mul_of_nonneg_right he h0, hh]
  have h3 : 0 ≤ 1/10^8-l*h/2-e*h^2/3 := by
    have hh2 : h^2 ≤ h := by nlinarith [mul_nonneg h0 (show 0 ≤ 1-h by linarith)]
    nlinarith only [mul_le_mul_of_nonneg_right hL h0, mul_le_mul_of_nonneg_right he (sq_nonneg h), hh, hh2]
  have H : (n:ℝ)*Real.log (1-(j:ℝ)*h) + l*j ≤ h*(oa l j+h*obb l j) := by
    calc
      _ ≤ l*j-((n:ℝ)*h)*((j:ℝ)+(j:ℝ)^2*h/2+(j:ℝ)^3*h^2/3) := by
        nlinarith only [mul_le_mul_of_nonneg_left (ol3 (mul_nonneg j0 h0) hj) (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
      _ ≤ _ := by
        rw [hnh]
        change l*j-(l-3*l*h/2-e*h^2)*((j:ℝ)+(j:ℝ)^2*h/2+(j:ℝ)^3*h^2/3) ≤ _
        unfold oa obb
        nlinarith only [mul_nonneg (sq_nonneg h) (mul_nonneg h1 j0), mul_nonneg (sq_nonneg h) (mul_nonneg h2 hj2), mul_nonneg (sq_nonneg h) (mul_nonneg h3 hj3)]
  have hp : 0 < 1-(j:ℝ)*h := sub_pos.mpr hj
  have hE : Real.exp (-l*j) = (1/2:ℝ)^j := by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_neg, show Real.exp l = 2 from Real.exp_log (by norm_num), one_div]
  rw [← Real.exp_log hp, ← Real.exp_nat_mul, ← hE]
  calc
    _ ≤ Real.exp (-l*j + h*(oa l j+h*obb l j)) := Real.exp_le_exp.mpr (by linarith only [H])
    _ = _ := Real.exp_add _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (op_bound l h j hl hL h0 hh j0) (Real.exp_nonneg _)

lemma opoly (c0 c1 c2 c3 c4 c5 c6 : ℝ) (m : ℕ) (hm : 1 ≤ m)
    (hp : ∀ j : ℕ, 0 ≤ c0+c1*j+c2*(j:ℝ)^2+c3*(j:ℝ)^3+c4*(j:ℝ)^4+c5*(j:ℝ)^5+c6*(j:ℝ)^6) :
    (∑ j ∈ Ico 1 m, (1/2 : ℝ)^j * (c0+c1*j+c2*(j:ℝ)^2+c3*(j:ℝ)^3+c4*(j:ℝ)^4+c5*(j:ℝ)^5+c6*(j:ℝ)^6)) ≤
    c0+2*c1+6*c2+26*c3+150*c4+1082*c5+9366*c6 := by
  let d0 := 2*c0+2*c1+6*c2+26*c3+150*c4+1082*c5+9366*c6
  let d1 := 2*c1+4*c2+18*c3+104*c4+750*c5+6492*c6
  let d2 := 2*c2+6*c3+36*c4+260*c5+2250*c6
  let d3 := 2*c3+8*c4+60*c5+520*c6
  let d4 := 2*c4+10*c5+90*c6
  let d5 := 2*c5+12*c6
  let d6 := 2*c6
  let T (j : ℕ) := d0*(j:ℝ)^0*(1/2:ℝ)^j+d1*(j:ℝ)^1*(1/2:ℝ)^j+d2*(j:ℝ)^2*(1/2:ℝ)^j+d3*(j:ℝ)^3*(1/2:ℝ)^j+d4*(j:ℝ)^4*(1/2:ℝ)^j+d5*(j:ℝ)^5*(1/2:ℝ)^j+d6*(j:ℝ)^6*(1/2:ℝ)^j
  have hT : Tendsto T atTop (𝓝 0) := by
    have hh (k : ℕ) (d : ℝ) : Tendsto (fun j : ℕ => d*(j:ℝ)^k*(1/2:ℝ)^j) atTop (𝓝 0) := by
      simpa only [← mul_assoc, mul_zero] using (tendsto_pow_const_mul_const_pow_of_abs_lt_one k (show |(1/2:ℝ)| < 1 by norm_num)).const_mul d
    simpa only [T, add_zero] using ((((((hh 0 d0).add (hh 1 d1)).add (hh 2 d2)).add (hh 3 d3)).add (hh 4 d4)).add (hh 5 d5)).add (hh 6 d6)
  have htel (j : ℕ) : (1/2 : ℝ)^j * (c0+c1*j+c2*(j:ℝ)^2+c3*(j:ℝ)^3+c4*(j:ℝ)^4+c5*(j:ℝ)^5+c6*(j:ℝ)^6) = T j - T (j+1) := by
    simp only [T, d0, d1, d2, d3, d4, d5, d6, Nat.cast_add, Nat.cast_one, pow_succ (1/2:ℝ)]
    ring
  have hanti : Antitone T := antitone_nat_of_succ_le (fun j => sub_nonneg.mp (htel j ▸ mul_nonneg (by positivity) (hp j)))
  have ht0 : 0 ≤ T m := le_of_tendsto hT (eventually_atTop.2 ⟨m, fun k hk => hanti hk⟩)
  have ht1 : T 1 = c0+2*c1+6*c2+26*c3+150*c4+1082*c5+9366*c6 := by
    norm_num [T, d0, d1, d2, d3, d4, d5, d6]
    ring
  simp_rw [htel]
  have he : ∑ j ∈ Ico 1 m, (T j-T (j+1)) = T 1-T m := by
    have ht (k : ℕ) : ∑ j ∈ Ico 1 (k+1), (T j-T (j+1)) = T 1-T (k+1) := by
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.Ico_succ_right_eq_insert_Ico (by omega), sum_insert (by simp), ih]; ring
    simpa [Nat.sub_add_cancel hm] using ht (m-1)
  rw [he, ← ht1]
  linarith

lemma osum (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (h0 : 0 < h) (hh : h ≤ 1/10^9) :
    (∑ j ∈ Ico 1 m, (1/2 : ℝ)^j * op (Real.log 2) h j) < 1 := by
  let l := Real.log 2
  have hl : 693147/1000000 ≤ l := ocoarse.1
  have hL : l ≤ 693148/1000000 := ocoarse.2
  have hl' : 69/100 ≤ l := by linarith
  have hL' : l ≤ 7/10 := by linarith
  let c1 := h*(3*l/2)+h^2/1000
  let c2 := -h*l/2+h^2*(3*l/4+1/10^8+9*l^2/8+1/10^7)
  let c3 := h^2*(-l/3+1/10^8-3*l^2/4+2/10^7)
  let c4 := h^2*(l^2/8+3/10^7)
  let c5 := h^2*(2/10^7)
  let c6 := h^2/10^7
  have hp (j : ℕ) : op l h j = 1+c1*j+c2*(j:ℝ)^2+c3*(j:ℝ)^3+c4*(j:ℝ)^4+c5*(j:ℝ)^5+c6*(j:ℝ)^6 := by
    unfold op oa obb ou c1 c2 c3 c4 c5 c6
    ring
  have H := opoly 1 c1 c2 c3 c4 c5 c6 m hm (fun j => by
    rw [← hp]
    exact (Real.exp_nonneg _).trans (op_bound l h j hl' hL' h0.le hh (Nat.cast_nonneg j)))
  change (∑ j ∈ Ico 1 m, (1/2:ℝ)^j * op l h j) < 1
  simp_rw [hp]
  apply H.trans_lt
  have he : 1+2*c1+6*c2+26*c3+150*c4+1082*c5+9366*c6 =
      1+h^2*(-25*l/6+6*l^2+2/1000+32/10^8+12038/10^7) := by
    unfold c1 c2 c3 c4 c5 c6
    ring
  rw [he]
  have hl2 : l^2 ≤ (693148/1000000)^2 := by
    have l0 : 0 ≤ l := by linarith
    exact pow_le_pow_left₀ l0 hL 2
  have he0 : -25*l/6+6*l^2+2/1000+32/10^8+12038/10^7 < 0 := by linarith only [hl, hl2]
  linarith only [mul_neg_of_pos_of_neg (pow_pos h0 2) he0]

lemma oest (m n : ℕ) (hm : 10^9 ≤ m)
    (he : (m : ℝ) * (Real.log 2 * ((m : ℝ) - 3/2) - n) ≤ 1/1000) :
    ∑ k ∈ Ico 1 m, (k : ℝ)^n < (m : ℝ)^n := by
  let h := (m:ℝ)⁻¹
  let e := (m : ℝ) * (Real.log 2 * ((m : ℝ) - 3/2) - n)
  have hm0 : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hmR : (10:ℝ)^9 ≤ m := by exact_mod_cast hm
  have h0 : 0 < h := inv_pos.mpr hm0
  have hh : h ≤ 1/10^9 := by simpa only [one_div] using inv_anti₀ (by positivity : (0:ℝ) < 10^9) hmR
  have hnh : (n:ℝ)*h = Real.log 2 - 3*Real.log 2*h/2-e*h^2 := by
    dsimp only [h, e]
    field_simp
    ring
  have hl : (69/100 : ℝ) ≤ Real.log 2 := by linarith [ocoarse.1]
  have hL : Real.log 2 ≤ 7/10 := by linarith [ocoarse.2]
  have hs : ∑ k ∈ Ico 1 m, ((k:ℝ)/(m:ℝ))^n < 1 := by
    calc
      _ = ∑ j ∈ Ico 1 m, (1-(j:ℝ)*h)^n := by
        apply sum_bij (fun k _ => m-k)
        · intro k hk
          rw [mem_Ico] at hk ⊢
          omega
        · intro a ha b hb hab
          rw [mem_Ico] at ha hb
          omega
        · intro j hj
          rw [mem_Ico] at hj
          refine ⟨m-j, mem_Ico.mpr (by omega), by omega⟩
        · intro k hk
          rw [mem_Ico] at hk
          rw [Nat.cast_sub (by omega : k ≤ m)]
          congr 1
          dsimp [h]
          field_simp
          ring
      _ ≤ ∑ j ∈ Ico 1 m, (1/2:ℝ)^j * op (Real.log 2) h j := by
        apply sum_le_sum
        intro j hj
        have hjm : (j:ℝ) < m := by exact_mod_cast (mem_Ico.mp hj).2
        have hJ : (j:ℝ)*h < 1 := by
          simpa only [h, ← div_eq_mul_inv] using (div_lt_one (by positivity : (0:ℝ) < m)).mpr hjm
        exact oterm h e j n h0.le hh he hl hL hJ hnh
      _ < 1 := osum m (by omega) h h0 hh
  simp only [div_pow, ← sum_div] at hs
  exact (div_lt_one (pow_pos hm0 n)).mp hs

lemma ocompare (m n s d err : ℕ) (hm : 10^9 ≤ m) (hd : 0 < d)
    (h1 : 2*n*d < (2*m-3)*s) (h2 : 1000*m*(2*m-3)*(s+err) < 2*d+2000*m*n*d)
    (hl : (s:ℝ)/d ≤ Real.log 2) (hu : Real.log 2 ≤ ((s+err:ℕ):ℝ)/d) :
    0 < Real.log 2 * ((m:ℝ)-3/2)-n ∧ (m:ℝ)*(Real.log 2 * ((m:ℝ)-3/2)-n) ≤ 1/1000 := by
  have hmR : (10:ℝ)^9 ≤ m := by exact_mod_cast hm
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  have hc : ((2*m-3:ℕ):ℝ) = 2*(m:ℝ)-3 := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul]
    norm_num
  have h1' : ((2*n*d:ℕ):ℝ) < ((2*m-3:ℕ):ℝ)*(s:ℝ) := by exact_mod_cast h1
  have h2' : ((1000*m:ℕ):ℝ)*((2*m-3:ℕ):ℝ)*((s+err:ℕ):ℝ) < ((2*d+2000*m*n*d:ℕ):ℝ) := by exact_mod_cast h2
  simp only [hc, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h1' h2'
  have hq : (0:ℝ) ≤ 2*(m:ℝ)-3 := by linarith
  have hl' := mul_le_mul_of_nonneg_left ((div_le_iff₀ hdR).mp hl) hq
  have hu' := mul_le_mul_of_nonneg_left ((le_div_iff₀ hdR).mp hu) (show (0:ℝ) ≤ 1000*(m:ℝ)*(2*(m:ℝ)-3) by positivity)
  constructor
  · by_contra! hn
    have hn' := mul_nonpos_of_nonpos_of_nonneg hn hdR.le
    nlinarith only [h1', hl', hn']
  · by_contra! hn
    have hn' := mul_lt_mul_of_pos_right hn hdR
    simp only [Nat.cast_add] at hu'
    nlinarith only [h2', hu', hn']

lemma ofloor (m n : ℕ) (hm : 10^9 ≤ m)
    (hd : 0 < Real.log 2 * ((m:ℝ)-3/2)-n)
    (he : (m:ℝ)*(Real.log 2 * ((m:ℝ)-3/2)-n) ≤ 1/1000) :
    (⌊(n:ℝ)/Real.log 2+1/2⌋ : ℤ).toNat + 2 = m := by
  have hmR : (10:ℝ)^9 ≤ m := by exact_mod_cast hm
  have hl : 0 < Real.log 2 := by linarith [ocoarse.1]
  have hh : Real.log 2 * ((m:ℝ)-3/2)-n ≤ 1/1000 := by
    nlinarith only [he, mul_nonneg (show 0 ≤ (m:ℝ)-1 by linarith) hd.le]
  have hf : ⌊(n:ℝ)/Real.log 2+1/2⌋ = ((m-2:ℕ):ℤ) := by
    apply Int.floor_eq_iff.mpr
    rw [Int.cast_natCast, Nat.cast_sub (show 2 ≤ m by omega), Nat.cast_ofNat]
    constructor
    · rw [← sub_le_iff_le_add, le_div_iff₀ hl]
      nlinarith [ocoarse.1]
    · rw [← lt_sub_iff_add_lt, div_lt_iff₀ hl]
      nlinarith only [hd]
  rw [hf, Int.toNat_natCast]
  omega

end OMA.A332Check

open OMA.A332Check

set_option maxRecDepth 10000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a332101.main) := by
  intro H
  obtain ⟨hm, h1, h2⟩ := onum
  obtain ⟨hd, he⟩ := ocompare om on os od oe hm odpos h1 h2 olog.1 olog.2
  have hF : OMA.S_oeis_a332101.firstSum on = om := (H.1 on).trans (ofloor om on hm hd he)
  have hs := oest om on hm he
  let S : Set ℕ := {m : ℕ | 0 < m ∧ m^on ≤ ∑ k ∈ Ico 1 m, k^on}
  change sInf S = om at hF
  have hS : S.Nonempty := by
    by_contra hE
    have he' : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hE
    rw [he', Nat.sInf_empty] at hF
    omega
  have h := Nat.sInf_mem hS
  rw [hF] at h
  have hle : om^on ≤ ∑ k ∈ Ico 1 om, k^on := h.2
  exact (not_lt_of_ge (by exact_mod_cast hle)) hs