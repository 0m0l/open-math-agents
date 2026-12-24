import OMAReductions.R_mo_468040_R2_H2_R1
import Mathlib

/-!
# A strict central coefficient bound at size 72

Use the 75th roots, a copy threshold of 891/1000, and a lower bound from
five-point arcs at the cube roots. Pairing opposite displacements allows
a rational product bound. In the high-loss range we average over shifted
transversals and use an exact triple moment. The argument works directly
over the reals and uses no floating point computations.

Joint work by Codex and Antigravity, building on the team's proof for
sizes at least 100. Credit to vidyarthi for the question and @lightsmite for the statement and @yuka30240
for the original grid and copying method.
-/

namespace AT3
open Finset
noncomputable section

def inner (x y : ℂ) : ℝ := (x * star y).re
def side (x y : ℂ) : ℝ := (x * star y).im
def pair {m n : ℕ} (K : Fin m → Fin m → ℝ) (A B : Fin n → Fin m) :=
  ∏ i, ∏ j, K (A i) (B j)
def term {m n : ℕ} (K : Fin m → Fin m → ℝ) (X : Fin 3 → Fin n → Fin m) :=
  pair K (X 0) (X 1) * pair K (X 0) (X 2) * pair K (X 1) (X 2)

variable {n m : ℕ}

private theorem scalar (r s t : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : |s| ≤ 1) (ht : |t| ≤ 1) :
    (1-r*s)*(1-r*t)*(1-s*t) ≤ 2 := by
  obtain ⟨hl,hu⟩ := abs_le.mp hs
  obtain ⟨hl',hu'⟩ := abs_le.mp ht
  have aux (a b : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) :
      (1+a)*(1+b)*(1-a*b) ≤ 2 := by
    calc
      _ ≤ (2*(1+a*b))*(1-a*b) := by
        apply mul_le_mul_of_nonneg_right
        · nlinarith [mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hb')]
        · exact sub_nonneg.mpr (mul_le_one₀ ha' hb hb')
      _ ≤ _ := by nlinarith [sq_nonneg (a*b)]
  have mix (a b : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : -1 ≤ b) (hb' : b ≤ 0) :
      (1-r*a)*(1-r*b)*(1-a*b) ≤ 2 := by
    rw [mul_assoc, mul_comm]
    refine le_trans ?_ (aux r a hr hr' ha ha')
    have : 0 ≤ 1-r*a := sub_nonneg.mpr (mul_le_one₀ hr' ha ha')
    have h1 : 0 ≤ 1-r*b := by nlinarith
    have h2 : 0 ≤ 1-a*b := by nlinarith
    gcongr <;> nlinarith
  rcases le_total 0 s with h|h <;> rcases le_total 0 t with g|g
  · have h1 := mul_le_one₀ hr' h hu
    have h2 := mul_le_one₀ hr' g hu'
    have h3 := mul_le_one₀ hu g hu'
    exact le_trans (mul_le_one₀ (mul_le_one₀ (by nlinarith) (by linarith) (by nlinarith))
      (by linarith) (by nlinarith)) (by norm_num)
  · exact mix s t h hu hl' g
  · rw [mul_comm (1-r*s),mul_comm s t]
    exact mix t s g hu' hl h
  · have H := aux (-s) (-t) (by linarith) (by linarith) (by linarith) (by linarith)
    rw [neg_mul_neg] at H
    have h1 : 0 ≤ 1-r*s := by nlinarith
    have h2 : 0 ≤ 1-r*t := by nlinarith
    have h3 : 0 ≤ 1-s*t := by nlinarith [mul_nonneg (show 0 ≤ 1+s by linarith) (show 0 ≤ -t by linarith)]
    refine le_trans ?_ H
    gcongr <;> nlinarith

theorem inner_bound (x y : ℂ) (hx : ‖x‖ ≤ 1) : |inner x y| ≤ ‖y‖ := by
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul, norm_star]
  exact mul_le_of_le_one_left (norm_nonneg _) hx

theorem inner_comm (x y : ℂ) : inner x y = inner y x := by
  simp only [inner, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem separate (u v w : ℂ) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (h : 2 < (1-inner u w)*(1-inner v w)*(1-inner u v)) :
    side u w * side v w < 0 := by
  by_contra! hbad
  have H := abs_le.mp ((inner_bound u v hu).trans hv)
  by_cases h0 : w = 0
  · simp [h0,inner] at h
    simp [inner] at H
    linarith
  have hr := norm_pos_iff.mpr h0
  have b (x : ℂ) (hx : ‖x‖ ≤ 1) : |inner x w / ‖w‖| ≤ 1 := by
    rw [abs_div, abs_of_pos hr]
    exact (div_le_one hr).mpr (inner_bound x w hx)
  have hc := scalar ‖w‖ _ _ hr.le hw (b u hu) (b v hv)
  rw [mul_div_cancel₀ _ hr.ne',mul_div_cancel₀ _ hr.ne'] at hc
  have hi : inner u w / ‖w‖ * (inner v w / ‖w‖) ≤ inner u v := by
    rw [div_mul_div_comm,div_le_iff₀ (by positivity),← sq,← Complex.normSq_eq_norm_sq]
    have hi : inner u v * Complex.normSq w = inner u w * inner v w + side u w * side v w := by
      simp only [inner, side, Complex.star_def, Complex.normSq_apply, Complex.mul_re,
        Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    rw [hi]
    linarith
  have hn (x : ℂ) (hx : ‖x‖ ≤ 1) : 0 ≤ 1 - inner x w :=
    sub_nonneg.mpr ((le_abs_self _).trans ((inner_bound x w hx).trans hw))
  exact (not_lt.mpr hc) (h.trans_le (mul_le_mul_of_nonneg_left (sub_le_sub_left hi _)
    (mul_nonneg (hn u hu) (hn v hv))))

def avg (z : Fin n → ℂ) : ℂ := (∑ i, z i) / n

lemma norm_avg (z : Fin n → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) : ‖avg z‖ ≤ 1 := by
  rw [avg,norm_div,Complex.norm_natCast]
  rcases n.eq_zero_or_pos with h|h
  · simp [h]
  refine (div_le_one (by positivity)).mpr ((norm_sum_le _ _).trans ?_)
  simpa using sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ => hz i)

lemma avg_dot (z : Fin n → ℂ) (w : ℂ) : inner (avg z) w = (∑ i, inner (z i) w) / n := by
  unfold avg inner
  rw [div_mul_eq_mul_div, sum_mul, Complex.div_natCast_re, Complex.re_sum]

lemma avg_side (z : Fin n → ℂ) (w : ℂ) : side (avg z) w = (∑ i, side (z i) w) / n := by
  unfold avg side
  rw [div_mul_eq_mul_div, sum_mul, Complex.div_natCast_im, Complex.im_sum]

lemma gm (hn : 0 < n) (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∏ i, x i ≤ ((∑ i, x i) / n) ^ n := by
  have h := Real.geom_mean_le_arith_mean univ (fun _ => 1) x (by simp)
    (by simpa using hn) (fun i _ => hx i)
  simp at h
  have hp := prod_nonneg (s := univ) (fun i _ => hx i)
  have hh := pow_le_pow_left₀ (Real.rpow_nonneg hp _) h n
  rwa [← Real.rpow_mul_natCast hp,inv_mul_cancel₀ (by positivity),
    Real.rpow_one] at hh

def row (K : Fin m → Fin m → ℝ) (x : Fin m) (B : Fin n → Fin m) :=
  ∏ i, |K x (B i)|

def score (K : Fin m → Fin m → ℝ) (x : Fin m) (B C : Fin n → Fin m) :=
  (row K x B * row K x C)^n * |pair K B C|

def center (z : Fin m → ℂ) (A : Fin n → Fin m) := avg (z ∘ A)

lemma row_nn (K : Fin m → Fin m → ℝ) (x : Fin m) (A : Fin n → Fin m) :
    0 ≤ row K x A := prod_nonneg (fun _ _ => abs_nonneg _)

lemma score_nn (K : Fin m → Fin m → ℝ) (x : Fin m) (B C : Fin n → Fin m) :
    0 ≤ score K x B C := mul_nonneg
  (pow_nonneg (mul_nonneg (row_nn ..) (row_nn ..)) _) (abs_nonneg _)

lemma pair_abs (K : Fin m → Fin m → ℝ) (A B : Fin n → Fin m) :
    |pair K A B| = ∏ i, row K (A i) B := by simp only [pair,row,abs_prod]

variable {K : Fin m → Fin m → ℝ} {z : Fin m → ℂ}

lemma cnorm (hz : ∀ i, ‖z i‖ = 1) (A : Fin n → Fin m) :
    ‖center z A‖ ≤ 1 := norm_avg _ (fun _ => (hz _).le)

lemma avg_sq (hn : 0 < n) (x : ℂ) (A : Fin n → Fin m) :
    (∑ i, 2 * (1 - inner x (z (A i)))) / n = 2 * (1-inner x (center z A)) := by
  simp only [← mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    center, inner_comm x, avg_dot, Function.comp_apply]
  field_simp

lemma row_sq (hn : 0 < n) (hk : ∀ i j, K i j ^ 2 = 2 * (1 - inner (z i) (z j)))
    (x : Fin m) (A : Fin n → Fin m) :
    row K x A ^ 2 ≤ (2 * (1 - inner (z x) (center z A)))^n := by
  have H := gm hn (fun i => K x (A i) ^ 2) (fun _ => sq_nonneg _)
  simp only [hk, avg_sq hn] at H
  simpa only [row, ← prod_pow, sq_abs,hk] using H

lemma pair_sq (hn : 0 < n) (hk : ∀ i j, K i j ^ 2 = 2 * (1 - inner (z i) (z j)))
    (A B : Fin n → Fin m) :
    |pair K A B| ^ 2 ≤ (2 * (1 - inner (center z A) (center z B)))^(n^2) := by
  have h (i : Fin n) : 0 ≤ 2 * (1 - inner (center z B) (z (A i))) := by
    rw [inner_comm, ← avg_sq hn]
    simp only [← hk]
    exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  have H := gm hn _ h
  rw [avg_sq hn, inner_comm] at H
  rw [pair_abs,← prod_pow, sq n, pow_mul]
  refine le_trans ?_ (pow_le_pow_left₀ (prod_nonneg fun i _ => h i) H n)
  rw [← prod_pow]
  exact prod_le_prod (fun _ _ => sq_nonneg _) fun i _ => by
    rw [inner_comm]
    exact row_sq hn hk _ _

lemma large_side (hn : 0 < n) (hz : ∀ i, ‖z i‖ = 1)
    (hk : ∀ i j, K i j ^ 2 = 2 * (1 - inner (z i) (z j)))
    (x : Fin m) (A B : Fin n → Fin m)
    (h : ((770/1000) * Real.sqrt 27) ^ (n^2) < score K x A B) :
    side (z x) (center z B) * side (center z A) (center z B) < 0 := by
  apply separate _ _ _ (hz x).le (cnorm hz A) (cnorm hz B)
  by_contra! hbad
  have hc := mul_le_mul (row_sq hn hk x A) (row_sq hn hk x B) (sq_nonneg _)
    ((sq_nonneg _).trans (row_sq hn hk x A))
  have hr := pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hc n
  have H := mul_le_mul hr (pair_sq hn hk A B) (sq_nonneg _)
    ((pow_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) _).trans hr)
  have L := pow_lt_pow_left₀ h (by positivity) (show 2 ≠ (0:ℕ) by decide)
  rw [score, mul_pow _ |pair K A B|, pow_right_comm (row K x A * row K x B),
    mul_pow (row K x A)] at L
  have R := L.trans_le H
  rw [pow_right_comm _ (n^2) 2, mul_pow _ _ 2, Real.sq_sqrt (by norm_num)] at R
  rw [← mul_pow _ _ n, ← pow_mul _ n n, ← sq n, ← mul_pow _ _ (n^2)] at R
  have h0 (a b : ℂ) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : 0 ≤ 1-inner a b :=
    sub_nonneg.mpr ((le_abs_self _).trans ((inner_bound a b ha).trans hb))
  have h1 := h0 _ _ (hz x).le (cnorm hz A)
  have h2 := h0 _ _ (hz x).le (cnorm hz B)
  have h3 := h0 _ _ (cnorm hz A) (cnorm hz B)
  exact (not_le_of_gt R) (pow_le_pow_left₀ (by positivity) (by nlinarith only [hbad]) _)

lemma pair_comm_abs (hk : ∀ i j, K i j ^ 2 = 2 * (1 - inner (z i) (z j)))
    (A B : Fin n → Fin m) : |pair K A B| = |pair K B A| := by
  have h (x y : Fin m) : |K x y| = |K y x| := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs (K y x), hk, hk, inner_comm]
  simp only [pair, abs_prod]
  rw [prod_comm]
  exact prod_congr rfl fun _ _ => prod_congr rfl fun _ _ => h _ _

lemma score_swap (hk : ∀ i j, K i j ^ 2 = 2 * (1 - inner (z i) (z j)))
    (x : Fin m) (A B : Fin n → Fin m) : score K x A B = score K x B A := by
  rw [score, score, pair_comm_abs hk, mul_comm (row K x A)]

def Big (K : Fin m → Fin m → ℝ) (A B C : Fin n → Fin m) : Prop :=
  ∀ i, ((770/1000) * Real.sqrt 27) ^ (n^2) < score K (A i) B C

lemma big_swap (hk : ∀ i j, K i j ^ 2 = 2 * (1 - inner (z i) (z j)))
    {A B C : Fin n → Fin m} (h : Big K A B C) : Big K A C B := by
  intro i
  rw [score_swap hk]
  exact h i

lemma positive_pair (hn : 0 < n) (hz : ∀ i, ‖z i‖ = 1)
    (hk : ∀ i j, K i j ^ 2 = 2 * (1 - inner (z i) (z j)))
    (hs : ∀ A B : Fin n → Fin m, ∀ c : ℂ,
      (∀ i j, side (z (A i)) c * side (z (B j)) c < 0) → 0 < pair K A B)
    {A B C : Fin n → Fin m} (hA : Big K A B C) (hB : Big K B A C) :
    0 < pair K A B := by
  have : NeZero n := ⟨hn.ne'⟩
  have h1 (i) := large_side hn hz hk _ _ _ (hA i)
  have h2 (j) := large_side hn hz hk _ _ _ (hB j)
  have h3 : side (center z A) (center z C) * side (center z B) (center z C) < 0 := by
    rw [show center z A = avg (z ∘ A) from rfl, avg_side,div_mul_eq_mul_div, sum_mul]
    apply div_neg_of_neg_of_pos _ (by positivity)
    simpa using sum_lt_sum_of_nonempty univ_nonempty (fun i _ => h1 i)
  apply hs _ _ (center z C)
  intro i j
  have hx := mul_pos_of_neg_of_neg (h1 i) (h2 j)
  by_contra! h
  have hy := mul_nonpos_of_nonneg_of_nonpos h h3.le
  nlinarith only [hx,hy]

def mass (K : Fin m → Fin m → ℝ) (A B C : Fin n → Fin m) :=
  |pair K A B| * |pair K A C| * |pair K B C|

lemma mass_nn (K : Fin m → Fin m → ℝ) (A B C : Fin n → Fin m) :
    0 ≤ mass K A B C := by unfold mass; positivity

lemma mass_eq (K : Fin m → Fin m → ℝ) (X : Fin 3 → Fin n → Fin m) :
    |term K X| = mass K (X 0) (X 1) (X 2) := by simp only [term, abs_mul, mass]

lemma prod_score (K : Fin m → Fin m → ℝ) (A B C : Fin n → Fin m) :
    ∏ i, score K (A i) B C = mass K A B C ^ n := by
  simp only [score, prod_mul_distrib, prod_pow, mass, pair_abs, prod_const,
    card_univ, Fintype.card_fin, mul_pow]

lemma copy_score (K : Fin m → Fin m → ℝ) (A B C : Fin n → Fin m) (i : Fin n) (x : Fin m) :
    mass K A B C ^ n * score K x B C =
      mass K (Function.update A i x) B C ^ n * score K (A i) B C := by
  rw [← prod_score, ← prod_score, ← mul_prod_erase _ _ (mem_univ i),
    ← mul_prod_erase _ (fun j => score K (Function.update A i x j) B C) (mem_univ i)]
  have he : ∏ j ∈ univ.erase i, score K (Function.update A i x j) B C =
      ∏ j ∈ univ.erase i, score K (A j) B C := by
    refine prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [he, Function.update_self]
  ring

lemma copy_bound (hn : 0 < n) (K : Fin m → Fin m → ℝ) (A B C : Fin n → Fin m)
    (h : ¬ Big K A B C)
    (hM : ((891/1000) * Real.sqrt 27) ^ (n^2) < mass K A B C) :
    ∃ (i : Fin n) (x : Fin m), mass K A B C ≤
      (770/891 : ℝ)^n * mass K (Function.update A i x) B C := by
  unfold Big at h
  push Not at h
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ : ∃ j, ((891/1000) * Real.sqrt 27) ^ (n^2) < score K (A j) B C := by
    by_contra! hno
    have H := prod_le_prod (s := univ) (fun j _ => score_nn K (A j) B C) (fun j _ => hno j)
    rw [prod_score,prod_const,card_univ,Fintype.card_fin] at H
    exact (not_lt.mpr H) (pow_lt_pow_left₀ hM (by positivity) hn.ne')
  refine ⟨i,A j,?_⟩
  apply (pow_le_pow_iff_left₀ (mass_nn ..)
    (mul_nonneg (by positivity) (mass_nn ..)) hn.ne').mp
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < ((891/1000) * Real.sqrt 27) ^ (n^2)
    by positivity)
  have he : ((770/891:ℝ)^n)^n * ((891/1000) * Real.sqrt 27) ^ (n^2) =
      ((770/1000) * Real.sqrt 27) ^ (n^2) := by
    rw [← pow_mul, ← sq, ← mul_pow]
    congr 1
    ring
  refine le_trans (mul_le_mul_of_nonneg_left hj.le (pow_nonneg (mass_nn ..) _)) ?_
  rw [copy_score,mul_pow ((770/891:ℝ)^n), mul_right_comm, he, mul_comm _ (mass _ _ _ _ ^ n)]
  exact mul_le_mul_of_nonneg_left hi (pow_nonneg (mass_nn ..) _)

abbrev State (n m : ℕ) := Fin 3 → Fin n → Fin m

def change (X : State n m) (a : Fin 3) (i : Fin n) (x : Fin m) :=
  Function.update X a (Function.update (X a) i x)

lemma choice (hn : 0 < n) (hz : ∀ i, ‖z i‖ = 1)
    (hk : ∀ i j, K i j ^ 2 = 2 * (1 - inner (z i) (z j)))
    (hs : ∀ A B : Fin n → Fin m, ∀ c : ℂ,
      (∀ i j, side (z (A i)) c * side (z (B j)) c < 0) → 0 < pair K A B)
    (X : State n m) (hx : term K X < 0)
    (hM : ((891/1000) * Real.sqrt 27) ^ (n^2) < |term K X|) :
    ∃ (a : Fin 3) (i : Fin n) (x : Fin m), |term K X| ≤
      (770/891 : ℝ)^n * |term K (change X a i x)| := by
  have B (A B C : Fin n → Fin m) : mass K B A C = mass K A B C := by
    rw [mass, mass, pair_comm_abs hk B A]
    ring
  have C (A B C : Fin n → Fin m) : mass K C A B = mass K A B C := by
    rw [mass, mass, pair_comm_abs hk C A, pair_comm_abs hk C B]
    ring
  rw [mass_eq] at hM ⊢
  by_cases h0 : Big K (X 0) (X 1) (X 2)
  · by_cases h1 : Big K (X 1) (X 0) (X 2)
    · by_cases h2 : Big K (X 2) (X 0) (X 1)
      · have u := positive_pair hn hz hk hs h0 h1
        have v := positive_pair hn hz hk hs (big_swap hk h0) h2
        have w := positive_pair hn hz hk hs (big_swap hk h1) (big_swap hk h2)
        exact (not_lt.mpr (mul_pos (mul_pos u v) w).le hx).elim
      obtain ⟨i,x,h⟩ := copy_bound hn K _ _ _ h2 (by rwa [C])
      refine ⟨2,i,x,?_⟩
      rw [C (X 0) (X 1) (X 2), C (X 0) (X 1) (Function.update _ i x)] at h
      simpa [mass_eq,change,Function.update_apply] using h
    obtain ⟨i,x,h⟩ := copy_bound hn K _ _ _ h1 (by rwa [B])
    refine ⟨1,i,x,?_⟩
    rw [B (X 0) (X 1) (X 2), B (X 0) (Function.update _ i x)] at h
    simpa [mass_eq,change,Function.update_apply] using h
  obtain ⟨i,x,h⟩ := copy_bound hn K _ _ _ h0 hM
  exact ⟨0,i,x,by simpa [mass_eq,change,Function.update_apply] using h⟩

lemma swap_sum (a : Fin 3) (i : Fin n) (f : State n m → ℝ) :
    ∑ X : State n m, ∑ x, f (change X a i x) = m * ∑ X, f X := by
  let g : (State n m × Fin m) → State n m × Fin m :=
    fun p => (change p.1 a i p.2, p.1 a i)
  have hg : Function.Involutive g := by
    rintro ⟨X,x⟩
    simp [g, change]
  have h := Equiv.sum_comp (hg.toPerm) (fun p => f p.1)
  simp only [Fintype.sum_prod_type] at h
  change (∑ X : State n m, ∑ x, f (change X a i x)) =
    ∑ X : State n m, ∑ _x : Fin m, f X at h
  rw [h]
  simp [mul_sum]

lemma total (K : Fin m → Fin m → ℝ) (n : ℕ) :
    (∑ X : State n m, ∑ a, ∑ i, ∑ x, |term K (change X a i x)|) =
      (3*n*m:ℝ) * ∑ X : State n m, |term K X| := by
  rw [sum_comm]
  have h (a : Fin 3) : (∑ X : State n m, ∑ i, ∑ x, |term K (change X a i x)|) =
      (n:ℝ) * (m * ∑ X : State n m, |term K X|) := by
    rw [sum_comm]
    simp_rw [swap_sum (m := m) (n := n) a _ (fun Y => |term K Y|)]
    simp
  simp_rw [h]
  simp
  ring


open scoped Fin.CommRing

private lemma lower_gm {ι : Type} [Fintype ι] [Nonempty ι]
    (x : ℝ) (hx : 0 ≤ x) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i)
    (hp : x ^ Fintype.card ι ≤ ∏ i, f i) :
    (Fintype.card ι : ℝ) * x ≤ ∑ i, f i := by
  have hc : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have h := Real.geom_mean_le_arith_mean univ (fun _ : ι => 1) f
    (by intros; norm_num) (by simpa using hc) (fun i _ => hf i)
  simp only [Real.rpow_one, sum_const, card_univ, nsmul_eq_mul, mul_one, one_mul] at h
  have he := Real.rpow_le_rpow (pow_nonneg hx _) hp (inv_nonneg.mpr hc.le)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, mul_inv_cancel₀ hc.ne', Real.rpow_one] at he
  rw [mul_comm]
  exact (le_div_iff₀ hc).mp (he.trans h)

private abbrev LowerAssignments (n : ℕ) := Fin 3 → Fin n → Fin 5

private lemma lower_edge {n : ℕ} (a b : Fin 3) (hab : a < b) (i j : Fin n)
    (f : Fin 5 → Fin 5 → ℝ) (hf : ∀ u v, 0 ≤ f u v) (t : ℝ) (ht : 0 ≤ t)
    (hp : t ^ 25 ≤ ∏ u, ∏ v, f u v) :
    t ^ Fintype.card (LowerAssignments n) ≤
      ∏ Y : LowerAssignments n, f (Y a i) (Y b j) := by
  let L := LowerAssignments n
  let h (u v : Fin 5) (Y : L) := f (Y a i + u) (Y b j + v)
  have he (u v : Fin 5) :
      (∏ Y : L, h u v Y) = ∏ Y : L, f (Y a i) (Y b j) := by
    let shift : L := fun c _ => if c = a then u else v
    refine Eq.trans ?_ (Equiv.prod_comp (Equiv.addRight shift) (fun Y : L => f (Y a i) (Y b j)))
    refine prod_congr rfl fun Y _ => ?_
    change f (Y a i + u) (Y b j + v) = f (Y a i + shift a i) (Y b j + shift b j)
    simp [shift, hab.ne']
  have hr (Y : L) : (∏ u, ∏ v, h u v Y) = ∏ u, ∏ v, f u v := by
    have hz (u : Fin 5) : (∏ v, h u v Y) = ∏ v, f (Y a i + u) v :=
      Equiv.prod_comp (Equiv.addLeft (Y b j)) (fun v => f (Y a i + u) v)
    simp_rw [hz]
    exact Equiv.prod_comp (Equiv.addLeft (Y a i)) (fun u => ∏ v, f u v)
  apply le_of_pow_le_pow_left₀ (n := 25) (by decide) (prod_nonneg fun _ _ => hf _ _)
  calc
    _ = (t ^ 25) ^ Fintype.card L := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ ≤ (∏ u, ∏ v, f u v) ^ Fintype.card L := pow_le_pow_left₀ (pow_nonneg ht _) hp _
    _ = ∏ Y : L, ∏ u, ∏ v, h u v Y := by simp [hr]
    _ = ∏ u, ∏ v, ∏ Y : L, h u v Y := by
      rw [prod_comm]
      exact prod_congr rfl fun _ _ => prod_comm
    _ = _ := by simp [he, ← pow_mul, L]

private lemma lower_pair {n m : ℕ} (K : Fin m → Fin m → ℝ)
    (g : Fin 3 → Fin 5 → Fin m) (t : ℝ) (ht : 0 ≤ t) (a b : Fin 3) (hab : a < b)
    (hp : t^25 ≤ ∏ i, ∏ j, |K (g a i) (g b j)|) :
    (t ^ (n^2)) ^ Fintype.card (LowerAssignments n) ≤
      ∏ Y : LowerAssignments n, |pair K (fun i => g a (Y a i)) (fun j => g b (Y b j))| := by
  let L := LowerAssignments n
  let f := fun (i j : Fin n) (Y : LowerAssignments n) => |K (g a (Y a i)) (g b (Y b j))|
  calc
    _ = ∏ _i : Fin n, ∏ _j : Fin n, t ^ Fintype.card L := by
      simp only [prod_const, card_univ, Fintype.card_fin, ← pow_mul, L]
      ring
    _ ≤ ∏ i, ∏ j, ∏ Y, f i j Y := by
      refine prod_le_prod (fun _ _ => prod_nonneg fun _ _ => pow_nonneg ht _) fun i _ => ?_
      refine prod_le_prod (fun _ _ => pow_nonneg ht _) fun j _ => ?_
      exact lower_edge a b hab i j (fun u v => |K (g a u) (g b v)|)
        (fun _ _ => abs_nonneg _) t ht hp
    _ = ∏ Y, ∏ i, ∏ j, f i j Y := by
      symm
      rw [prod_comm]
      exact prod_congr rfl fun _ _ => prod_comm
    _ = _ := by simp only [pair, Finset.abs_prod, f]

theorem lower72 {n m : ℕ} (K : Fin m → Fin m → ℝ) (g : Fin 3 → Fin 5 → Fin m)
    (hg : ∀ a, Function.Injective (g a)) (t : ℝ) (ht : 0 ≤ t)
    (hprod : ∀ a b, a < b → t^25 ≤ ∏ i, ∏ j, |K (g a i) (g b j)|) :
    (5:ℝ)^(3*n) * t^(3*n^2) ≤ ∑ X : Fin 3 → Fin n → Fin m, |term K X| := by
  classical
  let E : LowerAssignments n → Fin 3 → Fin n → Fin m := fun Y a i => g a (Y a i)
  have he : Function.Injective E := by
    intro Y Z hy
    funext a i
    exact hg a (congrFun (congrFun hy a) i)
  have hp (a b : Fin 3) (hab : a < b) :
      (t ^ (n^2)) ^ Fintype.card (LowerAssignments n) ≤
        ∏ Y, |pair K (E Y a) (E Y b)| :=
    lower_pair K g t ht a b hab (hprod a b hab)
  have hall : (t ^ (3*n^2)) ^ Fintype.card (LowerAssignments n) ≤
      ∏ Y, |term K (E Y)| := by
    simp only [term, abs_mul, prod_mul_distrib]
    rw [Nat.mul_comm 3, pow_mul, pow_right_comm, pow_succ, sq]
    exact mul_le_mul (mul_le_mul (hp 0 1 (by decide)) (hp 0 2 (by decide))
      (by positivity) (prod_nonneg fun _ _ => abs_nonneg _))
      (hp 1 2 (by decide)) (by positivity) (by positivity)
  have hc : (Fintype.card (LowerAssignments n) : ℝ) = 5 ^ (3*n) := by
    simp [LowerAssignments, ← pow_mul, Nat.mul_comm]
  calc
    _ = (Fintype.card (LowerAssignments n) : ℝ) * t^(3*n^2) := by rw [hc]
    _ ≤ ∑ Y, |term K (E Y)| := lower_gm _ (pow_nonneg ht _) _ (fun _ => abs_nonneg _) hall
    _ = ∑ X ∈ univ.image E, |term K X| := by rw [sum_image he.injOn]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _)

section UpperShift
variable {n m : ℕ}

private def uMean {ι : Type} [Fintype ι] (f : ι → ℝ) : ℝ :=
  (∑ i, f i) / Fintype.card ι

private lemma uMean_gm {ι : Type} [Fintype ι] [Nonempty ι]
    (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∏ i, f i ≤ uMean f ^ Fintype.card ι := by
  have hn : 0 < Fintype.card ι := Fintype.card_pos
  have h := Real.geom_mean_le_arith_mean univ (fun _ => 1) f (by simp)
    (by simpa using hn) (fun i _ => hf i)
  simp at h
  have hp := prod_nonneg (s := univ) (fun i _ => hf i)
  have hh := pow_le_pow_left₀ (Real.rpow_nonneg hp _) h (Fintype.card ι)
  rwa [← Real.rpow_mul_natCast hp, inv_mul_cancel₀ (by positivity), Real.rpow_one] at hh

private def uTriangle (K : Fin m → Fin m → ℝ) (X : Fin 3 → Fin n → Fin m)
    (i : Fin n) (d : Fin n × Fin n) : ℝ :=
  K (X 0 i) (X 1 (i+d.1)) * K (X 0 i) (X 2 (i+d.2)) *
    K (X 1 (i+d.1)) (X 2 (i+d.2))

private def uShift (K : Fin m → Fin m → ℝ) (X : Fin 3 → Fin n → Fin m)
    (d : Fin n × Fin n) : ℝ :=
  ∏ i, (uTriangle K X i d)^2

private lemma uTriangle_prod [NeZero n] (K : Fin m → Fin m → ℝ)
    (X : Fin 3 → Fin n → Fin m) (i : Fin n) :
    (∏ d : Fin n × Fin n, uTriangle K X i d) =
      (∏ j, K (X 0 i) (X 1 j))^n * (∏ j, K (X 0 i) (X 2 j))^n *
        pair K (X 1) (X 2) := by
  let f (j k : Fin n) := K (X 0 i) (X 1 j) * K (X 0 i) (X 2 k) * K (X 1 j) (X 2 k)
  have he : (∏ d : Fin n × Fin n, uTriangle K X i d) = ∏ j, ∏ k, f j k := by
    rw [Fintype.prod_prod_type]
    calc
      _ = ∏ j : Fin n, ∏ k, f (i+j) k :=
        prod_congr rfl fun j _ => Equiv.prod_comp (Equiv.addLeft i) (f (i+j))
      _ = _ := Equiv.prod_comp (Equiv.addLeft i) (fun j => ∏ k, f j k)
  rw [he]
  simp only [f, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_pow, pair]

private lemma uShift_prod [NeZero n] (K : Fin m → Fin m → ℝ)
    (X : Fin 3 → Fin n → Fin m) :
    (∏ d, uShift K X d) = ((term K X)^2)^n := by
  unfold uShift
  simp_rw [prod_pow]
  rw [prod_comm]
  simp_rw [uTriangle_prod]
  rw [prod_mul_distrib, prod_mul_distrib, prod_pow, prod_pow, prod_const, card_univ,
    Fintype.card_fin]
  unfold term pair
  simp only [mul_pow, ← pow_mul, Nat.mul_comm n 2]

private lemma uShift_le [NeZero n] (K : Fin m → Fin m → ℝ)
    (X : Fin 3 → Fin n → Fin m) :
    0 ≤ uMean (uShift K X) ∧ (term K X)^2 ≤ uMean (uShift K X)^n := by
  have hf (d) : 0 ≤ uShift K X d := prod_nonneg (fun _ _ => sq_nonneg _)
  have hm : 0 ≤ uMean (uShift K X) :=
    div_nonneg (sum_nonneg fun i _ => hf i) (Nat.cast_nonneg _)
  have h := uMean_gm _ hf
  rw [uShift_prod, Fintype.card_prod, Fintype.card_fin, pow_mul] at h
  exact ⟨hm, le_of_pow_le_pow_left₀ (NeZero.ne n) (pow_nonneg hm n) h⟩

private def uShiftEquiv [NeZero n] (m : ℕ) (d : Fin n × Fin n) :
    (Fin 3 → Fin n → Fin m) ≃ (Fin n → Fin m × Fin m × Fin m) where
  toFun X i := (X 0 i, X 1 (i+d.1), X 2 (i+d.2))
  invFun Y := ![fun i => (Y i).1, fun i => (Y (i-d.1)).2.1, fun i => (Y (i-d.2)).2.2]
  left_inv X := by
    funext a i
    fin_cases a <;> simp
  right_inv Y := by
    funext i
    simp

private lemma uShift_sum [NeZero n] (K : Fin m → Fin m → ℝ) (d : Fin n × Fin n) :
    (∑ X : Fin 3 → Fin n → Fin m, uShift K X d) =
      (∑ x : Fin m, ∑ y : Fin m, ∑ z : Fin m, (K x y * K x z * K y z)^2)^n := by
  let f (q : Fin m × Fin m × Fin m) := (K q.1 q.2.1 * K q.1 q.2.2 * K q.2.1 q.2.2)^2
  calc
    _ = ∑ Y : Fin n → Fin m × Fin m × Fin m, ∏ i, f (Y i) :=
      Equiv.sum_comp (uShiftEquiv m d) (fun Y => ∏ i, f (Y i))
    _ = (∑ q, f q)^n := (Fintype.sum_pow f n).symm
    _ = _ := by simp only [Fintype.sum_prod_type, f]

private lemma uShift_min {t M z : ℝ} (hn : 2 ≤ n) (ht : 0 < t)
    (hm : 0 ≤ M) (hz : z^2 ≤ M^n) :
    min |z| (t^(n^2)) ≤ t^(n*(n-2)) * M := by
  let u := min |z| (t^(n^2))
  have hu : 0 ≤ u := le_min (abs_nonneg _) (by positivity)
  have hu₂ : u^2 ≤ M^n := by
    have h := pow_le_pow_left₀ hu (min_le_left |z| (t^(n^2))) 2
    rw [sq_abs] at h
    exact h.trans hz
  apply le_of_pow_le_pow_left₀ (n := n) (by omega) (by positivity)
  calc
    u^n = u^(n-2) * u^2 := by rw [← pow_add, Nat.sub_add_cancel hn]
    _ ≤ (t^(n^2))^(n-2) * M^n := mul_le_mul
      (pow_le_pow_left₀ hu (min_le_right _ _) _) hu₂ (sq_nonneg _) (by positivity)
    _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul, show n^2*(n-2) = n*(n-2)*n by ring]

theorem upper72 {n m : ℕ} (hn : 2 ≤ n) (K : Fin m → Fin m → ℝ) (t : ℝ) (ht : 0 < t)
    (hM : (∑ x : Fin m, ∑ y : Fin m, ∑ z : Fin m, (K x y * K x z * K y z)^2)
      ≤ 8 * (m:ℝ)^3) :
    (∑ X : Fin 3 → Fin n → Fin m, min |term K X| (t^(n^2))) ≤
      t^(n*(n-2)) * (8 * (m:ℝ)^3)^n := by
  let : NeZero n := ⟨by omega⟩
  have hc : 0 < (Fintype.card (Fin n × Fin n) : ℝ) := by positivity
  calc
    _ ≤ ∑ X : Fin 3 → Fin n → Fin m, t^(n*(n-2)) * uMean (uShift K X) := by
      refine sum_le_sum fun X _ => ?_
      exact uShift_min hn ht (uShift_le K X).1 (uShift_le K X).2
    _ = t^(n*(n-2)) *
        (∑ x : Fin m, ∑ y : Fin m, ∑ z : Fin m, (K x y * K x z * K y z)^2)^n := by
      rw [← mul_sum]
      unfold uMean
      rw [← sum_div, sum_comm]
      simp_rw [uShift_sum K]
      rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hc.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hM _) (by positivity)

end UpperShift

private lemma copy_small72 :
    (770/891:ℝ)^72 * (3*(72:ℝ)*75) ≤ 9/20 := by norm_num

set_option maxHeartbeats 600000 in
private lemma high_small_base :
    ((891/1000:ℝ)*Real.sqrt 27)^70 * (8*75^3) ≤
      (19/20:ℝ) * (5^3 * (17233/10000 : ℝ)^216) := by
  have he : ((891/1000:ℝ)*Real.sqrt 27)^70 = ((891/1000:ℝ)^2*27)^35 := by
    rw [show (70:ℕ) = 2*35 by decide, pow_mul, mul_pow, Real.sq_sqrt (by norm_num)]
  rw [he]
  norm_num

private lemma high_small72 :
    ((891/1000:ℝ)*Real.sqrt 27)^(72*(72-2)) * (8*75^3)^72 ≤
      (1/25:ℝ)*((5:ℝ)^(3*72) * (17233/10000 : ℝ)^(3*72^2)) := by
  have h := pow_le_pow_left₀ (by positivity) high_small_base 72
  rw [mul_pow, mul_pow (19/20:ℝ), mul_pow ((5:ℝ)^3), ← pow_mul, ← pow_mul, ← pow_mul] at h
  have hs : (19/20:ℝ)^72 ≤ 1/25 := by norm_num
  exact h.trans (mul_le_mul_of_nonneg_right hs (by positivity))

theorem analytic72 {n m : ℕ} (hn : 2 ≤ n)
    (K : Fin m → Fin m → ℝ) (z : Fin m → ℂ)
    (hz : ∀ i, ‖z i‖ = 1) (hk : ∀ i j, K i j ^ 2 = 2 * (1 - inner (z i) (z j)))
    (hs : ∀ A B : Fin n → Fin m, ∀ c : ℂ,
      (∀ i j, side (z (A i)) c * side (z (B j)) c < 0) → 0 < pair K A B)
    (hM : (∑ x : Fin m, ∑ y : Fin m, ∑ u : Fin m, (K x y * K x u * K y u)^2)
      ≤ 8 * (m:ℝ)^3)
    (harc : (5:ℝ)^(3*n) * (17233/10000 : ℝ)^(3*n^2) ≤ ∑ X : State n m, |term K X|)
    (hcap : ((891/1000:ℝ)*Real.sqrt 27)^(n*(n-2)) * (8*(m:ℝ)^3)^n ≤
      (1/25:ℝ)*((5:ℝ)^(3*n) * (17233/10000 : ℝ)^(3*n^2)))
    (hcp : (770/891:ℝ)^n * (3*(n:ℝ)*m) ≤ 9/20) :
    0 < ∑ X : Fin 3 → Fin n → Fin m, term K X := by
  let F : State n m → ℝ := fun X => |term K X|
  let g : State n m → ℝ := fun X => ∑ a, ∑ i, ∑ x, F (change X a i x)
  let t : ℝ := (891/1000 * Real.sqrt 27) ^ (n^2)
  let r : ℝ := (770/891:ℝ)^n
  have ht : 0 ≤ t := by unfold t; positivity
  have hr : 0 ≤ r := by unfold r; positivity
  have hg (X : State n m) : 0 ≤ g X := sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  have bound (X : State n m) :
      F X - term K X ≤ 2 * min (F X) t + (2*r) * g X := by
    have hmin : 0 ≤ min (F X) t := le_min (abs_nonneg _) ht
    rcases lt_or_ge (term K X) 0 with h|h
    · have hF : F X = -term K X := abs_of_neg h
      by_cases hM : t < F X
      · obtain ⟨a,i,x,he⟩ := choice (by omega) hz hk hs X h hM
        have hle : F (change X a i x) ≤ g X := by
          refine le_trans ?_ (single_le_sum (f := fun b => ∑ j, ∑ y, F (change X b j y))
            (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ a))
          refine le_trans ?_ (single_le_sum (f := fun j => ∑ y, F (change X a j y))
            (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ i))
          exact single_le_sum (f := fun y => F (change X a i y)) (fun _ _ => abs_nonneg _) (mem_univ x)
        have hle' : F X ≤ r * g X := he.trans (mul_le_mul_of_nonneg_left hle hr)
        linarith
      rw [min_eq_left (le_of_not_gt hM)]
      linarith [mul_nonneg hr (hg X)]
    have hF : F X = term K X := abs_of_nonneg h
    linarith [mul_nonneg hr (hg X)]
  have hsumm := sum_le_sum (s := univ) (fun X _ => bound X)
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum] at hsumm
  have hsum : ∑ X, g X = 3*n*m * ∑ X, F X := total K n
  rw [hsum] at hsumm
  have hpos : 0 < ∑ X, F X := lt_of_lt_of_le (by positivity) harc
  have hh : (∑ X, min (F X) t) ≤ (1/25 : ℝ) * ∑ X, F X :=
    (upper72 hn K (891/1000 * Real.sqrt 27) (by positivity) hM).trans
      (hcap.trans (mul_le_mul_of_nonneg_left harc (by norm_num)))
  change r * _ ≤ _ at hcp
  linarith only [hsumm,hh,hpos,mul_le_mul_of_nonneg_right hcp hpos.le]

end
end AT3

namespace ATGrid

open Finset MvPolynomial OMA.S_mo_468040

noncomputable section

/-! ### Part 1: General homogeneous lower bound and central coefficient criterion -/

def centralDeg (k n : ℕ) : (Fin k ×ₗ Fin n) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun _ => (k - 1) * n / 2)

def centralCoeff (k n : ℕ) : ℤ :=
  (graphPolynomial (completeMultipartite k n)).coeff (centralDeg k n)

lemma centralDeg_apply (k n : ℕ) (v : Fin k ×ₗ Fin n) :
    centralDeg k n v = (k - 1) * n / 2 := by
  simp [centralDeg]

lemma card_lex_fin (k n : ℕ) : Fintype.card (Fin k ×ₗ Fin n) = k * n := by
  rw [Fintype.card_congr (ofLex : (Fin k ×ₗ Fin n) ≃ Fin k × Fin n),
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

lemma completeMultipartite_adj (k n : ℕ) (u v : Fin k ×ₗ Fin n) :
    (completeMultipartite k n).Adj u v ↔ (ofLex u).1 ≠ (ofLex v).1 := by
  simp only [completeMultipartite, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · exact h.symm
  · intro h
    refine ⟨?_, Or.inl h⟩
    intro heq
    exact h (by rw [heq])

def crossEdges (k n : ℕ) : Finset ((Fin k ×ₗ Fin n) × (Fin k ×ₗ Fin n)) :=
  Finset.univ.filter fun p => (ofLex p.1).1 < (ofLex p.2).1

lemma graphPolynomial_completeMultipartite (k n : ℕ) :
    graphPolynomial (completeMultipartite k n) =
      ∏ p ∈ crossEdges k n, (X p.1 - X p.2 : MvPolynomial (Fin k ×ₗ Fin n) ℤ) := by
  classical
  unfold graphPolynomial crossEdges
  congr 1
  ext p
  simp only [mem_filter, mem_univ, true_and, completeMultipartite_adj]
  constructor
  · rintro ⟨hlt, hne⟩
    rcases Prod.Lex.lt_iff.mp hlt with h1 | ⟨h1, _⟩
    · exact h1
    · exact (hne h1).elim
  · intro h1
    exact ⟨Prod.Lex.lt_iff.mpr (Or.inl h1), ne_of_lt h1⟩

lemma card_crossEdges (k n : ℕ) :
    (crossEdges k n).card = k * (k - 1) / 2 * n ^ 2 := by
  classical
  let e : ((Fin k × Fin k) × (Fin n × Fin n)) ≃
      ((Fin k ×ₗ Fin n) × (Fin k ×ₗ Fin n)) :=
    { toFun := fun q => (toLex (q.1.1, q.2.1), toLex (q.1.2, q.2.2))
      invFun := fun p => (((ofLex p.1).1, (ofLex p.2).1), ((ofLex p.1).2, (ofLex p.2).2))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have hmap : crossEdges k n =
      ((univ.filter fun ab : Fin k × Fin k => ab.1 < ab.2) ×ˢ
        (univ : Finset (Fin n × Fin n))).map e.toEmbedding := by
    ext p
    simp only [crossEdges, mem_filter, mem_univ, true_and, mem_map, mem_product,
      Equiv.coe_toEmbedding]
    constructor
    · intro h
      refine ⟨(((ofLex p.1).1, (ofLex p.2).1), ((ofLex p.1).2, (ofLex p.2).2)), ⟨h, trivial⟩, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact hq.1
  rw [hmap, card_map, card_product, card_univ, Fintype.card_prod, Fintype.card_fin, ← sq]
  congr 1
  have hlt : (univ.filter fun ab : Fin k × Fin k => ab.1 < ab.2).card =
      (Finset.range k).sum id := by
    have hfib : (univ.filter fun ab : Fin k × Fin k => ab.1 < ab.2).card =
        ∑ b : Fin k, ((univ.filter fun ab : Fin k × Fin k => ab.1 < ab.2).filter
          fun ab => ab.2 = b).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext ab
        simp
      · intro b1 _ b2 _ hne
        simp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro ab hab1 hab2
        simp only [mem_filter] at hab1 hab2
        exact hne (hab1.2.symm.trans hab2.2)
    rw [hfib]
    have hcard : ∀ b : Fin k,
        ((univ.filter fun ab : Fin k × Fin k => ab.1 < ab.2).filter fun ab => ab.2 = b).card =
          b.val := by
      intro b
      have hbij : ((univ.filter fun ab : Fin k × Fin k => ab.1 < ab.2).filter fun ab => ab.2 = b).card =
          (Finset.range b.val).card := by
        refine Finset.card_bij (fun ab _ => ab.1.val) ?_ ?_ ?_
        · intro ab hab
          simp only [mem_filter, mem_univ, true_and] at hab
          rw [hab.2] at hab
          exact Finset.mem_range.mpr hab.1
        · intro ab1 hab1 ab2 hab2 heq
          simp only [mem_filter, mem_univ, true_and] at hab1 hab2
          exact Prod.ext (Fin.ext heq) (hab1.2.trans hab2.2.symm)
        · intro x hx
          rw [Finset.mem_range] at hx
          exact ⟨(⟨x, lt_trans hx b.2⟩, b), by simp only [mem_filter, mem_univ, true_and]; exact ⟨hx, trivial⟩, rfl⟩
      rw [hbij, Finset.card_range]
    simp_rw [hcard]
    rw [Fin.sum_univ_eq_sum_range (fun i => i) k]
    rfl
  rw [hlt]
  clear e hmap hlt
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, id_eq, ih]
    have hm1 : 2 * (m * (m - 1) / 2) = m * (m - 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
    have hm2 : 2 * ((m + 1) * m / 2) = (m + 1) * m := by
      have hev : Even ((m + 1) * m) := by
        rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
        · exact ⟨(m + 1) * r, by rw [hr]; ring⟩
        · exact ⟨(r + 1) * m, by rw [hr]; ring⟩
      exact Nat.mul_div_cancel' hev.two_dvd
    have hsub : m + 1 - 1 = m := by omega
    rw [hsub]
    have hmul : 2 * (m * (m - 1) / 2 + m) = 2 * ((m + 1) * m / 2) := by
      rw [mul_add, hm1, hm2]
      cases m with
      | zero => simp
      | succ t => simp; ring
    omega

lemma card_incident_crossEdges (k n : ℕ) (v : Fin k ×ₗ Fin n) :
    ((crossEdges k n).filter fun p => p.1 = v ∨ p.2 = v).card = (k - 1) * n := by
  classical
  let s1 := (crossEdges k n).filter fun p => p.1 = v
  let s2 := (crossEdges k n).filter fun p => p.2 = v
  have hunion : ((crossEdges k n).filter fun p => p.1 = v ∨ p.2 = v) = s1 ∪ s2 := by
    ext p; simp [s1, s2, and_or_left]
  have hdisj : Disjoint s1 s2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [s1, s2, crossEdges, mem_filter, mem_univ, true_and] at hp1 hp2
    rw [hp1.2, hp2.2] at hp1
    exact lt_irrefl _ hp1.1
  rw [hunion, card_union_of_disjoint hdisj]
  have hs1 : s1.card = (univ.filter fun u : Fin k ×ₗ Fin n => (ofLex v).1 < (ofLex u).1).card := by
    refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
    · intro p hp
      simp only [s1, crossEdges, mem_filter, mem_univ, true_and] at hp ⊢
      rw [hp.2] at hp
      exact hp.1
    · intro p1 hp1 p2 hp2 heq
      simp only [s1, mem_filter] at hp1 hp2
      exact Prod.ext (hp1.2.trans hp2.2.symm) heq
    · intro u hu
      simp only [mem_filter, mem_univ, true_and] at hu
      exact ⟨(v, u), by simp [s1, crossEdges, hu], rfl⟩
  have hs2 : s2.card = (univ.filter fun u : Fin k ×ₗ Fin n => (ofLex u).1 < (ofLex v).1).card := by
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      simp only [s2, crossEdges, mem_filter, mem_univ, true_and] at hp ⊢
      rw [hp.2] at hp
      exact hp.1
    · intro p1 hp1 p2 hp2 heq
      simp only [s2, mem_filter] at hp1 hp2
      exact Prod.ext heq (hp1.2.trans hp2.2.symm)
    · intro u hu
      simp only [mem_filter, mem_univ, true_and] at hu
      exact ⟨(u, v), by simp [s2, crossEdges, hu], rfl⟩
  rw [hs1, hs2, ← card_union_of_disjoint]
  · have hfilt : (univ.filter fun u : Fin k ×ₗ Fin n => (ofLex v).1 < (ofLex u).1) ∪
        (univ.filter fun u : Fin k ×ₗ Fin n => (ofLex u).1 < (ofLex v).1) =
        univ.filter (fun u : Fin k ×ₗ Fin n => (ofLex u).1 ≠ (ofLex v).1) := by
      ext u
      simp only [mem_union, mem_filter, mem_univ, true_and]
      exact ⟨fun h => by rcases h with h | h; exact (ne_of_lt h).symm; exact ne_of_lt h,
        fun h => (lt_or_gt_of_ne h).symm⟩
    rw [hfilt]
    have hcomp : (univ.filter fun u : Fin k ×ₗ Fin n => (ofLex u).1 ≠ (ofLex v).1).card +
        (univ.filter fun u : Fin k ×ₗ Fin n => (ofLex u).1 = (ofLex v).1).card = k * n := by
      have hdisj2 : Disjoint (univ.filter fun u : Fin k ×ₗ Fin n => (ofLex u).1 ≠ (ofLex v).1)
          (univ.filter fun u : Fin k ×ₗ Fin n => (ofLex u).1 = (ofLex v).1) := by
        rw [Finset.disjoint_left]
        intro u h1 h2
        exact (mem_filter.mp h1).2 (mem_filter.mp h2).2
      rw [← card_union_of_disjoint hdisj2]
      have hu : (univ.filter fun u : Fin k ×ₗ Fin n => (ofLex u).1 ≠ (ofLex v).1) ∪
          (univ.filter fun u : Fin k ×ₗ Fin n => (ofLex u).1 = (ofLex v).1) = univ := by
        ext u; simp [em']
      rw [hu, card_univ, card_lex_fin]
    have heq_card : (univ.filter fun u : Fin k ×ₗ Fin n => (ofLex u).1 = (ofLex v).1).card = n := by
      have hbij : (univ.filter fun u : Fin k ×ₗ Fin n => (ofLex u).1 = (ofLex v).1) =
          (univ : Finset (Fin n)).map
            ⟨fun j => toLex ((ofLex v).1, j), fun j1 j2 h => (Prod.mk.inj (congrArg ofLex h)).2⟩ := by
        ext u
        simp only [mem_filter, mem_univ, true_and, mem_map]
        constructor
        · intro h
          refine ⟨(ofLex u).2, ?_⟩
          apply Equiv.injective ofLex
          exact Prod.ext h.symm rfl
        · rintro ⟨j, rfl⟩
          rfl
      rw [hbij, card_map, card_univ, Fintype.card_fin]
    have hk1 : 1 ≤ k := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) (ofLex v).1.isLt)
    have hmul : (k - 1) * n + n = k * n := by
      calc (k - 1) * n + n = (k - 1 + 1) * n := by ring
      _ = k * n := by rw [Nat.sub_add_cancel hk1]
    omega
  · rw [Finset.disjoint_left]
    intro u hu1 hu2
    simp only [mem_filter, mem_univ, true_and] at hu1 hu2
    exact lt_asymm hu1 hu2

lemma support_prod_sub_X {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (V × V)) (d : V →₀ ℕ)
    (hd : d ∈ (∏ p ∈ E, (X p.1 - X p.2 : MvPolynomial V ℤ)).support) :
    (∑ v : V, d v) = E.card ∧ ∀ v : V, d v ≤ (E.filter fun p => p.1 = v ∨ p.2 = v).card := by
  classical
  induction E using Finset.induction_on generalizing d with
  | empty =>
    simp only [prod_empty] at hd
    have h1 : (1 : MvPolynomial V ℤ) = monomial 0 1 := rfl
    rw [h1, MvPolynomial.support_monomial] at hd
    simp only [one_ne_zero, ↓reduceIte, mem_singleton] at hd
    subst hd
    simp
  | @insert e s hes ih =>
    rw [prod_insert hes, sub_mul] at hd
    have hsub : d ∈ (X e.1 * ∏ p ∈ s, (X p.1 - X p.2 : MvPolynomial V ℤ)).support ∨
        d ∈ (X e.2 * ∏ p ∈ s, (X p.1 - X p.2 : MvPolynomial V ℤ)).support := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub] at hd
      by_contra h
      have h1 : (X e.1 * ∏ p ∈ s, (X p.1 - X p.2 : MvPolynomial V ℤ)).coeff d = 0 := by
        by_contra hc
        exact h (Or.inl (MvPolynomial.mem_support_iff.mpr hc))
      have h2 : (X e.2 * ∏ p ∈ s, (X p.1 - X p.2 : MvPolynomial V ℤ)).coeff d = 0 := by
        by_contra hc
        exact h (Or.inr (MvPolynomial.mem_support_iff.mpr hc))
      rw [h1, h2, sub_self] at hd
      exact hd rfl
    have hstep : ∀ a : V, (a = e.1 ∨ a = e.2) →
        d ∈ (X a * ∏ p ∈ s, (X p.1 - X p.2 : MvPolynomial V ℤ)).support →
        (∑ v : V, d v) = (insert e s).card ∧
        ∀ v : V, d v ≤ ((insert e s).filter fun p => p.1 = v ∨ p.2 = v).card := by
      intro a ha hda
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hda
      obtain ⟨xy, hxy_mem, hxy_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hda
      have hx_ne : (X a : MvPolynomial V ℤ).coeff xy.1 ≠ 0 := left_ne_zero_of_mul hxy_ne
      have hq_ne : (∏ p ∈ s, (X p.1 - X p.2 : MvPolynomial V ℤ)).coeff xy.2 ≠ 0 :=
        right_ne_zero_of_mul hxy_ne
      rw [MvPolynomial.coeff_X] at hx_ne
      have hd1_eq : xy.1 = Finsupp.single a 1 := by
        by_contra hne
        rw [if_neg (Ne.symm hne)] at hx_ne
        exact hx_ne rfl
      have hd_eq : Finsupp.single a 1 + xy.2 = d := by
        rw [← hd1_eq]
        exact mem_antidiagonal.mp hxy_mem
      have hd2 : xy.2 ∈ (∏ p ∈ s, (X p.1 - X p.2 : MvPolynomial V ℤ)).support :=
        MvPolynomial.mem_support_iff.mpr hq_ne
      obtain ⟨hsum, hdeg⟩ := ih xy.2 hd2
      rw [← hd_eq]
      refine ⟨?_, ?_⟩
      · rw [card_insert_of_notMem hes]
        have h1 : ∑ v : V, ((Finsupp.single a 1 + xy.2 : V →₀ ℕ) v) =
            (∑ v : V, (Finsupp.single a 1 : V →₀ ℕ) v) + ∑ v : V, xy.2 v := by
          rw [← Finset.sum_add_distrib]
          rfl
        rw [h1, hsum]
        have hsingle : ∑ v : V, (Finsupp.single a 1 : V →₀ ℕ) v = 1 := by
          simp [Finsupp.single_apply]
        rw [hsingle]
        omega
      · intro v
        have hdv : ((Finsupp.single a 1 + xy.2 : V →₀ ℕ) v) = (if a = v then 1 else 0) + xy.2 v := by
          simp [Finsupp.single_apply]
        rw [hdv, Finset.filter_insert]
        by_cases hev : e.1 = v ∨ e.2 = v
        · rw [if_pos hev, card_insert_of_notMem (fun h => hes (Finset.mem_filter.mp h).1)]
          have hle := hdeg v
          split_ifs <;> omega
        · rw [if_neg hev]
          have hav : a ≠ v := by
            intro h
            subst h
            exact hev (ha.imp Eq.symm Eq.symm)
          rw [if_neg hav, zero_add]
          exact hdeg v
    rcases hsub with h1 | h2
    · exact hstep e.1 (Or.inl rfl) h1
    · exact hstep e.2 (Or.inr rfl) h2

lemma support_degree_and_bound {k n : ℕ} (hn : Even n) (d : (Fin k ×ₗ Fin n) →₀ ℕ)
    (hd : d ∈ (graphPolynomial (completeMultipartite k n)).support) :
    (∑ v, d v) = (k * n) * ((k - 1) * n / 2) ∧ ∀ v, d v ≤ (k - 1) * n := by
  classical
  rw [graphPolynomial_completeMultipartite] at hd
  obtain ⟨hsum, hdeg⟩ := support_prod_sub_X (crossEdges k n) d hd
  refine ⟨?_, ?_⟩
  · rw [hsum, card_crossEdges]
    obtain ⟨h, rfl⟩ := hn
    have h2 : 2 ∣ k * (k - 1) := Nat.even_mul_pred_self k |>.two_dvd
    obtain ⟨q, hq⟩ := h2
    have hmul : k * (k - 1) / 2 * (h + h) ^ 2 = k * (h + h) * ((k - 1) * (h + h) / 2) := by
      have hr : (k - 1) * (h + h) / 2 = (k - 1) * h := by
        rw [show (k - 1) * (h + h) = 2 * ((k - 1) * h) by ring, Nat.mul_div_right _ (by omega)]
      rw [hr]
      have hl : k * (k - 1) / 2 = q := by rw [hq, Nat.mul_div_right _ (by omega)]
      rw [hl]
      have h2eq : 2 * (q * (h + h) ^ 2) = 2 * (k * (h + h) * ((k - 1) * h)) := by
        calc 2 * (q * (h + h) ^ 2) = (2 * q) * (h + h) ^ 2 := by ring
        _ = k * (k - 1) * (h + h) ^ 2 := by rw [hq]
        _ = 2 * (k * (h + h) * ((k - 1) * h)) := by ring
      omega
    exact hmul
  · intro v
    exact (hdeg v).trans (le_of_eq (card_incident_crossEdges k n v))

lemma graphPolynomial_ne_zero (k n : ℕ) :
    graphPolynomial (completeMultipartite k n) ≠ 0 := by
  rw [graphPolynomial_completeMultipartite]
  refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
  simp only [crossEdges, mem_filter, mem_univ, true_and] at hp
  intro h0
  have h1 : (X p.1 - X p.2 : MvPolynomial (Fin k ×ₗ Fin n) ℤ).coeff (Finsupp.single p.1 1) = 0 := by
    rw [h0, MvPolynomial.coeff_zero]
  rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_X, MvPolynomial.coeff_X, if_pos rfl] at h1
  have hne : p.2 ≠ p.1 := by
    intro heq
    rw [heq] at hp
    exact lt_irrefl _ hp
  have hsne : Finsupp.single p.2 (1 : ℕ) ≠ Finsupp.single p.1 1 := by
    intro heq
    have := congrArg (fun f : (Fin k ×ₗ Fin n) →₀ ℕ => f p.2) heq
    simp [hne] at this
  rw [if_neg hsne] at h1
  norm_num at h1

theorem lower (k n : ℕ) (hk : 2 ≤ k) (hn0 : 0 < n) (hn : Even n) :
    (k - 1) * n / 2 + 1 ≤ alonTarsi (completeMultipartite k n) := by
  classical
  unfold alonTarsi
  have hsupp : (graphPolynomial (completeMultipartite k n)).support.Nonempty :=
    MvPolynomial.support_nonempty.mpr (graphPolynomial_ne_zero k n)
  obtain ⟨d0, hd0⟩ := hsupp
  have hne : {m : ℕ | ∃ d ∈ (graphPolynomial (completeMultipartite k n)).support, ∀ v, d v < m}.Nonempty :=
    ⟨(k - 1) * n + 1, d0, hd0, fun v =>
      Nat.lt_succ_of_le ((support_degree_and_bound hn d0 hd0).2 v)⟩
  apply le_csInf hne
  rintro m ⟨d, hd, hlt⟩
  obtain ⟨hsum, _⟩ := support_degree_and_bound hn d hd
  have hkn : 0 < k * n := Nat.mul_pos (by omega) hn0
  have hm0 : 0 < m := by
    have v0 : Fin k ×ₗ Fin n := toLex (⟨0, by omega⟩, ⟨0, hn0⟩)
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) (hlt v0)
  have hle : ∑ v : Fin k ×ₗ Fin n, d v ≤ ∑ _v : Fin k ×ₗ Fin n, (m - 1) := by
    apply Finset.sum_le_sum
    intro v _
    have := hlt v
    omega
  simp only [Finset.sum_const, Finset.card_univ, card_lex_fin, smul_eq_mul] at hle
  rw [hsum] at hle
  have hle' : (k - 1) * n / 2 ≤ m - 1 := Nat.le_of_mul_le_mul_left hle hkn
  omega

theorem alonTarsi_eq_of_central_ne_zero (k n : ℕ) (hk : 2 ≤ k) (hn0 : 0 < n) (hn : Even n)
    (hC : centralCoeff k n ≠ 0) :
    alonTarsi (completeMultipartite k n) = (k - 1) * n / 2 + 1 := by
  classical
  have hmem : centralDeg k n ∈ (graphPolynomial (completeMultipartite k n)).support :=
    MvPolynomial.mem_support_iff.mpr hC
  apply le_antisymm
  · exact Nat.sInf_le ⟨centralDeg k n, hmem, fun v => by rw [centralDeg_apply]; omega⟩
  · exact lower k n hk hn0 hn

/-! ### Part 2: Complete proof for `k = 2` -/

lemma prod_X_eq_monomial {V : Type*} {ι : Type*} [DecidableEq V]
    (s : Finset ι) (f : ι → V) :
    (∏ q ∈ s, (X (f q) : MvPolynomial V ℤ)) =
      monomial (∑ q ∈ s, Finsupp.single (f q) 1) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [monomial_zero']
  | @insert a t hat ih =>
    rw [prod_insert hat, sum_insert hat, ih]
    have hx : (X (f a) : MvPolynomial V ℤ) = monomial (Finsupp.single (f a) 1) 1 := rfl
    rw [hx, monomial_mul, one_mul]

lemma prod_neg_X_eq_monomial {V : Type*} {ι : Type*} [DecidableEq V]
    (s : Finset ι) (f : ι → V) :
    (∏ q ∈ s, (-X (f q) : MvPolynomial V ℤ)) =
      monomial (∑ q ∈ s, Finsupp.single (f q) 1) ((-1 : ℤ) ^ s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [monomial_zero']
  | @insert a t hat ih =>
    rw [prod_insert hat, sum_insert hat, card_insert_of_notMem hat, ih]
    have hx : (-X (f a) : MvPolynomial V ℤ) = monomial (Finsupp.single (f a) 1) (-1) := by
      ext d
      rw [MvPolynomial.coeff_neg, MvPolynomial.coeff_X, MvPolynomial.coeff_monomial]
      split_ifs <;> simp
    rw [hx, monomial_mul, pow_succ']

lemma centralCoeff_two_pos (n : ℕ) (hn0 : 0 < n) (hn : Even n) :
    0 < centralCoeff 2 n := by
  classical
  obtain ⟨h, rfl⟩ := hn
  have hh0 : 0 < h := by omega
  unfold centralCoeff
  rw [graphPolynomial_completeMultipartite]
  let e : Fin (h + h) × Fin (h + h) ≃
      {p : (Fin 2 ×ₗ Fin (h + h)) × (Fin 2 ×ₗ Fin (h + h)) // p ∈ crossEdges 2 (h + h)} :=
    { toFun := fun q => ⟨(toLex (0, q.1), toLex (1, q.2)), by simp [crossEdges]⟩
      invFun := fun p => ((ofLex p.1.1).2, (ofLex p.1.2).2)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := by
        rintro ⟨⟨u, v⟩, hp⟩
        simp only [crossEdges, mem_filter, mem_univ, true_and] at hp
        have hu0 : (ofLex u).1 = 0 := by
          have h1 := (ofLex u).1.isLt
          have h2 := (ofLex v).1.isLt
          ext; change (ofLex u).1.val = 0; omega
        have hv1 : (ofLex v).1 = 1 := by
          have h1 := (ofLex u).1.isLt
          have h2 := (ofLex v).1.isLt
          ext; change (ofLex v).1.val = 1; omega
        apply Subtype.ext
        apply Prod.ext
        · apply Equiv.injective ofLex
          exact Prod.ext hu0.symm rfl
        · apply Equiv.injective ofLex
          exact Prod.ext hv1.symm rfl }
  have hprod : (∏ p ∈ crossEdges 2 (h + h),
        (X p.1 - X p.2 : MvPolynomial (Fin 2 ×ₗ Fin (h + h)) ℤ)) =
      ∏ q : Fin (h + h) × Fin (h + h),
        (X (toLex ((0 : Fin 2), q.1)) + (-X (toLex ((1 : Fin 2), q.2)))) := by
    rw [← Finset.prod_coe_sort (crossEdges 2 (h + h))]
    rw [← Equiv.prod_comp e]
    refine Finset.prod_congr rfl fun q _ => ?_
    simp [e, sub_eq_add_neg]
  rw [hprod, Finset.prod_add, MvPolynomial.coeff_sum]
  let degS (S : Finset (Fin (h + h) × Fin (h + h))) : (Fin 2 ×ₗ Fin (h + h)) →₀ ℕ :=
    (∑ q ∈ S, Finsupp.single (toLex ((0 : Fin 2), q.1)) 1) +
      (∑ q ∈ univ \ S, Finsupp.single (toLex ((1 : Fin 2), q.2)) 1)
  have hterm : ∀ S ∈ (univ : Finset (Fin (h + h) × Fin (h + h))).powerset,
      ((∏ q ∈ S, (X (toLex ((0 : Fin 2), q.1)) : MvPolynomial (Fin 2 ×ₗ Fin (h + h)) ℤ)) *
        (∏ q ∈ univ \ S, (-X (toLex ((1 : Fin 2), q.2))))).coeff (centralDeg 2 (h + h)) =
      if degS S = centralDeg 2 (h + h) then 1 else 0 := by
    intro S _
    rw [prod_X_eq_monomial, prod_neg_X_eq_monomial, monomial_mul, one_mul,
      MvPolynomial.coeff_monomial]
    by_cases hdeg : degS S = centralDeg 2 (h + h)
    · rw [if_pos hdeg, if_pos hdeg]
      have hcard : (univ \ S).card = (h + h) * h := by
        have hsum1 : ∑ j : Fin (h + h), degS S (toLex ((1 : Fin 2), j)) = (univ \ S).card := by
          have heval : ∀ j : Fin (h + h),
              degS S (toLex ((1 : Fin 2), j)) = ((univ \ S).filter fun q => q.2 = j).card := by
            intro j
            simp only [degS, Finsupp.coe_add, Pi.add_apply, Finsupp.finsetSum_apply,
              Finsupp.single_apply]
            have hz : ∑ q ∈ S, (if toLex ((0 : Fin 2), q.1) = toLex ((1 : Fin 2), j) then 1 else 0) = 0 := by
              refine Finset.sum_eq_zero fun q _ => ?_
              rw [if_neg]
              intro heq
              exact Fin.zero_ne_one (Prod.mk.inj (congrArg ofLex heq)).1
            rw [hz, zero_add, Finset.card_filter]
            refine Finset.sum_congr rfl fun q _ => ?_
            have hiff : toLex ((1 : Fin 2), q.2) = toLex ((1 : Fin 2), j) ↔ q.2 = j :=
              ⟨fun heq => (Prod.mk.inj (congrArg ofLex heq)).2, fun heq => by rw [heq]⟩
            simp [hiff]
          simp_rw [heval]
          rw [← Finset.card_biUnion]
          · congr 1
            ext q
            simp
          · intro j1 _ j2 _ hne
            simp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro q hq1 hq2
            simp only [mem_filter] at hq1 hq2
            exact hne (hq1.2.symm.trans hq2.2)
        have hsum2 : ∑ j : Fin (h + h), centralDeg 2 (h + h) (toLex ((1 : Fin 2), j)) =
            (h + h) * h := by
          simp only [centralDeg_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]
          have hd : (2 - 1) * (h + h) / 2 = h := by omega
          rw [hd]
        rw [← hsum1, hdeg, hsum2]
      rw [hcard, show (h + h) * h = 2 * (h * h) by ring, pow_mul]
      norm_num
    · rw [if_neg hdeg, if_neg hdeg]
  rw [Finset.sum_congr rfl hterm]
  let S0 : Finset (Fin (h + h) × Fin (h + h)) :=
    univ.filter fun q => (q.1.val + q.2.val) % (h + h) < h
  have hS0 : degS S0 = centralDeg 2 (h + h) := by
    ext v
    rw [centralDeg_apply]
    have hd : (2 - 1) * (h + h) / 2 = h := by omega
    rw [hd]
    simp only [degS, Finsupp.coe_add, Pi.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply]
    have hv_cases : (ofLex v).1 = 0 ∨ (ofLex v).1 = 1 := by
      have hlt := (ofLex v).1.isLt
      by_cases h0 : (ofLex v).1.val = 0
      · exact Or.inl (Fin.ext h0)
      · exact Or.inr (Fin.ext (by omega))
    rcases hv_cases with hv0 | hv1
    · have hv_eq : v = toLex ((0 : Fin 2), (ofLex v).2) := by
        apply Equiv.injective ofLex; exact Prod.ext hv0 rfl
      rw [hv_eq]
      have hz : ∑ q ∈ univ \ S0, (if toLex ((1 : Fin 2), q.2) = toLex ((0 : Fin 2), (ofLex v).2) then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun q _ => ?_
        rw [if_neg]
        intro heq
        exact Fin.zero_ne_one (Prod.mk.inj (congrArg ofLex heq)).1.symm
      rw [hz, add_zero]
      have hcard : ∑ q ∈ S0, (if toLex ((0 : Fin 2), q.1) = toLex ((0 : Fin 2), (ofLex v).2) then 1 else 0) =
          (univ.filter fun j : Fin (h + h) => ((ofLex v).2.val + j.val) % (h + h) < h).card := by
        have h1 : ∑ q ∈ S0, (if toLex ((0 : Fin 2), q.1) = toLex ((0 : Fin 2), (ofLex v).2) then 1 else 0) =
            (S0.filter fun q => q.1 = (ofLex v).2).card := by
          rw [Finset.card_filter]
          refine Finset.sum_congr rfl fun q _ => ?_
          have hiff : toLex ((0 : Fin 2), q.1) = toLex ((0 : Fin 2), (ofLex v).2) ↔ q.1 = (ofLex v).2 :=
            ⟨fun h => (Prod.mk.inj (congrArg ofLex h)).2, fun h => by rw [h]⟩
          simp [hiff]
        rw [h1]
        refine Finset.card_bij (fun q _ => q.2) ?_ ?_ ?_
        · intro q hq
          simp only [S0, mem_filter, mem_univ, true_and] at hq ⊢
          rw [← hq.2]; exact hq.1
        · intro q1 hq1 q2 hq2 heq
          simp only [mem_filter] at hq1 hq2
          exact Prod.ext (hq1.2.trans hq2.2.symm) heq
        · intro j hj
          simp only [mem_filter, mem_univ, true_and] at hj
          exact ⟨((ofLex v).2, j), by simp [S0, hj], rfl⟩
      rw [hcard]
      let i0 := (ofLex v).2.val
      have hi0 : i0 < h + h := (ofLex v).2.isLt
      have hbij : (univ.filter fun j : Fin (h + h) => (i0 + j.val) % (h + h) < h).card =
          (Finset.range h).card := by
        refine Finset.card_bij (fun j _ => (i0 + j.val) % (h + h)) ?_ ?_ ?_
        · intro j hj
          simp only [mem_filter, mem_univ, true_and] at hj
          exact Finset.mem_range.mpr hj
        · intro j1 _ j2 _ heq
          have hj1 := j1.isLt; have hj2 := j2.isLt
          ext
          by_cases h1 : i0 + j1.val < h + h <;> by_cases h2 : i0 + j2.val < h + h
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at heq; omega
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega),
              Nat.mod_eq_of_lt (by omega)] at heq; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt h2] at heq; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega
        · intro r hr
          rw [Finset.mem_range] at hr
          refine ⟨⟨(r + (h + h) - i0) % (h + h), Nat.mod_lt _ (by omega)⟩, ?_, ?_⟩
          · simp only [mem_filter, mem_univ, true_and]
            have hmod : (i0 + (r + (h + h) - i0) % (h + h)) % (h + h) = r := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                show i0 + (r + (h + h) - i0) = r + (h + h) by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hmod]; exact hr
          · rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
              show i0 + (r + (h + h) - i0) = r + (h + h) by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hbij, Finset.card_range]
    · have hv_eq : v = toLex ((1 : Fin 2), (ofLex v).2) := by
        apply Equiv.injective ofLex; exact Prod.ext hv1 rfl
      rw [hv_eq]
      have hz : ∑ q ∈ S0, (if toLex ((0 : Fin 2), q.1) = toLex ((1 : Fin 2), (ofLex v).2) then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun q _ => ?_
        rw [if_neg]
        intro heq
        exact Fin.zero_ne_one (Prod.mk.inj (congrArg ofLex heq)).1
      rw [hz, zero_add]
      have hcard : ∑ q ∈ univ \ S0, (if toLex ((1 : Fin 2), q.2) = toLex ((1 : Fin 2), (ofLex v).2) then 1 else 0) =
          (univ.filter fun i : Fin (h + h) => h ≤ (i.val + (ofLex v).2.val) % (h + h)).card := by
        have h1 : ∑ q ∈ univ \ S0, (if toLex ((1 : Fin 2), q.2) = toLex ((1 : Fin 2), (ofLex v).2) then 1 else 0) =
            ((univ \ S0).filter fun q => q.2 = (ofLex v).2).card := by
          rw [Finset.card_filter]
          refine Finset.sum_congr rfl fun q _ => ?_
          have hiff : toLex ((1 : Fin 2), q.2) = toLex ((1 : Fin 2), (ofLex v).2) ↔ q.2 = (ofLex v).2 :=
            ⟨fun h => (Prod.mk.inj (congrArg ofLex h)).2, fun h => by rw [h]⟩
          simp [hiff]
        rw [h1]
        refine Finset.card_bij (fun q _ => q.1) ?_ ?_ ?_
        · intro q hq
          simp only [S0, mem_filter, mem_sdiff, mem_univ, true_and, not_lt] at hq ⊢
          rw [← hq.2]; exact hq.1
        · intro q1 hq1 q2 hq2 heq
          simp only [mem_filter] at hq1 hq2
          exact Prod.ext heq (hq1.2.trans hq2.2.symm)
        · intro i hi
          simp only [mem_filter, mem_univ, true_and] at hi
          exact ⟨(i, (ofLex v).2), by simp [S0, not_lt.mpr hi], rfl⟩
      rw [hcard]
      let j0 := (ofLex v).2.val
      have hj0 : j0 < h + h := (ofLex v).2.isLt
      have hbij : (univ.filter fun i : Fin (h + h) => h ≤ (i.val + j0) % (h + h)).card =
          (Finset.range h).card := by
        refine Finset.card_bij (fun i _ => (i.val + j0) % (h + h) - h) ?_ ?_ ?_
        · intro i hi
          simp only [mem_filter, mem_univ, true_and] at hi
          have hlt := Nat.mod_lt (i.val + j0) (show 0 < h + h by omega)
          rw [Finset.mem_range]; omega
        · intro i1 hi1 i2 hi2 heq
          simp only [mem_filter, mem_univ, true_and] at hi1 hi2
          have hm : (i1.val + j0) % (h + h) = (i2.val + j0) % (h + h) := by omega
          have hi1' := i1.isLt; have hi2' := i2.isLt
          ext
          by_cases h1 : i1.val + j0 < h + h <;> by_cases h2 : i2.val + j0 < h + h
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hm; omega
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega),
              Nat.mod_eq_of_lt (by omega)] at hm; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt h2] at hm; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hm; omega
        · intro r hr
          rw [Finset.mem_range] at hr
          refine ⟨⟨(r + h + (h + h) - j0) % (h + h), Nat.mod_lt _ (by omega)⟩, ?_, ?_⟩
          · simp only [mem_filter, mem_univ, true_and]
            have hmod : ((r + h + (h + h) - j0) % (h + h) + j0) % (h + h) = r + h := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                show r + h + (h + h) - j0 + j0 = r + h + (h + h) by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hmod]; omega
          · have hmod : ((r + h + (h + h) - j0) % (h + h) + j0) % (h + h) = r + h := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                show r + h + (h + h) - j0 + j0 = r + h + (h + h) by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hmod]; omega
      rw [hbij, Finset.card_range]
  have hge : (1 : ℤ) ≤ ∑ S ∈ (univ : Finset (Fin (h + h) × Fin (h + h))).powerset,
      if degS S = centralDeg 2 (h + h) then (1 : ℤ) else 0 := by
    have hmem : S0 ∈ (univ : Finset (Fin (h + h) × Fin (h + h))).powerset :=
      Finset.mem_powerset.mpr (Finset.subset_univ _)
    calc (1 : ℤ) = (if degS S0 = centralDeg 2 (h + h) then (1 : ℤ) else 0) := by rw [if_pos hS0]
    _ ≤ _ := Finset.single_le_sum (f := fun S => if degS S = centralDeg 2 (h + h) then (1 : ℤ) else 0)
        (fun S _ => by split_ifs <;> norm_num) hmem
  omega

theorem alonTarsi_two (n : ℕ) (hn0 : 0 < n) (hn : Even n) :
    alonTarsi (completeMultipartite 2 n) = (2 - 1) * n / 2 + 1 :=
  alonTarsi_eq_of_central_ne_zero 2 n le_rfl hn0 hn (ne_of_gt (centralCoeff_two_pos n hn0 hn))

/-! ### Part 3: Grid transform and `AT3.analytic` inputs for `k = 3` -/

def gridAngle (m : ℕ) (i : Fin m) : ℝ :=
  2 * Real.pi * (i.val : ℝ) / (m : ℝ)

def gridPoint (m : ℕ) (i : Fin m) : ℂ :=
  Complex.exp (Complex.I * (gridAngle m i : ℂ))

def gridKernel (m : ℕ) (i j : Fin m) : ℝ :=
  2 * Real.sin ((gridAngle m i - gridAngle m j) / 2)

lemma gridPoint_norm (m : ℕ) (i : Fin m) : ‖gridPoint m i‖ = 1 := by
  unfold gridPoint
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I (gridAngle m i)

lemma gridPoint_ne_zero (m : ℕ) (i : Fin m) : gridPoint m i ≠ 0 :=
  Complex.exp_ne_zero _

lemma gridKernel_sq (m : ℕ) (i j : Fin m) :
    gridKernel m i j ^ 2 = 2 * (1 - AT3.inner (gridPoint m i) (gridPoint m j)) := by
  unfold gridKernel AT3.inner gridPoint
  have hstar : star (Complex.exp (Complex.I * (gridAngle m j : ℂ))) =
      Complex.exp (-(Complex.I * (gridAngle m j : ℂ))) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    simp [Complex.conj_I]
  rw [hstar, ← Complex.exp_add]
  have harg : Complex.I * (gridAngle m i : ℂ) + -(Complex.I * (gridAngle m j : ℂ)) =
      ((gridAngle m i - gridAngle m j : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
  have hcos : Real.cos (gridAngle m i - gridAngle m j) =
      1 - 2 * Real.sin ((gridAngle m i - gridAngle m j) / 2) ^ 2 := by
    have h2 : gridAngle m i - gridAngle m j = 2 * ((gridAngle m i - gridAngle m j) / 2) := by ring
    conv_lhs => rw [h2, Real.cos_two_mul']
    have hsq := Real.sin_sq_add_cos_sq ((gridAngle m i - gridAngle m j) / 2)
    linarith
  rw [hcos]
  ring

lemma complex_exp_sub_exp (α β : ℝ) :
    Complex.exp (Complex.I * (α : ℂ)) - Complex.exp (Complex.I * (β : ℂ)) =
      Complex.exp (Complex.I * (((α + β) / 2 : ℝ) : ℂ)) *
        ((2 * Real.sin ((α - β) / 2) : ℝ) : ℂ) * Complex.I := by
  have hsin : (((2 * Real.sin ((α - β) / 2) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (Complex.I * (((α - β) / 2 : ℝ) : ℂ)) -
        Complex.exp (-(Complex.I * (((α - β) / 2 : ℝ) : ℂ))) := by
    have hcast : ((2 * Real.sin ((α - β) / 2) : ℝ) : ℂ) =
        2 * Complex.sin (((α - β) / 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sin]
    rw [hcast, Complex.sin]
    have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
    field_simp
    have h1 : (((α - β) / 2 : ℝ) : ℂ) * Complex.I = Complex.I * (((α - β) / 2 : ℝ) : ℂ) := by ring
    rw [h1]
    ring_nf
    rw [hI2]
    ring
  rw [mul_assoc, hsin, mul_sub, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  · push_cast; ring
  · push_cast; ring

lemma sum_gridPoint_zpow {m : ℕ} (hm : 0 < m) (e : ℤ) (he : |e| < (m : ℤ)) :
    ∑ r : Fin m, (gridPoint m r) ^ e = if e = 0 then (m : ℂ) else 0 := by
  let w : ℂ := Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (e : ℂ) / (m : ℂ)))
  have hterm : ∀ r : Fin m, (gridPoint m r) ^ e = w ^ r.val := by
    intro r
    unfold gridPoint gridAngle
    rw [← Complex.exp_int_mul, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp_rw [hterm]
  by_cases he0 : e = 0
  · subst he0
    rw [if_pos rfl]
    have hw1 : w = 1 := by simp [w]
    simp [hw1]
  · rw [if_neg he0]
    have hwne : w ≠ 1 := by
      intro hw1
      rw [Complex.exp_eq_one_iff] at hw1
      obtain ⟨k, hk⟩ := hw1
      have him : 2 * Real.pi * (e : ℝ) / (m : ℝ) = (k : ℝ) * (2 * Real.pi) := by
        have h := congrArg Complex.im hk
        have hlhs : (Complex.I * (2 * (Real.pi : ℂ) * (e : ℂ) / (m : ℂ))).im =
            2 * Real.pi * (e : ℝ) / (m : ℝ) := by
          have : (2 * (Real.pi : ℂ) * (e : ℂ) / (m : ℂ)) =
              ((2 * Real.pi * (e : ℝ) / (m : ℝ) : ℝ) : ℂ) := by
            push_cast; rfl
          rw [this, Complex.I_mul_im, Complex.ofReal_re]
        have hrhs : ((k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)).im = (k : ℝ) * (2 * Real.pi) := by
          have : (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
              (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [this, Complex.mul_I_im, Complex.ofReal_re]
        rw [hlhs, hrhs] at h
        exact h
      have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
      have hek : (e : ℝ) = (k : ℝ) * (m : ℝ) := by
        have h1 : (e : ℝ) / (m : ℝ) = (k : ℝ) := by
          apply mul_left_cancel₀ hpi
          rw [← mul_div_assoc, him, mul_comm]
        exact (div_eq_iff hm_ne).mp h1
      have hekz : e = k * (m : ℤ) := by exact_mod_cast hek
      rw [hekz, abs_mul, abs_of_pos (show (0 : ℤ) < m by exact_mod_cast hm)] at he
      have hk0 : k = 0 := by
        have h1 : |k| < 1 := by nlinarith
        exact abs_lt.mp h1 |>.elim fun h1 h2 => by omega
      rw [hk0, zero_mul] at hekz
      exact he0 hekz
    have hgeom : (∑ r : Fin m, w ^ r.val) * (w - 1) = w ^ m - 1 := by
      rw [Fin.sum_univ_eq_sum_range (fun r => w ^ r) m]
      exact geom_sum_mul w m
    have hwm : w ^ m = 1 := by
      unfold w
      rw [← Complex.exp_nat_mul]
      rw [Complex.exp_eq_one_iff]
      refine ⟨e, ?_⟩
      have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
      field_simp
    rw [hwm, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hwne)

lemma eval_grid_eq_term {n m : ℕ} (hn : Even n) (X : Fin 3 → Fin n → Fin m) :
    MvPolynomial.eval₂ (Int.castRingHom ℂ)
        (fun v : Fin 3 ×ₗ Fin n => gridPoint m (X (ofLex v).1 (ofLex v).2))
        (graphPolynomial (completeMultipartite 3 n)) *
      (∏ v : Fin 3 ×ₗ Fin n, (gridPoint m (X (ofLex v).1 (ofLex v).2)) ^ (-(n : ℤ))) =
    (AT3.term (gridKernel m) X : ℂ) := by
  classical
  rw [graphPolynomial_completeMultipartite, MvPolynomial.eval₂_prod]
  let f : Fin 3 ×ₗ Fin n → Fin m := fun v => X (ofLex v).1 (ofLex v).2
  have h1 : (∏ p ∈ crossEdges 3 n,
        (MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun v => gridPoint m (f v)))
          (MvPolynomial.X p.1 - MvPolynomial.X p.2)) =
      ∏ p ∈ crossEdges 3 n, (gridPoint m (f p.1) - gridPoint m (f p.2)) := by
    refine Finset.prod_congr rfl fun p _ => ?_
    simp
  rw [h1]
  have h2 : (∏ p ∈ crossEdges 3 n, (gridPoint m (f p.1) - gridPoint m (f p.2))) =
      (∏ p ∈ crossEdges 3 n,
        Complex.exp (Complex.I * (((gridAngle m (f p.1) + gridAngle m (f p.2)) / 2 : ℝ) : ℂ))) *
      (∏ p ∈ crossEdges 3 n, (gridKernel m (f p.1) (f p.2) : ℂ)) *
      (Complex.I ^ (crossEdges 3 n).card) := by
    have hpt : ∀ p ∈ crossEdges 3 n,
        gridPoint m (f p.1) - gridPoint m (f p.2) =
          Complex.exp (Complex.I * (((gridAngle m (f p.1) + gridAngle m (f p.2)) / 2 : ℝ) : ℂ)) *
            (gridKernel m (f p.1) (f p.2) : ℂ) * Complex.I := by
      intro p _
      exact complex_exp_sub_exp (gridAngle m (f p.1)) (gridAngle m (f p.2))
    rw [Finset.prod_congr rfl hpt, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_const]
  rw [h2]
  have hI : (Complex.I : ℂ) ^ (crossEdges 3 n).card = 1 := by
    rw [card_crossEdges]
    obtain ⟨h, rfl⟩ := hn
    have he : 3 * (3 - 1) / 2 * (h + h) ^ 2 = 4 * (3 * h * h) := by ring
    rw [he, pow_mul]
    have hI4 : (Complex.I : ℂ) ^ 4 = 1 := by
      calc (Complex.I : ℂ) ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [Complex.I_sq]
      _ = 1 := by norm_num
    rw [hI4, one_pow]
  rw [hI, mul_one]
  have hphase : (∏ p ∈ crossEdges 3 n,
        Complex.exp (Complex.I * (((gridAngle m (f p.1) + gridAngle m (f p.2)) / 2 : ℝ) : ℂ))) *
      (∏ v : Fin 3 ×ₗ Fin n, (gridPoint m (f v)) ^ (-(n : ℤ))) = 1 := by
    rw [← Complex.exp_sum]
    have hsum1 : (∑ p ∈ crossEdges 3 n,
          Complex.I * (((gridAngle m (f p.1) + gridAngle m (f p.2)) / 2 : ℝ) : ℂ)) =
        ∑ v : Fin 3 ×ₗ Fin n, ((n : ℂ) * (Complex.I * (gridAngle m (f v) : ℂ))) := by
      have hsplit : ∀ p ∈ crossEdges 3 n,
          Complex.I * (((gridAngle m (f p.1) + gridAngle m (f p.2)) / 2 : ℝ) : ℂ) =
            (Complex.I * (gridAngle m (f p.1) : ℂ)) / 2 +
              (Complex.I * (gridAngle m (f p.2) : ℂ)) / 2 := by
        intro p _; push_cast; ring
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
      have hs1 : (∑ p ∈ crossEdges 3 n, (Complex.I * (gridAngle m (f p.1) : ℂ)) / 2) =
          ∑ v : Fin 3 ×ₗ Fin n,
            (((crossEdges 3 n).filter (fun p => p.1 = v)).card : ℂ) *
              ((Complex.I * (gridAngle m (f v) : ℂ)) / 2) := by
        have hfib := Finset.sum_fiberwise_of_maps_to (s := crossEdges 3 n) (t := univ)
          (g := fun p => p.1) (f := fun p => (Complex.I * (gridAngle m (f p.1) : ℂ)) / 2)
          (fun _ _ => mem_univ _)
        rw [← hfib]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_congr rfl (fun p hp => by rw [(mem_filter.mp hp).2])]
        simp [nsmul_eq_mul]
      have hs2 : (∑ p ∈ crossEdges 3 n, (Complex.I * (gridAngle m (f p.2) : ℂ)) / 2) =
          ∑ v : Fin 3 ×ₗ Fin n,
            (((crossEdges 3 n).filter (fun p => p.2 = v)).card : ℂ) *
              ((Complex.I * (gridAngle m (f v) : ℂ)) / 2) := by
        have hfib := Finset.sum_fiberwise_of_maps_to (s := crossEdges 3 n) (t := univ)
          (g := fun p => p.2) (f := fun p => (Complex.I * (gridAngle m (f p.2) : ℂ)) / 2)
          (fun _ _ => mem_univ _)
        rw [← hfib]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_congr rfl (fun p hp => by rw [(mem_filter.mp hp).2])]
        simp [nsmul_eq_mul]
      rw [hs1, hs2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hdisj : Disjoint ((crossEdges 3 n).filter fun p => p.1 = v)
          ((crossEdges 3 n).filter fun p => p.2 = v) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [crossEdges, mem_filter, mem_univ, true_and] at hp1 hp2
        rw [hp1.2, hp2.2] at hp1
        exact lt_irrefl _ hp1.1
      have hcard_add : ((crossEdges 3 n).filter fun p => p.1 = v).card +
          ((crossEdges 3 n).filter fun p => p.2 = v).card = 2 * n := by
        rw [← card_union_of_disjoint hdisj]
        have hu : ((crossEdges 3 n).filter fun p => p.1 = v) ∪
            ((crossEdges 3 n).filter fun p => p.2 = v) =
            ((crossEdges 3 n).filter fun p => p.1 = v ∨ p.2 = v) := by
          ext p; simp [and_or_left]
        rw [hu, card_incident_crossEdges]
      have hcast : (((crossEdges 3 n).filter fun p => p.1 = v).card : ℂ) +
          (((crossEdges 3 n).filter fun p => p.2 = v).card : ℂ) = 2 * (n : ℂ) := by
        exact_mod_cast hcard_add
      calc _ = ((((crossEdges 3 n).filter fun p => p.1 = v).card : ℂ) +
              (((crossEdges 3 n).filter fun p => p.2 = v).card : ℂ)) *
              ((Complex.I * (gridAngle m (f v) : ℂ)) / 2) := by ring
      _ = (2 * (n : ℂ)) * ((Complex.I * (gridAngle m (f v) : ℂ)) / 2) := by rw [hcast]
      _ = (n : ℂ) * (Complex.I * (gridAngle m (f v) : ℂ)) := by ring
    rw [hsum1, Complex.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun v _ => ?_
    unfold gridPoint
    rw [← Complex.exp_int_mul, ← Complex.exp_add, Int.cast_neg, Int.cast_natCast]
    have h0 : (n : ℂ) * (Complex.I * (gridAngle m (f v) : ℂ)) +
        -(n : ℂ) * (Complex.I * (gridAngle m (f v) : ℂ)) = 0 := by ring
    rw [h0, Complex.exp_zero]
  rw [mul_assoc, mul_comm (∏ p ∈ crossEdges 3 n, (gridKernel m (f p.1) (f p.2) : ℂ)),
    ← mul_assoc, hphase, one_mul]
  let s01 : Finset ((Fin 3 ×ₗ Fin n) × (Fin 3 ×ₗ Fin n)) :=
    univ.image fun ij : Fin n × Fin n => (toLex ((0 : Fin 3), ij.1), toLex ((1 : Fin 3), ij.2))
  let s02 : Finset ((Fin 3 ×ₗ Fin n) × (Fin 3 ×ₗ Fin n)) :=
    univ.image fun ij : Fin n × Fin n => (toLex ((0 : Fin 3), ij.1), toLex ((2 : Fin 3), ij.2))
  let s12 : Finset ((Fin 3 ×ₗ Fin n) × (Fin 3 ×ₗ Fin n)) :=
    univ.image fun ij : Fin n × Fin n => (toLex ((1 : Fin 3), ij.1), toLex ((2 : Fin 3), ij.2))
  have hce : crossEdges 3 n = s01 ∪ s02 ∪ s12 := by
    ext ⟨u, v⟩
    simp only [crossEdges, s01, s02, s12, mem_filter, mem_univ, true_and, mem_union, mem_image]
    constructor
    · intro h
      have hu := (ofLex u).1.isLt
      have hv := (ofLex v).1.isLt
      have hlt : (ofLex u).1.val < (ofLex v).1.val := h
      by_cases hu0 : (ofLex u).1 = 0
      · by_cases hv1 : (ofLex v).1 = 1
        · left; left
          refine ⟨((ofLex u).2, (ofLex v).2), Prod.ext ?_ ?_⟩
          · apply Equiv.injective ofLex; exact Prod.ext hu0.symm rfl
          · apply Equiv.injective ofLex; exact Prod.ext hv1.symm rfl
        · left; right
          have hv2 : (ofLex v).1 = 2 := by
            ext; change (ofLex v).1.val = 2
            have : (ofLex u).1.val = 0 := congrArg Fin.val hu0
            have : (ofLex v).1.val ≠ 1 := fun h1 => hv1 (Fin.ext h1)
            omega
          refine ⟨((ofLex u).2, (ofLex v).2), Prod.ext ?_ ?_⟩
          · apply Equiv.injective ofLex; exact Prod.ext hu0.symm rfl
          · apply Equiv.injective ofLex; exact Prod.ext hv2.symm rfl
      · right
        have hu1 : (ofLex u).1 = 1 := by
          ext; change (ofLex u).1.val = 1
          have : (ofLex u).1.val ≠ 0 := fun h0 => hu0 (Fin.ext h0)
          omega
        have hv2 : (ofLex v).1 = 2 := by
          ext; change (ofLex v).1.val = 2
          have : (ofLex u).1.val = 1 := congrArg Fin.val hu1
          omega
        refine ⟨((ofLex u).2, (ofLex v).2), Prod.ext ?_ ?_⟩
        · apply Equiv.injective ofLex; exact Prod.ext hu1.symm rfl
        · apply Equiv.injective ofLex; exact Prod.ext hv2.symm rfl
    · rintro ((⟨ij, hij⟩ | ⟨ij, hij⟩) | ⟨ij, hij⟩) <;>
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hij
        simp only [ofLex_toLex]
        decide
  have hd01_02 : Disjoint s01 s02 := by
    rw [Finset.disjoint_left]
    rintro p hp1 hp2
    simp only [s01, s02, mem_image, mem_univ, true_and] at hp1 hp2
    obtain ⟨ij1, rfl⟩ := hp1
    obtain ⟨ij2, h2⟩ := hp2
    have := (Prod.mk.inj (congrArg ofLex (Prod.mk.inj h2).2)).1
    exact absurd this (by decide)
  have hd012 : Disjoint (s01 ∪ s02) s12 := by
    rw [Finset.disjoint_left]
    rintro p hp1 hp2
    simp only [s01, s02, s12, mem_union, mem_image, mem_univ, true_and] at hp1 hp2
    obtain ⟨ij2, rfl⟩ := hp2
    rcases hp1 with ⟨ij1, h1⟩ | ⟨ij1, h1⟩ <;>
    · have := (Prod.mk.inj (congrArg ofLex (Prod.mk.inj h1).1)).1
      exact absurd this (by decide)
  rw [hce, Finset.prod_union hd012, Finset.prod_union hd01_02]
  have hpair : ∀ (a b : Fin 3),
      (∏ p ∈ (univ.image fun ij : Fin n × Fin n => (toLex (a, ij.1), toLex (b, ij.2))),
        (gridKernel m (f p.1) (f p.2) : ℂ)) =
      (AT3.pair (gridKernel m) (X a) (X b) : ℂ) := by
    intro a b
    rw [Finset.prod_image]
    · simp only [AT3.pair, Complex.ofReal_prod, f, Fintype.prod_prod_type]
      rfl
    · intro p1 _ p2 _ heq
      have h1 := (Prod.mk.inj (congrArg ofLex (Prod.mk.inj heq).1)).2
      have h2 := (Prod.mk.inj (congrArg ofLex (Prod.mk.inj heq).2)).2
      exact Prod.ext h1 h2
  rw [hpair 0 1, hpair 0 2, hpair 1 2]
  simp [AT3.term]

theorem sum_term_eq_centralCoeff {n m : ℕ} (hn : Even n) (hnm : n < m) :
    ∑ X : Fin 3 → Fin n → Fin m, AT3.term (gridKernel m) X =
      (m : ℝ) ^ (3 * n) * (centralCoeff 3 n : ℝ) := by
  classical
  have hm0 : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le n) hnm
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast,
    Complex.ofReal_intCast]
  simp_rw [← eval_grid_eq_term hn]
  let P : MvPolynomial (Fin 3 ×ₗ Fin n) ℤ := graphPolynomial (completeMultipartite 3 n)
  have hexp : ∀ X : Fin 3 → Fin n → Fin m,
      MvPolynomial.eval₂ (Int.castRingHom ℂ)
          (fun v : Fin 3 ×ₗ Fin n => gridPoint m (X (ofLex v).1 (ofLex v).2)) P *
        (∏ v : Fin 3 ×ₗ Fin n, (gridPoint m (X (ofLex v).1 (ofLex v).2)) ^ (-(n : ℤ))) =
      ∑ d ∈ P.support, ((P.coeff d : ℤ) : ℂ) *
        ∏ v : Fin 3 ×ₗ Fin n, (gridPoint m (X (ofLex v).1 (ofLex v).2)) ^ ((d v : ℤ) - n) := by
    intro X
    rw [MvPolynomial.eval₂_eq', Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [Int.coe_castRingHom, mul_assoc]
    congr 1
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [← zpow_natCast, ← zpow_add₀ (gridPoint_ne_zero m _)]
    rfl
  rw [Finset.sum_congr rfl fun X _ => hexp X]
  rw [Finset.sum_comm]
  let eX : (Fin 3 → Fin n → Fin m) ≃ ((Fin 3 ×ₗ Fin n) → Fin m) :=
    { toFun := fun X v => X (ofLex v).1 (ofLex v).2
      invFun := fun g a i => g (toLex (a, i))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hinner : ∀ d ∈ P.support,
      (∑ X : Fin 3 → Fin n → Fin m, ((P.coeff d : ℤ) : ℂ) *
        ∏ v : Fin 3 ×ₗ Fin n, (gridPoint m (X (ofLex v).1 (ofLex v).2)) ^ ((d v : ℤ) - n)) =
      if d = centralDeg 3 n then (m : ℂ) ^ (3 * n) * ((P.coeff d : ℤ) : ℂ) else 0 := by
    intro d hd
    rw [← Finset.mul_sum]
    have hsum_eq : (∑ X : Fin 3 → Fin n → Fin m,
          ∏ v : Fin 3 ×ₗ Fin n, (gridPoint m (X (ofLex v).1 (ofLex v).2)) ^ ((d v : ℤ) - n)) =
        ∏ v : Fin 3 ×ₗ Fin n, ∑ r : Fin m, (gridPoint m r) ^ ((d v : ℤ) - n) :=
      (Equiv.sum_comp eX (fun g => ∏ v : Fin 3 ×ₗ Fin n, (gridPoint m (g v)) ^ ((d v : ℤ) - n))).trans
        (Fintype.prod_sum (fun (v : Fin 3 ×ₗ Fin n) (r : Fin m) =>
          (gridPoint m r) ^ ((d v : ℤ) - n))).symm
    rw [hsum_eq]
    have hdeg := (support_degree_and_bound hn d hd).2
    have hfac : ∀ v : Fin 3 ×ₗ Fin n,
        ∑ r : Fin m, (gridPoint m r) ^ ((d v : ℤ) - n) =
          if (d v : ℤ) - n = 0 then (m : ℂ) else 0 := by
      intro v
      apply sum_gridPoint_zpow hm0
      have hv := hdeg v
      rw [abs_lt]
      omega
    simp_rw [hfac]
    by_cases hdc : d = centralDeg 3 n
    · rw [if_pos hdc]
      have hall : ∀ v : Fin 3 ×ₗ Fin n, (d v : ℤ) - n = 0 := by
        intro v
        rw [hdc, centralDeg_apply]
        have : (3 - 1) * n / 2 = n := by omega
        rw [this]; omega
      simp only [hall, ↓reduceIte, Finset.prod_const, Finset.card_univ, card_lex_fin]
      ring
    · rw [if_neg hdc]
      have hex : ∃ v : Fin 3 ×ₗ Fin n, (d v : ℤ) - n ≠ 0 := by
        by_contra hall
        apply hdc
        ext v
        rw [centralDeg_apply]
        have hdv : (d v : ℤ) - n = 0 := by
          by_contra hne
          exact hall ⟨v, hne⟩
        have : (3 - 1) * n / 2 = n := by omega
        omega
      obtain ⟨v0, hv0⟩ := hex
      have hprod0 : (∏ v : Fin 3 ×ₗ Fin n, if (d v : ℤ) - n = 0 then (m : ℂ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ v0) (if_neg hv0)
      rw [hprod0, mul_zero]
  rw [Finset.sum_congr rfl hinner]
  by_cases hmem : centralDeg 3 n ∈ P.support
  · rw [Finset.sum_ite_eq' P.support (centralDeg 3 n), if_pos hmem]
    rfl
  · rw [Finset.sum_ite_eq' P.support (centralDeg 3 n), if_neg hmem]
    have hzero : centralCoeff 3 n = 0 := by
      unfold centralCoeff
      by_contra hne
      exact hmem (MvPolynomial.mem_support_iff.mpr hne)
    rw [hzero, Int.cast_zero, mul_zero]

/-! ### Part 4: Separating-line positivity (`hs`) and equilateral witness (`ho`) -/

lemma side_gridPoint (m : ℕ) (i : Fin m) (c : ℂ) :
    AT3.side (gridPoint m i) c = ‖c‖ * Real.sin (gridAngle m i - c.arg) := by
  unfold AT3.side gridPoint
  have hc : c = (‖c‖ : ℂ) * Complex.exp ((c.arg : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I c).symm
  conv_lhs => rw [hc]
  have hstar : star ((‖c‖ : ℂ) * Complex.exp ((c.arg : ℂ) * Complex.I)) =
      (‖c‖ : ℂ) * Complex.exp (-((c.arg : ℂ) * Complex.I)) := by
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
    simp [Complex.conj_I, mul_comm]
  rw [hstar]
  have hmul : Complex.exp (Complex.I * (gridAngle m i : ℂ)) *
        ((‖c‖ : ℂ) * Complex.exp (-((c.arg : ℂ) * Complex.I))) =
      (‖c‖ : ℂ) * Complex.exp (((gridAngle m i - c.arg : ℝ) : ℂ) * Complex.I) := by
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast; ring
  rw [hmul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.add_re,
    Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, add_zero, zero_add]

lemma sin_pos_iff_Ioo {x : ℝ} (h0 : 0 ≤ x) (h2 : x < 2 * Real.pi) :
    (0 < Real.sin x ↔ 0 < x ∧ x < Real.pi) ∧
    (Real.sin x < 0 ↔ Real.pi < x ∧ x < 2 * Real.pi) := by
  constructor
  · constructor
    · intro hpos
      refine ⟨?_, ?_⟩
      · refine lt_of_le_of_ne h0 ?_
        intro hx0
        rw [← hx0, Real.sin_zero] at hpos
        exact lt_irrefl 0 hpos
      · by_contra hge
        have hpi : Real.pi ≤ x := le_of_not_gt hge
        rcases eq_or_lt_of_le hpi with rfl | hlt
        · rw [Real.sin_pi] at hpos; exact lt_irrefl 0 hpos
        · have hneg : Real.sin x < 0 := by
            have h1 : Real.sin x = -Real.sin (x - Real.pi) := by
              conv_lhs => rw [show x = (x - Real.pi) + Real.pi by ring]
              exact Real.sin_add_pi (x - Real.pi)
            rw [h1]
            linarith [Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < x - Real.pi)
              (by linarith : x - Real.pi < Real.pi)]
          linarith
    · rintro ⟨h1, h2'⟩
      exact Real.sin_pos_of_pos_of_lt_pi h1 h2'
  · constructor
    · intro hneg
      refine ⟨?_, h2⟩
      by_contra hle
      have hpi : x ≤ Real.pi := le_of_not_gt hle
      rcases eq_or_lt_of_le h0 with rfl | hpos
      · rw [Real.sin_zero] at hneg; exact lt_irrefl 0 hneg
      · rcases eq_or_lt_of_le hpi with rfl | hlt
        · rw [Real.sin_pi] at hneg; exact lt_irrefl 0 hneg
        · linarith [Real.sin_pos_of_pos_of_lt_pi hpos hlt]
    · rintro ⟨h1, h2'⟩
      have h1' : Real.sin x = -Real.sin (x - Real.pi) := by
        conv_lhs => rw [show x = (x - Real.pi) + Real.pi by ring]
        exact Real.sin_add_pi (x - Real.pi)
      rw [h1']
      linarith [Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < x - Real.pi)
        (by linarith : x - Real.pi < Real.pi)]

lemma neg_one_zpow_even_pow (k : ℤ) {n : ℕ} (hn : Even n) :
    ((-1 : ℝ) ^ k) ^ n = 1 := by
  obtain ⟨h, rfl⟩ := hn
  rw [show h + h = 2 * h by ring, pow_mul]
  have hsq : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
    norm_num
  rw [hsq, one_pow]

lemma gridKernel_pair_pos_of_sep {n m : ℕ} (hn0 : 0 < n) (hn : Even n)
    (A B : Fin n → Fin m) (c : ℂ)
    (hsep : ∀ i j, AT3.side (gridPoint m (A i)) c * AT3.side (gridPoint m (B j)) c < 0) :
    0 < AT3.pair (gridKernel m) A B := by
  let i0 : Fin n := ⟨0, hn0⟩
  have h00 := hsep i0 i0
  rw [side_gridPoint, side_gridPoint] at h00
  have hcnorm : 0 < ‖c‖ := by
    by_contra hle
    have h0 : ‖c‖ = 0 := le_antisymm (le_of_not_gt hle) (norm_nonneg c)
    rw [h0] at h00
    simp at h00
  have hsin_sep : ∀ i j, Real.sin (gridAngle m (A i) - c.arg) *
      Real.sin (gridAngle m (B j) - c.arg) < 0 := by
    intro i j
    have hij := hsep i j
    rw [side_gridPoint, side_gridPoint] at hij
    have hsq : 0 < ‖c‖ * ‖c‖ := mul_pos hcnorm hcnorm
    nlinarith
  let φ := c.arg
  let twopi : ℝ := 2 * Real.pi
  have htwopi : 0 < twopi := by positivity
  let fl (α : ℝ) : ℤ := ⌊(α - φ) / twopi⌋
  let ψ (α : ℝ) : ℝ := (α - φ) - (fl α : ℝ) * twopi
  have hψ_bounds : ∀ α, 0 ≤ ψ α ∧ ψ α < 2 * Real.pi := by
    intro α
    have h1 := Int.floor_le ((α - φ) / twopi)
    have h2 := Int.lt_floor_add_one ((α - φ) / twopi)
    have h1' : (fl α : ℝ) * twopi ≤ α - φ := (le_div_iff₀ htwopi).mp h1
    have h2' : α - φ < ((fl α : ℝ) + 1) * twopi := (div_lt_iff₀ htwopi).mp h2
    exact ⟨by linarith [h1'], by unfold ψ twopi at *; linarith [h2']⟩
  have hsin_ψ : ∀ α, Real.sin (ψ α) = Real.sin (α - φ) := by
    intro α
    have h := Real.sin_add_int_mul_two_pi (ψ α) (fl α)
    have heq : ψ α + (fl α : ℝ) * (2 * Real.pi) = α - φ := by unfold ψ twopi; ring
    rw [heq] at h
    exact h.symm
  have hK_shift : ∀ i j : Fin n,
      gridKernel m (A i) (B j) =
        ((-1 : ℝ) ^ (fl (gridAngle m (A i)))) * ((-1 : ℝ) ^ (fl (gridAngle m (B j)))) *
          (2 * Real.sin ((ψ (gridAngle m (A i)) - ψ (gridAngle m (B j))) / 2)) := by
    intro i j
    unfold gridKernel
    have hang : (gridAngle m (A i) - gridAngle m (B j)) / 2 =
        (ψ (gridAngle m (A i)) - ψ (gridAngle m (B j))) / 2 +
          ((fl (gridAngle m (A i)) - fl (gridAngle m (B j)) : ℤ) : ℝ) * Real.pi := by
      unfold ψ twopi
      push_cast
      ring
    rw [hang, Real.sin_add_int_mul_pi]
    have hpow : ((-1 : ℝ) ^ (fl (gridAngle m (A i)) - fl (gridAngle m (B j)))) =
        ((-1 : ℝ) ^ (fl (gridAngle m (A i)))) * ((-1 : ℝ) ^ (fl (gridAngle m (B j)))) := by
      rw [zpow_sub₀ (by norm_num : (-1 : ℝ) ≠ 0)]
      have hinv : ((-1 : ℝ) ^ (fl (gridAngle m (B j))))⁻¹ = (-1 : ℝ) ^ (fl (gridAngle m (B j))) := by
        rw [← zpow_neg,
          show -fl (gridAngle m (B j)) = fl (gridAngle m (B j)) - 2 * fl (gridAngle m (B j)) by ring,
          zpow_sub₀ (by norm_num : (-1 : ℝ) ≠ 0)]
        have hev : (-1 : ℝ) ^ (2 * fl (gridAngle m (B j))) = 1 := by
          rw [zpow_mul]; norm_num
        rw [hev, div_one]
      rw [div_eq_mul_inv, hinv]
    rw [hpow]
    ring
  have hpair_eq : AT3.pair (gridKernel m) A B =
      ∏ i : Fin n, ∏ j : Fin n,
        (2 * Real.sin ((ψ (gridAngle m (A i)) - ψ (gridAngle m (B j))) / 2)) := by
    unfold AT3.pair
    simp_rw [hK_shift, Finset.prod_mul_distrib]
    have hA : (∏ i : Fin n, ∏ _j : Fin n, (-1 : ℝ) ^ (fl (gridAngle m (A i)))) = 1 := by
      refine Finset.prod_eq_one fun i _ => ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact neg_one_zpow_even_pow _ hn
    have hB : (∏ _i : Fin n, ∏ j : Fin n, (-1 : ℝ) ^ (fl (gridAngle m (B j)))) = 1 := by
      rw [Finset.prod_comm]
      refine Finset.prod_eq_one fun j _ => ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact neg_one_zpow_even_pow _ hn
    rw [hA, hB, one_mul, one_mul]
  rw [hpair_eq]
  have hA0_ne : Real.sin (gridAngle m (A i0) - φ) ≠ 0 := by
    intro h0
    have := hsin_sep i0 i0
    rw [h0, zero_mul] at this
    exact lt_irrefl 0 this
  rcases lt_or_gt_of_ne hA0_ne with hA0_neg | hA0_pos
  · refine Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => ?_
    have hBj_pos : 0 < Real.sin (gridAngle m (B j) - φ) := by
      have := hsin_sep i0 j
      nlinarith
    have hAi_neg : Real.sin (gridAngle m (A i) - φ) < 0 := by
      have := hsin_sep i j
      nlinarith
    rw [← hsin_ψ] at hBj_pos hAi_neg
    have hB_int := (sin_pos_iff_Ioo (hψ_bounds _).1 (hψ_bounds _).2).1.mp hBj_pos
    have hA_int := (sin_pos_iff_Ioo (hψ_bounds _).1 (hψ_bounds _).2).2.mp hAi_neg
    have hsin_pos : 0 < Real.sin ((ψ (gridAngle m (A i)) - ψ (gridAngle m (B j))) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    linarith
  · have hneg_all : ∀ i j : Fin n,
        2 * Real.sin ((ψ (gridAngle m (A i)) - ψ (gridAngle m (B j))) / 2) < 0 := by
      intro i j
      have hBj_neg : Real.sin (gridAngle m (B j) - φ) < 0 := by
        have := hsin_sep i0 j
        nlinarith
      have hAi_pos : 0 < Real.sin (gridAngle m (A i) - φ) := by
        have := hsin_sep i j
        nlinarith
      rw [← hsin_ψ] at hBj_neg hAi_pos
      have hA_int := (sin_pos_iff_Ioo (hψ_bounds _).1 (hψ_bounds _).2).1.mp hAi_pos
      have hB_int := (sin_pos_iff_Ioo (hψ_bounds _).1 (hψ_bounds _).2).2.mp hBj_neg
      have hpos : 0 < Real.sin ((ψ (gridAngle m (B j)) - ψ (gridAngle m (A i))) / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have hflip : Real.sin ((ψ (gridAngle m (A i)) - ψ (gridAngle m (B j))) / 2) =
          -Real.sin ((ψ (gridAngle m (B j)) - ψ (gridAngle m (A i))) / 2) := by
        rw [← Real.sin_neg]; congr 1; ring
      linarith
    have hrew : (∏ i : Fin n, ∏ j : Fin n,
          (2 * Real.sin ((ψ (gridAngle m (A i)) - ψ (gridAngle m (B j))) / 2))) =
        ∏ i : Fin n, ∏ j : Fin n,
          (-(2 * Real.sin ((ψ (gridAngle m (A i)) - ψ (gridAngle m (B j))) / 2))) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      have hpt : ∀ j : Fin n,
          2 * Real.sin ((ψ (gridAngle m (A i)) - ψ (gridAngle m (B j))) / 2) =
            (-1 : ℝ) * (-(2 * Real.sin ((ψ (gridAngle m (A i)) - ψ (gridAngle m (B j))) / 2))) := by
        intro j; ring
      conv_lhs =>
        arg 2
        ext j
        rw [hpt j]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      obtain ⟨h, rfl⟩ := hn
      have hm1 : (-1 : ℝ) ^ (h + h) = 1 := by
        rw [show h + h = 2 * h by ring, pow_mul]; norm_num
      rw [hm1, one_mul]
    rw [hrew]
    refine Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => ?_
    linarith [hneg_all i j]


private lemma mg_diag (m : ℕ) (i : Fin m) :
    AT3.inner (gridPoint m i) (gridPoint m i) = 1 := by
  rw [AT3.inner, Complex.star_def, Complex.mul_conj, ← Complex.sq_norm,
    gridPoint_norm, one_pow, Complex.ofReal_one, Complex.one_re]

private lemma mg_product (x y z : ℂ) :
    2 * (AT3.inner x z * AT3.inner y z) =
      AT3.inner (x*y) (z^2) + AT3.inner x y * AT3.inner z z := by
  simp only [AT3.inner, sq, Complex.star_def, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  ring

private lemma mg_mean {m : ℕ} (hm : 2 < m) (x : ℂ) :
    ∑ y : Fin m, AT3.inner x (gridPoint m y) = 0 := by
  have hz : ∑ y : Fin m, gridPoint m y = 0 := by
    simpa using sum_gridPoint_zpow (m := m) (by omega) 1 (by norm_num; omega)
  unfold AT3.inner
  rw [← Complex.re_sum, ← Finset.mul_sum, ← star_sum, hz, star_zero, mul_zero, Complex.zero_re]

private lemma mg_cov {m : ℕ} (hm : 2 < m) (x y : ℂ) :
    (∑ z : Fin m, AT3.inner x (gridPoint m z) * AT3.inner y (gridPoint m z)) =
      (m:ℝ) * AT3.inner x y / 2 := by
  have hz : ∑ z : Fin m, (gridPoint m z)^2 = 0 := by
    simpa using sum_gridPoint_zpow (m := m) (by omega) ((2:ℕ):ℤ) (by norm_num; omega)
  have he : ∑ z : Fin m, AT3.inner (x*y) ((gridPoint m z)^2) = 0 := by
    unfold AT3.inner
    rw [← Complex.re_sum, ← Finset.mul_sum, ← star_sum, hz, star_zero, mul_zero, Complex.zero_re]
  apply (eq_div_iff (by norm_num : (2:ℝ) ≠ 0)).mpr
  rw [mul_comm, Finset.mul_sum]
  simp only [mg_product, mg_diag, mul_one, Finset.sum_add_distrib, he, zero_add,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma mg_row {m : ℕ} (hm : 2 < m) (x y : Fin m) :
    (∑ z : Fin m, (gridKernel m x y * gridKernel m x z * gridKernel m y z)^2) =
      8*(m:ℝ) - 4*m*AT3.inner (gridPoint m x) (gridPoint m y) -
      4*m*(AT3.inner (gridPoint m x) (gridPoint m y) * AT3.inner (gridPoint m x) (gridPoint m y)) := by
  have he (z : Fin m) : (gridKernel m x y * gridKernel m x z * gridKernel m y z)^2 =
      8 * (1 - AT3.inner (gridPoint m x) (gridPoint m y)) *
        (1 - AT3.inner (gridPoint m x) (gridPoint m z) -
          AT3.inner (gridPoint m y) (gridPoint m z) +
          AT3.inner (gridPoint m x) (gridPoint m z) * AT3.inner (gridPoint m y) (gridPoint m z)) := by
    rw [mul_pow, mul_pow, gridKernel_sq, gridKernel_sq, gridKernel_sq]
    ring
  simp_rw [he]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, mg_mean hm, mg_mean hm, mg_cov hm, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem triple_moment (m : ℕ) (hm : 2 < m) :
    (∑ x : Fin m, ∑ y : Fin m, ∑ z : Fin m,
      (gridKernel m x y * gridKernel m x z * gridKernel m y z)^2) = 6 * (m:ℝ)^3 := by
  simp_rw [mg_row hm]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, mg_mean hm, mg_cov hm, mg_diag,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem moment75 :
    (∑ x : Fin 75, ∑ y : Fin 75, ∑ z : Fin 75,
      (gridKernel 75 x y * gridKernel 75 x z * gridKernel 75 y z)^2) ≤ 8 * (75:ℝ)^3 := by
  rw [triple_moment 75 (by decide)]
  norm_num


def arc (a : Fin 3) (i : Fin 5) : Fin 75 := ⟨25 * a.val + i.val, by omega⟩

lemma arc_inj (a : Fin 3) : Function.Injective (arc a) := by
  intro i j h
  have he := congrArg Fin.val h
  simp only [arc] at he
  omega

private def floorEntry (i j : Fin 5) : ℝ :=
  3 - 4 * (3.15 * ((i.val : ℝ) - (j.val : ℝ)) / 75)^2

private lemma arc_pair (a b : Fin 3) (hab : a < b) (i j : Fin 5) :
    floorEntry i j ≤ |gridKernel 75 (arc a i) (arc b j)| *
        |gridKernel 75 (arc a j) (arc b i)| := by
  let x := Real.pi * ((a.val:ℝ) - (b.val:ℝ)) / 3
  let y := Real.pi * ((i.val:ℝ) - (j.val:ℝ)) / 75
  have h₁ : gridKernel 75 (arc a i) (arc b j) = 2 * Real.sin (x+y) := by
    unfold gridKernel gridAngle x y
    simp only [arc]
    push_cast
    ring_nf
  have h₂ : gridKernel 75 (arc a j) (arc b i) = 2 * Real.sin (x-y) := by
    unfold gridKernel gridAngle x y
    simp only [arc]
    push_cast
    ring_nf
  have hx : Real.sin x ^ 2 = 3/4 := by
    have hh : x = -(Real.pi / 3) ∨ x = -(Real.pi - Real.pi / 3) := by
      have h : b.val = a.val + 1 ∨ b.val = a.val + 2 := by omega
      unfold x
      rcases h with h | h
      · left; rw [h]; push_cast; ring
      · right; rw [h]; push_cast; ring
    rcases hh with h|h <;> rw [h, Real.sin_neg, neg_sq] <;>
      simp only [Real.sin_pi_sub, Real.sin_pi_div_three, div_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] <;> norm_num
  have hy : Real.sin y ^ 2 ≤ (3.15 * ((i.val:ℝ) - (j.val:ℝ)) / 75)^2 := by
    have ha := Real.abs_sin_le_abs (x := y)
    have h : Real.sin y ^ 2 ≤ y^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ha 2
    refine h.trans ?_
    unfold y
    rw [div_pow, div_pow, mul_pow, mul_pow]
    gcongr
    exact Real.pi_lt_d2.le
  rw [h₁, h₂, ← abs_mul]
  refine le_trans ?_ (le_abs_self _)
  have he : Real.sin (x+y) * Real.sin (x-y) = Real.sin x ^ 2 - Real.sin y ^ 2 := by
    rw [Real.sin_add, Real.sin_sub]
    linear_combination Real.sin x ^ 2 * Real.sin_sq_add_cos_sq y -
      Real.sin y ^ 2 * Real.sin_sq_add_cos_sq x
  unfold floorEntry
  linarith

set_option maxHeartbeats 1000000 in
private lemma floor_cert :
    ((17233/10000 : ℝ)^25)^2 ≤ ∏ i, ∏ j, floorEntry i j := by
  norm_num [Fin.prod_univ_succ, floorEntry]

lemma arc_product (a b : Fin 3) (hab : a < b) :
    (17233 / 10000 : ℝ)^25 ≤ ∏ i, ∏ j, |gridKernel 75 (arc a i) (arc b j)| := by
  have h₀ (i j : Fin 5) : 0 ≤ floorEntry i j := by
    fin_cases i <;> fin_cases j <;> norm_num [floorEntry]
  apply le_of_sq_le_sq _ (prod_nonneg fun _ _ => prod_nonneg fun _ _ => abs_nonneg _)
  refine floor_cert.trans ?_
  let f (i j : Fin 5) := |gridKernel 75 (arc a i) (arc b j)|
  calc
    _ ≤ ∏ i, ∏ j, (f i j * f j i) := by
      exact prod_le_prod (fun _ _ => prod_nonneg fun _ _ => h₀ _ _)
        fun _ _ => prod_le_prod (fun _ _ => h₀ _ _) fun _ _ => arc_pair _ _ hab _ _
    _ = _ := by
      simp only [prod_mul_distrib]
      rw [prod_comm (f := fun i j => f j i), sq]

theorem central72_pos : 0 < centralCoeff 3 72 := by
  have hg := AT3.lower72 (n := 72) (gridKernel 75) arc arc_inj
    (17233/10000 : ℝ) (by norm_num) arc_product
  have hcap : ((891/1000:ℝ)*Real.sqrt 27)^(72*(72-2)) * (8*((75:ℕ):ℝ)^3)^72 ≤
      (1/25:ℝ)*((5:ℝ)^(3*72) * (17233/10000 : ℝ)^(3*72^2)) := by
    rw [Nat.cast_ofNat]; exact AT3.high_small72
  have hcp : (770/891:ℝ)^72 * (3*((72:ℕ):ℝ)*((75:ℕ):ℝ)) ≤ 9/20 := by
    rw [Nat.cast_ofNat,Nat.cast_ofNat]; exact AT3.copy_small72
  have hm : (∑ x : Fin 75, ∑ y : Fin 75, ∑ z : Fin 75,
      (gridKernel 75 x y * gridKernel 75 x z * gridKernel 75 y z)^2)
        ≤ 8 * ((75:ℕ):ℝ)^3 := by
    rw [Nat.cast_ofNat]; exact moment75
  have hp := AT3.analytic72 (n := 72) (m := 75) (by decide)
    (gridKernel 75) (gridPoint 75) (gridPoint_norm 75) (gridKernel_sq 75)
    (gridKernel_pair_pos_of_sep (by decide) (by decide)) hm hg hcap hcp
  rw [sum_term_eq_centralCoeff (by decide) (by decide)] at hp
  have h : (0:ℝ) < (centralCoeff 3 72 : ℝ) :=
    pos_of_mul_pos_right hp (by positivity)
  exact_mod_cast h

theorem coefficient72 :
    (graphPolynomial (completeMultipartite 3 72)).coeff
      (Finsupp.equivFunOnFinite.symm fun _ => 72) ≠ 0 := by
  exact ne_of_gt central72_pos

end
end ATGrid

theorem OMA.solution : OMA.R_mo_468040_R2_H2_R1.H2 :=
  ATGrid.coefficient72
