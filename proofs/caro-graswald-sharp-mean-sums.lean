import OMAStatements.S_caro_graswald_sharp_mean_sums

-- Credit: @Hiphex
-- The exact sharp bound is beyond the verified weaker bound in
-- https://www.trureturing.org/research/caro-graswald-2021-markovian-divisibility-maximal-index/
-- Issue https://github.com/the-omega-institute/trureturing/issues/22748 records
-- the candidate and an unverified argument. This independent proof uses symmetric
-- half-integral position weights, an elementary two-block quadratic bound, and
-- weighted completion of squares in the exceptional star case. An explicit
-- probability vector with one large entry and d-3 equal smaller entries attains it.
open Finset
open scoped BigOperators
namespace Caro
noncomputable section

lemma rbounds (d : ℕ) (hd : 5 ≤ d) (r : ℝ) (hr : 0 < r)
    (he : r * ((d:ℝ) - 2 + r) = (d:ℝ) - 3) :
    1/2 < r ∧ r < 1 := by
  have hd' : (5:ℝ) ≤ d := by exact_mod_cast hd
  constructor
  · by_contra! h
    have hm := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ (d:ℝ) - 2 + r by linarith)
    nlinarith [sq_nonneg (r - 1/2)]
  · by_contra! h
    have hm := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ (d:ℝ) - 2 + r by linarith)
    nlinarith

set_option maxHeartbeats 2000000 in
lemma concave_bound (d : ℕ) (hd : 5 ≤ d) (r z : ℝ) (hr : 0 < r)
     (he : r * ((d:ℝ) - 2 + r) = (d:ℝ) - 3)
     (hz : 1/2 ≤ z) (hz' : z ≤ ((d:ℝ) - 7/2)/2) :
     0 ≤ z*((d:ℝ)-5/2-r) - 3/2*z^2 - r/2-r^2/2 := by
  have hb := rbounds d hd r hr he
  by_cases h5 : d = 5
  · subst d
    norm_num at he hz' ⊢
    have hr' : r ≤ 3/5 := by
      by_contra! h
      nlinarith [mul_nonneg (show 0 ≤ r-3/5 by linarith) hr.le]
    have h₁ := mul_nonneg (sub_nonneg.mpr hr') (show 0 ≤ z by linarith)
    have h₂ := mul_nonneg (sub_nonneg.mpr hr') (show 0 ≤ r+3/5 by linarith)
    have h₃ := mul_nonneg (show 0 ≤ z-1/2 by linarith) (show 0 ≤ 3/4-z by linarith)
    nlinarith
  by_cases h6 : d = 6
  · subst d
    norm_num at he hz' ⊢
    have hr' : r ≤ 2/3 := by
      by_contra! h
      nlinarith [mul_nonneg (show 0 ≤ r-2/3 by linarith) hr.le]
    have h₁ := mul_nonneg (sub_nonneg.mpr hr') (show 0 ≤ z by linarith)
    have h₂ := mul_nonneg (sub_nonneg.mpr hr') (show 0 ≤ r+2/3 by linarith)
    have h₃ := mul_nonneg (show 0 ≤ z-1/2 by linarith) (show 0 ≤ 5/4-z by linarith)
    nlinarith
  have hd7 : (7:ℝ) ≤ d := by exact_mod_cast (show 7 ≤ d by omega)
  have h₁ := mul_nonneg (show 0 ≤ 1-r by linarith [hb.2]) (show 0 ≤ z by linarith)
  have h₂ := mul_nonneg (show 0 ≤ 1-r by linarith [hb.2]) (show 0 ≤ r+1 by linarith)
  by_cases hsmall : z ≤ 7/4
  · have h₃ := mul_nonneg (show 0 ≤ z-1/2 by linarith) (show 0 ≤ 7/4-z by linarith)
    have h₄ := mul_nonneg (show 0 ≤ (d:ℝ)-7 by linarith) (show 0 ≤ z by linarith)
    nlinarith
  · have h₃ := mul_nonneg (show 0 ≤ (d:ℝ)-7/2-2*z by linarith) (show 0 ≤ z by linarith)
    have h₄ := mul_nonneg (show 0 ≤ z-7/4 by linarith) (show 0 ≤ z+7/4 by linarith)
    nlinarith

set_option maxHeartbeats 2000000 in
lemma scalar_core (d : ℕ) (hd : 5 ≤ d) (r a : ℝ) (hr : 0 < r)
    (he : r*((d:ℝ)-2+r) = (d:ℝ)-3) (ha : 1/2 ≤ a) :
    let L := (d:ℝ)-1+r
    let m := min ((d:ℝ)-2-a) (a+3/2)
    0 ≤ (r+a)*(L-m) - (r+a)^2/2 - ((d:ℝ)-3) := by
  dsimp
  by_cases h : a ≤ ((d:ℝ)-7/2)/2
  · rw [min_eq_right (by linarith)]
    have hz := concave_bound d hd r a hr he ha h
    nlinarith
  · rw [min_eq_left (by linarith)]
    let z : ℝ := ((d:ℝ)-7/2)/2
    have hz : 1/2 ≤ z := by
      have h5 : (5:ℝ) ≤ d := by exact_mod_cast hd
      dsimp [z]; linarith
    have hh := concave_bound d hd r z hr he hz (le_refl _)
    have hza : z ≤ a := by dsimp [z]; linarith
    have h₁ := mul_nonneg (sub_nonneg.mpr hza) (show 0 ≤ a+z+2*r by linarith)
    dsimp [z] at hh hza h₁ hz
    nlinarith


lemma r5_bound (r : ℝ) (hr : 0 < r) (he : r*(3+r)=2) : r ≤ 3/5 := by
  by_contra! h
  nlinarith [mul_nonneg (show 0 ≤ r-3/5 by linarith) hr.le]

set_option maxHeartbeats 2000000 in
lemma block_det (d : ℕ) (hd : 5 ≤ d) (r a t δ : ℝ) (hr : 0 < r)
    (he : r*((d:ℝ)-2+r) = (d:ℝ)-3)
    (ha : a = 0 ∨ 1/2 ≤ a) (ht : 0 ≤ t) (hδ : δ=0 ∨ δ=1)
    (hs : a ≠ 0 ∨ δ ≠ 0 ∨ 4 ≤ t ∨ (d=5 ∧ 2 ≤ t)) :
    let L := (d:ℝ)-1+r
    let c := (d:ℝ)-2-a
    let m := min c (if a=0 then 1 else a+3/2)
    ((d:ℝ)-3+δ/2-t/2) ≤ (r+a+δ)*(L-m-Real.sqrt t) := by
  dsimp
  have hb := rbounds d hd r hr he
  have hsr := Real.sq_sqrt ht
  have hsn := Real.sqrt_nonneg t
  have hd' : (5:ℝ) ≤ d := by exact_mod_cast hd
  rcases ha with rfl|ha
  · simp only [if_true, sub_zero, add_zero]
    rw [min_eq_right (by linarith)]
    rcases hδ with rfl|rfl
    · simp only [add_zero, zero_div]
      have hineq : 2*r ≤ Real.sqrt t := by
        rcases hs with h|h|h|⟨hdt,ht'⟩
        · contradiction
        · contradiction
        · nlinarith [sq_nonneg (Real.sqrt t - 2)]
        · subst d
          norm_num at he
          have h5 := r5_bound r hr he
          nlinarith [sq_nonneg (Real.sqrt t - 6/5)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hineq) hsn]
    · norm_num
      nlinarith [sq_nonneg (Real.sqrt t - (r+1)), mul_nonneg hr.le (show 0 ≤ 1-r by linarith [hb.2])]
  · simp only [if_neg (show a ≠ 0 by linarith)]
    have hc := scalar_core d hd r a hr he ha
    dsimp at hc
    have hm : min ((d:ℝ)-2-a) (a+3/2) ≤ (d:ℝ)-2-a := min_le_left _ _
    rcases hδ with rfl|rfl
    · simp only [add_zero, zero_div]
      nlinarith [sq_nonneg (Real.sqrt t - (r+a))]
    · norm_num
      nlinarith [sq_nonneg (Real.sqrt t - (r+a+1))]

lemma block_quad (A Q R L X Z cross : ℝ) (hA : 0 < A) (hX : 0 ≤ X)
    (hZ : 0 ≤ Z) (hQ : cross^2 ≤ Q*Z) (hdet : Q ≤ A*(L-R)) :
    (L-A)*X^2 + 2*X*cross + R*Z ≤ L*(X^2+Z) := by
  have hq' := mul_le_mul_of_nonneg_right hdet hZ
  have h : 0 ≤ A*(A*X^2 - 2*X*cross + (L-R)*Z) := by
    nlinarith [sq_nonneg (A*X-cross)]
  have h' := nonneg_of_mul_nonneg_right h hA
  linarith

set_option maxHeartbeats 2000000 in
lemma small_point (K w b X Y : ℝ) (hK : 0 < K) (hw : 0 ≤ w)
    (hm : 2 ≤ K-w) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    2*X*b*Y ≤ (K-w)*Y^2+(b^2/K+w/(2*K))*X^2 := by
  have h₁ : b^2 ≤ 1 := by nlinarith [mul_nonneg hb (sub_nonneg.mpr hb')]
  have h₂ : (K-w)*(b^2/K+w/(2*K)) ≥ b^2 := by
    have H := mul_nonneg hw (show 0 ≤ (K-w)/2-b^2 by linarith)
    apply (le_of_mul_le_mul_right (a := K) ?_ hK)
    field_simp
    nlinarith
  have H := mul_le_mul_of_nonneg_right h₂ (sq_nonneg X)
  have H' : 0 ≤ (K-w)*((K-w)*Y^2+(b^2/K+w/(2*K))*X^2-2*X*b*Y) := by
    nlinarith [sq_nonneg ((K-w)*Y-b*X)]
  have H'' := nonneg_of_mul_nonneg_right H' (show 0 < K-w by linarith)
  linarith


section Weighted
variable {ι : Type*} [DecidableEq ι]

def W (S : Finset (ι × ι)) (i j : ι) : ℝ :=
  ((if (i,j) ∈ S then (1:ℝ) else 0) + (if (j,i) ∈ S then 1 else 0))/2

lemma W_sym (S : Finset (ι × ι)) (i j : ι) : W S i j = W S j i := by
  unfold W; ring

lemma W_nonneg (S : Finset (ι × ι)) (i j : ι) : 0 ≤ W S i j := by
  unfold W; split <;> split <;> norm_num

lemma W_le (S : Finset (ι × ι)) (i j : ι) : W S i j ≤ 1 := by
  unfold W; split <;> split <;> norm_num

lemma W_diag (S : Finset (ι × ι)) (i : ι) : W S i i = 0 ∨ W S i i = 1 := by
  unfold W; split <;> simp_all

def row (w : ι → ι → ℝ) (U : Finset ι) (i : ι) : ℝ := ∑ j ∈ U, w i j

def total (w : ι → ι → ℝ) (U : Finset ι) : ℝ := ∑ i ∈ U, row w U i

lemma row_split (w : ι → ι → ℝ) {U : Finset ι} {k : ι} (hk : k ∈ U) (i : ι) :
    row w U i = row w (U.erase k) i + w i k :=
  (sum_erase_add U (w i) hk).symm

lemma row_nonneg (w : ι → ι → ℝ) (hw : ∀ i j, 0 ≤ w i j) (U : Finset ι) (i : ι) :
    0 ≤ row w U i := sum_nonneg fun j _ => hw i j

lemma total_nonneg (w : ι → ι → ℝ) (hw : ∀ i j, 0 ≤ w i j) (U : Finset ι) :
    0 ≤ total w U := sum_nonneg fun i _ => row_nonneg w hw U i

lemma total_split (w : ι → ι → ℝ) (hsym : ∀ i j, w i j = w j i)
    {U : Finset ι} {k : ι} (hk : k ∈ U) :
    total w U = total w (U.erase k) + 2*row w (U.erase k) k + w k k := by
  unfold total
  have h₁ := (sum_erase_add U (row w U) hk).symm
  rw [h₁, row_split w hk k]
  have h₂ : (∑ i ∈ U.erase k, row w U i) =
      ∑ i ∈ U.erase k, (row w (U.erase k) i + w k i) := by
    apply sum_congr rfl
    intro i hi
    rw [row_split w hk i, hsym i k]
  rw [h₂, sum_add_distrib]
  unfold row
  ring

lemma row_bound (w : ι → ι → ℝ) (hn : ∀ i j, 0 ≤ w i j)
    (hs : ∀ i j, w i j = w j i) (hl : ∀ i, w i i ≤ 1)
    {U : Finset ι} {k : ι} (hk : k ∈ U) :
    row w U k ≤ (total w U + 1)/2 := by
  have h₁ := total_split w hs hk
  have h₂ := row_split w hk k
  linarith [total_nonneg w hn (U.erase k), hl k]

lemma W_total [Fintype ι] (S : Finset (ι × ι)) :
    total (W S) (univ : Finset ι) = S.card := by
  unfold total row W
  simp_rw [← sum_div, sum_add_distrib]
  have h : (∑ i : ι, ∑ j : ι, (if (j,i) ∈ S then (1:ℝ) else 0)) =
      ∑ i : ι, ∑ j : ι, (if (i,j) ∈ S then (1:ℝ) else 0) := sum_comm
  rw [h]
  have h' : (∑ i : ι, ∑ j : ι, (if (i,j) ∈ S then (1:ℝ) else 0)) = (S.card:ℝ) := by
    rw [← sum_product']
    simp only [univ_product_univ, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have hf : (univ.filter fun q : ι × ι => (q.1,q.2) ∈ S) = S := by ext q; simp
    rw [hf]
  rw [h']; ring

lemma W_row_half (S : Finset (ι × ι)) (U : Finset ι) (i : ι) :
    ∃ n : ℕ, 2 * row (W S) U i = n := by
  refine ⟨∑ j ∈ U, ((if (i,j) ∈ S then 1 else 0) + (if (j,i) ∈ S then 1 else 0)), ?_⟩
  unfold row
  rw [mul_sum, Nat.cast_sum]
  apply sum_congr rfl
  intro j hj
  unfold W
  split <;> split <;> norm_num

lemma weighted_sum [Fintype ι] (S : Finset (ι × ι)) (f : ι → ι → ℝ)
    (hf : ∀ i j, f i j = f j i) :
    (∑ q ∈ S, f q.1 q.2) = ∑ i : ι, ∑ j : ι, W S i j * f i j := by
  have h : (∑ i : ι, ∑ j : ι, (if (i,j) ∈ S then (1:ℝ) else 0) * f i j) =
      ∑ q ∈ S, f q.1 q.2 := by
    rw [← sum_product']
    simp only [univ_product_univ, ite_mul, one_mul, zero_mul, ← sum_filter]
    congr 1
    ext q; simp
  have h' : (∑ i : ι, ∑ j : ι, (if (j,i) ∈ S then (1:ℝ) else 0) * f i j) =
      ∑ q ∈ S, f q.1 q.2 := by
    rw [sum_comm]
    simp_rw [hf _ _]
    exact h
  symm
  calc
    _ = ∑ i : ι, ∑ j : ι, (((if (i,j) ∈ S then (1:ℝ) else 0)*f i j +
        (if (j,i) ∈ S then (1:ℝ) else 0)*f i j)/2) := by
      apply sum_congr rfl; intro i hi; apply sum_congr rfl; intro j hj
      unfold W; ring
    _ = _ := by
      simp_rw [← sum_div, sum_add_distrib, h, h']
      ring

lemma mean_sum [Fintype ι] (S : Finset (ι × ι)) (x : ι → ℝ) :
    (∑ q ∈ S, (x q.1^2+x q.2^2)/2) =
      ∑ i : ι, row (W S) univ i * x i^2 := by
  rw [weighted_sum S (fun i j => (x i^2+x j^2)/2) (by intro i j; ring)]
  calc
    _ = ∑ i : ι, ∑ j : ι, (W S i j*x i^2 + W S i j*x j^2)/2 := by
      apply sum_congr rfl; intro i hi; apply sum_congr rfl; intro j hj; ring
    _ = _ := by
      simp_rw [← sum_div, sum_add_distrib]
      have h₁ : (∑ i : ι, ∑ j : ι, W S i j*x i^2) =
          ∑ i : ι, row (W S) univ i * x i^2 := by simp_rw [row, sum_mul]
      have h₂ : (∑ i : ι, ∑ j : ι, W S i j*x j^2) =
          ∑ i : ι, row (W S) univ i * x i^2 := by
        calc
          _ = ∑ j : ι, ∑ i : ι, W S i j*x j^2 := sum_comm
          _ = _ := by
            rw [← h₁]
            apply sum_congr rfl; intro i hi; apply sum_congr rfl; intro j hj
            rw [W_sym S j i]
      rw [h₁,h₂]; ring

lemma quad_split (w : ι → ι → ℝ) (hs : ∀ i j, w i j = w j i)
    (U : Finset ι) (k : ι) (hk : k ∈ U) (x : ι → ℝ) :
    (∑ i ∈ U, ∑ j ∈ U, w i j*x i*x j) =
      w k k*x k^2 + 2*x k*(∑ j ∈ U.erase k, w k j*x j) +
      ∑ i ∈ U.erase k, ∑ j ∈ U.erase k, w i j*x i*x j := by
  calc
    _ = (∑ i ∈ U.erase k, ∑ j ∈ U.erase k, w i j*x i*x j) +
          2*(∑ j ∈ U.erase k, w k j*x k*x j) + w k k*x k*x k := by
      simpa [total, row] using total_split (fun i j => w i j*x i*x j)
        (by intro i j; rw [hs i j]; ring) hk
    _ = _ := by
      have h' : ∑ j ∈ U.erase k, w k j*x k*x j =
          x k*(∑ j ∈ U.erase k, w k j*x j) := by
        rw [mul_sum]; apply sum_congr rfl; intro i hi; ring
      rw [h']; ring


lemma cross_sq (w : ι → ℝ) (U : Finset ι) (x : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, w i ≤ 1) :
    (∑ i ∈ U, w i*x i)^2 ≤ (∑ i ∈ U, w i)*(∑ i ∈ U, x i^2) := by
  have h := sum_mul_sq_le_sq_mul_sq U w x
  have h' : (∑ i ∈ U, w i^2) ≤ ∑ i ∈ U, w i := by
    apply sum_le_sum; intro i hi
    nlinarith [mul_nonneg (hw i) (sub_nonneg.mpr (hw' i))]
  exact h.trans (mul_le_mul_of_nonneg_right h' (sum_nonneg fun i _ => sq_nonneg _))

lemma rest_quad (w : ι → ι → ℝ) (U : Finset ι) (x : ι → ℝ)
    (hn : ∀ i j, 0 ≤ w i j) (hl : ∀ i j, w i j ≤ 1) (hx : ∀ i, 0 ≤ x i) :
    (∑ i ∈ U, ∑ j ∈ U, w i j*x i*x j) ≤ Real.sqrt (total w U) * (∑ i ∈ U, x i^2) := by
  let P := U ×ˢ U
  have h := sum_mul_sq_le_sq_mul_sq P (fun q => w q.1 q.2) (fun q => x q.1*x q.2)
  have h₁ : (∑ q ∈ P, w q.1 q.2 ^ 2) ≤ total w U := by
    unfold total row P
    rw [sum_product]
    apply sum_le_sum; intro i hi
    apply sum_le_sum; intro j hj
    nlinarith [mul_nonneg (hn i j) (sub_nonneg.mpr (hl i j))]
  have h₂ : (∑ q ∈ P, (x q.1*x q.2)^2) = (∑ i ∈ U, x i^2)^2 := by
    unfold P; rw [sum_product]; simp_rw [mul_pow, ← mul_sum, ← sum_mul]; ring
  have h₃ : (∑ q ∈ P, w q.1 q.2 * (x q.1*x q.2)) =
      ∑ i ∈ U, ∑ j ∈ U, w i j*x i*x j := by
    unfold P; rw [sum_product]; simp_rw [mul_assoc]
  rw [h₂,h₃] at h
  have hsq := h.trans (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _))
  have hs := Real.sq_sqrt (total_nonneg w hn U)
  have hr : 0 ≤ Real.sqrt (total w U) * ∑ i ∈ U, x i^2 :=
    mul_nonneg (Real.sqrt_nonneg _) (sum_nonneg fun i _ => sq_nonneg _)
  have hl' : 0 ≤ ∑ i ∈ U, ∑ j ∈ U, w i j*x i*x j :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hn i j) (hx i)) (hx j)
  have H : (∑ i ∈ U, ∑ j ∈ U, w i j*x i*x j)^2 ≤
      (Real.sqrt (total w U) * ∑ i ∈ U, x i^2)^2 := by
    rw [mul_pow,hs]; exact hsq
  by_contra! hh
  nlinarith [mul_pos (sub_pos.mpr hh) (show 0 < (∑ i ∈ U, ∑ j ∈ U, w i j*x i*x j) +
    Real.sqrt (total w U) * ∑ i ∈ U, x i^2 by linarith)]

lemma amgm_quad (w : ι → ι → ℝ) (U : Finset ι) (x : ι → ℝ)
    (hn : ∀ i j, 0 ≤ w i j) (hs : ∀ i j, w i j = w j i) :
    (∑ i ∈ U, ∑ j ∈ U, w i j*x i*x j) ≤ ∑ i ∈ U, row w U i*x i^2 := by
  calc
    _ ≤ ∑ i ∈ U, ∑ j ∈ U, w i j*(x i^2+x j^2)/2 := by
      apply sum_le_sum; intro i hi; apply sum_le_sum; intro j hj
      nlinarith [mul_nonneg (hn i j) (sq_nonneg (x i-x j))]
    _ = _ := by
      simp_rw [mul_add, ← sum_div, sum_add_distrib]
      have h₁ : (∑ i ∈ U, ∑ j ∈ U, w i j*x i^2) = ∑ i ∈ U, row w U i*x i^2 := by
        simp_rw [row, sum_mul]
      have h₂ : (∑ i ∈ U, ∑ j ∈ U, w i j*x j^2) = ∑ i ∈ U, row w U i*x i^2 := by
        rw [sum_comm, ← h₁]
        apply sum_congr rfl; intro i hi; apply sum_congr rfl; intro j hj
        rw [hs j i]
      rw [h₁,h₂]; ring

lemma small_sum (U : Finset ι) (K r X : ℝ) (b w x : ι → ℝ)
    (hK : 0 < K) (hw : ∀ i ∈ U, 0 ≤ w i) (hm : ∀ i ∈ U, 2 ≤ K-w i)
    (hb : ∀ i ∈ U, 0 ≤ b i) (hb' : ∀ i ∈ U, b i ≤ 1)
    (hbudget : (∑ i ∈ U, b i^2) + (∑ i ∈ U, w i)/2 ≤ r*K) :
    2*X*(∑ i ∈ U, b i*x i)+(∑ i ∈ U, w i*x i^2) ≤
      K*(∑ i ∈ U, x i^2)+r*X^2 := by
  have h := sum_le_sum (fun i (hi : i ∈ U) => small_point K (w i) (b i) X (x i)
    hK (hw i hi) (hm i hi) (hb i hi) (hb' i hi))
  have h₁ : (∑ i ∈ U, 2*X*b i*x i) = 2*X*(∑ i ∈ U, b i*x i) := by
    rw [mul_sum]; apply sum_congr rfl; intro i hi; ring
  have h₂ : (∑ i ∈ U, (K-w i)*x i^2) = K*(∑ i ∈ U, x i^2) - ∑ i ∈ U,w i*x i^2 := by
    simp_rw [sub_mul, sum_sub_distrib, ← mul_sum]
  have h₃ : (∑ i ∈ U, (b i^2/K+w i/(2*K))*X^2) =
      ((∑ i ∈ U, b i^2) + (∑ i ∈ U, w i)/2)/K*X^2 := by
    rw [← sum_mul, sum_add_distrib, ← sum_div, ← sum_div]
    ring
  rw [sum_add_distrib,h₁,h₂,h₃] at h
  have h₄ : ((∑ i ∈ U, b i^2) + (∑ i ∈ U, w i)/2)/K ≤ r :=
    (div_le_iff₀ hK).mpr hbudget
  nlinarith [mul_le_mul_of_nonneg_right h₄ (sq_nonneg X)]

end Weighted

set_option maxHeartbeats 2000000 in
lemma upper_forms (d : ℕ) (hd : 5 ≤ d) (r : ℝ) (hr : 0 < r)
    (he : r*((d:ℝ)-2+r) = (d:ℝ)-3)
    (S T : Finset (Fin d × Fin d)) (hS : S.card = 2*d-5) (hT : T.card = 2*d-5)
    (x : Fin d → ℝ) (hx : ∀ i, 0 ≤ x i) :
    (∑ q ∈ S, (x q.1^2+x q.2^2)/2) + (∑ q ∈ T, x q.1*x q.2) ≤
       ((d:ℝ)-1+r)*(∑ i, x i^2) := by
  classical
  have hdR : (5:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : 0 < d := by omega
  let L := (d:ℝ)-1+r
  let c (i : Fin d) := row (W S) univ i
  obtain ⟨k, hk, hmax⟩ := exists_max_image univ c (show (univ : Finset (Fin d)).Nonempty from
    ⟨⟨0,hd0⟩,mem_univ _⟩)
  let U := (univ : Finset (Fin d)).erase k
  let a := (d:ℝ)-2-c k
  let t := total (W T) U
  let δ := 1-W T k k
  let m := min (c k) (if a=0 then 1 else a+3/2)
  let Z := ∑ i ∈ U, x i^2
  let b := W T k
  let cross := ∑ j ∈ U, b j*x j
  let Q := (d:ℝ)-3+δ/2-t/2
  have hZ : 0 ≤ Z := sum_nonneg fun i _ => sq_nonneg _
  have hTt : 0 ≤ t := total_nonneg _ (W_nonneg T) U
  have hδ : δ=0 ∨ δ=1 := by
    rcases W_diag T k with h|h <;> dsimp [δ] <;> rw [h] <;> norm_num
  have hSt : total (W S) univ = 2*(d:ℝ)-5 := by rw [W_total, hS, Nat.cast_sub (by omega)]; push_cast; ring
  have hTt' : total (W T) univ = 2*(d:ℝ)-5 := by rw [W_total, hT, Nat.cast_sub (by omega)]; push_cast; ring
  have hC : c k ≤ (d:ℝ)-2 := by
    have H := row_bound (W S) (W_nonneg S) (W_sym S) (fun i => W_le S i i) hk
    rw [hSt] at H; dsimp [c]; linarith
  have ha0 : 0 ≤ a := by dsimp [a]; linarith
  have ha : a=0 ∨ 1/2≤a := by
    obtain ⟨n,hn⟩ := W_row_half S univ k
    change 2*c k = n at hn
    have hh : (n:ℝ) ≤ 2*(d:ℝ)-4 := by linarith
    have hh' : n ≤ 2*d-4 := by exact_mod_cast (show (n:ℝ) ≤ ((2*d-4:ℕ):ℝ) by push_cast [Nat.cast_sub (by omega : 4 ≤ 2*d)]; linarith)
    rcases eq_or_lt_of_le hh' with h|h
    · left; rw [h] at hn; push_cast [Nat.cast_sub (by omega : 4 ≤ 2*d)] at hn; dsimp [a]; linarith
    · right
      have h' : n ≤ 2*d-5 := by omega
      have h'' : (n:ℝ) ≤ 2*(d:ℝ)-5 := by
        have hcast : (n:ℝ) ≤ ((2*d-5 : ℕ):ℝ) := by exact_mod_cast h'
        push_cast [Nat.cast_sub (by omega : 5 ≤ 2*d)] at hcast
        linarith
      dsimp [a]; linarith
  have hsU : total (W S) U ≤ 2*a := by
    have h₁ := total_split (W S) (W_sym S) hk
    have h₂ := row_split (W S) hk k
    change c k = row (W S) U k + W S k k at h₂
    change total (W S) univ = total (W S) U + 2*row (W S) U k + W S k k at h₁
    rw [hSt] at h₁
    dsimp [a]; linarith [W_le S k k]
  have hrest (j : Fin d) (hj : j ∈ U) : c j ≤ m := by
    have h₁ := hmax j (mem_univ j)
    have h₂ := row_split (W S) hk j
    change c j = row (W S) U j + W S j k at h₂
    have h₃ := row_bound (W S) (W_nonneg S) (W_sym S) (fun i => W_le S i i) hj
    dsimp [m]; apply le_min h₁
    by_cases ha' : a=0
    · simp only [ha', if_true]
      have hs0 : total (W S) U = 0 := by
        rw [ha'] at hsU
        linarith [total_nonneg _ (W_nonneg S) U]
      have hrow0 : row (W S) U j = 0 := by
        have hle : row (W S) U j ≤ total (W S) U := by
          unfold total
          exact single_le_sum (fun i _ => row_nonneg _ (W_nonneg S) U i) hj
        linarith [row_nonneg _ (W_nonneg S) U j]
      linarith [W_le S j k]
    · simp only [if_neg ha']
      linarith [W_le S j k]
  have hbSum : (∑ j ∈ U,b j) = Q := by
    have ht0 := total_split (W T) (W_sym T) hk
    change total (W T) univ = t + 2*(∑ j ∈ U,b j)+W T k k at ht0
    rw [hTt'] at ht0
    dsimp [Q,δ]; linarith
  have hcross : cross^2 ≤ Q*Z := by
    have h := cross_sq b U x (W_nonneg T k) (W_le T k)
    change cross^2 ≤ (∑ j ∈ U,b j)*Z at h
    rwa [hbSum] at h
  have hAeq : (∑ q ∈ S, (x q.1^2+x q.2^2)/2) =
      c k*x k^2 + ∑ i ∈ U,c i*x i^2 := by
    rw [mean_sum]
    have h := sum_erase_add univ (fun i => c i*x i^2) hk
    change (∑ i ∈ U,c i*x i^2)+c k*x k^2=∑ i,c i*x i^2 at h
    change (∑ i,c i*x i^2)=_
    linarith
  have hGeq : (∑ q ∈ T,x q.1*x q.2) =
      (1-δ)*x k^2 + 2*x k*cross + ∑ i ∈ U,∑ j ∈ U,W T i j*x i*x j := by
    rw [weighted_sum T (fun i j => x i*x j) (by intro i j; ring)]
    simp_rw [← mul_assoc]
    have h := quad_split (W T) (W_sym T) univ k hk x
    dsimp [δ, cross, b, U]
    rw [h]; ring
  have hxsplit : (∑ i : Fin d,x i^2) = x k^2+Z := by
    have h := sum_erase_add univ (fun i => x i^2) hk
    change Z+x k^2=∑ i,x i^2 at h
    linarith
  rw [hAeq,hGeq,hxsplit]
  change _ ≤ L*(x k^2+Z)
  by_cases hbig : a ≠ 0 ∨ δ ≠ 0 ∨ 4 ≤ t ∨ (d=5 ∧ 2≤t)
  · have hdet := block_det d hd r a t δ hr he ha hTt hδ hbig
    dsimp at hdet
    have hc_eq : (d:ℝ)-2-a = c k := by dsimp [a]; ring
    rw [hc_eq] at hdet
    change Q ≤ (r+a+δ)*(L-m-Real.sqrt t) at hdet
    have hAA : (∑ i ∈ U,c i*x i^2) ≤ m*Z := by
      unfold Z
      rw [mul_sum]
      exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hrest i hi) (sq_nonneg _)
    have hGG := rest_quad (W T) U x (W_nonneg T) (W_le T) hx
    change (∑ i ∈ U,∑ j ∈ U,W T i j*x i*x j) ≤ Real.sqrt t*Z at hGG
    have hpos : 0 < r+a+δ := by rcases hδ with h|h <;> linarith
    have H := block_quad (r+a+δ) Q (m+Real.sqrt t) L (x k) Z cross hpos (hx k) hZ hcross
      (by convert hdet using 1 <;> ring)
    have hcc : c k + (1-δ) = L-(r+a+δ) := by dsimp [a,L]; ring
    nlinarith [congrArg (fun u : ℝ => u*x k^2) hcc]
  · push_neg at hbig
    obtain ⟨ha',hδ',ht',hd5⟩ := hbig
    have hAA : (∑ i ∈ U,c i*x i^2) ≤ Z := by
      unfold Z; apply sum_le_sum
      intro i hi
      have h := hrest i hi
      dsimp [m] at h
      rw [ha',if_pos rfl] at h
      exact mul_le_of_le_one_left (sq_nonneg _) (h.trans (min_le_right _ _))
    have hGG := amgm_quad (W T) U x (W_nonneg T) (W_sym T)
    let K := (d:ℝ)-2+r
    have hbnd := rbounds d hd r hr he
    have hK : 0 < K := by dsimp [K]; linarith [hbnd.1]
    have hw : ∀ i∈U, 2 ≤ K-row (W T) U i := by
      intro i hi
      have h := row_bound (W T) (W_nonneg T) (W_sym T) (fun i => W_le T i i) hi
      change row (W T) U i ≤ (t+1)/2 at h
      dsimp [K]
      by_cases hh : d=5
      · have ht2 := hd5 hh
        subst d; norm_num at *; linarith [hbnd.1]
      · have h6 : (6:ℝ) ≤ d := by exact_mod_cast (show 6≤d by omega)
        linarith [hbnd.1]
    have hbudget : (∑ i ∈ U,b i^2)+(∑ i ∈ U,row (W T) U i)/2 ≤ r*K := by
      have hbs : (∑ i ∈ U,b i^2) ≤ ∑ i ∈ U,b i := by
        apply sum_le_sum; intro i hi
        dsimp [b]; nlinarith [mul_nonneg (W_nonneg T k i) (sub_nonneg.mpr (W_le T k i))]
      change (∑ i ∈ U,b i^2)+t/2 ≤ r*K
      rw [hbSum] at hbs
      dsimp [Q] at hbs
      rw [hδ'] at hbs
      dsimp [K]; linarith
    have H := small_sum U K r (x k) b (row (W T) U) x hK
      (fun i _ => row_nonneg _ (W_nonneg T) U i) hw
      (fun i _ => W_nonneg T k i) (fun i _ => W_le T k i) hbudget
    change 2*x k*cross+(∑ i∈U,row (W T) U i*x i^2)≤K*Z+r*x k^2 at H
    have hcc : c k=(d:ℝ)-2 := by dsimp [a] at ha'; linarith
    rw [hcc,hδ']
    dsimp [K,L] at H ⊢
    nlinarith
end
end Caro

open Finset
open scoped BigOperators
open OMA.S_caro_graswald_sharp_mean_sums
namespace CaroWitness
noncomputable section

lemma star_exists {ι : Type*} [DecidableEq ι] (k : ι) (I : Finset ι) (hk : k ∉ I) :
    ∃ S : Finset (ι×ι), S.card = 2*I.card+1 ∧
      ∀ f : ι → ι → ℝ, (∀ i j, f i j=f j i) →
        (∑ q ∈ S,f q.1 q.2)=f k k+2*∑ j∈I,f k j := by
  let A := I.image fun j => (k,j)
  let B := I.image fun j => (j,k)
  have ha : A.card=I.card := card_image_of_injective I (by intro i j h; exact congrArg Prod.snd h)
  have hb : B.card=I.card := card_image_of_injective I (by intro i j h; exact congrArg Prod.fst h)
  have hab : Disjoint A B := by
    rw [disjoint_left]
    intro q hqa hqb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hqa
    obtain ⟨j,hj,he⟩ := mem_image.mp hqb
    have hki : k=i := congrArg Prod.snd he
    exact hk (hki.symm ▸ hi)
  have hc : (k,k) ∉ A ∪ B := by
    intro h
    rcases mem_union.mp h with h|h
    · obtain ⟨i,hi,he⟩ := mem_image.mp h
      have : i=k := congrArg Prod.snd he
      exact hk (this ▸ hi)
    · obtain ⟨i,hi,he⟩ := mem_image.mp h
      have : i=k := congrArg Prod.fst he
      exact hk (this ▸ hi)
  refine ⟨insert (k,k) (A∪B), ?_, ?_⟩
  · rw [card_insert_of_notMem hc,card_union_of_disjoint hab,ha,hb]; omega
  · intro f hf
    rw [sum_insert hc, sum_union hab]
    have hA : (∑ q∈A,f q.1 q.2)=∑ j∈I,f k j := by
      unfold A; rw [sum_image (by intro i hi j hj he; exact congrArg Prod.snd he)]
    have hB : (∑ q∈B,f q.1 q.2)=∑ j∈I,f k j := by
      unfold B; rw [sum_image (by intro i hi j hj he; exact congrArg Prod.fst he)]
      apply sum_congr rfl; intro i hi; exact hf i k
    rw [hA,hB]; ring

set_option maxHeartbeats 2000000 in
lemma witness (d : ℕ) (hd : 5≤d) (r : ℝ) (hr : 0<r)
    (he : r*((d:ℝ)-2+r)=(d:ℝ)-3) :
    ∃ (p : Fin d→ℝ) (S : Finset (Fin d×Fin d)), p∈stdSimplex ℝ (Fin d) ∧
      S.card=2*d-5 ∧
      (∑ q∈S, arithMeanMatrix p q.1 q.2)+(∑ q∈S,geomMeanMatrix p q.1 q.2)=(d:ℝ)-1+r := by
  classical
  let k : Fin d := ⟨0,by omega⟩
  obtain ⟨I,hI,hcard⟩ : ∃ I ⊆ (univ : Finset (Fin d)).erase k, I.card=d-3 :=
    exists_subset_card_eq (by rw [card_erase_of_mem (mem_univ k),card_univ,Fintype.card_fin]; omega)
  have hk : k∉I := fun h => (mem_erase.mp (hI h)).1 rfl
  obtain ⟨S,hS,hstar⟩ := star_exists k I hk
  let K : ℝ := (d:ℝ)-2+r
  have hdR : (5:ℝ)≤d := by exact_mod_cast hd
  have hK : 0<K := by dsimp [K]; linarith
  have hKr : 0<K+r := by linarith
  have he' : r*K=(d:ℝ)-3 := he
  let u := K/(K+r)
  let v := 1/(K*(K+r))
  have hu : 0≤u := div_nonneg hK.le hKr.le
  have hv : 0≤v := div_nonneg (by norm_num) (mul_nonneg hK.le hKr.le)
  let p : Fin d→ℝ := fun i => if i=k then u else if i∈I then v else 0
  have hp0 : p k=u := by simp [p]
  have hpI (i) (hi : i∈I) : p i=v := by
    have hne : i≠k := fun h => hk (h ▸ hi)
    simp [p,hne,hi]
  have hp (i) : 0≤p i := by
    by_cases h : i=k <;> by_cases hi : i∈I <;> simp [p,h,hi,hu,hv]
  have hsum : (∑ i : Fin d,p i)=1 := by
    have h₁ := sum_erase_add univ p (mem_univ k)
    have h₂ : (∑ i∈I,p i)=∑ i∈univ.erase k,p i := by
      apply sum_subset hI
      intro i hi hni
      simp [p,(mem_erase.mp hi).1,hni]
    have h₃ : (∑ i∈I,p i) = (I.card:ℝ)*v := by
      calc
        _ = ∑ _i∈I,v := sum_congr rfl hpI
        _ = _ := by simp [nsmul_eq_mul]
    rw [← h₂,h₃,hp0,hcard] at h₁
    push_cast [Nat.cast_sub (by omega : 3≤d)] at h₁
    have H : ((d:ℝ)-3)*v+u=1 := by
      dsimp [u,v]; field_simp; nlinarith
    linarith
  have hPC : p∈stdSimplex ℝ (Fin d) := ⟨hp,hsum⟩
  have hG : Real.sqrt (u*v)=1/(K+r) := by
    have H : u*v=(1/(K+r))^2 := by
      dsimp [u,v]; field_simp
    rw [H,Real.sqrt_sq (by positivity)]
  have hA : (∑ q∈S,arithMeanMatrix p q.1 q.2) = u+((d:ℝ)-3)*(u+v) := by
    change (∑ q∈S,(p q.1+p q.2)/2)=_
    rw [hstar (fun i j => (p i+p j)/2) (by intro i j; ring), hp0]
    have H : (∑ j∈I, (u+p j)/2) = (I.card:ℝ)*((u+v)/2) := by
      calc
        _ = ∑ _i∈I,(u+v)/2 := by apply sum_congr rfl; intro i hi; rw [hpI i hi]
        _ = _ := by simp [nsmul_eq_mul]
    rw [H,hcard]; push_cast [Nat.cast_sub (by omega : 3≤d)]; ring
  have hB : (∑ q∈S,geomMeanMatrix p q.1 q.2) = u+2*((d:ℝ)-3)/(K+r) := by
    change (∑ q∈S,√(p q.1*p q.2))=_
    rw [hstar (fun i j => √(p i*p j)) (by intro i j; rw [mul_comm]),hp0,← pow_two,Real.sqrt_sq hu]
    have H : (∑ j∈I, √(u*p j)) = (I.card:ℝ)*(1/(K+r)) := by
      calc
        _ = ∑ _i∈I,1/(K+r) := by apply sum_congr rfl; intro i hi; rw [hpI i hi,hG]
        _ = _ := by simp [nsmul_eq_mul]
    rw [H,hcard]; push_cast [Nat.cast_sub (by omega : 3≤d)]; ring
  refine ⟨p,S,hPC,by omega,?_⟩
  rw [hA,hB]
  dsimp [u,v]
  field_simp
  nlinarith [he', congrArg (fun z:ℝ=>z*K) he']

lemma max_top {d h : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (H : ∃ S : Finset (Fin d×Fin d), S.card=h) :
    ∃ S : Finset (Fin d×Fin d), S.card=h ∧ topSum h M = ∑ q∈S,M q.1 q.2 ∧
      ∀ T : Finset (Fin d×Fin d), T.card=h → (∑ q∈T,M q.1 q.2) ≤ topSum h M := by
  classical
  let F := (univ : Finset (Finset (Fin d×Fin d))).filter fun S => S.card=h
  have hF : F.Nonempty := by
    obtain ⟨S,hS⟩ := H
    exact ⟨S,by simp [F,hS]⟩
  obtain ⟨S,hS,hmax⟩ := exists_max_image F (fun S => ∑ q∈S,M q.1 q.2) hF
  have hs : S.card=h := (mem_filter.mp hS).2
  have hh : IsGreatest {z : ℝ | ∃ T : Finset (Fin d×Fin d), T.card=h ∧ z=∑ q∈T,M q.1 q.2}
      (∑ q∈S,M q.1 q.2) := by
    refine ⟨⟨S,hs,rfl⟩,?_⟩
    rintro y ⟨T,hT,rfl⟩
    exact hmax T (by simp [F,hT])
  have he : topSum h M = ∑ q∈S,M q.1 q.2 := hh.csSup_eq
  exact ⟨S,hs,he,fun T hT => he ▸ hmax T (by simp [F,hT])⟩

end
end CaroWitness

open Finset
open scoped BigOperators
open OMA.S_caro_graswald_sharp_mean_sums

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_caro_graswald_sharp_mean_sums.main := by
  classical
  intro d hd
  let L := ((d:ℝ)+Real.sqrt ((d:ℝ)^2-8))/2
  let r := L-(d:ℝ)+1
  have hdR : (5:ℝ)≤d := by exact_mod_cast hd
  have hrad : 0≤(d:ℝ)^2-8 := by nlinarith
  have hs := Real.sq_sqrt hrad
  have hsn := Real.sqrt_nonneg ((d:ℝ)^2-8)
  have hr : 0<r := by
    dsimp [r,L]
    by_contra! h
    have hm := mul_nonneg (show 0≤(d:ℝ)-2-Real.sqrt ((d:ℝ)^2-8) by linarith)
      (show 0≤(d:ℝ)-2+Real.sqrt ((d:ℝ)^2-8) by linarith)
    nlinarith
  have he : r*((d:ℝ)-2+r)=(d:ℝ)-3 := by dsimp [r,L]; nlinarith
  obtain ⟨p,S,hp,hS,hval⟩ := CaroWitness.witness d hd r hr he
  have ht : ∃ S : Finset (Fin d×Fin d), S.card=2*d-5 := ⟨S,hS⟩
  have hup (p : Fin d→ℝ) (hp : p∈stdSimplex ℝ (Fin d)) :
      topSum (2*d-5) (arithMeanMatrix p)+topSum (2*d-5) (geomMeanMatrix p)≤L := by
    obtain ⟨A,hA,hAe,_⟩ := CaroWitness.max_top (arithMeanMatrix p) ht
    obtain ⟨G,hG,hGe,_⟩ := CaroWitness.max_top (geomMeanMatrix p) ht
    let x (i : Fin d) := Real.sqrt (p i)
    have hx : ∀ i, 0≤x i := fun i => Real.sqrt_nonneg _
    have hsq (i) : x i^2=p i := Real.sq_sqrt (hp.1 i)
    have hxsum : ∑ i,x i^2=1 := by simp_rw [hsq]; exact hp.2
    have h := Caro.upper_forms d hd r hr he A G hA hG x hx
    simp_rw [hsq] at h
    have hG' : (∑ q∈G, geomMeanMatrix p q.1 q.2)=∑ q∈G,x q.1*x q.2 := by
      apply sum_congr rfl; intro q hq
      simp only [geomMeanMatrix, Matrix.of_apply, x, Real.sqrt_mul (hp.1 q.1)]
    rw [hAe,hGe,hG']
    simp only [arithMeanMatrix, Matrix.of_apply]
    rw [hp.2] at h
    dsimp [r] at h
    linarith
  have hlo : L≤topSum (2*d-5) (arithMeanMatrix p)+topSum (2*d-5) (geomMeanMatrix p) := by
    obtain ⟨A,hA,hAe,hAm⟩ := CaroWitness.max_top (arithMeanMatrix p) ht
    obtain ⟨G,hG,hGe,hGm⟩ := CaroWitness.max_top (geomMeanMatrix p) ht
    have Ha := hAm S hS
    have Hg := hGm S hS
    dsimp [r] at hval
    linarith
  refine ⟨⟨p,hp,le_antisymm hlo (hup p hp)⟩,?_⟩
  rintro y ⟨q,hq,rfl⟩
  exact hup q hq
