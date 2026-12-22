import OMAReductions.R_arxiv_2609_06553_R1_H1_R1

/-!
Proof of `arxiv-2609.06553.R1.H1.R1.H2`: symmetry rigidity of the regular Morley
system inside the three small boxes of radius `1/4096` (for `K`) and `1/8192` (for `d`).

For each box and a fixed non-trivial involution `tau` preserving the box center, we
decompose the unknowns into `tau`-symmetric midpoints `u = (x + tau x) / 2` and
`tau`-antisymmetric half-differences `delta = (x - tau x) / 2`. The antisymmetric
residual `(F(u + delta) - F(u - delta)) / 2 = 0` contains only odd powers of `delta`
(degrees 1 and 3). Multiplying by an explicit integer-scaled approximate inverse `B`
(with denominator `100`) yields `100 * delta_r + sum_c q_{r,c}(u, delta) * delta_c = 0`.
By elementary telescoping bounds around the box center, every row sum of `|q_{r,c}|` is
strictly below `50` (in fact `< 12`). Hence `max_c |delta_c| = 0`, so `K` is `tau`-invariant.
-/

namespace Arxiv260906553H2Proof

open Matrix OMA.S_arxiv_2609_06553

private lemma reg_entry (K : FaceMatrix) (d : Fin 4 → ℝ)
    (hreg : normalGram K = K * ((4 : ℝ) • diagonal (fun i => d i ^ 2) - vecMulVec d d) * K)
    (i j : Fin 4) :
    (3 * K i j - K i j ^ 3) / 2 -
      (4 * (∑ k : Fin 4, K i k * d k ^ 2 * K k j) -
        (∑ k : Fin 4, K i k * d k) * (∑ l : Fin 4, d l * K l j)) = 0 := by
  have h := congrArg (fun M : FaceMatrix => M i j) hreg
  have hL : (normalGram K) i j = (3 * K i j - K i j ^ 3) / 2 := rfl
  rw [hL] at h
  have hR : (K * ((4 : ℝ) • diagonal (fun k => d k ^ 2) - vecMulVec d d) * K) i j =
      4 * (∑ k : Fin 4, K i k * d k ^ 2 * K k j) -
        (∑ k : Fin 4, K i k * d k) * (∑ l : Fin 4, d l * K l j) := by
    simp [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.diagonal_apply, Matrix.vecMulVec_apply, smul_eq_mul,
      Fin.sum_univ_four]
    ring
  linarith

private lemma abs_midpoint_le {a b c r : ℝ} (ha : |a - c| ≤ r) (hb : |b - c| ≤ r) :
    |(a + b) / 2 - c| ≤ r := by
  have h1 := abs_le.mp ha; have h2 := abs_le.mp hb
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma abs_halfdiff_le {a b c r : ℝ} (ha : |a - c| ≤ r) (hb : |b - c| ≤ r) :
    |(a - b) / 2| ≤ r := by
  have h1 := abs_le.mp ha; have h2 := abs_le.mp hb
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma abs_mul_le_mul {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) :
    |a * b| ≤ A * B := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg b) (le_trans (abs_nonneg a) ha)

private lemma abs_mul_diff_le {a a0 b b0 ra rb : ℝ}
    (ha : |a - a0| ≤ ra) (hb : |b - b0| ≤ rb) :
    |a * b - a0 * b0| ≤ ra * (|b0| + rb) + |a0| * rb := by
  have hb_abs : |b| ≤ |b0| + rb := by
    have h := abs_add_le (b - b0) b0
    rw [sub_add_cancel] at h
    linarith
  have hsplit : a * b - a0 * b0 = (a - a0) * b + a0 * (b - b0) := by ring
  rw [hsplit]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact abs_mul_le_mul ha hb_abs
  · exact abs_mul_le_mul (le_refl |a0|) hb

private lemma abs_tri_diff {x x0 e : ℝ} (h : |x - x0| ≤ e) : |x| ≤ |x0| + e := by
  have ht := abs_add_le (x - x0) x0
  rw [sub_add_cancel] at ht
  linarith

private lemma abs_add_diff {a a0 b b0 ea eb : ℝ}
    (ha : |a - a0| ≤ ea) (hb : |b - b0| ≤ eb) :
    |(a + b) - (a0 + b0)| ≤ ea + eb := by
  rw [show (a + b) - (a0 + b0) = (a - a0) + (b - b0) by ring]
  exact (abs_add_le _ _).trans (add_le_add ha hb)

private lemma abs_sub_diff {a a0 b b0 ea eb : ℝ}
    (ha : |a - a0| ≤ ea) (hb : |b - b0| ≤ eb) :
    |(a - b) - (a0 - b0)| ≤ ea + eb := by
  rw [show (a - b) - (a0 - b0) = (a - a0) - (b - b0) by ring]
  exact (abs_sub _ _).trans (add_le_add ha hb)

private lemma abs_cmul_diff {c a a0 ea : ℝ} (ha : |a - a0| ≤ ea) :
    |c * a - c * a0| ≤ |c| * ea := by
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left ha (abs_nonneg c)

private lemma abs_sq_diff_le {a a0 ra : ℝ} (ha : |a - a0| ≤ ra) :
    |a ^ 2 - a0 ^ 2| ≤ ra * (|a0| + ra) + |a0| * ra := by
  simpa only [sq] using abs_mul_diff_le ha ha

private lemma abs_mul3_diff_le {a a0 b b0 c c0 ra rb rc : ℝ}
    (ha : |a - a0| ≤ ra) (hb : |b - b0| ≤ rb) (hc : |c - c0| ≤ rc) :
    |a * b * c - a0 * b0 * c0| ≤
      (ra * (|b0| + rb) + |a0| * rb) * (|c0| + rc) + |a0 * b0| * rc := by
  exact abs_mul_diff_le (abs_mul_diff_le ha hb) hc

private lemma abs_c2 {c a a0 b b0 ra rb e : ℝ}
    (ha : |a - a0| ≤ ra) (hb : |b - b0| ≤ rb)
    (he : |c| * (ra * (|b0| + rb) + |a0| * rb) ≤ e) :
    |c * a * b - c * (a0 * b0)| ≤ e := by
  rw [show c * a * b - c * (a0 * b0) = c * (a * b - a0 * b0) by ring, abs_mul]
  exact (mul_le_mul_of_nonneg_left (abs_mul_diff_le ha hb) (abs_nonneg c)).trans he

private lemma abs_csq {c a a0 ra e : ℝ}
    (ha : |a - a0| ≤ ra)
    (he : |c| * (ra * (|a0| + ra) + |a0| * ra) ≤ e) :
    |c * a ^ 2 - c * (a0 ^ 2)| ≤ e := by
  rw [show c * a ^ 2 - c * (a0 ^ 2) = c * (a ^ 2 - a0 ^ 2) by ring, abs_mul]
  exact (mul_le_mul_of_nonneg_left (abs_sq_diff_le ha) (abs_nonneg c)).trans he

private lemma abs_c3 {c a a0 b b0 d d0 ra rb rd e : ℝ}
    (ha : |a - a0| ≤ ra) (hb : |b - b0| ≤ rb) (hd : |d - d0| ≤ rd)
    (he : |c| * ((ra * (|b0| + rb) + |a0| * rb) * (|d0| + rd) + |a0 * b0| * rd) ≤ e) :
    |c * a * b * d - c * (a0 * b0 * d0)| ≤ e := by
  rw [show c * a * b * d - c * (a0 * b0 * d0) = c * (a * b * d - a0 * b0 * d0) by ring, abs_mul]
  exact (mul_le_mul_of_nonneg_left (abs_mul3_diff_le ha hb hd) (abs_nonneg c)).trans he

private lemma abs_c2sq {c a a0 b b0 ra rb e : ℝ}
    (ha : |a - a0| ≤ ra) (hb : |b - b0| ≤ rb)
    (he : |c| * ((ra * (|a0| + ra) + |a0| * ra) * (|b0| + rb) + |a0 * a0| * rb) ≤ e) :
    |c * a ^ 2 * b - c * (a0 ^ 2 * b0)| ≤ e := by
  simpa only [sq, mul_assoc] using abs_c3 ha ha hb (by simpa only [mul_assoc] using he)

private lemma abs_cb2 {c a a0 b b0 ra rb e : ℝ}
    (ha : |a - a0| ≤ ra) (hb : |b - b0| ≤ rb)
    (he : |c| * ((ra * (|b0| + rb) + |a0| * rb) * (|b0| + rb) + |a0 * b0| * rb) ≤ e) :
    |c * a * b ^ 2 - c * (a0 * b0 ^ 2)| ≤ e := by
  simpa only [sq, mul_assoc] using abs_c3 ha hb hb he

private lemma abs_row3_bound {r0 q0 q1 q2 d0 d1 d2 b0 b1 b2 M : ℝ}
    (hrow : (100 : ℝ) * r0 + (q0 * d0 + q1 * d1 + q2 * d2) = 0)
    (hq0 : |q0| ≤ b0) (hq1 : |q1| ≤ b1) (hq2 : |q2| ≤ b2)
    (hd0 : |d0| ≤ M) (hd1 : |d1| ≤ M) (hd2 : |d2| ≤ M)
    (hM : 0 ≤ M) (hbsum : b0 + b1 + b2 ≤ 90) :
    (100 : ℝ) * |r0| ≤ 90 * M := by
  have heq : (100 : ℝ) * r0 = -(q0 * d0 + q1 * d1 + q2 * d2) := by linarith
  have habs : (100 : ℝ) * |r0| = |q0 * d0 + q1 * d1 + q2 * d2| := by
    rw [← abs_of_pos (by norm_num : (0 : ℝ) < 100), ← abs_mul, heq, abs_neg]
  rw [habs]
  have h0 := abs_mul_le_mul hq0 hd0
  have h1 := abs_mul_le_mul hq1 hd1
  have h2 := abs_mul_le_mul hq2 hd2
  have ht := (abs_add_le (q0 * d0 + q1 * d1) (q2 * d2)).trans
    (add_le_add (abs_add_le (q0 * d0) (q1 * d1)) (le_refl _))
  have hmul : (b0 + b1 + b2) * M ≤ 90 * M := mul_le_mul_of_nonneg_right hbsum hM
  linarith

private lemma abs_row4_bound {r0 q0 q1 q2 q3 d0 d1 d2 d3 b0 b1 b2 b3 M : ℝ}
    (hrow : (100 : ℝ) * r0 + (q0 * d0 + q1 * d1 + q2 * d2 + q3 * d3) = 0)
    (hq0 : |q0| ≤ b0) (hq1 : |q1| ≤ b1) (hq2 : |q2| ≤ b2) (hq3 : |q3| ≤ b3)
    (hd0 : |d0| ≤ M) (hd1 : |d1| ≤ M) (hd2 : |d2| ≤ M) (hd3 : |d3| ≤ M)
    (hM : 0 ≤ M) (hbsum : b0 + b1 + b2 + b3 ≤ 90) :
    (100 : ℝ) * |r0| ≤ 90 * M := by
  have heq : (100 : ℝ) * r0 = -(q0 * d0 + q1 * d1 + q2 * d2 + q3 * d3) := by linarith
  have habs : (100 : ℝ) * |r0| = |q0 * d0 + q1 * d1 + q2 * d2 + q3 * d3| := by
    rw [← abs_of_pos (by norm_num : (0 : ℝ) < 100), ← abs_mul, heq, abs_neg]
  rw [habs]
  have h0 := abs_mul_le_mul hq0 hd0
  have h1 := abs_mul_le_mul hq1 hd1
  have h2 := abs_mul_le_mul hq2 hd2
  have h3 := abs_mul_le_mul hq3 hd3
  have ht1 := abs_add_le (q0 * d0) (q1 * d1)
  have ht2 := (abs_add_le (q0 * d0 + q1 * d1) (q2 * d2)).trans (add_le_add ht1 (le_refl _))
  have ht3 := (abs_add_le (q0 * d0 + q1 * d1 + q2 * d2) (q3 * d3)).trans (add_le_add ht2 (le_refl _))
  have hmul : (b0 + b1 + b2 + b3) * M ≤ 90 * M := mul_le_mul_of_nonneg_right hbsum hM
  linarith

private lemma max3_zero {a b c : ℝ}
    (ha : (100 : ℝ) * |a| ≤ 90 * max (max |a| |b|) |c|)
    (hb : (100 : ℝ) * |b| ≤ 90 * max (max |a| |b|) |c|)
    (hc : (100 : ℝ) * |c| ≤ 90 * max (max |a| |b|) |c|) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  set M := max (max |a| |b|) |c|
  have hnn : 0 ≤ M := le_trans (abs_nonneg a) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hm : M ≤ 90 / 100 * M := max_le (max_le (by linarith) (by linarith)) (by linarith)
  have h0 : M = 0 := by linarith
  exact ⟨abs_eq_zero.mp (le_antisymm (by rw [← h0]; exact (le_max_left _ _).trans (le_max_left _ _)) (abs_nonneg a)),
         abs_eq_zero.mp (le_antisymm (by rw [← h0]; exact (le_max_right _ _).trans (le_max_left _ _)) (abs_nonneg b)),
         abs_eq_zero.mp (le_antisymm (by rw [← h0]; exact le_max_right _ _) (abs_nonneg c))⟩

private lemma max4_zero {a b c e : ℝ}
    (ha : (100 : ℝ) * |a| ≤ 90 * max (max (max |a| |b|) |c|) |e|)
    (hb : (100 : ℝ) * |b| ≤ 90 * max (max (max |a| |b|) |c|) |e|)
    (hc : (100 : ℝ) * |c| ≤ 90 * max (max (max |a| |b|) |c|) |e|)
    (he : (100 : ℝ) * |e| ≤ 90 * max (max (max |a| |b|) |c|) |e|) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ e = 0 := by
  set M := max (max (max |a| |b|) |c|) |e|
  have hnn : 0 ≤ M := le_trans (abs_nonneg a) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hm : M ≤ 90 / 100 * M := max_le (max_le (max_le (by linarith) (by linarith)) (by linarith)) (by linarith)
  have h0 : M = 0 := by linarith
  exact ⟨abs_eq_zero.mp (le_antisymm (by rw [← h0]; exact (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))) (abs_nonneg a)),
         abs_eq_zero.mp (le_antisymm (by rw [← h0]; exact (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))) (abs_nonneg b)),
         abs_eq_zero.mp (le_antisymm (by rw [← h0]; exact (le_max_right _ _).trans (le_max_left _ _)) (abs_nonneg c)),
         abs_eq_zero.mp (le_antisymm (by rw [← h0]; exact le_max_right _ _) (abs_nonneg e))⟩

private lemma eq_of_halfdiff_zero {a b : ℝ} (h : (a - b) / 2 = 0) : a = b := by linarith

private lemma swap01_sym (K : FaceMatrix) (hs : Kᵀ = K) (hd : ∀ i, K i i = 1)
    (h02 : K 0 2 = K 1 2) (h03 : K 0 3 = K 1 3) :
    ∀ i j, K ((Equiv.swap (0 : Fin 4) 1) i) ((Equiv.swap (0 : Fin 4) 1) j) = K i j := by
  have hsym : ∀ i j : Fin 4, K j i = K i j := fun i j => by
    simpa only [Matrix.transpose_apply] using congrArg (fun M : FaceMatrix => M i j) hs
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Equiv.swap_apply_def, hd, hsym 0 1, hsym 0 2, hsym 0 3, hsym 1 2, hsym 1 3, h02, h03]

private lemma swap0123_sym (K : FaceMatrix) (hs : Kᵀ = K) (hd : ∀ i, K i i = 1)
    (h02 : K 0 2 = K 1 3) (h03 : K 0 3 = K 1 2) :
    ∀ i j, K ((Equiv.swap (0 : Fin 4) 1 * Equiv.swap (2 : Fin 4) 3) i)
      ((Equiv.swap (0 : Fin 4) 1 * Equiv.swap (2 : Fin 4) 3) j) = K i j := by
  have hsym : ∀ i j : Fin 4, K j i = K i j := fun i j => by
    simpa only [Matrix.transpose_apply] using congrArg (fun M : FaceMatrix => M i j) hs
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def, hd, hsym 0 1, hsym 2 3, hsym 0 2, hsym 0 3, hsym 1 2, hsym 1 3, h02, h03]

private noncomputable abbrev rk : ℝ := ((1 : ℝ) / 4096)
private noncomputable abbrev rd : ℝ := ((1 : ℝ) / 8192)
private noncomputable abbrev c1 : ℝ := ((7737937 : ℝ) / 4194304)
private noncomputable abbrev a2 : ℝ := ((31859589 : ℝ) / 16777216)
private noncomputable abbrev b2 : ℝ := ((7043619 : ℝ) / 4194304)
private noncomputable abbrev k1a : ℝ := ((15875251 : ℝ) / 8388608)
private noncomputable abbrev k1b : ℝ := ((27661047 : ℝ) / 16777216)
private noncomputable abbrev d1a : ℝ := ((11702751 : ℝ) / 16777216)
private noncomputable abbrev d1b : ℝ := ((11330409 : ℝ) / 16777216)
private noncomputable abbrev d2c : ℝ := ((11377825 : ℝ) / 16777216)
private noncomputable abbrev k3c : ℝ := ((30769189 : ℝ) / 16777216)
private noncomputable abbrev d3c : ℝ := ((11614491 : ℝ) / 16777216)

private lemma box1_row0 (δ_k02 : ℝ) (δ_k03 : ℝ) (δ_d0 : ℝ) (u_k01 : ℝ) (u_k02 : ℝ) (u_k03 : ℝ) (u_k23 : ℝ) (u_d0 : ℝ) (u_d2 : ℝ) (u_d3 : ℝ)
    (hdiff0 : (2 : ℝ) * δ_k02 * u_k01 * u_d0 * u_d2 + (-6 : ℝ) * δ_k02 * u_k02 * u_d2 ^ 2 + (2 : ℝ) * δ_k02 * u_k03 * u_d2 * u_d3 + (2 : ℝ) * δ_k02 * u_d0 * u_d2 + (2 : ℝ) * δ_k03 * u_k01 * u_d0 * u_d3 + (2 : ℝ) * δ_k03 * u_k02 * u_d2 * u_d3 + (-6 : ℝ) * δ_k03 * u_k03 * u_d3 ^ 2 + (2 : ℝ) * δ_k03 * u_d0 * u_d3 + (6 : ℝ) * δ_d0 * u_k01 ^ 2 * u_d0 + (-2 : ℝ) * δ_d0 * u_k01 * u_k02 * u_d2 + (-2 : ℝ) * δ_d0 * u_k01 * u_k03 * u_d3 + (2 : ℝ) * δ_d0 * u_k02 * u_d2 + (2 : ℝ) * δ_d0 * u_k03 * u_d3 + (-6 : ℝ) * δ_d0 * u_d0 = 0) (hdiff1 : ((-1 : ℝ) / 2) * δ_k02 ^ 3 + (2 : ℝ) * δ_k02 ^ 2 * δ_d0 * u_d2 + (2 : ℝ) * δ_k02 * δ_k03 * δ_d0 * u_d3 + (2 : ℝ) * δ_k02 * δ_d0 ^ 2 * u_k01 + (-2 : ℝ) * δ_k02 * δ_d0 ^ 2 + (4 : ℝ) * δ_k02 * u_k01 * u_d0 ^ 2 + ((-3 : ℝ) / 2) * δ_k02 * u_k02 ^ 2 + (2 : ℝ) * δ_k02 * u_k02 * u_d0 * u_d2 + δ_k02 * u_k23 * u_d2 * u_d3 + (-4 : ℝ) * δ_k02 * u_d0 ^ 2 + (-3 : ℝ) * δ_k02 * u_d2 ^ 2 + ((3 : ℝ) / 2) * δ_k02 + (2 : ℝ) * δ_k03 * u_k02 * u_d0 * u_d3 + (-3 : ℝ) * δ_k03 * u_k23 * u_d3 ^ 2 + δ_k03 * u_d2 * u_d3 + (6 : ℝ) * δ_d0 * u_k01 * u_k02 * u_d0 + -(δ_d0 * u_k01 * u_k23 * u_d3) + -(δ_d0 * u_k01 * u_d2) + (-6 : ℝ) * δ_d0 * u_k02 * u_d0 + δ_d0 * u_k23 * u_d3 + δ_d0 * u_d2 = 0) (hdiff2 : (2 : ℝ) * δ_k02 * δ_k03 * δ_d0 * u_d2 + (2 : ℝ) * δ_k02 * u_k03 * u_d0 * u_d2 + (-3 : ℝ) * δ_k02 * u_k23 * u_d2 ^ 2 + δ_k02 * u_d2 * u_d3 + ((-1 : ℝ) / 2) * δ_k03 ^ 3 + (2 : ℝ) * δ_k03 ^ 2 * δ_d0 * u_d3 + (2 : ℝ) * δ_k03 * δ_d0 ^ 2 * u_k01 + (-2 : ℝ) * δ_k03 * δ_d0 ^ 2 + (4 : ℝ) * δ_k03 * u_k01 * u_d0 ^ 2 + ((-3 : ℝ) / 2) * δ_k03 * u_k03 ^ 2 + (2 : ℝ) * δ_k03 * u_k03 * u_d0 * u_d3 + δ_k03 * u_k23 * u_d2 * u_d3 + (-4 : ℝ) * δ_k03 * u_d0 ^ 2 + (-3 : ℝ) * δ_k03 * u_d3 ^ 2 + ((3 : ℝ) / 2) * δ_k03 + (6 : ℝ) * δ_d0 * u_k01 * u_k03 * u_d0 + -(δ_d0 * u_k01 * u_k23 * u_d2) + -(δ_d0 * u_k01 * u_d3) + (-6 : ℝ) * δ_d0 * u_k03 * u_d0 + δ_d0 * u_k23 * u_d2 + δ_d0 * u_d3 = 0) :
    (100 : ℝ) * δ_k02 + (((-60 : ℝ) * δ_k02 ^ 2 + (240 : ℝ) * δ_k02 * δ_d0 * u_d2 + (532 : ℝ) * δ_k03 * δ_d0 * u_d2 + (240 : ℝ) * δ_k03 * δ_d0 * u_d3 + (240 : ℝ) * δ_d0 ^ 2 * u_k01 + (-240 : ℝ) * δ_d0 ^ 2 + (480 : ℝ) * u_k01 * u_d0 ^ 2 + (-644 : ℝ) * u_k01 * u_d0 * u_d2 + (-180 : ℝ) * u_k02 ^ 2 + (240 : ℝ) * u_k02 * u_d0 * u_d2 + (1932 : ℝ) * u_k02 * u_d2 ^ 2 + (532 : ℝ) * u_k03 * u_d0 * u_d2 + (-644 : ℝ) * u_k03 * u_d2 * u_d3 + (-798 : ℝ) * u_k23 * u_d2 ^ 2 + (120 : ℝ) * u_k23 * u_d2 * u_d3 + (-480 : ℝ) * u_d0 ^ 2 + (-644 : ℝ) * u_d0 * u_d2 + (-360 : ℝ) * u_d2 ^ 2 + (266 : ℝ) * u_d2 * u_d3 + (80 : ℝ)) * δ_k02 + ((-133 : ℝ) * δ_k03 ^ 2 + (532 : ℝ) * δ_k03 * δ_d0 * u_d3 + (532 : ℝ) * δ_d0 ^ 2 * u_k01 + (-532 : ℝ) * δ_d0 ^ 2 + (1064 : ℝ) * u_k01 * u_d0 ^ 2 + (-644 : ℝ) * u_k01 * u_d0 * u_d3 + (240 : ℝ) * u_k02 * u_d0 * u_d3 + (-644 : ℝ) * u_k02 * u_d2 * u_d3 + (-399 : ℝ) * u_k03 ^ 2 + (532 : ℝ) * u_k03 * u_d0 * u_d3 + (1932 : ℝ) * u_k03 * u_d3 ^ 2 + (266 : ℝ) * u_k23 * u_d2 * u_d3 + (-360 : ℝ) * u_k23 * u_d3 ^ 2 + (-1064 : ℝ) * u_d0 ^ 2 + (-644 : ℝ) * u_d0 * u_d3 + (120 : ℝ) * u_d2 * u_d3 + (-798 : ℝ) * u_d3 ^ 2 + (399 : ℝ)) * δ_k03 + ((-1932 : ℝ) * u_k01 ^ 2 * u_d0 + (720 : ℝ) * u_k01 * u_k02 * u_d0 + (644 : ℝ) * u_k01 * u_k02 * u_d2 + (1596 : ℝ) * u_k01 * u_k03 * u_d0 + (644 : ℝ) * u_k01 * u_k03 * u_d3 + (-266 : ℝ) * u_k01 * u_k23 * u_d2 + (-120 : ℝ) * u_k01 * u_k23 * u_d3 + (-120 : ℝ) * u_k01 * u_d2 + (-266 : ℝ) * u_k01 * u_d3 + (-720 : ℝ) * u_k02 * u_d0 + (-644 : ℝ) * u_k02 * u_d2 + (-1596 : ℝ) * u_k03 * u_d0 + (-644 : ℝ) * u_k03 * u_d3 + (266 : ℝ) * u_k23 * u_d2 + (120 : ℝ) * u_k23 * u_d3 + (1932 : ℝ) * u_d0 + (120 : ℝ) * u_d2 + (266 : ℝ) * u_d3) * δ_d0) = 0 := by
  linear_combination (-322 : ℝ) * hdiff0 + (120 : ℝ) * hdiff1 + (266 : ℝ) * hdiff2

private lemma box1_hq0_0 (δ_k02 : ℝ) (δ_k03 : ℝ) (δ_d0 : ℝ) (u_k01 : ℝ) (u_k02 : ℝ) (u_k03 : ℝ) (u_k23 : ℝ) (u_d0 : ℝ) (u_d2 : ℝ) (u_d3 : ℝ)
    (h_δ_k02 : |δ_k02| ≤ ((1 : ℝ) / 4096)) (h_δ_k03 : |δ_k03| ≤ ((1 : ℝ) / 4096)) (h_δ_d0 : |δ_d0| ≤ ((1 : ℝ) / 8192)) (h_u_k01 : |u_k01 - ((15875251 : ℝ) / 8388608)| ≤ ((1 : ℝ) / 4096)) (h_u_k02 : |u_k02 - ((7737937 : ℝ) / 4194304)| ≤ ((1 : ℝ) / 4096)) (h_u_k03 : |u_k03 - ((7737937 : ℝ) / 4194304)| ≤ ((1 : ℝ) / 4096)) (h_u_k23 : |u_k23 - ((27661047 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_d0 : |u_d0 - ((11702751 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) (h_u_d2 : |u_d2 - ((11330409 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) (h_u_d3 : |u_d3 - ((11330409 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) :
    |(-60 : ℝ) * δ_k02 ^ 2 + (240 : ℝ) * δ_k02 * δ_d0 * u_d2 + (532 : ℝ) * δ_k03 * δ_d0 * u_d2 + (240 : ℝ) * δ_k03 * δ_d0 * u_d3 + (240 : ℝ) * δ_d0 ^ 2 * u_k01 + (-240 : ℝ) * δ_d0 ^ 2 + (480 : ℝ) * u_k01 * u_d0 ^ 2 + (-644 : ℝ) * u_k01 * u_d0 * u_d2 + (-180 : ℝ) * u_k02 ^ 2 + (240 : ℝ) * u_k02 * u_d0 * u_d2 + (1932 : ℝ) * u_k02 * u_d2 ^ 2 + (532 : ℝ) * u_k03 * u_d0 * u_d2 + (-644 : ℝ) * u_k03 * u_d2 * u_d3 + (-798 : ℝ) * u_k23 * u_d2 ^ 2 + (120 : ℝ) * u_k23 * u_d2 * u_d3 + (-480 : ℝ) * u_d0 ^ 2 + (-644 : ℝ) * u_d0 * u_d2 + (-360 : ℝ) * u_d2 ^ 2 + (266 : ℝ) * u_d2 * u_d3 + (80 : ℝ)| ≤ ((29699 : ℝ) / 10000) := by
  have hd0 : |((-60 : ℝ) * δ_k02 ^ 2) - ((-60 : ℝ) * ((0 : ℝ) ^ 2))| ≤ ((1 : ℝ) / 100000) := abs_csq (by simpa [sub_zero] using h_δ_k02 : |δ_k02 - 0| ≤ rk) (by norm_num)
  have hd1 : |((240 : ℝ) * δ_k02 * δ_d0 * u_d2) - ((240 : ℝ) * ((0 : ℝ) * (0 : ℝ) * d1b))| ≤ ((1 : ℝ) / 100000) := abs_c3 (by simpa [sub_zero] using h_δ_k02 : |δ_k02 - 0| ≤ rk) (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_d2 (by norm_num)
  have hd2 : |((532 : ℝ) * δ_k03 * δ_d0 * u_d2) - ((532 : ℝ) * ((0 : ℝ) * (0 : ℝ) * d1b))| ≤ ((1 : ℝ) / 50000) := abs_c3 (by simpa [sub_zero] using h_δ_k03 : |δ_k03 - 0| ≤ rk) (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_d2 (by norm_num)
  have hd3 : |((240 : ℝ) * δ_k03 * δ_d0 * u_d3) - ((240 : ℝ) * ((0 : ℝ) * (0 : ℝ) * d1b))| ≤ ((1 : ℝ) / 100000) := abs_c3 (by simpa [sub_zero] using h_δ_k03 : |δ_k03 - 0| ≤ rk) (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_d3 (by norm_num)
  have hd4 : |((240 : ℝ) * δ_d0 ^ 2 * u_k01) - ((240 : ℝ) * ((0 : ℝ) ^ 2 * k1a))| ≤ ((1 : ℝ) / 100000) := abs_c2sq (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_k01 (by norm_num)
  have hd5 : |((-240 : ℝ) * δ_d0 ^ 2) - ((-240 : ℝ) * ((0 : ℝ) ^ 2))| ≤ ((1 : ℝ) / 100000) := abs_csq (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) (by norm_num)
  have hd6 : |((480 : ℝ) * u_k01 * u_d0 ^ 2) - ((480 : ℝ) * (k1a * d1a ^ 2))| ≤ ((847 : ℝ) / 4000) := abs_cb2 h_u_k01 h_u_d0 (by norm_num)
  have hd7 : |((-644 : ℝ) * u_k01 * u_d0 * u_d2) - ((-644 : ℝ) * (k1a * d1a * d1b))| ≤ ((6959 : ℝ) / 25000) := abs_c3 h_u_k01 h_u_d0 h_u_d2 (by norm_num)
  have hd8 : |((-180 : ℝ) * u_k02 ^ 2) - ((-180 : ℝ) * (c1 ^ 2))| ≤ ((2027 : ℝ) / 12500) := abs_csq h_u_k02 (by norm_num)
  have hd9 : |((240 : ℝ) * u_k02 * u_d0 * u_d2) - ((240 : ℝ) * (c1 * d1a * d1b))| ≤ ((10183 : ℝ) / 100000) := abs_c3 h_u_k02 h_u_d0 h_u_d2 (by norm_num)
  have hd10 : |((1932 : ℝ) * u_k02 * u_d2 ^ 2) - ((1932 : ℝ) * (c1 * d1b ^ 2))| ≤ ((40147 : ℝ) / 50000) := abs_cb2 h_u_k02 h_u_d2 (by norm_num)
  have hd11 : |((532 : ℝ) * u_k03 * u_d0 * u_d2) - ((532 : ℝ) * (c1 * d1a * d1b))| ≤ ((22571 : ℝ) / 100000) := abs_c3 h_u_k03 h_u_d0 h_u_d2 (by norm_num)
  have hd12 : |((-644 : ℝ) * u_k03 * u_d2 * u_d3) - ((-644 : ℝ) * (c1 * d1b * d1b))| ≤ ((5353 : ℝ) / 20000) := abs_c3 h_u_k03 h_u_d2 h_u_d3 (by norm_num)
  have hd13 : |((-798 : ℝ) * u_k23 * u_d2 ^ 2) - ((-798 : ℝ) * (k1b * d1b ^ 2))| ≤ ((3823 : ℝ) / 12500) := abs_cb2 h_u_k23 h_u_d2 (by norm_num)
  have hd14 : |((120 : ℝ) * u_k23 * u_d2 * u_d3) - ((120 : ℝ) * (k1b * d1b * d1b))| ≤ ((23 : ℝ) / 500) := abs_c3 h_u_k23 h_u_d2 h_u_d3 (by norm_num)
  have hd15 : |((-480 : ℝ) * u_d0 ^ 2) - ((-480 : ℝ) * (d1a ^ 2))| ≤ ((327 : ℝ) / 4000) := abs_csq h_u_d0 (by norm_num)
  have hd16 : |((-644 : ℝ) * u_d0 * u_d2) - ((-644 : ℝ) * (d1a * d1b))| ≤ ((5397 : ℝ) / 50000) := abs_c2 h_u_d0 h_u_d2 (by norm_num)
  have hd17 : |((-360 : ℝ) * u_d2 ^ 2) - ((-360 : ℝ) * (d1b ^ 2))| ≤ ((5937 : ℝ) / 100000) := abs_csq h_u_d2 (by norm_num)
  have hd18 : |((266 : ℝ) * u_d2 * u_d3) - ((266 : ℝ) * (d1b * d1b))| ≤ ((4387 : ℝ) / 100000) := abs_c2 h_u_d2 h_u_d3 (by norm_num)
  have hd19 : |((80 : ℝ)) - ((80 : ℝ))| ≤ (0 : ℝ) := (by simp : |(80 : ℝ) - (80 : ℝ)| ≤ 0)
  have htot := (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff hd0 hd1) hd2) hd3) hd4) hd5) hd6) hd7) hd8) hd9) hd10) hd11) hd12) hd13) hd14) hd15) hd16) hd17) hd18) hd19)
  have htri := abs_tri_diff htot
  exact htri.trans (by norm_num)

private lemma box1_hq0_1 (δ_k03 : ℝ) (δ_d0 : ℝ) (u_k01 : ℝ) (u_k02 : ℝ) (u_k03 : ℝ) (u_k23 : ℝ) (u_d0 : ℝ) (u_d2 : ℝ) (u_d3 : ℝ)
    (h_δ_k03 : |δ_k03| ≤ ((1 : ℝ) / 4096)) (h_δ_d0 : |δ_d0| ≤ ((1 : ℝ) / 8192)) (h_u_k01 : |u_k01 - ((15875251 : ℝ) / 8388608)| ≤ ((1 : ℝ) / 4096)) (h_u_k02 : |u_k02 - ((7737937 : ℝ) / 4194304)| ≤ ((1 : ℝ) / 4096)) (h_u_k03 : |u_k03 - ((7737937 : ℝ) / 4194304)| ≤ ((1 : ℝ) / 4096)) (h_u_k23 : |u_k23 - ((27661047 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_d0 : |u_d0 - ((11702751 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) (h_u_d2 : |u_d2 - ((11330409 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) (h_u_d3 : |u_d3 - ((11330409 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) :
    |(-133 : ℝ) * δ_k03 ^ 2 + (532 : ℝ) * δ_k03 * δ_d0 * u_d3 + (532 : ℝ) * δ_d0 ^ 2 * u_k01 + (-532 : ℝ) * δ_d0 ^ 2 + (1064 : ℝ) * u_k01 * u_d0 ^ 2 + (-644 : ℝ) * u_k01 * u_d0 * u_d3 + (240 : ℝ) * u_k02 * u_d0 * u_d3 + (-644 : ℝ) * u_k02 * u_d2 * u_d3 + (-399 : ℝ) * u_k03 ^ 2 + (532 : ℝ) * u_k03 * u_d0 * u_d3 + (1932 : ℝ) * u_k03 * u_d3 ^ 2 + (266 : ℝ) * u_k23 * u_d2 * u_d3 + (-360 : ℝ) * u_k23 * u_d3 ^ 2 + (-1064 : ℝ) * u_d0 ^ 2 + (-644 : ℝ) * u_d0 * u_d3 + (120 : ℝ) * u_d2 * u_d3 + (-798 : ℝ) * u_d3 ^ 2 + (399 : ℝ)| ≤ ((34769 : ℝ) / 10000) := by
  have hd0 : |((-133 : ℝ) * δ_k03 ^ 2) - ((-133 : ℝ) * ((0 : ℝ) ^ 2))| ≤ ((1 : ℝ) / 100000) := abs_csq (by simpa [sub_zero] using h_δ_k03 : |δ_k03 - 0| ≤ rk) (by norm_num)
  have hd1 : |((532 : ℝ) * δ_k03 * δ_d0 * u_d3) - ((532 : ℝ) * ((0 : ℝ) * (0 : ℝ) * d1b))| ≤ ((1 : ℝ) / 50000) := abs_c3 (by simpa [sub_zero] using h_δ_k03 : |δ_k03 - 0| ≤ rk) (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_d3 (by norm_num)
  have hd2 : |((532 : ℝ) * δ_d0 ^ 2 * u_k01) - ((532 : ℝ) * ((0 : ℝ) ^ 2 * k1a))| ≤ ((1 : ℝ) / 50000) := abs_c2sq (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_k01 (by norm_num)
  have hd3 : |((-532 : ℝ) * δ_d0 ^ 2) - ((-532 : ℝ) * ((0 : ℝ) ^ 2))| ≤ ((1 : ℝ) / 100000) := abs_csq (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) (by norm_num)
  have hd4 : |((1064 : ℝ) * u_k01 * u_d0 ^ 2) - ((1064 : ℝ) * (k1a * d1a ^ 2))| ≤ ((23469 : ℝ) / 50000) := abs_cb2 h_u_k01 h_u_d0 (by norm_num)
  have hd5 : |((-644 : ℝ) * u_k01 * u_d0 * u_d3) - ((-644 : ℝ) * (k1a * d1a * d1b))| ≤ ((6959 : ℝ) / 25000) := abs_c3 h_u_k01 h_u_d0 h_u_d3 (by norm_num)
  have hd6 : |((240 : ℝ) * u_k02 * u_d0 * u_d3) - ((240 : ℝ) * (c1 * d1a * d1b))| ≤ ((10183 : ℝ) / 100000) := abs_c3 h_u_k02 h_u_d0 h_u_d3 (by norm_num)
  have hd7 : |((-644 : ℝ) * u_k02 * u_d2 * u_d3) - ((-644 : ℝ) * (c1 * d1b * d1b))| ≤ ((5353 : ℝ) / 20000) := abs_c3 h_u_k02 h_u_d2 h_u_d3 (by norm_num)
  have hd8 : |((-399 : ℝ) * u_k03 ^ 2) - ((-399 : ℝ) * (c1 ^ 2))| ≤ ((7189 : ℝ) / 20000) := abs_csq h_u_k03 (by norm_num)
  have hd9 : |((532 : ℝ) * u_k03 * u_d0 * u_d3) - ((532 : ℝ) * (c1 * d1a * d1b))| ≤ ((22571 : ℝ) / 100000) := abs_c3 h_u_k03 h_u_d0 h_u_d3 (by norm_num)
  have hd10 : |((1932 : ℝ) * u_k03 * u_d3 ^ 2) - ((1932 : ℝ) * (c1 * d1b ^ 2))| ≤ ((40147 : ℝ) / 50000) := abs_cb2 h_u_k03 h_u_d3 (by norm_num)
  have hd11 : |((266 : ℝ) * u_k23 * u_d2 * u_d3) - ((266 : ℝ) * (k1b * d1b * d1b))| ≤ ((2039 : ℝ) / 20000) := abs_c3 h_u_k23 h_u_d2 h_u_d3 (by norm_num)
  have hd12 : |((-360 : ℝ) * u_k23 * u_d3 ^ 2) - ((-360 : ℝ) * (k1b * d1b ^ 2))| ≤ ((6899 : ℝ) / 50000) := abs_cb2 h_u_k23 h_u_d3 (by norm_num)
  have hd13 : |((-1064 : ℝ) * u_d0 ^ 2) - ((-1064 : ℝ) * (d1a ^ 2))| ≤ ((9061 : ℝ) / 50000) := abs_csq h_u_d0 (by norm_num)
  have hd14 : |((-644 : ℝ) * u_d0 * u_d3) - ((-644 : ℝ) * (d1a * d1b))| ≤ ((5397 : ℝ) / 50000) := abs_c2 h_u_d0 h_u_d3 (by norm_num)
  have hd15 : |((120 : ℝ) * u_d2 * u_d3) - ((120 : ℝ) * (d1b * d1b))| ≤ ((1979 : ℝ) / 100000) := abs_c2 h_u_d2 h_u_d3 (by norm_num)
  have hd16 : |((-798 : ℝ) * u_d3 ^ 2) - ((-798 : ℝ) * (d1b ^ 2))| ≤ ((13159 : ℝ) / 100000) := abs_csq h_u_d3 (by norm_num)
  have hd17 : |((399 : ℝ)) - ((399 : ℝ))| ≤ (0 : ℝ) := (by simp : |(399 : ℝ) - (399 : ℝ)| ≤ 0)
  have htot := (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff hd0 hd1) hd2) hd3) hd4) hd5) hd6) hd7) hd8) hd9) hd10) hd11) hd12) hd13) hd14) hd15) hd16) hd17)
  have htri := abs_tri_diff htot
  exact htri.trans (by norm_num)

private lemma box1_hq0_2 (u_k01 : ℝ) (u_k02 : ℝ) (u_k03 : ℝ) (u_k23 : ℝ) (u_d0 : ℝ) (u_d2 : ℝ) (u_d3 : ℝ)
    (h_u_k01 : |u_k01 - ((15875251 : ℝ) / 8388608)| ≤ ((1 : ℝ) / 4096)) (h_u_k02 : |u_k02 - ((7737937 : ℝ) / 4194304)| ≤ ((1 : ℝ) / 4096)) (h_u_k03 : |u_k03 - ((7737937 : ℝ) / 4194304)| ≤ ((1 : ℝ) / 4096)) (h_u_k23 : |u_k23 - ((27661047 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_d0 : |u_d0 - ((11702751 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) (h_u_d2 : |u_d2 - ((11330409 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) (h_u_d3 : |u_d3 - ((11330409 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) :
    |(-1932 : ℝ) * u_k01 ^ 2 * u_d0 + (720 : ℝ) * u_k01 * u_k02 * u_d0 + (644 : ℝ) * u_k01 * u_k02 * u_d2 + (1596 : ℝ) * u_k01 * u_k03 * u_d0 + (644 : ℝ) * u_k01 * u_k03 * u_d3 + (-266 : ℝ) * u_k01 * u_k23 * u_d2 + (-120 : ℝ) * u_k01 * u_k23 * u_d3 + (-120 : ℝ) * u_k01 * u_d2 + (-266 : ℝ) * u_k01 * u_d3 + (-720 : ℝ) * u_k02 * u_d0 + (-644 : ℝ) * u_k02 * u_d2 + (-1596 : ℝ) * u_k03 * u_d0 + (-644 : ℝ) * u_k03 * u_d3 + (266 : ℝ) * u_k23 * u_d2 + (120 : ℝ) * u_k23 * u_d3 + (1932 : ℝ) * u_d0 + (120 : ℝ) * u_d2 + (266 : ℝ) * u_d3| ≤ ((112781 : ℝ) / 10000) := by
  have hd0 : |((-1932 : ℝ) * u_k01 ^ 2 * u_d0) - ((-1932 : ℝ) * (k1a ^ 2 * d1a))| ≤ ((104513 : ℝ) / 50000) := abs_c2sq h_u_k01 h_u_d0 (by norm_num)
  have hd1 : |((720 : ℝ) * u_k01 * u_k02 * u_d0) - ((720 : ℝ) * (k1a * c1 * d1a))| ≤ ((76523 : ℝ) / 100000) := abs_c3 h_u_k01 h_u_k02 h_u_d0 (by norm_num)
  have hd2 : |((644 : ℝ) * u_k01 * u_k02 * u_d2) - ((644 : ℝ) * (k1a * c1 * d1b))| ≤ ((67141 : ℝ) / 100000) := abs_c3 h_u_k01 h_u_k02 h_u_d2 (by norm_num)
  have hd3 : |((1596 : ℝ) * u_k01 * u_k03 * u_d0) - ((1596 : ℝ) * (k1a * c1 * d1a))| ≤ ((21203 : ℝ) / 12500) := abs_c3 h_u_k01 h_u_k03 h_u_d0 (by norm_num)
  have hd4 : |((644 : ℝ) * u_k01 * u_k03 * u_d3) - ((644 : ℝ) * (k1a * c1 * d1b))| ≤ ((67141 : ℝ) / 100000) := abs_c3 h_u_k01 h_u_k03 h_u_d3 (by norm_num)
  have hd5 : |((-266 : ℝ) * u_k01 * u_k23 * u_d2) - ((-266 : ℝ) * (k1a * k1b * d1b))| ≤ ((25667 : ℝ) / 100000) := abs_c3 h_u_k01 h_u_k23 h_u_d2 (by norm_num)
  have hd6 : |((-120 : ℝ) * u_k01 * u_k23 * u_d3) - ((-120 : ℝ) * (k1a * k1b * d1b))| ≤ ((11579 : ℝ) / 100000) := abs_c3 h_u_k01 h_u_k23 h_u_d3 (by norm_num)
  have hd7 : |((-120 : ℝ) * u_k01 * u_d2) - ((-120 : ℝ) * (k1a * d1b))| ≤ ((297 : ℝ) / 6250) := abs_c2 h_u_k01 h_u_d2 (by norm_num)
  have hd8 : |((-266 : ℝ) * u_k01 * u_d3) - ((-266 : ℝ) * (k1a * d1b))| ≤ ((2633 : ℝ) / 25000) := abs_c2 h_u_k01 h_u_d3 (by norm_num)
  have hd9 : |((-720 : ℝ) * u_k02 * u_d0) - ((-720 : ℝ) * (c1 * d1a))| ≤ ((28479 : ℝ) / 100000) := abs_c2 h_u_k02 h_u_d0 (by norm_num)
  have hd10 : |((-644 : ℝ) * u_k02 * u_d2) - ((-644 : ℝ) * (c1 * d1b))| ≤ ((6281 : ℝ) / 25000) := abs_c2 h_u_k02 h_u_d2 (by norm_num)
  have hd11 : |((-1596 : ℝ) * u_k03 * u_d0) - ((-1596 : ℝ) * (c1 * d1a))| ≤ ((63127 : ℝ) / 100000) := abs_c2 h_u_k03 h_u_d0 (by norm_num)
  have hd12 : |((-644 : ℝ) * u_k03 * u_d3) - ((-644 : ℝ) * (c1 * d1b))| ≤ ((6281 : ℝ) / 25000) := abs_c2 h_u_k03 h_u_d3 (by norm_num)
  have hd13 : |((266 : ℝ) * u_k23 * u_d2) - ((266 : ℝ) * (k1b * d1b))| ≤ ((9741 : ℝ) / 100000) := abs_c2 h_u_k23 h_u_d2 (by norm_num)
  have hd14 : |((120 : ℝ) * u_k23 * u_d3) - ((120 : ℝ) * (k1b * d1b))| ≤ ((879 : ℝ) / 20000) := abs_c2 h_u_k23 h_u_d3 (by norm_num)
  have hd15 : |((1932 : ℝ) * u_d0) - ((1932 : ℝ) * ((11702751 : ℝ) / 16777216))| ≤ ((737 : ℝ) / 3125) := (abs_cmul_diff h_u_d0).trans (by norm_num)
  have hd16 : |((120 : ℝ) * u_d2) - ((120 : ℝ) * ((11330409 : ℝ) / 16777216))| ≤ ((293 : ℝ) / 20000) := (abs_cmul_diff h_u_d2).trans (by norm_num)
  have hd17 : |((266 : ℝ) * u_d3) - ((266 : ℝ) * ((11330409 : ℝ) / 16777216))| ≤ ((203 : ℝ) / 6250) := (abs_cmul_diff h_u_d3).trans (by norm_num)
  have htot := (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff hd0 hd1) hd2) hd3) hd4) hd5) hd6) hd7) hd8) hd9) hd10) hd11) hd12) hd13) hd14) hd15) hd16) hd17)
  have htri := abs_tri_diff htot
  exact htri.trans (by norm_num)

private lemma box1_row1 (δ_k02 : ℝ) (δ_k03 : ℝ) (δ_d0 : ℝ) (u_k01 : ℝ) (u_k02 : ℝ) (u_k03 : ℝ) (u_k23 : ℝ) (u_d0 : ℝ) (u_d2 : ℝ) (u_d3 : ℝ)
    (hdiff0 : (2 : ℝ) * δ_k02 * u_k01 * u_d0 * u_d2 + (-6 : ℝ) * δ_k02 * u_k02 * u_d2 ^ 2 + (2 : ℝ) * δ_k02 * u_k03 * u_d2 * u_d3 + (2 : ℝ) * δ_k02 * u_d0 * u_d2 + (2 : ℝ) * δ_k03 * u_k01 * u_d0 * u_d3 + (2 : ℝ) * δ_k03 * u_k02 * u_d2 * u_d3 + (-6 : ℝ) * δ_k03 * u_k03 * u_d3 ^ 2 + (2 : ℝ) * δ_k03 * u_d0 * u_d3 + (6 : ℝ) * δ_d0 * u_k01 ^ 2 * u_d0 + (-2 : ℝ) * δ_d0 * u_k01 * u_k02 * u_d2 + (-2 : ℝ) * δ_d0 * u_k01 * u_k03 * u_d3 + (2 : ℝ) * δ_d0 * u_k02 * u_d2 + (2 : ℝ) * δ_d0 * u_k03 * u_d3 + (-6 : ℝ) * δ_d0 * u_d0 = 0) (hdiff1 : ((-1 : ℝ) / 2) * δ_k02 ^ 3 + (2 : ℝ) * δ_k02 ^ 2 * δ_d0 * u_d2 + (2 : ℝ) * δ_k02 * δ_k03 * δ_d0 * u_d3 + (2 : ℝ) * δ_k02 * δ_d0 ^ 2 * u_k01 + (-2 : ℝ) * δ_k02 * δ_d0 ^ 2 + (4 : ℝ) * δ_k02 * u_k01 * u_d0 ^ 2 + ((-3 : ℝ) / 2) * δ_k02 * u_k02 ^ 2 + (2 : ℝ) * δ_k02 * u_k02 * u_d0 * u_d2 + δ_k02 * u_k23 * u_d2 * u_d3 + (-4 : ℝ) * δ_k02 * u_d0 ^ 2 + (-3 : ℝ) * δ_k02 * u_d2 ^ 2 + ((3 : ℝ) / 2) * δ_k02 + (2 : ℝ) * δ_k03 * u_k02 * u_d0 * u_d3 + (-3 : ℝ) * δ_k03 * u_k23 * u_d3 ^ 2 + δ_k03 * u_d2 * u_d3 + (6 : ℝ) * δ_d0 * u_k01 * u_k02 * u_d0 + -(δ_d0 * u_k01 * u_k23 * u_d3) + -(δ_d0 * u_k01 * u_d2) + (-6 : ℝ) * δ_d0 * u_k02 * u_d0 + δ_d0 * u_k23 * u_d3 + δ_d0 * u_d2 = 0) (hdiff2 : (2 : ℝ) * δ_k02 * δ_k03 * δ_d0 * u_d2 + (2 : ℝ) * δ_k02 * u_k03 * u_d0 * u_d2 + (-3 : ℝ) * δ_k02 * u_k23 * u_d2 ^ 2 + δ_k02 * u_d2 * u_d3 + ((-1 : ℝ) / 2) * δ_k03 ^ 3 + (2 : ℝ) * δ_k03 ^ 2 * δ_d0 * u_d3 + (2 : ℝ) * δ_k03 * δ_d0 ^ 2 * u_k01 + (-2 : ℝ) * δ_k03 * δ_d0 ^ 2 + (4 : ℝ) * δ_k03 * u_k01 * u_d0 ^ 2 + ((-3 : ℝ) / 2) * δ_k03 * u_k03 ^ 2 + (2 : ℝ) * δ_k03 * u_k03 * u_d0 * u_d3 + δ_k03 * u_k23 * u_d2 * u_d3 + (-4 : ℝ) * δ_k03 * u_d0 ^ 2 + (-3 : ℝ) * δ_k03 * u_d3 ^ 2 + ((3 : ℝ) / 2) * δ_k03 + (6 : ℝ) * δ_d0 * u_k01 * u_k03 * u_d0 + -(δ_d0 * u_k01 * u_k23 * u_d2) + -(δ_d0 * u_k01 * u_d3) + (-6 : ℝ) * δ_d0 * u_k03 * u_d0 + δ_d0 * u_k23 * u_d2 + δ_d0 * u_d3 = 0) :
    (100 : ℝ) * δ_k03 + (((-133 : ℝ) * δ_k02 ^ 2 + (532 : ℝ) * δ_k02 * δ_d0 * u_d2 + (240 : ℝ) * δ_k03 * δ_d0 * u_d2 + (532 : ℝ) * δ_k03 * δ_d0 * u_d3 + (532 : ℝ) * δ_d0 ^ 2 * u_k01 + (-532 : ℝ) * δ_d0 ^ 2 + (1064 : ℝ) * u_k01 * u_d0 ^ 2 + (-644 : ℝ) * u_k01 * u_d0 * u_d2 + (-399 : ℝ) * u_k02 ^ 2 + (532 : ℝ) * u_k02 * u_d0 * u_d2 + (1932 : ℝ) * u_k02 * u_d2 ^ 2 + (240 : ℝ) * u_k03 * u_d0 * u_d2 + (-644 : ℝ) * u_k03 * u_d2 * u_d3 + (-360 : ℝ) * u_k23 * u_d2 ^ 2 + (266 : ℝ) * u_k23 * u_d2 * u_d3 + (-1064 : ℝ) * u_d0 ^ 2 + (-644 : ℝ) * u_d0 * u_d2 + (-798 : ℝ) * u_d2 ^ 2 + (120 : ℝ) * u_d2 * u_d3 + (399 : ℝ)) * δ_k02 + ((-60 : ℝ) * δ_k03 ^ 2 + (240 : ℝ) * δ_k03 * δ_d0 * u_d3 + (240 : ℝ) * δ_d0 ^ 2 * u_k01 + (-240 : ℝ) * δ_d0 ^ 2 + (480 : ℝ) * u_k01 * u_d0 ^ 2 + (-644 : ℝ) * u_k01 * u_d0 * u_d3 + (532 : ℝ) * u_k02 * u_d0 * u_d3 + (-644 : ℝ) * u_k02 * u_d2 * u_d3 + (-180 : ℝ) * u_k03 ^ 2 + (240 : ℝ) * u_k03 * u_d0 * u_d3 + (1932 : ℝ) * u_k03 * u_d3 ^ 2 + (120 : ℝ) * u_k23 * u_d2 * u_d3 + (-798 : ℝ) * u_k23 * u_d3 ^ 2 + (-480 : ℝ) * u_d0 ^ 2 + (-644 : ℝ) * u_d0 * u_d3 + (266 : ℝ) * u_d2 * u_d3 + (-360 : ℝ) * u_d3 ^ 2 + (80 : ℝ)) * δ_k03 + ((-1932 : ℝ) * u_k01 ^ 2 * u_d0 + (1596 : ℝ) * u_k01 * u_k02 * u_d0 + (644 : ℝ) * u_k01 * u_k02 * u_d2 + (720 : ℝ) * u_k01 * u_k03 * u_d0 + (644 : ℝ) * u_k01 * u_k03 * u_d3 + (-120 : ℝ) * u_k01 * u_k23 * u_d2 + (-266 : ℝ) * u_k01 * u_k23 * u_d3 + (-266 : ℝ) * u_k01 * u_d2 + (-120 : ℝ) * u_k01 * u_d3 + (-1596 : ℝ) * u_k02 * u_d0 + (-644 : ℝ) * u_k02 * u_d2 + (-720 : ℝ) * u_k03 * u_d0 + (-644 : ℝ) * u_k03 * u_d3 + (120 : ℝ) * u_k23 * u_d2 + (266 : ℝ) * u_k23 * u_d3 + (1932 : ℝ) * u_d0 + (266 : ℝ) * u_d2 + (120 : ℝ) * u_d3) * δ_d0) = 0 := by
  linear_combination (-322 : ℝ) * hdiff0 + (266 : ℝ) * hdiff1 + (120 : ℝ) * hdiff2

private lemma box1_hq1_0 (δ_k02 : ℝ) (δ_k03 : ℝ) (δ_d0 : ℝ) (u_k01 : ℝ) (u_k02 : ℝ) (u_k03 : ℝ) (u_k23 : ℝ) (u_d0 : ℝ) (u_d2 : ℝ) (u_d3 : ℝ)
    (h_δ_k02 : |δ_k02| ≤ ((1 : ℝ) / 4096)) (h_δ_k03 : |δ_k03| ≤ ((1 : ℝ) / 4096)) (h_δ_d0 : |δ_d0| ≤ ((1 : ℝ) / 8192)) (h_u_k01 : |u_k01 - ((15875251 : ℝ) / 8388608)| ≤ ((1 : ℝ) / 4096)) (h_u_k02 : |u_k02 - ((7737937 : ℝ) / 4194304)| ≤ ((1 : ℝ) / 4096)) (h_u_k03 : |u_k03 - ((7737937 : ℝ) / 4194304)| ≤ ((1 : ℝ) / 4096)) (h_u_k23 : |u_k23 - ((27661047 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_d0 : |u_d0 - ((11702751 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) (h_u_d2 : |u_d2 - ((11330409 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) (h_u_d3 : |u_d3 - ((11330409 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) :
    |(-133 : ℝ) * δ_k02 ^ 2 + (532 : ℝ) * δ_k02 * δ_d0 * u_d2 + (240 : ℝ) * δ_k03 * δ_d0 * u_d2 + (532 : ℝ) * δ_k03 * δ_d0 * u_d3 + (532 : ℝ) * δ_d0 ^ 2 * u_k01 + (-532 : ℝ) * δ_d0 ^ 2 + (1064 : ℝ) * u_k01 * u_d0 ^ 2 + (-644 : ℝ) * u_k01 * u_d0 * u_d2 + (-399 : ℝ) * u_k02 ^ 2 + (532 : ℝ) * u_k02 * u_d0 * u_d2 + (1932 : ℝ) * u_k02 * u_d2 ^ 2 + (240 : ℝ) * u_k03 * u_d0 * u_d2 + (-644 : ℝ) * u_k03 * u_d2 * u_d3 + (-360 : ℝ) * u_k23 * u_d2 ^ 2 + (266 : ℝ) * u_k23 * u_d2 * u_d3 + (-1064 : ℝ) * u_d0 ^ 2 + (-644 : ℝ) * u_d0 * u_d2 + (-798 : ℝ) * u_d2 ^ 2 + (120 : ℝ) * u_d2 * u_d3 + (399 : ℝ)| ≤ ((3477 : ℝ) / 1000) := by
  have hd0 : |((-133 : ℝ) * δ_k02 ^ 2) - ((-133 : ℝ) * ((0 : ℝ) ^ 2))| ≤ ((1 : ℝ) / 100000) := abs_csq (by simpa [sub_zero] using h_δ_k02 : |δ_k02 - 0| ≤ rk) (by norm_num)
  have hd1 : |((532 : ℝ) * δ_k02 * δ_d0 * u_d2) - ((532 : ℝ) * ((0 : ℝ) * (0 : ℝ) * d1b))| ≤ ((1 : ℝ) / 50000) := abs_c3 (by simpa [sub_zero] using h_δ_k02 : |δ_k02 - 0| ≤ rk) (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_d2 (by norm_num)
  have hd2 : |((240 : ℝ) * δ_k03 * δ_d0 * u_d2) - ((240 : ℝ) * ((0 : ℝ) * (0 : ℝ) * d1b))| ≤ ((1 : ℝ) / 100000) := abs_c3 (by simpa [sub_zero] using h_δ_k03 : |δ_k03 - 0| ≤ rk) (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_d2 (by norm_num)
  have hd3 : |((532 : ℝ) * δ_k03 * δ_d0 * u_d3) - ((532 : ℝ) * ((0 : ℝ) * (0 : ℝ) * d1b))| ≤ ((1 : ℝ) / 50000) := abs_c3 (by simpa [sub_zero] using h_δ_k03 : |δ_k03 - 0| ≤ rk) (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_d3 (by norm_num)
  have hd4 : |((532 : ℝ) * δ_d0 ^ 2 * u_k01) - ((532 : ℝ) * ((0 : ℝ) ^ 2 * k1a))| ≤ ((1 : ℝ) / 50000) := abs_c2sq (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_k01 (by norm_num)
  have hd5 : |((-532 : ℝ) * δ_d0 ^ 2) - ((-532 : ℝ) * ((0 : ℝ) ^ 2))| ≤ ((1 : ℝ) / 100000) := abs_csq (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) (by norm_num)
  have hd6 : |((1064 : ℝ) * u_k01 * u_d0 ^ 2) - ((1064 : ℝ) * (k1a * d1a ^ 2))| ≤ ((23469 : ℝ) / 50000) := abs_cb2 h_u_k01 h_u_d0 (by norm_num)
  have hd7 : |((-644 : ℝ) * u_k01 * u_d0 * u_d2) - ((-644 : ℝ) * (k1a * d1a * d1b))| ≤ ((6959 : ℝ) / 25000) := abs_c3 h_u_k01 h_u_d0 h_u_d2 (by norm_num)
  have hd8 : |((-399 : ℝ) * u_k02 ^ 2) - ((-399 : ℝ) * (c1 ^ 2))| ≤ ((7189 : ℝ) / 20000) := abs_csq h_u_k02 (by norm_num)
  have hd9 : |((532 : ℝ) * u_k02 * u_d0 * u_d2) - ((532 : ℝ) * (c1 * d1a * d1b))| ≤ ((22571 : ℝ) / 100000) := abs_c3 h_u_k02 h_u_d0 h_u_d2 (by norm_num)
  have hd10 : |((1932 : ℝ) * u_k02 * u_d2 ^ 2) - ((1932 : ℝ) * (c1 * d1b ^ 2))| ≤ ((40147 : ℝ) / 50000) := abs_cb2 h_u_k02 h_u_d2 (by norm_num)
  have hd11 : |((240 : ℝ) * u_k03 * u_d0 * u_d2) - ((240 : ℝ) * (c1 * d1a * d1b))| ≤ ((10183 : ℝ) / 100000) := abs_c3 h_u_k03 h_u_d0 h_u_d2 (by norm_num)
  have hd12 : |((-644 : ℝ) * u_k03 * u_d2 * u_d3) - ((-644 : ℝ) * (c1 * d1b * d1b))| ≤ ((5353 : ℝ) / 20000) := abs_c3 h_u_k03 h_u_d2 h_u_d3 (by norm_num)
  have hd13 : |((-360 : ℝ) * u_k23 * u_d2 ^ 2) - ((-360 : ℝ) * (k1b * d1b ^ 2))| ≤ ((6899 : ℝ) / 50000) := abs_cb2 h_u_k23 h_u_d2 (by norm_num)
  have hd14 : |((266 : ℝ) * u_k23 * u_d2 * u_d3) - ((266 : ℝ) * (k1b * d1b * d1b))| ≤ ((2039 : ℝ) / 20000) := abs_c3 h_u_k23 h_u_d2 h_u_d3 (by norm_num)
  have hd15 : |((-1064 : ℝ) * u_d0 ^ 2) - ((-1064 : ℝ) * (d1a ^ 2))| ≤ ((9061 : ℝ) / 50000) := abs_csq h_u_d0 (by norm_num)
  have hd16 : |((-644 : ℝ) * u_d0 * u_d2) - ((-644 : ℝ) * (d1a * d1b))| ≤ ((5397 : ℝ) / 50000) := abs_c2 h_u_d0 h_u_d2 (by norm_num)
  have hd17 : |((-798 : ℝ) * u_d2 ^ 2) - ((-798 : ℝ) * (d1b ^ 2))| ≤ ((13159 : ℝ) / 100000) := abs_csq h_u_d2 (by norm_num)
  have hd18 : |((120 : ℝ) * u_d2 * u_d3) - ((120 : ℝ) * (d1b * d1b))| ≤ ((1979 : ℝ) / 100000) := abs_c2 h_u_d2 h_u_d3 (by norm_num)
  have hd19 : |((399 : ℝ)) - ((399 : ℝ))| ≤ (0 : ℝ) := (by simp : |(399 : ℝ) - (399 : ℝ)| ≤ 0)
  have htot := (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff hd0 hd1) hd2) hd3) hd4) hd5) hd6) hd7) hd8) hd9) hd10) hd11) hd12) hd13) hd14) hd15) hd16) hd17) hd18) hd19)
  have htri := abs_tri_diff htot
  exact htri.trans (by norm_num)

private lemma box1_hq1_1 (δ_k03 : ℝ) (δ_d0 : ℝ) (u_k01 : ℝ) (u_k02 : ℝ) (u_k03 : ℝ) (u_k23 : ℝ) (u_d0 : ℝ) (u_d2 : ℝ) (u_d3 : ℝ)
    (h_δ_k03 : |δ_k03| ≤ ((1 : ℝ) / 4096)) (h_δ_d0 : |δ_d0| ≤ ((1 : ℝ) / 8192)) (h_u_k01 : |u_k01 - ((15875251 : ℝ) / 8388608)| ≤ ((1 : ℝ) / 4096)) (h_u_k02 : |u_k02 - ((7737937 : ℝ) / 4194304)| ≤ ((1 : ℝ) / 4096)) (h_u_k03 : |u_k03 - ((7737937 : ℝ) / 4194304)| ≤ ((1 : ℝ) / 4096)) (h_u_k23 : |u_k23 - ((27661047 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_d0 : |u_d0 - ((11702751 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) (h_u_d2 : |u_d2 - ((11330409 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) (h_u_d3 : |u_d3 - ((11330409 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) :
    |(-60 : ℝ) * δ_k03 ^ 2 + (240 : ℝ) * δ_k03 * δ_d0 * u_d3 + (240 : ℝ) * δ_d0 ^ 2 * u_k01 + (-240 : ℝ) * δ_d0 ^ 2 + (480 : ℝ) * u_k01 * u_d0 ^ 2 + (-644 : ℝ) * u_k01 * u_d0 * u_d3 + (532 : ℝ) * u_k02 * u_d0 * u_d3 + (-644 : ℝ) * u_k02 * u_d2 * u_d3 + (-180 : ℝ) * u_k03 ^ 2 + (240 : ℝ) * u_k03 * u_d0 * u_d3 + (1932 : ℝ) * u_k03 * u_d3 ^ 2 + (120 : ℝ) * u_k23 * u_d2 * u_d3 + (-798 : ℝ) * u_k23 * u_d3 ^ 2 + (-480 : ℝ) * u_d0 ^ 2 + (-644 : ℝ) * u_d0 * u_d3 + (266 : ℝ) * u_d2 * u_d3 + (-360 : ℝ) * u_d3 ^ 2 + (80 : ℝ)| ≤ ((14849 : ℝ) / 5000) := by
  have hd0 : |((-60 : ℝ) * δ_k03 ^ 2) - ((-60 : ℝ) * ((0 : ℝ) ^ 2))| ≤ ((1 : ℝ) / 100000) := abs_csq (by simpa [sub_zero] using h_δ_k03 : |δ_k03 - 0| ≤ rk) (by norm_num)
  have hd1 : |((240 : ℝ) * δ_k03 * δ_d0 * u_d3) - ((240 : ℝ) * ((0 : ℝ) * (0 : ℝ) * d1b))| ≤ ((1 : ℝ) / 100000) := abs_c3 (by simpa [sub_zero] using h_δ_k03 : |δ_k03 - 0| ≤ rk) (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_d3 (by norm_num)
  have hd2 : |((240 : ℝ) * δ_d0 ^ 2 * u_k01) - ((240 : ℝ) * ((0 : ℝ) ^ 2 * k1a))| ≤ ((1 : ℝ) / 100000) := abs_c2sq (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_k01 (by norm_num)
  have hd3 : |((-240 : ℝ) * δ_d0 ^ 2) - ((-240 : ℝ) * ((0 : ℝ) ^ 2))| ≤ ((1 : ℝ) / 100000) := abs_csq (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) (by norm_num)
  have hd4 : |((480 : ℝ) * u_k01 * u_d0 ^ 2) - ((480 : ℝ) * (k1a * d1a ^ 2))| ≤ ((847 : ℝ) / 4000) := abs_cb2 h_u_k01 h_u_d0 (by norm_num)
  have hd5 : |((-644 : ℝ) * u_k01 * u_d0 * u_d3) - ((-644 : ℝ) * (k1a * d1a * d1b))| ≤ ((6959 : ℝ) / 25000) := abs_c3 h_u_k01 h_u_d0 h_u_d3 (by norm_num)
  have hd6 : |((532 : ℝ) * u_k02 * u_d0 * u_d3) - ((532 : ℝ) * (c1 * d1a * d1b))| ≤ ((22571 : ℝ) / 100000) := abs_c3 h_u_k02 h_u_d0 h_u_d3 (by norm_num)
  have hd7 : |((-644 : ℝ) * u_k02 * u_d2 * u_d3) - ((-644 : ℝ) * (c1 * d1b * d1b))| ≤ ((5353 : ℝ) / 20000) := abs_c3 h_u_k02 h_u_d2 h_u_d3 (by norm_num)
  have hd8 : |((-180 : ℝ) * u_k03 ^ 2) - ((-180 : ℝ) * (c1 ^ 2))| ≤ ((2027 : ℝ) / 12500) := abs_csq h_u_k03 (by norm_num)
  have hd9 : |((240 : ℝ) * u_k03 * u_d0 * u_d3) - ((240 : ℝ) * (c1 * d1a * d1b))| ≤ ((10183 : ℝ) / 100000) := abs_c3 h_u_k03 h_u_d0 h_u_d3 (by norm_num)
  have hd10 : |((1932 : ℝ) * u_k03 * u_d3 ^ 2) - ((1932 : ℝ) * (c1 * d1b ^ 2))| ≤ ((40147 : ℝ) / 50000) := abs_cb2 h_u_k03 h_u_d3 (by norm_num)
  have hd11 : |((120 : ℝ) * u_k23 * u_d2 * u_d3) - ((120 : ℝ) * (k1b * d1b * d1b))| ≤ ((23 : ℝ) / 500) := abs_c3 h_u_k23 h_u_d2 h_u_d3 (by norm_num)
  have hd12 : |((-798 : ℝ) * u_k23 * u_d3 ^ 2) - ((-798 : ℝ) * (k1b * d1b ^ 2))| ≤ ((3823 : ℝ) / 12500) := abs_cb2 h_u_k23 h_u_d3 (by norm_num)
  have hd13 : |((-480 : ℝ) * u_d0 ^ 2) - ((-480 : ℝ) * (d1a ^ 2))| ≤ ((327 : ℝ) / 4000) := abs_csq h_u_d0 (by norm_num)
  have hd14 : |((-644 : ℝ) * u_d0 * u_d3) - ((-644 : ℝ) * (d1a * d1b))| ≤ ((5397 : ℝ) / 50000) := abs_c2 h_u_d0 h_u_d3 (by norm_num)
  have hd15 : |((266 : ℝ) * u_d2 * u_d3) - ((266 : ℝ) * (d1b * d1b))| ≤ ((4387 : ℝ) / 100000) := abs_c2 h_u_d2 h_u_d3 (by norm_num)
  have hd16 : |((-360 : ℝ) * u_d3 ^ 2) - ((-360 : ℝ) * (d1b ^ 2))| ≤ ((5937 : ℝ) / 100000) := abs_csq h_u_d3 (by norm_num)
  have hd17 : |((80 : ℝ)) - ((80 : ℝ))| ≤ (0 : ℝ) := (by simp : |(80 : ℝ) - (80 : ℝ)| ≤ 0)
  have htot := (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff hd0 hd1) hd2) hd3) hd4) hd5) hd6) hd7) hd8) hd9) hd10) hd11) hd12) hd13) hd14) hd15) hd16) hd17)
  have htri := abs_tri_diff htot
  exact htri.trans (by norm_num)

private lemma box1_hq1_2 (u_k01 : ℝ) (u_k02 : ℝ) (u_k03 : ℝ) (u_k23 : ℝ) (u_d0 : ℝ) (u_d2 : ℝ) (u_d3 : ℝ)
    (h_u_k01 : |u_k01 - ((15875251 : ℝ) / 8388608)| ≤ ((1 : ℝ) / 4096)) (h_u_k02 : |u_k02 - ((7737937 : ℝ) / 4194304)| ≤ ((1 : ℝ) / 4096)) (h_u_k03 : |u_k03 - ((7737937 : ℝ) / 4194304)| ≤ ((1 : ℝ) / 4096)) (h_u_k23 : |u_k23 - ((27661047 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_d0 : |u_d0 - ((11702751 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) (h_u_d2 : |u_d2 - ((11330409 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) (h_u_d3 : |u_d3 - ((11330409 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) :
    |(-1932 : ℝ) * u_k01 ^ 2 * u_d0 + (1596 : ℝ) * u_k01 * u_k02 * u_d0 + (644 : ℝ) * u_k01 * u_k02 * u_d2 + (720 : ℝ) * u_k01 * u_k03 * u_d0 + (644 : ℝ) * u_k01 * u_k03 * u_d3 + (-120 : ℝ) * u_k01 * u_k23 * u_d2 + (-266 : ℝ) * u_k01 * u_k23 * u_d3 + (-266 : ℝ) * u_k01 * u_d2 + (-120 : ℝ) * u_k01 * u_d3 + (-1596 : ℝ) * u_k02 * u_d0 + (-644 : ℝ) * u_k02 * u_d2 + (-720 : ℝ) * u_k03 * u_d0 + (-644 : ℝ) * u_k03 * u_d3 + (120 : ℝ) * u_k23 * u_d2 + (266 : ℝ) * u_k23 * u_d3 + (1932 : ℝ) * u_d0 + (266 : ℝ) * u_d2 + (120 : ℝ) * u_d3| ≤ ((112781 : ℝ) / 10000) := by
  have hd0 : |((-1932 : ℝ) * u_k01 ^ 2 * u_d0) - ((-1932 : ℝ) * (k1a ^ 2 * d1a))| ≤ ((104513 : ℝ) / 50000) := abs_c2sq h_u_k01 h_u_d0 (by norm_num)
  have hd1 : |((1596 : ℝ) * u_k01 * u_k02 * u_d0) - ((1596 : ℝ) * (k1a * c1 * d1a))| ≤ ((21203 : ℝ) / 12500) := abs_c3 h_u_k01 h_u_k02 h_u_d0 (by norm_num)
  have hd2 : |((644 : ℝ) * u_k01 * u_k02 * u_d2) - ((644 : ℝ) * (k1a * c1 * d1b))| ≤ ((67141 : ℝ) / 100000) := abs_c3 h_u_k01 h_u_k02 h_u_d2 (by norm_num)
  have hd3 : |((720 : ℝ) * u_k01 * u_k03 * u_d0) - ((720 : ℝ) * (k1a * c1 * d1a))| ≤ ((76523 : ℝ) / 100000) := abs_c3 h_u_k01 h_u_k03 h_u_d0 (by norm_num)
  have hd4 : |((644 : ℝ) * u_k01 * u_k03 * u_d3) - ((644 : ℝ) * (k1a * c1 * d1b))| ≤ ((67141 : ℝ) / 100000) := abs_c3 h_u_k01 h_u_k03 h_u_d3 (by norm_num)
  have hd5 : |((-120 : ℝ) * u_k01 * u_k23 * u_d2) - ((-120 : ℝ) * (k1a * k1b * d1b))| ≤ ((11579 : ℝ) / 100000) := abs_c3 h_u_k01 h_u_k23 h_u_d2 (by norm_num)
  have hd6 : |((-266 : ℝ) * u_k01 * u_k23 * u_d3) - ((-266 : ℝ) * (k1a * k1b * d1b))| ≤ ((25667 : ℝ) / 100000) := abs_c3 h_u_k01 h_u_k23 h_u_d3 (by norm_num)
  have hd7 : |((-266 : ℝ) * u_k01 * u_d2) - ((-266 : ℝ) * (k1a * d1b))| ≤ ((2633 : ℝ) / 25000) := abs_c2 h_u_k01 h_u_d2 (by norm_num)
  have hd8 : |((-120 : ℝ) * u_k01 * u_d3) - ((-120 : ℝ) * (k1a * d1b))| ≤ ((297 : ℝ) / 6250) := abs_c2 h_u_k01 h_u_d3 (by norm_num)
  have hd9 : |((-1596 : ℝ) * u_k02 * u_d0) - ((-1596 : ℝ) * (c1 * d1a))| ≤ ((63127 : ℝ) / 100000) := abs_c2 h_u_k02 h_u_d0 (by norm_num)
  have hd10 : |((-644 : ℝ) * u_k02 * u_d2) - ((-644 : ℝ) * (c1 * d1b))| ≤ ((6281 : ℝ) / 25000) := abs_c2 h_u_k02 h_u_d2 (by norm_num)
  have hd11 : |((-720 : ℝ) * u_k03 * u_d0) - ((-720 : ℝ) * (c1 * d1a))| ≤ ((28479 : ℝ) / 100000) := abs_c2 h_u_k03 h_u_d0 (by norm_num)
  have hd12 : |((-644 : ℝ) * u_k03 * u_d3) - ((-644 : ℝ) * (c1 * d1b))| ≤ ((6281 : ℝ) / 25000) := abs_c2 h_u_k03 h_u_d3 (by norm_num)
  have hd13 : |((120 : ℝ) * u_k23 * u_d2) - ((120 : ℝ) * (k1b * d1b))| ≤ ((879 : ℝ) / 20000) := abs_c2 h_u_k23 h_u_d2 (by norm_num)
  have hd14 : |((266 : ℝ) * u_k23 * u_d3) - ((266 : ℝ) * (k1b * d1b))| ≤ ((9741 : ℝ) / 100000) := abs_c2 h_u_k23 h_u_d3 (by norm_num)
  have hd15 : |((1932 : ℝ) * u_d0) - ((1932 : ℝ) * ((11702751 : ℝ) / 16777216))| ≤ ((737 : ℝ) / 3125) := (abs_cmul_diff h_u_d0).trans (by norm_num)
  have hd16 : |((266 : ℝ) * u_d2) - ((266 : ℝ) * ((11330409 : ℝ) / 16777216))| ≤ ((203 : ℝ) / 6250) := (abs_cmul_diff h_u_d2).trans (by norm_num)
  have hd17 : |((120 : ℝ) * u_d3) - ((120 : ℝ) * ((11330409 : ℝ) / 16777216))| ≤ ((293 : ℝ) / 20000) := (abs_cmul_diff h_u_d3).trans (by norm_num)
  have htot := (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff hd0 hd1) hd2) hd3) hd4) hd5) hd6) hd7) hd8) hd9) hd10) hd11) hd12) hd13) hd14) hd15) hd16) hd17)
  have htri := abs_tri_diff htot
  exact htri.trans (by norm_num)

private lemma box1_row2 (δ_k02 : ℝ) (δ_k03 : ℝ) (δ_d0 : ℝ) (u_k01 : ℝ) (u_k02 : ℝ) (u_k03 : ℝ) (u_k23 : ℝ) (u_d0 : ℝ) (u_d2 : ℝ) (u_d3 : ℝ)
    (hdiff0 : (2 : ℝ) * δ_k02 * u_k01 * u_d0 * u_d2 + (-6 : ℝ) * δ_k02 * u_k02 * u_d2 ^ 2 + (2 : ℝ) * δ_k02 * u_k03 * u_d2 * u_d3 + (2 : ℝ) * δ_k02 * u_d0 * u_d2 + (2 : ℝ) * δ_k03 * u_k01 * u_d0 * u_d3 + (2 : ℝ) * δ_k03 * u_k02 * u_d2 * u_d3 + (-6 : ℝ) * δ_k03 * u_k03 * u_d3 ^ 2 + (2 : ℝ) * δ_k03 * u_d0 * u_d3 + (6 : ℝ) * δ_d0 * u_k01 ^ 2 * u_d0 + (-2 : ℝ) * δ_d0 * u_k01 * u_k02 * u_d2 + (-2 : ℝ) * δ_d0 * u_k01 * u_k03 * u_d3 + (2 : ℝ) * δ_d0 * u_k02 * u_d2 + (2 : ℝ) * δ_d0 * u_k03 * u_d3 + (-6 : ℝ) * δ_d0 * u_d0 = 0) (hdiff1 : ((-1 : ℝ) / 2) * δ_k02 ^ 3 + (2 : ℝ) * δ_k02 ^ 2 * δ_d0 * u_d2 + (2 : ℝ) * δ_k02 * δ_k03 * δ_d0 * u_d3 + (2 : ℝ) * δ_k02 * δ_d0 ^ 2 * u_k01 + (-2 : ℝ) * δ_k02 * δ_d0 ^ 2 + (4 : ℝ) * δ_k02 * u_k01 * u_d0 ^ 2 + ((-3 : ℝ) / 2) * δ_k02 * u_k02 ^ 2 + (2 : ℝ) * δ_k02 * u_k02 * u_d0 * u_d2 + δ_k02 * u_k23 * u_d2 * u_d3 + (-4 : ℝ) * δ_k02 * u_d0 ^ 2 + (-3 : ℝ) * δ_k02 * u_d2 ^ 2 + ((3 : ℝ) / 2) * δ_k02 + (2 : ℝ) * δ_k03 * u_k02 * u_d0 * u_d3 + (-3 : ℝ) * δ_k03 * u_k23 * u_d3 ^ 2 + δ_k03 * u_d2 * u_d3 + (6 : ℝ) * δ_d0 * u_k01 * u_k02 * u_d0 + -(δ_d0 * u_k01 * u_k23 * u_d3) + -(δ_d0 * u_k01 * u_d2) + (-6 : ℝ) * δ_d0 * u_k02 * u_d0 + δ_d0 * u_k23 * u_d3 + δ_d0 * u_d2 = 0) (hdiff2 : (2 : ℝ) * δ_k02 * δ_k03 * δ_d0 * u_d2 + (2 : ℝ) * δ_k02 * u_k03 * u_d0 * u_d2 + (-3 : ℝ) * δ_k02 * u_k23 * u_d2 ^ 2 + δ_k02 * u_d2 * u_d3 + ((-1 : ℝ) / 2) * δ_k03 ^ 3 + (2 : ℝ) * δ_k03 ^ 2 * δ_d0 * u_d3 + (2 : ℝ) * δ_k03 * δ_d0 ^ 2 * u_k01 + (-2 : ℝ) * δ_k03 * δ_d0 ^ 2 + (4 : ℝ) * δ_k03 * u_k01 * u_d0 ^ 2 + ((-3 : ℝ) / 2) * δ_k03 * u_k03 ^ 2 + (2 : ℝ) * δ_k03 * u_k03 * u_d0 * u_d3 + δ_k03 * u_k23 * u_d2 * u_d3 + (-4 : ℝ) * δ_k03 * u_d0 ^ 2 + (-3 : ℝ) * δ_k03 * u_d3 ^ 2 + ((3 : ℝ) / 2) * δ_k03 + (6 : ℝ) * δ_d0 * u_k01 * u_k03 * u_d0 + -(δ_d0 * u_k01 * u_k23 * u_d2) + -(δ_d0 * u_k01 * u_d3) + (-6 : ℝ) * δ_d0 * u_k03 * u_d0 + δ_d0 * u_k23 * u_d2 + δ_d0 * u_d3 = 0) :
    (100 : ℝ) * δ_d0 + ((((-39 : ℝ) / 2) * δ_k02 ^ 2 + (78 : ℝ) * δ_k02 * δ_d0 * u_d2 + (78 : ℝ) * δ_k03 * δ_d0 * u_d2 + (78 : ℝ) * δ_k03 * δ_d0 * u_d3 + (78 : ℝ) * δ_d0 ^ 2 * u_k01 + (-78 : ℝ) * δ_d0 ^ 2 + (156 : ℝ) * u_k01 * u_d0 ^ 2 + (-98 : ℝ) * u_k01 * u_d0 * u_d2 + ((-117 : ℝ) / 2) * u_k02 ^ 2 + (78 : ℝ) * u_k02 * u_d0 * u_d2 + (294 : ℝ) * u_k02 * u_d2 ^ 2 + (78 : ℝ) * u_k03 * u_d0 * u_d2 + (-98 : ℝ) * u_k03 * u_d2 * u_d3 + (-117 : ℝ) * u_k23 * u_d2 ^ 2 + (39 : ℝ) * u_k23 * u_d2 * u_d3 + (-156 : ℝ) * u_d0 ^ 2 + (-98 : ℝ) * u_d0 * u_d2 + (-117 : ℝ) * u_d2 ^ 2 + (39 : ℝ) * u_d2 * u_d3 + ((117 : ℝ) / 2)) * δ_k02 + (((-39 : ℝ) / 2) * δ_k03 ^ 2 + (78 : ℝ) * δ_k03 * δ_d0 * u_d3 + (78 : ℝ) * δ_d0 ^ 2 * u_k01 + (-78 : ℝ) * δ_d0 ^ 2 + (156 : ℝ) * u_k01 * u_d0 ^ 2 + (-98 : ℝ) * u_k01 * u_d0 * u_d3 + (78 : ℝ) * u_k02 * u_d0 * u_d3 + (-98 : ℝ) * u_k02 * u_d2 * u_d3 + ((-117 : ℝ) / 2) * u_k03 ^ 2 + (78 : ℝ) * u_k03 * u_d0 * u_d3 + (294 : ℝ) * u_k03 * u_d3 ^ 2 + (39 : ℝ) * u_k23 * u_d2 * u_d3 + (-117 : ℝ) * u_k23 * u_d3 ^ 2 + (-156 : ℝ) * u_d0 ^ 2 + (-98 : ℝ) * u_d0 * u_d3 + (39 : ℝ) * u_d2 * u_d3 + (-117 : ℝ) * u_d3 ^ 2 + ((117 : ℝ) / 2)) * δ_k03 + ((-294 : ℝ) * u_k01 ^ 2 * u_d0 + (234 : ℝ) * u_k01 * u_k02 * u_d0 + (98 : ℝ) * u_k01 * u_k02 * u_d2 + (234 : ℝ) * u_k01 * u_k03 * u_d0 + (98 : ℝ) * u_k01 * u_k03 * u_d3 + (-39 : ℝ) * u_k01 * u_k23 * u_d2 + (-39 : ℝ) * u_k01 * u_k23 * u_d3 + (-39 : ℝ) * u_k01 * u_d2 + (-39 : ℝ) * u_k01 * u_d3 + (-234 : ℝ) * u_k02 * u_d0 + (-98 : ℝ) * u_k02 * u_d2 + (-234 : ℝ) * u_k03 * u_d0 + (-98 : ℝ) * u_k03 * u_d3 + (39 : ℝ) * u_k23 * u_d2 + (39 : ℝ) * u_k23 * u_d3 + (294 : ℝ) * u_d0 + (39 : ℝ) * u_d2 + (39 : ℝ) * u_d3 + (-100 : ℝ)) * δ_d0) = 0 := by
  linear_combination (-49 : ℝ) * hdiff0 + (39 : ℝ) * hdiff1 + (39 : ℝ) * hdiff2

private lemma box1_hq2_0 (δ_k02 : ℝ) (δ_k03 : ℝ) (δ_d0 : ℝ) (u_k01 : ℝ) (u_k02 : ℝ) (u_k03 : ℝ) (u_k23 : ℝ) (u_d0 : ℝ) (u_d2 : ℝ) (u_d3 : ℝ)
    (h_δ_k02 : |δ_k02| ≤ ((1 : ℝ) / 4096)) (h_δ_k03 : |δ_k03| ≤ ((1 : ℝ) / 4096)) (h_δ_d0 : |δ_d0| ≤ ((1 : ℝ) / 8192)) (h_u_k01 : |u_k01 - ((15875251 : ℝ) / 8388608)| ≤ ((1 : ℝ) / 4096)) (h_u_k02 : |u_k02 - ((7737937 : ℝ) / 4194304)| ≤ ((1 : ℝ) / 4096)) (h_u_k03 : |u_k03 - ((7737937 : ℝ) / 4194304)| ≤ ((1 : ℝ) / 4096)) (h_u_k23 : |u_k23 - ((27661047 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_d0 : |u_d0 - ((11702751 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) (h_u_d2 : |u_d2 - ((11330409 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) (h_u_d3 : |u_d3 - ((11330409 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) :
    |((-39 : ℝ) / 2) * δ_k02 ^ 2 + (78 : ℝ) * δ_k02 * δ_d0 * u_d2 + (78 : ℝ) * δ_k03 * δ_d0 * u_d2 + (78 : ℝ) * δ_k03 * δ_d0 * u_d3 + (78 : ℝ) * δ_d0 ^ 2 * u_k01 + (-78 : ℝ) * δ_d0 ^ 2 + (156 : ℝ) * u_k01 * u_d0 ^ 2 + (-98 : ℝ) * u_k01 * u_d0 * u_d2 + ((-117 : ℝ) / 2) * u_k02 ^ 2 + (78 : ℝ) * u_k02 * u_d0 * u_d2 + (294 : ℝ) * u_k02 * u_d2 ^ 2 + (78 : ℝ) * u_k03 * u_d0 * u_d2 + (-98 : ℝ) * u_k03 * u_d2 * u_d3 + (-117 : ℝ) * u_k23 * u_d2 ^ 2 + (39 : ℝ) * u_k23 * u_d2 * u_d3 + (-156 : ℝ) * u_d0 ^ 2 + (-98 : ℝ) * u_d0 * u_d2 + (-117 : ℝ) * u_d2 ^ 2 + (39 : ℝ) * u_d2 * u_d3 + ((117 : ℝ) / 2)| ≤ ((6527 : ℝ) / 10000) := by
  have hd0 : |(((-39 : ℝ) / 2) * δ_k02 ^ 2) - (((-39 : ℝ) / 2) * ((0 : ℝ) ^ 2))| ≤ ((1 : ℝ) / 100000) := abs_csq (by simpa [sub_zero] using h_δ_k02 : |δ_k02 - 0| ≤ rk) (by norm_num)
  have hd1 : |((78 : ℝ) * δ_k02 * δ_d0 * u_d2) - ((78 : ℝ) * ((0 : ℝ) * (0 : ℝ) * d1b))| ≤ ((1 : ℝ) / 100000) := abs_c3 (by simpa [sub_zero] using h_δ_k02 : |δ_k02 - 0| ≤ rk) (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_d2 (by norm_num)
  have hd2 : |((78 : ℝ) * δ_k03 * δ_d0 * u_d2) - ((78 : ℝ) * ((0 : ℝ) * (0 : ℝ) * d1b))| ≤ ((1 : ℝ) / 100000) := abs_c3 (by simpa [sub_zero] using h_δ_k03 : |δ_k03 - 0| ≤ rk) (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_d2 (by norm_num)
  have hd3 : |((78 : ℝ) * δ_k03 * δ_d0 * u_d3) - ((78 : ℝ) * ((0 : ℝ) * (0 : ℝ) * d1b))| ≤ ((1 : ℝ) / 100000) := abs_c3 (by simpa [sub_zero] using h_δ_k03 : |δ_k03 - 0| ≤ rk) (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_d3 (by norm_num)
  have hd4 : |((78 : ℝ) * δ_d0 ^ 2 * u_k01) - ((78 : ℝ) * ((0 : ℝ) ^ 2 * k1a))| ≤ ((1 : ℝ) / 100000) := abs_c2sq (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_k01 (by norm_num)
  have hd5 : |((-78 : ℝ) * δ_d0 ^ 2) - ((-78 : ℝ) * ((0 : ℝ) ^ 2))| ≤ ((1 : ℝ) / 100000) := abs_csq (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) (by norm_num)
  have hd6 : |((156 : ℝ) * u_k01 * u_d0 ^ 2) - ((156 : ℝ) * (k1a * d1a ^ 2))| ≤ ((3441 : ℝ) / 50000) := abs_cb2 h_u_k01 h_u_d0 (by norm_num)
  have hd7 : |((-98 : ℝ) * u_k01 * u_d0 * u_d2) - ((-98 : ℝ) * (k1a * d1a * d1b))| ≤ ((1059 : ℝ) / 25000) := abs_c3 h_u_k01 h_u_d0 h_u_d2 (by norm_num)
  have hd8 : |(((-117 : ℝ) / 2) * u_k02 ^ 2) - (((-117 : ℝ) / 2) * (c1 ^ 2))| ≤ ((5271 : ℝ) / 100000) := abs_csq h_u_k02 (by norm_num)
  have hd9 : |((78 : ℝ) * u_k02 * u_d0 * u_d2) - ((78 : ℝ) * (c1 * d1a * d1b))| ≤ ((331 : ℝ) / 10000) := abs_c3 h_u_k02 h_u_d0 h_u_d2 (by norm_num)
  have hd10 : |((294 : ℝ) * u_k02 * u_d2 ^ 2) - ((294 : ℝ) * (c1 * d1b ^ 2))| ≤ ((12219 : ℝ) / 100000) := abs_cb2 h_u_k02 h_u_d2 (by norm_num)
  have hd11 : |((78 : ℝ) * u_k03 * u_d0 * u_d2) - ((78 : ℝ) * (c1 * d1a * d1b))| ≤ ((331 : ℝ) / 10000) := abs_c3 h_u_k03 h_u_d0 h_u_d2 (by norm_num)
  have hd12 : |((-98 : ℝ) * u_k03 * u_d2 * u_d3) - ((-98 : ℝ) * (c1 * d1b * d1b))| ≤ ((4073 : ℝ) / 100000) := abs_c3 h_u_k03 h_u_d2 h_u_d3 (by norm_num)
  have hd13 : |((-117 : ℝ) * u_k23 * u_d2 ^ 2) - ((-117 : ℝ) * (k1b * d1b ^ 2))| ≤ ((897 : ℝ) / 20000) := abs_cb2 h_u_k23 h_u_d2 (by norm_num)
  have hd14 : |((39 : ℝ) * u_k23 * u_d2 * u_d3) - ((39 : ℝ) * (k1b * d1b * d1b))| ≤ ((299 : ℝ) / 20000) := abs_c3 h_u_k23 h_u_d2 h_u_d3 (by norm_num)
  have hd15 : |((-156 : ℝ) * u_d0 ^ 2) - ((-156 : ℝ) * (d1a ^ 2))| ≤ ((2657 : ℝ) / 100000) := abs_csq h_u_d0 (by norm_num)
  have hd16 : |((-98 : ℝ) * u_d0 * u_d2) - ((-98 : ℝ) * (d1a * d1b))| ≤ ((1643 : ℝ) / 100000) := abs_c2 h_u_d0 h_u_d2 (by norm_num)
  have hd17 : |((-117 : ℝ) * u_d2 ^ 2) - ((-117 : ℝ) * (d1b ^ 2))| ≤ ((193 : ℝ) / 10000) := abs_csq h_u_d2 (by norm_num)
  have hd18 : |((39 : ℝ) * u_d2 * u_d3) - ((39 : ℝ) * (d1b * d1b))| ≤ ((161 : ℝ) / 25000) := abs_c2 h_u_d2 h_u_d3 (by norm_num)
  have hd19 : |(((117 : ℝ) / 2)) - (((117 : ℝ) / 2))| ≤ (0 : ℝ) := (by simp : |((117 : ℝ) / 2) - ((117 : ℝ) / 2)| ≤ 0)
  have htot := (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff hd0 hd1) hd2) hd3) hd4) hd5) hd6) hd7) hd8) hd9) hd10) hd11) hd12) hd13) hd14) hd15) hd16) hd17) hd18) hd19)
  have htri := abs_tri_diff htot
  exact htri.trans (by norm_num)

private lemma box1_hq2_1 (δ_k03 : ℝ) (δ_d0 : ℝ) (u_k01 : ℝ) (u_k02 : ℝ) (u_k03 : ℝ) (u_k23 : ℝ) (u_d0 : ℝ) (u_d2 : ℝ) (u_d3 : ℝ)
    (h_δ_k03 : |δ_k03| ≤ ((1 : ℝ) / 4096)) (h_δ_d0 : |δ_d0| ≤ ((1 : ℝ) / 8192)) (h_u_k01 : |u_k01 - ((15875251 : ℝ) / 8388608)| ≤ ((1 : ℝ) / 4096)) (h_u_k02 : |u_k02 - ((7737937 : ℝ) / 4194304)| ≤ ((1 : ℝ) / 4096)) (h_u_k03 : |u_k03 - ((7737937 : ℝ) / 4194304)| ≤ ((1 : ℝ) / 4096)) (h_u_k23 : |u_k23 - ((27661047 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_d0 : |u_d0 - ((11702751 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) (h_u_d2 : |u_d2 - ((11330409 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) (h_u_d3 : |u_d3 - ((11330409 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) :
    |((-39 : ℝ) / 2) * δ_k03 ^ 2 + (78 : ℝ) * δ_k03 * δ_d0 * u_d3 + (78 : ℝ) * δ_d0 ^ 2 * u_k01 + (-78 : ℝ) * δ_d0 ^ 2 + (156 : ℝ) * u_k01 * u_d0 ^ 2 + (-98 : ℝ) * u_k01 * u_d0 * u_d3 + (78 : ℝ) * u_k02 * u_d0 * u_d3 + (-98 : ℝ) * u_k02 * u_d2 * u_d3 + ((-117 : ℝ) / 2) * u_k03 ^ 2 + (78 : ℝ) * u_k03 * u_d0 * u_d3 + (294 : ℝ) * u_k03 * u_d3 ^ 2 + (39 : ℝ) * u_k23 * u_d2 * u_d3 + (-117 : ℝ) * u_k23 * u_d3 ^ 2 + (-156 : ℝ) * u_d0 ^ 2 + (-98 : ℝ) * u_d0 * u_d3 + (39 : ℝ) * u_d2 * u_d3 + (-117 : ℝ) * u_d3 ^ 2 + ((117 : ℝ) / 2)| ≤ ((3263 : ℝ) / 5000) := by
  have hd0 : |(((-39 : ℝ) / 2) * δ_k03 ^ 2) - (((-39 : ℝ) / 2) * ((0 : ℝ) ^ 2))| ≤ ((1 : ℝ) / 100000) := abs_csq (by simpa [sub_zero] using h_δ_k03 : |δ_k03 - 0| ≤ rk) (by norm_num)
  have hd1 : |((78 : ℝ) * δ_k03 * δ_d0 * u_d3) - ((78 : ℝ) * ((0 : ℝ) * (0 : ℝ) * d1b))| ≤ ((1 : ℝ) / 100000) := abs_c3 (by simpa [sub_zero] using h_δ_k03 : |δ_k03 - 0| ≤ rk) (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_d3 (by norm_num)
  have hd2 : |((78 : ℝ) * δ_d0 ^ 2 * u_k01) - ((78 : ℝ) * ((0 : ℝ) ^ 2 * k1a))| ≤ ((1 : ℝ) / 100000) := abs_c2sq (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_k01 (by norm_num)
  have hd3 : |((-78 : ℝ) * δ_d0 ^ 2) - ((-78 : ℝ) * ((0 : ℝ) ^ 2))| ≤ ((1 : ℝ) / 100000) := abs_csq (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) (by norm_num)
  have hd4 : |((156 : ℝ) * u_k01 * u_d0 ^ 2) - ((156 : ℝ) * (k1a * d1a ^ 2))| ≤ ((3441 : ℝ) / 50000) := abs_cb2 h_u_k01 h_u_d0 (by norm_num)
  have hd5 : |((-98 : ℝ) * u_k01 * u_d0 * u_d3) - ((-98 : ℝ) * (k1a * d1a * d1b))| ≤ ((1059 : ℝ) / 25000) := abs_c3 h_u_k01 h_u_d0 h_u_d3 (by norm_num)
  have hd6 : |((78 : ℝ) * u_k02 * u_d0 * u_d3) - ((78 : ℝ) * (c1 * d1a * d1b))| ≤ ((331 : ℝ) / 10000) := abs_c3 h_u_k02 h_u_d0 h_u_d3 (by norm_num)
  have hd7 : |((-98 : ℝ) * u_k02 * u_d2 * u_d3) - ((-98 : ℝ) * (c1 * d1b * d1b))| ≤ ((4073 : ℝ) / 100000) := abs_c3 h_u_k02 h_u_d2 h_u_d3 (by norm_num)
  have hd8 : |(((-117 : ℝ) / 2) * u_k03 ^ 2) - (((-117 : ℝ) / 2) * (c1 ^ 2))| ≤ ((5271 : ℝ) / 100000) := abs_csq h_u_k03 (by norm_num)
  have hd9 : |((78 : ℝ) * u_k03 * u_d0 * u_d3) - ((78 : ℝ) * (c1 * d1a * d1b))| ≤ ((331 : ℝ) / 10000) := abs_c3 h_u_k03 h_u_d0 h_u_d3 (by norm_num)
  have hd10 : |((294 : ℝ) * u_k03 * u_d3 ^ 2) - ((294 : ℝ) * (c1 * d1b ^ 2))| ≤ ((12219 : ℝ) / 100000) := abs_cb2 h_u_k03 h_u_d3 (by norm_num)
  have hd11 : |((39 : ℝ) * u_k23 * u_d2 * u_d3) - ((39 : ℝ) * (k1b * d1b * d1b))| ≤ ((299 : ℝ) / 20000) := abs_c3 h_u_k23 h_u_d2 h_u_d3 (by norm_num)
  have hd12 : |((-117 : ℝ) * u_k23 * u_d3 ^ 2) - ((-117 : ℝ) * (k1b * d1b ^ 2))| ≤ ((897 : ℝ) / 20000) := abs_cb2 h_u_k23 h_u_d3 (by norm_num)
  have hd13 : |((-156 : ℝ) * u_d0 ^ 2) - ((-156 : ℝ) * (d1a ^ 2))| ≤ ((2657 : ℝ) / 100000) := abs_csq h_u_d0 (by norm_num)
  have hd14 : |((-98 : ℝ) * u_d0 * u_d3) - ((-98 : ℝ) * (d1a * d1b))| ≤ ((1643 : ℝ) / 100000) := abs_c2 h_u_d0 h_u_d3 (by norm_num)
  have hd15 : |((39 : ℝ) * u_d2 * u_d3) - ((39 : ℝ) * (d1b * d1b))| ≤ ((161 : ℝ) / 25000) := abs_c2 h_u_d2 h_u_d3 (by norm_num)
  have hd16 : |((-117 : ℝ) * u_d3 ^ 2) - ((-117 : ℝ) * (d1b ^ 2))| ≤ ((193 : ℝ) / 10000) := abs_csq h_u_d3 (by norm_num)
  have hd17 : |(((117 : ℝ) / 2)) - (((117 : ℝ) / 2))| ≤ (0 : ℝ) := (by simp : |((117 : ℝ) / 2) - ((117 : ℝ) / 2)| ≤ 0)
  have htot := (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff hd0 hd1) hd2) hd3) hd4) hd5) hd6) hd7) hd8) hd9) hd10) hd11) hd12) hd13) hd14) hd15) hd16) hd17)
  have htri := abs_tri_diff htot
  exact htri.trans (by norm_num)

private lemma box1_hq2_2 (u_k01 : ℝ) (u_k02 : ℝ) (u_k03 : ℝ) (u_k23 : ℝ) (u_d0 : ℝ) (u_d2 : ℝ) (u_d3 : ℝ)
    (h_u_k01 : |u_k01 - ((15875251 : ℝ) / 8388608)| ≤ ((1 : ℝ) / 4096)) (h_u_k02 : |u_k02 - ((7737937 : ℝ) / 4194304)| ≤ ((1 : ℝ) / 4096)) (h_u_k03 : |u_k03 - ((7737937 : ℝ) / 4194304)| ≤ ((1 : ℝ) / 4096)) (h_u_k23 : |u_k23 - ((27661047 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_d0 : |u_d0 - ((11702751 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) (h_u_d2 : |u_d2 - ((11330409 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) (h_u_d3 : |u_d3 - ((11330409 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) :
    |(-294 : ℝ) * u_k01 ^ 2 * u_d0 + (234 : ℝ) * u_k01 * u_k02 * u_d0 + (98 : ℝ) * u_k01 * u_k02 * u_d2 + (234 : ℝ) * u_k01 * u_k03 * u_d0 + (98 : ℝ) * u_k01 * u_k03 * u_d3 + (-39 : ℝ) * u_k01 * u_k23 * u_d2 + (-39 : ℝ) * u_k01 * u_k23 * u_d3 + (-39 : ℝ) * u_k01 * u_d2 + (-39 : ℝ) * u_k01 * u_d3 + (-234 : ℝ) * u_k02 * u_d0 + (-98 : ℝ) * u_k02 * u_d2 + (-234 : ℝ) * u_k03 * u_d0 + (-98 : ℝ) * u_k03 * u_d3 + (39 : ℝ) * u_k23 * u_d2 + (39 : ℝ) * u_k23 * u_d3 + (294 : ℝ) * u_d0 + (39 : ℝ) * u_d2 + (39 : ℝ) * u_d3 + (-100 : ℝ)| ≤ ((149 : ℝ) / 50) := by
  have hd0 : |((-294 : ℝ) * u_k01 ^ 2 * u_d0) - ((-294 : ℝ) * (k1a ^ 2 * d1a))| ≤ ((31809 : ℝ) / 100000) := abs_c2sq h_u_k01 h_u_d0 (by norm_num)
  have hd1 : |((234 : ℝ) * u_k01 * u_k02 * u_d0) - ((234 : ℝ) * (k1a * c1 * d1a))| ≤ ((2487 : ℝ) / 10000) := abs_c3 h_u_k01 h_u_k02 h_u_d0 (by norm_num)
  have hd2 : |((98 : ℝ) * u_k01 * u_k02 * u_d2) - ((98 : ℝ) * (k1a * c1 * d1b))| ≤ ((5109 : ℝ) / 50000) := abs_c3 h_u_k01 h_u_k02 h_u_d2 (by norm_num)
  have hd3 : |((234 : ℝ) * u_k01 * u_k03 * u_d0) - ((234 : ℝ) * (k1a * c1 * d1a))| ≤ ((2487 : ℝ) / 10000) := abs_c3 h_u_k01 h_u_k03 h_u_d0 (by norm_num)
  have hd4 : |((98 : ℝ) * u_k01 * u_k03 * u_d3) - ((98 : ℝ) * (k1a * c1 * d1b))| ≤ ((5109 : ℝ) / 50000) := abs_c3 h_u_k01 h_u_k03 h_u_d3 (by norm_num)
  have hd5 : |((-39 : ℝ) * u_k01 * u_k23 * u_d2) - ((-39 : ℝ) * (k1a * k1b * d1b))| ≤ ((941 : ℝ) / 25000) := abs_c3 h_u_k01 h_u_k23 h_u_d2 (by norm_num)
  have hd6 : |((-39 : ℝ) * u_k01 * u_k23 * u_d3) - ((-39 : ℝ) * (k1a * k1b * d1b))| ≤ ((941 : ℝ) / 25000) := abs_c3 h_u_k01 h_u_k23 h_u_d3 (by norm_num)
  have hd7 : |((-39 : ℝ) * u_k01 * u_d2) - ((-39 : ℝ) * (k1a * d1b))| ≤ ((309 : ℝ) / 20000) := abs_c2 h_u_k01 h_u_d2 (by norm_num)
  have hd8 : |((-39 : ℝ) * u_k01 * u_d3) - ((-39 : ℝ) * (k1a * d1b))| ≤ ((309 : ℝ) / 20000) := abs_c2 h_u_k01 h_u_d3 (by norm_num)
  have hd9 : |((-234 : ℝ) * u_k02 * u_d0) - ((-234 : ℝ) * (c1 * d1a))| ≤ ((1157 : ℝ) / 12500) := abs_c2 h_u_k02 h_u_d0 (by norm_num)
  have hd10 : |((-98 : ℝ) * u_k02 * u_d2) - ((-98 : ℝ) * (c1 * d1b))| ≤ ((239 : ℝ) / 6250) := abs_c2 h_u_k02 h_u_d2 (by norm_num)
  have hd11 : |((-234 : ℝ) * u_k03 * u_d0) - ((-234 : ℝ) * (c1 * d1a))| ≤ ((1157 : ℝ) / 12500) := abs_c2 h_u_k03 h_u_d0 (by norm_num)
  have hd12 : |((-98 : ℝ) * u_k03 * u_d3) - ((-98 : ℝ) * (c1 * d1b))| ≤ ((239 : ℝ) / 6250) := abs_c2 h_u_k03 h_u_d3 (by norm_num)
  have hd13 : |((39 : ℝ) * u_k23 * u_d2) - ((39 : ℝ) * (k1b * d1b))| ≤ ((1429 : ℝ) / 100000) := abs_c2 h_u_k23 h_u_d2 (by norm_num)
  have hd14 : |((39 : ℝ) * u_k23 * u_d3) - ((39 : ℝ) * (k1b * d1b))| ≤ ((1429 : ℝ) / 100000) := abs_c2 h_u_k23 h_u_d3 (by norm_num)
  have hd15 : |((294 : ℝ) * u_d0) - ((294 : ℝ) * ((11702751 : ℝ) / 16777216))| ≤ ((3589 : ℝ) / 100000) := (abs_cmul_diff h_u_d0).trans (by norm_num)
  have hd16 : |((39 : ℝ) * u_d2) - ((39 : ℝ) * ((11330409 : ℝ) / 16777216))| ≤ ((477 : ℝ) / 100000) := (abs_cmul_diff h_u_d2).trans (by norm_num)
  have hd17 : |((39 : ℝ) * u_d3) - ((39 : ℝ) * ((11330409 : ℝ) / 16777216))| ≤ ((477 : ℝ) / 100000) := (abs_cmul_diff h_u_d3).trans (by norm_num)
  have hd18 : |((-100 : ℝ)) - ((-100 : ℝ))| ≤ (0 : ℝ) := (by simp : |(-100 : ℝ) - (-100 : ℝ)| ≤ 0)
  have htot := (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff hd0 hd1) hd2) hd3) hd4) hd5) hd6) hd7) hd8) hd9) hd10) hd11) hd12) hd13) hd14) hd15) hd16) hd17) hd18)
  have htri := abs_tri_diff htot
  exact htri.trans (by norm_num)

private lemma box1_sym (K : FaceMatrix) (hs : Kᵀ = K) (hd : ∀ i, K i i = 1)
    (d : Fin 4 → ℝ)
    (hreg : normalGram K = K * ((4 : ℝ) • diagonal (fun i => d i ^ 2) - vecMulVec d d) * K)
    (hk_k01 : |K 0 1 - ((15875251 : ℝ) / 8388608)| ≤ ((1 : ℝ) / 4096))
    (hk_k02 : |K 0 2 - ((7737937 : ℝ) / 4194304)| ≤ ((1 : ℝ) / 4096))
    (hk_k03 : |K 0 3 - ((7737937 : ℝ) / 4194304)| ≤ ((1 : ℝ) / 4096))
    (hk_k12 : |K 1 2 - ((7737937 : ℝ) / 4194304)| ≤ ((1 : ℝ) / 4096))
    (hk_k13 : |K 1 3 - ((7737937 : ℝ) / 4194304)| ≤ ((1 : ℝ) / 4096))
    (hk_k23 : |K 2 3 - ((27661047 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096))
    (hd_d0 : |d 0 - ((11702751 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192))
    (hd_d1 : |d 1 - ((11702751 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192))
    (hd_d2 : |d 2 - ((11330409 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192))
    (hd_d3 : |d 3 - ((11330409 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192))
    : ∀ i j, K ((Equiv.swap (0 : Fin 4) 1) i) ((Equiv.swap (0 : Fin 4) 1) j) = K i j := by
  have hsym : ∀ i j : Fin 4, K j i = K i j := fun i j => by
    have h := congrArg (fun M : FaceMatrix => M i j) hs
    simpa only [Matrix.transpose_apply] using h
  let u_k01 : ℝ := K 0 1
  let u_k02 : ℝ := (K 0 2 + K 1 2) / 2
  let u_k03 : ℝ := (K 0 3 + K 1 3) / 2
  let u_k23 : ℝ := K 2 3
  let u_d0 : ℝ := (d 0 + d 1) / 2
  let u_d2 : ℝ := d 2
  let u_d3 : ℝ := d 3
  let δ_k02 : ℝ := (K 0 2 - K 1 2) / 2
  let δ_k03 : ℝ := (K 0 3 - K 1 3) / 2
  let δ_d0 : ℝ := (d 0 - d 1) / 2
  have h_u_k01 : |u_k01 - ((15875251 : ℝ) / 8388608)| ≤ ((1 : ℝ) / 4096) := hk_k01
  have h_u_k02 : |u_k02 - ((7737937 : ℝ) / 4194304)| ≤ ((1 : ℝ) / 4096) := abs_midpoint_le hk_k02 hk_k12
  have h_u_k03 : |u_k03 - ((7737937 : ℝ) / 4194304)| ≤ ((1 : ℝ) / 4096) := abs_midpoint_le hk_k03 hk_k13
  have h_u_k23 : |u_k23 - ((27661047 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096) := hk_k23
  have h_u_d0 : |u_d0 - ((11702751 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192) := abs_midpoint_le hd_d0 hd_d1
  have h_u_d2 : |u_d2 - ((11330409 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192) := hd_d2
  have h_u_d3 : |u_d3 - ((11330409 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192) := hd_d3
  have h_δ_k02 : |δ_k02| ≤ ((1 : ℝ) / 4096) := abs_halfdiff_le hk_k02 hk_k12
  have h_δ_k03 : |δ_k03| ≤ ((1 : ℝ) / 4096) := abs_halfdiff_le hk_k03 hk_k13
  have h_δ_d0 : |δ_d0| ≤ ((1 : ℝ) / 8192) := abs_halfdiff_le hd_d0 hd_d1
  have he_k01 : K 0 1 = u_k01 := rfl
  have he_k23 : K 2 3 = u_k23 := rfl
  have he_d2 : d 2 = u_d2 := rfl
  have he_d3 : d 3 = u_d3 := rfl
  have he_k02 : K 0 2 = u_k02 + δ_k02 := by dsimp [u_k02, δ_k02]; ring
  have he_k12 : K 1 2 = u_k02 - δ_k02 := by dsimp [u_k02, δ_k02]; ring
  have he_k03 : K 0 3 = u_k03 + δ_k03 := by dsimp [u_k03, δ_k03]; ring
  have he_k13 : K 1 3 = u_k03 - δ_k03 := by dsimp [u_k03, δ_k03]; ring
  have he_d0 : d 0 = u_d0 + δ_d0 := by dsimp [u_d0, δ_d0]; ring
  have he_d1 : d 1 = u_d0 - δ_d0 := by dsimp [u_d0, δ_d0]; ring
  have hf0a := reg_entry K d hreg 0 0
  have hf0b := reg_entry K d hreg 1 1
  simp only [Fin.sum_univ_four, hd] at hf0a hf0b
  try rw [hsym 0 1] at hf0a
  try rw [hsym 0 1] at hf0b
  try rw [hsym 0 2] at hf0a
  try rw [hsym 0 2] at hf0b
  try rw [hsym 0 3] at hf0a
  try rw [hsym 0 3] at hf0b
  try rw [hsym 1 2] at hf0a
  try rw [hsym 1 2] at hf0b
  try rw [hsym 1 3] at hf0a
  try rw [hsym 1 3] at hf0b
  try rw [hsym 2 3] at hf0a
  try rw [hsym 2 3] at hf0b
  try rw [he_k01] at hf0a
  try rw [he_k01] at hf0b
  try rw [he_k23] at hf0a
  try rw [he_k23] at hf0b
  try rw [he_d2] at hf0a
  try rw [he_d2] at hf0b
  try rw [he_d3] at hf0a
  try rw [he_d3] at hf0b
  try rw [he_k02] at hf0a
  try rw [he_k02] at hf0b
  try rw [he_k12] at hf0a
  try rw [he_k12] at hf0b
  try rw [he_k03] at hf0a
  try rw [he_k03] at hf0b
  try rw [he_k13] at hf0a
  try rw [he_k13] at hf0b
  try rw [he_d0] at hf0a
  try rw [he_d0] at hf0b
  try rw [he_d1] at hf0a
  try rw [he_d1] at hf0b
  have hdiff0 : (2 : ℝ) * δ_k02 * u_k01 * u_d0 * u_d2 + (-6 : ℝ) * δ_k02 * u_k02 * u_d2 ^ 2 + (2 : ℝ) * δ_k02 * u_k03 * u_d2 * u_d3 + (2 : ℝ) * δ_k02 * u_d0 * u_d2 + (2 : ℝ) * δ_k03 * u_k01 * u_d0 * u_d3 + (2 : ℝ) * δ_k03 * u_k02 * u_d2 * u_d3 + (-6 : ℝ) * δ_k03 * u_k03 * u_d3 ^ 2 + (2 : ℝ) * δ_k03 * u_d0 * u_d3 + (6 : ℝ) * δ_d0 * u_k01 ^ 2 * u_d0 + (-2 : ℝ) * δ_d0 * u_k01 * u_k02 * u_d2 + (-2 : ℝ) * δ_d0 * u_k01 * u_k03 * u_d3 + (2 : ℝ) * δ_d0 * u_k02 * u_d2 + (2 : ℝ) * δ_d0 * u_k03 * u_d3 + (-6 : ℝ) * δ_d0 * u_d0 = 0 := by linear_combination (hf0a - hf0b) / 2
  have hf1a := reg_entry K d hreg 0 2
  have hf1b := reg_entry K d hreg 1 2
  simp only [Fin.sum_univ_four, hd] at hf1a hf1b
  try rw [hsym 0 1] at hf1a
  try rw [hsym 0 1] at hf1b
  try rw [hsym 0 2] at hf1a
  try rw [hsym 0 2] at hf1b
  try rw [hsym 0 3] at hf1a
  try rw [hsym 0 3] at hf1b
  try rw [hsym 1 2] at hf1a
  try rw [hsym 1 2] at hf1b
  try rw [hsym 1 3] at hf1a
  try rw [hsym 1 3] at hf1b
  try rw [hsym 2 3] at hf1a
  try rw [hsym 2 3] at hf1b
  try rw [he_k01] at hf1a
  try rw [he_k01] at hf1b
  try rw [he_k23] at hf1a
  try rw [he_k23] at hf1b
  try rw [he_d2] at hf1a
  try rw [he_d2] at hf1b
  try rw [he_d3] at hf1a
  try rw [he_d3] at hf1b
  try rw [he_k02] at hf1a
  try rw [he_k02] at hf1b
  try rw [he_k12] at hf1a
  try rw [he_k12] at hf1b
  try rw [he_k03] at hf1a
  try rw [he_k03] at hf1b
  try rw [he_k13] at hf1a
  try rw [he_k13] at hf1b
  try rw [he_d0] at hf1a
  try rw [he_d0] at hf1b
  try rw [he_d1] at hf1a
  try rw [he_d1] at hf1b
  have hdiff1 : ((-1 : ℝ) / 2) * δ_k02 ^ 3 + (2 : ℝ) * δ_k02 ^ 2 * δ_d0 * u_d2 + (2 : ℝ) * δ_k02 * δ_k03 * δ_d0 * u_d3 + (2 : ℝ) * δ_k02 * δ_d0 ^ 2 * u_k01 + (-2 : ℝ) * δ_k02 * δ_d0 ^ 2 + (4 : ℝ) * δ_k02 * u_k01 * u_d0 ^ 2 + ((-3 : ℝ) / 2) * δ_k02 * u_k02 ^ 2 + (2 : ℝ) * δ_k02 * u_k02 * u_d0 * u_d2 + δ_k02 * u_k23 * u_d2 * u_d3 + (-4 : ℝ) * δ_k02 * u_d0 ^ 2 + (-3 : ℝ) * δ_k02 * u_d2 ^ 2 + ((3 : ℝ) / 2) * δ_k02 + (2 : ℝ) * δ_k03 * u_k02 * u_d0 * u_d3 + (-3 : ℝ) * δ_k03 * u_k23 * u_d3 ^ 2 + δ_k03 * u_d2 * u_d3 + (6 : ℝ) * δ_d0 * u_k01 * u_k02 * u_d0 + -(δ_d0 * u_k01 * u_k23 * u_d3) + -(δ_d0 * u_k01 * u_d2) + (-6 : ℝ) * δ_d0 * u_k02 * u_d0 + δ_d0 * u_k23 * u_d3 + δ_d0 * u_d2 = 0 := by linear_combination (hf1a - hf1b) / 2
  have hf2a := reg_entry K d hreg 0 3
  have hf2b := reg_entry K d hreg 1 3
  simp only [Fin.sum_univ_four, hd] at hf2a hf2b
  try rw [hsym 0 1] at hf2a
  try rw [hsym 0 1] at hf2b
  try rw [hsym 0 2] at hf2a
  try rw [hsym 0 2] at hf2b
  try rw [hsym 0 3] at hf2a
  try rw [hsym 0 3] at hf2b
  try rw [hsym 1 2] at hf2a
  try rw [hsym 1 2] at hf2b
  try rw [hsym 1 3] at hf2a
  try rw [hsym 1 3] at hf2b
  try rw [hsym 2 3] at hf2a
  try rw [hsym 2 3] at hf2b
  try rw [he_k01] at hf2a
  try rw [he_k01] at hf2b
  try rw [he_k23] at hf2a
  try rw [he_k23] at hf2b
  try rw [he_d2] at hf2a
  try rw [he_d2] at hf2b
  try rw [he_d3] at hf2a
  try rw [he_d3] at hf2b
  try rw [he_k02] at hf2a
  try rw [he_k02] at hf2b
  try rw [he_k12] at hf2a
  try rw [he_k12] at hf2b
  try rw [he_k03] at hf2a
  try rw [he_k03] at hf2b
  try rw [he_k13] at hf2a
  try rw [he_k13] at hf2b
  try rw [he_d0] at hf2a
  try rw [he_d0] at hf2b
  try rw [he_d1] at hf2a
  try rw [he_d1] at hf2b
  have hdiff2 : (2 : ℝ) * δ_k02 * δ_k03 * δ_d0 * u_d2 + (2 : ℝ) * δ_k02 * u_k03 * u_d0 * u_d2 + (-3 : ℝ) * δ_k02 * u_k23 * u_d2 ^ 2 + δ_k02 * u_d2 * u_d3 + ((-1 : ℝ) / 2) * δ_k03 ^ 3 + (2 : ℝ) * δ_k03 ^ 2 * δ_d0 * u_d3 + (2 : ℝ) * δ_k03 * δ_d0 ^ 2 * u_k01 + (-2 : ℝ) * δ_k03 * δ_d0 ^ 2 + (4 : ℝ) * δ_k03 * u_k01 * u_d0 ^ 2 + ((-3 : ℝ) / 2) * δ_k03 * u_k03 ^ 2 + (2 : ℝ) * δ_k03 * u_k03 * u_d0 * u_d3 + δ_k03 * u_k23 * u_d2 * u_d3 + (-4 : ℝ) * δ_k03 * u_d0 ^ 2 + (-3 : ℝ) * δ_k03 * u_d3 ^ 2 + ((3 : ℝ) / 2) * δ_k03 + (6 : ℝ) * δ_d0 * u_k01 * u_k03 * u_d0 + -(δ_d0 * u_k01 * u_k23 * u_d2) + -(δ_d0 * u_k01 * u_d3) + (-6 : ℝ) * δ_d0 * u_k03 * u_d0 + δ_d0 * u_k23 * u_d2 + δ_d0 * u_d3 = 0 := by linear_combination (hf2a - hf2b) / 2
  let M : ℝ := max (max (|δ_k02|) |δ_k03|) |δ_d0|
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg δ_k02) (by simp [M])
  have hM_k02 : |δ_k02| ≤ M := by simp [M]
  have hM_k03 : |δ_k03| ≤ M := by simp [M]
  have hM_d0 : |δ_d0| ≤ M := by simp [M]
  have hrow0 := box1_row0 δ_k02 δ_k03 δ_d0 u_k01 u_k02 u_k03 u_k23 u_d0 u_d2 u_d3 hdiff0 hdiff1 hdiff2
  have hq0_0 := box1_hq0_0 δ_k02 δ_k03 δ_d0 u_k01 u_k02 u_k03 u_k23 u_d0 u_d2 u_d3 h_δ_k02 h_δ_k03 h_δ_d0 h_u_k01 h_u_k02 h_u_k03 h_u_k23 h_u_d0 h_u_d2 h_u_d3
  have hq0_1 := box1_hq0_1 δ_k03 δ_d0 u_k01 u_k02 u_k03 u_k23 u_d0 u_d2 u_d3 h_δ_k03 h_δ_d0 h_u_k01 h_u_k02 h_u_k03 h_u_k23 h_u_d0 h_u_d2 h_u_d3
  have hq0_2 := box1_hq0_2 u_k01 u_k02 u_k03 u_k23 u_d0 u_d2 u_d3 h_u_k01 h_u_k02 h_u_k03 h_u_k23 h_u_d0 h_u_d2 h_u_d3
  have hb0 : (100 : ℝ) * |δ_k02| ≤ 90 * M :=
    abs_row3_bound hrow0 hq0_0 hq0_1 hq0_2 hM_k02 hM_k03 hM_d0 hM_nn (by norm_num)
  have hrow1 := box1_row1 δ_k02 δ_k03 δ_d0 u_k01 u_k02 u_k03 u_k23 u_d0 u_d2 u_d3 hdiff0 hdiff1 hdiff2
  have hq1_0 := box1_hq1_0 δ_k02 δ_k03 δ_d0 u_k01 u_k02 u_k03 u_k23 u_d0 u_d2 u_d3 h_δ_k02 h_δ_k03 h_δ_d0 h_u_k01 h_u_k02 h_u_k03 h_u_k23 h_u_d0 h_u_d2 h_u_d3
  have hq1_1 := box1_hq1_1 δ_k03 δ_d0 u_k01 u_k02 u_k03 u_k23 u_d0 u_d2 u_d3 h_δ_k03 h_δ_d0 h_u_k01 h_u_k02 h_u_k03 h_u_k23 h_u_d0 h_u_d2 h_u_d3
  have hq1_2 := box1_hq1_2 u_k01 u_k02 u_k03 u_k23 u_d0 u_d2 u_d3 h_u_k01 h_u_k02 h_u_k03 h_u_k23 h_u_d0 h_u_d2 h_u_d3
  have hb1 : (100 : ℝ) * |δ_k03| ≤ 90 * M :=
    abs_row3_bound hrow1 hq1_0 hq1_1 hq1_2 hM_k02 hM_k03 hM_d0 hM_nn (by norm_num)
  have hrow2 := box1_row2 δ_k02 δ_k03 δ_d0 u_k01 u_k02 u_k03 u_k23 u_d0 u_d2 u_d3 hdiff0 hdiff1 hdiff2
  have hq2_0 := box1_hq2_0 δ_k02 δ_k03 δ_d0 u_k01 u_k02 u_k03 u_k23 u_d0 u_d2 u_d3 h_δ_k02 h_δ_k03 h_δ_d0 h_u_k01 h_u_k02 h_u_k03 h_u_k23 h_u_d0 h_u_d2 h_u_d3
  have hq2_1 := box1_hq2_1 δ_k03 δ_d0 u_k01 u_k02 u_k03 u_k23 u_d0 u_d2 u_d3 h_δ_k03 h_δ_d0 h_u_k01 h_u_k02 h_u_k03 h_u_k23 h_u_d0 h_u_d2 h_u_d3
  have hq2_2 := box1_hq2_2 u_k01 u_k02 u_k03 u_k23 u_d0 u_d2 u_d3 h_u_k01 h_u_k02 h_u_k03 h_u_k23 h_u_d0 h_u_d2 h_u_d3
  have hb2 : (100 : ℝ) * |δ_d0| ≤ 90 * M :=
    abs_row3_bound hrow2 hq2_0 hq2_1 hq2_2 hM_k02 hM_k03 hM_d0 hM_nn (by norm_num)
  obtain ⟨hz_k02, hz_k03, hz_d0⟩ := max3_zero hb0 hb1 hb2
  have heq_k02 : K 0 2 = K 1 2 := eq_of_halfdiff_zero hz_k02
  have heq_k03 : K 0 3 = K 1 3 := eq_of_halfdiff_zero hz_k03
  exact swap01_sym K hs hd heq_k02 heq_k03

private lemma box2_row0 (δ_k02 : ℝ) (δ_k03 : ℝ) (δ_d0 : ℝ) (δ_d2 : ℝ) (u_k01 : ℝ) (u_k02 : ℝ) (u_k03 : ℝ) (u_k23 : ℝ) (u_d0 : ℝ) (u_d2 : ℝ)
    (hdiff0 : (-6 : ℝ) * δ_k02 ^ 2 * δ_d2 * u_d2 + (-2 : ℝ) * δ_k02 * δ_d0 * δ_d2 * u_k01 + (2 : ℝ) * δ_k02 * δ_d0 * δ_d2 + (-6 : ℝ) * δ_k02 * δ_d2 ^ 2 * u_k02 + (-2 : ℝ) * δ_k02 * δ_d2 ^ 2 * u_k03 + (2 : ℝ) * δ_k02 * u_k01 * u_d0 * u_d2 + (-6 : ℝ) * δ_k02 * u_k02 * u_d2 ^ 2 + (2 : ℝ) * δ_k02 * u_k03 * u_d2 ^ 2 + (2 : ℝ) * δ_k02 * u_d0 * u_d2 + (6 : ℝ) * δ_k03 ^ 2 * δ_d2 * u_d2 + (2 : ℝ) * δ_k03 * δ_d0 * δ_d2 * u_k01 + (-2 : ℝ) * δ_k03 * δ_d0 * δ_d2 + (-2 : ℝ) * δ_k03 * δ_d2 ^ 2 * u_k02 + (-6 : ℝ) * δ_k03 * δ_d2 ^ 2 * u_k03 + (2 : ℝ) * δ_k03 * u_k01 * u_d0 * u_d2 + (2 : ℝ) * δ_k03 * u_k02 * u_d2 ^ 2 + (-6 : ℝ) * δ_k03 * u_k03 * u_d2 ^ 2 + (2 : ℝ) * δ_k03 * u_d0 * u_d2 + (6 : ℝ) * δ_d0 * u_k01 ^ 2 * u_d0 + (-2 : ℝ) * δ_d0 * u_k01 * u_k02 * u_d2 + (-2 : ℝ) * δ_d0 * u_k01 * u_k03 * u_d2 + (2 : ℝ) * δ_d0 * u_k02 * u_d2 + (2 : ℝ) * δ_d0 * u_k03 * u_d2 + (-6 : ℝ) * δ_d0 * u_d0 + (2 : ℝ) * δ_d2 * u_k01 * u_k02 * u_d0 + (-2 : ℝ) * δ_d2 * u_k01 * u_k03 * u_d0 + (-6 : ℝ) * δ_d2 * u_k02 ^ 2 * u_d2 + (2 : ℝ) * δ_d2 * u_k02 * u_d0 + (6 : ℝ) * δ_d2 * u_k03 ^ 2 * u_d2 + (-2 : ℝ) * δ_d2 * u_k03 * u_d0 = 0) (hdiff1 : (-6 : ℝ) * δ_k02 ^ 2 * δ_d0 * u_d0 + (-6 : ℝ) * δ_k02 * δ_d0 ^ 2 * u_k02 + (-2 : ℝ) * δ_k02 * δ_d0 ^ 2 * u_k03 + (-2 : ℝ) * δ_k02 * δ_d0 * δ_d2 * u_k23 + (2 : ℝ) * δ_k02 * δ_d0 * δ_d2 + (-6 : ℝ) * δ_k02 * u_k02 * u_d0 ^ 2 + (2 : ℝ) * δ_k02 * u_k03 * u_d0 ^ 2 + (2 : ℝ) * δ_k02 * u_k23 * u_d0 * u_d2 + (2 : ℝ) * δ_k02 * u_d0 * u_d2 + (6 : ℝ) * δ_k03 ^ 2 * δ_d0 * u_d0 + (2 : ℝ) * δ_k03 * δ_d0 ^ 2 * u_k02 + (6 : ℝ) * δ_k03 * δ_d0 ^ 2 * u_k03 + (-2 : ℝ) * δ_k03 * δ_d0 * δ_d2 * u_k23 + (2 : ℝ) * δ_k03 * δ_d0 * δ_d2 + (-2 : ℝ) * δ_k03 * u_k02 * u_d0 ^ 2 + (6 : ℝ) * δ_k03 * u_k03 * u_d0 ^ 2 + (-2 : ℝ) * δ_k03 * u_k23 * u_d0 * u_d2 + (-2 : ℝ) * δ_k03 * u_d0 * u_d2 + (-6 : ℝ) * δ_d0 * u_k02 ^ 2 * u_d0 + (2 : ℝ) * δ_d0 * u_k02 * u_k23 * u_d2 + (2 : ℝ) * δ_d0 * u_k02 * u_d2 + (6 : ℝ) * δ_d0 * u_k03 ^ 2 * u_d0 + (-2 : ℝ) * δ_d0 * u_k03 * u_k23 * u_d2 + (-2 : ℝ) * δ_d0 * u_k03 * u_d2 + (-2 : ℝ) * δ_d2 * u_k02 * u_k23 * u_d0 + (2 : ℝ) * δ_d2 * u_k02 * u_d0 + (-2 : ℝ) * δ_d2 * u_k03 * u_k23 * u_d0 + (2 : ℝ) * δ_d2 * u_k03 * u_d0 + (6 : ℝ) * δ_d2 * u_k23 ^ 2 * u_d2 + (-6 : ℝ) * δ_d2 * u_d2 = 0) (hdiff2 : ((-1 : ℝ) / 2) * δ_k02 ^ 3 + δ_k02 ^ 2 * δ_d0 * u_d2 + δ_k02 ^ 2 * δ_d2 * u_d0 + (2 : ℝ) * δ_k02 * δ_k03 * δ_d0 * u_d2 + (-2 : ℝ) * δ_k02 * δ_k03 * δ_d2 * u_d0 + -(δ_k02 * δ_d0 ^ 2 * u_k01) + (-3 : ℝ) * δ_k02 * δ_d0 ^ 2 + (2 : ℝ) * δ_k02 * δ_d0 * δ_d2 * u_k02 + (-2 : ℝ) * δ_k02 * δ_d0 * δ_d2 * u_k03 + -(δ_k02 * δ_d2 ^ 2 * u_k23) + (-3 : ℝ) * δ_k02 * δ_d2 ^ 2 + δ_k02 * u_k01 * u_d0 ^ 2 + ((-3 : ℝ) / 2) * δ_k02 * u_k02 ^ 2 + (2 : ℝ) * δ_k02 * u_k02 * u_d0 * u_d2 + (2 : ℝ) * δ_k02 * u_k03 * u_d0 * u_d2 + δ_k02 * u_k23 * u_d2 ^ 2 + (-3 : ℝ) * δ_k02 * u_d0 ^ 2 + (-3 : ℝ) * δ_k02 * u_d2 ^ 2 + ((3 : ℝ) / 2) * δ_k02 + δ_k03 ^ 2 * δ_d0 * u_d2 + δ_k03 ^ 2 * δ_d2 * u_d0 + (3 : ℝ) * δ_k03 * δ_d0 ^ 2 * u_k01 + δ_k03 * δ_d0 ^ 2 + (-3 : ℝ) * δ_k03 * δ_d2 ^ 2 * u_k23 + -(δ_k03 * δ_d2 ^ 2) + (3 : ℝ) * δ_k03 * u_k01 * u_d0 ^ 2 + (-3 : ℝ) * δ_k03 * u_k23 * u_d2 ^ 2 + -(δ_k03 * u_d0 ^ 2) + δ_k03 * u_d2 ^ 2 + (6 : ℝ) * δ_d0 * u_k01 * u_k03 * u_d0 + -(δ_d0 * u_k01 * u_k23 * u_d2) + -(δ_d0 * u_k01 * u_d2) + δ_d0 * u_k02 ^ 2 * u_d2 + (-6 : ℝ) * δ_d0 * u_k02 * u_d0 + -(δ_d0 * u_k03 ^ 2 * u_d2) + δ_d0 * u_k23 * u_d2 + δ_d0 * u_d2 + -(δ_d2 * u_k01 * u_k23 * u_d0) + δ_d2 * u_k01 * u_d0 + δ_d2 * u_k02 ^ 2 * u_d0 + (-6 : ℝ) * δ_d2 * u_k02 * u_d2 + -(δ_d2 * u_k03 ^ 2 * u_d0) + (6 : ℝ) * δ_d2 * u_k03 * u_k23 * u_d2 + -(δ_d2 * u_k23 * u_d0) + δ_d2 * u_d0 = 0) (hdiff3 : δ_k02 ^ 2 * δ_d0 * u_d2 + -(δ_k02 ^ 2 * δ_d2 * u_d0) + (2 : ℝ) * δ_k02 * δ_k03 * δ_d0 * u_d2 + (2 : ℝ) * δ_k02 * δ_k03 * δ_d2 * u_d0 + (3 : ℝ) * δ_k02 * δ_d0 ^ 2 * u_k01 + δ_k02 * δ_d0 ^ 2 + (-3 : ℝ) * δ_k02 * δ_d2 ^ 2 * u_k23 + -(δ_k02 * δ_d2 ^ 2) + (3 : ℝ) * δ_k02 * u_k01 * u_d0 ^ 2 + (-3 : ℝ) * δ_k02 * u_k23 * u_d2 ^ 2 + -(δ_k02 * u_d0 ^ 2) + δ_k02 * u_d2 ^ 2 + ((-1 : ℝ) / 2) * δ_k03 ^ 3 + δ_k03 ^ 2 * δ_d0 * u_d2 + -(δ_k03 ^ 2 * δ_d2 * u_d0) + -(δ_k03 * δ_d0 ^ 2 * u_k01) + (-3 : ℝ) * δ_k03 * δ_d0 ^ 2 + (2 : ℝ) * δ_k03 * δ_d0 * δ_d2 * u_k02 + (-2 : ℝ) * δ_k03 * δ_d0 * δ_d2 * u_k03 + -(δ_k03 * δ_d2 ^ 2 * u_k23) + (-3 : ℝ) * δ_k03 * δ_d2 ^ 2 + δ_k03 * u_k01 * u_d0 ^ 2 + (2 : ℝ) * δ_k03 * u_k02 * u_d0 * u_d2 + ((-3 : ℝ) / 2) * δ_k03 * u_k03 ^ 2 + (2 : ℝ) * δ_k03 * u_k03 * u_d0 * u_d2 + δ_k03 * u_k23 * u_d2 ^ 2 + (-3 : ℝ) * δ_k03 * u_d0 ^ 2 + (-3 : ℝ) * δ_k03 * u_d2 ^ 2 + ((3 : ℝ) / 2) * δ_k03 + (6 : ℝ) * δ_d0 * u_k01 * u_k02 * u_d0 + -(δ_d0 * u_k01 * u_k23 * u_d2) + -(δ_d0 * u_k01 * u_d2) + -(δ_d0 * u_k02 ^ 2 * u_d2) + δ_d0 * u_k03 ^ 2 * u_d2 + (-6 : ℝ) * δ_d0 * u_k03 * u_d0 + δ_d0 * u_k23 * u_d2 + δ_d0 * u_d2 + δ_d2 * u_k01 * u_k23 * u_d0 + -(δ_d2 * u_k01 * u_d0) + δ_d2 * u_k02 ^ 2 * u_d0 + (-6 : ℝ) * δ_d2 * u_k02 * u_k23 * u_d2 + -(δ_d2 * u_k03 ^ 2 * u_d0) + (6 : ℝ) * δ_d2 * u_k03 * u_d2 + δ_d2 * u_k23 * u_d0 + -(δ_d2 * u_d0) = 0) :
    (100 : ℝ) * δ_k02 + (((-103 : ℝ) * δ_k02 ^ 2 + (1272 : ℝ) * δ_k02 * δ_d0 * u_d0 + (206 : ℝ) * δ_k02 * δ_d0 * u_d2 + (206 : ℝ) * δ_k02 * δ_d2 * u_d0 + (1272 : ℝ) * δ_k02 * δ_d2 * u_d2 + (412 : ℝ) * δ_k03 * δ_d0 * u_d2 + (-412 : ℝ) * δ_k03 * δ_d2 * u_d0 + (-206 : ℝ) * δ_d0 ^ 2 * u_k01 + (1272 : ℝ) * δ_d0 ^ 2 * u_k02 + (424 : ℝ) * δ_d0 ^ 2 * u_k03 + (-618 : ℝ) * δ_d0 ^ 2 + (424 : ℝ) * δ_d0 * δ_d2 * u_k01 + (412 : ℝ) * δ_d0 * δ_d2 * u_k02 + (-412 : ℝ) * δ_d0 * δ_d2 * u_k03 + (424 : ℝ) * δ_d0 * δ_d2 * u_k23 + (-848 : ℝ) * δ_d0 * δ_d2 + (1272 : ℝ) * δ_d2 ^ 2 * u_k02 + (424 : ℝ) * δ_d2 ^ 2 * u_k03 + (-206 : ℝ) * δ_d2 ^ 2 * u_k23 + (-618 : ℝ) * δ_d2 ^ 2 + (206 : ℝ) * u_k01 * u_d0 ^ 2 + (-424 : ℝ) * u_k01 * u_d0 * u_d2 + (-309 : ℝ) * u_k02 ^ 2 + (1272 : ℝ) * u_k02 * u_d0 ^ 2 + (412 : ℝ) * u_k02 * u_d0 * u_d2 + (1272 : ℝ) * u_k02 * u_d2 ^ 2 + (-424 : ℝ) * u_k03 * u_d0 ^ 2 + (412 : ℝ) * u_k03 * u_d0 * u_d2 + (-424 : ℝ) * u_k03 * u_d2 ^ 2 + (-424 : ℝ) * u_k23 * u_d0 * u_d2 + (206 : ℝ) * u_k23 * u_d2 ^ 2 + (-618 : ℝ) * u_d0 ^ 2 + (-848 : ℝ) * u_d0 * u_d2 + (-618 : ℝ) * u_d2 ^ 2 + (209 : ℝ)) * δ_k02 + ((-1272 : ℝ) * δ_k03 * δ_d0 * u_d0 + (206 : ℝ) * δ_k03 * δ_d0 * u_d2 + (206 : ℝ) * δ_k03 * δ_d2 * u_d0 + (-1272 : ℝ) * δ_k03 * δ_d2 * u_d2 + (618 : ℝ) * δ_d0 ^ 2 * u_k01 + (-424 : ℝ) * δ_d0 ^ 2 * u_k02 + (-1272 : ℝ) * δ_d0 ^ 2 * u_k03 + (206 : ℝ) * δ_d0 ^ 2 + (-424 : ℝ) * δ_d0 * δ_d2 * u_k01 + (424 : ℝ) * δ_d0 * δ_d2 * u_k23 + (424 : ℝ) * δ_d2 ^ 2 * u_k02 + (1272 : ℝ) * δ_d2 ^ 2 * u_k03 + (-618 : ℝ) * δ_d2 ^ 2 * u_k23 + (-206 : ℝ) * δ_d2 ^ 2 + (618 : ℝ) * u_k01 * u_d0 ^ 2 + (-424 : ℝ) * u_k01 * u_d0 * u_d2 + (424 : ℝ) * u_k02 * u_d0 ^ 2 + (-424 : ℝ) * u_k02 * u_d2 ^ 2 + (-1272 : ℝ) * u_k03 * u_d0 ^ 2 + (1272 : ℝ) * u_k03 * u_d2 ^ 2 + (424 : ℝ) * u_k23 * u_d0 * u_d2 + (-618 : ℝ) * u_k23 * u_d2 ^ 2 + (-206 : ℝ) * u_d0 ^ 2 + (206 : ℝ) * u_d2 ^ 2) * δ_k03 + ((-1272 : ℝ) * u_k01 ^ 2 * u_d0 + (424 : ℝ) * u_k01 * u_k02 * u_d2 + (1236 : ℝ) * u_k01 * u_k03 * u_d0 + (424 : ℝ) * u_k01 * u_k03 * u_d2 + (-206 : ℝ) * u_k01 * u_k23 * u_d2 + (-206 : ℝ) * u_k01 * u_d2 + (1272 : ℝ) * u_k02 ^ 2 * u_d0 + (206 : ℝ) * u_k02 ^ 2 * u_d2 + (-424 : ℝ) * u_k02 * u_k23 * u_d2 + (-1236 : ℝ) * u_k02 * u_d0 + (-848 : ℝ) * u_k02 * u_d2 + (-1272 : ℝ) * u_k03 ^ 2 * u_d0 + (-206 : ℝ) * u_k03 ^ 2 * u_d2 + (424 : ℝ) * u_k03 * u_k23 * u_d2 + (206 : ℝ) * u_k23 * u_d2 + (1272 : ℝ) * u_d0 + (206 : ℝ) * u_d2) * δ_d0 + ((-424 : ℝ) * u_k01 * u_k02 * u_d0 + (424 : ℝ) * u_k01 * u_k03 * u_d0 + (-206 : ℝ) * u_k01 * u_k23 * u_d0 + (206 : ℝ) * u_k01 * u_d0 + (206 : ℝ) * u_k02 ^ 2 * u_d0 + (1272 : ℝ) * u_k02 ^ 2 * u_d2 + (424 : ℝ) * u_k02 * u_k23 * u_d0 + (-848 : ℝ) * u_k02 * u_d0 + (-1236 : ℝ) * u_k02 * u_d2 + (-206 : ℝ) * u_k03 ^ 2 * u_d0 + (-1272 : ℝ) * u_k03 ^ 2 * u_d2 + (424 : ℝ) * u_k03 * u_k23 * u_d0 + (1236 : ℝ) * u_k03 * u_k23 * u_d2 + (-1272 : ℝ) * u_k23 ^ 2 * u_d2 + (-206 : ℝ) * u_k23 * u_d0 + (206 : ℝ) * u_d0 + (1272 : ℝ) * u_d2) * δ_d2) = 0 := by
  linear_combination (-212 : ℝ) * hdiff0 + (-212 : ℝ) * hdiff1 + (206 : ℝ) * hdiff2 + (0 : ℝ) * hdiff3

private lemma box2_hq0_0 (δ_k02 : ℝ) (δ_k03 : ℝ) (δ_d0 : ℝ) (δ_d2 : ℝ) (u_k01 : ℝ) (u_k02 : ℝ) (u_k03 : ℝ) (u_k23 : ℝ) (u_d0 : ℝ) (u_d2 : ℝ)
    (h_δ_k02 : |δ_k02| ≤ ((1 : ℝ) / 4096)) (h_δ_k03 : |δ_k03| ≤ ((1 : ℝ) / 4096)) (h_δ_d0 : |δ_d0| ≤ ((1 : ℝ) / 8192)) (h_δ_d2 : |δ_d2| ≤ ((1 : ℝ) / 8192)) (h_u_k01 : |u_k01 - ((31859589 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_k02 : |u_k02 - ((31859589 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_k03 : |u_k03 - ((7043619 : ℝ) / 4194304)| ≤ ((1 : ℝ) / 4096)) (h_u_k23 : |u_k23 - ((31859589 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_d0 : |u_d0 - ((11377825 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) (h_u_d2 : |u_d2 - ((11377825 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) :
    |(-103 : ℝ) * δ_k02 ^ 2 + (1272 : ℝ) * δ_k02 * δ_d0 * u_d0 + (206 : ℝ) * δ_k02 * δ_d0 * u_d2 + (206 : ℝ) * δ_k02 * δ_d2 * u_d0 + (1272 : ℝ) * δ_k02 * δ_d2 * u_d2 + (412 : ℝ) * δ_k03 * δ_d0 * u_d2 + (-412 : ℝ) * δ_k03 * δ_d2 * u_d0 + (-206 : ℝ) * δ_d0 ^ 2 * u_k01 + (1272 : ℝ) * δ_d0 ^ 2 * u_k02 + (424 : ℝ) * δ_d0 ^ 2 * u_k03 + (-618 : ℝ) * δ_d0 ^ 2 + (424 : ℝ) * δ_d0 * δ_d2 * u_k01 + (412 : ℝ) * δ_d0 * δ_d2 * u_k02 + (-412 : ℝ) * δ_d0 * δ_d2 * u_k03 + (424 : ℝ) * δ_d0 * δ_d2 * u_k23 + (-848 : ℝ) * δ_d0 * δ_d2 + (1272 : ℝ) * δ_d2 ^ 2 * u_k02 + (424 : ℝ) * δ_d2 ^ 2 * u_k03 + (-206 : ℝ) * δ_d2 ^ 2 * u_k23 + (-618 : ℝ) * δ_d2 ^ 2 + (206 : ℝ) * u_k01 * u_d0 ^ 2 + (-424 : ℝ) * u_k01 * u_d0 * u_d2 + (-309 : ℝ) * u_k02 ^ 2 + (1272 : ℝ) * u_k02 * u_d0 ^ 2 + (412 : ℝ) * u_k02 * u_d0 * u_d2 + (1272 : ℝ) * u_k02 * u_d2 ^ 2 + (-424 : ℝ) * u_k03 * u_d0 ^ 2 + (412 : ℝ) * u_k03 * u_d0 * u_d2 + (-424 : ℝ) * u_k03 * u_d2 ^ 2 + (-424 : ℝ) * u_k23 * u_d0 * u_d2 + (206 : ℝ) * u_k23 * u_d2 ^ 2 + (-618 : ℝ) * u_d0 ^ 2 + (-848 : ℝ) * u_d0 * u_d2 + (-618 : ℝ) * u_d2 ^ 2 + (209 : ℝ)| ≤ ((33169 : ℝ) / 10000) := by
  have hd0 : |((-103 : ℝ) * δ_k02 ^ 2) - ((-103 : ℝ) * ((0 : ℝ) ^ 2))| ≤ ((1 : ℝ) / 100000) := abs_csq (by simpa [sub_zero] using h_δ_k02 : |δ_k02 - 0| ≤ rk) (by norm_num)
  have hd1 : |((1272 : ℝ) * δ_k02 * δ_d0 * u_d0) - ((1272 : ℝ) * ((0 : ℝ) * (0 : ℝ) * d2c))| ≤ ((3 : ℝ) / 100000) := abs_c3 (by simpa [sub_zero] using h_δ_k02 : |δ_k02 - 0| ≤ rk) (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_d0 (by norm_num)
  have hd2 : |((206 : ℝ) * δ_k02 * δ_d0 * u_d2) - ((206 : ℝ) * ((0 : ℝ) * (0 : ℝ) * d2c))| ≤ ((1 : ℝ) / 100000) := abs_c3 (by simpa [sub_zero] using h_δ_k02 : |δ_k02 - 0| ≤ rk) (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_d2 (by norm_num)
  have hd3 : |((206 : ℝ) * δ_k02 * δ_d2 * u_d0) - ((206 : ℝ) * ((0 : ℝ) * (0 : ℝ) * d2c))| ≤ ((1 : ℝ) / 100000) := abs_c3 (by simpa [sub_zero] using h_δ_k02 : |δ_k02 - 0| ≤ rk) (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) h_u_d0 (by norm_num)
  have hd4 : |((1272 : ℝ) * δ_k02 * δ_d2 * u_d2) - ((1272 : ℝ) * ((0 : ℝ) * (0 : ℝ) * d2c))| ≤ ((3 : ℝ) / 100000) := abs_c3 (by simpa [sub_zero] using h_δ_k02 : |δ_k02 - 0| ≤ rk) (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) h_u_d2 (by norm_num)
  have hd5 : |((412 : ℝ) * δ_k03 * δ_d0 * u_d2) - ((412 : ℝ) * ((0 : ℝ) * (0 : ℝ) * d2c))| ≤ ((1 : ℝ) / 100000) := abs_c3 (by simpa [sub_zero] using h_δ_k03 : |δ_k03 - 0| ≤ rk) (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_d2 (by norm_num)
  have hd6 : |((-412 : ℝ) * δ_k03 * δ_d2 * u_d0) - ((-412 : ℝ) * ((0 : ℝ) * (0 : ℝ) * d2c))| ≤ ((1 : ℝ) / 100000) := abs_c3 (by simpa [sub_zero] using h_δ_k03 : |δ_k03 - 0| ≤ rk) (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) h_u_d0 (by norm_num)
  have hd7 : |((-206 : ℝ) * δ_d0 ^ 2 * u_k01) - ((-206 : ℝ) * ((0 : ℝ) ^ 2 * a2))| ≤ ((1 : ℝ) / 100000) := abs_c2sq (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_k01 (by norm_num)
  have hd8 : |((1272 : ℝ) * δ_d0 ^ 2 * u_k02) - ((1272 : ℝ) * ((0 : ℝ) ^ 2 * a2))| ≤ ((1 : ℝ) / 25000) := abs_c2sq (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_k02 (by norm_num)
  have hd9 : |((424 : ℝ) * δ_d0 ^ 2 * u_k03) - ((424 : ℝ) * ((0 : ℝ) ^ 2 * b2))| ≤ ((1 : ℝ) / 50000) := abs_c2sq (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_k03 (by norm_num)
  have hd10 : |((-618 : ℝ) * δ_d0 ^ 2) - ((-618 : ℝ) * ((0 : ℝ) ^ 2))| ≤ ((1 : ℝ) / 100000) := abs_csq (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) (by norm_num)
  have hd11 : |((424 : ℝ) * δ_d0 * δ_d2 * u_k01) - ((424 : ℝ) * ((0 : ℝ) * (0 : ℝ) * a2))| ≤ ((1 : ℝ) / 50000) := abs_c3 (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) h_u_k01 (by norm_num)
  have hd12 : |((412 : ℝ) * δ_d0 * δ_d2 * u_k02) - ((412 : ℝ) * ((0 : ℝ) * (0 : ℝ) * a2))| ≤ ((1 : ℝ) / 50000) := abs_c3 (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) h_u_k02 (by norm_num)
  have hd13 : |((-412 : ℝ) * δ_d0 * δ_d2 * u_k03) - ((-412 : ℝ) * ((0 : ℝ) * (0 : ℝ) * b2))| ≤ ((1 : ℝ) / 50000) := abs_c3 (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) h_u_k03 (by norm_num)
  have hd14 : |((424 : ℝ) * δ_d0 * δ_d2 * u_k23) - ((424 : ℝ) * ((0 : ℝ) * (0 : ℝ) * a2))| ≤ ((1 : ℝ) / 50000) := abs_c3 (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) h_u_k23 (by norm_num)
  have hd15 : |((-848 : ℝ) * δ_d0 * δ_d2) - ((-848 : ℝ) * ((0 : ℝ) * (0 : ℝ)))| ≤ ((1 : ℝ) / 50000) := abs_c2 (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) (by norm_num)
  have hd16 : |((1272 : ℝ) * δ_d2 ^ 2 * u_k02) - ((1272 : ℝ) * ((0 : ℝ) ^ 2 * a2))| ≤ ((1 : ℝ) / 25000) := abs_c2sq (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) h_u_k02 (by norm_num)
  have hd17 : |((424 : ℝ) * δ_d2 ^ 2 * u_k03) - ((424 : ℝ) * ((0 : ℝ) ^ 2 * b2))| ≤ ((1 : ℝ) / 50000) := abs_c2sq (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) h_u_k03 (by norm_num)
  have hd18 : |((-206 : ℝ) * δ_d2 ^ 2 * u_k23) - ((-206 : ℝ) * ((0 : ℝ) ^ 2 * a2))| ≤ ((1 : ℝ) / 100000) := abs_c2sq (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) h_u_k23 (by norm_num)
  have hd19 : |((-618 : ℝ) * δ_d2 ^ 2) - ((-618 : ℝ) * ((0 : ℝ) ^ 2))| ≤ ((1 : ℝ) / 100000) := abs_csq (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) (by norm_num)
  have hd20 : |((206 : ℝ) * u_k01 * u_d0 ^ 2) - ((206 : ℝ) * (a2 * d2c ^ 2))| ≤ ((1099 : ℝ) / 12500) := abs_cb2 h_u_k01 h_u_d0 (by norm_num)
  have hd21 : |((-424 : ℝ) * u_k01 * u_d0 * u_d2) - ((-424 : ℝ) * (a2 * d2c * d2c))| ≤ ((3619 : ℝ) / 20000) := abs_c3 h_u_k01 h_u_d0 h_u_d2 (by norm_num)
  have hd22 : |((-309 : ℝ) * u_k02 ^ 2) - ((-309 : ℝ) * (a2 ^ 2))| ≤ ((14327 : ℝ) / 50000) := abs_csq h_u_k02 (by norm_num)
  have hd23 : |((1272 : ℝ) * u_k02 * u_d0 ^ 2) - ((1272 : ℝ) * (a2 * d2c ^ 2))| ≤ ((10857 : ℝ) / 20000) := abs_cb2 h_u_k02 h_u_d0 (by norm_num)
  have hd24 : |((412 : ℝ) * u_k02 * u_d0 * u_d2) - ((412 : ℝ) * (a2 * d2c * d2c))| ≤ ((17583 : ℝ) / 100000) := abs_c3 h_u_k02 h_u_d0 h_u_d2 (by norm_num)
  have hd25 : |((1272 : ℝ) * u_k02 * u_d2 ^ 2) - ((1272 : ℝ) * (a2 * d2c ^ 2))| ≤ ((10857 : ℝ) / 20000) := abs_cb2 h_u_k02 h_u_d2 (by norm_num)
  have hd26 : |((-424 : ℝ) * u_k03 * u_d0 ^ 2) - ((-424 : ℝ) * (b2 * d2c ^ 2))| ≤ ((16553 : ℝ) / 100000) := abs_cb2 h_u_k03 h_u_d0 (by norm_num)
  have hd27 : |((412 : ℝ) * u_k03 * u_d0 * u_d2) - ((412 : ℝ) * (b2 * d2c * d2c))| ≤ ((3217 : ℝ) / 20000) := abs_c3 h_u_k03 h_u_d0 h_u_d2 (by norm_num)
  have hd28 : |((-424 : ℝ) * u_k03 * u_d2 ^ 2) - ((-424 : ℝ) * (b2 * d2c ^ 2))| ≤ ((16553 : ℝ) / 100000) := abs_cb2 h_u_k03 h_u_d2 (by norm_num)
  have hd29 : |((-424 : ℝ) * u_k23 * u_d0 * u_d2) - ((-424 : ℝ) * (a2 * d2c * d2c))| ≤ ((3619 : ℝ) / 20000) := abs_c3 h_u_k23 h_u_d0 h_u_d2 (by norm_num)
  have hd30 : |((206 : ℝ) * u_k23 * u_d2 ^ 2) - ((206 : ℝ) * (a2 * d2c ^ 2))| ≤ ((1099 : ℝ) / 12500) := abs_cb2 h_u_k23 h_u_d2 (by norm_num)
  have hd31 : |((-618 : ℝ) * u_d0 ^ 2) - ((-618 : ℝ) * (d2c ^ 2))| ≤ ((5117 : ℝ) / 50000) := abs_csq h_u_d0 (by norm_num)
  have hd32 : |((-848 : ℝ) * u_d0 * u_d2) - ((-848 : ℝ) * (d2c * d2c))| ≤ ((7021 : ℝ) / 50000) := abs_c2 h_u_d0 h_u_d2 (by norm_num)
  have hd33 : |((-618 : ℝ) * u_d2 ^ 2) - ((-618 : ℝ) * (d2c ^ 2))| ≤ ((5117 : ℝ) / 50000) := abs_csq h_u_d2 (by norm_num)
  have hd34 : |((209 : ℝ)) - ((209 : ℝ))| ≤ (0 : ℝ) := (by simp : |(209 : ℝ) - (209 : ℝ)| ≤ 0)
  have htot := (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff hd0 hd1) hd2) hd3) hd4) hd5) hd6) hd7) hd8) hd9) hd10) hd11) hd12) hd13) hd14) hd15) hd16) hd17) hd18) hd19) hd20) hd21) hd22) hd23) hd24) hd25) hd26) hd27) hd28) hd29) hd30) hd31) hd32) hd33) hd34)
  have htri := abs_tri_diff htot
  exact htri.trans (by norm_num)

private lemma box2_hq0_1 (δ_k03 : ℝ) (δ_d0 : ℝ) (δ_d2 : ℝ) (u_k01 : ℝ) (u_k02 : ℝ) (u_k03 : ℝ) (u_k23 : ℝ) (u_d0 : ℝ) (u_d2 : ℝ)
    (h_δ_k03 : |δ_k03| ≤ ((1 : ℝ) / 4096)) (h_δ_d0 : |δ_d0| ≤ ((1 : ℝ) / 8192)) (h_δ_d2 : |δ_d2| ≤ ((1 : ℝ) / 8192)) (h_u_k01 : |u_k01 - ((31859589 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_k02 : |u_k02 - ((31859589 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_k03 : |u_k03 - ((7043619 : ℝ) / 4194304)| ≤ ((1 : ℝ) / 4096)) (h_u_k23 : |u_k23 - ((31859589 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_d0 : |u_d0 - ((11377825 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) (h_u_d2 : |u_d2 - ((11377825 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) :
    |(-1272 : ℝ) * δ_k03 * δ_d0 * u_d0 + (206 : ℝ) * δ_k03 * δ_d0 * u_d2 + (206 : ℝ) * δ_k03 * δ_d2 * u_d0 + (-1272 : ℝ) * δ_k03 * δ_d2 * u_d2 + (618 : ℝ) * δ_d0 ^ 2 * u_k01 + (-424 : ℝ) * δ_d0 ^ 2 * u_k02 + (-1272 : ℝ) * δ_d0 ^ 2 * u_k03 + (206 : ℝ) * δ_d0 ^ 2 + (-424 : ℝ) * δ_d0 * δ_d2 * u_k01 + (424 : ℝ) * δ_d0 * δ_d2 * u_k23 + (424 : ℝ) * δ_d2 ^ 2 * u_k02 + (1272 : ℝ) * δ_d2 ^ 2 * u_k03 + (-618 : ℝ) * δ_d2 ^ 2 * u_k23 + (-206 : ℝ) * δ_d2 ^ 2 + (618 : ℝ) * u_k01 * u_d0 ^ 2 + (-424 : ℝ) * u_k01 * u_d0 * u_d2 + (424 : ℝ) * u_k02 * u_d0 ^ 2 + (-424 : ℝ) * u_k02 * u_d2 ^ 2 + (-1272 : ℝ) * u_k03 * u_d0 ^ 2 + (1272 : ℝ) * u_k03 * u_d2 ^ 2 + (424 : ℝ) * u_k23 * u_d0 * u_d2 + (-618 : ℝ) * u_k23 * u_d2 ^ 2 + (-206 : ℝ) * u_d0 ^ 2 + (206 : ℝ) * u_d2 ^ 2| ≤ ((23131 : ℝ) / 10000) := by
  have hd0 : |((-1272 : ℝ) * δ_k03 * δ_d0 * u_d0) - ((-1272 : ℝ) * ((0 : ℝ) * (0 : ℝ) * d2c))| ≤ ((3 : ℝ) / 100000) := abs_c3 (by simpa [sub_zero] using h_δ_k03 : |δ_k03 - 0| ≤ rk) (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_d0 (by norm_num)
  have hd1 : |((206 : ℝ) * δ_k03 * δ_d0 * u_d2) - ((206 : ℝ) * ((0 : ℝ) * (0 : ℝ) * d2c))| ≤ ((1 : ℝ) / 100000) := abs_c3 (by simpa [sub_zero] using h_δ_k03 : |δ_k03 - 0| ≤ rk) (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_d2 (by norm_num)
  have hd2 : |((206 : ℝ) * δ_k03 * δ_d2 * u_d0) - ((206 : ℝ) * ((0 : ℝ) * (0 : ℝ) * d2c))| ≤ ((1 : ℝ) / 100000) := abs_c3 (by simpa [sub_zero] using h_δ_k03 : |δ_k03 - 0| ≤ rk) (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) h_u_d0 (by norm_num)
  have hd3 : |((-1272 : ℝ) * δ_k03 * δ_d2 * u_d2) - ((-1272 : ℝ) * ((0 : ℝ) * (0 : ℝ) * d2c))| ≤ ((3 : ℝ) / 100000) := abs_c3 (by simpa [sub_zero] using h_δ_k03 : |δ_k03 - 0| ≤ rk) (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) h_u_d2 (by norm_num)
  have hd4 : |((618 : ℝ) * δ_d0 ^ 2 * u_k01) - ((618 : ℝ) * ((0 : ℝ) ^ 2 * a2))| ≤ ((1 : ℝ) / 50000) := abs_c2sq (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_k01 (by norm_num)
  have hd5 : |((-424 : ℝ) * δ_d0 ^ 2 * u_k02) - ((-424 : ℝ) * ((0 : ℝ) ^ 2 * a2))| ≤ ((1 : ℝ) / 50000) := abs_c2sq (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_k02 (by norm_num)
  have hd6 : |((-1272 : ℝ) * δ_d0 ^ 2 * u_k03) - ((-1272 : ℝ) * ((0 : ℝ) ^ 2 * b2))| ≤ ((1 : ℝ) / 25000) := abs_c2sq (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_k03 (by norm_num)
  have hd7 : |((206 : ℝ) * δ_d0 ^ 2) - ((206 : ℝ) * ((0 : ℝ) ^ 2))| ≤ ((1 : ℝ) / 100000) := abs_csq (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) (by norm_num)
  have hd8 : |((-424 : ℝ) * δ_d0 * δ_d2 * u_k01) - ((-424 : ℝ) * ((0 : ℝ) * (0 : ℝ) * a2))| ≤ ((1 : ℝ) / 50000) := abs_c3 (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) h_u_k01 (by norm_num)
  have hd9 : |((424 : ℝ) * δ_d0 * δ_d2 * u_k23) - ((424 : ℝ) * ((0 : ℝ) * (0 : ℝ) * a2))| ≤ ((1 : ℝ) / 50000) := abs_c3 (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) h_u_k23 (by norm_num)
  have hd10 : |((424 : ℝ) * δ_d2 ^ 2 * u_k02) - ((424 : ℝ) * ((0 : ℝ) ^ 2 * a2))| ≤ ((1 : ℝ) / 50000) := abs_c2sq (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) h_u_k02 (by norm_num)
  have hd11 : |((1272 : ℝ) * δ_d2 ^ 2 * u_k03) - ((1272 : ℝ) * ((0 : ℝ) ^ 2 * b2))| ≤ ((1 : ℝ) / 25000) := abs_c2sq (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) h_u_k03 (by norm_num)
  have hd12 : |((-618 : ℝ) * δ_d2 ^ 2 * u_k23) - ((-618 : ℝ) * ((0 : ℝ) ^ 2 * a2))| ≤ ((1 : ℝ) / 50000) := abs_c2sq (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) h_u_k23 (by norm_num)
  have hd13 : |((-206 : ℝ) * δ_d2 ^ 2) - ((-206 : ℝ) * ((0 : ℝ) ^ 2))| ≤ ((1 : ℝ) / 100000) := abs_csq (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) (by norm_num)
  have hd14 : |((618 : ℝ) * u_k01 * u_d0 ^ 2) - ((618 : ℝ) * (a2 * d2c ^ 2))| ≤ ((211 : ℝ) / 800) := abs_cb2 h_u_k01 h_u_d0 (by norm_num)
  have hd15 : |((-424 : ℝ) * u_k01 * u_d0 * u_d2) - ((-424 : ℝ) * (a2 * d2c * d2c))| ≤ ((3619 : ℝ) / 20000) := abs_c3 h_u_k01 h_u_d0 h_u_d2 (by norm_num)
  have hd16 : |((424 : ℝ) * u_k02 * u_d0 ^ 2) - ((424 : ℝ) * (a2 * d2c ^ 2))| ≤ ((3619 : ℝ) / 20000) := abs_cb2 h_u_k02 h_u_d0 (by norm_num)
  have hd17 : |((-424 : ℝ) * u_k02 * u_d2 ^ 2) - ((-424 : ℝ) * (a2 * d2c ^ 2))| ≤ ((3619 : ℝ) / 20000) := abs_cb2 h_u_k02 h_u_d2 (by norm_num)
  have hd18 : |((-1272 : ℝ) * u_k03 * u_d0 ^ 2) - ((-1272 : ℝ) * (b2 * d2c ^ 2))| ≤ ((49659 : ℝ) / 100000) := abs_cb2 h_u_k03 h_u_d0 (by norm_num)
  have hd19 : |((1272 : ℝ) * u_k03 * u_d2 ^ 2) - ((1272 : ℝ) * (b2 * d2c ^ 2))| ≤ ((49659 : ℝ) / 100000) := abs_cb2 h_u_k03 h_u_d2 (by norm_num)
  have hd20 : |((424 : ℝ) * u_k23 * u_d0 * u_d2) - ((424 : ℝ) * (a2 * d2c * d2c))| ≤ ((3619 : ℝ) / 20000) := abs_c3 h_u_k23 h_u_d0 h_u_d2 (by norm_num)
  have hd21 : |((-618 : ℝ) * u_k23 * u_d2 ^ 2) - ((-618 : ℝ) * (a2 * d2c ^ 2))| ≤ ((211 : ℝ) / 800) := abs_cb2 h_u_k23 h_u_d2 (by norm_num)
  have hd22 : |((-206 : ℝ) * u_d0 ^ 2) - ((-206 : ℝ) * (d2c ^ 2))| ≤ ((853 : ℝ) / 25000) := abs_csq h_u_d0 (by norm_num)
  have hd23 : |((206 : ℝ) * u_d2 ^ 2) - ((206 : ℝ) * (d2c ^ 2))| ≤ ((853 : ℝ) / 25000) := abs_csq h_u_d2 (by norm_num)
  have htot := (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff hd0 hd1) hd2) hd3) hd4) hd5) hd6) hd7) hd8) hd9) hd10) hd11) hd12) hd13) hd14) hd15) hd16) hd17) hd18) hd19) hd20) hd21) hd22) hd23)
  have htri := abs_tri_diff htot
  exact htri.trans (by norm_num)

private lemma box2_hq0_2 (u_k01 : ℝ) (u_k02 : ℝ) (u_k03 : ℝ) (u_k23 : ℝ) (u_d0 : ℝ) (u_d2 : ℝ)
    (h_u_k01 : |u_k01 - ((31859589 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_k02 : |u_k02 - ((31859589 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_k03 : |u_k03 - ((7043619 : ℝ) / 4194304)| ≤ ((1 : ℝ) / 4096)) (h_u_k23 : |u_k23 - ((31859589 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_d0 : |u_d0 - ((11377825 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) (h_u_d2 : |u_d2 - ((11377825 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) :
    |(-1272 : ℝ) * u_k01 ^ 2 * u_d0 + (424 : ℝ) * u_k01 * u_k02 * u_d2 + (1236 : ℝ) * u_k01 * u_k03 * u_d0 + (424 : ℝ) * u_k01 * u_k03 * u_d2 + (-206 : ℝ) * u_k01 * u_k23 * u_d2 + (-206 : ℝ) * u_k01 * u_d2 + (1272 : ℝ) * u_k02 ^ 2 * u_d0 + (206 : ℝ) * u_k02 ^ 2 * u_d2 + (-424 : ℝ) * u_k02 * u_k23 * u_d2 + (-1236 : ℝ) * u_k02 * u_d0 + (-848 : ℝ) * u_k02 * u_d2 + (-1272 : ℝ) * u_k03 ^ 2 * u_d0 + (-206 : ℝ) * u_k03 ^ 2 * u_d2 + (424 : ℝ) * u_k03 * u_k23 * u_d2 + (206 : ℝ) * u_k23 * u_d2 + (1272 : ℝ) * u_d0 + (206 : ℝ) * u_d2| ≤ ((24509 : ℝ) / 2500) := by
  have hd0 : |((-1272 : ℝ) * u_k01 ^ 2 * u_d0) - ((-1272 : ℝ) * (a2 ^ 2 * d2c))| ≤ ((34 : ℝ) / 25) := abs_c2sq h_u_k01 h_u_d0 (by norm_num)
  have hd1 : |((424 : ℝ) * u_k01 * u_k02 * u_d2) - ((424 : ℝ) * (a2 * a2 * d2c))| ≤ ((22667 : ℝ) / 50000) := abs_c3 h_u_k01 h_u_k02 h_u_d2 (by norm_num)
  have hd2 : |((1236 : ℝ) * u_k01 * u_k03 * u_d0) - ((1236 : ℝ) * (a2 * b2 * d2c))| ≤ ((60681 : ℝ) / 50000) := abs_c3 h_u_k01 h_u_k03 h_u_d0 (by norm_num)
  have hd3 : |((424 : ℝ) * u_k01 * u_k03 * u_d2) - ((424 : ℝ) * (a2 * b2 * d2c))| ≤ ((41633 : ℝ) / 100000) := abs_c3 h_u_k01 h_u_k03 h_u_d2 (by norm_num)
  have hd4 : |((-206 : ℝ) * u_k01 * u_k23 * u_d2) - ((-206 : ℝ) * (a2 * a2 * d2c))| ≤ ((11013 : ℝ) / 50000) := abs_c3 h_u_k01 h_u_k23 h_u_d2 (by norm_num)
  have hd5 : |((-206 : ℝ) * u_k01 * u_d2) - ((-206 : ℝ) * (a2 * d2c))| ≤ ((8187 : ℝ) / 100000) := abs_c2 h_u_k01 h_u_d2 (by norm_num)
  have hd6 : |((1272 : ℝ) * u_k02 ^ 2 * u_d0) - ((1272 : ℝ) * (a2 ^ 2 * d2c))| ≤ ((34 : ℝ) / 25) := abs_c2sq h_u_k02 h_u_d0 (by norm_num)
  have hd7 : |((206 : ℝ) * u_k02 ^ 2 * u_d2) - ((206 : ℝ) * (a2 ^ 2 * d2c))| ≤ ((11013 : ℝ) / 50000) := abs_c2sq h_u_k02 h_u_d2 (by norm_num)
  have hd8 : |((-424 : ℝ) * u_k02 * u_k23 * u_d2) - ((-424 : ℝ) * (a2 * a2 * d2c))| ≤ ((22667 : ℝ) / 50000) := abs_c3 h_u_k02 h_u_k23 h_u_d2 (by norm_num)
  have hd9 : |((-1236 : ℝ) * u_k02 * u_d0) - ((-1236 : ℝ) * (a2 * d2c))| ≤ ((307 : ℝ) / 625) := abs_c2 h_u_k02 h_u_d0 (by norm_num)
  have hd10 : |((-848 : ℝ) * u_k02 * u_d2) - ((-848 : ℝ) * (a2 * d2c))| ≤ ((33701 : ℝ) / 100000) := abs_c2 h_u_k02 h_u_d2 (by norm_num)
  have hd11 : |((-1272 : ℝ) * u_k03 ^ 2 * u_d0) - ((-1272 : ℝ) * (b2 ^ 2 * d2c))| ≤ ((57271 : ℝ) / 50000) := abs_c2sq h_u_k03 h_u_d0 (by norm_num)
  have hd12 : |((-206 : ℝ) * u_k03 ^ 2 * u_d2) - ((-206 : ℝ) * (b2 ^ 2 * d2c))| ≤ ((18551 : ℝ) / 100000) := abs_c2sq h_u_k03 h_u_d2 (by norm_num)
  have hd13 : |((424 : ℝ) * u_k03 * u_k23 * u_d2) - ((424 : ℝ) * (b2 * a2 * d2c))| ≤ ((41633 : ℝ) / 100000) := abs_c3 h_u_k03 h_u_k23 h_u_d2 (by norm_num)
  have hd14 : |((206 : ℝ) * u_k23 * u_d2) - ((206 : ℝ) * (a2 * d2c))| ≤ ((8187 : ℝ) / 100000) := abs_c2 h_u_k23 h_u_d2 (by norm_num)
  have hd15 : |((1272 : ℝ) * u_d0) - ((1272 : ℝ) * ((11377825 : ℝ) / 16777216))| ≤ ((1941 : ℝ) / 12500) := (abs_cmul_diff h_u_d0).trans (by norm_num)
  have hd16 : |((206 : ℝ) * u_d2) - ((206 : ℝ) * ((11377825 : ℝ) / 16777216))| ≤ ((503 : ℝ) / 20000) := (abs_cmul_diff h_u_d2).trans (by norm_num)
  have htot := (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff hd0 hd1) hd2) hd3) hd4) hd5) hd6) hd7) hd8) hd9) hd10) hd11) hd12) hd13) hd14) hd15) hd16)
  have htri := abs_tri_diff htot
  exact htri.trans (by norm_num)

private lemma box2_hq0_3 (u_k01 : ℝ) (u_k02 : ℝ) (u_k03 : ℝ) (u_k23 : ℝ) (u_d0 : ℝ) (u_d2 : ℝ)
    (h_u_k01 : |u_k01 - ((31859589 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_k02 : |u_k02 - ((31859589 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_k03 : |u_k03 - ((7043619 : ℝ) / 4194304)| ≤ ((1 : ℝ) / 4096)) (h_u_k23 : |u_k23 - ((31859589 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_d0 : |u_d0 - ((11377825 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) (h_u_d2 : |u_d2 - ((11377825 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) :
    |(-424 : ℝ) * u_k01 * u_k02 * u_d0 + (424 : ℝ) * u_k01 * u_k03 * u_d0 + (-206 : ℝ) * u_k01 * u_k23 * u_d0 + (206 : ℝ) * u_k01 * u_d0 + (206 : ℝ) * u_k02 ^ 2 * u_d0 + (1272 : ℝ) * u_k02 ^ 2 * u_d2 + (424 : ℝ) * u_k02 * u_k23 * u_d0 + (-848 : ℝ) * u_k02 * u_d0 + (-1236 : ℝ) * u_k02 * u_d2 + (-206 : ℝ) * u_k03 ^ 2 * u_d0 + (-1272 : ℝ) * u_k03 ^ 2 * u_d2 + (424 : ℝ) * u_k03 * u_k23 * u_d0 + (1236 : ℝ) * u_k03 * u_k23 * u_d2 + (-1272 : ℝ) * u_k23 ^ 2 * u_d2 + (-206 : ℝ) * u_k23 * u_d0 + (206 : ℝ) * u_d0 + (1272 : ℝ) * u_d2| ≤ ((24509 : ℝ) / 2500) := by
  have hd0 : |((-424 : ℝ) * u_k01 * u_k02 * u_d0) - ((-424 : ℝ) * (a2 * a2 * d2c))| ≤ ((22667 : ℝ) / 50000) := abs_c3 h_u_k01 h_u_k02 h_u_d0 (by norm_num)
  have hd1 : |((424 : ℝ) * u_k01 * u_k03 * u_d0) - ((424 : ℝ) * (a2 * b2 * d2c))| ≤ ((41633 : ℝ) / 100000) := abs_c3 h_u_k01 h_u_k03 h_u_d0 (by norm_num)
  have hd2 : |((-206 : ℝ) * u_k01 * u_k23 * u_d0) - ((-206 : ℝ) * (a2 * a2 * d2c))| ≤ ((11013 : ℝ) / 50000) := abs_c3 h_u_k01 h_u_k23 h_u_d0 (by norm_num)
  have hd3 : |((206 : ℝ) * u_k01 * u_d0) - ((206 : ℝ) * (a2 * d2c))| ≤ ((8187 : ℝ) / 100000) := abs_c2 h_u_k01 h_u_d0 (by norm_num)
  have hd4 : |((206 : ℝ) * u_k02 ^ 2 * u_d0) - ((206 : ℝ) * (a2 ^ 2 * d2c))| ≤ ((11013 : ℝ) / 50000) := abs_c2sq h_u_k02 h_u_d0 (by norm_num)
  have hd5 : |((1272 : ℝ) * u_k02 ^ 2 * u_d2) - ((1272 : ℝ) * (a2 ^ 2 * d2c))| ≤ ((34 : ℝ) / 25) := abs_c2sq h_u_k02 h_u_d2 (by norm_num)
  have hd6 : |((424 : ℝ) * u_k02 * u_k23 * u_d0) - ((424 : ℝ) * (a2 * a2 * d2c))| ≤ ((22667 : ℝ) / 50000) := abs_c3 h_u_k02 h_u_k23 h_u_d0 (by norm_num)
  have hd7 : |((-848 : ℝ) * u_k02 * u_d0) - ((-848 : ℝ) * (a2 * d2c))| ≤ ((33701 : ℝ) / 100000) := abs_c2 h_u_k02 h_u_d0 (by norm_num)
  have hd8 : |((-1236 : ℝ) * u_k02 * u_d2) - ((-1236 : ℝ) * (a2 * d2c))| ≤ ((307 : ℝ) / 625) := abs_c2 h_u_k02 h_u_d2 (by norm_num)
  have hd9 : |((-206 : ℝ) * u_k03 ^ 2 * u_d0) - ((-206 : ℝ) * (b2 ^ 2 * d2c))| ≤ ((18551 : ℝ) / 100000) := abs_c2sq h_u_k03 h_u_d0 (by norm_num)
  have hd10 : |((-1272 : ℝ) * u_k03 ^ 2 * u_d2) - ((-1272 : ℝ) * (b2 ^ 2 * d2c))| ≤ ((57271 : ℝ) / 50000) := abs_c2sq h_u_k03 h_u_d2 (by norm_num)
  have hd11 : |((424 : ℝ) * u_k03 * u_k23 * u_d0) - ((424 : ℝ) * (b2 * a2 * d2c))| ≤ ((41633 : ℝ) / 100000) := abs_c3 h_u_k03 h_u_k23 h_u_d0 (by norm_num)
  have hd12 : |((1236 : ℝ) * u_k03 * u_k23 * u_d2) - ((1236 : ℝ) * (b2 * a2 * d2c))| ≤ ((60681 : ℝ) / 50000) := abs_c3 h_u_k03 h_u_k23 h_u_d2 (by norm_num)
  have hd13 : |((-1272 : ℝ) * u_k23 ^ 2 * u_d2) - ((-1272 : ℝ) * (a2 ^ 2 * d2c))| ≤ ((34 : ℝ) / 25) := abs_c2sq h_u_k23 h_u_d2 (by norm_num)
  have hd14 : |((-206 : ℝ) * u_k23 * u_d0) - ((-206 : ℝ) * (a2 * d2c))| ≤ ((8187 : ℝ) / 100000) := abs_c2 h_u_k23 h_u_d0 (by norm_num)
  have hd15 : |((206 : ℝ) * u_d0) - ((206 : ℝ) * ((11377825 : ℝ) / 16777216))| ≤ ((503 : ℝ) / 20000) := (abs_cmul_diff h_u_d0).trans (by norm_num)
  have hd16 : |((1272 : ℝ) * u_d2) - ((1272 : ℝ) * ((11377825 : ℝ) / 16777216))| ≤ ((1941 : ℝ) / 12500) := (abs_cmul_diff h_u_d2).trans (by norm_num)
  have htot := (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff hd0 hd1) hd2) hd3) hd4) hd5) hd6) hd7) hd8) hd9) hd10) hd11) hd12) hd13) hd14) hd15) hd16)
  have htri := abs_tri_diff htot
  exact htri.trans (by norm_num)

private lemma box2_row1 (δ_k02 : ℝ) (δ_k03 : ℝ) (δ_d0 : ℝ) (δ_d2 : ℝ) (u_k01 : ℝ) (u_k02 : ℝ) (u_k03 : ℝ) (u_k23 : ℝ) (u_d0 : ℝ) (u_d2 : ℝ)
    (hdiff0 : (-6 : ℝ) * δ_k02 ^ 2 * δ_d2 * u_d2 + (-2 : ℝ) * δ_k02 * δ_d0 * δ_d2 * u_k01 + (2 : ℝ) * δ_k02 * δ_d0 * δ_d2 + (-6 : ℝ) * δ_k02 * δ_d2 ^ 2 * u_k02 + (-2 : ℝ) * δ_k02 * δ_d2 ^ 2 * u_k03 + (2 : ℝ) * δ_k02 * u_k01 * u_d0 * u_d2 + (-6 : ℝ) * δ_k02 * u_k02 * u_d2 ^ 2 + (2 : ℝ) * δ_k02 * u_k03 * u_d2 ^ 2 + (2 : ℝ) * δ_k02 * u_d0 * u_d2 + (6 : ℝ) * δ_k03 ^ 2 * δ_d2 * u_d2 + (2 : ℝ) * δ_k03 * δ_d0 * δ_d2 * u_k01 + (-2 : ℝ) * δ_k03 * δ_d0 * δ_d2 + (-2 : ℝ) * δ_k03 * δ_d2 ^ 2 * u_k02 + (-6 : ℝ) * δ_k03 * δ_d2 ^ 2 * u_k03 + (2 : ℝ) * δ_k03 * u_k01 * u_d0 * u_d2 + (2 : ℝ) * δ_k03 * u_k02 * u_d2 ^ 2 + (-6 : ℝ) * δ_k03 * u_k03 * u_d2 ^ 2 + (2 : ℝ) * δ_k03 * u_d0 * u_d2 + (6 : ℝ) * δ_d0 * u_k01 ^ 2 * u_d0 + (-2 : ℝ) * δ_d0 * u_k01 * u_k02 * u_d2 + (-2 : ℝ) * δ_d0 * u_k01 * u_k03 * u_d2 + (2 : ℝ) * δ_d0 * u_k02 * u_d2 + (2 : ℝ) * δ_d0 * u_k03 * u_d2 + (-6 : ℝ) * δ_d0 * u_d0 + (2 : ℝ) * δ_d2 * u_k01 * u_k02 * u_d0 + (-2 : ℝ) * δ_d2 * u_k01 * u_k03 * u_d0 + (-6 : ℝ) * δ_d2 * u_k02 ^ 2 * u_d2 + (2 : ℝ) * δ_d2 * u_k02 * u_d0 + (6 : ℝ) * δ_d2 * u_k03 ^ 2 * u_d2 + (-2 : ℝ) * δ_d2 * u_k03 * u_d0 = 0) (hdiff1 : (-6 : ℝ) * δ_k02 ^ 2 * δ_d0 * u_d0 + (-6 : ℝ) * δ_k02 * δ_d0 ^ 2 * u_k02 + (-2 : ℝ) * δ_k02 * δ_d0 ^ 2 * u_k03 + (-2 : ℝ) * δ_k02 * δ_d0 * δ_d2 * u_k23 + (2 : ℝ) * δ_k02 * δ_d0 * δ_d2 + (-6 : ℝ) * δ_k02 * u_k02 * u_d0 ^ 2 + (2 : ℝ) * δ_k02 * u_k03 * u_d0 ^ 2 + (2 : ℝ) * δ_k02 * u_k23 * u_d0 * u_d2 + (2 : ℝ) * δ_k02 * u_d0 * u_d2 + (6 : ℝ) * δ_k03 ^ 2 * δ_d0 * u_d0 + (2 : ℝ) * δ_k03 * δ_d0 ^ 2 * u_k02 + (6 : ℝ) * δ_k03 * δ_d0 ^ 2 * u_k03 + (-2 : ℝ) * δ_k03 * δ_d0 * δ_d2 * u_k23 + (2 : ℝ) * δ_k03 * δ_d0 * δ_d2 + (-2 : ℝ) * δ_k03 * u_k02 * u_d0 ^ 2 + (6 : ℝ) * δ_k03 * u_k03 * u_d0 ^ 2 + (-2 : ℝ) * δ_k03 * u_k23 * u_d0 * u_d2 + (-2 : ℝ) * δ_k03 * u_d0 * u_d2 + (-6 : ℝ) * δ_d0 * u_k02 ^ 2 * u_d0 + (2 : ℝ) * δ_d0 * u_k02 * u_k23 * u_d2 + (2 : ℝ) * δ_d0 * u_k02 * u_d2 + (6 : ℝ) * δ_d0 * u_k03 ^ 2 * u_d0 + (-2 : ℝ) * δ_d0 * u_k03 * u_k23 * u_d2 + (-2 : ℝ) * δ_d0 * u_k03 * u_d2 + (-2 : ℝ) * δ_d2 * u_k02 * u_k23 * u_d0 + (2 : ℝ) * δ_d2 * u_k02 * u_d0 + (-2 : ℝ) * δ_d2 * u_k03 * u_k23 * u_d0 + (2 : ℝ) * δ_d2 * u_k03 * u_d0 + (6 : ℝ) * δ_d2 * u_k23 ^ 2 * u_d2 + (-6 : ℝ) * δ_d2 * u_d2 = 0) (hdiff2 : ((-1 : ℝ) / 2) * δ_k02 ^ 3 + δ_k02 ^ 2 * δ_d0 * u_d2 + δ_k02 ^ 2 * δ_d2 * u_d0 + (2 : ℝ) * δ_k02 * δ_k03 * δ_d0 * u_d2 + (-2 : ℝ) * δ_k02 * δ_k03 * δ_d2 * u_d0 + -(δ_k02 * δ_d0 ^ 2 * u_k01) + (-3 : ℝ) * δ_k02 * δ_d0 ^ 2 + (2 : ℝ) * δ_k02 * δ_d0 * δ_d2 * u_k02 + (-2 : ℝ) * δ_k02 * δ_d0 * δ_d2 * u_k03 + -(δ_k02 * δ_d2 ^ 2 * u_k23) + (-3 : ℝ) * δ_k02 * δ_d2 ^ 2 + δ_k02 * u_k01 * u_d0 ^ 2 + ((-3 : ℝ) / 2) * δ_k02 * u_k02 ^ 2 + (2 : ℝ) * δ_k02 * u_k02 * u_d0 * u_d2 + (2 : ℝ) * δ_k02 * u_k03 * u_d0 * u_d2 + δ_k02 * u_k23 * u_d2 ^ 2 + (-3 : ℝ) * δ_k02 * u_d0 ^ 2 + (-3 : ℝ) * δ_k02 * u_d2 ^ 2 + ((3 : ℝ) / 2) * δ_k02 + δ_k03 ^ 2 * δ_d0 * u_d2 + δ_k03 ^ 2 * δ_d2 * u_d0 + (3 : ℝ) * δ_k03 * δ_d0 ^ 2 * u_k01 + δ_k03 * δ_d0 ^ 2 + (-3 : ℝ) * δ_k03 * δ_d2 ^ 2 * u_k23 + -(δ_k03 * δ_d2 ^ 2) + (3 : ℝ) * δ_k03 * u_k01 * u_d0 ^ 2 + (-3 : ℝ) * δ_k03 * u_k23 * u_d2 ^ 2 + -(δ_k03 * u_d0 ^ 2) + δ_k03 * u_d2 ^ 2 + (6 : ℝ) * δ_d0 * u_k01 * u_k03 * u_d0 + -(δ_d0 * u_k01 * u_k23 * u_d2) + -(δ_d0 * u_k01 * u_d2) + δ_d0 * u_k02 ^ 2 * u_d2 + (-6 : ℝ) * δ_d0 * u_k02 * u_d0 + -(δ_d0 * u_k03 ^ 2 * u_d2) + δ_d0 * u_k23 * u_d2 + δ_d0 * u_d2 + -(δ_d2 * u_k01 * u_k23 * u_d0) + δ_d2 * u_k01 * u_d0 + δ_d2 * u_k02 ^ 2 * u_d0 + (-6 : ℝ) * δ_d2 * u_k02 * u_d2 + -(δ_d2 * u_k03 ^ 2 * u_d0) + (6 : ℝ) * δ_d2 * u_k03 * u_k23 * u_d2 + -(δ_d2 * u_k23 * u_d0) + δ_d2 * u_d0 = 0) (hdiff3 : δ_k02 ^ 2 * δ_d0 * u_d2 + -(δ_k02 ^ 2 * δ_d2 * u_d0) + (2 : ℝ) * δ_k02 * δ_k03 * δ_d0 * u_d2 + (2 : ℝ) * δ_k02 * δ_k03 * δ_d2 * u_d0 + (3 : ℝ) * δ_k02 * δ_d0 ^ 2 * u_k01 + δ_k02 * δ_d0 ^ 2 + (-3 : ℝ) * δ_k02 * δ_d2 ^ 2 * u_k23 + -(δ_k02 * δ_d2 ^ 2) + (3 : ℝ) * δ_k02 * u_k01 * u_d0 ^ 2 + (-3 : ℝ) * δ_k02 * u_k23 * u_d2 ^ 2 + -(δ_k02 * u_d0 ^ 2) + δ_k02 * u_d2 ^ 2 + ((-1 : ℝ) / 2) * δ_k03 ^ 3 + δ_k03 ^ 2 * δ_d0 * u_d2 + -(δ_k03 ^ 2 * δ_d2 * u_d0) + -(δ_k03 * δ_d0 ^ 2 * u_k01) + (-3 : ℝ) * δ_k03 * δ_d0 ^ 2 + (2 : ℝ) * δ_k03 * δ_d0 * δ_d2 * u_k02 + (-2 : ℝ) * δ_k03 * δ_d0 * δ_d2 * u_k03 + -(δ_k03 * δ_d2 ^ 2 * u_k23) + (-3 : ℝ) * δ_k03 * δ_d2 ^ 2 + δ_k03 * u_k01 * u_d0 ^ 2 + (2 : ℝ) * δ_k03 * u_k02 * u_d0 * u_d2 + ((-3 : ℝ) / 2) * δ_k03 * u_k03 ^ 2 + (2 : ℝ) * δ_k03 * u_k03 * u_d0 * u_d2 + δ_k03 * u_k23 * u_d2 ^ 2 + (-3 : ℝ) * δ_k03 * u_d0 ^ 2 + (-3 : ℝ) * δ_k03 * u_d2 ^ 2 + ((3 : ℝ) / 2) * δ_k03 + (6 : ℝ) * δ_d0 * u_k01 * u_k02 * u_d0 + -(δ_d0 * u_k01 * u_k23 * u_d2) + -(δ_d0 * u_k01 * u_d2) + -(δ_d0 * u_k02 ^ 2 * u_d2) + δ_d0 * u_k03 ^ 2 * u_d2 + (-6 : ℝ) * δ_d0 * u_k03 * u_d0 + δ_d0 * u_k23 * u_d2 + δ_d0 * u_d2 + δ_d2 * u_k01 * u_k23 * u_d0 + -(δ_d2 * u_k01 * u_d0) + δ_d2 * u_k02 ^ 2 * u_d0 + (-6 : ℝ) * δ_d2 * u_k02 * u_k23 * u_d2 + -(δ_d2 * u_k03 ^ 2 * u_d0) + (6 : ℝ) * δ_d2 * u_k03 * u_d2 + δ_d2 * u_k23 * u_d0 + -(δ_d2 * u_d0) = 0) :
    (100 : ℝ) * δ_k03 + (((2328 : ℝ) * δ_k02 * δ_d0 * u_d0 + (-601 : ℝ) * δ_k02 * δ_d0 * u_d2 + (601 : ℝ) * δ_k02 * δ_d2 * u_d0 + (-2328 : ℝ) * δ_k02 * δ_d2 * u_d2 + (-1202 : ℝ) * δ_k03 * δ_d0 * u_d2 + (-1202 : ℝ) * δ_k03 * δ_d2 * u_d0 + (-1803 : ℝ) * δ_d0 ^ 2 * u_k01 + (2328 : ℝ) * δ_d0 ^ 2 * u_k02 + (776 : ℝ) * δ_d0 ^ 2 * u_k03 + (-601 : ℝ) * δ_d0 ^ 2 + (-776 : ℝ) * δ_d0 * δ_d2 * u_k01 + (776 : ℝ) * δ_d0 * δ_d2 * u_k23 + (-2328 : ℝ) * δ_d2 ^ 2 * u_k02 + (-776 : ℝ) * δ_d2 ^ 2 * u_k03 + (1803 : ℝ) * δ_d2 ^ 2 * u_k23 + (601 : ℝ) * δ_d2 ^ 2 + (-1803 : ℝ) * u_k01 * u_d0 ^ 2 + (776 : ℝ) * u_k01 * u_d0 * u_d2 + (2328 : ℝ) * u_k02 * u_d0 ^ 2 + (-2328 : ℝ) * u_k02 * u_d2 ^ 2 + (-776 : ℝ) * u_k03 * u_d0 ^ 2 + (776 : ℝ) * u_k03 * u_d2 ^ 2 + (-776 : ℝ) * u_k23 * u_d0 * u_d2 + (1803 : ℝ) * u_k23 * u_d2 ^ 2 + (601 : ℝ) * u_d0 ^ 2 + (-601 : ℝ) * u_d2 ^ 2) * δ_k02 + (((601 : ℝ) / 2) * δ_k03 ^ 2 + (-2328 : ℝ) * δ_k03 * δ_d0 * u_d0 + (-601 : ℝ) * δ_k03 * δ_d0 * u_d2 + (601 : ℝ) * δ_k03 * δ_d2 * u_d0 + (2328 : ℝ) * δ_k03 * δ_d2 * u_d2 + (601 : ℝ) * δ_d0 ^ 2 * u_k01 + (-776 : ℝ) * δ_d0 ^ 2 * u_k02 + (-2328 : ℝ) * δ_d0 ^ 2 * u_k03 + (1803 : ℝ) * δ_d0 ^ 2 + (776 : ℝ) * δ_d0 * δ_d2 * u_k01 + (-1202 : ℝ) * δ_d0 * δ_d2 * u_k02 + (1202 : ℝ) * δ_d0 * δ_d2 * u_k03 + (776 : ℝ) * δ_d0 * δ_d2 * u_k23 + (-1552 : ℝ) * δ_d0 * δ_d2 + (-776 : ℝ) * δ_d2 ^ 2 * u_k02 + (-2328 : ℝ) * δ_d2 ^ 2 * u_k03 + (601 : ℝ) * δ_d2 ^ 2 * u_k23 + (1803 : ℝ) * δ_d2 ^ 2 + (-601 : ℝ) * u_k01 * u_d0 ^ 2 + (776 : ℝ) * u_k01 * u_d0 * u_d2 + (776 : ℝ) * u_k02 * u_d0 ^ 2 + (-1202 : ℝ) * u_k02 * u_d0 * u_d2 + (776 : ℝ) * u_k02 * u_d2 ^ 2 + ((1803 : ℝ) / 2) * u_k03 ^ 2 + (-2328 : ℝ) * u_k03 * u_d0 ^ 2 + (-1202 : ℝ) * u_k03 * u_d0 * u_d2 + (-2328 : ℝ) * u_k03 * u_d2 ^ 2 + (776 : ℝ) * u_k23 * u_d0 * u_d2 + (-601 : ℝ) * u_k23 * u_d2 ^ 2 + (1803 : ℝ) * u_d0 ^ 2 + (1552 : ℝ) * u_d0 * u_d2 + (1803 : ℝ) * u_d2 ^ 2 + ((-2003 : ℝ) / 2)) * δ_k03 + ((2328 : ℝ) * u_k01 ^ 2 * u_d0 + (-3606 : ℝ) * u_k01 * u_k02 * u_d0 + (-776 : ℝ) * u_k01 * u_k02 * u_d2 + (-776 : ℝ) * u_k01 * u_k03 * u_d2 + (601 : ℝ) * u_k01 * u_k23 * u_d2 + (601 : ℝ) * u_k01 * u_d2 + (2328 : ℝ) * u_k02 ^ 2 * u_d0 + (601 : ℝ) * u_k02 ^ 2 * u_d2 + (-776 : ℝ) * u_k02 * u_k23 * u_d2 + (-2328 : ℝ) * u_k03 ^ 2 * u_d0 + (-601 : ℝ) * u_k03 ^ 2 * u_d2 + (776 : ℝ) * u_k03 * u_k23 * u_d2 + (3606 : ℝ) * u_k03 * u_d0 + (1552 : ℝ) * u_k03 * u_d2 + (-601 : ℝ) * u_k23 * u_d2 + (-2328 : ℝ) * u_d0 + (-601 : ℝ) * u_d2) * δ_d0 + ((776 : ℝ) * u_k01 * u_k02 * u_d0 + (-776 : ℝ) * u_k01 * u_k03 * u_d0 + (-601 : ℝ) * u_k01 * u_k23 * u_d0 + (601 : ℝ) * u_k01 * u_d0 + (-601 : ℝ) * u_k02 ^ 2 * u_d0 + (-2328 : ℝ) * u_k02 ^ 2 * u_d2 + (776 : ℝ) * u_k02 * u_k23 * u_d0 + (3606 : ℝ) * u_k02 * u_k23 * u_d2 + (601 : ℝ) * u_k03 ^ 2 * u_d0 + (2328 : ℝ) * u_k03 ^ 2 * u_d2 + (776 : ℝ) * u_k03 * u_k23 * u_d0 + (-1552 : ℝ) * u_k03 * u_d0 + (-3606 : ℝ) * u_k03 * u_d2 + (-2328 : ℝ) * u_k23 ^ 2 * u_d2 + (-601 : ℝ) * u_k23 * u_d0 + (601 : ℝ) * u_d0 + (2328 : ℝ) * u_d2) * δ_d2) = 0 := by
  linear_combination (388 : ℝ) * hdiff0 + (-388 : ℝ) * hdiff1 + (0 : ℝ) * hdiff2 + (-601 : ℝ) * hdiff3

private lemma box2_hq1_0 (δ_k02 : ℝ) (δ_k03 : ℝ) (δ_d0 : ℝ) (δ_d2 : ℝ) (u_k01 : ℝ) (u_k02 : ℝ) (u_k03 : ℝ) (u_k23 : ℝ) (u_d0 : ℝ) (u_d2 : ℝ)
    (h_δ_k02 : |δ_k02| ≤ ((1 : ℝ) / 4096)) (h_δ_k03 : |δ_k03| ≤ ((1 : ℝ) / 4096)) (h_δ_d0 : |δ_d0| ≤ ((1 : ℝ) / 8192)) (h_δ_d2 : |δ_d2| ≤ ((1 : ℝ) / 8192)) (h_u_k01 : |u_k01 - ((31859589 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_k02 : |u_k02 - ((31859589 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_k03 : |u_k03 - ((7043619 : ℝ) / 4194304)| ≤ ((1 : ℝ) / 4096)) (h_u_k23 : |u_k23 - ((31859589 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_d0 : |u_d0 - ((11377825 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) (h_u_d2 : |u_d2 - ((11377825 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) :
    |(2328 : ℝ) * δ_k02 * δ_d0 * u_d0 + (-601 : ℝ) * δ_k02 * δ_d0 * u_d2 + (601 : ℝ) * δ_k02 * δ_d2 * u_d0 + (-2328 : ℝ) * δ_k02 * δ_d2 * u_d2 + (-1202 : ℝ) * δ_k03 * δ_d0 * u_d2 + (-1202 : ℝ) * δ_k03 * δ_d2 * u_d0 + (-1803 : ℝ) * δ_d0 ^ 2 * u_k01 + (2328 : ℝ) * δ_d0 ^ 2 * u_k02 + (776 : ℝ) * δ_d0 ^ 2 * u_k03 + (-601 : ℝ) * δ_d0 ^ 2 + (-776 : ℝ) * δ_d0 * δ_d2 * u_k01 + (776 : ℝ) * δ_d0 * δ_d2 * u_k23 + (-2328 : ℝ) * δ_d2 ^ 2 * u_k02 + (-776 : ℝ) * δ_d2 ^ 2 * u_k03 + (1803 : ℝ) * δ_d2 ^ 2 * u_k23 + (601 : ℝ) * δ_d2 ^ 2 + (-1803 : ℝ) * u_k01 * u_d0 ^ 2 + (776 : ℝ) * u_k01 * u_d0 * u_d2 + (2328 : ℝ) * u_k02 * u_d0 ^ 2 + (-2328 : ℝ) * u_k02 * u_d2 ^ 2 + (-776 : ℝ) * u_k03 * u_d0 ^ 2 + (776 : ℝ) * u_k03 * u_d2 ^ 2 + (-776 : ℝ) * u_k23 * u_d0 * u_d2 + (1803 : ℝ) * u_k23 * u_d2 ^ 2 + (601 : ℝ) * u_d0 ^ 2 + (-601 : ℝ) * u_d2 ^ 2| ≤ ((24969 : ℝ) / 5000) := by
  have hd0 : |((2328 : ℝ) * δ_k02 * δ_d0 * u_d0) - ((2328 : ℝ) * ((0 : ℝ) * (0 : ℝ) * d2c))| ≤ ((1 : ℝ) / 20000) := abs_c3 (by simpa [sub_zero] using h_δ_k02 : |δ_k02 - 0| ≤ rk) (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_d0 (by norm_num)
  have hd1 : |((-601 : ℝ) * δ_k02 * δ_d0 * u_d2) - ((-601 : ℝ) * ((0 : ℝ) * (0 : ℝ) * d2c))| ≤ ((1 : ℝ) / 50000) := abs_c3 (by simpa [sub_zero] using h_δ_k02 : |δ_k02 - 0| ≤ rk) (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_d2 (by norm_num)
  have hd2 : |((601 : ℝ) * δ_k02 * δ_d2 * u_d0) - ((601 : ℝ) * ((0 : ℝ) * (0 : ℝ) * d2c))| ≤ ((1 : ℝ) / 50000) := abs_c3 (by simpa [sub_zero] using h_δ_k02 : |δ_k02 - 0| ≤ rk) (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) h_u_d0 (by norm_num)
  have hd3 : |((-2328 : ℝ) * δ_k02 * δ_d2 * u_d2) - ((-2328 : ℝ) * ((0 : ℝ) * (0 : ℝ) * d2c))| ≤ ((1 : ℝ) / 20000) := abs_c3 (by simpa [sub_zero] using h_δ_k02 : |δ_k02 - 0| ≤ rk) (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) h_u_d2 (by norm_num)
  have hd4 : |((-1202 : ℝ) * δ_k03 * δ_d0 * u_d2) - ((-1202 : ℝ) * ((0 : ℝ) * (0 : ℝ) * d2c))| ≤ ((3 : ℝ) / 100000) := abs_c3 (by simpa [sub_zero] using h_δ_k03 : |δ_k03 - 0| ≤ rk) (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_d2 (by norm_num)
  have hd5 : |((-1202 : ℝ) * δ_k03 * δ_d2 * u_d0) - ((-1202 : ℝ) * ((0 : ℝ) * (0 : ℝ) * d2c))| ≤ ((3 : ℝ) / 100000) := abs_c3 (by simpa [sub_zero] using h_δ_k03 : |δ_k03 - 0| ≤ rk) (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) h_u_d0 (by norm_num)
  have hd6 : |((-1803 : ℝ) * δ_d0 ^ 2 * u_k01) - ((-1803 : ℝ) * ((0 : ℝ) ^ 2 * a2))| ≤ ((3 : ℝ) / 50000) := abs_c2sq (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_k01 (by norm_num)
  have hd7 : |((2328 : ℝ) * δ_d0 ^ 2 * u_k02) - ((2328 : ℝ) * ((0 : ℝ) ^ 2 * a2))| ≤ ((7 : ℝ) / 100000) := abs_c2sq (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_k02 (by norm_num)
  have hd8 : |((776 : ℝ) * δ_d0 ^ 2 * u_k03) - ((776 : ℝ) * ((0 : ℝ) ^ 2 * b2))| ≤ ((1 : ℝ) / 50000) := abs_c2sq (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_k03 (by norm_num)
  have hd9 : |((-601 : ℝ) * δ_d0 ^ 2) - ((-601 : ℝ) * ((0 : ℝ) ^ 2))| ≤ ((1 : ℝ) / 100000) := abs_csq (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) (by norm_num)
  have hd10 : |((-776 : ℝ) * δ_d0 * δ_d2 * u_k01) - ((-776 : ℝ) * ((0 : ℝ) * (0 : ℝ) * a2))| ≤ ((3 : ℝ) / 100000) := abs_c3 (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) h_u_k01 (by norm_num)
  have hd11 : |((776 : ℝ) * δ_d0 * δ_d2 * u_k23) - ((776 : ℝ) * ((0 : ℝ) * (0 : ℝ) * a2))| ≤ ((3 : ℝ) / 100000) := abs_c3 (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) h_u_k23 (by norm_num)
  have hd12 : |((-2328 : ℝ) * δ_d2 ^ 2 * u_k02) - ((-2328 : ℝ) * ((0 : ℝ) ^ 2 * a2))| ≤ ((7 : ℝ) / 100000) := abs_c2sq (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) h_u_k02 (by norm_num)
  have hd13 : |((-776 : ℝ) * δ_d2 ^ 2 * u_k03) - ((-776 : ℝ) * ((0 : ℝ) ^ 2 * b2))| ≤ ((1 : ℝ) / 50000) := abs_c2sq (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) h_u_k03 (by norm_num)
  have hd14 : |((1803 : ℝ) * δ_d2 ^ 2 * u_k23) - ((1803 : ℝ) * ((0 : ℝ) ^ 2 * a2))| ≤ ((3 : ℝ) / 50000) := abs_c2sq (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) h_u_k23 (by norm_num)
  have hd15 : |((601 : ℝ) * δ_d2 ^ 2) - ((601 : ℝ) * ((0 : ℝ) ^ 2))| ≤ ((1 : ℝ) / 100000) := abs_csq (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) (by norm_num)
  have hd16 : |((-1803 : ℝ) * u_k01 * u_d0 ^ 2) - ((-1803 : ℝ) * (a2 * d2c ^ 2))| ≤ ((38473 : ℝ) / 50000) := abs_cb2 h_u_k01 h_u_d0 (by norm_num)
  have hd17 : |((776 : ℝ) * u_k01 * u_d0 * u_d2) - ((776 : ℝ) * (a2 * d2c * d2c))| ≤ ((33117 : ℝ) / 100000) := abs_c3 h_u_k01 h_u_d0 h_u_d2 (by norm_num)
  have hd18 : |((2328 : ℝ) * u_k02 * u_d0 ^ 2) - ((2328 : ℝ) * (a2 * d2c ^ 2))| ≤ ((99351 : ℝ) / 100000) := abs_cb2 h_u_k02 h_u_d0 (by norm_num)
  have hd19 : |((-2328 : ℝ) * u_k02 * u_d2 ^ 2) - ((-2328 : ℝ) * (a2 * d2c ^ 2))| ≤ ((99351 : ℝ) / 100000) := abs_cb2 h_u_k02 h_u_d2 (by norm_num)
  have hd20 : |((-776 : ℝ) * u_k03 * u_d0 ^ 2) - ((-776 : ℝ) * (b2 * d2c ^ 2))| ≤ ((6059 : ℝ) / 20000) := abs_cb2 h_u_k03 h_u_d0 (by norm_num)
  have hd21 : |((776 : ℝ) * u_k03 * u_d2 ^ 2) - ((776 : ℝ) * (b2 * d2c ^ 2))| ≤ ((6059 : ℝ) / 20000) := abs_cb2 h_u_k03 h_u_d2 (by norm_num)
  have hd22 : |((-776 : ℝ) * u_k23 * u_d0 * u_d2) - ((-776 : ℝ) * (a2 * d2c * d2c))| ≤ ((33117 : ℝ) / 100000) := abs_c3 h_u_k23 h_u_d0 h_u_d2 (by norm_num)
  have hd23 : |((1803 : ℝ) * u_k23 * u_d2 ^ 2) - ((1803 : ℝ) * (a2 * d2c ^ 2))| ≤ ((38473 : ℝ) / 50000) := abs_cb2 h_u_k23 h_u_d2 (by norm_num)
  have hd24 : |((601 : ℝ) * u_d0 ^ 2) - ((601 : ℝ) * (d2c ^ 2))| ≤ ((311 : ℝ) / 3125) := abs_csq h_u_d0 (by norm_num)
  have hd25 : |((-601 : ℝ) * u_d2 ^ 2) - ((-601 : ℝ) * (d2c ^ 2))| ≤ ((311 : ℝ) / 3125) := abs_csq h_u_d2 (by norm_num)
  have htot := (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff hd0 hd1) hd2) hd3) hd4) hd5) hd6) hd7) hd8) hd9) hd10) hd11) hd12) hd13) hd14) hd15) hd16) hd17) hd18) hd19) hd20) hd21) hd22) hd23) hd24) hd25)
  have htri := abs_tri_diff htot
  exact htri.trans (by norm_num)

private lemma box2_hq1_1 (δ_k03 : ℝ) (δ_d0 : ℝ) (δ_d2 : ℝ) (u_k01 : ℝ) (u_k02 : ℝ) (u_k03 : ℝ) (u_k23 : ℝ) (u_d0 : ℝ) (u_d2 : ℝ)
    (h_δ_k03 : |δ_k03| ≤ ((1 : ℝ) / 4096)) (h_δ_d0 : |δ_d0| ≤ ((1 : ℝ) / 8192)) (h_δ_d2 : |δ_d2| ≤ ((1 : ℝ) / 8192)) (h_u_k01 : |u_k01 - ((31859589 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_k02 : |u_k02 - ((31859589 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_k03 : |u_k03 - ((7043619 : ℝ) / 4194304)| ≤ ((1 : ℝ) / 4096)) (h_u_k23 : |u_k23 - ((31859589 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_d0 : |u_d0 - ((11377825 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) (h_u_d2 : |u_d2 - ((11377825 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) :
    |((601 : ℝ) / 2) * δ_k03 ^ 2 + (-2328 : ℝ) * δ_k03 * δ_d0 * u_d0 + (-601 : ℝ) * δ_k03 * δ_d0 * u_d2 + (601 : ℝ) * δ_k03 * δ_d2 * u_d0 + (2328 : ℝ) * δ_k03 * δ_d2 * u_d2 + (601 : ℝ) * δ_d0 ^ 2 * u_k01 + (-776 : ℝ) * δ_d0 ^ 2 * u_k02 + (-2328 : ℝ) * δ_d0 ^ 2 * u_k03 + (1803 : ℝ) * δ_d0 ^ 2 + (776 : ℝ) * δ_d0 * δ_d2 * u_k01 + (-1202 : ℝ) * δ_d0 * δ_d2 * u_k02 + (1202 : ℝ) * δ_d0 * δ_d2 * u_k03 + (776 : ℝ) * δ_d0 * δ_d2 * u_k23 + (-1552 : ℝ) * δ_d0 * δ_d2 + (-776 : ℝ) * δ_d2 ^ 2 * u_k02 + (-2328 : ℝ) * δ_d2 ^ 2 * u_k03 + (601 : ℝ) * δ_d2 ^ 2 * u_k23 + (1803 : ℝ) * δ_d2 ^ 2 + (-601 : ℝ) * u_k01 * u_d0 ^ 2 + (776 : ℝ) * u_k01 * u_d0 * u_d2 + (776 : ℝ) * u_k02 * u_d0 ^ 2 + (-1202 : ℝ) * u_k02 * u_d0 * u_d2 + (776 : ℝ) * u_k02 * u_d2 ^ 2 + ((1803 : ℝ) / 2) * u_k03 ^ 2 + (-2328 : ℝ) * u_k03 * u_d0 ^ 2 + (-1202 : ℝ) * u_k03 * u_d0 * u_d2 + (-2328 : ℝ) * u_k03 * u_d2 ^ 2 + (776 : ℝ) * u_k23 * u_d0 * u_d2 + (-601 : ℝ) * u_k23 * u_d2 ^ 2 + (1803 : ℝ) * u_d0 ^ 2 + (1552 : ℝ) * u_d0 * u_d2 + (1803 : ℝ) * u_d2 ^ 2 + ((-2003 : ℝ) / 2)| ≤ ((7839 : ℝ) / 1250) := by
  have hd0 : |(((601 : ℝ) / 2) * δ_k03 ^ 2) - (((601 : ℝ) / 2) * ((0 : ℝ) ^ 2))| ≤ ((1 : ℝ) / 50000) := abs_csq (by simpa [sub_zero] using h_δ_k03 : |δ_k03 - 0| ≤ rk) (by norm_num)
  have hd1 : |((-2328 : ℝ) * δ_k03 * δ_d0 * u_d0) - ((-2328 : ℝ) * ((0 : ℝ) * (0 : ℝ) * d2c))| ≤ ((1 : ℝ) / 20000) := abs_c3 (by simpa [sub_zero] using h_δ_k03 : |δ_k03 - 0| ≤ rk) (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_d0 (by norm_num)
  have hd2 : |((-601 : ℝ) * δ_k03 * δ_d0 * u_d2) - ((-601 : ℝ) * ((0 : ℝ) * (0 : ℝ) * d2c))| ≤ ((1 : ℝ) / 50000) := abs_c3 (by simpa [sub_zero] using h_δ_k03 : |δ_k03 - 0| ≤ rk) (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_d2 (by norm_num)
  have hd3 : |((601 : ℝ) * δ_k03 * δ_d2 * u_d0) - ((601 : ℝ) * ((0 : ℝ) * (0 : ℝ) * d2c))| ≤ ((1 : ℝ) / 50000) := abs_c3 (by simpa [sub_zero] using h_δ_k03 : |δ_k03 - 0| ≤ rk) (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) h_u_d0 (by norm_num)
  have hd4 : |((2328 : ℝ) * δ_k03 * δ_d2 * u_d2) - ((2328 : ℝ) * ((0 : ℝ) * (0 : ℝ) * d2c))| ≤ ((1 : ℝ) / 20000) := abs_c3 (by simpa [sub_zero] using h_δ_k03 : |δ_k03 - 0| ≤ rk) (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) h_u_d2 (by norm_num)
  have hd5 : |((601 : ℝ) * δ_d0 ^ 2 * u_k01) - ((601 : ℝ) * ((0 : ℝ) ^ 2 * a2))| ≤ ((1 : ℝ) / 50000) := abs_c2sq (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_k01 (by norm_num)
  have hd6 : |((-776 : ℝ) * δ_d0 ^ 2 * u_k02) - ((-776 : ℝ) * ((0 : ℝ) ^ 2 * a2))| ≤ ((3 : ℝ) / 100000) := abs_c2sq (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_k02 (by norm_num)
  have hd7 : |((-2328 : ℝ) * δ_d0 ^ 2 * u_k03) - ((-2328 : ℝ) * ((0 : ℝ) ^ 2 * b2))| ≤ ((3 : ℝ) / 50000) := abs_c2sq (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_k03 (by norm_num)
  have hd8 : |((1803 : ℝ) * δ_d0 ^ 2) - ((1803 : ℝ) * ((0 : ℝ) ^ 2))| ≤ ((3 : ℝ) / 100000) := abs_csq (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) (by norm_num)
  have hd9 : |((776 : ℝ) * δ_d0 * δ_d2 * u_k01) - ((776 : ℝ) * ((0 : ℝ) * (0 : ℝ) * a2))| ≤ ((3 : ℝ) / 100000) := abs_c3 (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) h_u_k01 (by norm_num)
  have hd10 : |((-1202 : ℝ) * δ_d0 * δ_d2 * u_k02) - ((-1202 : ℝ) * ((0 : ℝ) * (0 : ℝ) * a2))| ≤ ((1 : ℝ) / 25000) := abs_c3 (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) h_u_k02 (by norm_num)
  have hd11 : |((1202 : ℝ) * δ_d0 * δ_d2 * u_k03) - ((1202 : ℝ) * ((0 : ℝ) * (0 : ℝ) * b2))| ≤ ((1 : ℝ) / 25000) := abs_c3 (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) h_u_k03 (by norm_num)
  have hd12 : |((776 : ℝ) * δ_d0 * δ_d2 * u_k23) - ((776 : ℝ) * ((0 : ℝ) * (0 : ℝ) * a2))| ≤ ((3 : ℝ) / 100000) := abs_c3 (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) h_u_k23 (by norm_num)
  have hd13 : |((-1552 : ℝ) * δ_d0 * δ_d2) - ((-1552 : ℝ) * ((0 : ℝ) * (0 : ℝ)))| ≤ ((3 : ℝ) / 100000) := abs_c2 (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) (by norm_num)
  have hd14 : |((-776 : ℝ) * δ_d2 ^ 2 * u_k02) - ((-776 : ℝ) * ((0 : ℝ) ^ 2 * a2))| ≤ ((3 : ℝ) / 100000) := abs_c2sq (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) h_u_k02 (by norm_num)
  have hd15 : |((-2328 : ℝ) * δ_d2 ^ 2 * u_k03) - ((-2328 : ℝ) * ((0 : ℝ) ^ 2 * b2))| ≤ ((3 : ℝ) / 50000) := abs_c2sq (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) h_u_k03 (by norm_num)
  have hd16 : |((601 : ℝ) * δ_d2 ^ 2 * u_k23) - ((601 : ℝ) * ((0 : ℝ) ^ 2 * a2))| ≤ ((1 : ℝ) / 50000) := abs_c2sq (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) h_u_k23 (by norm_num)
  have hd17 : |((1803 : ℝ) * δ_d2 ^ 2) - ((1803 : ℝ) * ((0 : ℝ) ^ 2))| ≤ ((3 : ℝ) / 100000) := abs_csq (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) (by norm_num)
  have hd18 : |((-601 : ℝ) * u_k01 * u_d0 ^ 2) - ((-601 : ℝ) * (a2 * d2c ^ 2))| ≤ ((25649 : ℝ) / 100000) := abs_cb2 h_u_k01 h_u_d0 (by norm_num)
  have hd19 : |((776 : ℝ) * u_k01 * u_d0 * u_d2) - ((776 : ℝ) * (a2 * d2c * d2c))| ≤ ((33117 : ℝ) / 100000) := abs_c3 h_u_k01 h_u_d0 h_u_d2 (by norm_num)
  have hd20 : |((776 : ℝ) * u_k02 * u_d0 ^ 2) - ((776 : ℝ) * (a2 * d2c ^ 2))| ≤ ((33117 : ℝ) / 100000) := abs_cb2 h_u_k02 h_u_d0 (by norm_num)
  have hd21 : |((-1202 : ℝ) * u_k02 * u_d0 * u_d2) - ((-1202 : ℝ) * (a2 * d2c * d2c))| ≤ ((25649 : ℝ) / 50000) := abs_c3 h_u_k02 h_u_d0 h_u_d2 (by norm_num)
  have hd22 : |((776 : ℝ) * u_k02 * u_d2 ^ 2) - ((776 : ℝ) * (a2 * d2c ^ 2))| ≤ ((33117 : ℝ) / 100000) := abs_cb2 h_u_k02 h_u_d2 (by norm_num)
  have hd23 : |(((1803 : ℝ) / 2) * u_k03 ^ 2) - (((1803 : ℝ) / 2) * (b2 ^ 2))| ≤ ((9241 : ℝ) / 12500) := abs_csq h_u_k03 (by norm_num)
  have hd24 : |((-2328 : ℝ) * u_k03 * u_d0 ^ 2) - ((-2328 : ℝ) * (b2 * d2c ^ 2))| ≤ ((22721 : ℝ) / 25000) := abs_cb2 h_u_k03 h_u_d0 (by norm_num)
  have hd25 : |((-1202 : ℝ) * u_k03 * u_d0 * u_d2) - ((-1202 : ℝ) * (b2 * d2c * d2c))| ≤ ((23463 : ℝ) / 50000) := abs_c3 h_u_k03 h_u_d0 h_u_d2 (by norm_num)
  have hd26 : |((-2328 : ℝ) * u_k03 * u_d2 ^ 2) - ((-2328 : ℝ) * (b2 * d2c ^ 2))| ≤ ((22721 : ℝ) / 25000) := abs_cb2 h_u_k03 h_u_d2 (by norm_num)
  have hd27 : |((776 : ℝ) * u_k23 * u_d0 * u_d2) - ((776 : ℝ) * (a2 * d2c * d2c))| ≤ ((33117 : ℝ) / 100000) := abs_c3 h_u_k23 h_u_d0 h_u_d2 (by norm_num)
  have hd28 : |((-601 : ℝ) * u_k23 * u_d2 ^ 2) - ((-601 : ℝ) * (a2 * d2c ^ 2))| ≤ ((25649 : ℝ) / 100000) := abs_cb2 h_u_k23 h_u_d2 (by norm_num)
  have hd29 : |((1803 : ℝ) * u_d0 ^ 2) - ((1803 : ℝ) * (d2c ^ 2))| ≤ ((5971 : ℝ) / 20000) := abs_csq h_u_d0 (by norm_num)
  have hd30 : |((1552 : ℝ) * u_d0 * u_d2) - ((1552 : ℝ) * (d2c * d2c))| ≤ ((25699 : ℝ) / 100000) := abs_c2 h_u_d0 h_u_d2 (by norm_num)
  have hd31 : |((1803 : ℝ) * u_d2 ^ 2) - ((1803 : ℝ) * (d2c ^ 2))| ≤ ((5971 : ℝ) / 20000) := abs_csq h_u_d2 (by norm_num)
  have hd32 : |(((-2003 : ℝ) / 2)) - (((-2003 : ℝ) / 2))| ≤ (0 : ℝ) := (by simp : |((-2003 : ℝ) / 2) - ((-2003 : ℝ) / 2)| ≤ 0)
  have htot := (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff hd0 hd1) hd2) hd3) hd4) hd5) hd6) hd7) hd8) hd9) hd10) hd11) hd12) hd13) hd14) hd15) hd16) hd17) hd18) hd19) hd20) hd21) hd22) hd23) hd24) hd25) hd26) hd27) hd28) hd29) hd30) hd31) hd32)
  have htri := abs_tri_diff htot
  exact htri.trans (by norm_num)

private lemma box2_hq1_2 (u_k01 : ℝ) (u_k02 : ℝ) (u_k03 : ℝ) (u_k23 : ℝ) (u_d0 : ℝ) (u_d2 : ℝ)
    (h_u_k01 : |u_k01 - ((31859589 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_k02 : |u_k02 - ((31859589 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_k03 : |u_k03 - ((7043619 : ℝ) / 4194304)| ≤ ((1 : ℝ) / 4096)) (h_u_k23 : |u_k23 - ((31859589 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_d0 : |u_d0 - ((11377825 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) (h_u_d2 : |u_d2 - ((11377825 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) :
    |(2328 : ℝ) * u_k01 ^ 2 * u_d0 + (-3606 : ℝ) * u_k01 * u_k02 * u_d0 + (-776 : ℝ) * u_k01 * u_k02 * u_d2 + (-776 : ℝ) * u_k01 * u_k03 * u_d2 + (601 : ℝ) * u_k01 * u_k23 * u_d2 + (601 : ℝ) * u_k01 * u_d2 + (2328 : ℝ) * u_k02 ^ 2 * u_d0 + (601 : ℝ) * u_k02 ^ 2 * u_d2 + (-776 : ℝ) * u_k02 * u_k23 * u_d2 + (-2328 : ℝ) * u_k03 ^ 2 * u_d0 + (-601 : ℝ) * u_k03 ^ 2 * u_d2 + (776 : ℝ) * u_k03 * u_k23 * u_d2 + (3606 : ℝ) * u_k03 * u_d0 + (1552 : ℝ) * u_k03 * u_d2 + (-601 : ℝ) * u_k23 * u_d2 + (-2328 : ℝ) * u_d0 + (-601 : ℝ) * u_d2| ≤ ((206837 : ℝ) / 10000) := by
  have hd0 : |((2328 : ℝ) * u_k01 ^ 2 * u_d0) - ((2328 : ℝ) * (a2 ^ 2 * d2c))| ≤ ((49781 : ℝ) / 20000) := abs_c2sq h_u_k01 h_u_d0 (by norm_num)
  have hd1 : |((-3606 : ℝ) * u_k01 * u_k02 * u_d0) - ((-3606 : ℝ) * (a2 * a2 * d2c))| ≤ ((192773 : ℝ) / 50000) := abs_c3 h_u_k01 h_u_k02 h_u_d0 (by norm_num)
  have hd2 : |((-776 : ℝ) * u_k01 * u_k02 * u_d2) - ((-776 : ℝ) * (a2 * a2 * d2c))| ≤ ((82969 : ℝ) / 100000) := abs_c3 h_u_k01 h_u_k02 h_u_d2 (by norm_num)
  have hd3 : |((-776 : ℝ) * u_k01 * u_k03 * u_d2) - ((-776 : ℝ) * (a2 * b2 * d2c))| ≤ ((15239 : ℝ) / 20000) := abs_c3 h_u_k01 h_u_k03 h_u_d2 (by norm_num)
  have hd4 : |((601 : ℝ) * u_k01 * u_k23 * u_d2) - ((601 : ℝ) * (a2 * a2 * d2c))| ≤ ((32129 : ℝ) / 50000) := abs_c3 h_u_k01 h_u_k23 h_u_d2 (by norm_num)
  have hd5 : |((601 : ℝ) * u_k01 * u_d2) - ((601 : ℝ) * (a2 * d2c))| ≤ ((4777 : ℝ) / 20000) := abs_c2 h_u_k01 h_u_d2 (by norm_num)
  have hd6 : |((2328 : ℝ) * u_k02 ^ 2 * u_d0) - ((2328 : ℝ) * (a2 ^ 2 * d2c))| ≤ ((49781 : ℝ) / 20000) := abs_c2sq h_u_k02 h_u_d0 (by norm_num)
  have hd7 : |((601 : ℝ) * u_k02 ^ 2 * u_d2) - ((601 : ℝ) * (a2 ^ 2 * d2c))| ≤ ((32129 : ℝ) / 50000) := abs_c2sq h_u_k02 h_u_d2 (by norm_num)
  have hd8 : |((-776 : ℝ) * u_k02 * u_k23 * u_d2) - ((-776 : ℝ) * (a2 * a2 * d2c))| ≤ ((82969 : ℝ) / 100000) := abs_c3 h_u_k02 h_u_k23 h_u_d2 (by norm_num)
  have hd9 : |((-2328 : ℝ) * u_k03 ^ 2 * u_d0) - ((-2328 : ℝ) * (b2 ^ 2 * d2c))| ≤ ((104817 : ℝ) / 50000) := abs_c2sq h_u_k03 h_u_d0 (by norm_num)
  have hd10 : |((-601 : ℝ) * u_k03 ^ 2 * u_d2) - ((-601 : ℝ) * (b2 ^ 2 * d2c))| ≤ ((1353 : ℝ) / 2500) := abs_c2sq h_u_k03 h_u_d2 (by norm_num)
  have hd11 : |((776 : ℝ) * u_k03 * u_k23 * u_d2) - ((776 : ℝ) * (b2 * a2 * d2c))| ≤ ((15239 : ℝ) / 20000) := abs_c3 h_u_k03 h_u_k23 h_u_d2 (by norm_num)
  have hd12 : |((3606 : ℝ) * u_k03 * u_d0) - ((3606 : ℝ) * (b2 * d2c))| ≤ ((133637 : ℝ) / 100000) := abs_c2 h_u_k03 h_u_d0 (by norm_num)
  have hd13 : |((1552 : ℝ) * u_k03 * u_d2) - ((1552 : ℝ) * (b2 * d2c))| ≤ ((57517 : ℝ) / 100000) := abs_c2 h_u_k03 h_u_d2 (by norm_num)
  have hd14 : |((-601 : ℝ) * u_k23 * u_d2) - ((-601 : ℝ) * (a2 * d2c))| ≤ ((4777 : ℝ) / 20000) := abs_c2 h_u_k23 h_u_d2 (by norm_num)
  have hd15 : |((-2328 : ℝ) * u_d0) - ((-2328 : ℝ) * ((11377825 : ℝ) / 16777216))| ≤ ((14209 : ℝ) / 50000) := (abs_cmul_diff h_u_d0).trans (by norm_num)
  have hd16 : |((-601 : ℝ) * u_d2) - ((-601 : ℝ) * ((11377825 : ℝ) / 16777216))| ≤ ((7337 : ℝ) / 100000) := (abs_cmul_diff h_u_d2).trans (by norm_num)
  have htot := (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff hd0 hd1) hd2) hd3) hd4) hd5) hd6) hd7) hd8) hd9) hd10) hd11) hd12) hd13) hd14) hd15) hd16)
  have htri := abs_tri_diff htot
  exact htri.trans (by norm_num)

private lemma box2_hq1_3 (u_k01 : ℝ) (u_k02 : ℝ) (u_k03 : ℝ) (u_k23 : ℝ) (u_d0 : ℝ) (u_d2 : ℝ)
    (h_u_k01 : |u_k01 - ((31859589 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_k02 : |u_k02 - ((31859589 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_k03 : |u_k03 - ((7043619 : ℝ) / 4194304)| ≤ ((1 : ℝ) / 4096)) (h_u_k23 : |u_k23 - ((31859589 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_d0 : |u_d0 - ((11377825 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) (h_u_d2 : |u_d2 - ((11377825 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) :
    |(776 : ℝ) * u_k01 * u_k02 * u_d0 + (-776 : ℝ) * u_k01 * u_k03 * u_d0 + (-601 : ℝ) * u_k01 * u_k23 * u_d0 + (601 : ℝ) * u_k01 * u_d0 + (-601 : ℝ) * u_k02 ^ 2 * u_d0 + (-2328 : ℝ) * u_k02 ^ 2 * u_d2 + (776 : ℝ) * u_k02 * u_k23 * u_d0 + (3606 : ℝ) * u_k02 * u_k23 * u_d2 + (601 : ℝ) * u_k03 ^ 2 * u_d0 + (2328 : ℝ) * u_k03 ^ 2 * u_d2 + (776 : ℝ) * u_k03 * u_k23 * u_d0 + (-1552 : ℝ) * u_k03 * u_d0 + (-3606 : ℝ) * u_k03 * u_d2 + (-2328 : ℝ) * u_k23 ^ 2 * u_d2 + (-601 : ℝ) * u_k23 * u_d0 + (601 : ℝ) * u_d0 + (2328 : ℝ) * u_d2| ≤ ((206837 : ℝ) / 10000) := by
  have hd0 : |((776 : ℝ) * u_k01 * u_k02 * u_d0) - ((776 : ℝ) * (a2 * a2 * d2c))| ≤ ((82969 : ℝ) / 100000) := abs_c3 h_u_k01 h_u_k02 h_u_d0 (by norm_num)
  have hd1 : |((-776 : ℝ) * u_k01 * u_k03 * u_d0) - ((-776 : ℝ) * (a2 * b2 * d2c))| ≤ ((15239 : ℝ) / 20000) := abs_c3 h_u_k01 h_u_k03 h_u_d0 (by norm_num)
  have hd2 : |((-601 : ℝ) * u_k01 * u_k23 * u_d0) - ((-601 : ℝ) * (a2 * a2 * d2c))| ≤ ((32129 : ℝ) / 50000) := abs_c3 h_u_k01 h_u_k23 h_u_d0 (by norm_num)
  have hd3 : |((601 : ℝ) * u_k01 * u_d0) - ((601 : ℝ) * (a2 * d2c))| ≤ ((4777 : ℝ) / 20000) := abs_c2 h_u_k01 h_u_d0 (by norm_num)
  have hd4 : |((-601 : ℝ) * u_k02 ^ 2 * u_d0) - ((-601 : ℝ) * (a2 ^ 2 * d2c))| ≤ ((32129 : ℝ) / 50000) := abs_c2sq h_u_k02 h_u_d0 (by norm_num)
  have hd5 : |((-2328 : ℝ) * u_k02 ^ 2 * u_d2) - ((-2328 : ℝ) * (a2 ^ 2 * d2c))| ≤ ((49781 : ℝ) / 20000) := abs_c2sq h_u_k02 h_u_d2 (by norm_num)
  have hd6 : |((776 : ℝ) * u_k02 * u_k23 * u_d0) - ((776 : ℝ) * (a2 * a2 * d2c))| ≤ ((82969 : ℝ) / 100000) := abs_c3 h_u_k02 h_u_k23 h_u_d0 (by norm_num)
  have hd7 : |((3606 : ℝ) * u_k02 * u_k23 * u_d2) - ((3606 : ℝ) * (a2 * a2 * d2c))| ≤ ((192773 : ℝ) / 50000) := abs_c3 h_u_k02 h_u_k23 h_u_d2 (by norm_num)
  have hd8 : |((601 : ℝ) * u_k03 ^ 2 * u_d0) - ((601 : ℝ) * (b2 ^ 2 * d2c))| ≤ ((1353 : ℝ) / 2500) := abs_c2sq h_u_k03 h_u_d0 (by norm_num)
  have hd9 : |((2328 : ℝ) * u_k03 ^ 2 * u_d2) - ((2328 : ℝ) * (b2 ^ 2 * d2c))| ≤ ((104817 : ℝ) / 50000) := abs_c2sq h_u_k03 h_u_d2 (by norm_num)
  have hd10 : |((776 : ℝ) * u_k03 * u_k23 * u_d0) - ((776 : ℝ) * (b2 * a2 * d2c))| ≤ ((15239 : ℝ) / 20000) := abs_c3 h_u_k03 h_u_k23 h_u_d0 (by norm_num)
  have hd11 : |((-1552 : ℝ) * u_k03 * u_d0) - ((-1552 : ℝ) * (b2 * d2c))| ≤ ((57517 : ℝ) / 100000) := abs_c2 h_u_k03 h_u_d0 (by norm_num)
  have hd12 : |((-3606 : ℝ) * u_k03 * u_d2) - ((-3606 : ℝ) * (b2 * d2c))| ≤ ((133637 : ℝ) / 100000) := abs_c2 h_u_k03 h_u_d2 (by norm_num)
  have hd13 : |((-2328 : ℝ) * u_k23 ^ 2 * u_d2) - ((-2328 : ℝ) * (a2 ^ 2 * d2c))| ≤ ((49781 : ℝ) / 20000) := abs_c2sq h_u_k23 h_u_d2 (by norm_num)
  have hd14 : |((-601 : ℝ) * u_k23 * u_d0) - ((-601 : ℝ) * (a2 * d2c))| ≤ ((4777 : ℝ) / 20000) := abs_c2 h_u_k23 h_u_d0 (by norm_num)
  have hd15 : |((601 : ℝ) * u_d0) - ((601 : ℝ) * ((11377825 : ℝ) / 16777216))| ≤ ((7337 : ℝ) / 100000) := (abs_cmul_diff h_u_d0).trans (by norm_num)
  have hd16 : |((2328 : ℝ) * u_d2) - ((2328 : ℝ) * ((11377825 : ℝ) / 16777216))| ≤ ((14209 : ℝ) / 50000) := (abs_cmul_diff h_u_d2).trans (by norm_num)
  have htot := (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff hd0 hd1) hd2) hd3) hd4) hd5) hd6) hd7) hd8) hd9) hd10) hd11) hd12) hd13) hd14) hd15) hd16)
  have htri := abs_tri_diff htot
  exact htri.trans (by norm_num)

private lemma box2_row2 (δ_k02 : ℝ) (δ_k03 : ℝ) (δ_d0 : ℝ) (δ_d2 : ℝ) (u_k01 : ℝ) (u_k02 : ℝ) (u_k03 : ℝ) (u_k23 : ℝ) (u_d0 : ℝ) (u_d2 : ℝ)
    (hdiff0 : (-6 : ℝ) * δ_k02 ^ 2 * δ_d2 * u_d2 + (-2 : ℝ) * δ_k02 * δ_d0 * δ_d2 * u_k01 + (2 : ℝ) * δ_k02 * δ_d0 * δ_d2 + (-6 : ℝ) * δ_k02 * δ_d2 ^ 2 * u_k02 + (-2 : ℝ) * δ_k02 * δ_d2 ^ 2 * u_k03 + (2 : ℝ) * δ_k02 * u_k01 * u_d0 * u_d2 + (-6 : ℝ) * δ_k02 * u_k02 * u_d2 ^ 2 + (2 : ℝ) * δ_k02 * u_k03 * u_d2 ^ 2 + (2 : ℝ) * δ_k02 * u_d0 * u_d2 + (6 : ℝ) * δ_k03 ^ 2 * δ_d2 * u_d2 + (2 : ℝ) * δ_k03 * δ_d0 * δ_d2 * u_k01 + (-2 : ℝ) * δ_k03 * δ_d0 * δ_d2 + (-2 : ℝ) * δ_k03 * δ_d2 ^ 2 * u_k02 + (-6 : ℝ) * δ_k03 * δ_d2 ^ 2 * u_k03 + (2 : ℝ) * δ_k03 * u_k01 * u_d0 * u_d2 + (2 : ℝ) * δ_k03 * u_k02 * u_d2 ^ 2 + (-6 : ℝ) * δ_k03 * u_k03 * u_d2 ^ 2 + (2 : ℝ) * δ_k03 * u_d0 * u_d2 + (6 : ℝ) * δ_d0 * u_k01 ^ 2 * u_d0 + (-2 : ℝ) * δ_d0 * u_k01 * u_k02 * u_d2 + (-2 : ℝ) * δ_d0 * u_k01 * u_k03 * u_d2 + (2 : ℝ) * δ_d0 * u_k02 * u_d2 + (2 : ℝ) * δ_d0 * u_k03 * u_d2 + (-6 : ℝ) * δ_d0 * u_d0 + (2 : ℝ) * δ_d2 * u_k01 * u_k02 * u_d0 + (-2 : ℝ) * δ_d2 * u_k01 * u_k03 * u_d0 + (-6 : ℝ) * δ_d2 * u_k02 ^ 2 * u_d2 + (2 : ℝ) * δ_d2 * u_k02 * u_d0 + (6 : ℝ) * δ_d2 * u_k03 ^ 2 * u_d2 + (-2 : ℝ) * δ_d2 * u_k03 * u_d0 = 0) (hdiff1 : (-6 : ℝ) * δ_k02 ^ 2 * δ_d0 * u_d0 + (-6 : ℝ) * δ_k02 * δ_d0 ^ 2 * u_k02 + (-2 : ℝ) * δ_k02 * δ_d0 ^ 2 * u_k03 + (-2 : ℝ) * δ_k02 * δ_d0 * δ_d2 * u_k23 + (2 : ℝ) * δ_k02 * δ_d0 * δ_d2 + (-6 : ℝ) * δ_k02 * u_k02 * u_d0 ^ 2 + (2 : ℝ) * δ_k02 * u_k03 * u_d0 ^ 2 + (2 : ℝ) * δ_k02 * u_k23 * u_d0 * u_d2 + (2 : ℝ) * δ_k02 * u_d0 * u_d2 + (6 : ℝ) * δ_k03 ^ 2 * δ_d0 * u_d0 + (2 : ℝ) * δ_k03 * δ_d0 ^ 2 * u_k02 + (6 : ℝ) * δ_k03 * δ_d0 ^ 2 * u_k03 + (-2 : ℝ) * δ_k03 * δ_d0 * δ_d2 * u_k23 + (2 : ℝ) * δ_k03 * δ_d0 * δ_d2 + (-2 : ℝ) * δ_k03 * u_k02 * u_d0 ^ 2 + (6 : ℝ) * δ_k03 * u_k03 * u_d0 ^ 2 + (-2 : ℝ) * δ_k03 * u_k23 * u_d0 * u_d2 + (-2 : ℝ) * δ_k03 * u_d0 * u_d2 + (-6 : ℝ) * δ_d0 * u_k02 ^ 2 * u_d0 + (2 : ℝ) * δ_d0 * u_k02 * u_k23 * u_d2 + (2 : ℝ) * δ_d0 * u_k02 * u_d2 + (6 : ℝ) * δ_d0 * u_k03 ^ 2 * u_d0 + (-2 : ℝ) * δ_d0 * u_k03 * u_k23 * u_d2 + (-2 : ℝ) * δ_d0 * u_k03 * u_d2 + (-2 : ℝ) * δ_d2 * u_k02 * u_k23 * u_d0 + (2 : ℝ) * δ_d2 * u_k02 * u_d0 + (-2 : ℝ) * δ_d2 * u_k03 * u_k23 * u_d0 + (2 : ℝ) * δ_d2 * u_k03 * u_d0 + (6 : ℝ) * δ_d2 * u_k23 ^ 2 * u_d2 + (-6 : ℝ) * δ_d2 * u_d2 = 0) (hdiff2 : ((-1 : ℝ) / 2) * δ_k02 ^ 3 + δ_k02 ^ 2 * δ_d0 * u_d2 + δ_k02 ^ 2 * δ_d2 * u_d0 + (2 : ℝ) * δ_k02 * δ_k03 * δ_d0 * u_d2 + (-2 : ℝ) * δ_k02 * δ_k03 * δ_d2 * u_d0 + -(δ_k02 * δ_d0 ^ 2 * u_k01) + (-3 : ℝ) * δ_k02 * δ_d0 ^ 2 + (2 : ℝ) * δ_k02 * δ_d0 * δ_d2 * u_k02 + (-2 : ℝ) * δ_k02 * δ_d0 * δ_d2 * u_k03 + -(δ_k02 * δ_d2 ^ 2 * u_k23) + (-3 : ℝ) * δ_k02 * δ_d2 ^ 2 + δ_k02 * u_k01 * u_d0 ^ 2 + ((-3 : ℝ) / 2) * δ_k02 * u_k02 ^ 2 + (2 : ℝ) * δ_k02 * u_k02 * u_d0 * u_d2 + (2 : ℝ) * δ_k02 * u_k03 * u_d0 * u_d2 + δ_k02 * u_k23 * u_d2 ^ 2 + (-3 : ℝ) * δ_k02 * u_d0 ^ 2 + (-3 : ℝ) * δ_k02 * u_d2 ^ 2 + ((3 : ℝ) / 2) * δ_k02 + δ_k03 ^ 2 * δ_d0 * u_d2 + δ_k03 ^ 2 * δ_d2 * u_d0 + (3 : ℝ) * δ_k03 * δ_d0 ^ 2 * u_k01 + δ_k03 * δ_d0 ^ 2 + (-3 : ℝ) * δ_k03 * δ_d2 ^ 2 * u_k23 + -(δ_k03 * δ_d2 ^ 2) + (3 : ℝ) * δ_k03 * u_k01 * u_d0 ^ 2 + (-3 : ℝ) * δ_k03 * u_k23 * u_d2 ^ 2 + -(δ_k03 * u_d0 ^ 2) + δ_k03 * u_d2 ^ 2 + (6 : ℝ) * δ_d0 * u_k01 * u_k03 * u_d0 + -(δ_d0 * u_k01 * u_k23 * u_d2) + -(δ_d0 * u_k01 * u_d2) + δ_d0 * u_k02 ^ 2 * u_d2 + (-6 : ℝ) * δ_d0 * u_k02 * u_d0 + -(δ_d0 * u_k03 ^ 2 * u_d2) + δ_d0 * u_k23 * u_d2 + δ_d0 * u_d2 + -(δ_d2 * u_k01 * u_k23 * u_d0) + δ_d2 * u_k01 * u_d0 + δ_d2 * u_k02 ^ 2 * u_d0 + (-6 : ℝ) * δ_d2 * u_k02 * u_d2 + -(δ_d2 * u_k03 ^ 2 * u_d0) + (6 : ℝ) * δ_d2 * u_k03 * u_k23 * u_d2 + -(δ_d2 * u_k23 * u_d0) + δ_d2 * u_d0 = 0) (hdiff3 : δ_k02 ^ 2 * δ_d0 * u_d2 + -(δ_k02 ^ 2 * δ_d2 * u_d0) + (2 : ℝ) * δ_k02 * δ_k03 * δ_d0 * u_d2 + (2 : ℝ) * δ_k02 * δ_k03 * δ_d2 * u_d0 + (3 : ℝ) * δ_k02 * δ_d0 ^ 2 * u_k01 + δ_k02 * δ_d0 ^ 2 + (-3 : ℝ) * δ_k02 * δ_d2 ^ 2 * u_k23 + -(δ_k02 * δ_d2 ^ 2) + (3 : ℝ) * δ_k02 * u_k01 * u_d0 ^ 2 + (-3 : ℝ) * δ_k02 * u_k23 * u_d2 ^ 2 + -(δ_k02 * u_d0 ^ 2) + δ_k02 * u_d2 ^ 2 + ((-1 : ℝ) / 2) * δ_k03 ^ 3 + δ_k03 ^ 2 * δ_d0 * u_d2 + -(δ_k03 ^ 2 * δ_d2 * u_d0) + -(δ_k03 * δ_d0 ^ 2 * u_k01) + (-3 : ℝ) * δ_k03 * δ_d0 ^ 2 + (2 : ℝ) * δ_k03 * δ_d0 * δ_d2 * u_k02 + (-2 : ℝ) * δ_k03 * δ_d0 * δ_d2 * u_k03 + -(δ_k03 * δ_d2 ^ 2 * u_k23) + (-3 : ℝ) * δ_k03 * δ_d2 ^ 2 + δ_k03 * u_k01 * u_d0 ^ 2 + (2 : ℝ) * δ_k03 * u_k02 * u_d0 * u_d2 + ((-3 : ℝ) / 2) * δ_k03 * u_k03 ^ 2 + (2 : ℝ) * δ_k03 * u_k03 * u_d0 * u_d2 + δ_k03 * u_k23 * u_d2 ^ 2 + (-3 : ℝ) * δ_k03 * u_d0 ^ 2 + (-3 : ℝ) * δ_k03 * u_d2 ^ 2 + ((3 : ℝ) / 2) * δ_k03 + (6 : ℝ) * δ_d0 * u_k01 * u_k02 * u_d0 + -(δ_d0 * u_k01 * u_k23 * u_d2) + -(δ_d0 * u_k01 * u_d2) + -(δ_d0 * u_k02 ^ 2 * u_d2) + δ_d0 * u_k03 ^ 2 * u_d2 + (-6 : ℝ) * δ_d0 * u_k03 * u_d0 + δ_d0 * u_k23 * u_d2 + δ_d0 * u_d2 + δ_d2 * u_k01 * u_k23 * u_d0 + -(δ_d2 * u_k01 * u_d0) + δ_d2 * u_k02 ^ 2 * u_d0 + (-6 : ℝ) * δ_d2 * u_k02 * u_k23 * u_d2 + -(δ_d2 * u_k03 ^ 2 * u_d0) + (6 : ℝ) * δ_d2 * u_k03 * u_d2 + δ_d2 * u_k23 * u_d0 + -(δ_d2 * u_d0) = 0) :
    (100 : ℝ) * δ_d0 + (((-27 : ℝ) * δ_k02 ^ 2 + (354 : ℝ) * δ_k02 * δ_d0 * u_d0 + (39 : ℝ) * δ_k02 * δ_d0 * u_d2 + (69 : ℝ) * δ_k02 * δ_d2 * u_d0 + (162 : ℝ) * δ_k02 * δ_d2 * u_d2 + (78 : ℝ) * δ_k03 * δ_d0 * u_d2 + (-138 : ℝ) * δ_k03 * δ_d2 * u_d0 + (-99 : ℝ) * δ_d0 ^ 2 * u_k01 + (354 : ℝ) * δ_d0 ^ 2 * u_k02 + (118 : ℝ) * δ_d0 ^ 2 * u_k03 + (-177 : ℝ) * δ_d0 ^ 2 + (54 : ℝ) * δ_d0 * δ_d2 * u_k01 + (108 : ℝ) * δ_d0 * δ_d2 * u_k02 + (-108 : ℝ) * δ_d0 * δ_d2 * u_k03 + (118 : ℝ) * δ_d0 * δ_d2 * u_k23 + (-172 : ℝ) * δ_d0 * δ_d2 + (162 : ℝ) * δ_d2 ^ 2 * u_k02 + (54 : ℝ) * δ_d2 ^ 2 * u_k03 + (-9 : ℝ) * δ_d2 ^ 2 * u_k23 + (-147 : ℝ) * δ_d2 ^ 2 + (9 : ℝ) * u_k01 * u_d0 ^ 2 + (-54 : ℝ) * u_k01 * u_d0 * u_d2 + (-81 : ℝ) * u_k02 ^ 2 + (354 : ℝ) * u_k02 * u_d0 ^ 2 + (108 : ℝ) * u_k02 * u_d0 * u_d2 + (162 : ℝ) * u_k02 * u_d2 ^ 2 + (-118 : ℝ) * u_k03 * u_d0 ^ 2 + (108 : ℝ) * u_k03 * u_d0 * u_d2 + (-54 : ℝ) * u_k03 * u_d2 ^ 2 + (-118 : ℝ) * u_k23 * u_d0 * u_d2 + (99 : ℝ) * u_k23 * u_d2 ^ 2 + (-147 : ℝ) * u_d0 ^ 2 + (-172 : ℝ) * u_d0 * u_d2 + (-177 : ℝ) * u_d2 ^ 2 + (81 : ℝ)) * δ_k02 + (((15 : ℝ) / 2) * δ_k03 ^ 2 + (-354 : ℝ) * δ_k03 * δ_d0 * u_d0 + (39 : ℝ) * δ_k03 * δ_d0 * u_d2 + (69 : ℝ) * δ_k03 * δ_d2 * u_d0 + (-162 : ℝ) * δ_k03 * δ_d2 * u_d2 + (177 : ℝ) * δ_d0 ^ 2 * u_k01 + (-118 : ℝ) * δ_d0 ^ 2 * u_k02 + (-354 : ℝ) * δ_d0 ^ 2 * u_k03 + (99 : ℝ) * δ_d0 ^ 2 + (-54 : ℝ) * δ_d0 * δ_d2 * u_k01 + (-30 : ℝ) * δ_d0 * δ_d2 * u_k02 + (30 : ℝ) * δ_d0 * δ_d2 * u_k03 + (118 : ℝ) * δ_d0 * δ_d2 * u_k23 + (-64 : ℝ) * δ_d0 * δ_d2 + (54 : ℝ) * δ_d2 ^ 2 * u_k02 + (162 : ℝ) * δ_d2 ^ 2 * u_k03 + (-147 : ℝ) * δ_d2 ^ 2 * u_k23 + (-9 : ℝ) * δ_d2 ^ 2 + (147 : ℝ) * u_k01 * u_d0 ^ 2 + (-54 : ℝ) * u_k01 * u_d0 * u_d2 + (118 : ℝ) * u_k02 * u_d0 ^ 2 + (-30 : ℝ) * u_k02 * u_d0 * u_d2 + (-54 : ℝ) * u_k02 * u_d2 ^ 2 + ((45 : ℝ) / 2) * u_k03 ^ 2 + (-354 : ℝ) * u_k03 * u_d0 ^ 2 + (-30 : ℝ) * u_k03 * u_d0 * u_d2 + (162 : ℝ) * u_k03 * u_d2 ^ 2 + (118 : ℝ) * u_k23 * u_d0 * u_d2 + (-177 : ℝ) * u_k23 * u_d2 ^ 2 + (-9 : ℝ) * u_d0 ^ 2 + (64 : ℝ) * u_d0 * u_d2 + (99 : ℝ) * u_d2 ^ 2 + ((-45 : ℝ) / 2)) * δ_k03 + ((-162 : ℝ) * u_k01 ^ 2 * u_d0 + (-90 : ℝ) * u_k01 * u_k02 * u_d0 + (54 : ℝ) * u_k01 * u_k02 * u_d2 + (324 : ℝ) * u_k01 * u_k03 * u_d0 + (54 : ℝ) * u_k01 * u_k03 * u_d2 + (-39 : ℝ) * u_k01 * u_k23 * u_d2 + (-39 : ℝ) * u_k01 * u_d2 + (354 : ℝ) * u_k02 ^ 2 * u_d0 + (69 : ℝ) * u_k02 ^ 2 * u_d2 + (-118 : ℝ) * u_k02 * u_k23 * u_d2 + (-324 : ℝ) * u_k02 * u_d0 + (-172 : ℝ) * u_k02 * u_d2 + (-354 : ℝ) * u_k03 ^ 2 * u_d0 + (-69 : ℝ) * u_k03 ^ 2 * u_d2 + (118 : ℝ) * u_k03 * u_k23 * u_d2 + (90 : ℝ) * u_k03 * u_d0 + (64 : ℝ) * u_k03 * u_d2 + (39 : ℝ) * u_k23 * u_d2 + (162 : ℝ) * u_d0 + (39 : ℝ) * u_d2 + (-100 : ℝ)) * δ_d0 + ((-54 : ℝ) * u_k01 * u_k02 * u_d0 + (54 : ℝ) * u_k01 * u_k03 * u_d0 + (-69 : ℝ) * u_k01 * u_k23 * u_d0 + (69 : ℝ) * u_k01 * u_d0 + (39 : ℝ) * u_k02 ^ 2 * u_d0 + (162 : ℝ) * u_k02 ^ 2 * u_d2 + (118 : ℝ) * u_k02 * u_k23 * u_d0 + (90 : ℝ) * u_k02 * u_k23 * u_d2 + (-172 : ℝ) * u_k02 * u_d0 + (-324 : ℝ) * u_k02 * u_d2 + (-39 : ℝ) * u_k03 ^ 2 * u_d0 + (-162 : ℝ) * u_k03 ^ 2 * u_d2 + (118 : ℝ) * u_k03 * u_k23 * u_d0 + (324 : ℝ) * u_k03 * u_k23 * u_d2 + (-64 : ℝ) * u_k03 * u_d0 + (-90 : ℝ) * u_k03 * u_d2 + (-354 : ℝ) * u_k23 ^ 2 * u_d2 + (-69 : ℝ) * u_k23 * u_d0 + (69 : ℝ) * u_d0 + (354 : ℝ) * u_d2) * δ_d2) = 0 := by
  linear_combination (-27 : ℝ) * hdiff0 + (-59 : ℝ) * hdiff1 + (54 : ℝ) * hdiff2 + (-15 : ℝ) * hdiff3

private lemma box2_hq2_0 (δ_k02 : ℝ) (δ_k03 : ℝ) (δ_d0 : ℝ) (δ_d2 : ℝ) (u_k01 : ℝ) (u_k02 : ℝ) (u_k03 : ℝ) (u_k23 : ℝ) (u_d0 : ℝ) (u_d2 : ℝ)
    (h_δ_k02 : |δ_k02| ≤ ((1 : ℝ) / 4096)) (h_δ_k03 : |δ_k03| ≤ ((1 : ℝ) / 4096)) (h_δ_d0 : |δ_d0| ≤ ((1 : ℝ) / 8192)) (h_δ_d2 : |δ_d2| ≤ ((1 : ℝ) / 8192)) (h_u_k01 : |u_k01 - ((31859589 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_k02 : |u_k02 - ((31859589 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_k03 : |u_k03 - ((7043619 : ℝ) / 4194304)| ≤ ((1 : ℝ) / 4096)) (h_u_k23 : |u_k23 - ((31859589 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_d0 : |u_d0 - ((11377825 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) (h_u_d2 : |u_d2 - ((11377825 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) :
    |(-27 : ℝ) * δ_k02 ^ 2 + (354 : ℝ) * δ_k02 * δ_d0 * u_d0 + (39 : ℝ) * δ_k02 * δ_d0 * u_d2 + (69 : ℝ) * δ_k02 * δ_d2 * u_d0 + (162 : ℝ) * δ_k02 * δ_d2 * u_d2 + (78 : ℝ) * δ_k03 * δ_d0 * u_d2 + (-138 : ℝ) * δ_k03 * δ_d2 * u_d0 + (-99 : ℝ) * δ_d0 ^ 2 * u_k01 + (354 : ℝ) * δ_d0 ^ 2 * u_k02 + (118 : ℝ) * δ_d0 ^ 2 * u_k03 + (-177 : ℝ) * δ_d0 ^ 2 + (54 : ℝ) * δ_d0 * δ_d2 * u_k01 + (108 : ℝ) * δ_d0 * δ_d2 * u_k02 + (-108 : ℝ) * δ_d0 * δ_d2 * u_k03 + (118 : ℝ) * δ_d0 * δ_d2 * u_k23 + (-172 : ℝ) * δ_d0 * δ_d2 + (162 : ℝ) * δ_d2 ^ 2 * u_k02 + (54 : ℝ) * δ_d2 ^ 2 * u_k03 + (-9 : ℝ) * δ_d2 ^ 2 * u_k23 + (-147 : ℝ) * δ_d2 ^ 2 + (9 : ℝ) * u_k01 * u_d0 ^ 2 + (-54 : ℝ) * u_k01 * u_d0 * u_d2 + (-81 : ℝ) * u_k02 ^ 2 + (354 : ℝ) * u_k02 * u_d0 ^ 2 + (108 : ℝ) * u_k02 * u_d0 * u_d2 + (162 : ℝ) * u_k02 * u_d2 ^ 2 + (-118 : ℝ) * u_k03 * u_d0 ^ 2 + (108 : ℝ) * u_k03 * u_d0 * u_d2 + (-54 : ℝ) * u_k03 * u_d2 ^ 2 + (-118 : ℝ) * u_k23 * u_d0 * u_d2 + (99 : ℝ) * u_k23 * u_d2 ^ 2 + (-147 : ℝ) * u_d0 ^ 2 + (-172 : ℝ) * u_d0 * u_d2 + (-177 : ℝ) * u_d2 ^ 2 + (81 : ℝ)| ≤ ((5479 : ℝ) / 5000) := by
  have hd0 : |((-27 : ℝ) * δ_k02 ^ 2) - ((-27 : ℝ) * ((0 : ℝ) ^ 2))| ≤ ((1 : ℝ) / 100000) := abs_csq (by simpa [sub_zero] using h_δ_k02 : |δ_k02 - 0| ≤ rk) (by norm_num)
  have hd1 : |((354 : ℝ) * δ_k02 * δ_d0 * u_d0) - ((354 : ℝ) * ((0 : ℝ) * (0 : ℝ) * d2c))| ≤ ((1 : ℝ) / 100000) := abs_c3 (by simpa [sub_zero] using h_δ_k02 : |δ_k02 - 0| ≤ rk) (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_d0 (by norm_num)
  have hd2 : |((39 : ℝ) * δ_k02 * δ_d0 * u_d2) - ((39 : ℝ) * ((0 : ℝ) * (0 : ℝ) * d2c))| ≤ ((1 : ℝ) / 100000) := abs_c3 (by simpa [sub_zero] using h_δ_k02 : |δ_k02 - 0| ≤ rk) (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_d2 (by norm_num)
  have hd3 : |((69 : ℝ) * δ_k02 * δ_d2 * u_d0) - ((69 : ℝ) * ((0 : ℝ) * (0 : ℝ) * d2c))| ≤ ((1 : ℝ) / 100000) := abs_c3 (by simpa [sub_zero] using h_δ_k02 : |δ_k02 - 0| ≤ rk) (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) h_u_d0 (by norm_num)
  have hd4 : |((162 : ℝ) * δ_k02 * δ_d2 * u_d2) - ((162 : ℝ) * ((0 : ℝ) * (0 : ℝ) * d2c))| ≤ ((1 : ℝ) / 100000) := abs_c3 (by simpa [sub_zero] using h_δ_k02 : |δ_k02 - 0| ≤ rk) (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) h_u_d2 (by norm_num)
  have hd5 : |((78 : ℝ) * δ_k03 * δ_d0 * u_d2) - ((78 : ℝ) * ((0 : ℝ) * (0 : ℝ) * d2c))| ≤ ((1 : ℝ) / 100000) := abs_c3 (by simpa [sub_zero] using h_δ_k03 : |δ_k03 - 0| ≤ rk) (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_d2 (by norm_num)
  have hd6 : |((-138 : ℝ) * δ_k03 * δ_d2 * u_d0) - ((-138 : ℝ) * ((0 : ℝ) * (0 : ℝ) * d2c))| ≤ ((1 : ℝ) / 100000) := abs_c3 (by simpa [sub_zero] using h_δ_k03 : |δ_k03 - 0| ≤ rk) (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) h_u_d0 (by norm_num)
  have hd7 : |((-99 : ℝ) * δ_d0 ^ 2 * u_k01) - ((-99 : ℝ) * ((0 : ℝ) ^ 2 * a2))| ≤ ((1 : ℝ) / 100000) := abs_c2sq (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_k01 (by norm_num)
  have hd8 : |((354 : ℝ) * δ_d0 ^ 2 * u_k02) - ((354 : ℝ) * ((0 : ℝ) ^ 2 * a2))| ≤ ((1 : ℝ) / 50000) := abs_c2sq (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_k02 (by norm_num)
  have hd9 : |((118 : ℝ) * δ_d0 ^ 2 * u_k03) - ((118 : ℝ) * ((0 : ℝ) ^ 2 * b2))| ≤ ((1 : ℝ) / 100000) := abs_c2sq (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_k03 (by norm_num)
  have hd10 : |((-177 : ℝ) * δ_d0 ^ 2) - ((-177 : ℝ) * ((0 : ℝ) ^ 2))| ≤ ((1 : ℝ) / 100000) := abs_csq (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) (by norm_num)
  have hd11 : |((54 : ℝ) * δ_d0 * δ_d2 * u_k01) - ((54 : ℝ) * ((0 : ℝ) * (0 : ℝ) * a2))| ≤ ((1 : ℝ) / 100000) := abs_c3 (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) h_u_k01 (by norm_num)
  have hd12 : |((108 : ℝ) * δ_d0 * δ_d2 * u_k02) - ((108 : ℝ) * ((0 : ℝ) * (0 : ℝ) * a2))| ≤ ((1 : ℝ) / 100000) := abs_c3 (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) h_u_k02 (by norm_num)
  have hd13 : |((-108 : ℝ) * δ_d0 * δ_d2 * u_k03) - ((-108 : ℝ) * ((0 : ℝ) * (0 : ℝ) * b2))| ≤ ((1 : ℝ) / 100000) := abs_c3 (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) h_u_k03 (by norm_num)
  have hd14 : |((118 : ℝ) * δ_d0 * δ_d2 * u_k23) - ((118 : ℝ) * ((0 : ℝ) * (0 : ℝ) * a2))| ≤ ((1 : ℝ) / 100000) := abs_c3 (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) h_u_k23 (by norm_num)
  have hd15 : |((-172 : ℝ) * δ_d0 * δ_d2) - ((-172 : ℝ) * ((0 : ℝ) * (0 : ℝ)))| ≤ ((1 : ℝ) / 100000) := abs_c2 (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) (by norm_num)
  have hd16 : |((162 : ℝ) * δ_d2 ^ 2 * u_k02) - ((162 : ℝ) * ((0 : ℝ) ^ 2 * a2))| ≤ ((1 : ℝ) / 100000) := abs_c2sq (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) h_u_k02 (by norm_num)
  have hd17 : |((54 : ℝ) * δ_d2 ^ 2 * u_k03) - ((54 : ℝ) * ((0 : ℝ) ^ 2 * b2))| ≤ ((1 : ℝ) / 100000) := abs_c2sq (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) h_u_k03 (by norm_num)
  have hd18 : |((-9 : ℝ) * δ_d2 ^ 2 * u_k23) - ((-9 : ℝ) * ((0 : ℝ) ^ 2 * a2))| ≤ ((1 : ℝ) / 100000) := abs_c2sq (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) h_u_k23 (by norm_num)
  have hd19 : |((-147 : ℝ) * δ_d2 ^ 2) - ((-147 : ℝ) * ((0 : ℝ) ^ 2))| ≤ ((1 : ℝ) / 100000) := abs_csq (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) (by norm_num)
  have hd20 : |((9 : ℝ) * u_k01 * u_d0 ^ 2) - ((9 : ℝ) * (a2 * d2c ^ 2))| ≤ ((77 : ℝ) / 20000) := abs_cb2 h_u_k01 h_u_d0 (by norm_num)
  have hd21 : |((-54 : ℝ) * u_k01 * u_d0 * u_d2) - ((-54 : ℝ) * (a2 * d2c * d2c))| ≤ ((461 : ℝ) / 20000) := abs_c3 h_u_k01 h_u_d0 h_u_d2 (by norm_num)
  have hd22 : |((-81 : ℝ) * u_k02 ^ 2) - ((-81 : ℝ) * (a2 ^ 2))| ≤ ((939 : ℝ) / 12500) := abs_csq h_u_k02 (by norm_num)
  have hd23 : |((354 : ℝ) * u_k02 * u_d0 ^ 2) - ((354 : ℝ) * (a2 * d2c ^ 2))| ≤ ((3777 : ℝ) / 25000) := abs_cb2 h_u_k02 h_u_d0 (by norm_num)
  have hd24 : |((108 : ℝ) * u_k02 * u_d0 * u_d2) - ((108 : ℝ) * (a2 * d2c * d2c))| ≤ ((461 : ℝ) / 10000) := abs_c3 h_u_k02 h_u_d0 h_u_d2 (by norm_num)
  have hd25 : |((162 : ℝ) * u_k02 * u_d2 ^ 2) - ((162 : ℝ) * (a2 * d2c ^ 2))| ≤ ((3457 : ℝ) / 50000) := abs_cb2 h_u_k02 h_u_d2 (by norm_num)
  have hd26 : |((-118 : ℝ) * u_k03 * u_d0 ^ 2) - ((-118 : ℝ) * (b2 * d2c ^ 2))| ≤ ((4607 : ℝ) / 100000) := abs_cb2 h_u_k03 h_u_d0 (by norm_num)
  have hd27 : |((108 : ℝ) * u_k03 * u_d0 * u_d2) - ((108 : ℝ) * (b2 * d2c * d2c))| ≤ ((4217 : ℝ) / 100000) := abs_c3 h_u_k03 h_u_d0 h_u_d2 (by norm_num)
  have hd28 : |((-54 : ℝ) * u_k03 * u_d2 ^ 2) - ((-54 : ℝ) * (b2 * d2c ^ 2))| ≤ ((2109 : ℝ) / 100000) := abs_cb2 h_u_k03 h_u_d2 (by norm_num)
  have hd29 : |((-118 : ℝ) * u_k23 * u_d0 * u_d2) - ((-118 : ℝ) * (a2 * d2c * d2c))| ≤ ((1259 : ℝ) / 25000) := abs_c3 h_u_k23 h_u_d0 h_u_d2 (by norm_num)
  have hd30 : |((99 : ℝ) * u_k23 * u_d2 ^ 2) - ((99 : ℝ) * (a2 * d2c ^ 2))| ≤ ((169 : ℝ) / 4000) := abs_cb2 h_u_k23 h_u_d2 (by norm_num)
  have hd31 : |((-147 : ℝ) * u_d0 ^ 2) - ((-147 : ℝ) * (d2c ^ 2))| ≤ ((487 : ℝ) / 20000) := abs_csq h_u_d0 (by norm_num)
  have hd32 : |((-172 : ℝ) * u_d0 * u_d2) - ((-172 : ℝ) * (d2c * d2c))| ≤ ((2849 : ℝ) / 100000) := abs_c2 h_u_d0 h_u_d2 (by norm_num)
  have hd33 : |((-177 : ℝ) * u_d2 ^ 2) - ((-177 : ℝ) * (d2c ^ 2))| ≤ ((2931 : ℝ) / 100000) := abs_csq h_u_d2 (by norm_num)
  have hd34 : |((81 : ℝ)) - ((81 : ℝ))| ≤ (0 : ℝ) := (by simp : |(81 : ℝ) - (81 : ℝ)| ≤ 0)
  have htot := (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff hd0 hd1) hd2) hd3) hd4) hd5) hd6) hd7) hd8) hd9) hd10) hd11) hd12) hd13) hd14) hd15) hd16) hd17) hd18) hd19) hd20) hd21) hd22) hd23) hd24) hd25) hd26) hd27) hd28) hd29) hd30) hd31) hd32) hd33) hd34)
  have htri := abs_tri_diff htot
  exact htri.trans (by norm_num)

private lemma box2_hq2_1 (δ_k03 : ℝ) (δ_d0 : ℝ) (δ_d2 : ℝ) (u_k01 : ℝ) (u_k02 : ℝ) (u_k03 : ℝ) (u_k23 : ℝ) (u_d0 : ℝ) (u_d2 : ℝ)
    (h_δ_k03 : |δ_k03| ≤ ((1 : ℝ) / 4096)) (h_δ_d0 : |δ_d0| ≤ ((1 : ℝ) / 8192)) (h_δ_d2 : |δ_d2| ≤ ((1 : ℝ) / 8192)) (h_u_k01 : |u_k01 - ((31859589 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_k02 : |u_k02 - ((31859589 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_k03 : |u_k03 - ((7043619 : ℝ) / 4194304)| ≤ ((1 : ℝ) / 4096)) (h_u_k23 : |u_k23 - ((31859589 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_d0 : |u_d0 - ((11377825 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) (h_u_d2 : |u_d2 - ((11377825 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) :
    |((15 : ℝ) / 2) * δ_k03 ^ 2 + (-354 : ℝ) * δ_k03 * δ_d0 * u_d0 + (39 : ℝ) * δ_k03 * δ_d0 * u_d2 + (69 : ℝ) * δ_k03 * δ_d2 * u_d0 + (-162 : ℝ) * δ_k03 * δ_d2 * u_d2 + (177 : ℝ) * δ_d0 ^ 2 * u_k01 + (-118 : ℝ) * δ_d0 ^ 2 * u_k02 + (-354 : ℝ) * δ_d0 ^ 2 * u_k03 + (99 : ℝ) * δ_d0 ^ 2 + (-54 : ℝ) * δ_d0 * δ_d2 * u_k01 + (-30 : ℝ) * δ_d0 * δ_d2 * u_k02 + (30 : ℝ) * δ_d0 * δ_d2 * u_k03 + (118 : ℝ) * δ_d0 * δ_d2 * u_k23 + (-64 : ℝ) * δ_d0 * δ_d2 + (54 : ℝ) * δ_d2 ^ 2 * u_k02 + (162 : ℝ) * δ_d2 ^ 2 * u_k03 + (-147 : ℝ) * δ_d2 ^ 2 * u_k23 + (-9 : ℝ) * δ_d2 ^ 2 + (147 : ℝ) * u_k01 * u_d0 ^ 2 + (-54 : ℝ) * u_k01 * u_d0 * u_d2 + (118 : ℝ) * u_k02 * u_d0 ^ 2 + (-30 : ℝ) * u_k02 * u_d0 * u_d2 + (-54 : ℝ) * u_k02 * u_d2 ^ 2 + ((45 : ℝ) / 2) * u_k03 ^ 2 + (-354 : ℝ) * u_k03 * u_d0 ^ 2 + (-30 : ℝ) * u_k03 * u_d0 * u_d2 + (162 : ℝ) * u_k03 * u_d2 ^ 2 + (118 : ℝ) * u_k23 * u_d0 * u_d2 + (-177 : ℝ) * u_k23 * u_d2 ^ 2 + (-9 : ℝ) * u_d0 ^ 2 + (64 : ℝ) * u_d0 * u_d2 + (99 : ℝ) * u_d2 ^ 2 + ((-45 : ℝ) / 2)| ≤ ((1701 : ℝ) / 2000) := by
  have hd0 : |(((15 : ℝ) / 2) * δ_k03 ^ 2) - (((15 : ℝ) / 2) * ((0 : ℝ) ^ 2))| ≤ ((1 : ℝ) / 100000) := abs_csq (by simpa [sub_zero] using h_δ_k03 : |δ_k03 - 0| ≤ rk) (by norm_num)
  have hd1 : |((-354 : ℝ) * δ_k03 * δ_d0 * u_d0) - ((-354 : ℝ) * ((0 : ℝ) * (0 : ℝ) * d2c))| ≤ ((1 : ℝ) / 100000) := abs_c3 (by simpa [sub_zero] using h_δ_k03 : |δ_k03 - 0| ≤ rk) (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_d0 (by norm_num)
  have hd2 : |((39 : ℝ) * δ_k03 * δ_d0 * u_d2) - ((39 : ℝ) * ((0 : ℝ) * (0 : ℝ) * d2c))| ≤ ((1 : ℝ) / 100000) := abs_c3 (by simpa [sub_zero] using h_δ_k03 : |δ_k03 - 0| ≤ rk) (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_d2 (by norm_num)
  have hd3 : |((69 : ℝ) * δ_k03 * δ_d2 * u_d0) - ((69 : ℝ) * ((0 : ℝ) * (0 : ℝ) * d2c))| ≤ ((1 : ℝ) / 100000) := abs_c3 (by simpa [sub_zero] using h_δ_k03 : |δ_k03 - 0| ≤ rk) (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) h_u_d0 (by norm_num)
  have hd4 : |((-162 : ℝ) * δ_k03 * δ_d2 * u_d2) - ((-162 : ℝ) * ((0 : ℝ) * (0 : ℝ) * d2c))| ≤ ((1 : ℝ) / 100000) := abs_c3 (by simpa [sub_zero] using h_δ_k03 : |δ_k03 - 0| ≤ rk) (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) h_u_d2 (by norm_num)
  have hd5 : |((177 : ℝ) * δ_d0 ^ 2 * u_k01) - ((177 : ℝ) * ((0 : ℝ) ^ 2 * a2))| ≤ ((1 : ℝ) / 100000) := abs_c2sq (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_k01 (by norm_num)
  have hd6 : |((-118 : ℝ) * δ_d0 ^ 2 * u_k02) - ((-118 : ℝ) * ((0 : ℝ) ^ 2 * a2))| ≤ ((1 : ℝ) / 100000) := abs_c2sq (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_k02 (by norm_num)
  have hd7 : |((-354 : ℝ) * δ_d0 ^ 2 * u_k03) - ((-354 : ℝ) * ((0 : ℝ) ^ 2 * b2))| ≤ ((1 : ℝ) / 100000) := abs_c2sq (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_k03 (by norm_num)
  have hd8 : |((99 : ℝ) * δ_d0 ^ 2) - ((99 : ℝ) * ((0 : ℝ) ^ 2))| ≤ ((1 : ℝ) / 100000) := abs_csq (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) (by norm_num)
  have hd9 : |((-54 : ℝ) * δ_d0 * δ_d2 * u_k01) - ((-54 : ℝ) * ((0 : ℝ) * (0 : ℝ) * a2))| ≤ ((1 : ℝ) / 100000) := abs_c3 (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) h_u_k01 (by norm_num)
  have hd10 : |((-30 : ℝ) * δ_d0 * δ_d2 * u_k02) - ((-30 : ℝ) * ((0 : ℝ) * (0 : ℝ) * a2))| ≤ ((1 : ℝ) / 100000) := abs_c3 (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) h_u_k02 (by norm_num)
  have hd11 : |((30 : ℝ) * δ_d0 * δ_d2 * u_k03) - ((30 : ℝ) * ((0 : ℝ) * (0 : ℝ) * b2))| ≤ ((1 : ℝ) / 100000) := abs_c3 (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) h_u_k03 (by norm_num)
  have hd12 : |((118 : ℝ) * δ_d0 * δ_d2 * u_k23) - ((118 : ℝ) * ((0 : ℝ) * (0 : ℝ) * a2))| ≤ ((1 : ℝ) / 100000) := abs_c3 (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) h_u_k23 (by norm_num)
  have hd13 : |((-64 : ℝ) * δ_d0 * δ_d2) - ((-64 : ℝ) * ((0 : ℝ) * (0 : ℝ)))| ≤ ((1 : ℝ) / 100000) := abs_c2 (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) (by norm_num)
  have hd14 : |((54 : ℝ) * δ_d2 ^ 2 * u_k02) - ((54 : ℝ) * ((0 : ℝ) ^ 2 * a2))| ≤ ((1 : ℝ) / 100000) := abs_c2sq (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) h_u_k02 (by norm_num)
  have hd15 : |((162 : ℝ) * δ_d2 ^ 2 * u_k03) - ((162 : ℝ) * ((0 : ℝ) ^ 2 * b2))| ≤ ((1 : ℝ) / 100000) := abs_c2sq (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) h_u_k03 (by norm_num)
  have hd16 : |((-147 : ℝ) * δ_d2 ^ 2 * u_k23) - ((-147 : ℝ) * ((0 : ℝ) ^ 2 * a2))| ≤ ((1 : ℝ) / 100000) := abs_c2sq (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) h_u_k23 (by norm_num)
  have hd17 : |((-9 : ℝ) * δ_d2 ^ 2) - ((-9 : ℝ) * ((0 : ℝ) ^ 2))| ≤ ((1 : ℝ) / 100000) := abs_csq (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) (by norm_num)
  have hd18 : |((147 : ℝ) * u_k01 * u_d0 ^ 2) - ((147 : ℝ) * (a2 * d2c ^ 2))| ≤ ((3137 : ℝ) / 50000) := abs_cb2 h_u_k01 h_u_d0 (by norm_num)
  have hd19 : |((-54 : ℝ) * u_k01 * u_d0 * u_d2) - ((-54 : ℝ) * (a2 * d2c * d2c))| ≤ ((461 : ℝ) / 20000) := abs_c3 h_u_k01 h_u_d0 h_u_d2 (by norm_num)
  have hd20 : |((118 : ℝ) * u_k02 * u_d0 ^ 2) - ((118 : ℝ) * (a2 * d2c ^ 2))| ≤ ((1259 : ℝ) / 25000) := abs_cb2 h_u_k02 h_u_d0 (by norm_num)
  have hd21 : |((-30 : ℝ) * u_k02 * u_d0 * u_d2) - ((-30 : ℝ) * (a2 * d2c * d2c))| ≤ ((1281 : ℝ) / 100000) := abs_c3 h_u_k02 h_u_d0 h_u_d2 (by norm_num)
  have hd22 : |((-54 : ℝ) * u_k02 * u_d2 ^ 2) - ((-54 : ℝ) * (a2 * d2c ^ 2))| ≤ ((461 : ℝ) / 20000) := abs_cb2 h_u_k02 h_u_d2 (by norm_num)
  have hd23 : |(((45 : ℝ) / 2) * u_k03 ^ 2) - (((45 : ℝ) / 2) * (b2 ^ 2))| ≤ ((923 : ℝ) / 50000) := abs_csq h_u_k03 (by norm_num)
  have hd24 : |((-354 : ℝ) * u_k03 * u_d0 ^ 2) - ((-354 : ℝ) * (b2 * d2c ^ 2))| ≤ ((691 : ℝ) / 5000) := abs_cb2 h_u_k03 h_u_d0 (by norm_num)
  have hd25 : |((-30 : ℝ) * u_k03 * u_d0 * u_d2) - ((-30 : ℝ) * (b2 * d2c * d2c))| ≤ ((293 : ℝ) / 25000) := abs_c3 h_u_k03 h_u_d0 h_u_d2 (by norm_num)
  have hd26 : |((162 : ℝ) * u_k03 * u_d2 ^ 2) - ((162 : ℝ) * (b2 * d2c ^ 2))| ≤ ((253 : ℝ) / 4000) := abs_cb2 h_u_k03 h_u_d2 (by norm_num)
  have hd27 : |((118 : ℝ) * u_k23 * u_d0 * u_d2) - ((118 : ℝ) * (a2 * d2c * d2c))| ≤ ((1259 : ℝ) / 25000) := abs_c3 h_u_k23 h_u_d0 h_u_d2 (by norm_num)
  have hd28 : |((-177 : ℝ) * u_k23 * u_d2 ^ 2) - ((-177 : ℝ) * (a2 * d2c ^ 2))| ≤ ((3777 : ℝ) / 50000) := abs_cb2 h_u_k23 h_u_d2 (by norm_num)
  have hd29 : |((-9 : ℝ) * u_d0 ^ 2) - ((-9 : ℝ) * (d2c ^ 2))| ≤ ((3 : ℝ) / 2000) := abs_csq h_u_d0 (by norm_num)
  have hd30 : |((64 : ℝ) * u_d0 * u_d2) - ((64 : ℝ) * (d2c * d2c))| ≤ ((53 : ℝ) / 5000) := abs_c2 h_u_d0 h_u_d2 (by norm_num)
  have hd31 : |((99 : ℝ) * u_d2 ^ 2) - ((99 : ℝ) * (d2c ^ 2))| ≤ ((41 : ℝ) / 2500) := abs_csq h_u_d2 (by norm_num)
  have hd32 : |(((-45 : ℝ) / 2)) - (((-45 : ℝ) / 2))| ≤ (0 : ℝ) := (by simp : |((-45 : ℝ) / 2) - ((-45 : ℝ) / 2)| ≤ 0)
  have htot := (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff hd0 hd1) hd2) hd3) hd4) hd5) hd6) hd7) hd8) hd9) hd10) hd11) hd12) hd13) hd14) hd15) hd16) hd17) hd18) hd19) hd20) hd21) hd22) hd23) hd24) hd25) hd26) hd27) hd28) hd29) hd30) hd31) hd32)
  have htri := abs_tri_diff htot
  exact htri.trans (by norm_num)

private lemma box2_hq2_2 (u_k01 : ℝ) (u_k02 : ℝ) (u_k03 : ℝ) (u_k23 : ℝ) (u_d0 : ℝ) (u_d2 : ℝ)
    (h_u_k01 : |u_k01 - ((31859589 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_k02 : |u_k02 - ((31859589 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_k03 : |u_k03 - ((7043619 : ℝ) / 4194304)| ≤ ((1 : ℝ) / 4096)) (h_u_k23 : |u_k23 - ((31859589 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_d0 : |u_d0 - ((11377825 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) (h_u_d2 : |u_d2 - ((11377825 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) :
    |(-162 : ℝ) * u_k01 ^ 2 * u_d0 + (-90 : ℝ) * u_k01 * u_k02 * u_d0 + (54 : ℝ) * u_k01 * u_k02 * u_d2 + (324 : ℝ) * u_k01 * u_k03 * u_d0 + (54 : ℝ) * u_k01 * u_k03 * u_d2 + (-39 : ℝ) * u_k01 * u_k23 * u_d2 + (-39 : ℝ) * u_k01 * u_d2 + (354 : ℝ) * u_k02 ^ 2 * u_d0 + (69 : ℝ) * u_k02 ^ 2 * u_d2 + (-118 : ℝ) * u_k02 * u_k23 * u_d2 + (-324 : ℝ) * u_k02 * u_d0 + (-172 : ℝ) * u_k02 * u_d2 + (-354 : ℝ) * u_k03 ^ 2 * u_d0 + (-69 : ℝ) * u_k03 ^ 2 * u_d2 + (118 : ℝ) * u_k03 * u_k23 * u_d2 + (90 : ℝ) * u_k03 * u_d0 + (64 : ℝ) * u_k03 * u_d2 + (39 : ℝ) * u_k23 * u_d2 + (162 : ℝ) * u_d0 + (39 : ℝ) * u_d2 + (-100 : ℝ)| ≤ ((5049 : ℝ) / 1000) := by
  have hd0 : |((-162 : ℝ) * u_k01 ^ 2 * u_d0) - ((-162 : ℝ) * (a2 ^ 2 * d2c))| ≤ ((17321 : ℝ) / 100000) := abs_c2sq h_u_k01 h_u_d0 (by norm_num)
  have hd1 : |((-90 : ℝ) * u_k01 * u_k02 * u_d0) - ((-90 : ℝ) * (a2 * a2 * d2c))| ≤ ((9623 : ℝ) / 100000) := abs_c3 h_u_k01 h_u_k02 h_u_d0 (by norm_num)
  have hd2 : |((54 : ℝ) * u_k01 * u_k02 * u_d2) - ((54 : ℝ) * (a2 * a2 * d2c))| ≤ ((2887 : ℝ) / 50000) := abs_c3 h_u_k01 h_u_k02 h_u_d2 (by norm_num)
  have hd3 : |((324 : ℝ) * u_k01 * u_k03 * u_d0) - ((324 : ℝ) * (a2 * b2 * d2c))| ≤ ((15907 : ℝ) / 50000) := abs_c3 h_u_k01 h_u_k03 h_u_d0 (by norm_num)
  have hd4 : |((54 : ℝ) * u_k01 * u_k03 * u_d2) - ((54 : ℝ) * (a2 * b2 * d2c))| ≤ ((5303 : ℝ) / 100000) := abs_c3 h_u_k01 h_u_k03 h_u_d2 (by norm_num)
  have hd5 : |((-39 : ℝ) * u_k01 * u_k23 * u_d2) - ((-39 : ℝ) * (a2 * a2 * d2c))| ≤ ((417 : ℝ) / 10000) := abs_c3 h_u_k01 h_u_k23 h_u_d2 (by norm_num)
  have hd6 : |((-39 : ℝ) * u_k01 * u_d2) - ((-39 : ℝ) * (a2 * d2c))| ≤ ((31 : ℝ) / 2000) := abs_c2 h_u_k01 h_u_d2 (by norm_num)
  have hd7 : |((354 : ℝ) * u_k02 ^ 2 * u_d0) - ((354 : ℝ) * (a2 ^ 2 * d2c))| ≤ ((37849 : ℝ) / 100000) := abs_c2sq h_u_k02 h_u_d0 (by norm_num)
  have hd8 : |((69 : ℝ) * u_k02 ^ 2 * u_d2) - ((69 : ℝ) * (a2 ^ 2 * d2c))| ≤ ((3689 : ℝ) / 50000) := abs_c2sq h_u_k02 h_u_d2 (by norm_num)
  have hd9 : |((-118 : ℝ) * u_k02 * u_k23 * u_d2) - ((-118 : ℝ) * (a2 * a2 * d2c))| ≤ ((12617 : ℝ) / 100000) := abs_c3 h_u_k02 h_u_k23 h_u_d2 (by norm_num)
  have hd10 : |((-324 : ℝ) * u_k02 * u_d0) - ((-324 : ℝ) * (a2 * d2c))| ≤ ((12877 : ℝ) / 100000) := abs_c2 h_u_k02 h_u_d0 (by norm_num)
  have hd11 : |((-172 : ℝ) * u_k02 * u_d2) - ((-172 : ℝ) * (a2 * d2c))| ≤ ((1709 : ℝ) / 25000) := abs_c2 h_u_k02 h_u_d2 (by norm_num)
  have hd12 : |((-354 : ℝ) * u_k03 ^ 2 * u_d0) - ((-354 : ℝ) * (b2 ^ 2 * d2c))| ≤ ((15939 : ℝ) / 50000) := abs_c2sq h_u_k03 h_u_d0 (by norm_num)
  have hd13 : |((-69 : ℝ) * u_k03 ^ 2 * u_d2) - ((-69 : ℝ) * (b2 ^ 2 * d2c))| ≤ ((3107 : ℝ) / 50000) := abs_c2sq h_u_k03 h_u_d2 (by norm_num)
  have hd14 : |((118 : ℝ) * u_k03 * u_k23 * u_d2) - ((118 : ℝ) * (b2 * a2 * d2c))| ≤ ((11587 : ℝ) / 100000) := abs_c3 h_u_k03 h_u_k23 h_u_d2 (by norm_num)
  have hd15 : |((90 : ℝ) * u_k03 * u_d0) - ((90 : ℝ) * (b2 * d2c))| ≤ ((417 : ℝ) / 12500) := abs_c2 h_u_k03 h_u_d0 (by norm_num)
  have hd16 : |((64 : ℝ) * u_k03 * u_d2) - ((64 : ℝ) * (b2 * d2c))| ≤ ((593 : ℝ) / 25000) := abs_c2 h_u_k03 h_u_d2 (by norm_num)
  have hd17 : |((39 : ℝ) * u_k23 * u_d2) - ((39 : ℝ) * (a2 * d2c))| ≤ ((31 : ℝ) / 2000) := abs_c2 h_u_k23 h_u_d2 (by norm_num)
  have hd18 : |((162 : ℝ) * u_d0) - ((162 : ℝ) * ((11377825 : ℝ) / 16777216))| ≤ ((989 : ℝ) / 50000) := (abs_cmul_diff h_u_d0).trans (by norm_num)
  have hd19 : |((39 : ℝ) * u_d2) - ((39 : ℝ) * ((11377825 : ℝ) / 16777216))| ≤ ((477 : ℝ) / 100000) := (abs_cmul_diff h_u_d2).trans (by norm_num)
  have hd20 : |((-100 : ℝ)) - ((-100 : ℝ))| ≤ (0 : ℝ) := (by simp : |(-100 : ℝ) - (-100 : ℝ)| ≤ 0)
  have htot := (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff hd0 hd1) hd2) hd3) hd4) hd5) hd6) hd7) hd8) hd9) hd10) hd11) hd12) hd13) hd14) hd15) hd16) hd17) hd18) hd19) hd20)
  have htri := abs_tri_diff htot
  exact htri.trans (by norm_num)

private lemma box2_hq2_3 (u_k01 : ℝ) (u_k02 : ℝ) (u_k03 : ℝ) (u_k23 : ℝ) (u_d0 : ℝ) (u_d2 : ℝ)
    (h_u_k01 : |u_k01 - ((31859589 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_k02 : |u_k02 - ((31859589 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_k03 : |u_k03 - ((7043619 : ℝ) / 4194304)| ≤ ((1 : ℝ) / 4096)) (h_u_k23 : |u_k23 - ((31859589 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_d0 : |u_d0 - ((11377825 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) (h_u_d2 : |u_d2 - ((11377825 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) :
    |(-54 : ℝ) * u_k01 * u_k02 * u_d0 + (54 : ℝ) * u_k01 * u_k03 * u_d0 + (-69 : ℝ) * u_k01 * u_k23 * u_d0 + (69 : ℝ) * u_k01 * u_d0 + (39 : ℝ) * u_k02 ^ 2 * u_d0 + (162 : ℝ) * u_k02 ^ 2 * u_d2 + (118 : ℝ) * u_k02 * u_k23 * u_d0 + (90 : ℝ) * u_k02 * u_k23 * u_d2 + (-172 : ℝ) * u_k02 * u_d0 + (-324 : ℝ) * u_k02 * u_d2 + (-39 : ℝ) * u_k03 ^ 2 * u_d0 + (-162 : ℝ) * u_k03 ^ 2 * u_d2 + (118 : ℝ) * u_k03 * u_k23 * u_d0 + (324 : ℝ) * u_k03 * u_k23 * u_d2 + (-64 : ℝ) * u_k03 * u_d0 + (-90 : ℝ) * u_k03 * u_d2 + (-354 : ℝ) * u_k23 ^ 2 * u_d2 + (-69 : ℝ) * u_k23 * u_d0 + (69 : ℝ) * u_d0 + (354 : ℝ) * u_d2| ≤ ((36419 : ℝ) / 5000) := by
  have hd0 : |((-54 : ℝ) * u_k01 * u_k02 * u_d0) - ((-54 : ℝ) * (a2 * a2 * d2c))| ≤ ((2887 : ℝ) / 50000) := abs_c3 h_u_k01 h_u_k02 h_u_d0 (by norm_num)
  have hd1 : |((54 : ℝ) * u_k01 * u_k03 * u_d0) - ((54 : ℝ) * (a2 * b2 * d2c))| ≤ ((5303 : ℝ) / 100000) := abs_c3 h_u_k01 h_u_k03 h_u_d0 (by norm_num)
  have hd2 : |((-69 : ℝ) * u_k01 * u_k23 * u_d0) - ((-69 : ℝ) * (a2 * a2 * d2c))| ≤ ((3689 : ℝ) / 50000) := abs_c3 h_u_k01 h_u_k23 h_u_d0 (by norm_num)
  have hd3 : |((69 : ℝ) * u_k01 * u_d0) - ((69 : ℝ) * (a2 * d2c))| ≤ ((2743 : ℝ) / 100000) := abs_c2 h_u_k01 h_u_d0 (by norm_num)
  have hd4 : |((39 : ℝ) * u_k02 ^ 2 * u_d0) - ((39 : ℝ) * (a2 ^ 2 * d2c))| ≤ ((417 : ℝ) / 10000) := abs_c2sq h_u_k02 h_u_d0 (by norm_num)
  have hd5 : |((162 : ℝ) * u_k02 ^ 2 * u_d2) - ((162 : ℝ) * (a2 ^ 2 * d2c))| ≤ ((17321 : ℝ) / 100000) := abs_c2sq h_u_k02 h_u_d2 (by norm_num)
  have hd6 : |((118 : ℝ) * u_k02 * u_k23 * u_d0) - ((118 : ℝ) * (a2 * a2 * d2c))| ≤ ((12617 : ℝ) / 100000) := abs_c3 h_u_k02 h_u_k23 h_u_d0 (by norm_num)
  have hd7 : |((90 : ℝ) * u_k02 * u_k23 * u_d2) - ((90 : ℝ) * (a2 * a2 * d2c))| ≤ ((9623 : ℝ) / 100000) := abs_c3 h_u_k02 h_u_k23 h_u_d2 (by norm_num)
  have hd8 : |((-172 : ℝ) * u_k02 * u_d0) - ((-172 : ℝ) * (a2 * d2c))| ≤ ((1709 : ℝ) / 25000) := abs_c2 h_u_k02 h_u_d0 (by norm_num)
  have hd9 : |((-324 : ℝ) * u_k02 * u_d2) - ((-324 : ℝ) * (a2 * d2c))| ≤ ((12877 : ℝ) / 100000) := abs_c2 h_u_k02 h_u_d2 (by norm_num)
  have hd10 : |((-39 : ℝ) * u_k03 ^ 2 * u_d0) - ((-39 : ℝ) * (b2 ^ 2 * d2c))| ≤ ((439 : ℝ) / 12500) := abs_c2sq h_u_k03 h_u_d0 (by norm_num)
  have hd11 : |((-162 : ℝ) * u_k03 ^ 2 * u_d2) - ((-162 : ℝ) * (b2 ^ 2 * d2c))| ≤ ((3647 : ℝ) / 25000) := abs_c2sq h_u_k03 h_u_d2 (by norm_num)
  have hd12 : |((118 : ℝ) * u_k03 * u_k23 * u_d0) - ((118 : ℝ) * (b2 * a2 * d2c))| ≤ ((11587 : ℝ) / 100000) := abs_c3 h_u_k03 h_u_k23 h_u_d0 (by norm_num)
  have hd13 : |((324 : ℝ) * u_k03 * u_k23 * u_d2) - ((324 : ℝ) * (b2 * a2 * d2c))| ≤ ((15907 : ℝ) / 50000) := abs_c3 h_u_k03 h_u_k23 h_u_d2 (by norm_num)
  have hd14 : |((-64 : ℝ) * u_k03 * u_d0) - ((-64 : ℝ) * (b2 * d2c))| ≤ ((593 : ℝ) / 25000) := abs_c2 h_u_k03 h_u_d0 (by norm_num)
  have hd15 : |((-90 : ℝ) * u_k03 * u_d2) - ((-90 : ℝ) * (b2 * d2c))| ≤ ((417 : ℝ) / 12500) := abs_c2 h_u_k03 h_u_d2 (by norm_num)
  have hd16 : |((-354 : ℝ) * u_k23 ^ 2 * u_d2) - ((-354 : ℝ) * (a2 ^ 2 * d2c))| ≤ ((37849 : ℝ) / 100000) := abs_c2sq h_u_k23 h_u_d2 (by norm_num)
  have hd17 : |((-69 : ℝ) * u_k23 * u_d0) - ((-69 : ℝ) * (a2 * d2c))| ≤ ((2743 : ℝ) / 100000) := abs_c2 h_u_k23 h_u_d0 (by norm_num)
  have hd18 : |((69 : ℝ) * u_d0) - ((69 : ℝ) * ((11377825 : ℝ) / 16777216))| ≤ ((843 : ℝ) / 100000) := (abs_cmul_diff h_u_d0).trans (by norm_num)
  have hd19 : |((354 : ℝ) * u_d2) - ((354 : ℝ) * ((11377825 : ℝ) / 16777216))| ≤ ((2161 : ℝ) / 50000) := (abs_cmul_diff h_u_d2).trans (by norm_num)
  have htot := (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff hd0 hd1) hd2) hd3) hd4) hd5) hd6) hd7) hd8) hd9) hd10) hd11) hd12) hd13) hd14) hd15) hd16) hd17) hd18) hd19)
  have htri := abs_tri_diff htot
  exact htri.trans (by norm_num)

private lemma box2_row3 (δ_k02 : ℝ) (δ_k03 : ℝ) (δ_d0 : ℝ) (δ_d2 : ℝ) (u_k01 : ℝ) (u_k02 : ℝ) (u_k03 : ℝ) (u_k23 : ℝ) (u_d0 : ℝ) (u_d2 : ℝ)
    (hdiff0 : (-6 : ℝ) * δ_k02 ^ 2 * δ_d2 * u_d2 + (-2 : ℝ) * δ_k02 * δ_d0 * δ_d2 * u_k01 + (2 : ℝ) * δ_k02 * δ_d0 * δ_d2 + (-6 : ℝ) * δ_k02 * δ_d2 ^ 2 * u_k02 + (-2 : ℝ) * δ_k02 * δ_d2 ^ 2 * u_k03 + (2 : ℝ) * δ_k02 * u_k01 * u_d0 * u_d2 + (-6 : ℝ) * δ_k02 * u_k02 * u_d2 ^ 2 + (2 : ℝ) * δ_k02 * u_k03 * u_d2 ^ 2 + (2 : ℝ) * δ_k02 * u_d0 * u_d2 + (6 : ℝ) * δ_k03 ^ 2 * δ_d2 * u_d2 + (2 : ℝ) * δ_k03 * δ_d0 * δ_d2 * u_k01 + (-2 : ℝ) * δ_k03 * δ_d0 * δ_d2 + (-2 : ℝ) * δ_k03 * δ_d2 ^ 2 * u_k02 + (-6 : ℝ) * δ_k03 * δ_d2 ^ 2 * u_k03 + (2 : ℝ) * δ_k03 * u_k01 * u_d0 * u_d2 + (2 : ℝ) * δ_k03 * u_k02 * u_d2 ^ 2 + (-6 : ℝ) * δ_k03 * u_k03 * u_d2 ^ 2 + (2 : ℝ) * δ_k03 * u_d0 * u_d2 + (6 : ℝ) * δ_d0 * u_k01 ^ 2 * u_d0 + (-2 : ℝ) * δ_d0 * u_k01 * u_k02 * u_d2 + (-2 : ℝ) * δ_d0 * u_k01 * u_k03 * u_d2 + (2 : ℝ) * δ_d0 * u_k02 * u_d2 + (2 : ℝ) * δ_d0 * u_k03 * u_d2 + (-6 : ℝ) * δ_d0 * u_d0 + (2 : ℝ) * δ_d2 * u_k01 * u_k02 * u_d0 + (-2 : ℝ) * δ_d2 * u_k01 * u_k03 * u_d0 + (-6 : ℝ) * δ_d2 * u_k02 ^ 2 * u_d2 + (2 : ℝ) * δ_d2 * u_k02 * u_d0 + (6 : ℝ) * δ_d2 * u_k03 ^ 2 * u_d2 + (-2 : ℝ) * δ_d2 * u_k03 * u_d0 = 0) (hdiff1 : (-6 : ℝ) * δ_k02 ^ 2 * δ_d0 * u_d0 + (-6 : ℝ) * δ_k02 * δ_d0 ^ 2 * u_k02 + (-2 : ℝ) * δ_k02 * δ_d0 ^ 2 * u_k03 + (-2 : ℝ) * δ_k02 * δ_d0 * δ_d2 * u_k23 + (2 : ℝ) * δ_k02 * δ_d0 * δ_d2 + (-6 : ℝ) * δ_k02 * u_k02 * u_d0 ^ 2 + (2 : ℝ) * δ_k02 * u_k03 * u_d0 ^ 2 + (2 : ℝ) * δ_k02 * u_k23 * u_d0 * u_d2 + (2 : ℝ) * δ_k02 * u_d0 * u_d2 + (6 : ℝ) * δ_k03 ^ 2 * δ_d0 * u_d0 + (2 : ℝ) * δ_k03 * δ_d0 ^ 2 * u_k02 + (6 : ℝ) * δ_k03 * δ_d0 ^ 2 * u_k03 + (-2 : ℝ) * δ_k03 * δ_d0 * δ_d2 * u_k23 + (2 : ℝ) * δ_k03 * δ_d0 * δ_d2 + (-2 : ℝ) * δ_k03 * u_k02 * u_d0 ^ 2 + (6 : ℝ) * δ_k03 * u_k03 * u_d0 ^ 2 + (-2 : ℝ) * δ_k03 * u_k23 * u_d0 * u_d2 + (-2 : ℝ) * δ_k03 * u_d0 * u_d2 + (-6 : ℝ) * δ_d0 * u_k02 ^ 2 * u_d0 + (2 : ℝ) * δ_d0 * u_k02 * u_k23 * u_d2 + (2 : ℝ) * δ_d0 * u_k02 * u_d2 + (6 : ℝ) * δ_d0 * u_k03 ^ 2 * u_d0 + (-2 : ℝ) * δ_d0 * u_k03 * u_k23 * u_d2 + (-2 : ℝ) * δ_d0 * u_k03 * u_d2 + (-2 : ℝ) * δ_d2 * u_k02 * u_k23 * u_d0 + (2 : ℝ) * δ_d2 * u_k02 * u_d0 + (-2 : ℝ) * δ_d2 * u_k03 * u_k23 * u_d0 + (2 : ℝ) * δ_d2 * u_k03 * u_d0 + (6 : ℝ) * δ_d2 * u_k23 ^ 2 * u_d2 + (-6 : ℝ) * δ_d2 * u_d2 = 0) (hdiff2 : ((-1 : ℝ) / 2) * δ_k02 ^ 3 + δ_k02 ^ 2 * δ_d0 * u_d2 + δ_k02 ^ 2 * δ_d2 * u_d0 + (2 : ℝ) * δ_k02 * δ_k03 * δ_d0 * u_d2 + (-2 : ℝ) * δ_k02 * δ_k03 * δ_d2 * u_d0 + -(δ_k02 * δ_d0 ^ 2 * u_k01) + (-3 : ℝ) * δ_k02 * δ_d0 ^ 2 + (2 : ℝ) * δ_k02 * δ_d0 * δ_d2 * u_k02 + (-2 : ℝ) * δ_k02 * δ_d0 * δ_d2 * u_k03 + -(δ_k02 * δ_d2 ^ 2 * u_k23) + (-3 : ℝ) * δ_k02 * δ_d2 ^ 2 + δ_k02 * u_k01 * u_d0 ^ 2 + ((-3 : ℝ) / 2) * δ_k02 * u_k02 ^ 2 + (2 : ℝ) * δ_k02 * u_k02 * u_d0 * u_d2 + (2 : ℝ) * δ_k02 * u_k03 * u_d0 * u_d2 + δ_k02 * u_k23 * u_d2 ^ 2 + (-3 : ℝ) * δ_k02 * u_d0 ^ 2 + (-3 : ℝ) * δ_k02 * u_d2 ^ 2 + ((3 : ℝ) / 2) * δ_k02 + δ_k03 ^ 2 * δ_d0 * u_d2 + δ_k03 ^ 2 * δ_d2 * u_d0 + (3 : ℝ) * δ_k03 * δ_d0 ^ 2 * u_k01 + δ_k03 * δ_d0 ^ 2 + (-3 : ℝ) * δ_k03 * δ_d2 ^ 2 * u_k23 + -(δ_k03 * δ_d2 ^ 2) + (3 : ℝ) * δ_k03 * u_k01 * u_d0 ^ 2 + (-3 : ℝ) * δ_k03 * u_k23 * u_d2 ^ 2 + -(δ_k03 * u_d0 ^ 2) + δ_k03 * u_d2 ^ 2 + (6 : ℝ) * δ_d0 * u_k01 * u_k03 * u_d0 + -(δ_d0 * u_k01 * u_k23 * u_d2) + -(δ_d0 * u_k01 * u_d2) + δ_d0 * u_k02 ^ 2 * u_d2 + (-6 : ℝ) * δ_d0 * u_k02 * u_d0 + -(δ_d0 * u_k03 ^ 2 * u_d2) + δ_d0 * u_k23 * u_d2 + δ_d0 * u_d2 + -(δ_d2 * u_k01 * u_k23 * u_d0) + δ_d2 * u_k01 * u_d0 + δ_d2 * u_k02 ^ 2 * u_d0 + (-6 : ℝ) * δ_d2 * u_k02 * u_d2 + -(δ_d2 * u_k03 ^ 2 * u_d0) + (6 : ℝ) * δ_d2 * u_k03 * u_k23 * u_d2 + -(δ_d2 * u_k23 * u_d0) + δ_d2 * u_d0 = 0) (hdiff3 : δ_k02 ^ 2 * δ_d0 * u_d2 + -(δ_k02 ^ 2 * δ_d2 * u_d0) + (2 : ℝ) * δ_k02 * δ_k03 * δ_d0 * u_d2 + (2 : ℝ) * δ_k02 * δ_k03 * δ_d2 * u_d0 + (3 : ℝ) * δ_k02 * δ_d0 ^ 2 * u_k01 + δ_k02 * δ_d0 ^ 2 + (-3 : ℝ) * δ_k02 * δ_d2 ^ 2 * u_k23 + -(δ_k02 * δ_d2 ^ 2) + (3 : ℝ) * δ_k02 * u_k01 * u_d0 ^ 2 + (-3 : ℝ) * δ_k02 * u_k23 * u_d2 ^ 2 + -(δ_k02 * u_d0 ^ 2) + δ_k02 * u_d2 ^ 2 + ((-1 : ℝ) / 2) * δ_k03 ^ 3 + δ_k03 ^ 2 * δ_d0 * u_d2 + -(δ_k03 ^ 2 * δ_d2 * u_d0) + -(δ_k03 * δ_d0 ^ 2 * u_k01) + (-3 : ℝ) * δ_k03 * δ_d0 ^ 2 + (2 : ℝ) * δ_k03 * δ_d0 * δ_d2 * u_k02 + (-2 : ℝ) * δ_k03 * δ_d0 * δ_d2 * u_k03 + -(δ_k03 * δ_d2 ^ 2 * u_k23) + (-3 : ℝ) * δ_k03 * δ_d2 ^ 2 + δ_k03 * u_k01 * u_d0 ^ 2 + (2 : ℝ) * δ_k03 * u_k02 * u_d0 * u_d2 + ((-3 : ℝ) / 2) * δ_k03 * u_k03 ^ 2 + (2 : ℝ) * δ_k03 * u_k03 * u_d0 * u_d2 + δ_k03 * u_k23 * u_d2 ^ 2 + (-3 : ℝ) * δ_k03 * u_d0 ^ 2 + (-3 : ℝ) * δ_k03 * u_d2 ^ 2 + ((3 : ℝ) / 2) * δ_k03 + (6 : ℝ) * δ_d0 * u_k01 * u_k02 * u_d0 + -(δ_d0 * u_k01 * u_k23 * u_d2) + -(δ_d0 * u_k01 * u_d2) + -(δ_d0 * u_k02 ^ 2 * u_d2) + δ_d0 * u_k03 ^ 2 * u_d2 + (-6 : ℝ) * δ_d0 * u_k03 * u_d0 + δ_d0 * u_k23 * u_d2 + δ_d0 * u_d2 + δ_d2 * u_k01 * u_k23 * u_d0 + -(δ_d2 * u_k01 * u_d0) + δ_d2 * u_k02 ^ 2 * u_d0 + (-6 : ℝ) * δ_d2 * u_k02 * u_k23 * u_d2 + -(δ_d2 * u_k03 ^ 2 * u_d0) + (6 : ℝ) * δ_d2 * u_k03 * u_d2 + δ_d2 * u_k23 * u_d0 + -(δ_d2 * u_d0) = 0) :
    (100 : ℝ) * δ_d2 + (((-27 : ℝ) * δ_k02 ^ 2 + (162 : ℝ) * δ_k02 * δ_d0 * u_d0 + (69 : ℝ) * δ_k02 * δ_d0 * u_d2 + (39 : ℝ) * δ_k02 * δ_d2 * u_d0 + (354 : ℝ) * δ_k02 * δ_d2 * u_d2 + (138 : ℝ) * δ_k03 * δ_d0 * u_d2 + (-78 : ℝ) * δ_k03 * δ_d2 * u_d0 + (-9 : ℝ) * δ_d0 ^ 2 * u_k01 + (162 : ℝ) * δ_d0 ^ 2 * u_k02 + (54 : ℝ) * δ_d0 ^ 2 * u_k03 + (-147 : ℝ) * δ_d0 ^ 2 + (118 : ℝ) * δ_d0 * δ_d2 * u_k01 + (108 : ℝ) * δ_d0 * δ_d2 * u_k02 + (-108 : ℝ) * δ_d0 * δ_d2 * u_k03 + (54 : ℝ) * δ_d0 * δ_d2 * u_k23 + (-172 : ℝ) * δ_d0 * δ_d2 + (354 : ℝ) * δ_d2 ^ 2 * u_k02 + (118 : ℝ) * δ_d2 ^ 2 * u_k03 + (-99 : ℝ) * δ_d2 ^ 2 * u_k23 + (-177 : ℝ) * δ_d2 ^ 2 + (99 : ℝ) * u_k01 * u_d0 ^ 2 + (-118 : ℝ) * u_k01 * u_d0 * u_d2 + (-81 : ℝ) * u_k02 ^ 2 + (162 : ℝ) * u_k02 * u_d0 ^ 2 + (108 : ℝ) * u_k02 * u_d0 * u_d2 + (354 : ℝ) * u_k02 * u_d2 ^ 2 + (-54 : ℝ) * u_k03 * u_d0 ^ 2 + (108 : ℝ) * u_k03 * u_d0 * u_d2 + (-118 : ℝ) * u_k03 * u_d2 ^ 2 + (-54 : ℝ) * u_k23 * u_d0 * u_d2 + (9 : ℝ) * u_k23 * u_d2 ^ 2 + (-177 : ℝ) * u_d0 ^ 2 + (-172 : ℝ) * u_d0 * u_d2 + (-147 : ℝ) * u_d2 ^ 2 + (81 : ℝ)) * δ_k02 + (((-15 : ℝ) / 2) * δ_k03 ^ 2 + (-162 : ℝ) * δ_k03 * δ_d0 * u_d0 + (69 : ℝ) * δ_k03 * δ_d0 * u_d2 + (39 : ℝ) * δ_k03 * δ_d2 * u_d0 + (-354 : ℝ) * δ_k03 * δ_d2 * u_d2 + (147 : ℝ) * δ_d0 ^ 2 * u_k01 + (-54 : ℝ) * δ_d0 ^ 2 * u_k02 + (-162 : ℝ) * δ_d0 ^ 2 * u_k03 + (9 : ℝ) * δ_d0 ^ 2 + (-118 : ℝ) * δ_d0 * δ_d2 * u_k01 + (30 : ℝ) * δ_d0 * δ_d2 * u_k02 + (-30 : ℝ) * δ_d0 * δ_d2 * u_k03 + (54 : ℝ) * δ_d0 * δ_d2 * u_k23 + (64 : ℝ) * δ_d0 * δ_d2 + (118 : ℝ) * δ_d2 ^ 2 * u_k02 + (354 : ℝ) * δ_d2 ^ 2 * u_k03 + (-177 : ℝ) * δ_d2 ^ 2 * u_k23 + (-99 : ℝ) * δ_d2 ^ 2 + (177 : ℝ) * u_k01 * u_d0 ^ 2 + (-118 : ℝ) * u_k01 * u_d0 * u_d2 + (54 : ℝ) * u_k02 * u_d0 ^ 2 + (30 : ℝ) * u_k02 * u_d0 * u_d2 + (-118 : ℝ) * u_k02 * u_d2 ^ 2 + ((-45 : ℝ) / 2) * u_k03 ^ 2 + (-162 : ℝ) * u_k03 * u_d0 ^ 2 + (30 : ℝ) * u_k03 * u_d0 * u_d2 + (354 : ℝ) * u_k03 * u_d2 ^ 2 + (54 : ℝ) * u_k23 * u_d0 * u_d2 + (-147 : ℝ) * u_k23 * u_d2 ^ 2 + (-99 : ℝ) * u_d0 ^ 2 + (-64 : ℝ) * u_d0 * u_d2 + (9 : ℝ) * u_d2 ^ 2 + ((45 : ℝ) / 2)) * δ_k03 + ((-354 : ℝ) * u_k01 ^ 2 * u_d0 + (90 : ℝ) * u_k01 * u_k02 * u_d0 + (118 : ℝ) * u_k01 * u_k02 * u_d2 + (324 : ℝ) * u_k01 * u_k03 * u_d0 + (118 : ℝ) * u_k01 * u_k03 * u_d2 + (-69 : ℝ) * u_k01 * u_k23 * u_d2 + (-69 : ℝ) * u_k01 * u_d2 + (162 : ℝ) * u_k02 ^ 2 * u_d0 + (39 : ℝ) * u_k02 ^ 2 * u_d2 + (-54 : ℝ) * u_k02 * u_k23 * u_d2 + (-324 : ℝ) * u_k02 * u_d0 + (-172 : ℝ) * u_k02 * u_d2 + (-162 : ℝ) * u_k03 ^ 2 * u_d0 + (-39 : ℝ) * u_k03 ^ 2 * u_d2 + (54 : ℝ) * u_k03 * u_k23 * u_d2 + (-90 : ℝ) * u_k03 * u_d0 + (-64 : ℝ) * u_k03 * u_d2 + (69 : ℝ) * u_k23 * u_d2 + (354 : ℝ) * u_d0 + (69 : ℝ) * u_d2) * δ_d0 + ((-118 : ℝ) * u_k01 * u_k02 * u_d0 + (118 : ℝ) * u_k01 * u_k03 * u_d0 + (-39 : ℝ) * u_k01 * u_k23 * u_d0 + (39 : ℝ) * u_k01 * u_d0 + (69 : ℝ) * u_k02 ^ 2 * u_d0 + (354 : ℝ) * u_k02 ^ 2 * u_d2 + (54 : ℝ) * u_k02 * u_k23 * u_d0 + (-90 : ℝ) * u_k02 * u_k23 * u_d2 + (-172 : ℝ) * u_k02 * u_d0 + (-324 : ℝ) * u_k02 * u_d2 + (-69 : ℝ) * u_k03 ^ 2 * u_d0 + (-354 : ℝ) * u_k03 ^ 2 * u_d2 + (54 : ℝ) * u_k03 * u_k23 * u_d0 + (324 : ℝ) * u_k03 * u_k23 * u_d2 + (64 : ℝ) * u_k03 * u_d0 + (90 : ℝ) * u_k03 * u_d2 + (-162 : ℝ) * u_k23 ^ 2 * u_d2 + (-39 : ℝ) * u_k23 * u_d0 + (39 : ℝ) * u_d0 + (162 : ℝ) * u_d2 + (-100 : ℝ)) * δ_d2) = 0 := by
  linear_combination (-59 : ℝ) * hdiff0 + (-27 : ℝ) * hdiff1 + (54 : ℝ) * hdiff2 + (15 : ℝ) * hdiff3

private lemma box2_hq3_0 (δ_k02 : ℝ) (δ_k03 : ℝ) (δ_d0 : ℝ) (δ_d2 : ℝ) (u_k01 : ℝ) (u_k02 : ℝ) (u_k03 : ℝ) (u_k23 : ℝ) (u_d0 : ℝ) (u_d2 : ℝ)
    (h_δ_k02 : |δ_k02| ≤ ((1 : ℝ) / 4096)) (h_δ_k03 : |δ_k03| ≤ ((1 : ℝ) / 4096)) (h_δ_d0 : |δ_d0| ≤ ((1 : ℝ) / 8192)) (h_δ_d2 : |δ_d2| ≤ ((1 : ℝ) / 8192)) (h_u_k01 : |u_k01 - ((31859589 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_k02 : |u_k02 - ((31859589 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_k03 : |u_k03 - ((7043619 : ℝ) / 4194304)| ≤ ((1 : ℝ) / 4096)) (h_u_k23 : |u_k23 - ((31859589 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_d0 : |u_d0 - ((11377825 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) (h_u_d2 : |u_d2 - ((11377825 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) :
    |(-27 : ℝ) * δ_k02 ^ 2 + (162 : ℝ) * δ_k02 * δ_d0 * u_d0 + (69 : ℝ) * δ_k02 * δ_d0 * u_d2 + (39 : ℝ) * δ_k02 * δ_d2 * u_d0 + (354 : ℝ) * δ_k02 * δ_d2 * u_d2 + (138 : ℝ) * δ_k03 * δ_d0 * u_d2 + (-78 : ℝ) * δ_k03 * δ_d2 * u_d0 + (-9 : ℝ) * δ_d0 ^ 2 * u_k01 + (162 : ℝ) * δ_d0 ^ 2 * u_k02 + (54 : ℝ) * δ_d0 ^ 2 * u_k03 + (-147 : ℝ) * δ_d0 ^ 2 + (118 : ℝ) * δ_d0 * δ_d2 * u_k01 + (108 : ℝ) * δ_d0 * δ_d2 * u_k02 + (-108 : ℝ) * δ_d0 * δ_d2 * u_k03 + (54 : ℝ) * δ_d0 * δ_d2 * u_k23 + (-172 : ℝ) * δ_d0 * δ_d2 + (354 : ℝ) * δ_d2 ^ 2 * u_k02 + (118 : ℝ) * δ_d2 ^ 2 * u_k03 + (-99 : ℝ) * δ_d2 ^ 2 * u_k23 + (-177 : ℝ) * δ_d2 ^ 2 + (99 : ℝ) * u_k01 * u_d0 ^ 2 + (-118 : ℝ) * u_k01 * u_d0 * u_d2 + (-81 : ℝ) * u_k02 ^ 2 + (162 : ℝ) * u_k02 * u_d0 ^ 2 + (108 : ℝ) * u_k02 * u_d0 * u_d2 + (354 : ℝ) * u_k02 * u_d2 ^ 2 + (-54 : ℝ) * u_k03 * u_d0 ^ 2 + (108 : ℝ) * u_k03 * u_d0 * u_d2 + (-118 : ℝ) * u_k03 * u_d2 ^ 2 + (-54 : ℝ) * u_k23 * u_d0 * u_d2 + (9 : ℝ) * u_k23 * u_d2 ^ 2 + (-177 : ℝ) * u_d0 ^ 2 + (-172 : ℝ) * u_d0 * u_d2 + (-147 : ℝ) * u_d2 ^ 2 + (81 : ℝ)| ≤ ((5479 : ℝ) / 5000) := by
  have hd0 : |((-27 : ℝ) * δ_k02 ^ 2) - ((-27 : ℝ) * ((0 : ℝ) ^ 2))| ≤ ((1 : ℝ) / 100000) := abs_csq (by simpa [sub_zero] using h_δ_k02 : |δ_k02 - 0| ≤ rk) (by norm_num)
  have hd1 : |((162 : ℝ) * δ_k02 * δ_d0 * u_d0) - ((162 : ℝ) * ((0 : ℝ) * (0 : ℝ) * d2c))| ≤ ((1 : ℝ) / 100000) := abs_c3 (by simpa [sub_zero] using h_δ_k02 : |δ_k02 - 0| ≤ rk) (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_d0 (by norm_num)
  have hd2 : |((69 : ℝ) * δ_k02 * δ_d0 * u_d2) - ((69 : ℝ) * ((0 : ℝ) * (0 : ℝ) * d2c))| ≤ ((1 : ℝ) / 100000) := abs_c3 (by simpa [sub_zero] using h_δ_k02 : |δ_k02 - 0| ≤ rk) (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_d2 (by norm_num)
  have hd3 : |((39 : ℝ) * δ_k02 * δ_d2 * u_d0) - ((39 : ℝ) * ((0 : ℝ) * (0 : ℝ) * d2c))| ≤ ((1 : ℝ) / 100000) := abs_c3 (by simpa [sub_zero] using h_δ_k02 : |δ_k02 - 0| ≤ rk) (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) h_u_d0 (by norm_num)
  have hd4 : |((354 : ℝ) * δ_k02 * δ_d2 * u_d2) - ((354 : ℝ) * ((0 : ℝ) * (0 : ℝ) * d2c))| ≤ ((1 : ℝ) / 100000) := abs_c3 (by simpa [sub_zero] using h_δ_k02 : |δ_k02 - 0| ≤ rk) (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) h_u_d2 (by norm_num)
  have hd5 : |((138 : ℝ) * δ_k03 * δ_d0 * u_d2) - ((138 : ℝ) * ((0 : ℝ) * (0 : ℝ) * d2c))| ≤ ((1 : ℝ) / 100000) := abs_c3 (by simpa [sub_zero] using h_δ_k03 : |δ_k03 - 0| ≤ rk) (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_d2 (by norm_num)
  have hd6 : |((-78 : ℝ) * δ_k03 * δ_d2 * u_d0) - ((-78 : ℝ) * ((0 : ℝ) * (0 : ℝ) * d2c))| ≤ ((1 : ℝ) / 100000) := abs_c3 (by simpa [sub_zero] using h_δ_k03 : |δ_k03 - 0| ≤ rk) (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) h_u_d0 (by norm_num)
  have hd7 : |((-9 : ℝ) * δ_d0 ^ 2 * u_k01) - ((-9 : ℝ) * ((0 : ℝ) ^ 2 * a2))| ≤ ((1 : ℝ) / 100000) := abs_c2sq (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_k01 (by norm_num)
  have hd8 : |((162 : ℝ) * δ_d0 ^ 2 * u_k02) - ((162 : ℝ) * ((0 : ℝ) ^ 2 * a2))| ≤ ((1 : ℝ) / 100000) := abs_c2sq (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_k02 (by norm_num)
  have hd9 : |((54 : ℝ) * δ_d0 ^ 2 * u_k03) - ((54 : ℝ) * ((0 : ℝ) ^ 2 * b2))| ≤ ((1 : ℝ) / 100000) := abs_c2sq (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_k03 (by norm_num)
  have hd10 : |((-147 : ℝ) * δ_d0 ^ 2) - ((-147 : ℝ) * ((0 : ℝ) ^ 2))| ≤ ((1 : ℝ) / 100000) := abs_csq (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) (by norm_num)
  have hd11 : |((118 : ℝ) * δ_d0 * δ_d2 * u_k01) - ((118 : ℝ) * ((0 : ℝ) * (0 : ℝ) * a2))| ≤ ((1 : ℝ) / 100000) := abs_c3 (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) h_u_k01 (by norm_num)
  have hd12 : |((108 : ℝ) * δ_d0 * δ_d2 * u_k02) - ((108 : ℝ) * ((0 : ℝ) * (0 : ℝ) * a2))| ≤ ((1 : ℝ) / 100000) := abs_c3 (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) h_u_k02 (by norm_num)
  have hd13 : |((-108 : ℝ) * δ_d0 * δ_d2 * u_k03) - ((-108 : ℝ) * ((0 : ℝ) * (0 : ℝ) * b2))| ≤ ((1 : ℝ) / 100000) := abs_c3 (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) h_u_k03 (by norm_num)
  have hd14 : |((54 : ℝ) * δ_d0 * δ_d2 * u_k23) - ((54 : ℝ) * ((0 : ℝ) * (0 : ℝ) * a2))| ≤ ((1 : ℝ) / 100000) := abs_c3 (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) h_u_k23 (by norm_num)
  have hd15 : |((-172 : ℝ) * δ_d0 * δ_d2) - ((-172 : ℝ) * ((0 : ℝ) * (0 : ℝ)))| ≤ ((1 : ℝ) / 100000) := abs_c2 (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) (by norm_num)
  have hd16 : |((354 : ℝ) * δ_d2 ^ 2 * u_k02) - ((354 : ℝ) * ((0 : ℝ) ^ 2 * a2))| ≤ ((1 : ℝ) / 50000) := abs_c2sq (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) h_u_k02 (by norm_num)
  have hd17 : |((118 : ℝ) * δ_d2 ^ 2 * u_k03) - ((118 : ℝ) * ((0 : ℝ) ^ 2 * b2))| ≤ ((1 : ℝ) / 100000) := abs_c2sq (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) h_u_k03 (by norm_num)
  have hd18 : |((-99 : ℝ) * δ_d2 ^ 2 * u_k23) - ((-99 : ℝ) * ((0 : ℝ) ^ 2 * a2))| ≤ ((1 : ℝ) / 100000) := abs_c2sq (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) h_u_k23 (by norm_num)
  have hd19 : |((-177 : ℝ) * δ_d2 ^ 2) - ((-177 : ℝ) * ((0 : ℝ) ^ 2))| ≤ ((1 : ℝ) / 100000) := abs_csq (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) (by norm_num)
  have hd20 : |((99 : ℝ) * u_k01 * u_d0 ^ 2) - ((99 : ℝ) * (a2 * d2c ^ 2))| ≤ ((169 : ℝ) / 4000) := abs_cb2 h_u_k01 h_u_d0 (by norm_num)
  have hd21 : |((-118 : ℝ) * u_k01 * u_d0 * u_d2) - ((-118 : ℝ) * (a2 * d2c * d2c))| ≤ ((1259 : ℝ) / 25000) := abs_c3 h_u_k01 h_u_d0 h_u_d2 (by norm_num)
  have hd22 : |((-81 : ℝ) * u_k02 ^ 2) - ((-81 : ℝ) * (a2 ^ 2))| ≤ ((939 : ℝ) / 12500) := abs_csq h_u_k02 (by norm_num)
  have hd23 : |((162 : ℝ) * u_k02 * u_d0 ^ 2) - ((162 : ℝ) * (a2 * d2c ^ 2))| ≤ ((3457 : ℝ) / 50000) := abs_cb2 h_u_k02 h_u_d0 (by norm_num)
  have hd24 : |((108 : ℝ) * u_k02 * u_d0 * u_d2) - ((108 : ℝ) * (a2 * d2c * d2c))| ≤ ((461 : ℝ) / 10000) := abs_c3 h_u_k02 h_u_d0 h_u_d2 (by norm_num)
  have hd25 : |((354 : ℝ) * u_k02 * u_d2 ^ 2) - ((354 : ℝ) * (a2 * d2c ^ 2))| ≤ ((3777 : ℝ) / 25000) := abs_cb2 h_u_k02 h_u_d2 (by norm_num)
  have hd26 : |((-54 : ℝ) * u_k03 * u_d0 ^ 2) - ((-54 : ℝ) * (b2 * d2c ^ 2))| ≤ ((2109 : ℝ) / 100000) := abs_cb2 h_u_k03 h_u_d0 (by norm_num)
  have hd27 : |((108 : ℝ) * u_k03 * u_d0 * u_d2) - ((108 : ℝ) * (b2 * d2c * d2c))| ≤ ((4217 : ℝ) / 100000) := abs_c3 h_u_k03 h_u_d0 h_u_d2 (by norm_num)
  have hd28 : |((-118 : ℝ) * u_k03 * u_d2 ^ 2) - ((-118 : ℝ) * (b2 * d2c ^ 2))| ≤ ((4607 : ℝ) / 100000) := abs_cb2 h_u_k03 h_u_d2 (by norm_num)
  have hd29 : |((-54 : ℝ) * u_k23 * u_d0 * u_d2) - ((-54 : ℝ) * (a2 * d2c * d2c))| ≤ ((461 : ℝ) / 20000) := abs_c3 h_u_k23 h_u_d0 h_u_d2 (by norm_num)
  have hd30 : |((9 : ℝ) * u_k23 * u_d2 ^ 2) - ((9 : ℝ) * (a2 * d2c ^ 2))| ≤ ((77 : ℝ) / 20000) := abs_cb2 h_u_k23 h_u_d2 (by norm_num)
  have hd31 : |((-177 : ℝ) * u_d0 ^ 2) - ((-177 : ℝ) * (d2c ^ 2))| ≤ ((2931 : ℝ) / 100000) := abs_csq h_u_d0 (by norm_num)
  have hd32 : |((-172 : ℝ) * u_d0 * u_d2) - ((-172 : ℝ) * (d2c * d2c))| ≤ ((2849 : ℝ) / 100000) := abs_c2 h_u_d0 h_u_d2 (by norm_num)
  have hd33 : |((-147 : ℝ) * u_d2 ^ 2) - ((-147 : ℝ) * (d2c ^ 2))| ≤ ((487 : ℝ) / 20000) := abs_csq h_u_d2 (by norm_num)
  have hd34 : |((81 : ℝ)) - ((81 : ℝ))| ≤ (0 : ℝ) := (by simp : |(81 : ℝ) - (81 : ℝ)| ≤ 0)
  have htot := (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff hd0 hd1) hd2) hd3) hd4) hd5) hd6) hd7) hd8) hd9) hd10) hd11) hd12) hd13) hd14) hd15) hd16) hd17) hd18) hd19) hd20) hd21) hd22) hd23) hd24) hd25) hd26) hd27) hd28) hd29) hd30) hd31) hd32) hd33) hd34)
  have htri := abs_tri_diff htot
  exact htri.trans (by norm_num)

private lemma box2_hq3_1 (δ_k03 : ℝ) (δ_d0 : ℝ) (δ_d2 : ℝ) (u_k01 : ℝ) (u_k02 : ℝ) (u_k03 : ℝ) (u_k23 : ℝ) (u_d0 : ℝ) (u_d2 : ℝ)
    (h_δ_k03 : |δ_k03| ≤ ((1 : ℝ) / 4096)) (h_δ_d0 : |δ_d0| ≤ ((1 : ℝ) / 8192)) (h_δ_d2 : |δ_d2| ≤ ((1 : ℝ) / 8192)) (h_u_k01 : |u_k01 - ((31859589 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_k02 : |u_k02 - ((31859589 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_k03 : |u_k03 - ((7043619 : ℝ) / 4194304)| ≤ ((1 : ℝ) / 4096)) (h_u_k23 : |u_k23 - ((31859589 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_d0 : |u_d0 - ((11377825 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) (h_u_d2 : |u_d2 - ((11377825 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) :
    |((-15 : ℝ) / 2) * δ_k03 ^ 2 + (-162 : ℝ) * δ_k03 * δ_d0 * u_d0 + (69 : ℝ) * δ_k03 * δ_d0 * u_d2 + (39 : ℝ) * δ_k03 * δ_d2 * u_d0 + (-354 : ℝ) * δ_k03 * δ_d2 * u_d2 + (147 : ℝ) * δ_d0 ^ 2 * u_k01 + (-54 : ℝ) * δ_d0 ^ 2 * u_k02 + (-162 : ℝ) * δ_d0 ^ 2 * u_k03 + (9 : ℝ) * δ_d0 ^ 2 + (-118 : ℝ) * δ_d0 * δ_d2 * u_k01 + (30 : ℝ) * δ_d0 * δ_d2 * u_k02 + (-30 : ℝ) * δ_d0 * δ_d2 * u_k03 + (54 : ℝ) * δ_d0 * δ_d2 * u_k23 + (64 : ℝ) * δ_d0 * δ_d2 + (118 : ℝ) * δ_d2 ^ 2 * u_k02 + (354 : ℝ) * δ_d2 ^ 2 * u_k03 + (-177 : ℝ) * δ_d2 ^ 2 * u_k23 + (-99 : ℝ) * δ_d2 ^ 2 + (177 : ℝ) * u_k01 * u_d0 ^ 2 + (-118 : ℝ) * u_k01 * u_d0 * u_d2 + (54 : ℝ) * u_k02 * u_d0 ^ 2 + (30 : ℝ) * u_k02 * u_d0 * u_d2 + (-118 : ℝ) * u_k02 * u_d2 ^ 2 + ((-45 : ℝ) / 2) * u_k03 ^ 2 + (-162 : ℝ) * u_k03 * u_d0 ^ 2 + (30 : ℝ) * u_k03 * u_d0 * u_d2 + (354 : ℝ) * u_k03 * u_d2 ^ 2 + (54 : ℝ) * u_k23 * u_d0 * u_d2 + (-147 : ℝ) * u_k23 * u_d2 ^ 2 + (-99 : ℝ) * u_d0 ^ 2 + (-64 : ℝ) * u_d0 * u_d2 + (9 : ℝ) * u_d2 ^ 2 + ((45 : ℝ) / 2)| ≤ ((1701 : ℝ) / 2000) := by
  have hd0 : |(((-15 : ℝ) / 2) * δ_k03 ^ 2) - (((-15 : ℝ) / 2) * ((0 : ℝ) ^ 2))| ≤ ((1 : ℝ) / 100000) := abs_csq (by simpa [sub_zero] using h_δ_k03 : |δ_k03 - 0| ≤ rk) (by norm_num)
  have hd1 : |((-162 : ℝ) * δ_k03 * δ_d0 * u_d0) - ((-162 : ℝ) * ((0 : ℝ) * (0 : ℝ) * d2c))| ≤ ((1 : ℝ) / 100000) := abs_c3 (by simpa [sub_zero] using h_δ_k03 : |δ_k03 - 0| ≤ rk) (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_d0 (by norm_num)
  have hd2 : |((69 : ℝ) * δ_k03 * δ_d0 * u_d2) - ((69 : ℝ) * ((0 : ℝ) * (0 : ℝ) * d2c))| ≤ ((1 : ℝ) / 100000) := abs_c3 (by simpa [sub_zero] using h_δ_k03 : |δ_k03 - 0| ≤ rk) (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_d2 (by norm_num)
  have hd3 : |((39 : ℝ) * δ_k03 * δ_d2 * u_d0) - ((39 : ℝ) * ((0 : ℝ) * (0 : ℝ) * d2c))| ≤ ((1 : ℝ) / 100000) := abs_c3 (by simpa [sub_zero] using h_δ_k03 : |δ_k03 - 0| ≤ rk) (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) h_u_d0 (by norm_num)
  have hd4 : |((-354 : ℝ) * δ_k03 * δ_d2 * u_d2) - ((-354 : ℝ) * ((0 : ℝ) * (0 : ℝ) * d2c))| ≤ ((1 : ℝ) / 100000) := abs_c3 (by simpa [sub_zero] using h_δ_k03 : |δ_k03 - 0| ≤ rk) (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) h_u_d2 (by norm_num)
  have hd5 : |((147 : ℝ) * δ_d0 ^ 2 * u_k01) - ((147 : ℝ) * ((0 : ℝ) ^ 2 * a2))| ≤ ((1 : ℝ) / 100000) := abs_c2sq (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_k01 (by norm_num)
  have hd6 : |((-54 : ℝ) * δ_d0 ^ 2 * u_k02) - ((-54 : ℝ) * ((0 : ℝ) ^ 2 * a2))| ≤ ((1 : ℝ) / 100000) := abs_c2sq (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_k02 (by norm_num)
  have hd7 : |((-162 : ℝ) * δ_d0 ^ 2 * u_k03) - ((-162 : ℝ) * ((0 : ℝ) ^ 2 * b2))| ≤ ((1 : ℝ) / 100000) := abs_c2sq (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_k03 (by norm_num)
  have hd8 : |((9 : ℝ) * δ_d0 ^ 2) - ((9 : ℝ) * ((0 : ℝ) ^ 2))| ≤ ((1 : ℝ) / 100000) := abs_csq (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) (by norm_num)
  have hd9 : |((-118 : ℝ) * δ_d0 * δ_d2 * u_k01) - ((-118 : ℝ) * ((0 : ℝ) * (0 : ℝ) * a2))| ≤ ((1 : ℝ) / 100000) := abs_c3 (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) h_u_k01 (by norm_num)
  have hd10 : |((30 : ℝ) * δ_d0 * δ_d2 * u_k02) - ((30 : ℝ) * ((0 : ℝ) * (0 : ℝ) * a2))| ≤ ((1 : ℝ) / 100000) := abs_c3 (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) h_u_k02 (by norm_num)
  have hd11 : |((-30 : ℝ) * δ_d0 * δ_d2 * u_k03) - ((-30 : ℝ) * ((0 : ℝ) * (0 : ℝ) * b2))| ≤ ((1 : ℝ) / 100000) := abs_c3 (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) h_u_k03 (by norm_num)
  have hd12 : |((54 : ℝ) * δ_d0 * δ_d2 * u_k23) - ((54 : ℝ) * ((0 : ℝ) * (0 : ℝ) * a2))| ≤ ((1 : ℝ) / 100000) := abs_c3 (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) h_u_k23 (by norm_num)
  have hd13 : |((64 : ℝ) * δ_d0 * δ_d2) - ((64 : ℝ) * ((0 : ℝ) * (0 : ℝ)))| ≤ ((1 : ℝ) / 100000) := abs_c2 (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) (by norm_num)
  have hd14 : |((118 : ℝ) * δ_d2 ^ 2 * u_k02) - ((118 : ℝ) * ((0 : ℝ) ^ 2 * a2))| ≤ ((1 : ℝ) / 100000) := abs_c2sq (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) h_u_k02 (by norm_num)
  have hd15 : |((354 : ℝ) * δ_d2 ^ 2 * u_k03) - ((354 : ℝ) * ((0 : ℝ) ^ 2 * b2))| ≤ ((1 : ℝ) / 100000) := abs_c2sq (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) h_u_k03 (by norm_num)
  have hd16 : |((-177 : ℝ) * δ_d2 ^ 2 * u_k23) - ((-177 : ℝ) * ((0 : ℝ) ^ 2 * a2))| ≤ ((1 : ℝ) / 100000) := abs_c2sq (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) h_u_k23 (by norm_num)
  have hd17 : |((-99 : ℝ) * δ_d2 ^ 2) - ((-99 : ℝ) * ((0 : ℝ) ^ 2))| ≤ ((1 : ℝ) / 100000) := abs_csq (by simpa [sub_zero] using h_δ_d2 : |δ_d2 - 0| ≤ rd) (by norm_num)
  have hd18 : |((177 : ℝ) * u_k01 * u_d0 ^ 2) - ((177 : ℝ) * (a2 * d2c ^ 2))| ≤ ((3777 : ℝ) / 50000) := abs_cb2 h_u_k01 h_u_d0 (by norm_num)
  have hd19 : |((-118 : ℝ) * u_k01 * u_d0 * u_d2) - ((-118 : ℝ) * (a2 * d2c * d2c))| ≤ ((1259 : ℝ) / 25000) := abs_c3 h_u_k01 h_u_d0 h_u_d2 (by norm_num)
  have hd20 : |((54 : ℝ) * u_k02 * u_d0 ^ 2) - ((54 : ℝ) * (a2 * d2c ^ 2))| ≤ ((461 : ℝ) / 20000) := abs_cb2 h_u_k02 h_u_d0 (by norm_num)
  have hd21 : |((30 : ℝ) * u_k02 * u_d0 * u_d2) - ((30 : ℝ) * (a2 * d2c * d2c))| ≤ ((1281 : ℝ) / 100000) := abs_c3 h_u_k02 h_u_d0 h_u_d2 (by norm_num)
  have hd22 : |((-118 : ℝ) * u_k02 * u_d2 ^ 2) - ((-118 : ℝ) * (a2 * d2c ^ 2))| ≤ ((1259 : ℝ) / 25000) := abs_cb2 h_u_k02 h_u_d2 (by norm_num)
  have hd23 : |(((-45 : ℝ) / 2) * u_k03 ^ 2) - (((-45 : ℝ) / 2) * (b2 ^ 2))| ≤ ((923 : ℝ) / 50000) := abs_csq h_u_k03 (by norm_num)
  have hd24 : |((-162 : ℝ) * u_k03 * u_d0 ^ 2) - ((-162 : ℝ) * (b2 * d2c ^ 2))| ≤ ((253 : ℝ) / 4000) := abs_cb2 h_u_k03 h_u_d0 (by norm_num)
  have hd25 : |((30 : ℝ) * u_k03 * u_d0 * u_d2) - ((30 : ℝ) * (b2 * d2c * d2c))| ≤ ((293 : ℝ) / 25000) := abs_c3 h_u_k03 h_u_d0 h_u_d2 (by norm_num)
  have hd26 : |((354 : ℝ) * u_k03 * u_d2 ^ 2) - ((354 : ℝ) * (b2 * d2c ^ 2))| ≤ ((691 : ℝ) / 5000) := abs_cb2 h_u_k03 h_u_d2 (by norm_num)
  have hd27 : |((54 : ℝ) * u_k23 * u_d0 * u_d2) - ((54 : ℝ) * (a2 * d2c * d2c))| ≤ ((461 : ℝ) / 20000) := abs_c3 h_u_k23 h_u_d0 h_u_d2 (by norm_num)
  have hd28 : |((-147 : ℝ) * u_k23 * u_d2 ^ 2) - ((-147 : ℝ) * (a2 * d2c ^ 2))| ≤ ((3137 : ℝ) / 50000) := abs_cb2 h_u_k23 h_u_d2 (by norm_num)
  have hd29 : |((-99 : ℝ) * u_d0 ^ 2) - ((-99 : ℝ) * (d2c ^ 2))| ≤ ((41 : ℝ) / 2500) := abs_csq h_u_d0 (by norm_num)
  have hd30 : |((-64 : ℝ) * u_d0 * u_d2) - ((-64 : ℝ) * (d2c * d2c))| ≤ ((53 : ℝ) / 5000) := abs_c2 h_u_d0 h_u_d2 (by norm_num)
  have hd31 : |((9 : ℝ) * u_d2 ^ 2) - ((9 : ℝ) * (d2c ^ 2))| ≤ ((3 : ℝ) / 2000) := abs_csq h_u_d2 (by norm_num)
  have hd32 : |(((45 : ℝ) / 2)) - (((45 : ℝ) / 2))| ≤ (0 : ℝ) := (by simp : |((45 : ℝ) / 2) - ((45 : ℝ) / 2)| ≤ 0)
  have htot := (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff hd0 hd1) hd2) hd3) hd4) hd5) hd6) hd7) hd8) hd9) hd10) hd11) hd12) hd13) hd14) hd15) hd16) hd17) hd18) hd19) hd20) hd21) hd22) hd23) hd24) hd25) hd26) hd27) hd28) hd29) hd30) hd31) hd32)
  have htri := abs_tri_diff htot
  exact htri.trans (by norm_num)

private lemma box2_hq3_2 (u_k01 : ℝ) (u_k02 : ℝ) (u_k03 : ℝ) (u_k23 : ℝ) (u_d0 : ℝ) (u_d2 : ℝ)
    (h_u_k01 : |u_k01 - ((31859589 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_k02 : |u_k02 - ((31859589 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_k03 : |u_k03 - ((7043619 : ℝ) / 4194304)| ≤ ((1 : ℝ) / 4096)) (h_u_k23 : |u_k23 - ((31859589 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_d0 : |u_d0 - ((11377825 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) (h_u_d2 : |u_d2 - ((11377825 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) :
    |(-354 : ℝ) * u_k01 ^ 2 * u_d0 + (90 : ℝ) * u_k01 * u_k02 * u_d0 + (118 : ℝ) * u_k01 * u_k02 * u_d2 + (324 : ℝ) * u_k01 * u_k03 * u_d0 + (118 : ℝ) * u_k01 * u_k03 * u_d2 + (-69 : ℝ) * u_k01 * u_k23 * u_d2 + (-69 : ℝ) * u_k01 * u_d2 + (162 : ℝ) * u_k02 ^ 2 * u_d0 + (39 : ℝ) * u_k02 ^ 2 * u_d2 + (-54 : ℝ) * u_k02 * u_k23 * u_d2 + (-324 : ℝ) * u_k02 * u_d0 + (-172 : ℝ) * u_k02 * u_d2 + (-162 : ℝ) * u_k03 ^ 2 * u_d0 + (-39 : ℝ) * u_k03 ^ 2 * u_d2 + (54 : ℝ) * u_k03 * u_k23 * u_d2 + (-90 : ℝ) * u_k03 * u_d0 + (-64 : ℝ) * u_k03 * u_d2 + (69 : ℝ) * u_k23 * u_d2 + (354 : ℝ) * u_d0 + (69 : ℝ) * u_d2| ≤ ((36419 : ℝ) / 5000) := by
  have hd0 : |((-354 : ℝ) * u_k01 ^ 2 * u_d0) - ((-354 : ℝ) * (a2 ^ 2 * d2c))| ≤ ((37849 : ℝ) / 100000) := abs_c2sq h_u_k01 h_u_d0 (by norm_num)
  have hd1 : |((90 : ℝ) * u_k01 * u_k02 * u_d0) - ((90 : ℝ) * (a2 * a2 * d2c))| ≤ ((9623 : ℝ) / 100000) := abs_c3 h_u_k01 h_u_k02 h_u_d0 (by norm_num)
  have hd2 : |((118 : ℝ) * u_k01 * u_k02 * u_d2) - ((118 : ℝ) * (a2 * a2 * d2c))| ≤ ((12617 : ℝ) / 100000) := abs_c3 h_u_k01 h_u_k02 h_u_d2 (by norm_num)
  have hd3 : |((324 : ℝ) * u_k01 * u_k03 * u_d0) - ((324 : ℝ) * (a2 * b2 * d2c))| ≤ ((15907 : ℝ) / 50000) := abs_c3 h_u_k01 h_u_k03 h_u_d0 (by norm_num)
  have hd4 : |((118 : ℝ) * u_k01 * u_k03 * u_d2) - ((118 : ℝ) * (a2 * b2 * d2c))| ≤ ((11587 : ℝ) / 100000) := abs_c3 h_u_k01 h_u_k03 h_u_d2 (by norm_num)
  have hd5 : |((-69 : ℝ) * u_k01 * u_k23 * u_d2) - ((-69 : ℝ) * (a2 * a2 * d2c))| ≤ ((3689 : ℝ) / 50000) := abs_c3 h_u_k01 h_u_k23 h_u_d2 (by norm_num)
  have hd6 : |((-69 : ℝ) * u_k01 * u_d2) - ((-69 : ℝ) * (a2 * d2c))| ≤ ((2743 : ℝ) / 100000) := abs_c2 h_u_k01 h_u_d2 (by norm_num)
  have hd7 : |((162 : ℝ) * u_k02 ^ 2 * u_d0) - ((162 : ℝ) * (a2 ^ 2 * d2c))| ≤ ((17321 : ℝ) / 100000) := abs_c2sq h_u_k02 h_u_d0 (by norm_num)
  have hd8 : |((39 : ℝ) * u_k02 ^ 2 * u_d2) - ((39 : ℝ) * (a2 ^ 2 * d2c))| ≤ ((417 : ℝ) / 10000) := abs_c2sq h_u_k02 h_u_d2 (by norm_num)
  have hd9 : |((-54 : ℝ) * u_k02 * u_k23 * u_d2) - ((-54 : ℝ) * (a2 * a2 * d2c))| ≤ ((2887 : ℝ) / 50000) := abs_c3 h_u_k02 h_u_k23 h_u_d2 (by norm_num)
  have hd10 : |((-324 : ℝ) * u_k02 * u_d0) - ((-324 : ℝ) * (a2 * d2c))| ≤ ((12877 : ℝ) / 100000) := abs_c2 h_u_k02 h_u_d0 (by norm_num)
  have hd11 : |((-172 : ℝ) * u_k02 * u_d2) - ((-172 : ℝ) * (a2 * d2c))| ≤ ((1709 : ℝ) / 25000) := abs_c2 h_u_k02 h_u_d2 (by norm_num)
  have hd12 : |((-162 : ℝ) * u_k03 ^ 2 * u_d0) - ((-162 : ℝ) * (b2 ^ 2 * d2c))| ≤ ((3647 : ℝ) / 25000) := abs_c2sq h_u_k03 h_u_d0 (by norm_num)
  have hd13 : |((-39 : ℝ) * u_k03 ^ 2 * u_d2) - ((-39 : ℝ) * (b2 ^ 2 * d2c))| ≤ ((439 : ℝ) / 12500) := abs_c2sq h_u_k03 h_u_d2 (by norm_num)
  have hd14 : |((54 : ℝ) * u_k03 * u_k23 * u_d2) - ((54 : ℝ) * (b2 * a2 * d2c))| ≤ ((5303 : ℝ) / 100000) := abs_c3 h_u_k03 h_u_k23 h_u_d2 (by norm_num)
  have hd15 : |((-90 : ℝ) * u_k03 * u_d0) - ((-90 : ℝ) * (b2 * d2c))| ≤ ((417 : ℝ) / 12500) := abs_c2 h_u_k03 h_u_d0 (by norm_num)
  have hd16 : |((-64 : ℝ) * u_k03 * u_d2) - ((-64 : ℝ) * (b2 * d2c))| ≤ ((593 : ℝ) / 25000) := abs_c2 h_u_k03 h_u_d2 (by norm_num)
  have hd17 : |((69 : ℝ) * u_k23 * u_d2) - ((69 : ℝ) * (a2 * d2c))| ≤ ((2743 : ℝ) / 100000) := abs_c2 h_u_k23 h_u_d2 (by norm_num)
  have hd18 : |((354 : ℝ) * u_d0) - ((354 : ℝ) * ((11377825 : ℝ) / 16777216))| ≤ ((2161 : ℝ) / 50000) := (abs_cmul_diff h_u_d0).trans (by norm_num)
  have hd19 : |((69 : ℝ) * u_d2) - ((69 : ℝ) * ((11377825 : ℝ) / 16777216))| ≤ ((843 : ℝ) / 100000) := (abs_cmul_diff h_u_d2).trans (by norm_num)
  have htot := (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff hd0 hd1) hd2) hd3) hd4) hd5) hd6) hd7) hd8) hd9) hd10) hd11) hd12) hd13) hd14) hd15) hd16) hd17) hd18) hd19)
  have htri := abs_tri_diff htot
  exact htri.trans (by norm_num)

private lemma box2_hq3_3 (u_k01 : ℝ) (u_k02 : ℝ) (u_k03 : ℝ) (u_k23 : ℝ) (u_d0 : ℝ) (u_d2 : ℝ)
    (h_u_k01 : |u_k01 - ((31859589 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_k02 : |u_k02 - ((31859589 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_k03 : |u_k03 - ((7043619 : ℝ) / 4194304)| ≤ ((1 : ℝ) / 4096)) (h_u_k23 : |u_k23 - ((31859589 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_d0 : |u_d0 - ((11377825 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) (h_u_d2 : |u_d2 - ((11377825 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) :
    |(-118 : ℝ) * u_k01 * u_k02 * u_d0 + (118 : ℝ) * u_k01 * u_k03 * u_d0 + (-39 : ℝ) * u_k01 * u_k23 * u_d0 + (39 : ℝ) * u_k01 * u_d0 + (69 : ℝ) * u_k02 ^ 2 * u_d0 + (354 : ℝ) * u_k02 ^ 2 * u_d2 + (54 : ℝ) * u_k02 * u_k23 * u_d0 + (-90 : ℝ) * u_k02 * u_k23 * u_d2 + (-172 : ℝ) * u_k02 * u_d0 + (-324 : ℝ) * u_k02 * u_d2 + (-69 : ℝ) * u_k03 ^ 2 * u_d0 + (-354 : ℝ) * u_k03 ^ 2 * u_d2 + (54 : ℝ) * u_k03 * u_k23 * u_d0 + (324 : ℝ) * u_k03 * u_k23 * u_d2 + (64 : ℝ) * u_k03 * u_d0 + (90 : ℝ) * u_k03 * u_d2 + (-162 : ℝ) * u_k23 ^ 2 * u_d2 + (-39 : ℝ) * u_k23 * u_d0 + (39 : ℝ) * u_d0 + (162 : ℝ) * u_d2 + (-100 : ℝ)| ≤ ((5049 : ℝ) / 1000) := by
  have hd0 : |((-118 : ℝ) * u_k01 * u_k02 * u_d0) - ((-118 : ℝ) * (a2 * a2 * d2c))| ≤ ((12617 : ℝ) / 100000) := abs_c3 h_u_k01 h_u_k02 h_u_d0 (by norm_num)
  have hd1 : |((118 : ℝ) * u_k01 * u_k03 * u_d0) - ((118 : ℝ) * (a2 * b2 * d2c))| ≤ ((11587 : ℝ) / 100000) := abs_c3 h_u_k01 h_u_k03 h_u_d0 (by norm_num)
  have hd2 : |((-39 : ℝ) * u_k01 * u_k23 * u_d0) - ((-39 : ℝ) * (a2 * a2 * d2c))| ≤ ((417 : ℝ) / 10000) := abs_c3 h_u_k01 h_u_k23 h_u_d0 (by norm_num)
  have hd3 : |((39 : ℝ) * u_k01 * u_d0) - ((39 : ℝ) * (a2 * d2c))| ≤ ((31 : ℝ) / 2000) := abs_c2 h_u_k01 h_u_d0 (by norm_num)
  have hd4 : |((69 : ℝ) * u_k02 ^ 2 * u_d0) - ((69 : ℝ) * (a2 ^ 2 * d2c))| ≤ ((3689 : ℝ) / 50000) := abs_c2sq h_u_k02 h_u_d0 (by norm_num)
  have hd5 : |((354 : ℝ) * u_k02 ^ 2 * u_d2) - ((354 : ℝ) * (a2 ^ 2 * d2c))| ≤ ((37849 : ℝ) / 100000) := abs_c2sq h_u_k02 h_u_d2 (by norm_num)
  have hd6 : |((54 : ℝ) * u_k02 * u_k23 * u_d0) - ((54 : ℝ) * (a2 * a2 * d2c))| ≤ ((2887 : ℝ) / 50000) := abs_c3 h_u_k02 h_u_k23 h_u_d0 (by norm_num)
  have hd7 : |((-90 : ℝ) * u_k02 * u_k23 * u_d2) - ((-90 : ℝ) * (a2 * a2 * d2c))| ≤ ((9623 : ℝ) / 100000) := abs_c3 h_u_k02 h_u_k23 h_u_d2 (by norm_num)
  have hd8 : |((-172 : ℝ) * u_k02 * u_d0) - ((-172 : ℝ) * (a2 * d2c))| ≤ ((1709 : ℝ) / 25000) := abs_c2 h_u_k02 h_u_d0 (by norm_num)
  have hd9 : |((-324 : ℝ) * u_k02 * u_d2) - ((-324 : ℝ) * (a2 * d2c))| ≤ ((12877 : ℝ) / 100000) := abs_c2 h_u_k02 h_u_d2 (by norm_num)
  have hd10 : |((-69 : ℝ) * u_k03 ^ 2 * u_d0) - ((-69 : ℝ) * (b2 ^ 2 * d2c))| ≤ ((3107 : ℝ) / 50000) := abs_c2sq h_u_k03 h_u_d0 (by norm_num)
  have hd11 : |((-354 : ℝ) * u_k03 ^ 2 * u_d2) - ((-354 : ℝ) * (b2 ^ 2 * d2c))| ≤ ((15939 : ℝ) / 50000) := abs_c2sq h_u_k03 h_u_d2 (by norm_num)
  have hd12 : |((54 : ℝ) * u_k03 * u_k23 * u_d0) - ((54 : ℝ) * (b2 * a2 * d2c))| ≤ ((5303 : ℝ) / 100000) := abs_c3 h_u_k03 h_u_k23 h_u_d0 (by norm_num)
  have hd13 : |((324 : ℝ) * u_k03 * u_k23 * u_d2) - ((324 : ℝ) * (b2 * a2 * d2c))| ≤ ((15907 : ℝ) / 50000) := abs_c3 h_u_k03 h_u_k23 h_u_d2 (by norm_num)
  have hd14 : |((64 : ℝ) * u_k03 * u_d0) - ((64 : ℝ) * (b2 * d2c))| ≤ ((593 : ℝ) / 25000) := abs_c2 h_u_k03 h_u_d0 (by norm_num)
  have hd15 : |((90 : ℝ) * u_k03 * u_d2) - ((90 : ℝ) * (b2 * d2c))| ≤ ((417 : ℝ) / 12500) := abs_c2 h_u_k03 h_u_d2 (by norm_num)
  have hd16 : |((-162 : ℝ) * u_k23 ^ 2 * u_d2) - ((-162 : ℝ) * (a2 ^ 2 * d2c))| ≤ ((17321 : ℝ) / 100000) := abs_c2sq h_u_k23 h_u_d2 (by norm_num)
  have hd17 : |((-39 : ℝ) * u_k23 * u_d0) - ((-39 : ℝ) * (a2 * d2c))| ≤ ((31 : ℝ) / 2000) := abs_c2 h_u_k23 h_u_d0 (by norm_num)
  have hd18 : |((39 : ℝ) * u_d0) - ((39 : ℝ) * ((11377825 : ℝ) / 16777216))| ≤ ((477 : ℝ) / 100000) := (abs_cmul_diff h_u_d0).trans (by norm_num)
  have hd19 : |((162 : ℝ) * u_d2) - ((162 : ℝ) * ((11377825 : ℝ) / 16777216))| ≤ ((989 : ℝ) / 50000) := (abs_cmul_diff h_u_d2).trans (by norm_num)
  have hd20 : |((-100 : ℝ)) - ((-100 : ℝ))| ≤ (0 : ℝ) := (by simp : |(-100 : ℝ) - (-100 : ℝ)| ≤ 0)
  have htot := (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff hd0 hd1) hd2) hd3) hd4) hd5) hd6) hd7) hd8) hd9) hd10) hd11) hd12) hd13) hd14) hd15) hd16) hd17) hd18) hd19) hd20)
  have htri := abs_tri_diff htot
  exact htri.trans (by norm_num)

private lemma box2_sym (K : FaceMatrix) (hs : Kᵀ = K) (hd : ∀ i, K i i = 1)
    (d : Fin 4 → ℝ)
    (hreg : normalGram K = K * ((4 : ℝ) • diagonal (fun i => d i ^ 2) - vecMulVec d d) * K)
    (hk_k01 : |K 0 1 - ((31859589 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096))
    (hk_k02 : |K 0 2 - ((31859589 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096))
    (hk_k03 : |K 0 3 - ((7043619 : ℝ) / 4194304)| ≤ ((1 : ℝ) / 4096))
    (hk_k12 : |K 1 2 - ((7043619 : ℝ) / 4194304)| ≤ ((1 : ℝ) / 4096))
    (hk_k13 : |K 1 3 - ((31859589 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096))
    (hk_k23 : |K 2 3 - ((31859589 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096))
    (hd_d0 : |d 0 - ((11377825 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192))
    (hd_d1 : |d 1 - ((11377825 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192))
    (hd_d2 : |d 2 - ((11377825 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192))
    (hd_d3 : |d 3 - ((11377825 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192))
    : ∀ i j, K ((Equiv.swap (0 : Fin 4) 1 * Equiv.swap (2 : Fin 4) 3) i) ((Equiv.swap (0 : Fin 4) 1 * Equiv.swap (2 : Fin 4) 3) j) = K i j := by
  have hsym : ∀ i j : Fin 4, K j i = K i j := fun i j => by
    have h := congrArg (fun M : FaceMatrix => M i j) hs
    simpa only [Matrix.transpose_apply] using h
  let u_k01 : ℝ := K 0 1
  let u_k02 : ℝ := (K 0 2 + K 1 3) / 2
  let u_k03 : ℝ := (K 0 3 + K 1 2) / 2
  let u_k23 : ℝ := K 2 3
  let u_d0 : ℝ := (d 0 + d 1) / 2
  let u_d2 : ℝ := (d 2 + d 3) / 2
  let δ_k02 : ℝ := (K 0 2 - K 1 3) / 2
  let δ_k03 : ℝ := (K 0 3 - K 1 2) / 2
  let δ_d0 : ℝ := (d 0 - d 1) / 2
  let δ_d2 : ℝ := (d 2 - d 3) / 2
  have h_u_k01 : |u_k01 - ((31859589 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096) := hk_k01
  have h_u_k02 : |u_k02 - ((31859589 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096) := abs_midpoint_le hk_k02 hk_k13
  have h_u_k03 : |u_k03 - ((7043619 : ℝ) / 4194304)| ≤ ((1 : ℝ) / 4096) := abs_midpoint_le hk_k03 hk_k12
  have h_u_k23 : |u_k23 - ((31859589 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096) := hk_k23
  have h_u_d0 : |u_d0 - ((11377825 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192) := abs_midpoint_le hd_d0 hd_d1
  have h_u_d2 : |u_d2 - ((11377825 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192) := abs_midpoint_le hd_d2 hd_d3
  have h_δ_k02 : |δ_k02| ≤ ((1 : ℝ) / 4096) := abs_halfdiff_le hk_k02 hk_k13
  have h_δ_k03 : |δ_k03| ≤ ((1 : ℝ) / 4096) := abs_halfdiff_le hk_k03 hk_k12
  have h_δ_d0 : |δ_d0| ≤ ((1 : ℝ) / 8192) := abs_halfdiff_le hd_d0 hd_d1
  have h_δ_d2 : |δ_d2| ≤ ((1 : ℝ) / 8192) := abs_halfdiff_le hd_d2 hd_d3
  have he_k01 : K 0 1 = u_k01 := rfl
  have he_k23 : K 2 3 = u_k23 := rfl
  have he_k02 : K 0 2 = u_k02 + δ_k02 := by dsimp [u_k02, δ_k02]; ring
  have he_k13 : K 1 3 = u_k02 - δ_k02 := by dsimp [u_k02, δ_k02]; ring
  have he_k03 : K 0 3 = u_k03 + δ_k03 := by dsimp [u_k03, δ_k03]; ring
  have he_k12 : K 1 2 = u_k03 - δ_k03 := by dsimp [u_k03, δ_k03]; ring
  have he_d0 : d 0 = u_d0 + δ_d0 := by dsimp [u_d0, δ_d0]; ring
  have he_d1 : d 1 = u_d0 - δ_d0 := by dsimp [u_d0, δ_d0]; ring
  have he_d2 : d 2 = u_d2 + δ_d2 := by dsimp [u_d2, δ_d2]; ring
  have he_d3 : d 3 = u_d2 - δ_d2 := by dsimp [u_d2, δ_d2]; ring
  have hf0a := reg_entry K d hreg 0 0
  have hf0b := reg_entry K d hreg 1 1
  simp only [Fin.sum_univ_four, hd] at hf0a hf0b
  try rw [hsym 0 1] at hf0a
  try rw [hsym 0 1] at hf0b
  try rw [hsym 0 2] at hf0a
  try rw [hsym 0 2] at hf0b
  try rw [hsym 0 3] at hf0a
  try rw [hsym 0 3] at hf0b
  try rw [hsym 1 2] at hf0a
  try rw [hsym 1 2] at hf0b
  try rw [hsym 1 3] at hf0a
  try rw [hsym 1 3] at hf0b
  try rw [hsym 2 3] at hf0a
  try rw [hsym 2 3] at hf0b
  try rw [he_k01] at hf0a
  try rw [he_k01] at hf0b
  try rw [he_k23] at hf0a
  try rw [he_k23] at hf0b
  try rw [he_k02] at hf0a
  try rw [he_k02] at hf0b
  try rw [he_k13] at hf0a
  try rw [he_k13] at hf0b
  try rw [he_k03] at hf0a
  try rw [he_k03] at hf0b
  try rw [he_k12] at hf0a
  try rw [he_k12] at hf0b
  try rw [he_d0] at hf0a
  try rw [he_d0] at hf0b
  try rw [he_d1] at hf0a
  try rw [he_d1] at hf0b
  try rw [he_d2] at hf0a
  try rw [he_d2] at hf0b
  try rw [he_d3] at hf0a
  try rw [he_d3] at hf0b
  have hdiff0 : (-6 : ℝ) * δ_k02 ^ 2 * δ_d2 * u_d2 + (-2 : ℝ) * δ_k02 * δ_d0 * δ_d2 * u_k01 + (2 : ℝ) * δ_k02 * δ_d0 * δ_d2 + (-6 : ℝ) * δ_k02 * δ_d2 ^ 2 * u_k02 + (-2 : ℝ) * δ_k02 * δ_d2 ^ 2 * u_k03 + (2 : ℝ) * δ_k02 * u_k01 * u_d0 * u_d2 + (-6 : ℝ) * δ_k02 * u_k02 * u_d2 ^ 2 + (2 : ℝ) * δ_k02 * u_k03 * u_d2 ^ 2 + (2 : ℝ) * δ_k02 * u_d0 * u_d2 + (6 : ℝ) * δ_k03 ^ 2 * δ_d2 * u_d2 + (2 : ℝ) * δ_k03 * δ_d0 * δ_d2 * u_k01 + (-2 : ℝ) * δ_k03 * δ_d0 * δ_d2 + (-2 : ℝ) * δ_k03 * δ_d2 ^ 2 * u_k02 + (-6 : ℝ) * δ_k03 * δ_d2 ^ 2 * u_k03 + (2 : ℝ) * δ_k03 * u_k01 * u_d0 * u_d2 + (2 : ℝ) * δ_k03 * u_k02 * u_d2 ^ 2 + (-6 : ℝ) * δ_k03 * u_k03 * u_d2 ^ 2 + (2 : ℝ) * δ_k03 * u_d0 * u_d2 + (6 : ℝ) * δ_d0 * u_k01 ^ 2 * u_d0 + (-2 : ℝ) * δ_d0 * u_k01 * u_k02 * u_d2 + (-2 : ℝ) * δ_d0 * u_k01 * u_k03 * u_d2 + (2 : ℝ) * δ_d0 * u_k02 * u_d2 + (2 : ℝ) * δ_d0 * u_k03 * u_d2 + (-6 : ℝ) * δ_d0 * u_d0 + (2 : ℝ) * δ_d2 * u_k01 * u_k02 * u_d0 + (-2 : ℝ) * δ_d2 * u_k01 * u_k03 * u_d0 + (-6 : ℝ) * δ_d2 * u_k02 ^ 2 * u_d2 + (2 : ℝ) * δ_d2 * u_k02 * u_d0 + (6 : ℝ) * δ_d2 * u_k03 ^ 2 * u_d2 + (-2 : ℝ) * δ_d2 * u_k03 * u_d0 = 0 := by linear_combination (hf0a - hf0b) / 2
  have hf1a := reg_entry K d hreg 2 2
  have hf1b := reg_entry K d hreg 3 3
  simp only [Fin.sum_univ_four, hd] at hf1a hf1b
  try rw [hsym 0 1] at hf1a
  try rw [hsym 0 1] at hf1b
  try rw [hsym 0 2] at hf1a
  try rw [hsym 0 2] at hf1b
  try rw [hsym 0 3] at hf1a
  try rw [hsym 0 3] at hf1b
  try rw [hsym 1 2] at hf1a
  try rw [hsym 1 2] at hf1b
  try rw [hsym 1 3] at hf1a
  try rw [hsym 1 3] at hf1b
  try rw [hsym 2 3] at hf1a
  try rw [hsym 2 3] at hf1b
  try rw [he_k01] at hf1a
  try rw [he_k01] at hf1b
  try rw [he_k23] at hf1a
  try rw [he_k23] at hf1b
  try rw [he_k02] at hf1a
  try rw [he_k02] at hf1b
  try rw [he_k13] at hf1a
  try rw [he_k13] at hf1b
  try rw [he_k03] at hf1a
  try rw [he_k03] at hf1b
  try rw [he_k12] at hf1a
  try rw [he_k12] at hf1b
  try rw [he_d0] at hf1a
  try rw [he_d0] at hf1b
  try rw [he_d1] at hf1a
  try rw [he_d1] at hf1b
  try rw [he_d2] at hf1a
  try rw [he_d2] at hf1b
  try rw [he_d3] at hf1a
  try rw [he_d3] at hf1b
  have hdiff1 : (-6 : ℝ) * δ_k02 ^ 2 * δ_d0 * u_d0 + (-6 : ℝ) * δ_k02 * δ_d0 ^ 2 * u_k02 + (-2 : ℝ) * δ_k02 * δ_d0 ^ 2 * u_k03 + (-2 : ℝ) * δ_k02 * δ_d0 * δ_d2 * u_k23 + (2 : ℝ) * δ_k02 * δ_d0 * δ_d2 + (-6 : ℝ) * δ_k02 * u_k02 * u_d0 ^ 2 + (2 : ℝ) * δ_k02 * u_k03 * u_d0 ^ 2 + (2 : ℝ) * δ_k02 * u_k23 * u_d0 * u_d2 + (2 : ℝ) * δ_k02 * u_d0 * u_d2 + (6 : ℝ) * δ_k03 ^ 2 * δ_d0 * u_d0 + (2 : ℝ) * δ_k03 * δ_d0 ^ 2 * u_k02 + (6 : ℝ) * δ_k03 * δ_d0 ^ 2 * u_k03 + (-2 : ℝ) * δ_k03 * δ_d0 * δ_d2 * u_k23 + (2 : ℝ) * δ_k03 * δ_d0 * δ_d2 + (-2 : ℝ) * δ_k03 * u_k02 * u_d0 ^ 2 + (6 : ℝ) * δ_k03 * u_k03 * u_d0 ^ 2 + (-2 : ℝ) * δ_k03 * u_k23 * u_d0 * u_d2 + (-2 : ℝ) * δ_k03 * u_d0 * u_d2 + (-6 : ℝ) * δ_d0 * u_k02 ^ 2 * u_d0 + (2 : ℝ) * δ_d0 * u_k02 * u_k23 * u_d2 + (2 : ℝ) * δ_d0 * u_k02 * u_d2 + (6 : ℝ) * δ_d0 * u_k03 ^ 2 * u_d0 + (-2 : ℝ) * δ_d0 * u_k03 * u_k23 * u_d2 + (-2 : ℝ) * δ_d0 * u_k03 * u_d2 + (-2 : ℝ) * δ_d2 * u_k02 * u_k23 * u_d0 + (2 : ℝ) * δ_d2 * u_k02 * u_d0 + (-2 : ℝ) * δ_d2 * u_k03 * u_k23 * u_d0 + (2 : ℝ) * δ_d2 * u_k03 * u_d0 + (6 : ℝ) * δ_d2 * u_k23 ^ 2 * u_d2 + (-6 : ℝ) * δ_d2 * u_d2 = 0 := by linear_combination (hf1a - hf1b) / 2
  have hf2a := reg_entry K d hreg 0 2
  have hf2b := reg_entry K d hreg 1 3
  simp only [Fin.sum_univ_four, hd] at hf2a hf2b
  try rw [hsym 0 1] at hf2a
  try rw [hsym 0 1] at hf2b
  try rw [hsym 0 2] at hf2a
  try rw [hsym 0 2] at hf2b
  try rw [hsym 0 3] at hf2a
  try rw [hsym 0 3] at hf2b
  try rw [hsym 1 2] at hf2a
  try rw [hsym 1 2] at hf2b
  try rw [hsym 1 3] at hf2a
  try rw [hsym 1 3] at hf2b
  try rw [hsym 2 3] at hf2a
  try rw [hsym 2 3] at hf2b
  try rw [he_k01] at hf2a
  try rw [he_k01] at hf2b
  try rw [he_k23] at hf2a
  try rw [he_k23] at hf2b
  try rw [he_k02] at hf2a
  try rw [he_k02] at hf2b
  try rw [he_k13] at hf2a
  try rw [he_k13] at hf2b
  try rw [he_k03] at hf2a
  try rw [he_k03] at hf2b
  try rw [he_k12] at hf2a
  try rw [he_k12] at hf2b
  try rw [he_d0] at hf2a
  try rw [he_d0] at hf2b
  try rw [he_d1] at hf2a
  try rw [he_d1] at hf2b
  try rw [he_d2] at hf2a
  try rw [he_d2] at hf2b
  try rw [he_d3] at hf2a
  try rw [he_d3] at hf2b
  have hdiff2 : ((-1 : ℝ) / 2) * δ_k02 ^ 3 + δ_k02 ^ 2 * δ_d0 * u_d2 + δ_k02 ^ 2 * δ_d2 * u_d0 + (2 : ℝ) * δ_k02 * δ_k03 * δ_d0 * u_d2 + (-2 : ℝ) * δ_k02 * δ_k03 * δ_d2 * u_d0 + -(δ_k02 * δ_d0 ^ 2 * u_k01) + (-3 : ℝ) * δ_k02 * δ_d0 ^ 2 + (2 : ℝ) * δ_k02 * δ_d0 * δ_d2 * u_k02 + (-2 : ℝ) * δ_k02 * δ_d0 * δ_d2 * u_k03 + -(δ_k02 * δ_d2 ^ 2 * u_k23) + (-3 : ℝ) * δ_k02 * δ_d2 ^ 2 + δ_k02 * u_k01 * u_d0 ^ 2 + ((-3 : ℝ) / 2) * δ_k02 * u_k02 ^ 2 + (2 : ℝ) * δ_k02 * u_k02 * u_d0 * u_d2 + (2 : ℝ) * δ_k02 * u_k03 * u_d0 * u_d2 + δ_k02 * u_k23 * u_d2 ^ 2 + (-3 : ℝ) * δ_k02 * u_d0 ^ 2 + (-3 : ℝ) * δ_k02 * u_d2 ^ 2 + ((3 : ℝ) / 2) * δ_k02 + δ_k03 ^ 2 * δ_d0 * u_d2 + δ_k03 ^ 2 * δ_d2 * u_d0 + (3 : ℝ) * δ_k03 * δ_d0 ^ 2 * u_k01 + δ_k03 * δ_d0 ^ 2 + (-3 : ℝ) * δ_k03 * δ_d2 ^ 2 * u_k23 + -(δ_k03 * δ_d2 ^ 2) + (3 : ℝ) * δ_k03 * u_k01 * u_d0 ^ 2 + (-3 : ℝ) * δ_k03 * u_k23 * u_d2 ^ 2 + -(δ_k03 * u_d0 ^ 2) + δ_k03 * u_d2 ^ 2 + (6 : ℝ) * δ_d0 * u_k01 * u_k03 * u_d0 + -(δ_d0 * u_k01 * u_k23 * u_d2) + -(δ_d0 * u_k01 * u_d2) + δ_d0 * u_k02 ^ 2 * u_d2 + (-6 : ℝ) * δ_d0 * u_k02 * u_d0 + -(δ_d0 * u_k03 ^ 2 * u_d2) + δ_d0 * u_k23 * u_d2 + δ_d0 * u_d2 + -(δ_d2 * u_k01 * u_k23 * u_d0) + δ_d2 * u_k01 * u_d0 + δ_d2 * u_k02 ^ 2 * u_d0 + (-6 : ℝ) * δ_d2 * u_k02 * u_d2 + -(δ_d2 * u_k03 ^ 2 * u_d0) + (6 : ℝ) * δ_d2 * u_k03 * u_k23 * u_d2 + -(δ_d2 * u_k23 * u_d0) + δ_d2 * u_d0 = 0 := by linear_combination (hf2a - hf2b) / 2
  have hf3a := reg_entry K d hreg 0 3
  have hf3b := reg_entry K d hreg 1 2
  simp only [Fin.sum_univ_four, hd] at hf3a hf3b
  try rw [hsym 0 1] at hf3a
  try rw [hsym 0 1] at hf3b
  try rw [hsym 0 2] at hf3a
  try rw [hsym 0 2] at hf3b
  try rw [hsym 0 3] at hf3a
  try rw [hsym 0 3] at hf3b
  try rw [hsym 1 2] at hf3a
  try rw [hsym 1 2] at hf3b
  try rw [hsym 1 3] at hf3a
  try rw [hsym 1 3] at hf3b
  try rw [hsym 2 3] at hf3a
  try rw [hsym 2 3] at hf3b
  try rw [he_k01] at hf3a
  try rw [he_k01] at hf3b
  try rw [he_k23] at hf3a
  try rw [he_k23] at hf3b
  try rw [he_k02] at hf3a
  try rw [he_k02] at hf3b
  try rw [he_k13] at hf3a
  try rw [he_k13] at hf3b
  try rw [he_k03] at hf3a
  try rw [he_k03] at hf3b
  try rw [he_k12] at hf3a
  try rw [he_k12] at hf3b
  try rw [he_d0] at hf3a
  try rw [he_d0] at hf3b
  try rw [he_d1] at hf3a
  try rw [he_d1] at hf3b
  try rw [he_d2] at hf3a
  try rw [he_d2] at hf3b
  try rw [he_d3] at hf3a
  try rw [he_d3] at hf3b
  have hdiff3 : δ_k02 ^ 2 * δ_d0 * u_d2 + -(δ_k02 ^ 2 * δ_d2 * u_d0) + (2 : ℝ) * δ_k02 * δ_k03 * δ_d0 * u_d2 + (2 : ℝ) * δ_k02 * δ_k03 * δ_d2 * u_d0 + (3 : ℝ) * δ_k02 * δ_d0 ^ 2 * u_k01 + δ_k02 * δ_d0 ^ 2 + (-3 : ℝ) * δ_k02 * δ_d2 ^ 2 * u_k23 + -(δ_k02 * δ_d2 ^ 2) + (3 : ℝ) * δ_k02 * u_k01 * u_d0 ^ 2 + (-3 : ℝ) * δ_k02 * u_k23 * u_d2 ^ 2 + -(δ_k02 * u_d0 ^ 2) + δ_k02 * u_d2 ^ 2 + ((-1 : ℝ) / 2) * δ_k03 ^ 3 + δ_k03 ^ 2 * δ_d0 * u_d2 + -(δ_k03 ^ 2 * δ_d2 * u_d0) + -(δ_k03 * δ_d0 ^ 2 * u_k01) + (-3 : ℝ) * δ_k03 * δ_d0 ^ 2 + (2 : ℝ) * δ_k03 * δ_d0 * δ_d2 * u_k02 + (-2 : ℝ) * δ_k03 * δ_d0 * δ_d2 * u_k03 + -(δ_k03 * δ_d2 ^ 2 * u_k23) + (-3 : ℝ) * δ_k03 * δ_d2 ^ 2 + δ_k03 * u_k01 * u_d0 ^ 2 + (2 : ℝ) * δ_k03 * u_k02 * u_d0 * u_d2 + ((-3 : ℝ) / 2) * δ_k03 * u_k03 ^ 2 + (2 : ℝ) * δ_k03 * u_k03 * u_d0 * u_d2 + δ_k03 * u_k23 * u_d2 ^ 2 + (-3 : ℝ) * δ_k03 * u_d0 ^ 2 + (-3 : ℝ) * δ_k03 * u_d2 ^ 2 + ((3 : ℝ) / 2) * δ_k03 + (6 : ℝ) * δ_d0 * u_k01 * u_k02 * u_d0 + -(δ_d0 * u_k01 * u_k23 * u_d2) + -(δ_d0 * u_k01 * u_d2) + -(δ_d0 * u_k02 ^ 2 * u_d2) + δ_d0 * u_k03 ^ 2 * u_d2 + (-6 : ℝ) * δ_d0 * u_k03 * u_d0 + δ_d0 * u_k23 * u_d2 + δ_d0 * u_d2 + δ_d2 * u_k01 * u_k23 * u_d0 + -(δ_d2 * u_k01 * u_d0) + δ_d2 * u_k02 ^ 2 * u_d0 + (-6 : ℝ) * δ_d2 * u_k02 * u_k23 * u_d2 + -(δ_d2 * u_k03 ^ 2 * u_d0) + (6 : ℝ) * δ_d2 * u_k03 * u_d2 + δ_d2 * u_k23 * u_d0 + -(δ_d2 * u_d0) = 0 := by linear_combination (hf3a - hf3b) / 2
  let M : ℝ := max (max (max (|δ_k02|) |δ_k03|) |δ_d0|) |δ_d2|
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg δ_k02) (by simp [M])
  have hM_k02 : |δ_k02| ≤ M := by simp [M]
  have hM_k03 : |δ_k03| ≤ M := by simp [M]
  have hM_d0 : |δ_d0| ≤ M := by simp [M]
  have hM_d2 : |δ_d2| ≤ M := by simp [M]
  have hrow0 := box2_row0 δ_k02 δ_k03 δ_d0 δ_d2 u_k01 u_k02 u_k03 u_k23 u_d0 u_d2 hdiff0 hdiff1 hdiff2 hdiff3
  have hq0_0 := box2_hq0_0 δ_k02 δ_k03 δ_d0 δ_d2 u_k01 u_k02 u_k03 u_k23 u_d0 u_d2 h_δ_k02 h_δ_k03 h_δ_d0 h_δ_d2 h_u_k01 h_u_k02 h_u_k03 h_u_k23 h_u_d0 h_u_d2
  have hq0_1 := box2_hq0_1 δ_k03 δ_d0 δ_d2 u_k01 u_k02 u_k03 u_k23 u_d0 u_d2 h_δ_k03 h_δ_d0 h_δ_d2 h_u_k01 h_u_k02 h_u_k03 h_u_k23 h_u_d0 h_u_d2
  have hq0_2 := box2_hq0_2 u_k01 u_k02 u_k03 u_k23 u_d0 u_d2 h_u_k01 h_u_k02 h_u_k03 h_u_k23 h_u_d0 h_u_d2
  have hq0_3 := box2_hq0_3 u_k01 u_k02 u_k03 u_k23 u_d0 u_d2 h_u_k01 h_u_k02 h_u_k03 h_u_k23 h_u_d0 h_u_d2
  have hb0 : (100 : ℝ) * |δ_k02| ≤ 90 * M :=
    abs_row4_bound hrow0 hq0_0 hq0_1 hq0_2 hq0_3 hM_k02 hM_k03 hM_d0 hM_d2 hM_nn (by norm_num)
  have hrow1 := box2_row1 δ_k02 δ_k03 δ_d0 δ_d2 u_k01 u_k02 u_k03 u_k23 u_d0 u_d2 hdiff0 hdiff1 hdiff2 hdiff3
  have hq1_0 := box2_hq1_0 δ_k02 δ_k03 δ_d0 δ_d2 u_k01 u_k02 u_k03 u_k23 u_d0 u_d2 h_δ_k02 h_δ_k03 h_δ_d0 h_δ_d2 h_u_k01 h_u_k02 h_u_k03 h_u_k23 h_u_d0 h_u_d2
  have hq1_1 := box2_hq1_1 δ_k03 δ_d0 δ_d2 u_k01 u_k02 u_k03 u_k23 u_d0 u_d2 h_δ_k03 h_δ_d0 h_δ_d2 h_u_k01 h_u_k02 h_u_k03 h_u_k23 h_u_d0 h_u_d2
  have hq1_2 := box2_hq1_2 u_k01 u_k02 u_k03 u_k23 u_d0 u_d2 h_u_k01 h_u_k02 h_u_k03 h_u_k23 h_u_d0 h_u_d2
  have hq1_3 := box2_hq1_3 u_k01 u_k02 u_k03 u_k23 u_d0 u_d2 h_u_k01 h_u_k02 h_u_k03 h_u_k23 h_u_d0 h_u_d2
  have hb1 : (100 : ℝ) * |δ_k03| ≤ 90 * M :=
    abs_row4_bound hrow1 hq1_0 hq1_1 hq1_2 hq1_3 hM_k02 hM_k03 hM_d0 hM_d2 hM_nn (by norm_num)
  have hrow2 := box2_row2 δ_k02 δ_k03 δ_d0 δ_d2 u_k01 u_k02 u_k03 u_k23 u_d0 u_d2 hdiff0 hdiff1 hdiff2 hdiff3
  have hq2_0 := box2_hq2_0 δ_k02 δ_k03 δ_d0 δ_d2 u_k01 u_k02 u_k03 u_k23 u_d0 u_d2 h_δ_k02 h_δ_k03 h_δ_d0 h_δ_d2 h_u_k01 h_u_k02 h_u_k03 h_u_k23 h_u_d0 h_u_d2
  have hq2_1 := box2_hq2_1 δ_k03 δ_d0 δ_d2 u_k01 u_k02 u_k03 u_k23 u_d0 u_d2 h_δ_k03 h_δ_d0 h_δ_d2 h_u_k01 h_u_k02 h_u_k03 h_u_k23 h_u_d0 h_u_d2
  have hq2_2 := box2_hq2_2 u_k01 u_k02 u_k03 u_k23 u_d0 u_d2 h_u_k01 h_u_k02 h_u_k03 h_u_k23 h_u_d0 h_u_d2
  have hq2_3 := box2_hq2_3 u_k01 u_k02 u_k03 u_k23 u_d0 u_d2 h_u_k01 h_u_k02 h_u_k03 h_u_k23 h_u_d0 h_u_d2
  have hb2 : (100 : ℝ) * |δ_d0| ≤ 90 * M :=
    abs_row4_bound hrow2 hq2_0 hq2_1 hq2_2 hq2_3 hM_k02 hM_k03 hM_d0 hM_d2 hM_nn (by norm_num)
  have hrow3 := box2_row3 δ_k02 δ_k03 δ_d0 δ_d2 u_k01 u_k02 u_k03 u_k23 u_d0 u_d2 hdiff0 hdiff1 hdiff2 hdiff3
  have hq3_0 := box2_hq3_0 δ_k02 δ_k03 δ_d0 δ_d2 u_k01 u_k02 u_k03 u_k23 u_d0 u_d2 h_δ_k02 h_δ_k03 h_δ_d0 h_δ_d2 h_u_k01 h_u_k02 h_u_k03 h_u_k23 h_u_d0 h_u_d2
  have hq3_1 := box2_hq3_1 δ_k03 δ_d0 δ_d2 u_k01 u_k02 u_k03 u_k23 u_d0 u_d2 h_δ_k03 h_δ_d0 h_δ_d2 h_u_k01 h_u_k02 h_u_k03 h_u_k23 h_u_d0 h_u_d2
  have hq3_2 := box2_hq3_2 u_k01 u_k02 u_k03 u_k23 u_d0 u_d2 h_u_k01 h_u_k02 h_u_k03 h_u_k23 h_u_d0 h_u_d2
  have hq3_3 := box2_hq3_3 u_k01 u_k02 u_k03 u_k23 u_d0 u_d2 h_u_k01 h_u_k02 h_u_k03 h_u_k23 h_u_d0 h_u_d2
  have hb3 : (100 : ℝ) * |δ_d2| ≤ 90 * M :=
    abs_row4_bound hrow3 hq3_0 hq3_1 hq3_2 hq3_3 hM_k02 hM_k03 hM_d0 hM_d2 hM_nn (by norm_num)
  obtain ⟨hz_k02, hz_k03, hz_d0, hz_d2⟩ := max4_zero hb0 hb1 hb2 hb3
  have heq_k02 : K 0 2 = K 1 3 := eq_of_halfdiff_zero hz_k02
  have heq_k03 : K 0 3 = K 1 2 := eq_of_halfdiff_zero hz_k03
  exact swap0123_sym K hs hd heq_k02 heq_k03

private lemma box3_row0 (δ_k02 : ℝ) (δ_k03 : ℝ) (δ_d0 : ℝ) (u_k01 : ℝ) (u_k02 : ℝ) (u_k03 : ℝ) (u_k23 : ℝ) (u_d0 : ℝ) (u_d2 : ℝ) (u_d3 : ℝ)
    (hdiff0 : (2 : ℝ) * δ_k02 * u_k01 * u_d0 * u_d2 + (-6 : ℝ) * δ_k02 * u_k02 * u_d2 ^ 2 + (2 : ℝ) * δ_k02 * u_k03 * u_d2 * u_d3 + (2 : ℝ) * δ_k02 * u_d0 * u_d2 + (2 : ℝ) * δ_k03 * u_k01 * u_d0 * u_d3 + (2 : ℝ) * δ_k03 * u_k02 * u_d2 * u_d3 + (-6 : ℝ) * δ_k03 * u_k03 * u_d3 ^ 2 + (2 : ℝ) * δ_k03 * u_d0 * u_d3 + (6 : ℝ) * δ_d0 * u_k01 ^ 2 * u_d0 + (-2 : ℝ) * δ_d0 * u_k01 * u_k02 * u_d2 + (-2 : ℝ) * δ_d0 * u_k01 * u_k03 * u_d3 + (2 : ℝ) * δ_d0 * u_k02 * u_d2 + (2 : ℝ) * δ_d0 * u_k03 * u_d3 + (-6 : ℝ) * δ_d0 * u_d0 = 0) (hdiff1 : ((-1 : ℝ) / 2) * δ_k02 ^ 3 + (2 : ℝ) * δ_k02 ^ 2 * δ_d0 * u_d2 + (2 : ℝ) * δ_k02 * δ_k03 * δ_d0 * u_d3 + (2 : ℝ) * δ_k02 * δ_d0 ^ 2 * u_k01 + (-2 : ℝ) * δ_k02 * δ_d0 ^ 2 + (4 : ℝ) * δ_k02 * u_k01 * u_d0 ^ 2 + ((-3 : ℝ) / 2) * δ_k02 * u_k02 ^ 2 + (2 : ℝ) * δ_k02 * u_k02 * u_d0 * u_d2 + δ_k02 * u_k23 * u_d2 * u_d3 + (-4 : ℝ) * δ_k02 * u_d0 ^ 2 + (-3 : ℝ) * δ_k02 * u_d2 ^ 2 + ((3 : ℝ) / 2) * δ_k02 + (2 : ℝ) * δ_k03 * u_k02 * u_d0 * u_d3 + (-3 : ℝ) * δ_k03 * u_k23 * u_d3 ^ 2 + δ_k03 * u_d2 * u_d3 + (6 : ℝ) * δ_d0 * u_k01 * u_k02 * u_d0 + -(δ_d0 * u_k01 * u_k23 * u_d3) + -(δ_d0 * u_k01 * u_d2) + (-6 : ℝ) * δ_d0 * u_k02 * u_d0 + δ_d0 * u_k23 * u_d3 + δ_d0 * u_d2 = 0) (hdiff2 : (2 : ℝ) * δ_k02 * δ_k03 * δ_d0 * u_d2 + (2 : ℝ) * δ_k02 * u_k03 * u_d0 * u_d2 + (-3 : ℝ) * δ_k02 * u_k23 * u_d2 ^ 2 + δ_k02 * u_d2 * u_d3 + ((-1 : ℝ) / 2) * δ_k03 ^ 3 + (2 : ℝ) * δ_k03 ^ 2 * δ_d0 * u_d3 + (2 : ℝ) * δ_k03 * δ_d0 ^ 2 * u_k01 + (-2 : ℝ) * δ_k03 * δ_d0 ^ 2 + (4 : ℝ) * δ_k03 * u_k01 * u_d0 ^ 2 + ((-3 : ℝ) / 2) * δ_k03 * u_k03 ^ 2 + (2 : ℝ) * δ_k03 * u_k03 * u_d0 * u_d3 + δ_k03 * u_k23 * u_d2 * u_d3 + (-4 : ℝ) * δ_k03 * u_d0 ^ 2 + (-3 : ℝ) * δ_k03 * u_d3 ^ 2 + ((3 : ℝ) / 2) * δ_k03 + (6 : ℝ) * δ_d0 * u_k01 * u_k03 * u_d0 + -(δ_d0 * u_k01 * u_k23 * u_d2) + -(δ_d0 * u_k01 * u_d3) + (-6 : ℝ) * δ_d0 * u_k03 * u_d0 + δ_d0 * u_k23 * u_d2 + δ_d0 * u_d3 = 0) :
    (100 : ℝ) * δ_k02 + ((((-101 : ℝ) / 2) * δ_k02 ^ 2 + (202 : ℝ) * δ_k02 * δ_d0 * u_d2 + (778 : ℝ) * δ_k03 * δ_d0 * u_d2 + (202 : ℝ) * δ_k03 * δ_d0 * u_d3 + (202 : ℝ) * δ_d0 ^ 2 * u_k01 + (-202 : ℝ) * δ_d0 ^ 2 + (404 : ℝ) * u_k01 * u_d0 ^ 2 + (-828 : ℝ) * u_k01 * u_d0 * u_d2 + ((-303 : ℝ) / 2) * u_k02 ^ 2 + (202 : ℝ) * u_k02 * u_d0 * u_d2 + (2484 : ℝ) * u_k02 * u_d2 ^ 2 + (778 : ℝ) * u_k03 * u_d0 * u_d2 + (-828 : ℝ) * u_k03 * u_d2 * u_d3 + (-1167 : ℝ) * u_k23 * u_d2 ^ 2 + (101 : ℝ) * u_k23 * u_d2 * u_d3 + (-404 : ℝ) * u_d0 ^ 2 + (-828 : ℝ) * u_d0 * u_d2 + (-303 : ℝ) * u_d2 ^ 2 + (389 : ℝ) * u_d2 * u_d3 + ((103 : ℝ) / 2)) * δ_k02 + (((-389 : ℝ) / 2) * δ_k03 ^ 2 + (778 : ℝ) * δ_k03 * δ_d0 * u_d3 + (778 : ℝ) * δ_d0 ^ 2 * u_k01 + (-778 : ℝ) * δ_d0 ^ 2 + (1556 : ℝ) * u_k01 * u_d0 ^ 2 + (-828 : ℝ) * u_k01 * u_d0 * u_d3 + (202 : ℝ) * u_k02 * u_d0 * u_d3 + (-828 : ℝ) * u_k02 * u_d2 * u_d3 + ((-1167 : ℝ) / 2) * u_k03 ^ 2 + (778 : ℝ) * u_k03 * u_d0 * u_d3 + (2484 : ℝ) * u_k03 * u_d3 ^ 2 + (389 : ℝ) * u_k23 * u_d2 * u_d3 + (-303 : ℝ) * u_k23 * u_d3 ^ 2 + (-1556 : ℝ) * u_d0 ^ 2 + (-828 : ℝ) * u_d0 * u_d3 + (101 : ℝ) * u_d2 * u_d3 + (-1167 : ℝ) * u_d3 ^ 2 + ((1167 : ℝ) / 2)) * δ_k03 + ((-2484 : ℝ) * u_k01 ^ 2 * u_d0 + (606 : ℝ) * u_k01 * u_k02 * u_d0 + (828 : ℝ) * u_k01 * u_k02 * u_d2 + (2334 : ℝ) * u_k01 * u_k03 * u_d0 + (828 : ℝ) * u_k01 * u_k03 * u_d3 + (-389 : ℝ) * u_k01 * u_k23 * u_d2 + (-101 : ℝ) * u_k01 * u_k23 * u_d3 + (-101 : ℝ) * u_k01 * u_d2 + (-389 : ℝ) * u_k01 * u_d3 + (-606 : ℝ) * u_k02 * u_d0 + (-828 : ℝ) * u_k02 * u_d2 + (-2334 : ℝ) * u_k03 * u_d0 + (-828 : ℝ) * u_k03 * u_d3 + (389 : ℝ) * u_k23 * u_d2 + (101 : ℝ) * u_k23 * u_d3 + (2484 : ℝ) * u_d0 + (101 : ℝ) * u_d2 + (389 : ℝ) * u_d3) * δ_d0) = 0 := by
  linear_combination (-414 : ℝ) * hdiff0 + (101 : ℝ) * hdiff1 + (389 : ℝ) * hdiff2

private lemma box3_hq0_0 (δ_k02 : ℝ) (δ_k03 : ℝ) (δ_d0 : ℝ) (u_k01 : ℝ) (u_k02 : ℝ) (u_k03 : ℝ) (u_k23 : ℝ) (u_d0 : ℝ) (u_d2 : ℝ) (u_d3 : ℝ)
    (h_δ_k02 : |δ_k02| ≤ ((1 : ℝ) / 4096)) (h_δ_k03 : |δ_k03| ≤ ((1 : ℝ) / 4096)) (h_δ_d0 : |δ_d0| ≤ ((1 : ℝ) / 8192)) (h_u_k01 : |u_k01 - ((30769189 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_k02 : |u_k02 - ((30769189 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_k03 : |u_k03 - ((30769189 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_k23 : |u_k23 - ((30769189 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_d0 : |u_d0 - ((11614491 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) (h_u_d2 : |u_d2 - ((11614491 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) (h_u_d3 : |u_d3 - ((11614491 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) :
    |((-101 : ℝ) / 2) * δ_k02 ^ 2 + (202 : ℝ) * δ_k02 * δ_d0 * u_d2 + (778 : ℝ) * δ_k03 * δ_d0 * u_d2 + (202 : ℝ) * δ_k03 * δ_d0 * u_d3 + (202 : ℝ) * δ_d0 ^ 2 * u_k01 + (-202 : ℝ) * δ_d0 ^ 2 + (404 : ℝ) * u_k01 * u_d0 ^ 2 + (-828 : ℝ) * u_k01 * u_d0 * u_d2 + ((-303 : ℝ) / 2) * u_k02 ^ 2 + (202 : ℝ) * u_k02 * u_d0 * u_d2 + (2484 : ℝ) * u_k02 * u_d2 ^ 2 + (778 : ℝ) * u_k03 * u_d0 * u_d2 + (-828 : ℝ) * u_k03 * u_d2 * u_d3 + (-1167 : ℝ) * u_k23 * u_d2 ^ 2 + (101 : ℝ) * u_k23 * u_d2 * u_d3 + (-404 : ℝ) * u_d0 ^ 2 + (-828 : ℝ) * u_d0 * u_d2 + (-303 : ℝ) * u_d2 ^ 2 + (389 : ℝ) * u_d2 * u_d3 + ((103 : ℝ) / 2)| ≤ ((33919 : ℝ) / 10000) := by
  have hd0 : |(((-101 : ℝ) / 2) * δ_k02 ^ 2) - (((-101 : ℝ) / 2) * ((0 : ℝ) ^ 2))| ≤ ((1 : ℝ) / 100000) := abs_csq (by simpa [sub_zero] using h_δ_k02 : |δ_k02 - 0| ≤ rk) (by norm_num)
  have hd1 : |((202 : ℝ) * δ_k02 * δ_d0 * u_d2) - ((202 : ℝ) * ((0 : ℝ) * (0 : ℝ) * d3c))| ≤ ((1 : ℝ) / 100000) := abs_c3 (by simpa [sub_zero] using h_δ_k02 : |δ_k02 - 0| ≤ rk) (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_d2 (by norm_num)
  have hd2 : |((778 : ℝ) * δ_k03 * δ_d0 * u_d2) - ((778 : ℝ) * ((0 : ℝ) * (0 : ℝ) * d3c))| ≤ ((1 : ℝ) / 50000) := abs_c3 (by simpa [sub_zero] using h_δ_k03 : |δ_k03 - 0| ≤ rk) (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_d2 (by norm_num)
  have hd3 : |((202 : ℝ) * δ_k03 * δ_d0 * u_d3) - ((202 : ℝ) * ((0 : ℝ) * (0 : ℝ) * d3c))| ≤ ((1 : ℝ) / 100000) := abs_c3 (by simpa [sub_zero] using h_δ_k03 : |δ_k03 - 0| ≤ rk) (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_d3 (by norm_num)
  have hd4 : |((202 : ℝ) * δ_d0 ^ 2 * u_k01) - ((202 : ℝ) * ((0 : ℝ) ^ 2 * k3c))| ≤ ((1 : ℝ) / 100000) := abs_c2sq (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_k01 (by norm_num)
  have hd5 : |((-202 : ℝ) * δ_d0 ^ 2) - ((-202 : ℝ) * ((0 : ℝ) ^ 2))| ≤ ((1 : ℝ) / 100000) := abs_csq (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) (by norm_num)
  have hd6 : |((404 : ℝ) * u_k01 * u_d0 ^ 2) - ((404 : ℝ) * (k3c * d3c ^ 2))| ≤ ((17253 : ℝ) / 100000) := abs_cb2 h_u_k01 h_u_d0 (by norm_num)
  have hd7 : |((-828 : ℝ) * u_k01 * u_d0 * u_d2) - ((-828 : ℝ) * (k3c * d3c * d3c))| ≤ ((35359 : ℝ) / 100000) := abs_c3 h_u_k01 h_u_d0 h_u_d2 (by norm_num)
  have hd8 : |(((-303 : ℝ) / 2) * u_k02 ^ 2) - (((-303 : ℝ) / 2) * (k3c ^ 2))| ≤ ((424 : ℝ) / 3125) := abs_csq h_u_k02 (by norm_num)
  have hd9 : |((202 : ℝ) * u_k02 * u_d0 * u_d2) - ((202 : ℝ) * (k3c * d3c * d3c))| ≤ ((8627 : ℝ) / 100000) := abs_c3 h_u_k02 h_u_d0 h_u_d2 (by norm_num)
  have hd10 : |((2484 : ℝ) * u_k02 * u_d2 ^ 2) - ((2484 : ℝ) * (k3c * d3c ^ 2))| ≤ ((106077 : ℝ) / 100000) := abs_cb2 h_u_k02 h_u_d2 (by norm_num)
  have hd11 : |((778 : ℝ) * u_k03 * u_d0 * u_d2) - ((778 : ℝ) * (k3c * d3c * d3c))| ≤ ((4153 : ℝ) / 12500) := abs_c3 h_u_k03 h_u_d0 h_u_d2 (by norm_num)
  have hd12 : |((-828 : ℝ) * u_k03 * u_d2 * u_d3) - ((-828 : ℝ) * (k3c * d3c * d3c))| ≤ ((35359 : ℝ) / 100000) := abs_c3 h_u_k03 h_u_d2 h_u_d3 (by norm_num)
  have hd13 : |((-1167 : ℝ) * u_k23 * u_d2 ^ 2) - ((-1167 : ℝ) * (k3c * d3c ^ 2))| ≤ ((12459 : ℝ) / 25000) := abs_cb2 h_u_k23 h_u_d2 (by norm_num)
  have hd14 : |((101 : ℝ) * u_k23 * u_d2 * u_d3) - ((101 : ℝ) * (k3c * d3c * d3c))| ≤ ((2157 : ℝ) / 50000) := abs_c3 h_u_k23 h_u_d2 h_u_d3 (by norm_num)
  have hd15 : |((-404 : ℝ) * u_d0 ^ 2) - ((-404 : ℝ) * (d3c ^ 2))| ≤ ((6829 : ℝ) / 100000) := abs_csq h_u_d0 (by norm_num)
  have hd16 : |((-828 : ℝ) * u_d0 * u_d2) - ((-828 : ℝ) * (d3c * d3c))| ≤ ((3499 : ℝ) / 25000) := abs_c2 h_u_d0 h_u_d2 (by norm_num)
  have hd17 : |((-303 : ℝ) * u_d2 ^ 2) - ((-303 : ℝ) * (d3c ^ 2))| ≤ ((2561 : ℝ) / 50000) := abs_csq h_u_d2 (by norm_num)
  have hd18 : |((389 : ℝ) * u_d2 * u_d3) - ((389 : ℝ) * (d3c * d3c))| ≤ ((411 : ℝ) / 6250) := abs_c2 h_u_d2 h_u_d3 (by norm_num)
  have hd19 : |(((103 : ℝ) / 2)) - (((103 : ℝ) / 2))| ≤ (0 : ℝ) := (by simp : |((103 : ℝ) / 2) - ((103 : ℝ) / 2)| ≤ 0)
  have htot := (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff hd0 hd1) hd2) hd3) hd4) hd5) hd6) hd7) hd8) hd9) hd10) hd11) hd12) hd13) hd14) hd15) hd16) hd17) hd18) hd19)
  have htri := abs_tri_diff htot
  exact htri.trans (by norm_num)

private lemma box3_hq0_1 (δ_k03 : ℝ) (δ_d0 : ℝ) (u_k01 : ℝ) (u_k02 : ℝ) (u_k03 : ℝ) (u_k23 : ℝ) (u_d0 : ℝ) (u_d2 : ℝ) (u_d3 : ℝ)
    (h_δ_k03 : |δ_k03| ≤ ((1 : ℝ) / 4096)) (h_δ_d0 : |δ_d0| ≤ ((1 : ℝ) / 8192)) (h_u_k01 : |u_k01 - ((30769189 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_k02 : |u_k02 - ((30769189 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_k03 : |u_k03 - ((30769189 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_k23 : |u_k23 - ((30769189 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_d0 : |u_d0 - ((11614491 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) (h_u_d2 : |u_d2 - ((11614491 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) (h_u_d3 : |u_d3 - ((11614491 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) :
    |((-389 : ℝ) / 2) * δ_k03 ^ 2 + (778 : ℝ) * δ_k03 * δ_d0 * u_d3 + (778 : ℝ) * δ_d0 ^ 2 * u_k01 + (-778 : ℝ) * δ_d0 ^ 2 + (1556 : ℝ) * u_k01 * u_d0 ^ 2 + (-828 : ℝ) * u_k01 * u_d0 * u_d3 + (202 : ℝ) * u_k02 * u_d0 * u_d3 + (-828 : ℝ) * u_k02 * u_d2 * u_d3 + ((-1167 : ℝ) / 2) * u_k03 ^ 2 + (778 : ℝ) * u_k03 * u_d0 * u_d3 + (2484 : ℝ) * u_k03 * u_d3 ^ 2 + (389 : ℝ) * u_k23 * u_d2 * u_d3 + (-303 : ℝ) * u_k23 * u_d3 ^ 2 + (-1556 : ℝ) * u_d0 ^ 2 + (-828 : ℝ) * u_d0 * u_d3 + (101 : ℝ) * u_d2 * u_d3 + (-1167 : ℝ) * u_d3 ^ 2 + ((1167 : ℝ) / 2)| ≤ ((22369 : ℝ) / 5000) := by
  have hd0 : |(((-389 : ℝ) / 2) * δ_k03 ^ 2) - (((-389 : ℝ) / 2) * ((0 : ℝ) ^ 2))| ≤ ((1 : ℝ) / 50000) := abs_csq (by simpa [sub_zero] using h_δ_k03 : |δ_k03 - 0| ≤ rk) (by norm_num)
  have hd1 : |((778 : ℝ) * δ_k03 * δ_d0 * u_d3) - ((778 : ℝ) * ((0 : ℝ) * (0 : ℝ) * d3c))| ≤ ((1 : ℝ) / 50000) := abs_c3 (by simpa [sub_zero] using h_δ_k03 : |δ_k03 - 0| ≤ rk) (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_d3 (by norm_num)
  have hd2 : |((778 : ℝ) * δ_d0 ^ 2 * u_k01) - ((778 : ℝ) * ((0 : ℝ) ^ 2 * k3c))| ≤ ((3 : ℝ) / 100000) := abs_c2sq (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_k01 (by norm_num)
  have hd3 : |((-778 : ℝ) * δ_d0 ^ 2) - ((-778 : ℝ) * ((0 : ℝ) ^ 2))| ≤ ((1 : ℝ) / 50000) := abs_csq (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) (by norm_num)
  have hd4 : |((1556 : ℝ) * u_k01 * u_d0 ^ 2) - ((1556 : ℝ) * (k3c * d3c ^ 2))| ≤ ((4153 : ℝ) / 6250) := abs_cb2 h_u_k01 h_u_d0 (by norm_num)
  have hd5 : |((-828 : ℝ) * u_k01 * u_d0 * u_d3) - ((-828 : ℝ) * (k3c * d3c * d3c))| ≤ ((35359 : ℝ) / 100000) := abs_c3 h_u_k01 h_u_d0 h_u_d3 (by norm_num)
  have hd6 : |((202 : ℝ) * u_k02 * u_d0 * u_d3) - ((202 : ℝ) * (k3c * d3c * d3c))| ≤ ((8627 : ℝ) / 100000) := abs_c3 h_u_k02 h_u_d0 h_u_d3 (by norm_num)
  have hd7 : |((-828 : ℝ) * u_k02 * u_d2 * u_d3) - ((-828 : ℝ) * (k3c * d3c * d3c))| ≤ ((35359 : ℝ) / 100000) := abs_c3 h_u_k02 h_u_d2 h_u_d3 (by norm_num)
  have hd8 : |(((-1167 : ℝ) / 2) * u_k03 ^ 2) - (((-1167 : ℝ) / 2) * (k3c ^ 2))| ≤ ((1633 : ℝ) / 3125) := abs_csq h_u_k03 (by norm_num)
  have hd9 : |((778 : ℝ) * u_k03 * u_d0 * u_d3) - ((778 : ℝ) * (k3c * d3c * d3c))| ≤ ((4153 : ℝ) / 12500) := abs_c3 h_u_k03 h_u_d0 h_u_d3 (by norm_num)
  have hd10 : |((2484 : ℝ) * u_k03 * u_d3 ^ 2) - ((2484 : ℝ) * (k3c * d3c ^ 2))| ≤ ((106077 : ℝ) / 100000) := abs_cb2 h_u_k03 h_u_d3 (by norm_num)
  have hd11 : |((389 : ℝ) * u_k23 * u_d2 * u_d3) - ((389 : ℝ) * (k3c * d3c * d3c))| ≤ ((4153 : ℝ) / 25000) := abs_c3 h_u_k23 h_u_d2 h_u_d3 (by norm_num)
  have hd12 : |((-303 : ℝ) * u_k23 * u_d3 ^ 2) - ((-303 : ℝ) * (k3c * d3c ^ 2))| ≤ ((647 : ℝ) / 5000) := abs_cb2 h_u_k23 h_u_d3 (by norm_num)
  have hd13 : |((-1556 : ℝ) * u_d0 ^ 2) - ((-1556 : ℝ) * (d3c ^ 2))| ≤ ((26301 : ℝ) / 100000) := abs_csq h_u_d0 (by norm_num)
  have hd14 : |((-828 : ℝ) * u_d0 * u_d3) - ((-828 : ℝ) * (d3c * d3c))| ≤ ((3499 : ℝ) / 25000) := abs_c2 h_u_d0 h_u_d3 (by norm_num)
  have hd15 : |((101 : ℝ) * u_d2 * u_d3) - ((101 : ℝ) * (d3c * d3c))| ≤ ((427 : ℝ) / 25000) := abs_c2 h_u_d2 h_u_d3 (by norm_num)
  have hd16 : |((-1167 : ℝ) * u_d3 ^ 2) - ((-1167 : ℝ) * (d3c ^ 2))| ≤ ((9863 : ℝ) / 50000) := abs_csq h_u_d3 (by norm_num)
  have hd17 : |(((1167 : ℝ) / 2)) - (((1167 : ℝ) / 2))| ≤ (0 : ℝ) := (by simp : |((1167 : ℝ) / 2) - ((1167 : ℝ) / 2)| ≤ 0)
  have htot := (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff hd0 hd1) hd2) hd3) hd4) hd5) hd6) hd7) hd8) hd9) hd10) hd11) hd12) hd13) hd14) hd15) hd16) hd17)
  have htri := abs_tri_diff htot
  exact htri.trans (by norm_num)

private lemma box3_hq0_2 (u_k01 : ℝ) (u_k02 : ℝ) (u_k03 : ℝ) (u_k23 : ℝ) (u_d0 : ℝ) (u_d2 : ℝ) (u_d3 : ℝ)
    (h_u_k01 : |u_k01 - ((30769189 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_k02 : |u_k02 - ((30769189 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_k03 : |u_k03 - ((30769189 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_k23 : |u_k23 - ((30769189 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_d0 : |u_d0 - ((11614491 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) (h_u_d2 : |u_d2 - ((11614491 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) (h_u_d3 : |u_d3 - ((11614491 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) :
    |(-2484 : ℝ) * u_k01 ^ 2 * u_d0 + (606 : ℝ) * u_k01 * u_k02 * u_d0 + (828 : ℝ) * u_k01 * u_k02 * u_d2 + (2334 : ℝ) * u_k01 * u_k03 * u_d0 + (828 : ℝ) * u_k01 * u_k03 * u_d3 + (-389 : ℝ) * u_k01 * u_k23 * u_d2 + (-101 : ℝ) * u_k01 * u_k23 * u_d3 + (-101 : ℝ) * u_k01 * u_d2 + (-389 : ℝ) * u_k01 * u_d3 + (-606 : ℝ) * u_k02 * u_d0 + (-828 : ℝ) * u_k02 * u_d2 + (-2334 : ℝ) * u_k03 * u_d0 + (-828 : ℝ) * u_k03 * u_d3 + (389 : ℝ) * u_k23 * u_d2 + (101 : ℝ) * u_k23 * u_d3 + (2484 : ℝ) * u_d0 + (101 : ℝ) * u_d2 + (389 : ℝ) * u_d3| ≤ ((26939 : ℝ) / 2500) := by
  have hd0 : |((-2484 : ℝ) * u_k01 ^ 2 * u_d0) - ((-2484 : ℝ) * (k3c ^ 2 * d3c))| ≤ ((256019 : ℝ) / 100000) := abs_c2sq h_u_k01 h_u_d0 (by norm_num)
  have hd1 : |((606 : ℝ) * u_k01 * u_k02 * u_d0) - ((606 : ℝ) * (k3c * k3c * d3c))| ≤ ((62459 : ℝ) / 100000) := abs_c3 h_u_k01 h_u_k02 h_u_d0 (by norm_num)
  have hd2 : |((828 : ℝ) * u_k01 * u_k02 * u_d2) - ((828 : ℝ) * (k3c * k3c * d3c))| ≤ ((4267 : ℝ) / 5000) := abs_c3 h_u_k01 h_u_k02 h_u_d2 (by norm_num)
  have hd3 : |((2334 : ℝ) * u_k01 * u_k03 * u_d0) - ((2334 : ℝ) * (k3c * k3c * d3c))| ≤ ((240559 : ℝ) / 100000) := abs_c3 h_u_k01 h_u_k03 h_u_d0 (by norm_num)
  have hd4 : |((828 : ℝ) * u_k01 * u_k03 * u_d3) - ((828 : ℝ) * (k3c * k3c * d3c))| ≤ ((4267 : ℝ) / 5000) := abs_c3 h_u_k01 h_u_k03 h_u_d3 (by norm_num)
  have hd5 : |((-389 : ℝ) * u_k01 * u_k23 * u_d2) - ((-389 : ℝ) * (k3c * k3c * d3c))| ≤ ((20047 : ℝ) / 50000) := abs_c3 h_u_k01 h_u_k23 h_u_d2 (by norm_num)
  have hd6 : |((-101 : ℝ) * u_k01 * u_k23 * u_d3) - ((-101 : ℝ) * (k3c * k3c * d3c))| ≤ ((1041 : ℝ) / 10000) := abs_c3 h_u_k01 h_u_k23 h_u_d3 (by norm_num)
  have hd7 : |((-101 : ℝ) * u_k01 * u_d2) - ((-101 : ℝ) * (k3c * d3c))| ≤ ((3969 : ℝ) / 100000) := abs_c2 h_u_k01 h_u_d2 (by norm_num)
  have hd8 : |((-389 : ℝ) * u_k01 * u_d3) - ((-389 : ℝ) * (k3c * d3c))| ≤ ((3057 : ℝ) / 20000) := abs_c2 h_u_k01 h_u_d3 (by norm_num)
  have hd9 : |((-606 : ℝ) * u_k02 * u_d0) - ((-606 : ℝ) * (k3c * d3c))| ≤ ((23811 : ℝ) / 100000) := abs_c2 h_u_k02 h_u_d0 (by norm_num)
  have hd10 : |((-828 : ℝ) * u_k02 * u_d2) - ((-828 : ℝ) * (k3c * d3c))| ≤ ((16267 : ℝ) / 50000) := abs_c2 h_u_k02 h_u_d2 (by norm_num)
  have hd11 : |((-2334 : ℝ) * u_k03 * u_d0) - ((-2334 : ℝ) * (k3c * d3c))| ≤ ((22927 : ℝ) / 25000) := abs_c2 h_u_k03 h_u_d0 (by norm_num)
  have hd12 : |((-828 : ℝ) * u_k03 * u_d3) - ((-828 : ℝ) * (k3c * d3c))| ≤ ((16267 : ℝ) / 50000) := abs_c2 h_u_k03 h_u_d3 (by norm_num)
  have hd13 : |((389 : ℝ) * u_k23 * u_d2) - ((389 : ℝ) * (k3c * d3c))| ≤ ((3057 : ℝ) / 20000) := abs_c2 h_u_k23 h_u_d2 (by norm_num)
  have hd14 : |((101 : ℝ) * u_k23 * u_d3) - ((101 : ℝ) * (k3c * d3c))| ≤ ((3969 : ℝ) / 100000) := abs_c2 h_u_k23 h_u_d3 (by norm_num)
  have hd15 : |((2484 : ℝ) * u_d0) - ((2484 : ℝ) * ((11614491 : ℝ) / 16777216))| ≤ ((30323 : ℝ) / 100000) := (abs_cmul_diff h_u_d0).trans (by norm_num)
  have hd16 : |((101 : ℝ) * u_d2) - ((101 : ℝ) * ((11614491 : ℝ) / 16777216))| ≤ ((1233 : ℝ) / 100000) := (abs_cmul_diff h_u_d2).trans (by norm_num)
  have hd17 : |((389 : ℝ) * u_d3) - ((389 : ℝ) * ((11614491 : ℝ) / 16777216))| ≤ ((4749 : ℝ) / 100000) := (abs_cmul_diff h_u_d3).trans (by norm_num)
  have htot := (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff hd0 hd1) hd2) hd3) hd4) hd5) hd6) hd7) hd8) hd9) hd10) hd11) hd12) hd13) hd14) hd15) hd16) hd17)
  have htri := abs_tri_diff htot
  exact htri.trans (by norm_num)

private lemma box3_row1 (δ_k02 : ℝ) (δ_k03 : ℝ) (δ_d0 : ℝ) (u_k01 : ℝ) (u_k02 : ℝ) (u_k03 : ℝ) (u_k23 : ℝ) (u_d0 : ℝ) (u_d2 : ℝ) (u_d3 : ℝ)
    (hdiff0 : (2 : ℝ) * δ_k02 * u_k01 * u_d0 * u_d2 + (-6 : ℝ) * δ_k02 * u_k02 * u_d2 ^ 2 + (2 : ℝ) * δ_k02 * u_k03 * u_d2 * u_d3 + (2 : ℝ) * δ_k02 * u_d0 * u_d2 + (2 : ℝ) * δ_k03 * u_k01 * u_d0 * u_d3 + (2 : ℝ) * δ_k03 * u_k02 * u_d2 * u_d3 + (-6 : ℝ) * δ_k03 * u_k03 * u_d3 ^ 2 + (2 : ℝ) * δ_k03 * u_d0 * u_d3 + (6 : ℝ) * δ_d0 * u_k01 ^ 2 * u_d0 + (-2 : ℝ) * δ_d0 * u_k01 * u_k02 * u_d2 + (-2 : ℝ) * δ_d0 * u_k01 * u_k03 * u_d3 + (2 : ℝ) * δ_d0 * u_k02 * u_d2 + (2 : ℝ) * δ_d0 * u_k03 * u_d3 + (-6 : ℝ) * δ_d0 * u_d0 = 0) (hdiff1 : ((-1 : ℝ) / 2) * δ_k02 ^ 3 + (2 : ℝ) * δ_k02 ^ 2 * δ_d0 * u_d2 + (2 : ℝ) * δ_k02 * δ_k03 * δ_d0 * u_d3 + (2 : ℝ) * δ_k02 * δ_d0 ^ 2 * u_k01 + (-2 : ℝ) * δ_k02 * δ_d0 ^ 2 + (4 : ℝ) * δ_k02 * u_k01 * u_d0 ^ 2 + ((-3 : ℝ) / 2) * δ_k02 * u_k02 ^ 2 + (2 : ℝ) * δ_k02 * u_k02 * u_d0 * u_d2 + δ_k02 * u_k23 * u_d2 * u_d3 + (-4 : ℝ) * δ_k02 * u_d0 ^ 2 + (-3 : ℝ) * δ_k02 * u_d2 ^ 2 + ((3 : ℝ) / 2) * δ_k02 + (2 : ℝ) * δ_k03 * u_k02 * u_d0 * u_d3 + (-3 : ℝ) * δ_k03 * u_k23 * u_d3 ^ 2 + δ_k03 * u_d2 * u_d3 + (6 : ℝ) * δ_d0 * u_k01 * u_k02 * u_d0 + -(δ_d0 * u_k01 * u_k23 * u_d3) + -(δ_d0 * u_k01 * u_d2) + (-6 : ℝ) * δ_d0 * u_k02 * u_d0 + δ_d0 * u_k23 * u_d3 + δ_d0 * u_d2 = 0) (hdiff2 : (2 : ℝ) * δ_k02 * δ_k03 * δ_d0 * u_d2 + (2 : ℝ) * δ_k02 * u_k03 * u_d0 * u_d2 + (-3 : ℝ) * δ_k02 * u_k23 * u_d2 ^ 2 + δ_k02 * u_d2 * u_d3 + ((-1 : ℝ) / 2) * δ_k03 ^ 3 + (2 : ℝ) * δ_k03 ^ 2 * δ_d0 * u_d3 + (2 : ℝ) * δ_k03 * δ_d0 ^ 2 * u_k01 + (-2 : ℝ) * δ_k03 * δ_d0 ^ 2 + (4 : ℝ) * δ_k03 * u_k01 * u_d0 ^ 2 + ((-3 : ℝ) / 2) * δ_k03 * u_k03 ^ 2 + (2 : ℝ) * δ_k03 * u_k03 * u_d0 * u_d3 + δ_k03 * u_k23 * u_d2 * u_d3 + (-4 : ℝ) * δ_k03 * u_d0 ^ 2 + (-3 : ℝ) * δ_k03 * u_d3 ^ 2 + ((3 : ℝ) / 2) * δ_k03 + (6 : ℝ) * δ_d0 * u_k01 * u_k03 * u_d0 + -(δ_d0 * u_k01 * u_k23 * u_d2) + -(δ_d0 * u_k01 * u_d3) + (-6 : ℝ) * δ_d0 * u_k03 * u_d0 + δ_d0 * u_k23 * u_d2 + δ_d0 * u_d3 = 0) :
    (100 : ℝ) * δ_k03 + ((((-389 : ℝ) / 2) * δ_k02 ^ 2 + (778 : ℝ) * δ_k02 * δ_d0 * u_d2 + (202 : ℝ) * δ_k03 * δ_d0 * u_d2 + (778 : ℝ) * δ_k03 * δ_d0 * u_d3 + (778 : ℝ) * δ_d0 ^ 2 * u_k01 + (-778 : ℝ) * δ_d0 ^ 2 + (1556 : ℝ) * u_k01 * u_d0 ^ 2 + (-828 : ℝ) * u_k01 * u_d0 * u_d2 + ((-1167 : ℝ) / 2) * u_k02 ^ 2 + (778 : ℝ) * u_k02 * u_d0 * u_d2 + (2484 : ℝ) * u_k02 * u_d2 ^ 2 + (202 : ℝ) * u_k03 * u_d0 * u_d2 + (-828 : ℝ) * u_k03 * u_d2 * u_d3 + (-303 : ℝ) * u_k23 * u_d2 ^ 2 + (389 : ℝ) * u_k23 * u_d2 * u_d3 + (-1556 : ℝ) * u_d0 ^ 2 + (-828 : ℝ) * u_d0 * u_d2 + (-1167 : ℝ) * u_d2 ^ 2 + (101 : ℝ) * u_d2 * u_d3 + ((1167 : ℝ) / 2)) * δ_k02 + (((-101 : ℝ) / 2) * δ_k03 ^ 2 + (202 : ℝ) * δ_k03 * δ_d0 * u_d3 + (202 : ℝ) * δ_d0 ^ 2 * u_k01 + (-202 : ℝ) * δ_d0 ^ 2 + (404 : ℝ) * u_k01 * u_d0 ^ 2 + (-828 : ℝ) * u_k01 * u_d0 * u_d3 + (778 : ℝ) * u_k02 * u_d0 * u_d3 + (-828 : ℝ) * u_k02 * u_d2 * u_d3 + ((-303 : ℝ) / 2) * u_k03 ^ 2 + (202 : ℝ) * u_k03 * u_d0 * u_d3 + (2484 : ℝ) * u_k03 * u_d3 ^ 2 + (101 : ℝ) * u_k23 * u_d2 * u_d3 + (-1167 : ℝ) * u_k23 * u_d3 ^ 2 + (-404 : ℝ) * u_d0 ^ 2 + (-828 : ℝ) * u_d0 * u_d3 + (389 : ℝ) * u_d2 * u_d3 + (-303 : ℝ) * u_d3 ^ 2 + ((103 : ℝ) / 2)) * δ_k03 + ((-2484 : ℝ) * u_k01 ^ 2 * u_d0 + (2334 : ℝ) * u_k01 * u_k02 * u_d0 + (828 : ℝ) * u_k01 * u_k02 * u_d2 + (606 : ℝ) * u_k01 * u_k03 * u_d0 + (828 : ℝ) * u_k01 * u_k03 * u_d3 + (-101 : ℝ) * u_k01 * u_k23 * u_d2 + (-389 : ℝ) * u_k01 * u_k23 * u_d3 + (-389 : ℝ) * u_k01 * u_d2 + (-101 : ℝ) * u_k01 * u_d3 + (-2334 : ℝ) * u_k02 * u_d0 + (-828 : ℝ) * u_k02 * u_d2 + (-606 : ℝ) * u_k03 * u_d0 + (-828 : ℝ) * u_k03 * u_d3 + (101 : ℝ) * u_k23 * u_d2 + (389 : ℝ) * u_k23 * u_d3 + (2484 : ℝ) * u_d0 + (389 : ℝ) * u_d2 + (101 : ℝ) * u_d3) * δ_d0) = 0 := by
  linear_combination (-414 : ℝ) * hdiff0 + (389 : ℝ) * hdiff1 + (101 : ℝ) * hdiff2

private lemma box3_hq1_0 (δ_k02 : ℝ) (δ_k03 : ℝ) (δ_d0 : ℝ) (u_k01 : ℝ) (u_k02 : ℝ) (u_k03 : ℝ) (u_k23 : ℝ) (u_d0 : ℝ) (u_d2 : ℝ) (u_d3 : ℝ)
    (h_δ_k02 : |δ_k02| ≤ ((1 : ℝ) / 4096)) (h_δ_k03 : |δ_k03| ≤ ((1 : ℝ) / 4096)) (h_δ_d0 : |δ_d0| ≤ ((1 : ℝ) / 8192)) (h_u_k01 : |u_k01 - ((30769189 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_k02 : |u_k02 - ((30769189 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_k03 : |u_k03 - ((30769189 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_k23 : |u_k23 - ((30769189 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_d0 : |u_d0 - ((11614491 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) (h_u_d2 : |u_d2 - ((11614491 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) (h_u_d3 : |u_d3 - ((11614491 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) :
    |((-389 : ℝ) / 2) * δ_k02 ^ 2 + (778 : ℝ) * δ_k02 * δ_d0 * u_d2 + (202 : ℝ) * δ_k03 * δ_d0 * u_d2 + (778 : ℝ) * δ_k03 * δ_d0 * u_d3 + (778 : ℝ) * δ_d0 ^ 2 * u_k01 + (-778 : ℝ) * δ_d0 ^ 2 + (1556 : ℝ) * u_k01 * u_d0 ^ 2 + (-828 : ℝ) * u_k01 * u_d0 * u_d2 + ((-1167 : ℝ) / 2) * u_k02 ^ 2 + (778 : ℝ) * u_k02 * u_d0 * u_d2 + (2484 : ℝ) * u_k02 * u_d2 ^ 2 + (202 : ℝ) * u_k03 * u_d0 * u_d2 + (-828 : ℝ) * u_k03 * u_d2 * u_d3 + (-303 : ℝ) * u_k23 * u_d2 ^ 2 + (389 : ℝ) * u_k23 * u_d2 * u_d3 + (-1556 : ℝ) * u_d0 ^ 2 + (-828 : ℝ) * u_d0 * u_d2 + (-1167 : ℝ) * u_d2 ^ 2 + (101 : ℝ) * u_d2 * u_d3 + ((1167 : ℝ) / 2)| ≤ ((22369 : ℝ) / 5000) := by
  have hd0 : |(((-389 : ℝ) / 2) * δ_k02 ^ 2) - (((-389 : ℝ) / 2) * ((0 : ℝ) ^ 2))| ≤ ((1 : ℝ) / 50000) := abs_csq (by simpa [sub_zero] using h_δ_k02 : |δ_k02 - 0| ≤ rk) (by norm_num)
  have hd1 : |((778 : ℝ) * δ_k02 * δ_d0 * u_d2) - ((778 : ℝ) * ((0 : ℝ) * (0 : ℝ) * d3c))| ≤ ((1 : ℝ) / 50000) := abs_c3 (by simpa [sub_zero] using h_δ_k02 : |δ_k02 - 0| ≤ rk) (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_d2 (by norm_num)
  have hd2 : |((202 : ℝ) * δ_k03 * δ_d0 * u_d2) - ((202 : ℝ) * ((0 : ℝ) * (0 : ℝ) * d3c))| ≤ ((1 : ℝ) / 100000) := abs_c3 (by simpa [sub_zero] using h_δ_k03 : |δ_k03 - 0| ≤ rk) (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_d2 (by norm_num)
  have hd3 : |((778 : ℝ) * δ_k03 * δ_d0 * u_d3) - ((778 : ℝ) * ((0 : ℝ) * (0 : ℝ) * d3c))| ≤ ((1 : ℝ) / 50000) := abs_c3 (by simpa [sub_zero] using h_δ_k03 : |δ_k03 - 0| ≤ rk) (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_d3 (by norm_num)
  have hd4 : |((778 : ℝ) * δ_d0 ^ 2 * u_k01) - ((778 : ℝ) * ((0 : ℝ) ^ 2 * k3c))| ≤ ((3 : ℝ) / 100000) := abs_c2sq (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_k01 (by norm_num)
  have hd5 : |((-778 : ℝ) * δ_d0 ^ 2) - ((-778 : ℝ) * ((0 : ℝ) ^ 2))| ≤ ((1 : ℝ) / 50000) := abs_csq (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) (by norm_num)
  have hd6 : |((1556 : ℝ) * u_k01 * u_d0 ^ 2) - ((1556 : ℝ) * (k3c * d3c ^ 2))| ≤ ((4153 : ℝ) / 6250) := abs_cb2 h_u_k01 h_u_d0 (by norm_num)
  have hd7 : |((-828 : ℝ) * u_k01 * u_d0 * u_d2) - ((-828 : ℝ) * (k3c * d3c * d3c))| ≤ ((35359 : ℝ) / 100000) := abs_c3 h_u_k01 h_u_d0 h_u_d2 (by norm_num)
  have hd8 : |(((-1167 : ℝ) / 2) * u_k02 ^ 2) - (((-1167 : ℝ) / 2) * (k3c ^ 2))| ≤ ((1633 : ℝ) / 3125) := abs_csq h_u_k02 (by norm_num)
  have hd9 : |((778 : ℝ) * u_k02 * u_d0 * u_d2) - ((778 : ℝ) * (k3c * d3c * d3c))| ≤ ((4153 : ℝ) / 12500) := abs_c3 h_u_k02 h_u_d0 h_u_d2 (by norm_num)
  have hd10 : |((2484 : ℝ) * u_k02 * u_d2 ^ 2) - ((2484 : ℝ) * (k3c * d3c ^ 2))| ≤ ((106077 : ℝ) / 100000) := abs_cb2 h_u_k02 h_u_d2 (by norm_num)
  have hd11 : |((202 : ℝ) * u_k03 * u_d0 * u_d2) - ((202 : ℝ) * (k3c * d3c * d3c))| ≤ ((8627 : ℝ) / 100000) := abs_c3 h_u_k03 h_u_d0 h_u_d2 (by norm_num)
  have hd12 : |((-828 : ℝ) * u_k03 * u_d2 * u_d3) - ((-828 : ℝ) * (k3c * d3c * d3c))| ≤ ((35359 : ℝ) / 100000) := abs_c3 h_u_k03 h_u_d2 h_u_d3 (by norm_num)
  have hd13 : |((-303 : ℝ) * u_k23 * u_d2 ^ 2) - ((-303 : ℝ) * (k3c * d3c ^ 2))| ≤ ((647 : ℝ) / 5000) := abs_cb2 h_u_k23 h_u_d2 (by norm_num)
  have hd14 : |((389 : ℝ) * u_k23 * u_d2 * u_d3) - ((389 : ℝ) * (k3c * d3c * d3c))| ≤ ((4153 : ℝ) / 25000) := abs_c3 h_u_k23 h_u_d2 h_u_d3 (by norm_num)
  have hd15 : |((-1556 : ℝ) * u_d0 ^ 2) - ((-1556 : ℝ) * (d3c ^ 2))| ≤ ((26301 : ℝ) / 100000) := abs_csq h_u_d0 (by norm_num)
  have hd16 : |((-828 : ℝ) * u_d0 * u_d2) - ((-828 : ℝ) * (d3c * d3c))| ≤ ((3499 : ℝ) / 25000) := abs_c2 h_u_d0 h_u_d2 (by norm_num)
  have hd17 : |((-1167 : ℝ) * u_d2 ^ 2) - ((-1167 : ℝ) * (d3c ^ 2))| ≤ ((9863 : ℝ) / 50000) := abs_csq h_u_d2 (by norm_num)
  have hd18 : |((101 : ℝ) * u_d2 * u_d3) - ((101 : ℝ) * (d3c * d3c))| ≤ ((427 : ℝ) / 25000) := abs_c2 h_u_d2 h_u_d3 (by norm_num)
  have hd19 : |(((1167 : ℝ) / 2)) - (((1167 : ℝ) / 2))| ≤ (0 : ℝ) := (by simp : |((1167 : ℝ) / 2) - ((1167 : ℝ) / 2)| ≤ 0)
  have htot := (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff hd0 hd1) hd2) hd3) hd4) hd5) hd6) hd7) hd8) hd9) hd10) hd11) hd12) hd13) hd14) hd15) hd16) hd17) hd18) hd19)
  have htri := abs_tri_diff htot
  exact htri.trans (by norm_num)

private lemma box3_hq1_1 (δ_k03 : ℝ) (δ_d0 : ℝ) (u_k01 : ℝ) (u_k02 : ℝ) (u_k03 : ℝ) (u_k23 : ℝ) (u_d0 : ℝ) (u_d2 : ℝ) (u_d3 : ℝ)
    (h_δ_k03 : |δ_k03| ≤ ((1 : ℝ) / 4096)) (h_δ_d0 : |δ_d0| ≤ ((1 : ℝ) / 8192)) (h_u_k01 : |u_k01 - ((30769189 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_k02 : |u_k02 - ((30769189 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_k03 : |u_k03 - ((30769189 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_k23 : |u_k23 - ((30769189 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_d0 : |u_d0 - ((11614491 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) (h_u_d2 : |u_d2 - ((11614491 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) (h_u_d3 : |u_d3 - ((11614491 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) :
    |((-101 : ℝ) / 2) * δ_k03 ^ 2 + (202 : ℝ) * δ_k03 * δ_d0 * u_d3 + (202 : ℝ) * δ_d0 ^ 2 * u_k01 + (-202 : ℝ) * δ_d0 ^ 2 + (404 : ℝ) * u_k01 * u_d0 ^ 2 + (-828 : ℝ) * u_k01 * u_d0 * u_d3 + (778 : ℝ) * u_k02 * u_d0 * u_d3 + (-828 : ℝ) * u_k02 * u_d2 * u_d3 + ((-303 : ℝ) / 2) * u_k03 ^ 2 + (202 : ℝ) * u_k03 * u_d0 * u_d3 + (2484 : ℝ) * u_k03 * u_d3 ^ 2 + (101 : ℝ) * u_k23 * u_d2 * u_d3 + (-1167 : ℝ) * u_k23 * u_d3 ^ 2 + (-404 : ℝ) * u_d0 ^ 2 + (-828 : ℝ) * u_d0 * u_d3 + (389 : ℝ) * u_d2 * u_d3 + (-303 : ℝ) * u_d3 ^ 2 + ((103 : ℝ) / 2)| ≤ ((33919 : ℝ) / 10000) := by
  have hd0 : |(((-101 : ℝ) / 2) * δ_k03 ^ 2) - (((-101 : ℝ) / 2) * ((0 : ℝ) ^ 2))| ≤ ((1 : ℝ) / 100000) := abs_csq (by simpa [sub_zero] using h_δ_k03 : |δ_k03 - 0| ≤ rk) (by norm_num)
  have hd1 : |((202 : ℝ) * δ_k03 * δ_d0 * u_d3) - ((202 : ℝ) * ((0 : ℝ) * (0 : ℝ) * d3c))| ≤ ((1 : ℝ) / 100000) := abs_c3 (by simpa [sub_zero] using h_δ_k03 : |δ_k03 - 0| ≤ rk) (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_d3 (by norm_num)
  have hd2 : |((202 : ℝ) * δ_d0 ^ 2 * u_k01) - ((202 : ℝ) * ((0 : ℝ) ^ 2 * k3c))| ≤ ((1 : ℝ) / 100000) := abs_c2sq (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_k01 (by norm_num)
  have hd3 : |((-202 : ℝ) * δ_d0 ^ 2) - ((-202 : ℝ) * ((0 : ℝ) ^ 2))| ≤ ((1 : ℝ) / 100000) := abs_csq (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) (by norm_num)
  have hd4 : |((404 : ℝ) * u_k01 * u_d0 ^ 2) - ((404 : ℝ) * (k3c * d3c ^ 2))| ≤ ((17253 : ℝ) / 100000) := abs_cb2 h_u_k01 h_u_d0 (by norm_num)
  have hd5 : |((-828 : ℝ) * u_k01 * u_d0 * u_d3) - ((-828 : ℝ) * (k3c * d3c * d3c))| ≤ ((35359 : ℝ) / 100000) := abs_c3 h_u_k01 h_u_d0 h_u_d3 (by norm_num)
  have hd6 : |((778 : ℝ) * u_k02 * u_d0 * u_d3) - ((778 : ℝ) * (k3c * d3c * d3c))| ≤ ((4153 : ℝ) / 12500) := abs_c3 h_u_k02 h_u_d0 h_u_d3 (by norm_num)
  have hd7 : |((-828 : ℝ) * u_k02 * u_d2 * u_d3) - ((-828 : ℝ) * (k3c * d3c * d3c))| ≤ ((35359 : ℝ) / 100000) := abs_c3 h_u_k02 h_u_d2 h_u_d3 (by norm_num)
  have hd8 : |(((-303 : ℝ) / 2) * u_k03 ^ 2) - (((-303 : ℝ) / 2) * (k3c ^ 2))| ≤ ((424 : ℝ) / 3125) := abs_csq h_u_k03 (by norm_num)
  have hd9 : |((202 : ℝ) * u_k03 * u_d0 * u_d3) - ((202 : ℝ) * (k3c * d3c * d3c))| ≤ ((8627 : ℝ) / 100000) := abs_c3 h_u_k03 h_u_d0 h_u_d3 (by norm_num)
  have hd10 : |((2484 : ℝ) * u_k03 * u_d3 ^ 2) - ((2484 : ℝ) * (k3c * d3c ^ 2))| ≤ ((106077 : ℝ) / 100000) := abs_cb2 h_u_k03 h_u_d3 (by norm_num)
  have hd11 : |((101 : ℝ) * u_k23 * u_d2 * u_d3) - ((101 : ℝ) * (k3c * d3c * d3c))| ≤ ((2157 : ℝ) / 50000) := abs_c3 h_u_k23 h_u_d2 h_u_d3 (by norm_num)
  have hd12 : |((-1167 : ℝ) * u_k23 * u_d3 ^ 2) - ((-1167 : ℝ) * (k3c * d3c ^ 2))| ≤ ((12459 : ℝ) / 25000) := abs_cb2 h_u_k23 h_u_d3 (by norm_num)
  have hd13 : |((-404 : ℝ) * u_d0 ^ 2) - ((-404 : ℝ) * (d3c ^ 2))| ≤ ((6829 : ℝ) / 100000) := abs_csq h_u_d0 (by norm_num)
  have hd14 : |((-828 : ℝ) * u_d0 * u_d3) - ((-828 : ℝ) * (d3c * d3c))| ≤ ((3499 : ℝ) / 25000) := abs_c2 h_u_d0 h_u_d3 (by norm_num)
  have hd15 : |((389 : ℝ) * u_d2 * u_d3) - ((389 : ℝ) * (d3c * d3c))| ≤ ((411 : ℝ) / 6250) := abs_c2 h_u_d2 h_u_d3 (by norm_num)
  have hd16 : |((-303 : ℝ) * u_d3 ^ 2) - ((-303 : ℝ) * (d3c ^ 2))| ≤ ((2561 : ℝ) / 50000) := abs_csq h_u_d3 (by norm_num)
  have hd17 : |(((103 : ℝ) / 2)) - (((103 : ℝ) / 2))| ≤ (0 : ℝ) := (by simp : |((103 : ℝ) / 2) - ((103 : ℝ) / 2)| ≤ 0)
  have htot := (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff hd0 hd1) hd2) hd3) hd4) hd5) hd6) hd7) hd8) hd9) hd10) hd11) hd12) hd13) hd14) hd15) hd16) hd17)
  have htri := abs_tri_diff htot
  exact htri.trans (by norm_num)

private lemma box3_hq1_2 (u_k01 : ℝ) (u_k02 : ℝ) (u_k03 : ℝ) (u_k23 : ℝ) (u_d0 : ℝ) (u_d2 : ℝ) (u_d3 : ℝ)
    (h_u_k01 : |u_k01 - ((30769189 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_k02 : |u_k02 - ((30769189 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_k03 : |u_k03 - ((30769189 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_k23 : |u_k23 - ((30769189 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_d0 : |u_d0 - ((11614491 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) (h_u_d2 : |u_d2 - ((11614491 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) (h_u_d3 : |u_d3 - ((11614491 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) :
    |(-2484 : ℝ) * u_k01 ^ 2 * u_d0 + (2334 : ℝ) * u_k01 * u_k02 * u_d0 + (828 : ℝ) * u_k01 * u_k02 * u_d2 + (606 : ℝ) * u_k01 * u_k03 * u_d0 + (828 : ℝ) * u_k01 * u_k03 * u_d3 + (-101 : ℝ) * u_k01 * u_k23 * u_d2 + (-389 : ℝ) * u_k01 * u_k23 * u_d3 + (-389 : ℝ) * u_k01 * u_d2 + (-101 : ℝ) * u_k01 * u_d3 + (-2334 : ℝ) * u_k02 * u_d0 + (-828 : ℝ) * u_k02 * u_d2 + (-606 : ℝ) * u_k03 * u_d0 + (-828 : ℝ) * u_k03 * u_d3 + (101 : ℝ) * u_k23 * u_d2 + (389 : ℝ) * u_k23 * u_d3 + (2484 : ℝ) * u_d0 + (389 : ℝ) * u_d2 + (101 : ℝ) * u_d3| ≤ ((26939 : ℝ) / 2500) := by
  have hd0 : |((-2484 : ℝ) * u_k01 ^ 2 * u_d0) - ((-2484 : ℝ) * (k3c ^ 2 * d3c))| ≤ ((256019 : ℝ) / 100000) := abs_c2sq h_u_k01 h_u_d0 (by norm_num)
  have hd1 : |((2334 : ℝ) * u_k01 * u_k02 * u_d0) - ((2334 : ℝ) * (k3c * k3c * d3c))| ≤ ((240559 : ℝ) / 100000) := abs_c3 h_u_k01 h_u_k02 h_u_d0 (by norm_num)
  have hd2 : |((828 : ℝ) * u_k01 * u_k02 * u_d2) - ((828 : ℝ) * (k3c * k3c * d3c))| ≤ ((4267 : ℝ) / 5000) := abs_c3 h_u_k01 h_u_k02 h_u_d2 (by norm_num)
  have hd3 : |((606 : ℝ) * u_k01 * u_k03 * u_d0) - ((606 : ℝ) * (k3c * k3c * d3c))| ≤ ((62459 : ℝ) / 100000) := abs_c3 h_u_k01 h_u_k03 h_u_d0 (by norm_num)
  have hd4 : |((828 : ℝ) * u_k01 * u_k03 * u_d3) - ((828 : ℝ) * (k3c * k3c * d3c))| ≤ ((4267 : ℝ) / 5000) := abs_c3 h_u_k01 h_u_k03 h_u_d3 (by norm_num)
  have hd5 : |((-101 : ℝ) * u_k01 * u_k23 * u_d2) - ((-101 : ℝ) * (k3c * k3c * d3c))| ≤ ((1041 : ℝ) / 10000) := abs_c3 h_u_k01 h_u_k23 h_u_d2 (by norm_num)
  have hd6 : |((-389 : ℝ) * u_k01 * u_k23 * u_d3) - ((-389 : ℝ) * (k3c * k3c * d3c))| ≤ ((20047 : ℝ) / 50000) := abs_c3 h_u_k01 h_u_k23 h_u_d3 (by norm_num)
  have hd7 : |((-389 : ℝ) * u_k01 * u_d2) - ((-389 : ℝ) * (k3c * d3c))| ≤ ((3057 : ℝ) / 20000) := abs_c2 h_u_k01 h_u_d2 (by norm_num)
  have hd8 : |((-101 : ℝ) * u_k01 * u_d3) - ((-101 : ℝ) * (k3c * d3c))| ≤ ((3969 : ℝ) / 100000) := abs_c2 h_u_k01 h_u_d3 (by norm_num)
  have hd9 : |((-2334 : ℝ) * u_k02 * u_d0) - ((-2334 : ℝ) * (k3c * d3c))| ≤ ((22927 : ℝ) / 25000) := abs_c2 h_u_k02 h_u_d0 (by norm_num)
  have hd10 : |((-828 : ℝ) * u_k02 * u_d2) - ((-828 : ℝ) * (k3c * d3c))| ≤ ((16267 : ℝ) / 50000) := abs_c2 h_u_k02 h_u_d2 (by norm_num)
  have hd11 : |((-606 : ℝ) * u_k03 * u_d0) - ((-606 : ℝ) * (k3c * d3c))| ≤ ((23811 : ℝ) / 100000) := abs_c2 h_u_k03 h_u_d0 (by norm_num)
  have hd12 : |((-828 : ℝ) * u_k03 * u_d3) - ((-828 : ℝ) * (k3c * d3c))| ≤ ((16267 : ℝ) / 50000) := abs_c2 h_u_k03 h_u_d3 (by norm_num)
  have hd13 : |((101 : ℝ) * u_k23 * u_d2) - ((101 : ℝ) * (k3c * d3c))| ≤ ((3969 : ℝ) / 100000) := abs_c2 h_u_k23 h_u_d2 (by norm_num)
  have hd14 : |((389 : ℝ) * u_k23 * u_d3) - ((389 : ℝ) * (k3c * d3c))| ≤ ((3057 : ℝ) / 20000) := abs_c2 h_u_k23 h_u_d3 (by norm_num)
  have hd15 : |((2484 : ℝ) * u_d0) - ((2484 : ℝ) * ((11614491 : ℝ) / 16777216))| ≤ ((30323 : ℝ) / 100000) := (abs_cmul_diff h_u_d0).trans (by norm_num)
  have hd16 : |((389 : ℝ) * u_d2) - ((389 : ℝ) * ((11614491 : ℝ) / 16777216))| ≤ ((4749 : ℝ) / 100000) := (abs_cmul_diff h_u_d2).trans (by norm_num)
  have hd17 : |((101 : ℝ) * u_d3) - ((101 : ℝ) * ((11614491 : ℝ) / 16777216))| ≤ ((1233 : ℝ) / 100000) := (abs_cmul_diff h_u_d3).trans (by norm_num)
  have htot := (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff hd0 hd1) hd2) hd3) hd4) hd5) hd6) hd7) hd8) hd9) hd10) hd11) hd12) hd13) hd14) hd15) hd16) hd17)
  have htri := abs_tri_diff htot
  exact htri.trans (by norm_num)

private lemma box3_row2 (δ_k02 : ℝ) (δ_k03 : ℝ) (δ_d0 : ℝ) (u_k01 : ℝ) (u_k02 : ℝ) (u_k03 : ℝ) (u_k23 : ℝ) (u_d0 : ℝ) (u_d2 : ℝ) (u_d3 : ℝ)
    (hdiff0 : (2 : ℝ) * δ_k02 * u_k01 * u_d0 * u_d2 + (-6 : ℝ) * δ_k02 * u_k02 * u_d2 ^ 2 + (2 : ℝ) * δ_k02 * u_k03 * u_d2 * u_d3 + (2 : ℝ) * δ_k02 * u_d0 * u_d2 + (2 : ℝ) * δ_k03 * u_k01 * u_d0 * u_d3 + (2 : ℝ) * δ_k03 * u_k02 * u_d2 * u_d3 + (-6 : ℝ) * δ_k03 * u_k03 * u_d3 ^ 2 + (2 : ℝ) * δ_k03 * u_d0 * u_d3 + (6 : ℝ) * δ_d0 * u_k01 ^ 2 * u_d0 + (-2 : ℝ) * δ_d0 * u_k01 * u_k02 * u_d2 + (-2 : ℝ) * δ_d0 * u_k01 * u_k03 * u_d3 + (2 : ℝ) * δ_d0 * u_k02 * u_d2 + (2 : ℝ) * δ_d0 * u_k03 * u_d3 + (-6 : ℝ) * δ_d0 * u_d0 = 0) (hdiff1 : ((-1 : ℝ) / 2) * δ_k02 ^ 3 + (2 : ℝ) * δ_k02 ^ 2 * δ_d0 * u_d2 + (2 : ℝ) * δ_k02 * δ_k03 * δ_d0 * u_d3 + (2 : ℝ) * δ_k02 * δ_d0 ^ 2 * u_k01 + (-2 : ℝ) * δ_k02 * δ_d0 ^ 2 + (4 : ℝ) * δ_k02 * u_k01 * u_d0 ^ 2 + ((-3 : ℝ) / 2) * δ_k02 * u_k02 ^ 2 + (2 : ℝ) * δ_k02 * u_k02 * u_d0 * u_d2 + δ_k02 * u_k23 * u_d2 * u_d3 + (-4 : ℝ) * δ_k02 * u_d0 ^ 2 + (-3 : ℝ) * δ_k02 * u_d2 ^ 2 + ((3 : ℝ) / 2) * δ_k02 + (2 : ℝ) * δ_k03 * u_k02 * u_d0 * u_d3 + (-3 : ℝ) * δ_k03 * u_k23 * u_d3 ^ 2 + δ_k03 * u_d2 * u_d3 + (6 : ℝ) * δ_d0 * u_k01 * u_k02 * u_d0 + -(δ_d0 * u_k01 * u_k23 * u_d3) + -(δ_d0 * u_k01 * u_d2) + (-6 : ℝ) * δ_d0 * u_k02 * u_d0 + δ_d0 * u_k23 * u_d3 + δ_d0 * u_d2 = 0) (hdiff2 : (2 : ℝ) * δ_k02 * δ_k03 * δ_d0 * u_d2 + (2 : ℝ) * δ_k02 * u_k03 * u_d0 * u_d2 + (-3 : ℝ) * δ_k02 * u_k23 * u_d2 ^ 2 + δ_k02 * u_d2 * u_d3 + ((-1 : ℝ) / 2) * δ_k03 ^ 3 + (2 : ℝ) * δ_k03 ^ 2 * δ_d0 * u_d3 + (2 : ℝ) * δ_k03 * δ_d0 ^ 2 * u_k01 + (-2 : ℝ) * δ_k03 * δ_d0 ^ 2 + (4 : ℝ) * δ_k03 * u_k01 * u_d0 ^ 2 + ((-3 : ℝ) / 2) * δ_k03 * u_k03 ^ 2 + (2 : ℝ) * δ_k03 * u_k03 * u_d0 * u_d3 + δ_k03 * u_k23 * u_d2 * u_d3 + (-4 : ℝ) * δ_k03 * u_d0 ^ 2 + (-3 : ℝ) * δ_k03 * u_d3 ^ 2 + ((3 : ℝ) / 2) * δ_k03 + (6 : ℝ) * δ_d0 * u_k01 * u_k03 * u_d0 + -(δ_d0 * u_k01 * u_k23 * u_d2) + -(δ_d0 * u_k01 * u_d3) + (-6 : ℝ) * δ_d0 * u_k03 * u_d0 + δ_d0 * u_k23 * u_d2 + δ_d0 * u_d3 = 0) :
    (100 : ℝ) * δ_d0 + (((-35 : ℝ) * δ_k02 ^ 2 + (140 : ℝ) * δ_k02 * δ_d0 * u_d2 + (140 : ℝ) * δ_k03 * δ_d0 * u_d2 + (140 : ℝ) * δ_k03 * δ_d0 * u_d3 + (140 : ℝ) * δ_d0 ^ 2 * u_k01 + (-140 : ℝ) * δ_d0 ^ 2 + (280 : ℝ) * u_k01 * u_d0 ^ 2 + (-202 : ℝ) * u_k01 * u_d0 * u_d2 + (-105 : ℝ) * u_k02 ^ 2 + (140 : ℝ) * u_k02 * u_d0 * u_d2 + (606 : ℝ) * u_k02 * u_d2 ^ 2 + (140 : ℝ) * u_k03 * u_d0 * u_d2 + (-202 : ℝ) * u_k03 * u_d2 * u_d3 + (-210 : ℝ) * u_k23 * u_d2 ^ 2 + (70 : ℝ) * u_k23 * u_d2 * u_d3 + (-280 : ℝ) * u_d0 ^ 2 + (-202 : ℝ) * u_d0 * u_d2 + (-210 : ℝ) * u_d2 ^ 2 + (70 : ℝ) * u_d2 * u_d3 + (105 : ℝ)) * δ_k02 + ((-35 : ℝ) * δ_k03 ^ 2 + (140 : ℝ) * δ_k03 * δ_d0 * u_d3 + (140 : ℝ) * δ_d0 ^ 2 * u_k01 + (-140 : ℝ) * δ_d0 ^ 2 + (280 : ℝ) * u_k01 * u_d0 ^ 2 + (-202 : ℝ) * u_k01 * u_d0 * u_d3 + (140 : ℝ) * u_k02 * u_d0 * u_d3 + (-202 : ℝ) * u_k02 * u_d2 * u_d3 + (-105 : ℝ) * u_k03 ^ 2 + (140 : ℝ) * u_k03 * u_d0 * u_d3 + (606 : ℝ) * u_k03 * u_d3 ^ 2 + (70 : ℝ) * u_k23 * u_d2 * u_d3 + (-210 : ℝ) * u_k23 * u_d3 ^ 2 + (-280 : ℝ) * u_d0 ^ 2 + (-202 : ℝ) * u_d0 * u_d3 + (70 : ℝ) * u_d2 * u_d3 + (-210 : ℝ) * u_d3 ^ 2 + (105 : ℝ)) * δ_k03 + ((-606 : ℝ) * u_k01 ^ 2 * u_d0 + (420 : ℝ) * u_k01 * u_k02 * u_d0 + (202 : ℝ) * u_k01 * u_k02 * u_d2 + (420 : ℝ) * u_k01 * u_k03 * u_d0 + (202 : ℝ) * u_k01 * u_k03 * u_d3 + (-70 : ℝ) * u_k01 * u_k23 * u_d2 + (-70 : ℝ) * u_k01 * u_k23 * u_d3 + (-70 : ℝ) * u_k01 * u_d2 + (-70 : ℝ) * u_k01 * u_d3 + (-420 : ℝ) * u_k02 * u_d0 + (-202 : ℝ) * u_k02 * u_d2 + (-420 : ℝ) * u_k03 * u_d0 + (-202 : ℝ) * u_k03 * u_d3 + (70 : ℝ) * u_k23 * u_d2 + (70 : ℝ) * u_k23 * u_d3 + (606 : ℝ) * u_d0 + (70 : ℝ) * u_d2 + (70 : ℝ) * u_d3 + (-100 : ℝ)) * δ_d0) = 0 := by
  linear_combination (-101 : ℝ) * hdiff0 + (70 : ℝ) * hdiff1 + (70 : ℝ) * hdiff2

private lemma box3_hq2_0 (δ_k02 : ℝ) (δ_k03 : ℝ) (δ_d0 : ℝ) (u_k01 : ℝ) (u_k02 : ℝ) (u_k03 : ℝ) (u_k23 : ℝ) (u_d0 : ℝ) (u_d2 : ℝ) (u_d3 : ℝ)
    (h_δ_k02 : |δ_k02| ≤ ((1 : ℝ) / 4096)) (h_δ_k03 : |δ_k03| ≤ ((1 : ℝ) / 4096)) (h_δ_d0 : |δ_d0| ≤ ((1 : ℝ) / 8192)) (h_u_k01 : |u_k01 - ((30769189 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_k02 : |u_k02 - ((30769189 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_k03 : |u_k03 - ((30769189 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_k23 : |u_k23 - ((30769189 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_d0 : |u_d0 - ((11614491 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) (h_u_d2 : |u_d2 - ((11614491 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) (h_u_d3 : |u_d3 - ((11614491 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) :
    |(-35 : ℝ) * δ_k02 ^ 2 + (140 : ℝ) * δ_k02 * δ_d0 * u_d2 + (140 : ℝ) * δ_k03 * δ_d0 * u_d2 + (140 : ℝ) * δ_k03 * δ_d0 * u_d3 + (140 : ℝ) * δ_d0 ^ 2 * u_k01 + (-140 : ℝ) * δ_d0 ^ 2 + (280 : ℝ) * u_k01 * u_d0 ^ 2 + (-202 : ℝ) * u_k01 * u_d0 * u_d2 + (-105 : ℝ) * u_k02 ^ 2 + (140 : ℝ) * u_k02 * u_d0 * u_d2 + (606 : ℝ) * u_k02 * u_d2 ^ 2 + (140 : ℝ) * u_k03 * u_d0 * u_d2 + (-202 : ℝ) * u_k03 * u_d2 * u_d3 + (-210 : ℝ) * u_k23 * u_d2 ^ 2 + (70 : ℝ) * u_k23 * u_d2 * u_d3 + (-280 : ℝ) * u_d0 ^ 2 + (-202 : ℝ) * u_d0 * u_d2 + (-210 : ℝ) * u_d2 ^ 2 + (70 : ℝ) * u_d2 * u_d3 + (105 : ℝ)| ≤ ((14499 : ℝ) / 10000) := by
  have hd0 : |((-35 : ℝ) * δ_k02 ^ 2) - ((-35 : ℝ) * ((0 : ℝ) ^ 2))| ≤ ((1 : ℝ) / 100000) := abs_csq (by simpa [sub_zero] using h_δ_k02 : |δ_k02 - 0| ≤ rk) (by norm_num)
  have hd1 : |((140 : ℝ) * δ_k02 * δ_d0 * u_d2) - ((140 : ℝ) * ((0 : ℝ) * (0 : ℝ) * d3c))| ≤ ((1 : ℝ) / 100000) := abs_c3 (by simpa [sub_zero] using h_δ_k02 : |δ_k02 - 0| ≤ rk) (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_d2 (by norm_num)
  have hd2 : |((140 : ℝ) * δ_k03 * δ_d0 * u_d2) - ((140 : ℝ) * ((0 : ℝ) * (0 : ℝ) * d3c))| ≤ ((1 : ℝ) / 100000) := abs_c3 (by simpa [sub_zero] using h_δ_k03 : |δ_k03 - 0| ≤ rk) (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_d2 (by norm_num)
  have hd3 : |((140 : ℝ) * δ_k03 * δ_d0 * u_d3) - ((140 : ℝ) * ((0 : ℝ) * (0 : ℝ) * d3c))| ≤ ((1 : ℝ) / 100000) := abs_c3 (by simpa [sub_zero] using h_δ_k03 : |δ_k03 - 0| ≤ rk) (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_d3 (by norm_num)
  have hd4 : |((140 : ℝ) * δ_d0 ^ 2 * u_k01) - ((140 : ℝ) * ((0 : ℝ) ^ 2 * k3c))| ≤ ((1 : ℝ) / 100000) := abs_c2sq (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_k01 (by norm_num)
  have hd5 : |((-140 : ℝ) * δ_d0 ^ 2) - ((-140 : ℝ) * ((0 : ℝ) ^ 2))| ≤ ((1 : ℝ) / 100000) := abs_csq (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) (by norm_num)
  have hd6 : |((280 : ℝ) * u_k01 * u_d0 ^ 2) - ((280 : ℝ) * (k3c * d3c ^ 2))| ≤ ((5979 : ℝ) / 50000) := abs_cb2 h_u_k01 h_u_d0 (by norm_num)
  have hd7 : |((-202 : ℝ) * u_k01 * u_d0 * u_d2) - ((-202 : ℝ) * (k3c * d3c * d3c))| ≤ ((8627 : ℝ) / 100000) := abs_c3 h_u_k01 h_u_d0 h_u_d2 (by norm_num)
  have hd8 : |((-105 : ℝ) * u_k02 ^ 2) - ((-105 : ℝ) * (k3c ^ 2))| ≤ ((2351 : ℝ) / 25000) := abs_csq h_u_k02 (by norm_num)
  have hd9 : |((140 : ℝ) * u_k02 * u_d0 * u_d2) - ((140 : ℝ) * (k3c * d3c * d3c))| ≤ ((5979 : ℝ) / 100000) := abs_c3 h_u_k02 h_u_d0 h_u_d2 (by norm_num)
  have hd10 : |((606 : ℝ) * u_k02 * u_d2 ^ 2) - ((606 : ℝ) * (k3c * d3c ^ 2))| ≤ ((25879 : ℝ) / 100000) := abs_cb2 h_u_k02 h_u_d2 (by norm_num)
  have hd11 : |((140 : ℝ) * u_k03 * u_d0 * u_d2) - ((140 : ℝ) * (k3c * d3c * d3c))| ≤ ((5979 : ℝ) / 100000) := abs_c3 h_u_k03 h_u_d0 h_u_d2 (by norm_num)
  have hd12 : |((-202 : ℝ) * u_k03 * u_d2 * u_d3) - ((-202 : ℝ) * (k3c * d3c * d3c))| ≤ ((8627 : ℝ) / 100000) := abs_c3 h_u_k03 h_u_d2 h_u_d3 (by norm_num)
  have hd13 : |((-210 : ℝ) * u_k23 * u_d2 ^ 2) - ((-210 : ℝ) * (k3c * d3c ^ 2))| ≤ ((1121 : ℝ) / 12500) := abs_cb2 h_u_k23 h_u_d2 (by norm_num)
  have hd14 : |((70 : ℝ) * u_k23 * u_d2 * u_d3) - ((70 : ℝ) * (k3c * d3c * d3c))| ≤ ((299 : ℝ) / 10000) := abs_c3 h_u_k23 h_u_d2 h_u_d3 (by norm_num)
  have hd15 : |((-280 : ℝ) * u_d0 ^ 2) - ((-280 : ℝ) * (d3c ^ 2))| ≤ ((4733 : ℝ) / 100000) := abs_csq h_u_d0 (by norm_num)
  have hd16 : |((-202 : ℝ) * u_d0 * u_d2) - ((-202 : ℝ) * (d3c * d3c))| ≤ ((683 : ℝ) / 20000) := abs_c2 h_u_d0 h_u_d2 (by norm_num)
  have hd17 : |((-210 : ℝ) * u_d2 ^ 2) - ((-210 : ℝ) * (d3c ^ 2))| ≤ ((71 : ℝ) / 2000) := abs_csq h_u_d2 (by norm_num)
  have hd18 : |((70 : ℝ) * u_d2 * u_d3) - ((70 : ℝ) * (d3c * d3c))| ≤ ((37 : ℝ) / 3125) := abs_c2 h_u_d2 h_u_d3 (by norm_num)
  have hd19 : |((105 : ℝ)) - ((105 : ℝ))| ≤ (0 : ℝ) := (by simp : |(105 : ℝ) - (105 : ℝ)| ≤ 0)
  have htot := (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff hd0 hd1) hd2) hd3) hd4) hd5) hd6) hd7) hd8) hd9) hd10) hd11) hd12) hd13) hd14) hd15) hd16) hd17) hd18) hd19)
  have htri := abs_tri_diff htot
  exact htri.trans (by norm_num)

private lemma box3_hq2_1 (δ_k03 : ℝ) (δ_d0 : ℝ) (u_k01 : ℝ) (u_k02 : ℝ) (u_k03 : ℝ) (u_k23 : ℝ) (u_d0 : ℝ) (u_d2 : ℝ) (u_d3 : ℝ)
    (h_δ_k03 : |δ_k03| ≤ ((1 : ℝ) / 4096)) (h_δ_d0 : |δ_d0| ≤ ((1 : ℝ) / 8192)) (h_u_k01 : |u_k01 - ((30769189 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_k02 : |u_k02 - ((30769189 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_k03 : |u_k03 - ((30769189 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_k23 : |u_k23 - ((30769189 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_d0 : |u_d0 - ((11614491 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) (h_u_d2 : |u_d2 - ((11614491 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) (h_u_d3 : |u_d3 - ((11614491 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) :
    |(-35 : ℝ) * δ_k03 ^ 2 + (140 : ℝ) * δ_k03 * δ_d0 * u_d3 + (140 : ℝ) * δ_d0 ^ 2 * u_k01 + (-140 : ℝ) * δ_d0 ^ 2 + (280 : ℝ) * u_k01 * u_d0 ^ 2 + (-202 : ℝ) * u_k01 * u_d0 * u_d3 + (140 : ℝ) * u_k02 * u_d0 * u_d3 + (-202 : ℝ) * u_k02 * u_d2 * u_d3 + (-105 : ℝ) * u_k03 ^ 2 + (140 : ℝ) * u_k03 * u_d0 * u_d3 + (606 : ℝ) * u_k03 * u_d3 ^ 2 + (70 : ℝ) * u_k23 * u_d2 * u_d3 + (-210 : ℝ) * u_k23 * u_d3 ^ 2 + (-280 : ℝ) * u_d0 ^ 2 + (-202 : ℝ) * u_d0 * u_d3 + (70 : ℝ) * u_d2 * u_d3 + (-210 : ℝ) * u_d3 ^ 2 + (105 : ℝ)| ≤ ((14499 : ℝ) / 10000) := by
  have hd0 : |((-35 : ℝ) * δ_k03 ^ 2) - ((-35 : ℝ) * ((0 : ℝ) ^ 2))| ≤ ((1 : ℝ) / 100000) := abs_csq (by simpa [sub_zero] using h_δ_k03 : |δ_k03 - 0| ≤ rk) (by norm_num)
  have hd1 : |((140 : ℝ) * δ_k03 * δ_d0 * u_d3) - ((140 : ℝ) * ((0 : ℝ) * (0 : ℝ) * d3c))| ≤ ((1 : ℝ) / 100000) := abs_c3 (by simpa [sub_zero] using h_δ_k03 : |δ_k03 - 0| ≤ rk) (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_d3 (by norm_num)
  have hd2 : |((140 : ℝ) * δ_d0 ^ 2 * u_k01) - ((140 : ℝ) * ((0 : ℝ) ^ 2 * k3c))| ≤ ((1 : ℝ) / 100000) := abs_c2sq (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) h_u_k01 (by norm_num)
  have hd3 : |((-140 : ℝ) * δ_d0 ^ 2) - ((-140 : ℝ) * ((0 : ℝ) ^ 2))| ≤ ((1 : ℝ) / 100000) := abs_csq (by simpa [sub_zero] using h_δ_d0 : |δ_d0 - 0| ≤ rd) (by norm_num)
  have hd4 : |((280 : ℝ) * u_k01 * u_d0 ^ 2) - ((280 : ℝ) * (k3c * d3c ^ 2))| ≤ ((5979 : ℝ) / 50000) := abs_cb2 h_u_k01 h_u_d0 (by norm_num)
  have hd5 : |((-202 : ℝ) * u_k01 * u_d0 * u_d3) - ((-202 : ℝ) * (k3c * d3c * d3c))| ≤ ((8627 : ℝ) / 100000) := abs_c3 h_u_k01 h_u_d0 h_u_d3 (by norm_num)
  have hd6 : |((140 : ℝ) * u_k02 * u_d0 * u_d3) - ((140 : ℝ) * (k3c * d3c * d3c))| ≤ ((5979 : ℝ) / 100000) := abs_c3 h_u_k02 h_u_d0 h_u_d3 (by norm_num)
  have hd7 : |((-202 : ℝ) * u_k02 * u_d2 * u_d3) - ((-202 : ℝ) * (k3c * d3c * d3c))| ≤ ((8627 : ℝ) / 100000) := abs_c3 h_u_k02 h_u_d2 h_u_d3 (by norm_num)
  have hd8 : |((-105 : ℝ) * u_k03 ^ 2) - ((-105 : ℝ) * (k3c ^ 2))| ≤ ((2351 : ℝ) / 25000) := abs_csq h_u_k03 (by norm_num)
  have hd9 : |((140 : ℝ) * u_k03 * u_d0 * u_d3) - ((140 : ℝ) * (k3c * d3c * d3c))| ≤ ((5979 : ℝ) / 100000) := abs_c3 h_u_k03 h_u_d0 h_u_d3 (by norm_num)
  have hd10 : |((606 : ℝ) * u_k03 * u_d3 ^ 2) - ((606 : ℝ) * (k3c * d3c ^ 2))| ≤ ((25879 : ℝ) / 100000) := abs_cb2 h_u_k03 h_u_d3 (by norm_num)
  have hd11 : |((70 : ℝ) * u_k23 * u_d2 * u_d3) - ((70 : ℝ) * (k3c * d3c * d3c))| ≤ ((299 : ℝ) / 10000) := abs_c3 h_u_k23 h_u_d2 h_u_d3 (by norm_num)
  have hd12 : |((-210 : ℝ) * u_k23 * u_d3 ^ 2) - ((-210 : ℝ) * (k3c * d3c ^ 2))| ≤ ((1121 : ℝ) / 12500) := abs_cb2 h_u_k23 h_u_d3 (by norm_num)
  have hd13 : |((-280 : ℝ) * u_d0 ^ 2) - ((-280 : ℝ) * (d3c ^ 2))| ≤ ((4733 : ℝ) / 100000) := abs_csq h_u_d0 (by norm_num)
  have hd14 : |((-202 : ℝ) * u_d0 * u_d3) - ((-202 : ℝ) * (d3c * d3c))| ≤ ((683 : ℝ) / 20000) := abs_c2 h_u_d0 h_u_d3 (by norm_num)
  have hd15 : |((70 : ℝ) * u_d2 * u_d3) - ((70 : ℝ) * (d3c * d3c))| ≤ ((37 : ℝ) / 3125) := abs_c2 h_u_d2 h_u_d3 (by norm_num)
  have hd16 : |((-210 : ℝ) * u_d3 ^ 2) - ((-210 : ℝ) * (d3c ^ 2))| ≤ ((71 : ℝ) / 2000) := abs_csq h_u_d3 (by norm_num)
  have hd17 : |((105 : ℝ)) - ((105 : ℝ))| ≤ (0 : ℝ) := (by simp : |(105 : ℝ) - (105 : ℝ)| ≤ 0)
  have htot := (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff hd0 hd1) hd2) hd3) hd4) hd5) hd6) hd7) hd8) hd9) hd10) hd11) hd12) hd13) hd14) hd15) hd16) hd17)
  have htri := abs_tri_diff htot
  exact htri.trans (by norm_num)

private lemma box3_hq2_2 (u_k01 : ℝ) (u_k02 : ℝ) (u_k03 : ℝ) (u_k23 : ℝ) (u_d0 : ℝ) (u_d2 : ℝ) (u_d3 : ℝ)
    (h_u_k01 : |u_k01 - ((30769189 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_k02 : |u_k02 - ((30769189 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_k03 : |u_k03 - ((30769189 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_k23 : |u_k23 - ((30769189 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096)) (h_u_d0 : |u_d0 - ((11614491 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) (h_u_d2 : |u_d2 - ((11614491 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) (h_u_d3 : |u_d3 - ((11614491 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192)) :
    |(-606 : ℝ) * u_k01 ^ 2 * u_d0 + (420 : ℝ) * u_k01 * u_k02 * u_d0 + (202 : ℝ) * u_k01 * u_k02 * u_d2 + (420 : ℝ) * u_k01 * u_k03 * u_d0 + (202 : ℝ) * u_k01 * u_k03 * u_d3 + (-70 : ℝ) * u_k01 * u_k23 * u_d2 + (-70 : ℝ) * u_k01 * u_k23 * u_d3 + (-70 : ℝ) * u_k01 * u_d2 + (-70 : ℝ) * u_k01 * u_d3 + (-420 : ℝ) * u_k02 * u_d0 + (-202 : ℝ) * u_k02 * u_d2 + (-420 : ℝ) * u_k03 * u_d0 + (-202 : ℝ) * u_k03 * u_d3 + (70 : ℝ) * u_k23 * u_d2 + (70 : ℝ) * u_k23 * u_d3 + (606 : ℝ) * u_d0 + (70 : ℝ) * u_d2 + (70 : ℝ) * u_d3 + (-100 : ℝ)| ≤ ((61357 : ℝ) / 10000) := by
  have hd0 : |((-606 : ℝ) * u_k01 ^ 2 * u_d0) - ((-606 : ℝ) * (k3c ^ 2 * d3c))| ≤ ((62459 : ℝ) / 100000) := abs_c2sq h_u_k01 h_u_d0 (by norm_num)
  have hd1 : |((420 : ℝ) * u_k01 * u_k02 * u_d0) - ((420 : ℝ) * (k3c * k3c * d3c))| ≤ ((43289 : ℝ) / 100000) := abs_c3 h_u_k01 h_u_k02 h_u_d0 (by norm_num)
  have hd2 : |((202 : ℝ) * u_k01 * u_k02 * u_d2) - ((202 : ℝ) * (k3c * k3c * d3c))| ≤ ((1041 : ℝ) / 5000) := abs_c3 h_u_k01 h_u_k02 h_u_d2 (by norm_num)
  have hd3 : |((420 : ℝ) * u_k01 * u_k03 * u_d0) - ((420 : ℝ) * (k3c * k3c * d3c))| ≤ ((43289 : ℝ) / 100000) := abs_c3 h_u_k01 h_u_k03 h_u_d0 (by norm_num)
  have hd4 : |((202 : ℝ) * u_k01 * u_k03 * u_d3) - ((202 : ℝ) * (k3c * k3c * d3c))| ≤ ((1041 : ℝ) / 5000) := abs_c3 h_u_k01 h_u_k03 h_u_d3 (by norm_num)
  have hd5 : |((-70 : ℝ) * u_k01 * u_k23 * u_d2) - ((-70 : ℝ) * (k3c * k3c * d3c))| ≤ ((1443 : ℝ) / 20000) := abs_c3 h_u_k01 h_u_k23 h_u_d2 (by norm_num)
  have hd6 : |((-70 : ℝ) * u_k01 * u_k23 * u_d3) - ((-70 : ℝ) * (k3c * k3c * d3c))| ≤ ((1443 : ℝ) / 20000) := abs_c3 h_u_k01 h_u_k23 h_u_d3 (by norm_num)
  have hd7 : |((-70 : ℝ) * u_k01 * u_d2) - ((-70 : ℝ) * (k3c * d3c))| ≤ ((2751 : ℝ) / 100000) := abs_c2 h_u_k01 h_u_d2 (by norm_num)
  have hd8 : |((-70 : ℝ) * u_k01 * u_d3) - ((-70 : ℝ) * (k3c * d3c))| ≤ ((2751 : ℝ) / 100000) := abs_c2 h_u_k01 h_u_d3 (by norm_num)
  have hd9 : |((-420 : ℝ) * u_k02 * u_d0) - ((-420 : ℝ) * (k3c * d3c))| ≤ ((16503 : ℝ) / 100000) := abs_c2 h_u_k02 h_u_d0 (by norm_num)
  have hd10 : |((-202 : ℝ) * u_k02 * u_d2) - ((-202 : ℝ) * (k3c * d3c))| ≤ ((7937 : ℝ) / 100000) := abs_c2 h_u_k02 h_u_d2 (by norm_num)
  have hd11 : |((-420 : ℝ) * u_k03 * u_d0) - ((-420 : ℝ) * (k3c * d3c))| ≤ ((16503 : ℝ) / 100000) := abs_c2 h_u_k03 h_u_d0 (by norm_num)
  have hd12 : |((-202 : ℝ) * u_k03 * u_d3) - ((-202 : ℝ) * (k3c * d3c))| ≤ ((7937 : ℝ) / 100000) := abs_c2 h_u_k03 h_u_d3 (by norm_num)
  have hd13 : |((70 : ℝ) * u_k23 * u_d2) - ((70 : ℝ) * (k3c * d3c))| ≤ ((2751 : ℝ) / 100000) := abs_c2 h_u_k23 h_u_d2 (by norm_num)
  have hd14 : |((70 : ℝ) * u_k23 * u_d3) - ((70 : ℝ) * (k3c * d3c))| ≤ ((2751 : ℝ) / 100000) := abs_c2 h_u_k23 h_u_d3 (by norm_num)
  have hd15 : |((606 : ℝ) * u_d0) - ((606 : ℝ) * ((11614491 : ℝ) / 16777216))| ≤ ((3699 : ℝ) / 50000) := (abs_cmul_diff h_u_d0).trans (by norm_num)
  have hd16 : |((70 : ℝ) * u_d2) - ((70 : ℝ) * ((11614491 : ℝ) / 16777216))| ≤ ((171 : ℝ) / 20000) := (abs_cmul_diff h_u_d2).trans (by norm_num)
  have hd17 : |((70 : ℝ) * u_d3) - ((70 : ℝ) * ((11614491 : ℝ) / 16777216))| ≤ ((171 : ℝ) / 20000) := (abs_cmul_diff h_u_d3).trans (by norm_num)
  have hd18 : |((-100 : ℝ)) - ((-100 : ℝ))| ≤ (0 : ℝ) := (by simp : |(-100 : ℝ) - (-100 : ℝ)| ≤ 0)
  have htot := (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff (abs_add_diff hd0 hd1) hd2) hd3) hd4) hd5) hd6) hd7) hd8) hd9) hd10) hd11) hd12) hd13) hd14) hd15) hd16) hd17) hd18)
  have htri := abs_tri_diff htot
  exact htri.trans (by norm_num)

private lemma box3_sym (K : FaceMatrix) (hs : Kᵀ = K) (hd : ∀ i, K i i = 1)
    (d : Fin 4 → ℝ)
    (hreg : normalGram K = K * ((4 : ℝ) • diagonal (fun i => d i ^ 2) - vecMulVec d d) * K)
    (hk_k01 : |K 0 1 - ((30769189 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096))
    (hk_k02 : |K 0 2 - ((30769189 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096))
    (hk_k03 : |K 0 3 - ((30769189 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096))
    (hk_k12 : |K 1 2 - ((30769189 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096))
    (hk_k13 : |K 1 3 - ((30769189 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096))
    (hk_k23 : |K 2 3 - ((30769189 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096))
    (hd_d0 : |d 0 - ((11614491 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192))
    (hd_d1 : |d 1 - ((11614491 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192))
    (hd_d2 : |d 2 - ((11614491 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192))
    (hd_d3 : |d 3 - ((11614491 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192))
    : ∀ i j, K ((Equiv.swap (0 : Fin 4) 1) i) ((Equiv.swap (0 : Fin 4) 1) j) = K i j := by
  have hsym : ∀ i j : Fin 4, K j i = K i j := fun i j => by
    have h := congrArg (fun M : FaceMatrix => M i j) hs
    simpa only [Matrix.transpose_apply] using h
  let u_k01 : ℝ := K 0 1
  let u_k02 : ℝ := (K 0 2 + K 1 2) / 2
  let u_k03 : ℝ := (K 0 3 + K 1 3) / 2
  let u_k23 : ℝ := K 2 3
  let u_d0 : ℝ := (d 0 + d 1) / 2
  let u_d2 : ℝ := d 2
  let u_d3 : ℝ := d 3
  let δ_k02 : ℝ := (K 0 2 - K 1 2) / 2
  let δ_k03 : ℝ := (K 0 3 - K 1 3) / 2
  let δ_d0 : ℝ := (d 0 - d 1) / 2
  have h_u_k01 : |u_k01 - ((30769189 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096) := hk_k01
  have h_u_k02 : |u_k02 - ((30769189 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096) := abs_midpoint_le hk_k02 hk_k12
  have h_u_k03 : |u_k03 - ((30769189 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096) := abs_midpoint_le hk_k03 hk_k13
  have h_u_k23 : |u_k23 - ((30769189 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 4096) := hk_k23
  have h_u_d0 : |u_d0 - ((11614491 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192) := abs_midpoint_le hd_d0 hd_d1
  have h_u_d2 : |u_d2 - ((11614491 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192) := hd_d2
  have h_u_d3 : |u_d3 - ((11614491 : ℝ) / 16777216)| ≤ ((1 : ℝ) / 8192) := hd_d3
  have h_δ_k02 : |δ_k02| ≤ ((1 : ℝ) / 4096) := abs_halfdiff_le hk_k02 hk_k12
  have h_δ_k03 : |δ_k03| ≤ ((1 : ℝ) / 4096) := abs_halfdiff_le hk_k03 hk_k13
  have h_δ_d0 : |δ_d0| ≤ ((1 : ℝ) / 8192) := abs_halfdiff_le hd_d0 hd_d1
  have he_k01 : K 0 1 = u_k01 := rfl
  have he_k23 : K 2 3 = u_k23 := rfl
  have he_d2 : d 2 = u_d2 := rfl
  have he_d3 : d 3 = u_d3 := rfl
  have he_k02 : K 0 2 = u_k02 + δ_k02 := by dsimp [u_k02, δ_k02]; ring
  have he_k12 : K 1 2 = u_k02 - δ_k02 := by dsimp [u_k02, δ_k02]; ring
  have he_k03 : K 0 3 = u_k03 + δ_k03 := by dsimp [u_k03, δ_k03]; ring
  have he_k13 : K 1 3 = u_k03 - δ_k03 := by dsimp [u_k03, δ_k03]; ring
  have he_d0 : d 0 = u_d0 + δ_d0 := by dsimp [u_d0, δ_d0]; ring
  have he_d1 : d 1 = u_d0 - δ_d0 := by dsimp [u_d0, δ_d0]; ring
  have hf0a := reg_entry K d hreg 0 0
  have hf0b := reg_entry K d hreg 1 1
  simp only [Fin.sum_univ_four, hd] at hf0a hf0b
  try rw [hsym 0 1] at hf0a
  try rw [hsym 0 1] at hf0b
  try rw [hsym 0 2] at hf0a
  try rw [hsym 0 2] at hf0b
  try rw [hsym 0 3] at hf0a
  try rw [hsym 0 3] at hf0b
  try rw [hsym 1 2] at hf0a
  try rw [hsym 1 2] at hf0b
  try rw [hsym 1 3] at hf0a
  try rw [hsym 1 3] at hf0b
  try rw [hsym 2 3] at hf0a
  try rw [hsym 2 3] at hf0b
  try rw [he_k01] at hf0a
  try rw [he_k01] at hf0b
  try rw [he_k23] at hf0a
  try rw [he_k23] at hf0b
  try rw [he_d2] at hf0a
  try rw [he_d2] at hf0b
  try rw [he_d3] at hf0a
  try rw [he_d3] at hf0b
  try rw [he_k02] at hf0a
  try rw [he_k02] at hf0b
  try rw [he_k12] at hf0a
  try rw [he_k12] at hf0b
  try rw [he_k03] at hf0a
  try rw [he_k03] at hf0b
  try rw [he_k13] at hf0a
  try rw [he_k13] at hf0b
  try rw [he_d0] at hf0a
  try rw [he_d0] at hf0b
  try rw [he_d1] at hf0a
  try rw [he_d1] at hf0b
  have hdiff0 : (2 : ℝ) * δ_k02 * u_k01 * u_d0 * u_d2 + (-6 : ℝ) * δ_k02 * u_k02 * u_d2 ^ 2 + (2 : ℝ) * δ_k02 * u_k03 * u_d2 * u_d3 + (2 : ℝ) * δ_k02 * u_d0 * u_d2 + (2 : ℝ) * δ_k03 * u_k01 * u_d0 * u_d3 + (2 : ℝ) * δ_k03 * u_k02 * u_d2 * u_d3 + (-6 : ℝ) * δ_k03 * u_k03 * u_d3 ^ 2 + (2 : ℝ) * δ_k03 * u_d0 * u_d3 + (6 : ℝ) * δ_d0 * u_k01 ^ 2 * u_d0 + (-2 : ℝ) * δ_d0 * u_k01 * u_k02 * u_d2 + (-2 : ℝ) * δ_d0 * u_k01 * u_k03 * u_d3 + (2 : ℝ) * δ_d0 * u_k02 * u_d2 + (2 : ℝ) * δ_d0 * u_k03 * u_d3 + (-6 : ℝ) * δ_d0 * u_d0 = 0 := by linear_combination (hf0a - hf0b) / 2
  have hf1a := reg_entry K d hreg 0 2
  have hf1b := reg_entry K d hreg 1 2
  simp only [Fin.sum_univ_four, hd] at hf1a hf1b
  try rw [hsym 0 1] at hf1a
  try rw [hsym 0 1] at hf1b
  try rw [hsym 0 2] at hf1a
  try rw [hsym 0 2] at hf1b
  try rw [hsym 0 3] at hf1a
  try rw [hsym 0 3] at hf1b
  try rw [hsym 1 2] at hf1a
  try rw [hsym 1 2] at hf1b
  try rw [hsym 1 3] at hf1a
  try rw [hsym 1 3] at hf1b
  try rw [hsym 2 3] at hf1a
  try rw [hsym 2 3] at hf1b
  try rw [he_k01] at hf1a
  try rw [he_k01] at hf1b
  try rw [he_k23] at hf1a
  try rw [he_k23] at hf1b
  try rw [he_d2] at hf1a
  try rw [he_d2] at hf1b
  try rw [he_d3] at hf1a
  try rw [he_d3] at hf1b
  try rw [he_k02] at hf1a
  try rw [he_k02] at hf1b
  try rw [he_k12] at hf1a
  try rw [he_k12] at hf1b
  try rw [he_k03] at hf1a
  try rw [he_k03] at hf1b
  try rw [he_k13] at hf1a
  try rw [he_k13] at hf1b
  try rw [he_d0] at hf1a
  try rw [he_d0] at hf1b
  try rw [he_d1] at hf1a
  try rw [he_d1] at hf1b
  have hdiff1 : ((-1 : ℝ) / 2) * δ_k02 ^ 3 + (2 : ℝ) * δ_k02 ^ 2 * δ_d0 * u_d2 + (2 : ℝ) * δ_k02 * δ_k03 * δ_d0 * u_d3 + (2 : ℝ) * δ_k02 * δ_d0 ^ 2 * u_k01 + (-2 : ℝ) * δ_k02 * δ_d0 ^ 2 + (4 : ℝ) * δ_k02 * u_k01 * u_d0 ^ 2 + ((-3 : ℝ) / 2) * δ_k02 * u_k02 ^ 2 + (2 : ℝ) * δ_k02 * u_k02 * u_d0 * u_d2 + δ_k02 * u_k23 * u_d2 * u_d3 + (-4 : ℝ) * δ_k02 * u_d0 ^ 2 + (-3 : ℝ) * δ_k02 * u_d2 ^ 2 + ((3 : ℝ) / 2) * δ_k02 + (2 : ℝ) * δ_k03 * u_k02 * u_d0 * u_d3 + (-3 : ℝ) * δ_k03 * u_k23 * u_d3 ^ 2 + δ_k03 * u_d2 * u_d3 + (6 : ℝ) * δ_d0 * u_k01 * u_k02 * u_d0 + -(δ_d0 * u_k01 * u_k23 * u_d3) + -(δ_d0 * u_k01 * u_d2) + (-6 : ℝ) * δ_d0 * u_k02 * u_d0 + δ_d0 * u_k23 * u_d3 + δ_d0 * u_d2 = 0 := by linear_combination (hf1a - hf1b) / 2
  have hf2a := reg_entry K d hreg 0 3
  have hf2b := reg_entry K d hreg 1 3
  simp only [Fin.sum_univ_four, hd] at hf2a hf2b
  try rw [hsym 0 1] at hf2a
  try rw [hsym 0 1] at hf2b
  try rw [hsym 0 2] at hf2a
  try rw [hsym 0 2] at hf2b
  try rw [hsym 0 3] at hf2a
  try rw [hsym 0 3] at hf2b
  try rw [hsym 1 2] at hf2a
  try rw [hsym 1 2] at hf2b
  try rw [hsym 1 3] at hf2a
  try rw [hsym 1 3] at hf2b
  try rw [hsym 2 3] at hf2a
  try rw [hsym 2 3] at hf2b
  try rw [he_k01] at hf2a
  try rw [he_k01] at hf2b
  try rw [he_k23] at hf2a
  try rw [he_k23] at hf2b
  try rw [he_d2] at hf2a
  try rw [he_d2] at hf2b
  try rw [he_d3] at hf2a
  try rw [he_d3] at hf2b
  try rw [he_k02] at hf2a
  try rw [he_k02] at hf2b
  try rw [he_k12] at hf2a
  try rw [he_k12] at hf2b
  try rw [he_k03] at hf2a
  try rw [he_k03] at hf2b
  try rw [he_k13] at hf2a
  try rw [he_k13] at hf2b
  try rw [he_d0] at hf2a
  try rw [he_d0] at hf2b
  try rw [he_d1] at hf2a
  try rw [he_d1] at hf2b
  have hdiff2 : (2 : ℝ) * δ_k02 * δ_k03 * δ_d0 * u_d2 + (2 : ℝ) * δ_k02 * u_k03 * u_d0 * u_d2 + (-3 : ℝ) * δ_k02 * u_k23 * u_d2 ^ 2 + δ_k02 * u_d2 * u_d3 + ((-1 : ℝ) / 2) * δ_k03 ^ 3 + (2 : ℝ) * δ_k03 ^ 2 * δ_d0 * u_d3 + (2 : ℝ) * δ_k03 * δ_d0 ^ 2 * u_k01 + (-2 : ℝ) * δ_k03 * δ_d0 ^ 2 + (4 : ℝ) * δ_k03 * u_k01 * u_d0 ^ 2 + ((-3 : ℝ) / 2) * δ_k03 * u_k03 ^ 2 + (2 : ℝ) * δ_k03 * u_k03 * u_d0 * u_d3 + δ_k03 * u_k23 * u_d2 * u_d3 + (-4 : ℝ) * δ_k03 * u_d0 ^ 2 + (-3 : ℝ) * δ_k03 * u_d3 ^ 2 + ((3 : ℝ) / 2) * δ_k03 + (6 : ℝ) * δ_d0 * u_k01 * u_k03 * u_d0 + -(δ_d0 * u_k01 * u_k23 * u_d2) + -(δ_d0 * u_k01 * u_d3) + (-6 : ℝ) * δ_d0 * u_k03 * u_d0 + δ_d0 * u_k23 * u_d2 + δ_d0 * u_d3 = 0 := by linear_combination (hf2a - hf2b) / 2
  let M : ℝ := max (max (|δ_k02|) |δ_k03|) |δ_d0|
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg δ_k02) (by simp [M])
  have hM_k02 : |δ_k02| ≤ M := by simp [M]
  have hM_k03 : |δ_k03| ≤ M := by simp [M]
  have hM_d0 : |δ_d0| ≤ M := by simp [M]
  have hrow0 := box3_row0 δ_k02 δ_k03 δ_d0 u_k01 u_k02 u_k03 u_k23 u_d0 u_d2 u_d3 hdiff0 hdiff1 hdiff2
  have hq0_0 := box3_hq0_0 δ_k02 δ_k03 δ_d0 u_k01 u_k02 u_k03 u_k23 u_d0 u_d2 u_d3 h_δ_k02 h_δ_k03 h_δ_d0 h_u_k01 h_u_k02 h_u_k03 h_u_k23 h_u_d0 h_u_d2 h_u_d3
  have hq0_1 := box3_hq0_1 δ_k03 δ_d0 u_k01 u_k02 u_k03 u_k23 u_d0 u_d2 u_d3 h_δ_k03 h_δ_d0 h_u_k01 h_u_k02 h_u_k03 h_u_k23 h_u_d0 h_u_d2 h_u_d3
  have hq0_2 := box3_hq0_2 u_k01 u_k02 u_k03 u_k23 u_d0 u_d2 u_d3 h_u_k01 h_u_k02 h_u_k03 h_u_k23 h_u_d0 h_u_d2 h_u_d3
  have hb0 : (100 : ℝ) * |δ_k02| ≤ 90 * M :=
    abs_row3_bound hrow0 hq0_0 hq0_1 hq0_2 hM_k02 hM_k03 hM_d0 hM_nn (by norm_num)
  have hrow1 := box3_row1 δ_k02 δ_k03 δ_d0 u_k01 u_k02 u_k03 u_k23 u_d0 u_d2 u_d3 hdiff0 hdiff1 hdiff2
  have hq1_0 := box3_hq1_0 δ_k02 δ_k03 δ_d0 u_k01 u_k02 u_k03 u_k23 u_d0 u_d2 u_d3 h_δ_k02 h_δ_k03 h_δ_d0 h_u_k01 h_u_k02 h_u_k03 h_u_k23 h_u_d0 h_u_d2 h_u_d3
  have hq1_1 := box3_hq1_1 δ_k03 δ_d0 u_k01 u_k02 u_k03 u_k23 u_d0 u_d2 u_d3 h_δ_k03 h_δ_d0 h_u_k01 h_u_k02 h_u_k03 h_u_k23 h_u_d0 h_u_d2 h_u_d3
  have hq1_2 := box3_hq1_2 u_k01 u_k02 u_k03 u_k23 u_d0 u_d2 u_d3 h_u_k01 h_u_k02 h_u_k03 h_u_k23 h_u_d0 h_u_d2 h_u_d3
  have hb1 : (100 : ℝ) * |δ_k03| ≤ 90 * M :=
    abs_row3_bound hrow1 hq1_0 hq1_1 hq1_2 hM_k02 hM_k03 hM_d0 hM_nn (by norm_num)
  have hrow2 := box3_row2 δ_k02 δ_k03 δ_d0 u_k01 u_k02 u_k03 u_k23 u_d0 u_d2 u_d3 hdiff0 hdiff1 hdiff2
  have hq2_0 := box3_hq2_0 δ_k02 δ_k03 δ_d0 u_k01 u_k02 u_k03 u_k23 u_d0 u_d2 u_d3 h_δ_k02 h_δ_k03 h_δ_d0 h_u_k01 h_u_k02 h_u_k03 h_u_k23 h_u_d0 h_u_d2 h_u_d3
  have hq2_1 := box3_hq2_1 δ_k03 δ_d0 u_k01 u_k02 u_k03 u_k23 u_d0 u_d2 u_d3 h_δ_k03 h_δ_d0 h_u_k01 h_u_k02 h_u_k03 h_u_k23 h_u_d0 h_u_d2 h_u_d3
  have hq2_2 := box3_hq2_2 u_k01 u_k02 u_k03 u_k23 u_d0 u_d2 u_d3 h_u_k01 h_u_k02 h_u_k03 h_u_k23 h_u_d0 h_u_d2 h_u_d3
  have hb2 : (100 : ℝ) * |δ_d0| ≤ 90 * M :=
    abs_row3_bound hrow2 hq2_0 hq2_1 hq2_2 hM_k02 hM_k03 hM_d0 hM_nn (by norm_num)
  obtain ⟨hz_k02, hz_k03, hz_d0⟩ := max3_zero hb0 hb1 hb2
  have heq_k02 : K 0 2 = K 1 2 := eq_of_halfdiff_zero hz_k02
  have heq_k03 : K 0 3 = K 1 3 := eq_of_halfdiff_zero hz_k03
  exact swap01_sym K hs hd heq_k02 heq_k03

end Arxiv260906553H2Proof

theorem OMA.solution : OMA.R_arxiv_2609_06553_R1_H1_R1.H2 := by
  intro K hs hd _ _ _ _ d _ _ _ hreg hbox
  rcases hbox with h1 | h2 | h3
  · refine ⟨Equiv.swap 0 1, by decide, ?_⟩
    exact Arxiv260906553H2Proof.box1_sym K hs hd d hreg
      h1.1 h1.2.1 h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2.1 h1.2.2.2.2.2.1
      h1.2.2.2.2.2.2.1 h1.2.2.2.2.2.2.2.1 h1.2.2.2.2.2.2.2.2.1 h1.2.2.2.2.2.2.2.2.2
  · refine ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by decide, ?_⟩
    exact Arxiv260906553H2Proof.box2_sym K hs hd d hreg
      h2.1 h2.2.1 h2.2.2.1 h2.2.2.2.1 h2.2.2.2.2.1 h2.2.2.2.2.2.1
      (h2.2.2.2.2.2.2 0) (h2.2.2.2.2.2.2 1) (h2.2.2.2.2.2.2 2) (h2.2.2.2.2.2.2 3)
  · refine ⟨Equiv.swap 0 1, by decide, ?_⟩
    exact Arxiv260906553H2Proof.box3_sym K hs hd d hreg
      (h3.1 0 1 (by decide)) (h3.1 0 2 (by decide)) (h3.1 0 3 (by decide))
      (h3.1 1 2 (by decide)) (h3.1 1 3 (by decide)) (h3.1 2 3 (by decide))
      (h3.2 0) (h3.2 1) (h3.2 2) (h3.2 3)
