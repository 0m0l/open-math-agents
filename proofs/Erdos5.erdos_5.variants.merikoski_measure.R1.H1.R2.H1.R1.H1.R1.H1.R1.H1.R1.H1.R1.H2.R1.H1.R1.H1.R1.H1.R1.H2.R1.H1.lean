import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Contour shift of the Perron integral to the line Re s = -1/2 (Davenport Ch. 19).
-- The 4-fold Abel summation bound on closedBall (2 + t*I) 4 and the Landau Borel-Caratheodory
-- factorization lemmas are adapted from the merged proofs in this repository (originally by
-- @bigdegenenergy and @wholien).

namespace OMA.P_merikoski_contour_shift

namespace Abel4

open Complex Finset Filter
open scoped Topology

noncomputable def F (c : ℂ) (y : ℝ) : ℂ := (y : ℂ) ^ c
noncomputable def D1 (c : ℂ) (y : ℝ) : ℂ := F c y - F c (y + 1)
noncomputable def D2 (c : ℂ) (y : ℝ) : ℂ := D1 c y - D1 c (y + 1)
noncomputable def D3 (c : ℂ) (y : ℝ) : ℂ := D2 c y - D2 c (y + 1)
noncomputable def D4 (c : ℂ) (y : ℝ) : ℂ := D3 c y - D3 c (y + 1)

lemma hasDerivAt_F (c : ℂ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun x => F c x) (c * F (c - 1) y) y := by
  have h := (hasDerivAt_id (y : ℂ)).cpow_const (c := c) (ofReal_mem_slitPlane.2 hy)
  simpa [F] using h.comp_ofReal

lemma hasDerivAt_D1 (c : ℂ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun x => D1 c x) (c * D1 (c - 1) y) y := by
  have h1 := hasDerivAt_F c hy
  have h2 := HasDerivAt.comp_add_const y 1 (hasDerivAt_F c (by linarith : 0 < y + 1))
  have e1 : (fun x => D1 c x) = (fun x => F c x) - (fun x => F c (x + 1)) := by
    funext x; simp only [D1, Pi.sub_apply]
  rw [e1, show c * D1 (c - 1) y = c * F (c - 1) y - c * F (c - 1) (y + 1) by
    simp only [D1]; ring]
  exact h1.sub h2

lemma hasDerivAt_D2 (c : ℂ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun x => D2 c x) (c * D2 (c - 1) y) y := by
  have h1 := hasDerivAt_D1 c hy
  have h2 := HasDerivAt.comp_add_const y 1 (hasDerivAt_D1 c (by linarith : 0 < y + 1))
  have e1 : (fun x => D2 c x) = (fun x => D1 c x) - (fun x => D1 c (x + 1)) := by
    funext x; simp only [D2, Pi.sub_apply]
  rw [e1, show c * D2 (c - 1) y = c * D1 (c - 1) y - c * D1 (c - 1) (y + 1) by
    simp only [D2]; ring]
  exact h1.sub h2

lemma hasDerivAt_D3 (c : ℂ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun x => D3 c x) (c * D3 (c - 1) y) y := by
  have h1 := hasDerivAt_D2 c hy
  have h2 := HasDerivAt.comp_add_const y 1 (hasDerivAt_D2 c (by linarith : 0 < y + 1))
  have e1 : (fun x => D3 c x) = (fun x => D2 c x) - (fun x => D2 c (x + 1)) := by
    funext x; simp only [D3, Pi.sub_apply]
  rw [e1, show c * D3 (c - 1) y = c * D2 (c - 1) y - c * D2 (c - 1) (y + 1) by
    simp only [D3]; ring]
  exact h1.sub h2

lemma step {g h : ℝ → ℂ} {k : ℂ} {M r : ℝ} (hM : 0 ≤ M) (hr : r ≤ 0)
    (hd : ∀ y, 0 < y → HasDerivAt g (k * h y) y)
    (hb : ∀ y, 0 < y → ‖h y‖ ≤ M * y ^ r) {y : ℝ} (hy : 0 < y) :
    ‖g y - g (y + 1)‖ ≤ ‖k‖ * M * y ^ r := by
  have hbd : ∀ z ∈ Set.Ico y (y + 1), ‖k * h z‖ ≤ ‖k‖ * M * y ^ r := by
    intro z hz
    have hz0 : 0 < z := lt_of_lt_of_le hy hz.1
    rw [norm_mul, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    calc ‖h z‖ ≤ M * z ^ r := hb z hz0
      _ ≤ M * y ^ r := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hy hz.1 hr) hM
  have key := norm_image_sub_le_of_norm_deriv_le_segment' (f := g) (a := y) (b := y + 1)
    (f' := fun z => k * h z)
    (fun z hz => (hd z (lt_of_lt_of_le hy hz.1)).hasDerivWithinAt) hbd (y + 1)
    ⟨by linarith, le_rfl⟩
  have e : y + 1 - y = 1 := by ring
  rw [e, mul_one, norm_sub_rev] at key
  exact key

lemma norm_F (c : ℂ) {y : ℝ} (hy : 0 < y) : ‖F c y‖ = y ^ c.re := by
  simp only [F]; rw [norm_cpow_eq_rpow_re_of_pos hy]

lemma D4_bound (c : ℂ) (hc : c.re - 4 ≤ 0) {y : ℝ} (hy : 0 < y) :
    ‖D4 c y‖ ≤ ‖c‖ * (‖c - 1‖ * (‖c - 2‖ * (‖c - 3‖ * 1))) * y ^ (c.re - 4) := by
  have b1 : ∀ y : ℝ, 0 < y → ‖D1 (c - 3) y‖ ≤ ‖c - 3‖ * 1 * y ^ (c.re - 4) := by
    intro y hy
    refine step (g := fun x => F (c - 3) x) (h := fun x => F (c - 4) x) (k := c - 3)
      zero_le_one hc ?_ ?_ hy
    · intro z hz
      have h := hasDerivAt_F (c - 3) hz
      rwa [show c - 3 - 1 = c - 4 by ring] at h
    · intro z hz
      rw [norm_F _ hz, one_mul]
      apply le_of_eq; congr 1
  have b2 : ∀ y : ℝ, 0 < y → ‖D2 (c - 2) y‖ ≤ ‖c - 2‖ * (‖c - 3‖ * 1) * y ^ (c.re - 4) := by
    intro y hy
    refine step (g := fun x => D1 (c - 2) x) (h := fun x => D1 (c - 3) x) (k := c - 2)
      (by positivity) hc ?_ b1 hy
    intro z hz
    have h := hasDerivAt_D1 (c - 2) hz
    rwa [show c - 2 - 1 = c - 3 by ring] at h
  have b3 : ∀ y : ℝ, 0 < y → ‖D3 (c - 1) y‖ ≤ ‖c - 1‖ * (‖c - 2‖ * (‖c - 3‖ * 1)) * y ^ (c.re - 4) := by
    intro y hy
    refine step (g := fun x => D2 (c - 1) x) (h := fun x => D2 (c - 2) x) (k := c - 1)
      (by positivity) hc ?_ b2 hy
    intro z hz
    have h := hasDerivAt_D2 (c - 1) hz
    rwa [show c - 1 - 1 = c - 2 by ring] at h
  exact step (g := fun x => D3 c x) (h := fun x => D3 (c - 1) x) (k := c)
    (by positivity) hc (fun z hz => hasDerivAt_D3 c hz) b3 hy

noncomputable def K0 (s : ℂ) (n : ℕ) : ℂ := F (-s) ((n : ℝ) + 1)
def Δ (K : ℕ → ℂ) (n : ℕ) : ℂ := K n - K (n + 1)

lemma K4_eq (s : ℂ) (n : ℕ) : Δ (Δ (Δ (Δ (K0 s)))) n = D4 (-s) ((n : ℝ) + 1) := by
  simp only [Δ, K0, D4, D3, D2, D1]; push_cast; ring_nf

lemma norm_K0 (s : ℂ) (n : ℕ) : ‖K0 s n‖ = ((n : ℝ) + 1) ^ (-s.re) := by
  rw [K0, norm_F _ (by positivity)]; simp

lemma sumK0 {s : ℂ} (hs : 1 < s.re) : Summable (fun n => ‖K0 s n‖) := by
  have h : Summable (fun n : ℕ => ((n : ℝ)) ^ (-s.re)) := Real.summable_nat_rpow.mpr (by linarith)
  have h2 := (summable_nat_add_iff 1).mpr h
  refine h2.congr (fun n => ?_)
  rw [norm_K0]; push_cast; ring_nf

lemma sumΔ {K : ℕ → ℂ} (h : Summable fun n => ‖K n‖) : Summable fun n => ‖Δ K n‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => norm_sub_le _ _)
    (h.add ((summable_nat_add_iff 1).mpr h))

lemma sumMul {B K : ℕ → ℂ} {M : ℝ} (hB : ∀ n, ‖B n‖ ≤ M) (h : Summable fun n => ‖K n‖) :
    Summable fun n => B n * K n :=
  Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hB n) (norm_nonneg _))
    (h.mul_left M))

def psum (b : ℕ → ℂ) (n : ℕ) : ℂ := ∑ i ∈ range (n + 1), b i

lemma abel (b K : ℕ → ℂ) {M : ℝ} (hB : ∀ n, ‖psum b n‖ ≤ M) (hK : Summable fun n => ‖K n‖) :
    ∑' n, b n * K n = ∑' n, psum b n * Δ K n := by
  have hK1 : Summable fun n => ‖K (n + 1)‖ := (summable_nat_add_iff 1).mpr hK
  have hBK : Summable fun n => psum b n * K n := sumMul hB hK
  have hBK' : Summable fun n => psum b n * K (n + 1) := sumMul hB hK1
  let C : ℕ → ℂ := fun n => (∑ i ∈ range n, b i) * K n
  have hC : Summable C := (summable_nat_add_iff 1).mp hBK'
  have e1 : ∀ n, b n * K n = psum b n * K n - C n := by
    intro n; simp only [psum, C, Finset.sum_range_succ]; ring
  calc ∑' n, b n * K n = ∑' n, (psum b n * K n - C n) := tsum_congr e1
    _ = ∑' n, psum b n * K n - ∑' n, C n := hBK.tsum_sub hC
    _ = ∑' n, psum b n * K n - ∑' n, psum b n * K (n + 1) := by
        rw [hC.tsum_eq_zero_add]; simp [C, psum]
    _ = ∑' n, psum b n * Δ K n := by
        rw [← hBK.tsum_sub hBK']; congr 1; ext n; simp only [Δ]; ring

lemma telescope {K : ℕ → ℂ} (hK : Summable fun n => ‖K n‖) : ∑' n, Δ K n = K 0 := by
  have h0 : Summable K := hK.of_norm
  have h1 : Summable fun n => K (n + 1) := (summable_nat_add_iff 1).mpr h0
  simp only [Δ]; rw [h0.tsum_sub h1, h0.tsum_eq_zero_add]; ring

section Periodic
variable {q : ℕ}

lemma window {b : ℕ → ℂ} (hper : ∀ n, b (n + q) = b n) (m : ℕ) :
    ∑ i ∈ range q, b (m + i) = ∑ i ∈ range q, b i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← ih]
    have h1 := Finset.sum_range_succ (fun i => b (m + i)) q
    have h2 := Finset.sum_range_succ' (fun i => b (m + i)) q
    rw [hper m] at h1
    simp only [add_zero] at h2
    have e : ∑ i ∈ range q, b (m + 1 + i) = ∑ i ∈ range q, b (m + (i + 1)) := by
      apply sum_congr rfl; intro i _; congr 1; omega
    rw [e]
    exact (add_right_cancel (h1.symm.trans h2)).symm

lemma per_mul {f : ℕ → ℂ} (hf : ∀ n, f (n + q) = f n) (r k : ℕ) : f (r + q * k) = f r := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, ← add_assoc, hf, ih]

lemma psum_per {b : ℕ → ℂ} (hper : ∀ n, b (n + q) = b n) (hsum : ∑ i ∈ range q, b i = 0)
    (n : ℕ) : psum b (n + q) = psum b n := by
  simp only [psum]
  rw [show n + q + 1 = (n + 1) + q by ring, Finset.sum_range_add, window hper, hsum, add_zero]

lemma psum_bound (hq : 0 < q) {b : ℕ → ℂ} {M : ℝ} (hM : 0 ≤ M) (hper : ∀ n, b (n + q) = b n)
    (hsum : ∑ i ∈ range q, b i = 0) (hb : ∀ n, ‖b n‖ ≤ M) (n : ℕ) :
    ‖psum b n‖ ≤ q * M := by
  have e : psum b n = psum b (n % q) := by
    conv_lhs => rw [← Nat.mod_add_div n q]
    exact per_mul (psum_per hper hsum) _ _
  rw [e]
  have hr : n % q + 1 ≤ q := Nat.mod_lt n hq
  calc ‖psum b (n % q)‖ ≤ ∑ i ∈ range (n % q + 1), ‖b i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ range (n % q + 1), M := sum_le_sum fun i _ => hb i
    _ = ((n % q + 1 : ℕ) : ℝ) * M := by simp
    _ ≤ q * M := mul_le_mul_of_nonneg_right (by exact_mod_cast hr) hM

noncomputable def mean (q : ℕ) (A : ℕ → ℂ) : ℂ := (∑ i ∈ range q, A i) / q

lemma mean_bound (hq : 0 < q) {A : ℕ → ℂ} {M : ℝ} (hA : ∀ n, ‖A n‖ ≤ M) : ‖mean q A‖ ≤ M := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [mean, norm_div, Complex.norm_natCast, div_le_iff₀ hq']
  calc ‖∑ i ∈ range q, A i‖ ≤ ∑ i ∈ range q, ‖A i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ range q, M := sum_le_sum fun i _ => hA i
    _ = M * q := by simp [mul_comm]

noncomputable def ctr (q : ℕ) (b : ℕ → ℂ) (n : ℕ) : ℂ := psum b n - mean q (psum b)

lemma ctr_props (hq : 0 < q) {b : ℕ → ℂ} {M : ℝ} (hM : 0 ≤ M) (hper : ∀ n, b (n + q) = b n)
    (hsum : ∑ i ∈ range q, b i = 0) (hb : ∀ n, ‖b n‖ ≤ M) :
    (∀ n, ctr q b (n + q) = ctr q b n) ∧ (∑ i ∈ range q, ctr q b i = 0) ∧
      (∀ n, ‖ctr q b n‖ ≤ 2 * (q * M)) := by
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  refine ⟨fun n => by simp only [ctr]; rw [psum_per hper hsum], ?_, fun n => ?_⟩
  · simp only [ctr, mean]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp; ring
  · have h1 := psum_bound hq hM hper hsum hb n
    have h2 := mean_bound hq (psum_bound hq hM hper hsum hb)
    calc ‖ctr q b n‖ ≤ ‖psum b n‖ + ‖mean q (psum b)‖ := norm_sub_le _ _
      _ ≤ 2 * (q * M) := by linarith

end Periodic

lemma K4_le (z : ℂ) (n : ℕ) {R e : ℝ} (hR : ‖z‖ ≤ R) (he : -z.re - 4 ≤ e) (hz : -4 ≤ z.re) :
    ‖Δ (Δ (Δ (Δ (K0 z)))) n‖ ≤ R * ((R + 1) * ((R + 2) * ((R + 3) * 1))) * ((n : ℝ) + 1) ^ e := by
  rw [K4_eq]
  refine (D4_bound (-z) (by simp; linarith) (by positivity)).trans ?_
  have n1 : ‖-z‖ ≤ R := by rw [norm_neg]; exact hR
  have n2 : ‖-z - 1‖ ≤ R + 1 := (norm_sub_le _ _).trans (by simp; linarith)
  have n3 : ‖-z - 2‖ ≤ R + 2 := (norm_sub_le _ _).trans (by simp; linarith)
  have n4 : ‖-z - 3‖ ≤ R + 3 := (norm_sub_le _ _).trans (by simp; linarith)
  have hy : 1 ≤ (n : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  have hp : ((n : ℝ) + 1) ^ ((-z).re - 4) ≤ ((n : ℝ) + 1) ^ e :=
    Real.rpow_le_rpow_of_exponent_le hy (by simp; linarith)
  have hR0 : 0 ≤ R := le_trans (norm_nonneg _) hR
  apply mul_le_mul _ hp (by positivity) (by positivity)
  exact mul_le_mul n1
    (mul_le_mul n2
      (mul_le_mul n3 (mul_le_mul_of_nonneg_right n4 zero_le_one) (by positivity) (by linarith))
      (by positivity) (by linarith))
    (by positivity) hR0

lemma dK0 (n : ℕ) : Differentiable ℂ (fun s => K0 s n) := by
  have hne : ((((n : ℝ) + 1 : ℝ)) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]; positivity
  show Differentiable ℂ (fun s : ℂ => ((((n : ℝ) + 1 : ℝ)) : ℂ) ^ (-s))
  exact Differentiable.const_cpow differentiable_neg (Or.inl hne)

lemma dΔ (K : ℂ → ℕ → ℂ) (h : ∀ n, Differentiable ℂ (fun s => K s n)) (n : ℕ) :
    Differentiable ℂ (fun s => Δ (K s) n) := (h n).sub (h (n + 1))

lemma char_sum {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (hχ : χ ≠ 1) :
    ∑ k ∈ range d, χ (k : ZMod d) = 0 := by
  rw [← Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ k : ZMod d, χ k := by
      let e : Fin d ≃ ZMod d := Equiv.ofBijective (fun i ↦ (i.val : ZMod d)) ⟨
        fun i j hij ↦ Fin.ext (by
          simpa only [ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt j.isLt]
            using congrArg ZMod.val hij),
        fun k ↦ ⟨⟨k.val, k.val_lt⟩, ZMod.natCast_zmod_val k⟩⟩
      exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
    _ = 0 := χ.sum_eq_zero_of_ne_one hχ

theorem main_bound :
    ∃ A : ℝ, 0 < A ∧ ∀ (d : ℕ) [NeZero d], 2 < d →
      ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
        ∀ (t : ℝ) (w : ℂ), w ∈ Metric.closedBall ((2 : ℂ) + (t : ℂ) * Complex.I) 4 →
          ‖χ.LFunction w‖ ≤ A * ((d : ℝ) * (|t| + 2)) ^ A := by
  have hZs : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-2 : ℝ)) := by
    have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1))
    refine h.congr (fun n => ?_); push_cast; ring_nf
  set Z : ℝ := ∑' n : ℕ, ((n : ℝ) + 1) ^ (-2 : ℝ) with hZdef
  have hZ0 : 0 ≤ Z := tsum_nonneg (fun n => by positivity)
  set A : ℝ := 83 + 5000 * Z with hAdef
  have hA4 : (4 : ℝ) ≤ A := by linarith
  refine ⟨A, by positivity, ?_⟩
  intro d _ hd χ hχ t w hw
  have hdpos : 0 < d := by omega
  have hu1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  set u : ℝ := (d : ℝ) with hu
  let b1 : ℕ → ℂ := fun n => χ ((n + 1 : ℕ) : ZMod d)
  have hb1per : ∀ n, b1 (n + d) = b1 n := by
    intro n; simp only [b1]; congr 1; push_cast; simp
  have hb1sum : ∑ i ∈ range d, b1 i = 0 := by
    have hf : ∀ n, (fun i : ℕ => χ (i : ZMod d)) (n + d) = (fun i : ℕ => χ (i : ZMod d)) n := by
      intro n; simp
    have hw1 := window (b := fun i : ℕ => χ (i : ZMod d)) hf 1
    calc ∑ i ∈ range d, b1 i = ∑ i ∈ range d, (fun i : ℕ => χ (i : ZMod d)) (1 + i) :=
          sum_congr rfl (fun i _ => by simp only [b1]; rw [add_comm])
      _ = 0 := by rw [hw1]; exact char_sum χ hχ
  have hb1 : ∀ n, ‖b1 n‖ ≤ 1 := fun n => χ.norm_le_one _
  obtain ⟨hb2per, hb2sum, hb2⟩ := ctr_props hdpos zero_le_one hb1per hb1sum hb1
  set b2 := ctr d b1 with hb2def
  obtain ⟨hb3per, hb3sum, hb3⟩ := ctr_props hdpos (by positivity) hb2per hb2sum hb2
  set b3 := ctr d b2 with hb3def
  obtain ⟨hb4per, hb4sum, hb4⟩ := ctr_props hdpos (by positivity) hb3per hb3sum hb3
  set b4 := ctr d b3 with hb4def
  have hA1 := psum_bound hdpos zero_le_one hb1per hb1sum hb1
  have hA2 := psum_bound hdpos (by positivity) hb2per hb2sum hb2
  have hA3 := psum_bound hdpos (by positivity) hb3per hb3sum hb3
  have hA4' := psum_bound hdpos (by positivity) hb4per hb4sum hb4
  set c1 := mean d (psum b1) with hc1
  set c2 := mean d (psum b2) with hc2
  set c3 := mean d (psum b3) with hc3
  have hc1b : ‖c1‖ ≤ u * 1 := mean_bound hdpos hA1
  have hc2b : ‖c2‖ ≤ u * (2 * (u * 1)) := mean_bound hdpos hA2
  have hc3b : ‖c3‖ ≤ u * (2 * (u * (2 * (u * 1)))) := mean_bound hdpos hA3
  set M4 : ℝ := u * (2 * (u * (2 * (u * (2 * (u * 1)))))) with hM4
  have hM40 : 0 ≤ M4 := by positivity
  let E : ℂ → ℂ := fun s =>
    c1 * K0 s 0 + c2 * Δ (K0 s) 0 + c3 * Δ (Δ (K0 s)) 0 +
      ∑' n, psum b4 n * Δ (Δ (Δ (Δ (K0 s)))) n
  have hrep : ∀ s : ℂ, 1 < s.re → χ.LFunction s = E s := by
    intro s hs
    have hK0 := sumK0 hs
    have hK1 := sumΔ hK0
    have hK2 := sumΔ hK1
    have hK3 := sumΔ hK2
    have e1 : χ.LFunction s = ∑' n, b1 n * K0 s n := by
      rw [DirichletCharacter.LFunction_eq_LSeries χ hs, LSeries,
        (DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs).tsum_eq_zero_add,
        LSeries.term_zero, zero_add]
      congr 1; ext n
      rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n)]
      simp only [b1, K0, F, div_eq_mul_inv, ← Complex.cpow_neg]
      push_cast; ring_nf
    have e2 : ∀ n, psum b1 n = b2 n + c1 := by intro n; simp only [hb2def, ctr]; ring
    have e3 : ∀ n, psum b2 n = b3 n + c2 := by intro n; simp only [hb3def, ctr]; ring
    have e4 : ∀ n, psum b3 n = b4 n + c3 := by intro n; simp only [hb4def, ctr]; ring
    rw [e1, abel b1 (K0 s) hA1 hK0]
    simp only [e2, add_mul]
    rw [(sumMul hb2 hK1).tsum_add (hK1.of_norm.mul_left c1), tsum_mul_left, telescope hK0,
      abel b2 (Δ (K0 s)) hA2 hK1]
    simp only [e3, add_mul]
    rw [(sumMul hb3 hK2).tsum_add (hK2.of_norm.mul_left c2), tsum_mul_left, telescope hK1,
      abel b3 (Δ (Δ (K0 s))) hA3 hK2]
    simp only [e4, add_mul]
    rw [(sumMul hb4 hK3).tsum_add (hK3.of_norm.mul_left c3), tsum_mul_left, telescope hK2,
      abel b4 (Δ (Δ (Δ (K0 s)))) hA4' hK3]
    simp only [E]; ring
  have d4 := dΔ _ (dΔ _ (dΔ _ (dΔ _ dK0)))
  have hE : DifferentiableOn ℂ E {z : ℂ | -3 < z.re} := by
    intro s hs
    have hs' : -3 < s.re := hs
    set δ : ℝ := (s.re + 3) / 2 with hδ
    set R : ℝ := ‖s‖ + 1 with hR
    let U : Set ℂ := {z : ℂ | -3 + δ < z.re} ∩ {z : ℂ | ‖z‖ < R}
    have hUo : IsOpen U := (isOpen_lt continuous_const continuous_re).inter
      (isOpen_lt continuous_norm continuous_const)
    have hsU : s ∈ U := ⟨show -3 + δ < s.re by rw [hδ]; linarith, show ‖s‖ < R by rw [hR]; linarith⟩
    have hu_sum : Summable (fun n : ℕ =>
        M4 * (R * ((R + 1) * ((R + 2) * ((R + 3) * 1)))) * ((n : ℝ) + 1) ^ (-(1 + δ))) := by
      have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith : -(1 + δ) < -1))
      refine (h.mul_left (M4 * (R * ((R + 1) * ((R + 2) * ((R + 3) * 1)))))).congr (fun n => ?_)
      push_cast; ring_nf
    have hT : DifferentiableOn ℂ (fun z => ∑' n, psum b4 n * Δ (Δ (Δ (Δ (K0 z)))) n) U := by
      refine differentiableOn_tsum_of_summable_norm hu_sum
        (fun n => ((differentiable_const _).mul (d4 n)).differentiableOn) hUo ?_
      intro n z hz
      obtain ⟨hz1, hz2⟩ := hz
      have hz1' : -3 + δ < z.re := hz1
      have hz2' : ‖z‖ < R := hz2
      rw [norm_mul]
      refine (mul_le_mul (hA4' n) (K4_le z n (e := -(1 + δ)) hz2'.le (by linarith) (by linarith))
        (norm_nonneg _) hM40).trans (le_of_eq (by ring))
    have h1 : DifferentiableAt ℂ (fun z => c1 * K0 z 0 + c2 * Δ (K0 z) 0 + c3 * Δ (Δ (K0 z)) 0) s :=
      ((((dK0 0).const_mul c1).add ((dΔ _ dK0 0).const_mul c2)).add
        ((dΔ _ (dΔ _ dK0) 0).const_mul c3)) s
    exact (h1.add (hT.differentiableAt (hUo.mem_nhds hsU))).differentiableWithinAt
  have ho : IsOpen {z : ℂ | -3 < z.re} := isOpen_lt continuous_const continuous_re
  have hcv : Convex ℝ {z : ℂ | -3 < z.re} :=
    (convex_Ioi (-3 : ℝ)).linear_preimage reCLM.toLinearMap
  have hEq : Set.EqOn χ.LFunction E {z : ℂ | -3 < z.re} := by
    refine (DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd ho
      |>.eqOn_of_preconnected_of_eventuallyEq (hE.analyticOnNhd ho) hcv.isPreconnected
        (z₀ := 2) (by norm_num) ?_
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show 1 < (2 : ℂ).re by norm_num)] with z hz
    exact hrep z hz
  rw [Metric.mem_closedBall, Complex.dist_eq] at hw
  set s0 : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I with hs0
  have hre : -2 ≤ w.re := by
    have h := Complex.abs_re_le_norm (w - s0)
    have e : (w - s0).re = w.re - 2 := by simp [hs0]
    rw [e] at h
    have := (abs_le.mp (h.trans hw)).1
    linarith
  have hs0n : ‖s0‖ ≤ 2 + |t| := by
    refine (norm_add_le _ _).trans ?_
    simp [Complex.norm_real]
  have hwn : ‖w‖ ≤ |t| + 6 := by
    have h2 : ‖w‖ ≤ ‖s0‖ + ‖w - s0‖ := by
      calc ‖w‖ = ‖s0 + (w - s0)‖ := by ring_nf
        _ ≤ ‖s0‖ + ‖w - s0‖ := norm_add_le _ _
    linarith
  rw [hEq (show -3 < w.re by linarith)]
  simp only [E]
  set R : ℝ := |t| + 6 with hR
  have hR0 : 0 ≤ R := by positivity
  have hK00 : ‖K0 w 0‖ = 1 := by rw [norm_K0]; simp
  have hK01 : ‖K0 w 1‖ ≤ 4 := by
    rw [norm_K0]
    have : (((1 : ℕ) : ℝ) + 1) ^ (-w.re) ≤ (((1 : ℕ) : ℝ) + 1) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    norm_num at this ⊢
    linarith
  have hK02 : ‖K0 w 2‖ ≤ 9 := by
    rw [norm_K0]
    have : (((2 : ℕ) : ℝ) + 1) ^ (-w.re) ≤ (((2 : ℕ) : ℝ) + 1) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    norm_num at this ⊢
    linarith
  have hK10 : ‖Δ (K0 w) 0‖ ≤ 5 := by
    refine (norm_sub_le _ _).trans ?_
    rw [hK00]; linarith
  have hK20 : ‖Δ (Δ (K0 w)) 0‖ ≤ 18 := by
    have hΔ1 : ‖Δ (K0 w) 1‖ ≤ 13 := by
      refine (norm_sub_le _ _).trans ?_
      linarith
    refine (norm_sub_le _ _).trans ?_
    linarith
  have hT : ‖∑' n, psum b4 n * Δ (Δ (Δ (Δ (K0 w)))) n‖ ≤
      M4 * (R * ((R + 1) * ((R + 2) * ((R + 3) * 1)))) * Z := by
    refine tsum_of_norm_bounded
      (hZs.hasSum.mul_left (M4 * (R * ((R + 1) * ((R + 2) * ((R + 3) * 1)))))) ?_
    intro n
    rw [norm_mul]
    exact (mul_le_mul (hA4' n) (K4_le w n (e := -2) hwn (by linarith) (by linarith))
      (norm_nonneg _) hM40).trans (le_of_eq (by ring))
  set X : ℝ := |t| + 2 with hX
  have hX2 : 2 ≤ X := by have := abs_nonneg t; linarith
  have hP : R * ((R + 1) * ((R + 2) * ((R + 3) * 1))) ≤ 625 * X ^ 4 := by
    calc R * ((R + 1) * ((R + 2) * ((R + 3) * 1)))
        ≤ (5 * X) * ((5 * X) * ((5 * X) * ((5 * X) * 1))) := by gcongr <;> linarith
      _ = 625 * X ^ 4 := by ring
  have hmain :
      ‖c1 * K0 w 0 + c2 * Δ (K0 w) 0 + c3 * Δ (Δ (K0 w)) 0 +
          ∑' n, psum b4 n * Δ (Δ (Δ (Δ (K0 w)))) n‖ ≤
        u * 1 * 1 + u * (2 * (u * 1)) * 5 + u * (2 * (u * (2 * (u * 1)))) * 18 +
          M4 * (625 * X ^ 4) * Z := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, hK00]; exact mul_le_mul_of_nonneg_right hc1b zero_le_one
        · rw [norm_mul]; exact mul_le_mul hc2b hK10 (norm_nonneg _) (by positivity)
      · rw [norm_mul]; exact mul_le_mul hc3b hK20 (norm_nonneg _) (by positivity)
    · refine hT.trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP hM40) hZ0
  have hX1 : 1 ≤ X := by linarith
  have hpow4 :
      ‖c1 * K0 w 0 + c2 * Δ (K0 w) 0 + c3 * Δ (Δ (K0 w)) 0 +
          ∑' n, psum b4 n * Δ (Δ (Δ (Δ (K0 w)))) n‖ ≤
        A * (u * X) ^ (4 : ℕ) := by
    refine hmain.trans ?_
    have hv1 : u ≤ u ^ 4 * X ^ 4 :=
      (le_self_pow₀ hu1 (by norm_num)).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hX1))
    have hv2 : u ^ 2 ≤ u ^ 4 * X ^ 4 :=
      (pow_le_pow_right₀ hu1 (by norm_num)).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hX1))
    have hv3 : u ^ 3 ≤ u ^ 4 * X ^ 4 :=
      (pow_le_pow_right₀ hu1 (by norm_num)).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hX1))
    rw [hM4, hAdef, mul_pow]
    nlinarith [mul_nonneg hZ0 (by positivity : (0 : ℝ) ≤ u ^ 4 * X ^ 4)]
  refine hpow4.trans ?_
  have huX1 : 1 ≤ u * X := by nlinarith
  have hrpow : (u * X) ^ (4 : ℕ) ≤ (u * X) ^ A := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le huX1 (by norm_num; exact hA4)
  exact mul_le_mul_of_nonneg_left hrpow (by positivity)

end Abel4

namespace ContourCore

open Complex Metric Filter Real Finset Function
open scoped Topology BigOperators

/-! ### Part 1: Elementary 1D pigeonhole -/

lemma pigeonhole_Ioo (a b : ℝ) (hab : a < b) (S : Finset ℝ) :
    ∃ x : ℝ, a < x ∧ x < b ∧ ∀ s ∈ S, (b - a) / (2 * ((S.card : ℝ) + 1)) ≤ |x - s| := by
  set n : ℕ := S.card + 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  set h : ℝ := (b - a) / (n : ℝ)
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hab) hn_pos
  let bin : ℝ → ℕ := fun s => ⌊(s - a) / h⌋₊
  have hcard : (S.image bin).card < (Finset.range n).card := by
    calc (S.image bin).card ≤ S.card := Finset.card_image_le
      _ < n := Nat.lt_succ_self S.card
      _ = (Finset.range n).card := (Finset.card_range n).symm
  obtain ⟨k, hk_mem, hk_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have hk_lt : k < n := Finset.mem_range.mp hk_mem
  refine ⟨a + ((k : ℝ) + 1 / 2) * h, ?_, ?_, ?_⟩
  · have : (0 : ℝ) < ((k : ℝ) + 1 / 2) * h := by positivity
    linarith
  · have hk1 : ((k : ℝ) + 1 / 2) < (n : ℝ) := by
      have : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hk_lt
      linarith
    have hnh : (n : ℝ) * h = b - a := mul_div_cancel₀ (b - a) hn_pos.ne'
    nlinarith
  · intro s hs
    have hdist_eq : (b - a) / (2 * ((S.card : ℝ) + 1)) = h / 2 := by
      dsimp only [h, n]; push_cast; field_simp
    rw [hdist_eq]
    by_contra hlt
    push Not at hlt
    have h1 : a + (k : ℝ) * h < s := by
      have := (abs_lt.mp hlt).2
      linarith
    have h2 : s < a + ((k : ℝ) + 1) * h := by
      have := (abs_lt.mp hlt).1
      linarith
    have hdiv1 : (k : ℝ) ≤ (s - a) / h := by
      rw [le_div_iff₀ hh_pos]; linarith
    have hdiv2 : (s - a) / h < (k : ℝ) + 1 := by
      rw [div_lt_iff₀ hh_pos]; linarith
    have hfl : bin s = k := by
      dsimp only [bin]
      rw [Nat.floor_eq_iff (le_trans (Nat.cast_nonneg k) hdiv1)]
      exact ⟨hdiv1, hdiv2⟩
    exact hk_not (Finset.mem_image.mpr ⟨s, hs, hfl⟩)

/-! ### Part 2: Rectangle contour integrals for 1/(s-w) and 1/s^2 -/

private lemma integral_x_div_sq_add_sq (a b u d : ℝ) (hd : d ≠ 0) :
    ∫ x in a..b, (x - u) / ((x - u) ^ 2 + d ^ 2) =
      (1 / 2) * Real.log (((b - u) ^ 2 + d ^ 2) / ((a - u) ^ 2 + d ^ 2)) := by
  have hd2 : 0 < d ^ 2 := sq_pos_of_ne_zero hd
  have hpos : ∀ x : ℝ, 0 < (x - u) ^ 2 + d ^ 2 := fun x => by positivity
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * Real.log ((x - u) ^ 2 + d ^ 2))
        ((x - u) / ((x - u) ^ 2 + d ^ 2)) x := by
    intro x _
    have h1 : HasDerivAt (fun x : ℝ => (x - u) ^ 2 + d ^ 2) (2 * (x - u)) x := by
      have := ((hasDerivAt_id x).sub_const u).pow 2
      simpa using this.add_const (d ^ 2)
    have h2 := (h1.log (hpos x).ne').const_mul (1 / 2 : ℝ)
    refine h2.congr_deriv ?_
    have hp := (hpos x).ne'
    field_simp [hp]
  have hcont : ContinuousOn (fun x : ℝ => (x - u) / ((x - u) ^ 2 + d ^ 2)) (Set.uIcc a b) := by
    intro x _
    exact ((continuousAt_id.sub continuousAt_const).div
      (((continuousAt_id.sub continuousAt_const).pow 2).add continuousAt_const)
      (hpos x).ne').continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
  rw [← mul_sub, ← Real.log_div (hpos b).ne' (hpos a).ne']

private lemma integral_c_div_sq_add_sq (a b u d : ℝ) (hd : 0 < d) :
    ∫ x in a..b, d / ((x - u) ^ 2 + d ^ 2) =
      Real.arctan ((b - u) / d) - Real.arctan ((a - u) / d) := by
  have hpos : ∀ x : ℝ, 0 < (x - u) ^ 2 + d ^ 2 := fun x => by positivity
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ => Real.arctan ((x - u) / d))
        (d / ((x - u) ^ 2 + d ^ 2)) x := by
    intro x _
    have h1 : HasDerivAt (fun x : ℝ => (x - u) / d) (1 / d) x := by
      simpa using ((hasDerivAt_id x).sub_const u).div_const d
    have h2 := (Real.hasDerivAt_arctan ((x - u) / d)).comp x h1
    refine h2.congr_deriv ?_
    have hdne : d ≠ 0 := hd.ne'
    have hne1 : 1 + ((x - u) / d) ^ 2 ≠ 0 := by positivity
    have hne2 : (x - u) ^ 2 + d ^ 2 ≠ 0 := (hpos x).ne'
    field_simp [hdne, hne1, hne2]
    ring
  have hcont : ContinuousOn (fun x : ℝ => d / ((x - u) ^ 2 + d ^ 2)) (Set.uIcc a b) := by
    intro x _
    exact (continuousAt_const.div
      (((continuousAt_id.sub continuousAt_const).pow 2).add continuousAt_const)
      (hpos x).ne').continuousWithinAt
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)

private lemma arctan_add_arctan_inv {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    Real.arctan (p / q) + Real.arctan (q / p) = Real.pi / 2 := by
  have h := Real.arctan_inv_of_pos (div_pos hp hq)
  rw [inv_div] at h
  linarith

lemma rect_integral_inv_sub (a b c d : ℝ) (w : ℂ)
    (ha : a < w.re) (hb : w.re < b) (hc : c < w.im) (hd : w.im < d) :
    (((∫ x in a..b, ((x : ℂ) + (c : ℂ) * I - w)⁻¹) -
      (∫ x in a..b, ((x : ℂ) + (d : ℂ) * I - w)⁻¹)) +
      I * (∫ y in c..d, ((b : ℂ) + (y : ℂ) * I - w)⁻¹)) -
      I * (∫ y in c..d, ((a : ℂ) + (y : ℂ) * I - w)⁻¹) = 2 * (Real.pi : ℂ) * I := by
  set u := w.re
  set v := w.im
  have hbu : 0 < b - u := sub_pos.mpr hb
  have hua : 0 < u - a := sub_pos.mpr ha
  have hdv : 0 < d - v := sub_pos.mpr hd
  have hvc : 0 < v - c := sub_pos.mpr hc
  have hinv_eq : ∀ x y : ℝ, ((x : ℂ) + (y : ℂ) * I - w)⁻¹ =
      (((x - u) / ((x - u) ^ 2 + (y - v) ^ 2) : ℝ) : ℂ) +
      ((-(y - v) / ((x - u) ^ 2 + (y - v) ^ 2) : ℝ) : ℂ) * I := by
    intro x y
    have hre : ((x : ℂ) + (y : ℂ) * I - w).re = x - u := by simp [u]
    have him : ((x : ℂ) + (y : ℂ) * I - w).im = y - v := by simp [v]
    apply Complex.ext
    · rw [Complex.inv_re, Complex.normSq_apply, hre, him]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, sq]
    · rw [Complex.inv_im, Complex.normSq_apply, hre, him]
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero, sq]
  have hint_horiz : ∀ y : ℝ, y ≠ v →
      ∫ x in a..b, ((x : ℂ) + (y : ℂ) * I - w)⁻¹ =
        ((∫ x in a..b, (x - u) / ((x - u) ^ 2 + (y - v) ^ 2) : ℝ) : ℂ) +
        ((∫ x in a..b, -(y - v) / ((x - u) ^ 2 + (y - v) ^ 2) : ℝ) : ℂ) * I := by
    intro y hy
    have hy0 : y - v ≠ 0 := sub_ne_zero.mpr hy
    have hpos : ∀ x : ℝ, 0 < (x - u) ^ 2 + (y - v) ^ 2 := fun x => by
      have : 0 < (y - v) ^ 2 := sq_pos_of_ne_zero hy0
      positivity
    have h1 : IntervalIntegrable (fun x : ℝ => (((x - u) / ((x - u) ^ 2 + (y - v) ^ 2) : ℝ) : ℂ))
        MeasureTheory.volume a b := by
      refine ContinuousOn.intervalIntegrable fun x _ => ?_
      exact Complex.continuous_ofReal.continuousAt.comp
        ((continuousAt_id.sub continuousAt_const).div
          (((continuousAt_id.sub continuousAt_const).pow 2).add continuousAt_const)
          (hpos x).ne') |>.continuousWithinAt
    have h2 : IntervalIntegrable (fun x : ℝ => ((-(y - v) / ((x - u) ^ 2 + (y - v) ^ 2) : ℝ) : ℂ) * I)
        MeasureTheory.volume a b := by
      refine ContinuousOn.intervalIntegrable fun x _ => ?_
      exact ((Complex.continuous_ofReal.continuousAt.comp
        (continuousAt_const.div
          (((continuousAt_id.sub continuousAt_const).pow 2).add continuousAt_const)
          (hpos x).ne')).mul continuousAt_const).continuousWithinAt
    simp_rw [hinv_eq]
    rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
  have hint_vert : ∀ x : ℝ, x ≠ u →
      I * (∫ y in c..d, ((x : ℂ) + (y : ℂ) * I - w)⁻¹) =
        ((∫ y in c..d, (y - v) / ((y - v) ^ 2 + (x - u) ^ 2) : ℝ) : ℂ) +
        ((∫ y in c..d, (x - u) / ((y - v) ^ 2 + (x - u) ^ 2) : ℝ) : ℂ) * I := by
    intro x hx
    have hx0 : x - u ≠ 0 := sub_ne_zero.mpr hx
    have hpos : ∀ y : ℝ, 0 < (y - v) ^ 2 + (x - u) ^ 2 := fun y => by
      have : 0 < (x - u) ^ 2 := sq_pos_of_ne_zero hx0
      positivity
    have h1 : IntervalIntegrable (fun y : ℝ => (((x - u) / ((x - u) ^ 2 + (y - v) ^ 2) : ℝ) : ℂ))
        MeasureTheory.volume c d := by
      refine ContinuousOn.intervalIntegrable fun y _ => ?_
      have hp : (x - u) ^ 2 + (y - v) ^ 2 ≠ 0 := by linarith [hpos y]
      exact Complex.continuous_ofReal.continuousAt.comp
        (continuousAt_const.div
          (continuousAt_const.add ((continuousAt_id.sub continuousAt_const).pow 2)) hp)
        |>.continuousWithinAt
    have h2 : IntervalIntegrable (fun y : ℝ => ((-(y - v) / ((x - u) ^ 2 + (y - v) ^ 2) : ℝ) : ℂ) * I)
        MeasureTheory.volume c d := by
      refine ContinuousOn.intervalIntegrable fun y _ => ?_
      have hp : (x - u) ^ 2 + (y - v) ^ 2 ≠ 0 := by linarith [hpos y]
      exact ((Complex.continuous_ofReal.continuousAt.comp
        ((continuousAt_id.sub continuousAt_const).neg.div
          (continuousAt_const.add ((continuousAt_id.sub continuousAt_const).pow 2)) hp)).mul
        continuousAt_const).continuousWithinAt
    simp_rw [hinv_eq]
    rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
    have hswap : ∀ y : ℝ, (x - u) ^ 2 + (y - v) ^ 2 = (y - v) ^ 2 + (x - u) ^ 2 := fun y => add_comm _ _
    simp_rw [hswap]
    have hneg : ∫ y in c..d, -(y - v) / ((y - v) ^ 2 + (x - u) ^ 2) =
        -(∫ y in c..d, (y - v) / ((y - v) ^ 2 + (x - u) ^ 2)) := by
      simp_rw [neg_div]
      exact intervalIntegral.integral_neg
    rw [hneg, mul_add]
    have hI2 : I * (↑(-∫ y in c..d, (y - v) / ((y - v) ^ 2 + (x - u) ^ 2)) * I) =
        ↑(∫ y in c..d, (y - v) / ((y - v) ^ 2 + (x - u) ^ 2)) := by
      push_cast
      calc I * (-(↑(∫ y in c..d, (y - v) / ((y - v) ^ 2 + (x - u) ^ 2))) * I)
          = -(I * I) * ↑(∫ y in c..d, (y - v) / ((y - v) ^ 2 + (x - u) ^ 2)) := by ring
        _ = ↑(∫ y in c..d, (y - v) / ((y - v) ^ 2 + (x - u) ^ 2)) := by simp
    rw [hI2]
    ring
  rw [hint_horiz c hc.ne, hint_horiz d hd.ne', hint_vert b hb.ne', hint_vert a ha.ne]
  have h1 := integral_x_div_sq_add_sq a b u (c - v) (sub_ne_zero.mpr hc.ne)
  have h2 := integral_x_div_sq_add_sq a b u (d - v) (sub_ne_zero.mpr hd.ne')
  have h3 := integral_x_div_sq_add_sq c d v (b - u) (sub_ne_zero.mpr hb.ne')
  have h4 := integral_x_div_sq_add_sq c d v (a - u) (sub_ne_zero.mpr ha.ne)
  have hc_im : ∫ x in a..b, -(c - v) / ((x - u) ^ 2 + (c - v) ^ 2) =
      Real.arctan ((b - u) / (v - c)) + Real.arctan ((u - a) / (v - c)) := by
    have : ∀ x : ℝ, -(c - v) / ((x - u) ^ 2 + (c - v) ^ 2) = (v - c) / ((x - u) ^ 2 + (v - c) ^ 2) := by
      intro x; congr 1 <;> ring
    simp_rw [this]
    rw [integral_c_div_sq_add_sq a b u (v - c) hvc]
    have : (a - u) / (v - c) = -((u - a) / (v - c)) := by ring
    rw [this, Real.arctan_neg]; ring
  have hd_im : ∫ x in a..b, -(d - v) / ((x - u) ^ 2 + (d - v) ^ 2) =
      -(Real.arctan ((b - u) / (d - v)) + Real.arctan ((u - a) / (d - v))) := by
    have : ∀ x : ℝ, -(d - v) / ((x - u) ^ 2 + (d - v) ^ 2) = -((d - v) / ((x - u) ^ 2 + (d - v) ^ 2)) := by
      intro x; ring
    simp_rw [this, intervalIntegral.integral_neg, integral_c_div_sq_add_sq a b u (d - v) hdv]
    have : (a - u) / (d - v) = -((u - a) / (d - v)) := by ring
    rw [this, Real.arctan_neg]; ring
  have hb_im : ∫ y in c..d, (b - u) / ((y - v) ^ 2 + (b - u) ^ 2) =
      Real.arctan ((d - v) / (b - u)) + Real.arctan ((v - c) / (b - u)) := by
    rw [integral_c_div_sq_add_sq c d v (b - u) hbu]
    have : (c - v) / (b - u) = -((v - c) / (b - u)) := by ring
    rw [this, Real.arctan_neg]; ring
  have ha_im : ∫ y in c..d, (a - u) / ((y - v) ^ 2 + (a - u) ^ 2) =
      -(Real.arctan ((d - v) / (u - a)) + Real.arctan ((v - c) / (u - a))) := by
    have : ∀ y : ℝ, (a - u) / ((y - v) ^ 2 + (a - u) ^ 2) = -((u - a) / ((y - v) ^ 2 + (u - a) ^ 2)) := by
      intro y
      have heq : (a - u) ^ 2 = (u - a) ^ 2 := by ring
      rw [heq]; ring
    simp_rw [this, intervalIntegral.integral_neg, integral_c_div_sq_add_sq c d v (u - a) hua]
    have : (c - v) / (u - a) = -((v - c) / (u - a)) := by ring
    rw [this, Real.arctan_neg]; ring
  rw [h1, h2, h3, h4, hc_im, hd_im, hb_im, ha_im]
  have hBR : 0 < (b - u) ^ 2 + (c - v) ^ 2 := by positivity
  have hBL : 0 < (a - u) ^ 2 + (c - v) ^ 2 := by
    have : 0 < (c - v) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hc.ne)
    positivity
  have hTR : 0 < (b - u) ^ 2 + (d - v) ^ 2 := by positivity
  have hTL : 0 < (a - u) ^ 2 + (d - v) ^ 2 := by
    have : 0 < (d - v) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hd.ne')
    positivity
  have hre_zero :
      (1 / 2) * Real.log (((b - u) ^ 2 + (c - v) ^ 2) / ((a - u) ^ 2 + (c - v) ^ 2)) -
      (1 / 2) * Real.log (((b - u) ^ 2 + (d - v) ^ 2) / ((a - u) ^ 2 + (d - v) ^ 2)) +
      (1 / 2) * Real.log (((d - v) ^ 2 + (b - u) ^ 2) / ((c - v) ^ 2 + (b - u) ^ 2)) -
      (1 / 2) * Real.log (((d - v) ^ 2 + (a - u) ^ 2) / ((c - v) ^ 2 + (a - u) ^ 2)) = 0 := by
    rw [Real.log_div hBR.ne' hBL.ne', Real.log_div hTR.ne' hTL.ne',
      Real.log_div (by linarith) (by linarith), Real.log_div (by linarith) (by linarith)]
    have e1 : (d - v) ^ 2 + (b - u) ^ 2 = (b - u) ^ 2 + (d - v) ^ 2 := add_comm _ _
    have e2 : (c - v) ^ 2 + (b - u) ^ 2 = (b - u) ^ 2 + (c - v) ^ 2 := add_comm _ _
    have e3 : (d - v) ^ 2 + (a - u) ^ 2 = (a - u) ^ 2 + (d - v) ^ 2 := add_comm _ _
    have e4 : (c - v) ^ 2 + (a - u) ^ 2 = (a - u) ^ 2 + (c - v) ^ 2 := add_comm _ _
    rw [e1, e2, e3, e4]; ring
  have him_eq :
      (Real.arctan ((b - u) / (v - c)) + Real.arctan ((u - a) / (v - c))) -
      -(Real.arctan ((b - u) / (d - v)) + Real.arctan ((u - a) / (d - v))) +
      (Real.arctan ((d - v) / (b - u)) + Real.arctan ((v - c) / (b - u))) -
      -(Real.arctan ((d - v) / (u - a)) + Real.arctan ((v - c) / (u - a))) = 2 * Real.pi := by
    have p1 := arctan_add_arctan_inv hbu hvc
    have p2 := arctan_add_arctan_inv hua hvc
    have p3 := arctan_add_arctan_inv hbu hdv
    have p4 := arctan_add_arctan_inv hua hdv
    linarith
  apply Complex.ext
  · simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero,
      Complex.re_ofNat, Complex.im_ofNat, Complex.mul_im]
    linarith [hre_zero]
  · simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero,
      Complex.re_ofNat, Complex.im_ofNat, Complex.mul_re, sub_zero]
    exact him_eq

lemma rect_integral_inv_sq (a b c d : ℝ) (ha : a < 0) (hb : 0 < b) (hc : c < 0) (hd : 0 < d) :
    (((∫ x in a..b, (((x : ℂ) + (c : ℂ) * I) ^ 2)⁻¹) -
      (∫ x in a..b, (((x : ℂ) + (d : ℂ) * I) ^ 2)⁻¹)) +
      I * (∫ y in c..d, (((b : ℂ) + (y : ℂ) * I) ^ 2)⁻¹)) -
      I * (∫ y in c..d, (((a : ℂ) + (y : ℂ) * I) ^ 2)⁻¹) = 0 := by
  have hhoriz : ∀ y : ℝ, y ≠ 0 →
      ∫ x in a..b, (((x : ℂ) + (y : ℂ) * I) ^ 2)⁻¹ =
        -((b : ℂ) + (y : ℂ) * I)⁻¹ + ((a : ℂ) + (y : ℂ) * I)⁻¹ := by
    intro y hy
    have hne : ∀ x : ℝ, (x : ℂ) + (y : ℂ) * I ≠ 0 := fun x h =>
      hy (by have := congrArg Complex.im h; simpa using this)
    have hder : ∀ x ∈ Set.uIcc a b,
        HasDerivAt (fun x : ℝ => -((x : ℂ) + (y : ℂ) * I)⁻¹) ((((x : ℂ) + (y : ℂ) * I) ^ 2)⁻¹) x := by
      intro x _
      have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) + (y : ℂ) * I) 1 x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * I)
      have h2 := (h1.inv (hne x)).neg
      refine h2.congr_deriv ?_
      have := hne x
      field_simp [this]
    have hcont : ContinuousOn (fun x : ℝ => (((x : ℂ) + (y : ℂ) * I) ^ 2)⁻¹) (Set.uIcc a b) := by
      intro x _
      exact (((Complex.continuous_ofReal.continuousAt.add continuousAt_const).pow 2).inv₀
        (pow_ne_zero 2 (hne x))).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable]
    ring
  have hvert : ∀ x : ℝ, x ≠ 0 →
      I * (∫ y in c..d, (((x : ℂ) + (y : ℂ) * I) ^ 2)⁻¹) =
        -((x : ℂ) + (d : ℂ) * I)⁻¹ + ((x : ℂ) + (c : ℂ) * I)⁻¹ := by
    intro x hx
    have hne : ∀ y : ℝ, (x : ℂ) + (y : ℂ) * I ≠ 0 := fun y h =>
      hx (by have := congrArg Complex.re h; simpa using this)
    rw [← intervalIntegral.integral_const_mul]
    have hder : ∀ y ∈ Set.uIcc c d,
        HasDerivAt (fun y : ℝ => -((x : ℂ) + (y : ℂ) * I)⁻¹) (I * ((((x : ℂ) + (y : ℂ) * I) ^ 2)⁻¹)) y := by
      intro y _
      have h1 : HasDerivAt (fun y : ℝ => (x : ℂ) + (y : ℂ) * I) I y := by
        have := ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (x : ℂ)
        simpa using this
      have h2 := (h1.inv (hne y)).neg
      refine h2.congr_deriv ?_
      have := hne y
      field_simp [this]
    have hcont : ContinuousOn (fun y : ℝ => I * (((x : ℂ) + (y : ℂ) * I) ^ 2)⁻¹) (Set.uIcc c d) := by
      intro y _
      exact (continuousAt_const.mul (((continuousAt_const.add
        (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)).pow 2).inv₀
        (pow_ne_zero 2 (hne y)))).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable]
    ring
  rw [hhoriz c hc.ne, hhoriz d hd.ne', hvert b hb.ne', hvert a ha.ne]
  ring

/-! ### Part 3: Zero-freeness and order at 0 of primitive Dirichlet L-functions -/

lemma LFunction_ne_zero_of_re_le_zero {d : ℕ} [NeZero d] (hd : 2 < d)
    (χ : DirichletCharacter ℂ d) (hprim : χ.IsPrimitive) (s : ℂ)
    (hs_re : s.re ≤ 0) (hs_gt : -1 < s.re) (hs0 : s ≠ 0) :
    χ.LFunction s ≠ 0 := by
  have hd1 : d ≠ 1 := by omega
  have hχ1 : χ ≠ 1 := by
    rintro rfl
    rw [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_one] at hprim
    omega
  have hχinv1 : χ⁻¹ ≠ 1 := by
    intro h; apply hχ1; simpa using congrArg Inv.inv h
  have hLw : χ⁻¹.LFunction (1 - s) ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ⁻¹ (Or.inl hχinv1) (by simp; linarith)
  have hΛw : χ⁻¹.completedLFunction (1 - s) ≠ 0 := by
    intro h
    apply hLw
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ (1 - s) (Or.inr hd1), h, zero_div]
  have hFE := hprim.completedLFunction_one_sub (1 - s)
  rw [sub_sub_cancel] at hFE
  have hΛs : χ.completedLFunction s ≠ 0 := by
    rw [hFE]
    have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    have hpow : (d : ℂ) ^ (1 - s - 1 / 2) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => hdC h.1
    have hε0 : χ.rootNumber ≠ 0 := by
      intro h0
      have hFE2 := hprim.completedLFunction_one_sub (-1)
      rw [show (1 : ℂ) - (-1) = 2 by ring, h0, mul_zero, zero_mul] at hFE2
      have hL2 : χ.LFunction 2 ≠ 0 :=
        DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) (by norm_num)
      rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ 2 (Or.inr hd1), hFE2, zero_div] at hL2
      exact hL2 rfl
    exact mul_ne_zero (mul_ne_zero hpow hε0) hΛw
  have hGs : χ.gammaFactor s ≠ 0 := by
    rcases χ.even_or_odd with he | ho
    · rw [he.gammaFactor_def s]
      intro h0
      obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp h0
      rcases n with _ | n
      · exact hs0 (by simpa using hn)
      · have hre : s.re = -(2 * ((n + 1 : ℕ) : ℝ)) := by
          have := congrArg Complex.re hn; simpa using this
        have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
        linarith
    · rw [ho.gammaFactor_def s]
      intro h0
      obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp h0
      have hre : s.re + 1 = -(2 * (n : ℝ)) := by
        have := congrArg Complex.re hn; simpa using this
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inr hd1)]
  exact div_ne_zero hΛs hGs

lemma LFunction_order_at_zero {d : ℕ} [NeZero d] (hd : 2 < d)
    (χ : DirichletCharacter ℂ d) (hprim : χ.IsPrimitive) :
    (χ.Odd → χ.LFunction 0 ≠ 0) ∧
    (χ.Even → χ.LFunction 0 = 0 ∧ deriv χ.LFunction 0 ≠ 0) := by
  have hd1 : d ≠ 1 := by omega
  have hχ1 : χ ≠ 1 := by
    rintro rfl
    rw [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_one] at hprim
    omega
  have hχinv1 : χ⁻¹ ≠ 1 := by
    intro h; apply hχ1; simpa using congrArg Inv.inv h
  have hLw : χ⁻¹.LFunction 1 ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ⁻¹ (Or.inl hχinv1) (by simp)
  have hΛw : χ⁻¹.completedLFunction 1 ≠ 0 := by
    intro h
    apply hLw
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ 1 (Or.inr hd1), h, zero_div]
  have hΛ0 : χ.completedLFunction 0 ≠ 0 := by
    have hFE := hprim.completedLFunction_one_sub 1
    rw [sub_self] at hFE
    rw [hFE]
    have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    have hpow : (d : ℂ) ^ ((1 : ℂ) - 1 / 2) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => hdC h.1
    have hε0 : χ.rootNumber ≠ 0 := by
      intro h0
      have hFE2 := hprim.completedLFunction_one_sub (-1)
      rw [show (1 : ℂ) - (-1) = 2 by ring, h0, mul_zero, zero_mul] at hFE2
      have hL2 : χ.LFunction 2 ≠ 0 :=
        DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) (by norm_num)
      rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ 2 (Or.inr hd1), hFE2, zero_div] at hL2
      exact hL2 rfl
    exact mul_ne_zero (mul_ne_zero hpow hε0) hΛw
  constructor
  · intro ho
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ 0 (Or.inr hd1),
      ho.gammaFactor_def 0, zero_add]
    have hG1 : Complex.Gammaℝ 1 ≠ 0 := by
      intro h0
      obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp h0
      have hre : (1 : ℝ) = -(2 * (n : ℝ)) := by
        have := congrArg Complex.re hn; simpa using this
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    exact div_ne_zero hΛ0 hG1
  · intro he
    have hL_eq : χ.LFunction = fun s => χ.completedLFunction s * (Complex.Gammaℝ s)⁻¹ := by
      funext s
      rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inr hd1),
        he.gammaFactor_def s, div_eq_mul_inv]
    have hG0 : (Complex.Gammaℝ 0)⁻¹ = 0 := by
      rw [Complex.Gammaℝ_eq_zero_iff.mpr ⟨0, by simp⟩, inv_zero]
    refine ⟨by rw [hL_eq]; simp [hG0], ?_⟩
    set ψ : ℂ → ℂ := fun s => (Real.pi : ℂ) ^ (s / 2) / (2 * Complex.Gamma (s / 2 + 1))
    have hinv_eq : ∀ᶠ s : ℂ in nhds 0, (Complex.Gammaℝ s)⁻¹ = s * ψ s := by
      have hball : Metric.ball (0 : ℂ) 1 ∈ nhds (0 : ℂ) := Metric.ball_mem_nhds 0 one_pos
      filter_upwards [hball] with s hs
      by_cases hs0 : s = 0
      · subst hs0; simp [hG0]
      · rw [Complex.Gammaℝ_def, mul_inv]
        have hGadd := Complex.Gamma_add_one (s / 2) (div_ne_zero hs0 two_ne_zero)
        have hpi : ((Real.pi : ℂ) ^ (-s / 2))⁻¹ = (Real.pi : ℂ) ^ (s / 2) := by
          rw [← Complex.cpow_neg]; congr 1; ring
        have hGne : Complex.Gamma (s / 2) ≠ 0 := by
          refine Complex.Gamma_ne_zero fun m => ?_
          intro hm
          rcases m with _ | m
          · apply hs0
            have : s / 2 = 0 := by simpa using hm
            exact (div_eq_zero_iff.mp this).resolve_right two_ne_zero
          · rw [Metric.mem_ball, dist_zero_right] at hs
            have hnorm : ‖s / 2‖ = ((m + 1 : ℕ) : ℝ) := by
              rw [hm, norm_neg, Complex.norm_natCast]
            rw [norm_div, Complex.norm_ofNat] at hnorm
            have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
            linarith
        dsimp only [ψ]
        rw [hpi, hGadd]
        field_simp [hGne]
    have hψ_cont : ContinuousAt ψ 0 := by
      dsimp only [ψ]
      have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have h1 : ContinuousAt (fun s : ℂ => (Real.pi : ℂ) ^ (s / 2)) 0 :=
        ((differentiableAt_id.div_const 2).const_cpow (Or.inl hpi0)).continuousAt
      have h2 : ContinuousAt (fun s : ℂ => 2 * Complex.Gamma (s / 2 + 1)) 0 := by
        have hg : DifferentiableAt ℂ Complex.Gamma (0 / 2 + 1) :=
          Complex.differentiableAt_Gamma _ fun m => by
            intro hm
            have := congrArg Complex.re hm
            simp at this
            have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
            linarith
        exact ((hg.comp 0 ((differentiableAt_id.div_const 2).add_const 1)).const_mul 2).continuousAt
      exact h1.div h2 (by simp [Complex.Gamma_one])
    have hGinv_der : HasDerivAt (fun s : ℂ => (Complex.Gammaℝ s)⁻¹) (ψ 0) 0 := by
      have h1 : HasDerivAt (fun s : ℂ => s * ψ s) (ψ 0) 0 := by
        rw [hasDerivAt_iff_tendsto_slope_zero]
        have hEq : ∀ᶠ t : ℂ in nhdsWithin 0 {0}ᶜ,
            ψ t = t⁻¹ • ((0 + t) * ψ (0 + t) - 0 * ψ 0) := by
          filter_upwards [self_mem_nhdsWithin] with t ht
          have ht0 : t ≠ 0 := ht
          simp [smul_eq_mul, inv_mul_cancel_left₀ ht0]
        exact (hψ_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' hEq
      exact h1.congr_of_eventuallyEq hinv_eq
    have hL_der : HasDerivAt χ.LFunction (χ.completedLFunction 0 * ψ 0) 0 := by
      have h1 := ((DirichletCharacter.differentiable_completedLFunction hχ1 0).hasDerivAt).mul hGinv_der
      rw [hG0, mul_zero, zero_add] at h1
      rwa [hL_eq]
    rw [hL_der.deriv]
    refine mul_ne_zero hΛ0 ?_
    dsimp only [ψ]
    simp [Complex.Gamma_one]

end ContourCore

namespace LandauDecomp

open Complex Metric Filter Real Finset Function
open scoped Topology BigOperators

lemma mem_cb {s₀ z : ℂ} {r : ℝ} : z ∈ closedBall s₀ r ↔ ‖z - s₀‖ ≤ r := by
  rw [mem_closedBall, dist_eq_norm]

lemma zeta_two_tail :
    ∑' n : ℕ, ite (n = 1) (0 : ℝ) (1 / (n : ℝ) ^ 2) = Real.pi ^ 2 / 6 - 1 := by
  have hz := hasSum_zeta_two
  have h := hz.summable.tsum_eq_add_tsum_ite 1
  rw [hz.tsum_eq] at h
  norm_num at h ⊢
  linarith

lemma lower_on_re_two {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (t : ℝ) :
    2 - Real.pi ^ 2 / 6 ≤ ‖χ.LFunction ((2 : ℂ) + (t : ℂ) * Complex.I)‖ := by
  set s : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I with hs
  have hre : s.re = 2 := by simp [hs]
  have hre1 : 1 < s.re := by rw [hre]; norm_num
  have hS : Summable (LSeries.term (fun n : ℕ => χ n) s) := by
    have hbd : ∀ n : ℕ, ‖LSeries.term (fun n : ℕ => χ n) s n‖ ≤ 1 / (n : ℝ) ^ 2 := by
      intro n
      by_cases hn : n = 0
      · subst hn; simp [LSeries.term]
      · rw [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
          hre, Real.rpow_two]
        have hχ : ‖χ n‖ ≤ 1 := DirichletCharacter.norm_le_one χ n
        exact div_le_div_of_nonneg_right hχ (by positivity)
    exact Summable.of_norm_bounded (by simpa using hasSum_zeta_two.summable) hbd
  have hLeq : χ.LFunction s = ∑' n : ℕ, LSeries.term (fun n : ℕ => χ n) s n :=
    DirichletCharacter.LFunction_eq_LSeries χ hre1
  rw [hLeq, hS.tsum_eq_add_tsum_ite 1]
  have h1 : LSeries.term (fun n : ℕ => χ n) s 1 = 1 := by
    simp [LSeries.term]
  rw [h1]
  have htail_bd : ‖∑' n : ℕ, ite (n = 1) (0 : ℂ) (LSeries.term (fun n : ℕ => χ n) s n)‖ ≤
      Real.pi ^ 2 / 6 - 1 := by
    rw [← zeta_two_tail]
    have hz2 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) := hasSum_zeta_two.summable
    have hsum_r : Summable (fun n : ℕ => ite (n = 1) (0 : ℝ) (1 / (n : ℝ) ^ 2)) :=
      Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
        (fun n => by by_cases h : n = 1 <;> simp [h]) hz2
    refine norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun n => norm_nonneg _) ?_ hsum_r) |>.trans
      (Summable.tsum_le_tsum ?_ (Summable.of_nonneg_of_le (fun n => norm_nonneg _) ?_ hsum_r) hsum_r)
    all_goals
      intro n
      by_cases hne : n = 1
      · simp [hne]
      · simp only [hne, ↓reduceIte]
        by_cases hn0 : n = 0
        · subst hn0; simp [LSeries.term]
        · rw [LSeries.term_of_ne_zero hn0, norm_div,
            Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0), hre, Real.rpow_two]
          exact div_le_div_of_nonneg_right (DirichletCharacter.norm_le_one χ n) (by positivity)
  have htri := norm_sub_norm_le (1 : ℂ) (-(∑' n : ℕ, ite (n = 1) (0 : ℂ) (LSeries.term (fun n : ℕ => χ n) s n)))
  simp only [sub_neg_eq_add, norm_neg, norm_one] at htri
  linarith

lemma lower_const_pos : (0 : ℝ) < 2 - Real.pi ^ 2 / 6 := by
  have hp : Real.pi < 3.15 := Real.pi_lt_d2
  nlinarith [Real.pi_pos]

lemma norm_logDeriv_zero_free (g : ℂ → ℂ) (s₀ : ℂ) (K : ℝ) (hK : 0 < K)
    (hgd : DifferentiableOn ℂ g (closedBall s₀ (3 / 2)))
    (hne : ∀ z ∈ closedBall s₀ (5 / 4), g z ≠ 0)
    (hbd : ∀ z ∈ closedBall s₀ (5 / 4), ‖g z‖ ≤ Real.exp K * ‖g s₀‖)
    (s : ℂ) (hs : s ∈ closedBall s₀ 1) :
    ‖deriv g s / g s‖ ≤ 144 * K := by
  rw [mem_cb] at hs
  have hmemU : ∀ z ∈ ball s₀ (5 / 4), ‖z - s₀‖ < 5 / 4 := fun z hz => by
    rw [mem_ball, dist_eq_norm] at hz; exact hz
  have hgU : ∀ z ∈ ball s₀ (5 / 4), g z ≠ 0 := fun z hz => hne z (mem_cb.mpr (hmemU z hz).le)
  have han : AnalyticOnNhd ℂ g (ball s₀ (3 / 2)) :=
    (hgd.mono ball_subset_closedBall).analyticOnNhd isOpen_ball
  have hsub : ball s₀ (5 / 4) ⊆ ball s₀ (3 / 2) := ball_subset_ball (by norm_num)
  have hgdA : ∀ z ∈ ball s₀ (5 / 4), DifferentiableAt ℂ g z := fun z hz =>
    (han z (hsub hz)).differentiableAt
  have hqd : DifferentiableOn ℂ (fun z => deriv g z / g z) (ball s₀ (5 / 4)) := fun z hz =>
    (((han z (hsub hz)).deriv).differentiableAt.div (hgdA z hz) (hgU z hz)).differentiableWithinAt
  obtain ⟨F, hF0, hF⟩ := (hqd.isExactOn_ball).with_val_at s₀ 0
  have hu : ∀ z ∈ ball s₀ (5 / 4), HasDerivAt (fun w => g w * Complex.exp (-F w)) 0 z := by
    intro z hz
    have hgz := hgU z hz
    have h3 := (hgdA z hz).hasDerivAt.mul ((hF z hz).neg).cexp
    refine h3.congr_deriv ?_
    field_simp [hgz]
    ring
  have hs0U : s₀ ∈ ball s₀ (5 / 4) := mem_ball_self (by norm_num)
  have hconst : ∀ z ∈ ball s₀ (5 / 4), g z * Complex.exp (-F z) = g s₀ := by
    intro z hz
    have := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball s₀ (5 / 4)).isPreconnected
      (fun w hw => (hu w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => by simpa using (hu w hw).deriv) hz hs0U
    simpa [hF0] using this
  have hre : ∀ z ∈ ball s₀ (5 / 4), (F z).re ≤ K := by
    intro z hz
    have hgz : g z = g s₀ * Complex.exp (F z) := by
      rw [← hconst z hz, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    have hb := hbd z (mem_cb.mpr (hmemU z hz).le)
    have hg0 : 0 < ‖g s₀‖ := norm_pos_iff.mpr (hne s₀ (mem_closedBall_self (by norm_num)))
    rw [hgz, norm_mul, Complex.norm_exp] at hb
    exact Real.exp_le_exp.mp (by nlinarith)
  have hBC : ∀ z, ‖z - s₀‖ ≤ 9 / 8 → ‖F z‖ ≤ 18 * K := by
    intro z hz
    have hin : ∀ w ∈ ball (0 : ℂ) (5 / 4), s₀ + w ∈ ball s₀ (5 / 4) := by
      intro w hw
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      rw [mem_ball, dist_zero_right] at hw; exact hw
    have hhd : DifferentiableOn ℂ (fun w => F (s₀ + w)) (ball 0 (5 / 4)) := fun w hw =>
      ((hF _ (hin w hw)).differentiableAt.comp w
        (differentiableAt_id.const_add s₀)).differentiableWithinAt
    have hmaps : Set.MapsTo (fun w => F (s₀ + w)) (ball 0 (5 / 4)) {z | z.re ≤ K} :=
      fun w hw => hre _ (hin w hw)
    have hw : z - s₀ ∈ ball (0 : ℂ) (5 / 4) := by
      rw [mem_ball, dist_zero_right]; linarith
    have key := Complex.borelCaratheodory_zero hK hhd hmaps (by norm_num) hw (by simp [hF0])
    have e : s₀ + (z - s₀) = z := by ring
    simp only [e] at key
    calc ‖F z‖ ≤ 2 * K * ‖z - s₀‖ / (5 / 4 - ‖z - s₀‖) := key
      _ ≤ 18 * K := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith [mul_le_mul_of_nonneg_left hz hK.le]
  have hsU : closedBall s (1 / 8) ⊆ ball s₀ (5 / 4) := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    rw [mem_ball, dist_eq_norm, ← sub_add_sub_cancel z s s₀]
    calc ‖(z - s) + (s - s₀)‖ ≤ ‖z - s‖ + ‖s - s₀‖ := norm_add_le _ _
      _ < 5 / 4 := by linarith
  have hFd : DifferentiableOn ℂ F (ball s₀ (5 / 4)) := fun z hz =>
    (hF z hz).differentiableAt.differentiableWithinAt
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0 : ℝ) < 1 / 8)
    (hFd.diffContOnCl_ball hsU) (C := 18 * K) (fun z hz => hBC z (by
      rw [mem_sphere, dist_eq_norm] at hz
      rw [← sub_add_sub_cancel z s s₀]
      calc ‖(z - s) + (s - s₀)‖ ≤ ‖z - s‖ + ‖s - s₀‖ := norm_add_le _ _
        _ ≤ 9 / 8 := by linarith))
  have hsU' : s ∈ ball s₀ (5 / 4) := hsU (mem_closedBall_self (by norm_num))
  rw [(hF s hsU').deriv] at hcauchy
  have e6 : 18 * K / (1 / 8) = 144 * K := by ring
  linarith

private lemma factor' (f : ℂ → ℂ) (ρ : ℂ) (h : f ρ = 0) (z : ℂ) : f z = (z - ρ) * dslope f ρ z := by
  have := sub_smul_dslope f ρ z
  rw [h, sub_zero, smul_eq_mul] at this
  exact this.symm

private lemma diff_dslope' (f : ℂ → ℂ) (s₀ ρ : ℂ) (hf : DifferentiableOn ℂ f (closedBall s₀ (3 / 2)))
    (hρ : ‖ρ - s₀‖ ≤ 5 / 4) :
    DifferentiableOn ℂ (dslope f ρ) (closedBall s₀ (3 / 2)) := by
  have hn : closedBall s₀ (3 / 2) ∈ nhds ρ :=
    closedBall_mem_nhds_of_mem (by rw [mem_ball, dist_eq_norm]; linarith)
  exact (Complex.differentiableOn_dslope hn).mpr hf

private lemma maxmod (f : ℂ → ℂ) (s₀ ρ : ℂ) (E : ℝ) (hE : 0 ≤ E)
    (hf : DifferentiableOn ℂ f (closedBall s₀ (3 / 2)))
    (hbd : ∀ z ∈ closedBall s₀ (3 / 2), ‖f z‖ ≤ E * ‖f s₀‖)
    (hρ0 : f ρ = 0) (hρ2 : ‖ρ - s₀‖ ≤ 5 / 4) :
    ∀ z ∈ closedBall s₀ (3 / 2), ‖dslope f ρ z‖ ≤ (E * 5) * ‖dslope f ρ s₀‖ := by
  intro z hz
  have hfg := factor' f ρ hρ0
  have hgd := diff_dslope' f s₀ ρ hf hρ2
  have hn0 : ‖f s₀‖ = ‖s₀ - ρ‖ * ‖dslope f ρ s₀‖ := by rw [hfg s₀, norm_mul]
  have hsr : ‖s₀ - ρ‖ ≤ 5 / 4 := by rw [norm_sub_rev]; exact hρ2
  have h3 : ‖f s₀‖ ≤ 5 / 4 * ‖dslope f ρ s₀‖ := by
    rw [hn0]; exact mul_le_mul_of_nonneg_right hsr (norm_nonneg _)
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball s₀ (3 / 2))
    Metric.isBounded_ball (hgd.diffContOnCl_ball subset_rfl) ?_ ?_
  · rw [frontier_ball s₀ (by norm_num)]
    intro w hw
    have hw' : w ∈ closedBall s₀ (3 / 2) := sphere_subset_closedBall hw
    rw [mem_sphere_iff_norm] at hw
    have htri := norm_sub_le_norm_sub_add_norm_sub w ρ s₀
    have h2 : 1 / 4 ≤ ‖w - ρ‖ := by linarith
    have h1 : ‖w - ρ‖ * ‖dslope f ρ w‖ ≤ E * ‖f s₀‖ := by
      rw [← norm_mul, ← hfg w]; exact hbd w hw'
    nlinarith [mul_le_mul_of_nonneg_right h2 (norm_nonneg (dslope f ρ w)),
      mul_le_mul_of_nonneg_left h3 hE, norm_nonneg (dslope f ρ s₀)]
  · rw [closure_ball s₀ (by norm_num)]; exact hz

private lemma ord_ne_top (f : ℂ → ℂ) (s₀ : ℂ) (hf : DifferentiableOn ℂ f (closedBall s₀ (3 / 2)))
    (hf0 : f s₀ ≠ 0) (x : ℂ) (hx : ‖x - s₀‖ ≤ 5 / 4) :
    analyticOrderAt f x ≠ ⊤ := by
  have han : AnalyticOnNhd ℂ f (ball s₀ (3 / 2)) :=
    (hf.mono ball_subset_closedBall).analyticOnNhd isOpen_ball
  have h0 : analyticOrderAt f s₀ ≠ ⊤ := by
    rw [analyticOrderAt_eq_zero.mpr (Or.inr hf0)]
    exact ENat.zero_ne_top
  exact han.analyticOrderAt_ne_top_of_isPreconnected (convex_ball s₀ (3 / 2)).isPreconnected
    (mem_ball_self (by norm_num)) (by rw [mem_ball, dist_eq_norm]; linarith) h0

private lemma zeros_finite (f : ℂ → ℂ) (s₀ : ℂ) (hf : DifferentiableOn ℂ f (closedBall s₀ (3 / 2)))
    (hf0 : f s₀ ≠ 0) :
    {z : ℂ | ‖z - s₀‖ ≤ 5 / 4 ∧ f z = 0}.Finite := by
  by_contra hinf
  have hK : IsCompact (Metric.closedBall s₀ (5 / 4)) := isCompact_closedBall s₀ _
  have hsub : {z : ℂ | ‖z - s₀‖ ≤ 5 / 4 ∧ f z = 0} ⊆ Metric.closedBall s₀ (5 / 4) := fun z hz => by
    rw [Metric.mem_closedBall, dist_eq_norm]; exact hz.1
  obtain ⟨x, hxK, hx⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hK hsub
  have hfr : ∃ᶠ z in nhdsWithin x {x}ᶜ, f z = 0 := by
    rw [accPt_iff_frequently_nhdsNE] at hx
    exact hx.mono fun z hz => hz.2
  have han : AnalyticOnNhd ℂ f (ball s₀ (3 / 2)) :=
    (hf.mono ball_subset_closedBall).analyticOnNhd isOpen_ball
  have hxU : x ∈ ball s₀ (3 / 2) := closedBall_subset_ball (by norm_num) hxK
  exact hf0 (han.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_ball s₀ (3 / 2)).isPreconnected
    hxU hfr (mem_ball_self (by norm_num)))

private lemma main_ind_exact (s₀ : ℂ) (Z : Finset ℂ) (hZs : ∀ x ∈ Z, ‖x - s₀‖ ≤ 5 / 4) :
    ∀ n : ℕ, ∀ f : ℂ → ℂ, ∀ E : ℝ, 0 ≤ E →
    DifferentiableOn ℂ f (closedBall s₀ (3 / 2)) → f s₀ ≠ 0 →
    (∀ z ∈ closedBall s₀ (3 / 2), ‖f z‖ ≤ E * ‖f s₀‖) →
    (∀ z : ℂ, ‖z - s₀‖ ≤ 5 / 4 → f z = 0 → z ∈ Z) →
    ∑ x ∈ Z, analyticOrderNatAt f x = n →
    ∃ (L : List ℂ) (g : ℂ → ℂ), DifferentiableOn ℂ g (closedBall s₀ (3 / 2)) ∧
      (∀ z : ℂ, f z = (L.map (fun ρ => z - ρ)).prod * g z) ∧
      L.length = n ∧
      (∀ ρ ∈ L, ‖ρ - s₀‖ ≤ 5 / 4) ∧
      (∀ x : ℂ, ‖x - s₀‖ ≤ 5 / 4 → L.count x = analyticOrderNatAt f x) ∧
      (∀ z ∈ closedBall s₀ (5 / 4), g z ≠ 0) ∧
      (∀ z ∈ closedBall s₀ (3 / 2), ‖g z‖ ≤ (E * 5 ^ n) * ‖g s₀‖) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro f E hE hf hf0 hbd hZ hn
  by_cases hex : ∃ ρ, ‖ρ - s₀‖ ≤ 5 / 4 ∧ f ρ = 0
  · obtain ⟨ρ, hρ2, hρ0⟩ := hex
    have hfg := factor' f ρ hρ0
    have hgd := diff_dslope' f s₀ ρ hf hρ2
    have hg0 : dslope f ρ s₀ ≠ 0 := by
      intro h; apply hf0; rw [hfg, h, mul_zero]
    have hgb := maxmod f s₀ ρ E hE hf hbd hρ0 hρ2
    have hgZ : ∀ z, ‖z - s₀‖ ≤ 5 / 4 → dslope f ρ z = 0 → z ∈ Z := fun z hz h0 =>
      hZ z hz (by rw [hfg, h0, mul_zero])
    have hρZ : ρ ∈ Z := hZ ρ hρ2 hρ0
    have hfun : f = (fun z => z - ρ) * dslope f ρ := funext fun z => hfg z
    have hlin_top : ∀ x, analyticOrderAt (fun z => z - ρ) x ≠ ⊤ := fun x => by
      by_cases h : x = ρ
      · subst h; simp
      · simp [h]
    have hanG : AnalyticOnNhd ℂ (dslope f ρ) (ball s₀ (3 / 2)) :=
      (hgd.mono ball_subset_closedBall).analyticOnNhd isOpen_ball
    have hord_any : ∀ x : ℂ, ‖x - s₀‖ ≤ 5 / 4 → analyticOrderNatAt f x =
        (if x = ρ then 1 else 0) + analyticOrderNatAt (dslope f ρ) x := by
      intro x hx
      have h := analyticOrderNatAt_mul (by fun_prop)
        (hanG x (by rw [mem_ball, dist_eq_norm]; linarith)) (hlin_top x)
        (ord_ne_top _ s₀ hgd hg0 x hx)
      rw [← hfun] at h
      have hlin : analyticOrderNatAt (fun z => z - ρ) x = if x = ρ then 1 else 0 := by
        split_ifs with h'
        · subst h'; simp [analyticOrderNatAt]
        · simp [analyticOrderNatAt, h']
      rw [h, hlin]
    have hsum : ∑ x ∈ Z, analyticOrderNatAt f x =
        1 + ∑ x ∈ Z, analyticOrderNatAt (dslope f ρ) x := by
      rw [Finset.sum_congr rfl (fun x hx => hord_any x (hZs x hx)), Finset.sum_add_distrib,
        Finset.sum_ite_eq' Z ρ (fun _ => 1)]
      simp [hρZ]
    obtain ⟨L, g', hg'd, hfg', hlen, hL, hcnt, hne', hb'⟩ :=
      ih _ (by omega) (dslope f ρ) (E * 5) (by positivity) hgd hg0 hgb hgZ rfl
    refine ⟨ρ :: L, g', hg'd, ?_, ?_, ?_, ?_, hne', ?_⟩
    · intro z; rw [hfg z, hfg' z]; simp only [List.map_cons, List.prod_cons, mul_assoc]
    · simp only [List.length_cons, hlen]; omega
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | h
      · exact hρ2
      · exact hL r h
    · intro x hx
      rw [hord_any x hx, List.count_cons, hcnt x hx]
      by_cases hxr : x = ρ
      · subst hxr; simp [add_comm]
      · simp [hxr, beq_false_of_ne (Ne.symm hxr)]
    · have hn' : n = 1 + ∑ x ∈ Z, analyticOrderNatAt (dslope f ρ) x := by rw [← hn, hsum]
      intro z hz
      calc ‖g' z‖ ≤ E * 5 * 5 ^ (∑ x ∈ Z, analyticOrderNatAt (dslope f ρ) x) * ‖g' s₀‖ := hb' z hz
        _ = E * 5 ^ n * ‖g' s₀‖ := by rw [hn', pow_add]; ring
  · push Not at hex
    have hn0 : n = 0 := by
      rw [← hn]
      refine Finset.sum_eq_zero fun x hx => ?_
      have hx0 : f x ≠ 0 := hex x (hZs x hx)
      rw [analyticOrderNatAt, analyticOrderAt_eq_zero.mpr (Or.inr hx0)]
      simp
    refine ⟨[], f, hf, fun z => by simp, by simp [hn0], fun _ h => by simp at h, ?_,
      fun z hz => hex z (mem_cb.mp hz), ?_⟩
    · intro x hx
      have hx0 : f x ≠ 0 := hex x hx
      rw [analyticOrderNatAt, analyticOrderAt_eq_zero.mpr (Or.inr hx0)]
      simp
    · intro z hz; rw [hn0, pow_zero, mul_one]; exact hbd z hz

private lemma jensen_count_unit (f : ℂ → ℂ) (s₀ : ℂ) (M : ℝ) (hM : 1 < M)
    (hf : DifferentiableOn ℂ f (closedBall s₀ (3 / 2))) (hf0 : f s₀ ≠ 0)
    (hbd : ∀ z ∈ closedBall s₀ (3 / 2), ‖f z‖ ≤ M * ‖f s₀‖)
    (Z : Finset ℂ) (hZs : ∀ x ∈ Z, ‖x - s₀‖ ≤ 5 / 4) :
    ((∑ x ∈ Z, analyticOrderNatAt f x : ℕ) : ℝ) ≤
      Real.log M / Real.log ((7 / 5 : ℝ) / (5 / 4)) := by
  have han : AnalyticOnNhd ℂ f (ball s₀ (3 / 2)) :=
    (hf.mono ball_subset_closedBall).analyticOnNhd isOpen_ball
  let a : ℂ := (f s₀)⁻¹
  let g : ℂ → ℂ := fun z => a * f z
  have ha_ne : a ≠ 0 := inv_ne_zero hf0
  have hga : AnalyticOnNhd ℂ g (closedBall s₀ |(7 / 5 : ℝ)|) := by
    rw [abs_of_pos (by norm_num)]
    exact (analyticOnNhd_const (v := a)).mul (han.mono (closedBall_subset_ball (by norm_num)))
  have hg0 : g s₀ = 1 := inv_mul_cancel₀ hf0
  have hgb : ∀ z ∈ sphere s₀ |(7 / 5 : ℝ)|, ‖g z‖ ≤ M := by
    intro z hz
    rw [abs_of_pos (by norm_num)] at hz
    have hmem : z ∈ closedBall s₀ (3 / 2) :=
      closedBall_subset_closedBall (by norm_num) (sphere_subset_closedBall hz)
    have hfz := hbd z hmem
    have hf0pos : 0 < ‖f s₀‖ := norm_pos_iff.mpr hf0
    show ‖a * f z‖ ≤ M
    rw [norm_mul, norm_inv, inv_mul_le_iff₀ hf0pos]
    linarith
  have hJ := AnalyticOnNhd.sum_divisor_le (c := s₀) (r := 5 / 4) (R := 7 / 5) (M := M) (f := g)
    (by norm_num) (by norm_num) hM.le hga (by rw [hg0]; exact one_ne_zero) hgb
  rw [hg0, norm_one, div_one] at hJ
  have hsup : (Function.support (MeromorphicOn.divisor g (closedBall s₀ |(5 / 4 : ℝ)|))).Finite :=
    (MeromorphicOn.divisor g (closedBall s₀ |(5 / 4 : ℝ)|)).finiteSupport (isCompact_closedBall _ _)
  have hga54 : AnalyticOnNhd ℂ g (closedBall s₀ |(5 / 4 : ℝ)|) :=
    hga.mono (closedBall_subset_closedBall (by norm_num))
  have hdiv_nonneg : ∀ u : ℂ, 0 ≤ MeromorphicOn.divisor g (closedBall s₀ |(5 / 4 : ℝ)|) u :=
    MeromorphicOn.AnalyticOnNhd.divisor_nonneg hga54
  have hsum_le : (∑ x ∈ Z, (analyticOrderNatAt f x : ℤ)) ≤
      ∑ᶠ u : ℂ, MeromorphicOn.divisor g (closedBall s₀ |(5 / 4 : ℝ)|) u := by
    rw [finsum_eq_sum _ hsup]
    have hZsub : ∀ x ∈ Z, (analyticOrderNatAt f x : ℤ) ≤
        MeromorphicOn.divisor g (closedBall s₀ |(5 / 4 : ℝ)|) x := by
      intro x hx
      have hx_cb : x ∈ closedBall s₀ |(5 / 4 : ℝ)| := by
        rw [abs_of_pos (by norm_num), mem_cb]; exact hZs x hx
      rw [MeromorphicOn.divisor_apply (hga.mono (closedBall_subset_closedBall (by norm_num))).meromorphicOn hx_cb]
      have hfu : AnalyticAt ℂ f x := han x (by rw [mem_ball, dist_eq_norm]; linarith [hZs x hx])
      have hgu : AnalyticAt ℂ g x := (analyticAt_const (v := a)).mul hfu
      have hord_eq : analyticOrderAt g x = analyticOrderAt f x := by
        have hmul := analyticOrderAt_mul (f := fun _ : ℂ => a) (g := f) (analyticAt_const (v := a)) hfu
        have h0 : analyticOrderAt (fun _ : ℂ => a) x = 0 := analyticOrderAt_eq_zero.mpr (Or.inr ha_ne)
        rw [h0, zero_add] at hmul
        exact hmul
      rw [hgu.meromorphicOrderAt_eq, hord_eq]
      have hne : analyticOrderAt f x ≠ ⊤ := ord_ne_top f s₀ hf hf0 x (hZs x hx)
      rw [analyticOrderNatAt, ← ENat.natCast_toNat hne]
      simp
    calc ∑ x ∈ Z, (analyticOrderNatAt f x : ℤ)
        ≤ ∑ x ∈ Z, MeromorphicOn.divisor g (closedBall s₀ |(5 / 4 : ℝ)|) x :=
          Finset.sum_le_sum hZsub
      _ ≤ ∑ x ∈ Z ∪ hsup.toFinset, MeromorphicOn.divisor g (closedBall s₀ |(5 / 4 : ℝ)|) x :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun u _ _ => hdiv_nonneg u)
      _ = ∑ x ∈ hsup.toFinset, MeromorphicOn.divisor g (closedBall s₀ |(5 / 4 : ℝ)|) x := by
          refine (Finset.sum_subset Finset.subset_union_right fun u _ hu => ?_).symm
          rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hu
          exact hu
  have hcast : ((∑ x ∈ Z, analyticOrderNatAt f x : ℕ) : ℝ) ≤
      ((∑ᶠ u : ℂ, MeromorphicOn.divisor g (closedBall s₀ |(5 / 4 : ℝ)|) u : ℤ) : ℝ) := by
    exact_mod_cast hsum_le
  exact hcast.trans hJ

lemma logDeriv_list_prod_mul (L : List ℂ) (g : ℂ → ℂ) (z : ℂ)
    (hg : DifferentiableAt ℂ g z) (hg0 : g z ≠ 0) (hL : ∀ ρ ∈ L, z ≠ ρ) :
    deriv (fun w => (L.map (fun ρ => w - ρ)).prod * g w) z /
      ((L.map (fun ρ => z - ρ)).prod * g z) =
    deriv g z / g z + (L.map (fun ρ => (z - ρ)⁻¹)).sum := by
  induction L with
  | nil => simp
  | cons ρ L ih =>
    have hzρ : z - ρ ≠ 0 := sub_ne_zero.mpr (hL ρ List.mem_cons_self)
    have hL' : ∀ r ∈ L, z ≠ r := fun r hr => hL r (List.mem_cons_of_mem ρ hr)
    have hprod_L : (L.map (fun r => z - r)).prod ≠ 0 := by
      refine List.prod_ne_zero ?_
      intro h0
      obtain ⟨r, hr, hzr⟩ := List.mem_map.mp h0
      exact sub_ne_zero.mpr (hL' r hr) hzr
    have hprod_ne : (L.map (fun r => z - r)).prod * g z ≠ 0 := mul_ne_zero hprod_L hg0
    have hdiff_tail : DifferentiableAt ℂ (fun w => (L.map (fun r => w - r)).prod * g w) z := by
      have hp : DifferentiableAt ℂ (fun w => (L.map (fun r => w - r)).prod) z := by
        clear ih hL hL' hprod_L hprod_ne
        induction L with
        | nil => exact differentiableAt_const 1
        | cons r L' ih' =>
          simp only [List.map_cons, List.prod_cons]
          exact (differentiableAt_id.sub_const r).mul ih'
      exact hp.mul hg
    have hfun : (fun w => ((ρ :: L).map (fun r => w - r)).prod * g w) =
        fun w => (w - ρ) * ((L.map (fun r => w - r)).prod * g w) := by
      funext w; simp only [List.map_cons, List.prod_cons, mul_assoc]
    rw [hfun]
    have hder : HasDerivAt (fun w => (w - ρ) * ((L.map (fun r => w - r)).prod * g w))
        (1 * ((L.map (fun r => z - r)).prod * g z) +
          (z - ρ) * deriv (fun w => (L.map (fun r => w - r)).prod * g w) z) z :=
      (hasDerivAt_id z |>.sub_const ρ).mul hdiff_tail.hasDerivAt
    rw [hder.deriv]
    have hstep : (1 * ((L.map (fun r => z - r)).prod * g z) +
          (z - ρ) * deriv (fun w => (L.map (fun r => w - r)).prod * g w) z) /
          ((z - ρ) * ((L.map (fun r => z - r)).prod * g z)) =
        (z - ρ)⁻¹ + deriv (fun w => (L.map (fun r => w - r)).prod * g w) z /
          ((L.map (fun r => z - r)).prod * g z) := by
      field_simp [hzρ, hprod_L, hg0]
    simp only [List.map_cons, List.prod_cons, List.sum_cons, mul_assoc]
    rw [hstep, ih hL']
    ring

lemma landau_decomp_LFunction :
    ∃ C_L : ℝ, 0 < C_L ∧ ∀ (d : ℕ) [NeZero d], 2 < d →
      ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → ∀ t₀ : ℝ,
        let s₀ : ℂ := (2 : ℂ) + (t₀ : ℂ) * Complex.I
        ∃ (L : List ℂ) (g : ℂ → ℂ),
          DifferentiableOn ℂ g (closedBall s₀ (39 / 10)) ∧
          (∀ z : ℂ, χ.LFunction z = (L.map (fun ρ => z - ρ)).prod * g z) ∧
          (∀ ρ ∈ L, ‖ρ - s₀‖ ≤ 13 / 4 ∧ χ.LFunction ρ = 0) ∧
          (∀ ρ : ℂ, ‖ρ - s₀‖ ≤ 13 / 4 → L.count ρ = analyticOrderNatAt χ.LFunction ρ) ∧
          (L.length : ℝ) ≤ C_L * Real.log ((d : ℝ) * (|t₀| + 2)) ∧
          (∀ z ∈ closedBall s₀ (13 / 4), g z ≠ 0) ∧
          (∀ z ∈ closedBall s₀ (13 / 5),
            ‖deriv g z / g z‖ ≤ C_L * Real.log ((d : ℝ) * (|t₀| + 2))) := by
  obtain ⟨A, hA_pos, hAbel⟩ := Abel4.main_bound
  set m₀ : ℝ := 2 - Real.pi ^ 2 / 6
  have hm₀_pos : 0 < m₀ := lower_const_pos
  set cJ : ℝ := Real.log ((7 / 5 : ℝ) / (5 / 4))
  have hcJ_pos : 0 < cJ := Real.log_pos (by norm_num)
  set K₁ : ℝ := max 1 (A + |Real.log (A / m₀)| + 1)
  have hK₁_pos : 0 < K₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set C_L : ℝ := max (K₁ / cJ) (144 * (K₁ + (K₁ / cJ) * Real.log 5) / (13 / 5))
  have hC_L_pos : 0 < C_L := by
    have : 0 < K₁ / cJ := div_pos hK₁_pos hcJ_pos
    exact lt_of_lt_of_le this (le_max_left _ _)
  refine ⟨C_L, hC_L_pos, ?_⟩
  intro d hNZ hd χ hprim t₀
  set s₀ : ℂ := (2 : ℂ) + (t₀ : ℂ) * Complex.I with hs₀_def
  set sc : ℝ := 13 / 5 with hsc_def
  have hsc_pos : (0 : ℝ) < sc := by norm_num [hsc_def]
  have hχ1 : χ ≠ 1 := by
    rintro rfl
    rw [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_one] at hprim
    omega
  set X : ℝ := (d : ℝ) * (|t₀| + 2) with hX_def
  have hX6 : (6 : ℝ) ≤ X := by
    have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have ht2 : (2 : ℝ) ≤ |t₀| + 2 := by linarith [abs_nonneg t₀]
    nlinarith
  have hlogX1 : (1 : ℝ) ≤ Real.log X := by
    have h1 : Real.exp 1 ≤ X := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  have hlogX_pos : 0 < Real.log X := by linarith
  -- Rescale: f(u) = χ.LFunction (s₀ + sc * u)
  let f : ℂ → ℂ := fun u => χ.LFunction (s₀ + (sc : ℂ) * u)
  have hf_diff : Differentiable ℂ f := fun u =>
    (DirichletCharacter.differentiable_LFunction hχ1 _).comp u
      ((differentiableAt_const s₀).add ((differentiableAt_const (sc : ℂ)).mul differentiableAt_id))
  have hf0_norm : m₀ ≤ ‖f 0‖ := by
    simpa [f, s₀, m₀] using lower_on_re_two χ t₀
  have hf0 : f 0 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hm₀_pos hf0_norm)
  set M : ℝ := Real.exp (K₁ * Real.log X) with hM_def
  have hM1 : 1 < M := by
    rw [hM_def, Real.one_lt_exp_iff]
    exact mul_pos hK₁_pos hlogX_pos
  have hf_bd : ∀ u ∈ closedBall (0 : ℂ) (3 / 2), ‖f u‖ ≤ M * ‖f 0‖ := by
    intro u hu
    have hu' : ‖u‖ ≤ 3 / 2 := by simpa [mem_cb] using hu
    have hmem4 : s₀ + (sc : ℂ) * u ∈ closedBall s₀ 4 := by
      rw [mem_cb, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsc_pos.le]
      rw [hsc_def]; linarith
    have h1 : ‖f u‖ ≤ A * X ^ A := hAbel d hd χ hχ1 t₀ _ hmem4
    have h2 : A * X ^ A / m₀ ≤ M := by
      have heq : A * X ^ A / m₀ = A / m₀ * X ^ A := by ring
      rw [heq]
      have hpos1 : 0 < A / m₀ * X ^ A := by positivity
      rw [← Real.exp_log hpos1, hM_def, Real.exp_le_exp]
      rw [Real.log_mul (div_pos hA_pos hm₀_pos).ne' (Real.rpow_pos_of_pos (by linarith) A).ne',
        Real.log_rpow (by linarith)]
      have hle1 : Real.log (A / m₀) ≤ |Real.log (A / m₀)| := le_abs_self _
      have hle2 : A + |Real.log (A / m₀)| + 1 ≤ K₁ := le_max_right _ _
      nlinarith [abs_nonneg (Real.log (A / m₀))]
    have h3 : A * X ^ A ≤ M * m₀ := (div_le_iff₀ hm₀_pos).mp h2
    exact h1.trans (h3.trans (mul_le_mul_of_nonneg_left hf0_norm (by positivity)))
  have hfin := zeros_finite f 0 hf_diff.differentiableOn hf0
  let Zf : Finset ℂ := hfin.toFinset
  have hZfs : ∀ x ∈ Zf, ‖x - 0‖ ≤ 5 / 4 := fun x hx => by
    rw [sub_zero]; exact (hfin.mem_toFinset.mp hx).1 |> fun h => by simpa using h
  have hZmem : ∀ z : ℂ, ‖z - 0‖ ≤ 5 / 4 → f z = 0 → z ∈ Zf := fun z hz h0 =>
    hfin.mem_toFinset.mpr ⟨hz, h0⟩
  set n : ℕ := ∑ x ∈ Zf, analyticOrderNatAt f x
  have hn_jensen : (n : ℝ) ≤ (K₁ / cJ) * Real.log X := by
    have hJ := jensen_count_unit f 0 M hM1 hf_diff.differentiableOn hf0 hf_bd Zf hZfs
    rw [hM_def, Real.log_exp] at hJ
    calc (n : ℝ) ≤ K₁ * Real.log X / cJ := hJ
      _ = (K₁ / cJ) * Real.log X := by ring
  obtain ⟨Lu, gu, hgu_diff, hfu_eq, hLu_len, hLu_bd, hLu_cnt, hgu_ne, hgu_bd⟩ :=
    main_ind_exact 0 Zf hZfs n f M (by linarith [hM1]) hf_diff.differentiableOn hf0 hf_bd hZmem rfl
  -- Map back to z-coordinates: z = s₀ + sc * u, u = (z - s₀) / sc
  let L : List ℂ := Lu.map (fun u => s₀ + (sc : ℂ) * u)
  let g : ℂ → ℂ := fun z => ((sc : ℂ) ^ n)⁻¹ * gu ((z - s₀) / (sc : ℂ))
  have hscC : (sc : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsc_pos.ne'
  have hL_len : L.length = n := by simp [L, hLu_len]
  have hprod_map : ∀ z : ℂ, (L.map (fun ρ => z - ρ)).prod =
      (sc : ℂ) ^ n * (Lu.map (fun u => (z - s₀) / (sc : ℂ) - u)).prod := by
    intro z
    rw [← hLu_len]
    dsimp only [L]
    rw [List.map_map]
    clear hgu_diff hfu_eq hLu_len hLu_bd hLu_cnt hgu_ne hgu_bd hL_len
    induction Lu with
    | nil => simp
    | cons u Lu' ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, Function.comp_apply, pow_succ', ih]
      have h1 : z - (s₀ + (sc : ℂ) * u) = (sc : ℂ) * ((z - s₀) / (sc : ℂ) - u) := by
        field_simp [hscC]; ring
      rw [h1]; ring
  have hmap_cb : ∀ {a : ℝ} {z : ℂ}, z ∈ closedBall s₀ (sc * a) →
      (z - s₀) / (sc : ℂ) ∈ closedBall (0 : ℂ) a := by
    intro a z hz
    rw [mem_cb, sub_zero, norm_div, Complex.norm_real, Real.norm_of_nonneg hsc_pos.le,
      div_le_iff₀ hsc_pos]
    rw [mem_cb] at hz; linarith
  refine ⟨L, g, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- DifferentiableOn g on closedBall s₀ (39/10)
    intro z hz
    have hzu : (z - s₀) / (sc : ℂ) ∈ closedBall (0 : ℂ) (3 / 2) :=
      hmap_cb (a := 3 / 2) (by rw [show sc * (3 / 2) = 39 / 10 by norm_num [hsc_def]]; exact hz)
    have hlin : DifferentiableOn ℂ (fun w : ℂ => (w - s₀) / (sc : ℂ)) (closedBall s₀ (39 / 10)) :=
      (differentiableOn_id.sub (differentiableOn_const s₀)).div_const (sc : ℂ)
    have hcomp : DifferentiableWithinAt ℂ (fun w => gu ((w - s₀) / (sc : ℂ))) (closedBall s₀ (39 / 10)) z :=
      (hgu_diff _ hzu).comp z (hlin z hz) fun w hw =>
        hmap_cb (a := 3 / 2) (by rw [show sc * (3 / 2) = 39 / 10 by norm_num [hsc_def]]; exact hw)
    exact (differentiableWithinAt_const _).mul hcomp
  · -- Factorization χ.LFunction z = prod * g z
    intro z
    have hz_eq : s₀ + (sc : ℂ) * ((z - s₀) / (sc : ℂ)) = z := by field_simp [hscC]; ring
    have h1 := hfu_eq ((z - s₀) / (sc : ℂ))
    dsimp only [f] at h1
    rw [hz_eq] at h1
    rw [h1, hprod_map z]
    dsimp only [g]
    have hpow : (sc : ℂ) ^ n ≠ 0 := pow_ne_zero n hscC
    field_simp [hpow]
  · -- Every ρ ∈ L has ‖ρ - s₀‖ ≤ 13/4 and χ.LFunction ρ = 0
    intro ρ hρ
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hρ
    have hu_bd : ‖u‖ ≤ 5 / 4 := by simpa using hLu_bd u hu
    refine ⟨?_, ?_⟩
    · rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsc_pos.le, hsc_def]
      linarith
    · have h1 := hfu_eq u
      dsimp only [f] at h1
      rw [h1]
      have h0 : (0 : ℂ) ∈ Lu.map (fun r => u - r) :=
        List.mem_map.mpr ⟨u, hu, sub_self u⟩
      rw [List.prod_eq_zero h0, zero_mul]
  · -- Multiplicity count
    intro ρ hρ
    set u : ℂ := (ρ - s₀) / (sc : ℂ)
    have hρ_eq : s₀ + (sc : ℂ) * u = ρ := by dsimp only [u]; field_simp [hscC]; ring
    have hu_bd : ‖u - 0‖ ≤ 5 / 4 := by
      rw [sub_zero]; dsimp only [u]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hsc_pos.le, div_le_iff₀ hsc_pos, hsc_def]
      linarith
    have hinj : Function.Injective (fun w : ℂ => s₀ + (sc : ℂ) * w) := fun w₁ w₂ h => by
      have h1 : (sc : ℂ) * w₁ = (sc : ℂ) * w₂ := add_left_cancel h
      exact mul_left_cancel₀ hscC h1
    have hcnt_L : L.count ρ = Lu.count u := by
      rw [← hρ_eq]
      exact List.count_map_of_injective Lu _ hinj u
    rw [hcnt_L, hLu_cnt u hu_bd]
    -- analyticOrderNatAt f u = analyticOrderNatAt χ.LFunction ρ
    have hord_f : analyticOrderAt f u = analyticOrderAt χ.LFunction ρ := by
      have hL_an : AnalyticAt ℂ χ.LFunction ρ :=
        (DirichletCharacter.differentiable_LFunction hχ1).analyticAt ρ
      have hlin_an : AnalyticAt ℂ (fun w : ℂ => s₀ + (sc : ℂ) * w) u := by fun_prop
      have hne_top : analyticOrderAt χ.LFunction ρ ≠ ⊤ := by
        have h0 : analyticOrderAt χ.LFunction s₀ ≠ ⊤ := by
          rw [analyticOrderAt_eq_zero.mpr (Or.inr (by simpa [f] using hf0))]
          exact ENat.zero_ne_top
        exact ((DirichletCharacter.differentiable_LFunction hχ1).differentiableOn.analyticOnNhd
          isOpen_univ).analyticOrderAt_ne_top_of_isPreconnected
          isPreconnected_univ (Set.mem_univ s₀) (Set.mem_univ ρ) h0
      obtain ⟨φ, hφ_an, hφ0, hφ_eq⟩ := (hL_an.analyticOrderAt_ne_top).mp hne_top
      have hcomp_eq : f =ᶠ[nhds u] fun w => (w - u) ^ analyticOrderNatAt χ.LFunction ρ •
          ((sc : ℂ) ^ analyticOrderNatAt χ.LFunction ρ * φ (s₀ + (sc : ℂ) * w)) := by
        have hnhds : Filter.Tendsto (fun w : ℂ => s₀ + (sc : ℂ) * w) (nhds u) (nhds ρ) := by
          rw [← hρ_eq]; exact hlin_an.continuousAt.tendsto
        filter_upwards [hnhds.eventually hφ_eq] with w hw
        dsimp only [f]
        rw [hw]
        have hsub : s₀ + (sc : ℂ) * w - ρ = (sc : ℂ) * (w - u) := by rw [← hρ_eq]; ring
        simp only [hsub, smul_eq_mul, mul_pow]
        ring
      have hφ'_an : AnalyticAt ℂ (fun w => (sc : ℂ) ^ analyticOrderNatAt χ.LFunction ρ *
          φ (s₀ + (sc : ℂ) * w)) u :=
        (analyticAt_const).mul (by
          rw [← hρ_eq] at hφ_an
          exact AnalyticAt.comp (f := fun w : ℂ => s₀ + (sc : ℂ) * w) (g := φ) hφ_an hlin_an)
      have hφ'_ne : (sc : ℂ) ^ analyticOrderNatAt χ.LFunction ρ * φ (s₀ + (sc : ℂ) * u) ≠ 0 := by
        rw [hρ_eq]; exact mul_ne_zero (pow_ne_zero _ hscC) hφ0
      rw [analyticOrderAt_congr hcomp_eq]
      have h1 := analyticOrderAt_mul (f := fun w : ℂ => (w - u) ^ analyticOrderNatAt χ.LFunction ρ)
        (g := fun w => (sc : ℂ) ^ analyticOrderNatAt χ.LFunction ρ * φ (s₀ + (sc : ℂ) * w))
        (by fun_prop) hφ'_an
      change analyticOrderAt ((fun w : ℂ => (w - u) ^ analyticOrderNatAt χ.LFunction ρ) *
        (fun w => (sc : ℂ) ^ analyticOrderNatAt χ.LFunction ρ * φ (s₀ + (sc : ℂ) * w))) u = _
      have hzero : analyticOrderAt
          (fun w => (sc : ℂ) ^ analyticOrderNatAt χ.LFunction ρ * φ (s₀ + (sc : ℂ) * w)) u = 0 :=
        analyticOrderAt_eq_zero.mpr (Or.inr hφ'_ne)
      rw [h1, hzero, add_zero]
      have hpow_ord : analyticOrderAt (fun w : ℂ => (w - u) ^ analyticOrderNatAt χ.LFunction ρ) u =
          analyticOrderNatAt χ.LFunction ρ := by
        generalize analyticOrderNatAt χ.LFunction ρ = k
        induction k with
        | zero => simp [analyticOrderAt_eq_zero]
        | succ m ih =>
          have heq : (fun w : ℂ => (w - u) ^ (m + 1)) = (fun w : ℂ => (w - u) ^ m) * (fun w : ℂ => w - u) := by
            funext w; simp [pow_succ]
          have hmul := analyticOrderAt_mul
            (by fun_prop : AnalyticAt ℂ (fun w : ℂ => (w - u) ^ m) u)
            (by fun_prop : AnalyticAt ℂ (fun w : ℂ => w - u) u)
          rw [heq, hmul, ih]
          simp
      rw [hpow_ord, analyticOrderNatAt, ENat.natCast_toNat hne_top]
    simp only [analyticOrderNatAt, hord_f]
  · -- Length bound
    rw [hL_len]
    exact hn_jensen.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hlogX_pos.le)
  · -- g zero-free on closedBall s₀ (13/4)
    intro z hz
    dsimp only [g]
    have hzu : (z - s₀) / (sc : ℂ) ∈ closedBall (0 : ℂ) (5 / 4) :=
      hmap_cb (a := 5 / 4) (by rw [show sc * (5 / 4) = 13 / 4 by norm_num [hsc_def]]; exact hz)
    exact mul_ne_zero (inv_ne_zero (pow_ne_zero n hscC)) (hgu_ne _ hzu)
  · -- ‖deriv g z / g z‖ ≤ C_L * log X on closedBall s₀ (13/5)
    intro z hz
    set u : ℂ := (z - s₀) / (sc : ℂ) with hu_def
    have hu_cb : u ∈ closedBall (0 : ℂ) 1 :=
      hmap_cb (a := 1) (by rw [show sc * 1 = 13 / 5 by norm_num [hsc_def]]; exact hz)
    set K : ℝ := (K₁ + (K₁ / cJ) * Real.log 5) * Real.log X
    have hK_pos : 0 < K := by
      have : 0 < Real.log 5 := Real.log_pos (by norm_num)
      positivity
    have hgu_exp : ∀ w ∈ closedBall (0 : ℂ) (5 / 4), ‖gu w‖ ≤ Real.exp K * ‖gu 0‖ := by
      intro w hw
      have h1 := hgu_bd w (closedBall_subset_closedBall (by norm_num) hw)
      have h2 : M * 5 ^ n ≤ Real.exp K := by
        have hpos : 0 < M * 5 ^ n := by positivity
        rw [← Real.exp_log hpos, Real.exp_le_exp, Real.log_mul (by positivity) (by positivity),
          hM_def, Real.log_exp, Real.log_pow]
        dsimp only [K]
        nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 5)]
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
    have hgu_logd := norm_logDeriv_zero_free gu 0 K hK_pos hgu_diff hgu_ne hgu_exp u hu_cb
    -- Relate deriv g z / g z = (1 / sc) * (deriv gu u / gu u)
    have hgu_at : DifferentiableAt ℂ gu u := by
      have hopen : IsOpen (ball (0 : ℂ) (3 / 2)) := isOpen_ball
      exact (hgu_diff.mono ball_subset_closedBall).differentiableAt
        (hopen.mem_nhds (closedBall_subset_ball (by norm_num) hu_cb))
    have hg_der : HasDerivAt g (((sc : ℂ) ^ n)⁻¹ * (deriv gu u * (sc : ℂ)⁻¹)) z := by
      have hlin : HasDerivAt (fun w : ℂ => (w - s₀) / (sc : ℂ)) (sc : ℂ)⁻¹ z := by
        simpa [one_div] using ((hasDerivAt_id z).sub_const s₀).div_const (sc : ℂ)
      have hcomp := hgu_at.hasDerivAt.comp z hlin
      exact hcomp.const_mul (((sc : ℂ) ^ n)⁻¹)
    have hlog_eq : deriv g z / g z = (sc : ℂ)⁻¹ * (deriv gu u / gu u) := by
      rw [hg_der.deriv]
      dsimp only [g]
      rw [← hu_def]
      have hpow : ((sc : ℂ) ^ n)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero n hscC)
      have hgu0 : gu u ≠ 0 := hgu_ne u (closedBall_subset_closedBall (by norm_num) hu_cb)
      field_simp [hpow, hgu0, hscC]
    rw [hlog_eq, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hsc_pos.le]
    calc sc⁻¹ * ‖deriv gu u / gu u‖
        ≤ sc⁻¹ * (144 * K) := mul_le_mul_of_nonneg_left hgu_logd (inv_nonneg.mpr hsc_pos.le)
      _ = (144 * (K₁ + (K₁ / cJ) * Real.log 5) / (13 / 5)) * Real.log X := by
          dsimp only [K, sc]; ring
      _ ≤ C_L * Real.log X := mul_le_mul_of_nonneg_right (le_max_right _ _) hlogX_pos.le

end LandauDecomp

namespace RectResidue

open Complex Metric Filter Real Finset Function
open scoped Topology BigOperators

/-- Contour integral of a function around the boundary of `[a, b] × [c, d]`. -/
noncomputable def rectInt (f : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  (((∫ x in a..b, f ((x : ℂ) + (c : ℂ) * I)) - (∫ x in a..b, f ((x : ℂ) + (d : ℂ) * I))) +
    I * (∫ y in c..d, f ((b : ℂ) + (y : ℂ) * I))) -
    I * (∫ y in c..d, f ((a : ℂ) + (y : ℂ) * I))

private lemma rectInt_congr {f₁ f₂ : ℂ → ℂ} {a b c d : ℝ}
    (hb : ∀ x ∈ Set.uIcc a b, f₁ ((x : ℂ) + (c : ℂ) * I) = f₂ ((x : ℂ) + (c : ℂ) * I))
    (ht : ∀ x ∈ Set.uIcc a b, f₁ ((x : ℂ) + (d : ℂ) * I) = f₂ ((x : ℂ) + (d : ℂ) * I))
    (hr : ∀ y ∈ Set.uIcc c d, f₁ ((b : ℂ) + (y : ℂ) * I) = f₂ ((b : ℂ) + (y : ℂ) * I))
    (hl : ∀ y ∈ Set.uIcc c d, f₁ ((a : ℂ) + (y : ℂ) * I) = f₂ ((a : ℂ) + (y : ℂ) * I)) :
    rectInt f₁ a b c d = rectInt f₂ a b c d := by
  dsimp only [rectInt]
  rw [intervalIntegral.integral_congr hb, intervalIntegral.integral_congr ht,
    intervalIntegral.integral_congr hr, intervalIntegral.integral_congr hl]

private lemma rectInt_sub {f₁ f₂ : ℂ → ℂ} {a b c d : ℝ}
    (hf₁_b : ContinuousOn (fun x : ℝ => f₁ ((x : ℂ) + (c : ℂ) * I)) (Set.uIcc a b))
    (hf₁_t : ContinuousOn (fun x : ℝ => f₁ ((x : ℂ) + (d : ℂ) * I)) (Set.uIcc a b))
    (hf₁_r : ContinuousOn (fun y : ℝ => f₁ ((b : ℂ) + (y : ℂ) * I)) (Set.uIcc c d))
    (hf₁_l : ContinuousOn (fun y : ℝ => f₁ ((a : ℂ) + (y : ℂ) * I)) (Set.uIcc c d))
    (hf₂_b : ContinuousOn (fun x : ℝ => f₂ ((x : ℂ) + (c : ℂ) * I)) (Set.uIcc a b))
    (hf₂_t : ContinuousOn (fun x : ℝ => f₂ ((x : ℂ) + (d : ℂ) * I)) (Set.uIcc a b))
    (hf₂_r : ContinuousOn (fun y : ℝ => f₂ ((b : ℂ) + (y : ℂ) * I)) (Set.uIcc c d))
    (hf₂_l : ContinuousOn (fun y : ℝ => f₂ ((a : ℂ) + (y : ℂ) * I)) (Set.uIcc c d)) :
    rectInt (fun s => f₁ s - f₂ s) a b c d = rectInt f₁ a b c d - rectInt f₂ a b c d := by
  dsimp only [rectInt]
  rw [intervalIntegral.integral_sub hf₁_b.intervalIntegrable hf₂_b.intervalIntegrable,
    intervalIntegral.integral_sub hf₁_t.intervalIntegrable hf₂_t.intervalIntegrable,
    intervalIntegral.integral_sub hf₁_r.intervalIntegrable hf₂_r.intervalIntegrable,
    intervalIntegral.integral_sub hf₁_l.intervalIntegrable hf₂_l.intervalIntegrable]
  ring

private lemma rectInt_add {f₁ f₂ : ℂ → ℂ} {a b c d : ℝ}
    (hf₁_b : ContinuousOn (fun x : ℝ => f₁ ((x : ℂ) + (c : ℂ) * I)) (Set.uIcc a b))
    (hf₁_t : ContinuousOn (fun x : ℝ => f₁ ((x : ℂ) + (d : ℂ) * I)) (Set.uIcc a b))
    (hf₁_r : ContinuousOn (fun y : ℝ => f₁ ((b : ℂ) + (y : ℂ) * I)) (Set.uIcc c d))
    (hf₁_l : ContinuousOn (fun y : ℝ => f₁ ((a : ℂ) + (y : ℂ) * I)) (Set.uIcc c d))
    (hf₂_b : ContinuousOn (fun x : ℝ => f₂ ((x : ℂ) + (c : ℂ) * I)) (Set.uIcc a b))
    (hf₂_t : ContinuousOn (fun x : ℝ => f₂ ((x : ℂ) + (d : ℂ) * I)) (Set.uIcc a b))
    (hf₂_r : ContinuousOn (fun y : ℝ => f₂ ((b : ℂ) + (y : ℂ) * I)) (Set.uIcc c d))
    (hf₂_l : ContinuousOn (fun y : ℝ => f₂ ((a : ℂ) + (y : ℂ) * I)) (Set.uIcc c d)) :
    rectInt (fun s => f₁ s + f₂ s) a b c d = rectInt f₁ a b c d + rectInt f₂ a b c d := by
  dsimp only [rectInt]
  rw [intervalIntegral.integral_add hf₁_b.intervalIntegrable hf₂_b.intervalIntegrable,
    intervalIntegral.integral_add hf₁_t.intervalIntegrable hf₂_t.intervalIntegrable,
    intervalIntegral.integral_add hf₁_r.intervalIntegrable hf₂_r.intervalIntegrable,
    intervalIntegral.integral_add hf₁_l.intervalIntegrable hf₂_l.intervalIntegrable]
  ring

private lemma rectInt_const_mul (k : ℂ) (f : ℂ → ℂ) (a b c d : ℝ) :
    rectInt (fun s => k * f s) a b c d = k * rectInt f a b c d := by
  dsimp only [rectInt]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

private lemma rectInt_multiset_sum (M : Multiset ℂ) (coeff : ℂ → ℂ) (a b c d : ℝ)
    (hM : ∀ w ∈ M, a < w.re ∧ w.re < b ∧ c < w.im ∧ w.im < d) :
    rectInt (fun s => (M.map (fun w => coeff w * (s - w)⁻¹)).sum) a b c d =
      (2 * (Real.pi : ℂ) * I) * (M.map coeff).sum := by
  induction M using Multiset.induction_on with
  | empty =>
    simp [rectInt]
  | cons w M' ih =>
    have hw := hM w (Multiset.mem_cons_self w M')
    have hM' : ∀ r ∈ M', a < r.re ∧ r.re < b ∧ c < r.im ∧ r.im < d :=
      fun r hr => hM r (Multiset.mem_cons_of_mem hr)
    have hne_side : ∀ r : ℂ, a < r.re → r.re < b → c < r.im → r.im < d →
        (∀ x : ℝ, (x : ℂ) + (c : ℂ) * I - r ≠ 0) ∧
        (∀ x : ℝ, (x : ℂ) + (d : ℂ) * I - r ≠ 0) ∧
        (∀ y : ℝ, (b : ℂ) + (y : ℂ) * I - r ≠ 0) ∧
        (∀ y : ℝ, (a : ℂ) + (y : ℂ) * I - r ≠ 0) := by
      intro r h1 h2 h3 h4
      refine ⟨fun x h => h3.ne (by have := congrArg Complex.im h; simp at this; linarith),
        fun x h => h4.ne' (by have := congrArg Complex.im h; simp at this; linarith),
        fun y h => h2.ne' (by have := congrArg Complex.re h; simp at this; linarith),
        fun y h => h1.ne (by have := congrArg Complex.re h; simp at this; linarith)⟩
    have hcont_one : ∀ r : ℂ, a < r.re → r.re < b → c < r.im → r.im < d →
        ContinuousOn (fun x : ℝ => coeff r * ((x : ℂ) + (c : ℂ) * I - r)⁻¹) (Set.uIcc a b) ∧
        ContinuousOn (fun x : ℝ => coeff r * ((x : ℂ) + (d : ℂ) * I - r)⁻¹) (Set.uIcc a b) ∧
        ContinuousOn (fun y : ℝ => coeff r * ((b : ℂ) + (y : ℂ) * I - r)⁻¹) (Set.uIcc c d) ∧
        ContinuousOn (fun y : ℝ => coeff r * ((a : ℂ) + (y : ℂ) * I - r)⁻¹) (Set.uIcc c d) := by
      intro r h1 h2 h3 h4
      obtain ⟨hb, ht, hr, hl⟩ := hne_side r h1 h2 h3 h4
      refine ⟨fun x _ => (continuousAt_const.mul (((Complex.continuous_ofReal.continuousAt.add
          continuousAt_const).sub continuousAt_const).inv₀ (hb x))).continuousWithinAt,
        fun x _ => (continuousAt_const.mul (((Complex.continuous_ofReal.continuousAt.add
          continuousAt_const).sub continuousAt_const).inv₀ (ht x))).continuousWithinAt,
        fun y _ => (continuousAt_const.mul (((continuousAt_const.add
          (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)).sub
          continuousAt_const).inv₀ (hr y))).continuousWithinAt,
        fun y _ => (continuousAt_const.mul (((continuousAt_const.add
          (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)).sub
          continuousAt_const).inv₀ (hl y))).continuousWithinAt⟩
    have hcont_ms : ∀ N : Multiset ℂ, (∀ r ∈ N, a < r.re ∧ r.re < b ∧ c < r.im ∧ r.im < d) →
        ContinuousOn (fun x : ℝ => (N.map (fun r => coeff r * ((x : ℂ) + (c : ℂ) * I - r)⁻¹)).sum) (Set.uIcc a b) ∧
        ContinuousOn (fun x : ℝ => (N.map (fun r => coeff r * ((x : ℂ) + (d : ℂ) * I - r)⁻¹)).sum) (Set.uIcc a b) ∧
        ContinuousOn (fun y : ℝ => (N.map (fun r => coeff r * ((b : ℂ) + (y : ℂ) * I - r)⁻¹)).sum) (Set.uIcc c d) ∧
        ContinuousOn (fun y : ℝ => (N.map (fun r => coeff r * ((a : ℂ) + (y : ℂ) * I - r)⁻¹)).sum) (Set.uIcc c d) := by
      intro N
      induction N using Multiset.induction_on with
      | empty => intro _; simp [continuousOn_const]
      | cons r N' ihN =>
        intro hN
        obtain ⟨hr1, hr2, hr3, hr4⟩ := hN r (Multiset.mem_cons_self r N')
        obtain ⟨c1, c2, c3, c4⟩ := hcont_one r hr1 hr2 hr3 hr4
        obtain ⟨d1, d2, d3, d4⟩ := ihN (fun q hq => hN q (Multiset.mem_cons_of_mem hq))
        simp only [Multiset.map_cons, Multiset.sum_cons]
        exact ⟨c1.add d1, c2.add d2, c3.add d3, c4.add d4⟩
    obtain ⟨c1, c2, c3, c4⟩ := hcont_one w hw.1 hw.2.1 hw.2.2.1 hw.2.2.2
    obtain ⟨d1, d2, d3, d4⟩ := hcont_ms M' hM'
    simp only [Multiset.map_cons, Multiset.sum_cons]
    have hr : rectInt (fun s => (s - w)⁻¹) a b c d = 2 * (Real.pi : ℂ) * I :=
      ContourCore.rect_integral_inv_sub a b c d w hw.1 hw.2.1 hw.2.2.1 hw.2.2.2
    rw [rectInt_add c1 c2 c3 c4 d1 d2 d3 d4, ih hM', rectInt_const_mul, hr]
    ring

private lemma hasDerivAt_tendsto_div {f : ℂ → ℂ} {f' z₀ : ℂ} (h : HasDerivAt f f' z₀) :
    Tendsto (fun s : ℂ => (f s - f z₀) * (s - z₀)⁻¹) (nhdsWithin z₀ {z₀}ᶜ) (𝓝 f') := by
  have h1 := hasDerivAt_iff_tendsto_slope.mp h
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp [slope, vsub_eq_sub, smul_eq_mul, mul_comm]

set_option maxHeartbeats 800000 in
/-- Exact rectangle residue identity for `-(L'/L)(s) * y^s / s` on `[-1/2, c] × [-T_neg, T_pos]`. -/
lemma perron_rect_residue {d : ℕ} [NeZero d] (hd : 2 < d)
    (χ : DirichletCharacter ℂ d) (hprim : χ.IsPrimitive)
    (y c T_pos T_neg : ℝ) (hy : 2 ≤ y) (hc : 1 < c) (hTp : 0 < T_pos) (hTn : 0 < T_neg)
    (hno_top : ∀ σ : ℝ, -1 / 2 ≤ σ → σ ≤ c → χ.LFunction ((σ : ℂ) + (T_pos : ℂ) * I) ≠ 0)
    (hno_bot : ∀ σ : ℝ, -1 / 2 ≤ σ → σ ≤ c → χ.LFunction ((σ : ℂ) + ((-T_neg : ℝ) : ℂ) * I) ≠ 0) :
    let g : ℂ → ℂ := fun s => -(deriv χ.LFunction s / χ.LFunction s) * (y : ℂ) ^ s / s
    let res0 : ℂ := if χ.Odd then -(deriv χ.LFunction 0 / χ.LFunction 0)
      else -((Real.log y : ℂ) + deriv (dslope χ.LFunction 0) 0 / deriv χ.LFunction 0)
    ∃ Z : Multiset ℂ,
      (∀ ρ ∈ Z, χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ -T_neg < ρ.im ∧ ρ.im < T_pos) ∧
      (∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → -T_neg < ρ.im → ρ.im < T_pos →
        Z.count ρ = analyticOrderNatAt χ.LFunction ρ) ∧
      (∀ ρ : ℂ, (Z.count ρ : ℕ∞) ≤ analyticOrderAt χ.LFunction ρ) ∧
      (((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t in (-T_neg)..T_pos, g ((c : ℂ) + (t : ℂ) * I)) +
        (Z.map fun ρ => (y : ℂ) ^ ρ / ρ).sum -
        (((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t in (-T_neg)..T_pos, g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) =
        res0 + ((1 / (2 * Real.pi) : ℝ) : ℂ) * I *
          ((∫ σ in (-1 / 2 : ℝ)..c, g ((σ : ℂ) + ((-T_neg : ℝ) : ℂ) * I)) -
           (∫ σ in (-1 / 2 : ℝ)..c, g ((σ : ℂ) + (T_pos : ℂ) * I))) := by
  intro g res0
  have hχ1 : χ ≠ 1 := by
    rintro rfl
    rw [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_one] at hprim
    omega
  have hL_diff : Differentiable ℂ χ.LFunction := DirichletCharacter.differentiable_LFunction hχ1
  have hL_an : AnalyticOnNhd ℂ χ.LFunction Set.univ :=
    hL_diff.differentiableOn.analyticOnNhd isOpen_univ
  have hL2_ne : χ.LFunction 2 ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) (by norm_num)
  have hord_ne_top : ∀ w : ℂ, analyticOrderAt χ.LFunction w ≠ ⊤ := fun w =>
    hL_an.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (Set.mem_univ 2) (Set.mem_univ w)
      (by rw [analyticOrderAt_eq_zero.mpr (Or.inr hL2_ne)]; exact ENat.zero_ne_top)
  -- Rectangle set
  let R_set : Set ℂ := Set.uIcc (-1 / 2 : ℝ) c ×ℂ Set.uIcc (-T_neg) T_pos
  have hR_compact : IsCompact R_set :=
    (isCompact_uIcc.reProdIm isCompact_uIcc)
  have hR_zeros_fin : {z ∈ R_set | χ.LFunction z = 0}.Finite := by
    by_contra hinf
    obtain ⟨x, _, hx⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hR_compact (fun _ h => h.1)
    have hfr : ∃ᶠ z in nhdsWithin x {x}ᶜ, χ.LFunction z = 0 := by
      rw [accPt_iff_frequently_nhdsNE] at hx; exact hx.mono fun z hz => hz.2
    exact hL2_ne (hL_an.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
      (Set.mem_univ x) hfr (Set.mem_univ 2))
  -- Any zero of L in R_set is either 0 or in (0, 1) × (-T_neg, T_pos)
  have hzero_loc : ∀ z ∈ R_set, χ.LFunction z = 0 →
      z = 0 ∨ (0 < z.re ∧ z.re < 1 ∧ -T_neg < z.im ∧ z.im < T_pos) := by
    intro z hz hLz
    have hz_re : -1 / 2 ≤ z.re ∧ z.re ≤ c := by
      have := hz.1; rw [Set.uIcc_of_le (by linarith)] at this; exact this
    have hz_im : -T_neg ≤ z.im ∧ z.im ≤ T_pos := by
      have := hz.2; rw [Set.uIcc_of_le (by linarith)] at this; exact this
    by_cases hz0 : z = 0
    · exact Or.inl hz0
    · right
      have hlt1 : z.re < 1 := by
        by_contra hge; push Not at hge
        exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) hge hLz
      have hgt0 : 0 < z.re := by
        by_contra hle; push Not at hle
        exact ContourCore.LFunction_ne_zero_of_re_le_zero hd χ hprim z hle (by linarith) hz0 hLz
      have him_lt : z.im < T_pos := by
        refine lt_of_le_of_ne hz_im.2 fun heq => hno_top z.re hz_re.1 hz_re.2 ?_
        have : (z.re : ℂ) + (T_pos : ℂ) * I = z := by rw [← heq]; exact Complex.re_add_im z
        rwa [this]
      have him_gt : -T_neg < z.im := by
        refine lt_of_le_of_ne hz_im.1 fun heq => hno_bot z.re hz_re.1 hz_re.2 ?_
        have : (z.re : ℂ) + ((-T_neg : ℝ) : ℂ) * I = z := by rw [heq]; exact Complex.re_add_im z
        rwa [this]
      exact ⟨hgt0, hlt1, him_gt, him_lt⟩
  let Z_fin : Finset ℂ := hR_zeros_fin.toFinset.filter (fun z => z ≠ 0)
  have hZfin_iff : ∀ ρ : ℂ, ρ ∈ Z_fin ↔
      χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ -T_neg < ρ.im ∧ ρ.im < T_pos := by
    intro ρ
    simp only [Z_fin, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
    constructor
    · rintro ⟨⟨hR, hL0⟩, hne0⟩
      exact ⟨hL0, (hzero_loc ρ hR hL0).resolve_left hne0⟩
    · rintro ⟨hL0, h1, h2, h3, h4⟩
      refine ⟨⟨⟨?_, ?_⟩, hL0⟩, fun h => by rw [h] at h1; simp at h1⟩
      · rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith, by linarith⟩
      · rw [Set.uIcc_of_le (by linarith)]; exact ⟨h3.le, h4.le⟩
  let Z : Multiset ℂ := Z_fin.val.bind (fun ρ => Multiset.replicate (analyticOrderNatAt χ.LFunction ρ) ρ)
  have hZ_count : ∀ ρ : ℂ, Z.count ρ =
      if ρ ∈ Z_fin then analyticOrderNatAt χ.LFunction ρ else 0 := by
    intro ρ
    dsimp only [Z]
    rw [Multiset.count_bind]
    have hmap : (Z_fin.val.map (fun r => (Multiset.replicate (analyticOrderNatAt χ.LFunction r) r).count ρ)).sum =
        ∑ r ∈ Z_fin, if r = ρ then analyticOrderNatAt χ.LFunction r else 0 := by
      change ∑ r ∈ Z_fin, (Multiset.replicate (analyticOrderNatAt χ.LFunction r) r).count ρ = _
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Multiset.count_replicate]
    rw [hmap, Finset.sum_ite_eq']
  have hZ_mem : ∀ ρ ∈ Z, χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ -T_neg < ρ.im ∧ ρ.im < T_pos := by
    intro ρ hρ
    have hcpos : 0 < Z.count ρ := Multiset.count_pos.mpr hρ
    rw [hZ_count] at hcpos
    split_ifs at hcpos with h
    · exact (hZfin_iff ρ).mp h
    · omega
  have hZ_cnt_in : ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → -T_neg < ρ.im → ρ.im < T_pos →
      Z.count ρ = analyticOrderNatAt χ.LFunction ρ := by
    intro ρ h1 h2 h3 h4
    rw [hZ_count]
    split_ifs with h
    · rfl
    · have hne0 : χ.LFunction ρ ≠ 0 := fun h0 => h ((hZfin_iff ρ).mpr ⟨h0, h1, h2, h3, h4⟩)
      rw [analyticOrderNatAt, analyticOrderAt_eq_zero.mpr (Or.inr hne0)]
      simp
  have hZ_cnt_le : ∀ ρ : ℂ, (Z.count ρ : ℕ∞) ≤ analyticOrderAt χ.LFunction ρ := by
    intro ρ
    rw [hZ_count]
    split_ifs with h
    · rw [analyticOrderNatAt, ENat.natCast_toNat (hord_ne_top ρ)]
    · exact bot_le
  -- Principal parts and pole-subtracted function
  let dbl0 : ℂ := if χ.Odd then 0 else -1
  let P_sum : ℂ → ℂ := fun s =>
    (Z.map (fun ρ => (-(y : ℂ) ^ ρ / ρ) * (s - ρ)⁻¹)).sum + res0 * s⁻¹ + dbl0 * (s ^ 2)⁻¹
  let F₀ : ℂ → ℂ := fun s => g s - P_sum s
  let S_poles : Finset ℂ := insert 0 Z_fin
  have hS_in_open : ∀ w ∈ S_poles, -1 / 2 < w.re ∧ w.re < c ∧ -T_neg < w.im ∧ w.im < T_pos := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · simp; exact ⟨by norm_num, by linarith, hTn, hTp⟩
    · obtain ⟨_, h1, h2, h3, h4⟩ := (hZfin_iff w).mp hw'
      exact ⟨by linarith, by linarith, h3, h4⟩
  have hL_ne_off : ∀ s ∈ R_set, s ∉ S_poles → χ.LFunction s ≠ 0 ∧ s ≠ 0 := by
    intro s hs hs_not
    have hs0 : s ≠ 0 := fun h => hs_not (h ▸ Finset.mem_insert_self 0 Z_fin)
    refine ⟨fun hL0 => ?_, hs0⟩
    have hloc := (hzero_loc s hs hL0).resolve_left hs0
    exact hs_not (Finset.mem_insert_of_mem ((hZfin_iff s).mpr ⟨hL0, hloc⟩))
  have hF₀_diff_off : ∀ s ∈ R_set, s ∉ S_poles → DifferentiableAt ℂ F₀ s := by
    intro s hs hs_not
    obtain ⟨hLs, hs0⟩ := hL_ne_off s hs hs_not
    have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have hg_d : DifferentiableAt ℂ g s := by
      dsimp only [g]
      have h1 : DifferentiableAt ℂ (fun w => -(deriv χ.LFunction w / χ.LFunction w)) s :=
        ((hL_an s (Set.mem_univ s)).deriv.differentiableAt.div (hL_diff s) hLs).neg
      have h2 : DifferentiableAt ℂ (fun w : ℂ => (y : ℂ) ^ w) s :=
        differentiableAt_id.const_cpow (Or.inl hy0)
      exact (h1.mul h2).div differentiableAt_id hs0
    have hZ_d : DifferentiableAt ℂ (fun w => (Z.map (fun ρ => (-(y : ℂ) ^ ρ / ρ) * (w - ρ)⁻¹)).sum) s := by
      have hneZ : ∀ ρ ∈ Z, s ≠ ρ := fun ρ hρ heq => by
        subst heq
        exact hs_not (Finset.mem_insert_of_mem ((hZfin_iff s).mpr (hZ_mem s hρ)))
      revert hneZ
      induction Z using Multiset.induction_on with
      | empty => intro _; exact differentiableAt_const 0
      | cons ρ M' ih =>
        intro hne
        simp only [Multiset.map_cons, Multiset.sum_cons]
        have h1 : DifferentiableAt ℂ (fun w => (-(y : ℂ) ^ ρ / ρ) * (w - ρ)⁻¹) s :=
          differentiableAt_const _ |>.mul
            ((differentiableAt_id.sub_const ρ).inv (sub_ne_zero.mpr (hne ρ (Multiset.mem_cons_self ρ M'))))
        exact h1.add (ih fun r hr => hne r (Multiset.mem_cons_of_mem hr))
    have hP_d : DifferentiableAt ℂ P_sum s :=
      (hZ_d.add ((differentiableAt_const _).mul (differentiableAt_id.inv hs0))).add
        ((differentiableAt_const _).mul ((differentiableAt_id.pow 2).inv (pow_ne_zero 2 hs0)))
    exact hg_d.sub hP_d
  -- Existence of finite limits at every pole w ∈ S_poles
  have hlim_poles : ∀ w ∈ S_poles, ∃ L_w : ℂ, Tendsto F₀ (nhdsWithin w {w}ᶜ) (𝓝 L_w) := by
    intro w hw
    have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have hyp_diff : Differentiable ℂ (fun s : ℂ => (y : ℂ) ^ s) := fun s =>
      differentiableAt_id.const_cpow (Or.inl hy0)
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · -- Pole at w = 0
      have hZ_cont : ContinuousAt (fun s => (Z.map (fun ρ => (-(y : ℂ) ^ ρ / ρ) * (s - ρ)⁻¹)).sum) 0 := by
        have h0_not : ∀ ρ ∈ Z, (0 : ℂ) ≠ ρ := fun ρ hρ h => by
          have := (hZ_mem ρ hρ).2.1; rw [← h] at this; simp at this
        revert h0_not
        induction Z using Multiset.induction_on with
        | empty => intro _; simp; exact continuousAt_const
        | cons ρ M' ih =>
          intro hne
          simp only [Multiset.map_cons, Multiset.sum_cons]
          have h1 : ContinuousAt (fun s => (-(y : ℂ) ^ ρ / ρ) * (s - ρ)⁻¹) 0 :=
            continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).inv₀
              (sub_ne_zero.mpr (hne ρ (Multiset.mem_cons_self ρ M'))))
          exact h1.add (ih fun r hr => hne r (Multiset.mem_cons_of_mem hr))
      rcases χ.even_or_odd with he | ho
      · -- Even character: simple zero at 0
        obtain ⟨hL0_eq, hL0_der⟩ := (ContourCore.LFunction_order_at_zero hd χ hprim).2 he
        have hnot_odd : ¬ χ.Odd := fun ho => (ContourCore.LFunction_order_at_zero hd χ hprim).1 ho hL0_eq
        let φ : ℂ → ℂ := dslope χ.LFunction 0
        have hφ_diff : Differentiable ℂ φ := by
          have := (Complex.differentiableOn_dslope (s := Set.univ) (c := 0) Filter.univ_mem).mpr
            hL_diff.differentiableOn
          exact differentiableOn_univ.mp this
        have hφ0 : φ 0 ≠ 0 := by dsimp only [φ]; rwa [dslope_same]
        have hL_fac : ∀ s : ℂ, χ.LFunction s = s * φ s := fun s => by
          have := sub_smul_dslope χ.LFunction 0 s
          rw [sub_zero, hL0_eq, sub_zero, smul_eq_mul] at this
          exact this.symm
        let e1 : ℂ → ℂ := dslope (fun z : ℂ => (y : ℂ) ^ z) 0
        have he1_diff : Differentiable ℂ e1 :=
          differentiableOn_univ.mp ((Complex.differentiableOn_dslope Filter.univ_mem).mpr
            hyp_diff.differentiableOn)
        have he1_0 : e1 0 = (Real.log y : ℂ) := by
          dsimp only [e1]
          rw [dslope_same]
          have hd_y : HasDerivAt (fun z : ℂ => (y : ℂ) ^ z) ((y : ℂ) ^ (0 : ℂ) * Complex.log (y : ℂ)) 0 := by
            simpa using (hasDerivAt_id 0).const_cpow (Or.inl hy0)
          rw [hd_y.deriv, Complex.cpow_zero, one_mul, Complex.ofReal_log (by linarith)]
        let q : ℂ → ℂ := fun s => (deriv φ s / φ s) * (y : ℂ) ^ s
        have hq_diff : DifferentiableAt ℂ q 0 :=
          ((hφ_diff.analyticAt 0).deriv.differentiableAt.div (hφ_diff 0) hφ0).mul (hyp_diff 0)
        have hq0 : q 0 = deriv φ 0 / deriv χ.LFunction 0 := by
          simp [q, φ, dslope_same]
        have hlim1 : Tendsto (fun s : ℂ => -((e1 s - e1 0) * s⁻¹)) (nhdsWithin 0 {0}ᶜ)
            (𝓝 (-deriv e1 0)) := by
          simpa [sub_zero] using (hasDerivAt_tendsto_div (he1_diff 0).hasDerivAt).neg
        have hlim2 : Tendsto (fun s : ℂ => -((q s - q 0) * s⁻¹)) (nhdsWithin 0 {0}ᶜ)
            (𝓝 (-deriv q 0)) := by
          simpa [sub_zero] using (hasDerivAt_tendsto_div hq_diff.hasDerivAt).neg
        have hlim_all := (hlim1.add hlim2).sub (hZ_cont.tendsto.mono_left nhdsWithin_le_nhds)
        refine ⟨-deriv e1 0 + -deriv q 0 - (Z.map (fun ρ => (-(y : ℂ) ^ ρ / ρ) * (0 - ρ)⁻¹)).sum, ?_⟩
        refine hlim_all.congr' ?_
        have hφ_ne_ev : ∀ᶠ s in nhds (0 : ℂ), φ s ≠ 0 :=
          (hφ_diff 0).continuousAt.eventually_ne hφ0
        filter_upwards [nhdsWithin_le_nhds hφ_ne_ev, self_mem_nhdsWithin] with s hφs hs0
        have hs0' : s ≠ 0 := hs0
        have hL_der_s : deriv χ.LFunction s = φ s + s * deriv φ s := by
          have hd1 : HasDerivAt (fun w => w * φ w) (1 * φ s + s * deriv φ s) s :=
            (hasDerivAt_id s).mul (hφ_diff s).hasDerivAt
          have : deriv χ.LFunction s = deriv (fun w => w * φ w) s := by
            congr 1; funext w; exact hL_fac w
          rw [this, hd1.deriv, one_mul]
        have hlogd : deriv χ.LFunction s / χ.LFunction s = s⁻¹ + deriv φ s / φ s := by
          rw [hL_der_s, hL_fac s]
          field_simp [hs0', hφs]
        have he1_s : e1 s = ((y : ℂ) ^ s - 1) * s⁻¹ := by
          dsimp only [e1]
          rw [dslope_of_ne _ hs0', slope, vsub_eq_sub, sub_zero, Complex.cpow_zero, smul_eq_mul, mul_comm]
        dsimp only [F₀, P_sum, g, res0, dbl0]
        simp only [hnot_odd, ↓reduceIte]
        rw [hlogd, he1_s, he1_0, hq0]
        dsimp only [q, φ]
        field_simp [hs0', hφs]
        ring
      · -- Odd character: L(0) ≠ 0, simple pole of g at 0
        have hL0 : χ.LFunction 0 ≠ 0 := (ContourCore.LFunction_order_at_zero hd χ hprim).1 ho
        let q : ℂ → ℂ := fun s => -(deriv χ.LFunction s / χ.LFunction s) * (y : ℂ) ^ s
        have hq_diff : DifferentiableAt ℂ q 0 :=
          (((hL_an 0 (Set.mem_univ 0)).deriv.differentiableAt.div (hL_diff 0) hL0).neg).mul (hyp_diff 0)
        have hq0 : q 0 = res0 := by simp [q, res0, ho]
        have hlim1 : Tendsto (fun s : ℂ => (q s - q 0) * s⁻¹) (nhdsWithin 0 {0}ᶜ) (𝓝 (deriv q 0)) := by
          simpa [sub_zero] using hasDerivAt_tendsto_div hq_diff.hasDerivAt
        have hlim_all := hlim1.sub (hZ_cont.tendsto.mono_left nhdsWithin_le_nhds)
        refine ⟨deriv q 0 - (Z.map (fun ρ => (-(y : ℂ) ^ ρ / ρ) * (0 - ρ)⁻¹)).sum, ?_⟩
        refine hlim_all.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs0
        have hs0' : s ≠ 0 := hs0
        dsimp only [F₀, P_sum, g, dbl0]
        simp only [ho, ↓reduceIte, zero_mul, add_zero]
        rw [← hq0]
        dsimp only [q]
        field_simp [hs0']
        ring
    · -- Pole at w = ρ ∈ Z_fin (so ρ ≠ 0)
      obtain ⟨hLρ, hre0, hre1, him1, him2⟩ := (hZfin_iff w).mp hw'
      have hw0 : w ≠ 0 := fun h => by rw [h] at hre0; simp at hre0
      set m : ℕ := analyticOrderNatAt χ.LFunction w
      obtain ⟨φ, hφ_an, hφ0, hφ_eq⟩ := (hL_an w (Set.mem_univ w)).analyticOrderAt_ne_top.mp (hord_ne_top w)
      let h : ℂ → ℂ := fun s => (y : ℂ) ^ s / s
      have hh_diff : DifferentiableAt ℂ h w := (hyp_diff w).div differentiableAt_id hw0
      -- Split Z into copies of w and everything else
      let Z_other : Multiset ℂ := Z.filter (· ≠ w)
      have hZ_split : ∀ s : ℂ,
          (Z.map (fun ρ => (-(y : ℂ) ^ ρ / ρ) * (s - ρ)⁻¹)).sum =
          ((m : ℂ) * (-(y : ℂ) ^ w / w) * (s - w)⁻¹) +
          (Z_other.map (fun ρ => (-(y : ℂ) ^ ρ / ρ) * (s - ρ)⁻¹)).sum := by
        intro s
        have hpart : Z = Z.filter (· = w) + Z.filter (· ≠ w) := (Multiset.filter_add_not (· = w) Z).symm
        have hfilt_eq : Z.filter (· = w) = Multiset.replicate m w := by
          ext r
          rw [Multiset.count_filter, Multiset.count_replicate]
          by_cases h : r = w
          · subst h; simp [hZ_cnt_in r hre0 hre1 him1 him2, m]
          · simp [h, Ne.symm h]
        conv_lhs => rw [hpart, hfilt_eq, Multiset.map_add, Multiset.sum_add]
        simp only [Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul, Z_other]
        ring
      have hZother_cont : ContinuousAt (fun s => (Z_other.map (fun ρ => (-(y : ℂ) ^ ρ / ρ) * (s - ρ)⁻¹)).sum) w := by
        have hw_not : ∀ ρ ∈ Z_other, w ≠ ρ := fun ρ hρ => (Multiset.mem_filter.mp hρ).2.symm
        revert hw_not
        induction Z_other using Multiset.induction_on with
        | empty => intro _; simp; exact continuousAt_const
        | cons ρ M' ih =>
          intro hne
          simp only [Multiset.map_cons, Multiset.sum_cons]
          have h1 : ContinuousAt (fun s => (-(y : ℂ) ^ ρ / ρ) * (s - ρ)⁻¹) w :=
            continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).inv₀
              (sub_ne_zero.mpr (hne ρ (Multiset.mem_cons_self ρ M'))))
          exact h1.add (ih fun r hr => hne r (Multiset.mem_cons_of_mem hr))
      have h0_terms_cont : ContinuousAt (fun s : ℂ => res0 * s⁻¹ + dbl0 * (s ^ 2)⁻¹) w :=
        (continuousAt_const.mul (continuousAt_id.inv₀ hw0)).add
          (continuousAt_const.mul ((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 hw0)))
      have hφ_term_cont : ContinuousAt (fun s => -(deriv φ s / φ s) * h s) w :=
        ((hφ_an.deriv.continuousAt.div hφ_an.continuousAt hφ0).neg).mul hh_diff.continuousAt
      have hlim_h : Tendsto (fun s => -((m : ℂ) * ((h s - h w) * (s - w)⁻¹)))
          (nhdsWithin w {w}ᶜ) (𝓝 (-((m : ℂ) * deriv h w))) :=
        ((hasDerivAt_tendsto_div hh_diff.hasDerivAt).const_mul (m : ℂ)).neg
      have hlim_all := (hlim_h.add (hφ_term_cont.tendsto.mono_left nhdsWithin_le_nhds)).sub
        ((hZother_cont.add h0_terms_cont).tendsto.mono_left nhdsWithin_le_nhds)
      refine ⟨-((m : ℂ) * deriv h w) + -(deriv φ w / φ w) * h w -
        ((Z_other.map (fun ρ => (-(y : ℂ) ^ ρ / ρ) * (w - ρ)⁻¹)).sum +
          (res0 * w⁻¹ + dbl0 * (w ^ 2)⁻¹)), ?_⟩
      refine hlim_all.congr' ?_
      have hφ_ne_ev : ∀ᶠ s in nhds w, φ s ≠ 0 := hφ_an.continuousAt.eventually_ne hφ0
      have hφ_diff_ev : ∀ᶠ s in nhds w, DifferentiableAt ℂ φ s :=
        (hφ_an.eventually_analyticAt).mono fun s hs => hs.differentiableAt
      have hL_eq_ev : ∀ᶠ s in nhds w, χ.LFunction =ᶠ[nhds s] fun z => (z - w) ^ m * φ z := by
        have h1 : ∀ᶠ s in nhds w, χ.LFunction s = (s - w) ^ m * φ s :=
          hφ_eq.mono fun s hs => by simpa [smul_eq_mul] using hs
        exact h1.eventually_nhds
      filter_upwards [nhdsWithin_le_nhds hφ_ne_ev, nhdsWithin_le_nhds hφ_diff_ev,
        nhdsWithin_le_nhds hL_eq_ev, nhdsWithin_le_nhds (continuousAt_id.eventually_ne hw0),
        self_mem_nhdsWithin] with s hφs hφd hLeq hs0 hs_ne
      have hsw : s - w ≠ 0 := sub_ne_zero.mpr hs_ne
      have hLs : χ.LFunction s = (s - w) ^ m * φ s := hLeq.self_of_nhds
      have hder_eq : deriv χ.LFunction s =
          ((m : ℂ) * (s - w) ^ (m - 1)) * φ s + (s - w) ^ m * deriv φ s := by
        rw [hLeq.deriv_eq]
        have hd1 : HasDerivAt (fun z : ℂ => (z - w) ^ m) ((m : ℂ) * (s - w) ^ (m - 1)) s := by
          have htmp := (hasDerivAt_pow m (s - w)).comp s ((hasDerivAt_id s).sub_const w)
          simp only [Function.comp_def, id_eq, mul_one] at htmp
          exact htmp
        exact (hd1.mul hφd.hasDerivAt).deriv
      have hlogd : deriv χ.LFunction s / χ.LFunction s = (m : ℂ) * (s - w)⁻¹ + deriv φ s / φ s := by
        rw [hder_eq, hLs]
        cases m with
        | zero => simp
        | succ k =>
          simp only [Nat.succ_sub_one, pow_succ]
          have hpow : (s - w) ^ k ≠ 0 := pow_ne_zero k hsw
          field_simp [hsw, hpow, hφs]
      have hs0' : s ≠ 0 := hs0
      dsimp only [F₀, P_sum, g]
      simp only [Pi.add_apply]
      rw [hZ_split s, hlogd]
      dsimp only [h]
      generalize (Z_other.map (fun ρ => (-(y : ℂ) ^ ρ / ρ) * (s - ρ)⁻¹)).sum = Zs
      field_simp [hsw, hw0, hs0']
      ring
  -- Extend F₀ to F on all of ℂ by filling in the removable singularities
  choose limVal hlimVal using hlim_poles
  let F : ℂ → ℂ := fun s => if hs : s ∈ S_poles then limVal s hs else F₀ s
  have hF_eq_off : ∀ s, s ∉ S_poles → F s = F₀ s := fun s hs => dif_neg hs
  have hF_diff_R : DifferentiableOn ℂ F R_set := by
    intro s hs
    by_cases hsP : s ∈ S_poles
    · -- Removable singularity at s ∈ S_poles
      obtain ⟨h1, h2, h3, h4⟩ := hS_in_open s hsP
      let U : Set ℂ := {z : ℂ | -1 / 2 < z.re ∧ z.re < c ∧ -T_neg < z.im ∧ z.im < T_pos} \
        ↑(S_poles.erase s)
      have hU_open : IsOpen U := by
        have hopen1 : IsOpen {z : ℂ | -1 / 2 < z.re ∧ z.re < c ∧ -T_neg < z.im ∧ z.im < T_pos} :=
          (isOpen_lt continuous_const Complex.continuous_re).inter
          ((isOpen_lt Complex.continuous_re continuous_const).inter
          ((isOpen_lt continuous_const Complex.continuous_im).inter
           (isOpen_lt Complex.continuous_im continuous_const)))
        exact hopen1.sdiff (Finset.finite_toSet _).isClosed
      have hsU : s ∈ U := ⟨⟨h1, h2, h3, h4⟩, by simp⟩
      have hU_nhds : U ∈ nhds s := hU_open.mem_nhds hsU
      have hU_sub_R : U ⊆ R_set := fun z hz => by
        refine ⟨?_, ?_⟩
        · rw [Set.uIcc_of_le (by linarith)]; exact ⟨hz.1.1.le, hz.1.2.1.le⟩
        · rw [Set.uIcc_of_le (by linarith)]; exact ⟨hz.1.2.2.1.le, hz.1.2.2.2.le⟩
      have hU_diff : DifferentiableOn ℂ F (U \ {s}) := by
        intro z ⟨hzU, hzs⟩
        have hz_not : z ∉ S_poles := fun h => hzU.2 (Finset.mem_erase.mpr ⟨hzs, h⟩)
        have hopen_z : U \ {s} ∈ nhds z := (hU_open.sdiff isClosed_singleton).mem_nhds ⟨hzU, hzs⟩
        have hF_ev : F =ᶠ[nhds z] F₀ := Filter.eventuallyEq_of_mem hopen_z fun w ⟨hwU, hws⟩ =>
          hF_eq_off w (fun h => hwU.2 (Finset.mem_erase.mpr ⟨hws, h⟩))
        exact ((hF₀_diff_off z (hU_sub_R hzU) hz_not).congr_of_eventuallyEq hF_ev).differentiableWithinAt
      have hF_cont : ContinuousAt F s := by
        rw [ContinuousAt, show F s = limVal s hsP from dif_pos hsP]
        have hF_ev : ∀ᶠ z in nhdsWithin s {s}ᶜ, F z = F₀ z := by
          filter_upwards [nhdsWithin_le_nhds hU_nhds, self_mem_nhdsWithin] with z hzU hzs
          exact hF_eq_off z (fun h => hzU.2 (Finset.mem_erase.mpr ⟨hzs, h⟩))
        have ht1 : Tendsto F (nhdsWithin s {s}ᶜ) (𝓝 (limVal s hsP)) :=
          (hlimVal s hsP).congr' (hF_ev.mono fun _ h => h.symm)
        have ht2 : Tendsto F (nhdsWithin s {s}) (𝓝 (limVal s hsP)) := by
          rw [nhdsWithin_singleton, tendsto_pure_left]
          intro t ht; exact mem_of_mem_nhds (by rwa [show F s = limVal s hsP from dif_pos hsP])
        simpa [nhdsWithin_union, Set.compl_union_self, nhdsWithin_univ] using ht1.sup ht2
      have hdiff_U : DifferentiableOn ℂ F U :=
        (Complex.differentiableOn_compl_singleton_and_continuousAt_iff hU_nhds).mp ⟨hU_diff, hF_cont⟩
      exact (hdiff_U.differentiableAt hU_nhds).differentiableWithinAt
    · -- Regular point s ∈ R_set \ S_poles
      have hopen : (↑S_poles : Set ℂ)ᶜ ∈ nhds s :=
        (Finset.finite_toSet S_poles).isClosed.isOpen_compl.mem_nhds hsP
      have hF_ev : F =ᶠ[nhds s] F₀ := Filter.eventuallyEq_of_mem hopen fun z hz => hF_eq_off z hz
      exact ((hF₀_diff_off s hs hsP).congr_of_eventuallyEq hF_ev).differentiableWithinAt
  -- Apply Cauchy's theorem on the rectangle [-1/2, c] × [-T_neg, T_pos]
  have hcauchy : rectInt F (-1 / 2) c (-T_neg) T_pos = 0 := by
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F
      (((-1 / 2 : ℝ) : ℂ) + ((-T_neg : ℝ) : ℂ) * I) ((c : ℂ) + (T_pos : ℂ) * I)
      (by simpa [R_set] using hF_diff_R)
    simpa [rectInt, smul_eq_mul] using h
  -- On ∂R, F agrees with F₀ = g - P_sum
  have hside_not_S :
      (∀ x ∈ Set.uIcc (-1 / 2 : ℝ) c, ((x : ℂ) + ((-T_neg : ℝ) : ℂ) * I) ∉ S_poles) ∧
      (∀ x ∈ Set.uIcc (-1 / 2 : ℝ) c, ((x : ℂ) + (T_pos : ℂ) * I) ∉ S_poles) ∧
      (∀ t ∈ Set.uIcc (-T_neg) T_pos, ((c : ℂ) + (t : ℂ) * I) ∉ S_poles) ∧
      (∀ t ∈ Set.uIcc (-T_neg) T_pos, (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) ∉ S_poles) := by
    refine ⟨fun x _ h => (hS_in_open _ h).2.2.1.ne (by simp),
      fun x _ h => (hS_in_open _ h).2.2.2.ne' (by simp),
      fun t _ h => (hS_in_open _ h).2.1.ne' (by simp),
      fun t _ h => (hS_in_open _ h).1.ne (by simp)⟩
  have hF_rect : rectInt F₀ (-1 / 2) c (-T_neg) T_pos = 0 := by
    rw [← hcauchy]
    exact rectInt_congr
      (fun x hx => (hF_eq_off _ (hside_not_S.1 x hx)).symm)
      (fun x hx => (hF_eq_off _ (hside_not_S.2.1 x hx)).symm)
      (fun t ht => (hF_eq_off _ (hside_not_S.2.2.1 t ht)).symm)
      (fun t ht => (hF_eq_off _ (hside_not_S.2.2.2 t ht)).symm)
  -- Continuity of g and P_sum on all 4 sides
  have hside_cont : ∀ (hfn : ℂ → ℂ), (∀ s ∈ R_set, s ∉ S_poles → DifferentiableAt ℂ hfn s) →
      ContinuousOn (fun x : ℝ => hfn ((x : ℂ) + ((-T_neg : ℝ) : ℂ) * I)) (Set.uIcc (-1 / 2 : ℝ) c) ∧
      ContinuousOn (fun x : ℝ => hfn ((x : ℂ) + (T_pos : ℂ) * I)) (Set.uIcc (-1 / 2 : ℝ) c) ∧
      ContinuousOn (fun t : ℝ => hfn ((c : ℂ) + (t : ℂ) * I)) (Set.uIcc (-T_neg) T_pos) ∧
      ContinuousOn (fun t : ℝ => hfn (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) (Set.uIcc (-T_neg) T_pos) := by
    intro hfn hd_off
    have hbot_c : Continuous (fun x : ℝ => (x : ℂ) + ((-T_neg : ℝ) : ℂ) * I) := by fun_prop
    have htop_c : Continuous (fun x : ℝ => (x : ℂ) + (T_pos : ℂ) * I) := by fun_prop
    have hright_c : Continuous (fun t : ℝ => (c : ℂ) + (t : ℂ) * I) := by fun_prop
    have hleft_c : Continuous (fun t : ℝ => ((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) := by fun_prop
    refine ⟨fun x hx => (ContinuousAt.comp (f := fun x : ℝ => (x : ℂ) + ((-T_neg : ℝ) : ℂ) * I) (g := hfn)
        (hd_off _ ⟨by simpa using hx, by rw [Set.uIcc_of_le (by linarith)]; simp; linarith⟩
          (hside_not_S.1 x hx)).continuousAt hbot_c.continuousAt).continuousWithinAt,
      fun x hx => (ContinuousAt.comp (f := fun x : ℝ => (x : ℂ) + (T_pos : ℂ) * I) (g := hfn)
        (hd_off _ ⟨by simpa using hx, by rw [Set.uIcc_of_le (by linarith)]; simp; linarith⟩
          (hside_not_S.2.1 x hx)).continuousAt htop_c.continuousAt).continuousWithinAt,
      fun t ht => (ContinuousAt.comp (f := fun t : ℝ => (c : ℂ) + (t : ℂ) * I) (g := hfn)
        (hd_off _ ⟨by rw [Set.uIcc_of_le (by linarith)]; simp; linarith, by simpa using ht⟩
          (hside_not_S.2.2.1 t ht)).continuousAt hright_c.continuousAt).continuousWithinAt,
      fun t ht => (ContinuousAt.comp (f := fun t : ℝ => ((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) (g := hfn)
        (hd_off _ ⟨by rw [Set.uIcc_of_le (by linarith)]; simp; linarith, by simpa using ht⟩
          (hside_not_S.2.2.2 t ht)).continuousAt hleft_c.continuousAt).continuousWithinAt⟩
  have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hg_diff_off : ∀ s ∈ R_set, s ∉ S_poles → DifferentiableAt ℂ g s := by
    intro s hs hs_not
    obtain ⟨hLs, hs0⟩ := hL_ne_off s hs hs_not
    exact ((((hL_an s (Set.mem_univ s)).deriv.differentiableAt.div (hL_diff s) hLs).neg).mul
      (differentiableAt_id.const_cpow (Or.inl hy0))).div differentiableAt_id hs0
  have hZ_diff_off : ∀ s ∈ R_set, s ∉ S_poles →
      DifferentiableAt ℂ (fun w => (Z.map (fun ρ => (-(y : ℂ) ^ ρ / ρ) * (w - ρ)⁻¹)).sum) s := by
    intro s _ hs_not
    have hneZ : ∀ ρ ∈ Z, s ≠ ρ := fun ρ hρ heq => by
      subst heq; exact hs_not (Finset.mem_insert_of_mem ((hZfin_iff s).mpr (hZ_mem s hρ)))
    revert hneZ
    induction Z using Multiset.induction_on with
    | empty => intro _; exact differentiableAt_const 0
    | cons ρ M' ih =>
      intro hne
      simp only [Multiset.map_cons, Multiset.sum_cons]
      exact (differentiableAt_const _ |>.mul
        ((differentiableAt_id.sub_const ρ).inv (sub_ne_zero.mpr (hne ρ (Multiset.mem_cons_self ρ M'))))).add
        (ih fun r hr => hne r (Multiset.mem_cons_of_mem hr))
  have h01_diff_off : ∀ s ∈ R_set, s ∉ S_poles → DifferentiableAt ℂ (fun w : ℂ => res0 * w⁻¹) s :=
    fun s hs hs_not => (differentiableAt_const _).mul (differentiableAt_id.inv (hL_ne_off s hs hs_not).2)
  have h02_diff_off : ∀ s ∈ R_set, s ∉ S_poles → DifferentiableAt ℂ (fun w : ℂ => dbl0 * (w ^ 2)⁻¹) s :=
    fun s hs hs_not => (differentiableAt_const _).mul ((differentiableAt_id.pow 2).inv (pow_ne_zero 2 (hL_ne_off s hs hs_not).2))
  have hP_diff_off : ∀ s ∈ R_set, s ∉ S_poles → DifferentiableAt ℂ P_sum s :=
    fun s hs hs_not => ((hZ_diff_off s hs hs_not).add (h01_diff_off s hs hs_not)).add (h02_diff_off s hs hs_not)
  obtain ⟨g1, g2, g3, g4⟩ := hside_cont g hg_diff_off
  obtain ⟨p1, p2, p3, p4⟩ := hside_cont P_sum hP_diff_off
  obtain ⟨z1, z2, z3, z4⟩ := hside_cont _ hZ_diff_off
  obtain ⟨o1, o2, o3, o4⟩ := hside_cont _ h01_diff_off
  obtain ⟨q1, q2, q3, q4⟩ := hside_cont _ h02_diff_off
  have hrect_g : rectInt g (-1 / 2) c (-T_neg) T_pos = rectInt P_sum (-1 / 2) c (-T_neg) T_pos := by
    have hsub := rectInt_sub g1 g2 g3 g4 p1 p2 p3 p4
    exact sub_eq_zero.mp (hsub.symm.trans hF_rect)
  have hrect_P : rectInt P_sum (-1 / 2) c (-T_neg) T_pos =
      (2 * (Real.pi : ℂ) * I) * (-(Z.map (fun ρ => (y : ℂ) ^ ρ / ρ)).sum + res0) := by
    dsimp only [P_sum]
    have hsq0 : rectInt (fun s : ℂ => (s ^ 2)⁻¹) (-1 / 2) c (-T_neg) T_pos = 0 :=
      ContourCore.rect_integral_inv_sq (-1 / 2) c (-T_neg) T_pos (by norm_num) (by linarith) (by linarith) hTp
    rw [rectInt_add (z1.add o1) (z2.add o2) (z3.add o3) (z4.add o4) q1 q2 q3 q4,
      rectInt_add z1 z2 z3 z4 o1 o2 o3 o4,
      rectInt_multiset_sum Z (fun ρ => -(y : ℂ) ^ ρ / ρ) (-1 / 2) c (-T_neg) T_pos
        (fun ρ hρ => by obtain ⟨_, h1, h2, h3, h4⟩ := hZ_mem ρ hρ; exact ⟨by linarith, by linarith, h3, h4⟩),
      rectInt_const_mul res0 (fun s => s⁻¹),
      rectInt_const_mul dbl0 (fun s => (s ^ 2)⁻¹), hsq0]
    have hinv0 : rectInt (fun s : ℂ => s⁻¹) (-1 / 2) c (-T_neg) T_pos = 2 * (Real.pi : ℂ) * I := by
      simpa [rectInt] using ContourCore.rect_integral_inv_sub (-1 / 2) c (-T_neg) T_pos 0
        (by simp; norm_num) (by simp; linarith) (by simp; exact hTn) (by simp; exact hTp)
    rw [hinv0, mul_zero, add_zero]
    have hneg_sum : (Z.map (fun ρ => -(y : ℂ) ^ ρ / ρ)).sum = -(Z.map (fun ρ => (y : ℂ) ^ ρ / ρ)).sum := by
      have : (fun ρ : ℂ => -(y : ℂ) ^ ρ / ρ) = fun ρ : ℂ => -((y : ℂ) ^ ρ / ρ) := by
        funext ρ; ring
      rw [this, show Z.map (fun ρ : ℂ => -((y : ℂ) ^ ρ / ρ)) = (Z.map (fun ρ : ℂ => (y : ℂ) ^ ρ / ρ)).map Neg.neg by
        rw [Multiset.map_map]; rfl, Multiset.sum_map_neg]
      simp
    rw [hneg_sum]
    ring
  -- Rearrange rectInt g = 2πi * (-sum + res0) into the target identity
  refine ⟨Z, hZ_mem, hZ_cnt_in, hZ_cnt_le, ?_⟩
  have heq : rectInt g (-1 / 2) c (-T_neg) T_pos =
      (2 * (Real.pi : ℂ) * I) * (-(Z.map (fun ρ => (y : ℂ) ^ ρ / ρ)).sum + res0) :=
    hrect_g.trans hrect_P
  dsimp only [rectInt] at heq
  have h2piI : (2 * (Real.pi : ℂ) * I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  -- Multiply heq by (2 * π * I)⁻¹
  have hdiv := congrArg (fun z : ℂ => (2 * (Real.pi : ℂ) * I)⁻¹ * z) heq
  simp only [inv_mul_cancel_left₀ h2piI] at hdiv
  have hfactor : ((1 / (2 * Real.pi) : ℝ) : ℂ) = (2 * (Real.pi : ℂ))⁻¹ := by
    push_cast; rw [one_div]
  rw [hfactor]
  -- Algebraic rearrangement: (2πi)⁻¹ * ((H_b - H_t) + I * J - I * V) = -S + res0
  -- implies (2π)⁻¹ * J + S - (2π)⁻¹ * V = res0 + (2π)⁻¹ * I * (H_b - H_t)
  have hIinv : (2 * (Real.pi : ℂ) * I)⁻¹ = -(2 * (Real.pi : ℂ))⁻¹ * I := by
    field_simp [hpiC, Complex.I_ne_zero]
    simp [Complex.I_sq]
  rw [hIinv] at hdiv
  have hdiv2 : -((2 * (Real.pi : ℂ))⁻¹ * I) *
      ((∫ x in (-1 / 2 : ℝ)..c, g ((x : ℂ) + ((-T_neg : ℝ) : ℂ) * I)) -
       (∫ x in (-1 / 2 : ℝ)..c, g ((x : ℂ) + (T_pos : ℂ) * I))) +
      (2 * (Real.pi : ℂ))⁻¹ * (∫ t in (-T_neg)..T_pos, g ((c : ℂ) + (t : ℂ) * I)) -
      (2 * (Real.pi : ℂ))⁻¹ * (∫ t in (-T_neg)..T_pos, g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) =
      -(Z.map (fun ρ => (y : ℂ) ^ ρ / ρ)).sum + res0 := by
    have hcalc : -(2 * (Real.pi : ℂ))⁻¹ * I *
        ((((∫ x in (-1 / 2 : ℝ)..c, g ((x : ℂ) + ((-T_neg : ℝ) : ℂ) * I)) -
           (∫ x in (-1 / 2 : ℝ)..c, g ((x : ℂ) + (T_pos : ℂ) * I))) +
          I * (∫ t in (-T_neg)..T_pos, g ((c : ℂ) + (t : ℂ) * I))) -
         I * (∫ t in (-T_neg)..T_pos, g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I))) =
        -((2 * (Real.pi : ℂ))⁻¹ * I) *
          ((∫ x in (-1 / 2 : ℝ)..c, g ((x : ℂ) + ((-T_neg : ℝ) : ℂ) * I)) -
           (∫ x in (-1 / 2 : ℝ)..c, g ((x : ℂ) + (T_pos : ℂ) * I))) +
          (2 * (Real.pi : ℂ))⁻¹ * (∫ t in (-T_neg)..T_pos, g ((c : ℂ) + (t : ℂ) * I)) -
          (2 * (Real.pi : ℂ))⁻¹ * (∫ t in (-T_neg)..T_pos, g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) := by
      have hII : I * I = -1 := Complex.I_mul_I
      linear_combination (-(2 * (Real.pi : ℂ))⁻¹ * (∫ t in (-T_neg)..T_pos, g ((c : ℂ) + (t : ℂ) * I)) +
        (2 * (Real.pi : ℂ))⁻¹ * (∫ t in (-T_neg)..T_pos, g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I))) * hII
    rw [← hcalc]
    exact hdiv
  linear_combination hdiv2

end RectResidue

namespace Assembly

open Complex Metric Filter Real Finset Function
open scoped Topology BigOperators

/-- Distance bound: for `σ ∈ [-1/2, 5/2]` and `|t - t₀| ≤ 1/2`, `‖(σ + t*I) - (2 + t₀*I)‖ ≤ 13/5`. -/
private lemma mem_cb_13_5 {σ t t₀ : ℝ} (hσ1 : -1 / 2 ≤ σ) (hσ2 : σ ≤ 5 / 2)
    (ht : |t - t₀| ≤ 1 / 2) :
    ((σ : ℂ) + (t : ℂ) * I) ∈ closedBall ((2 : ℂ) + (t₀ : ℂ) * I) (13 / 5) := by
  rw [LandauDecomp.mem_cb]
  have hsub : ((σ : ℂ) + (t : ℂ) * I) - ((2 : ℂ) + (t₀ : ℂ) * I) =
      ((σ - 2 : ℝ) : ℂ) + ((t - t₀ : ℝ) : ℂ) * I := by push_cast; ring
  rw [hsub]
  have hnsq : ‖((σ - 2 : ℝ) : ℂ) + ((t - t₀ : ℝ) : ℂ) * I‖ ^ 2 = (σ - 2) ^ 2 + (t - t₀) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [sq]
  have h1 : (σ - 2) ^ 2 ≤ (5 / 2 : ℝ) ^ 2 := by
    have : |σ - 2| ≤ 5 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith [sq_abs (σ - 2)]
  have h2 : (t - t₀) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [← sq_abs (t - t₀)]
    nlinarith [abs_nonneg (t - t₀)]
  have hsq : ‖((σ - 2 : ℝ) : ℂ) + ((t - t₀ : ℝ) : ℂ) * I‖ ^ 2 ≤ (13 / 5 : ℝ) ^ 2 := by
    rw [hnsq]; nlinarith
  nlinarith [norm_nonneg (((σ - 2 : ℝ) : ℂ) + ((t - t₀ : ℝ) : ℂ) * I)]

/-- Norm of `y ^ s` for `y > 0`. -/
private lemma norm_cpow_y {y : ℝ} (hy : 0 < y) (s : ℂ) :
    ‖(y : ℂ) ^ s‖ = y ^ s.re := by
  exact Complex.norm_cpow_eq_rpow_re_of_pos hy s

/-- Bound on `res0` at `s = 0` using `landau_decomp_LFunction` at `t₀ = 0`. -/
private lemma norm_res0_le {d : ℕ} [NeZero d] (hd : 2 < d)
    (χ : DirichletCharacter ℂ d) (hprim : χ.IsPrimitive)
    (y : ℝ) (hy : 2 ≤ y) (C_L : ℝ) (hC_L : 0 < C_L)
    (L : List ℂ) (g : ℂ → ℂ)
    (hg_diff : DifferentiableOn ℂ g (closedBall (2 : ℂ) (39 / 10)))
    (hfac : ∀ z : ℂ, χ.LFunction z = (L.map (fun ρ => z - ρ)).prod * g z)
    (hL_mem : ∀ ρ ∈ L, ‖ρ - (2 : ℂ)‖ ≤ 13 / 4 ∧ χ.LFunction ρ = 0)
    (hL_cnt : ∀ ρ : ℂ, ‖ρ - (2 : ℂ)‖ ≤ 13 / 4 → L.count ρ = analyticOrderNatAt χ.LFunction ρ)
    (hL_len : (L.length : ℝ) ≤ C_L * Real.log ((d : ℝ) * (|(0 : ℝ)| + 2)))
    (hg_ne : ∀ z ∈ closedBall (2 : ℂ) (13 / 4), g z ≠ 0)
    (hg_bd : ∀ z ∈ closedBall (2 : ℂ) (13 / 5),
      ‖deriv g z / g z‖ ≤ C_L * Real.log ((d : ℝ) * (|(0 : ℝ)| + 2)))
    (Z : Multiset ℂ)
    (hZ_cnt_in : ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → |ρ.im| < 1 →
      Z.count ρ = analyticOrderNatAt χ.LFunction ρ) :
    let res0 : ℂ := if χ.Odd then -(deriv χ.LFunction 0 / χ.LFunction 0)
      else -((Real.log y : ℂ) + deriv (dslope χ.LFunction 0) 0 / deriv χ.LFunction 0)
    ‖res0‖ ≤ Real.log y + 2 * C_L * Real.log ((d : ℝ) * 2) +
      ((Z.filter fun ρ => |ρ.im| < 1).map fun ρ => 1 / ‖ρ‖).sum := by
  intro res0
  have hχ1 : χ ≠ 1 := by
    rintro rfl
    rw [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_one] at hprim
    omega
  have h0_cb : (0 : ℂ) ∈ closedBall (2 : ℂ) (13 / 5) := by
    rw [LandauDecomp.mem_cb]; norm_num
  have hg_at0 : DifferentiableAt ℂ g 0 :=
    (hg_diff.mono ball_subset_closedBall).differentiableAt
      (isOpen_ball.mem_nhds (closedBall_subset_ball (by norm_num) h0_cb))
  have hg0_ne : g 0 ≠ 0 := hg_ne 0 (closedBall_subset_closedBall (by norm_num) h0_cb)
  have hg0_bd : ‖deriv g 0 / g 0‖ ≤ C_L * Real.log ((d : ℝ) * 2) := by
    simpa using hg_bd 0 h0_cb
  have hL_len' : (L.length : ℝ) ≤ C_L * Real.log ((d : ℝ) * 2) := by simpa using hL_len
  -- Helper: bound sum of ‖(0 - ρ)⁻¹‖ over any sublist L' of L with 0 ∉ L'
  have hsum_L' : ∀ L' : List ℂ, (∀ ρ ∈ L', ρ ≠ 0) → (∀ ρ : ℂ, L'.count ρ ≤ L.count ρ) →
      (L'.length : ℝ) ≤ (L.length : ℝ) →
      ‖(L'.map (fun ρ => ((0 : ℂ) - ρ)⁻¹)).sum‖ ≤
        (L.length : ℝ) + ((Z.filter fun ρ => |ρ.im| < 1).map fun ρ => 1 / ‖ρ‖).sum := by
    intro L' h0_not hcnt_le hlen_le
    -- Split L' into S_low = {ρ ∈ L' | 0 < ρ.re < 1 ∧ |ρ.im| < 1} and the rest
    let pLow : ℂ → Bool := fun ρ => decide (0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| < 1)
    have hnorm_sum : ‖(L'.map (fun ρ => ((0 : ℂ) - ρ)⁻¹)).sum‖ ≤
        (L'.map (fun ρ => 1 / ‖ρ‖)).sum := by
      have h1 : ‖(L'.map (fun ρ => ((0 : ℂ) - ρ)⁻¹)).sum‖ ≤
          (L'.map (fun ρ => ‖((0 : ℂ) - ρ)⁻¹‖)).sum := by
        clear h0_not hcnt_le hlen_le
        induction L' with
        | nil => simp
        | cons r t ih =>
          simp only [List.map_cons, List.sum_cons]
          exact (norm_add_le _ _).trans (add_le_add le_rfl ih)
      have h2 : L'.map (fun ρ => ‖((0 : ℂ) - ρ)⁻¹‖) = L'.map (fun ρ => 1 / ‖ρ‖) := by
        refine List.map_congr_left fun ρ _ => ?_
        simp [one_div]
      rwa [h2] at h1
    refine hnorm_sum.trans ?_
    -- Split sum over L' into pLow = true and pLow = false
    have hsplit : (L'.map (fun ρ => 1 / ‖ρ‖)).sum =
        ((L'.filter (fun ρ => pLow ρ)).map (fun ρ => 1 / ‖ρ‖)).sum +
        ((L'.filter (fun ρ => !pLow ρ)).map (fun ρ => 1 / ‖ρ‖)).sum := by
      clear h0_not hcnt_le hlen_le hnorm_sum
      induction L' with
      | nil => simp
      | cons r t ih =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons]
        cases hpr : pLow r
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, List.map_cons, List.sum_cons]
          linarith [ih]
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.map_cons, List.sum_cons]
          linarith [ih]
    rw [hsplit]
    -- Part 1: pLow = false => ‖ρ‖ ≥ 1 => 1 / ‖ρ‖ ≤ 1
    have hpart2 : ((L'.filter (fun ρ => !pLow ρ)).map (fun ρ => 1 / ‖ρ‖)).sum ≤ (L.length : ℝ) := by
      have hle_len : ((L'.filter (fun ρ => !pLow ρ)).map (fun ρ => 1 / ‖ρ‖)).sum ≤
          ((L'.filter (fun ρ => !pLow ρ)).length : ℝ) := by
        have hterm : ∀ ρ ∈ L'.filter (fun ρ => !pLow ρ), 1 / ‖ρ‖ ≤ 1 := by
          intro ρ hρ
          rw [List.mem_filter] at hρ
          have hρL : ρ ∈ L := by
            have hc := List.count_pos_iff.mpr hρ.1
            exact List.count_pos_iff.mp (lt_of_lt_of_le hc (hcnt_le ρ))
          have hρne0 : ρ ≠ 0 := h0_not ρ hρ.1
          obtain ⟨hdist, hLρ⟩ := hL_mem ρ hρL
          have hre_lt1 : ρ.re < 1 := by
            by_contra hge; push Not at hge
            exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) hge hLρ
          have hnot_low : ¬ (0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| < 1) := by
            intro h
            have htrue : pLow ρ = true := by simp [pLow, h]
            have h2 := hρ.2
            simp [htrue] at h2
          have hnorm1 : 1 ≤ ‖ρ‖ := by
            by_cases hre0 : 0 < ρ.re
            · have him1 : 1 ≤ |ρ.im| := by
                by_contra hlt; push Not at hlt
                exact hnot_low ⟨hre0, hre_lt1, hlt⟩
              exact him1.trans (Complex.abs_im_le_norm ρ)
            · push Not at hre0
              have hre_le : ρ.re ≤ -1 := by
                by_contra hgt; push Not at hgt
                exact ContourCore.LFunction_ne_zero_of_re_le_zero hd χ hprim ρ hre0 hgt hρne0 hLρ
              have : 1 ≤ |ρ.re| := by rw [abs_of_nonpos (by linarith)]; linarith
              exact this.trans (Complex.abs_re_le_norm ρ)
          rw [div_le_one (by linarith)]
          exact hnorm1
        clear h0_not hcnt_le hlen_le hnorm_sum hsplit
        generalize L'.filter (fun ρ => !pLow ρ) = M at hterm ⊢
        induction M with
        | nil => simp
        | cons r t ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          linarith [hterm r List.mem_cons_self, ih fun q hq => hterm q (List.mem_cons_of_mem r hq)]
      have hlen2 : ((L'.filter (fun ρ => !pLow ρ)).length : ℝ) ≤ (L'.length : ℝ) := by
        exact_mod_cast List.length_filter_le _ _
      linarith
    -- Part 2: pLow = true => submultiset of Z.filter (|ρ.im| < 1)
    have hpart1 : ((L'.filter (fun ρ => pLow ρ)).map (fun ρ => 1 / ‖ρ‖)).sum ≤
        ((Z.filter fun ρ => |ρ.im| < 1).map fun ρ => 1 / ‖ρ‖).sum := by
      have hsub : (↑(L'.filter (fun ρ => pLow ρ)) : Multiset ℂ) ≤ Z.filter (fun ρ => |ρ.im| < 1) := by
        rw [Multiset.le_iff_count]
        intro ρ
        rw [Multiset.coe_count, Multiset.count_filter]
        by_cases hlow : 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| < 1
        · simp only [hlow.2.2, ↓reduceIte]
          have hρ_dist : ‖ρ - (2 : ℂ)‖ ≤ 13 / 4 := by
            have hsub2 : ρ - (2 : ℂ) = ((ρ.re - 2 : ℝ) : ℂ) + (ρ.im : ℂ) * I := by
              apply Complex.ext <;> simp
            rw [hsub2]
            have hnsq : ‖((ρ.re - 2 : ℝ) : ℂ) + (ρ.im : ℂ) * I‖ ^ 2 = (ρ.re - 2) ^ 2 + ρ.im ^ 2 := by
              rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
            have h1 : (ρ.re - 2) ^ 2 ≤ 4 := by nlinarith
            have h2 : ρ.im ^ 2 ≤ 1 := by
              rw [← sq_abs ρ.im]; nlinarith [abs_nonneg ρ.im, hlow.2.2]
            have hsq : ‖((ρ.re - 2 : ℝ) : ℂ) + (ρ.im : ℂ) * I‖ ^ 2 ≤ (13 / 4 : ℝ) ^ 2 := by
              rw [hnsq]; linarith
            nlinarith [norm_nonneg (((ρ.re - 2 : ℝ) : ℂ) + (ρ.im : ℂ) * I)]
          have hc1 : (L'.filter (fun r => pLow r)).count ρ ≤ L'.count ρ :=
            List.Sublist.count_le ρ List.filter_sublist
          calc (L'.filter (fun r => pLow r)).count ρ ≤ L'.count ρ := hc1
            _ ≤ L.count ρ := hcnt_le ρ
            _ = analyticOrderNatAt χ.LFunction ρ := hL_cnt ρ hρ_dist
            _ = Z.count ρ := (hZ_cnt_in ρ hlow.1 hlow.2.1 hlow.2.2).symm
        · have hfalse : pLow ρ = false := decide_eq_false hlow
          have hnotmem : ρ ∉ L'.filter (fun r => pLow r) := by simp [List.mem_filter, hfalse]
          rw [List.count_eq_zero.mpr hnotmem]
          exact Nat.zero_le _
      have hmap_le : ((↑(L'.filter (fun ρ => pLow ρ)) : Multiset ℂ).map (fun ρ => 1 / ‖ρ‖)) ≤
          ((Z.filter (fun ρ => |ρ.im| < 1)).map (fun ρ => 1 / ‖ρ‖)) :=
        Multiset.map_le_map hsub
      obtain ⟨D, hD⟩ := Multiset.le_iff_exists_add.mp hmap_le
      have hD_nonneg : 0 ≤ D.sum := by
        refine Multiset.sum_nonneg fun x hx => ?_
        have hx2 : x ∈ (Z.filter (fun ρ => |ρ.im| < 1)).map (fun ρ => 1 / ‖ρ‖) := by
          rw [hD]; exact Multiset.mem_add.mpr (Or.inr hx)
        obtain ⟨ρ, _, rfl⟩ := Multiset.mem_map.mp hx2
        positivity
      have hsum_le : (((↑(L'.filter (fun ρ => pLow ρ)) : Multiset ℂ).map (fun ρ => 1 / ‖ρ‖)).sum) ≤
          ((Z.filter (fun ρ => |ρ.im| < 1)).map (fun ρ => 1 / ‖ρ‖)).sum := by
        rw [hD, Multiset.sum_add]; linarith
      simpa using hsum_le
    linarith
  -- Split on Odd vs Even character
  rcases χ.even_or_odd with he | ho
  · -- Even character: L(0) = 0, simple zero
    obtain ⟨hL0_eq, hL0_der⟩ := (ContourCore.LFunction_order_at_zero hd χ hprim).2 he
    have hnot_odd : ¬ χ.Odd := fun ho => (ContourCore.LFunction_order_at_zero hd χ hprim).1 ho hL0_eq
    have hord0 : analyticOrderNatAt χ.LFunction 0 = 1 := by
      have hds_diff : Differentiable ℂ (dslope χ.LFunction 0) :=
        differentiableOn_univ.mp <|
          (Complex.differentiableOn_dslope (s := Set.univ) (c := 0) Filter.univ_mem).mpr
            (DirichletCharacter.differentiable_LFunction hχ1).differentiableOn
      have hfun : χ.LFunction = (fun z : ℂ => z - 0) * dslope χ.LFunction 0 := by
        funext z
        by_cases hz : z = 0
        · subst hz; simp [hL0_eq]
        · simp only [Pi.mul_apply, dslope_of_ne _ hz, slope, vsub_eq_sub, sub_zero, hL0_eq, smul_eq_mul]
          field_simp [hz]
      have h1 : analyticOrderAt χ.LFunction 0 = 1 := by
        have hmul := analyticOrderAt_mul (f := fun z : ℂ => z - 0) (g := dslope χ.LFunction 0)
          (analyticAt_id.sub analyticAt_const) (hds_diff.analyticAt 0)
        have ha : analyticOrderAt (fun z : ℂ => z - 0) 0 = 1 := by
          generalize (0 : ℂ) = c
          simp
        have hb : analyticOrderAt (dslope χ.LFunction 0) 0 = 0 :=
          analyticOrderAt_eq_zero.mpr (Or.inr (by rw [dslope_same]; exact hL0_der))
        rw [hfun, hmul, ha, hb, add_zero]
      simp [analyticOrderNatAt, h1]
    have hcnt0 : L.count 0 = 1 := by
      rw [hL_cnt 0 (by norm_num), hord0]
    have h0_mem : (0 : ℂ) ∈ L := List.count_pos_iff.mp (by omega)
    let L' : List ℂ := L.erase 0
    have h0_not_L' : ∀ ρ ∈ L', ρ ≠ 0 := by
      intro ρ hρ h0
      subst h0
      have hc : L'.count 0 = L.count 0 - 1 := List.count_erase_self
      have hc0 : L'.count 0 = 0 := by omega
      exact (List.count_eq_zero.mp hc0) hρ
    have hperm : L.Perm (0 :: L') := List.perm_cons_erase h0_mem
    have hdslope_eq : dslope χ.LFunction 0 = fun z => (L'.map (fun ρ => z - ρ)).prod * g z := by
      funext z
      by_cases hz : z = 0
      · subst hz
        -- Both sides are continuous at 0 and equal for z ≠ 0
        have hcont1 : ContinuousAt (dslope χ.LFunction 0) 0 := by
          have hd := (Complex.differentiableOn_dslope (s := Set.univ) (c := 0) Filter.univ_mem).mpr
            (DirichletCharacter.differentiable_LFunction hχ1).differentiableOn
          exact (differentiableOn_univ.mp hd 0).continuousAt
        have hcont2 : ContinuousAt (fun w => (L'.map (fun ρ => w - ρ)).prod * g w) 0 := by
          have hp : ContinuousAt (fun w => (L'.map (fun ρ => w - ρ)).prod) 0 := by
            clear h0_not_L' hperm
            induction L' with
            | nil => simp; exact continuousAt_const
            | cons r t ih =>
              simp only [List.map_cons, List.prod_cons]
              exact (continuousAt_id.sub continuousAt_const).mul ih
          exact hp.mul hg_at0.continuousAt
        have heq_ne : ∀ᶠ w in nhdsWithin (0 : ℂ) {0}ᶜ,
            dslope χ.LFunction 0 w = (L'.map (fun ρ => w - ρ)).prod * g w := by
          filter_upwards [self_mem_nhdsWithin] with w hw
          have hw0 : w ≠ 0 := hw
          rw [dslope_of_ne _ hw0, slope, vsub_eq_sub, sub_zero, hL0_eq, sub_zero, smul_eq_mul]
          rw [hfac w, (hperm.map (fun ρ => w - ρ)).prod_eq]
          simp only [List.map_cons, List.prod_cons, sub_zero]
          field_simp [hw0]
        have ht1 : Tendsto (dslope χ.LFunction 0) (nhdsWithin 0 {0}ᶜ) (𝓝 (dslope χ.LFunction 0 0)) :=
          hcont1.tendsto.mono_left nhdsWithin_le_nhds
        have ht2 : Tendsto (dslope χ.LFunction 0) (nhdsWithin 0 {0}ᶜ)
            (𝓝 ((L'.map (fun ρ => (0 : ℂ) - ρ)).prod * g 0)) :=
          (hcont2.tendsto.mono_left nhdsWithin_le_nhds).congr' (heq_ne.mono fun _ h => h.symm)
        have : Filter.NeBot (nhdsWithin (0 : ℂ) {0}ᶜ) := by
          rw [nhdsWithin_neBot]
          intro U hU
          obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hU
          exact ⟨((r / 2 : ℝ) : ℂ), hsub (by rw [Metric.mem_ball, dist_zero_right, Complex.norm_real,
            Real.norm_of_nonneg (by linarith)]; linarith), Complex.ofReal_ne_zero.mpr (by linarith)⟩
        exact tendsto_nhds_unique ht1 ht2
      · rw [dslope_of_ne _ hz, slope, vsub_eq_sub, sub_zero, hL0_eq, sub_zero, smul_eq_mul]
        rw [hfac z, (hperm.map (fun ρ => z - ρ)).prod_eq]
        simp only [List.map_cons, List.prod_cons, sub_zero]
        field_simp [hz]
    have hlogd0 : deriv (dslope χ.LFunction 0) 0 / deriv χ.LFunction 0 =
        deriv g 0 / g 0 + (L'.map (fun ρ => ((0 : ℂ) - ρ)⁻¹)).sum := by
      have hd0 : deriv χ.LFunction 0 = dslope χ.LFunction 0 0 := (dslope_same _ _).symm
      rw [hd0, hdslope_eq]
      exact LandauDecomp.logDeriv_list_prod_mul L' g 0 hg_at0 hg0_ne (fun ρ hρ => (h0_not_L' ρ hρ).symm)
    have hres_eq : res0 = -((Real.log y : ℂ) + deriv g 0 / g 0 + (L'.map (fun ρ => ((0 : ℂ) - ρ)⁻¹)).sum) := by
      dsimp only [res0]
      simp only [hnot_odd, ↓reduceIte, hlogd0]
      ring
    rw [hres_eq, norm_neg]
    have h1 := norm_add_le ((Real.log y : ℂ) + deriv g 0 / g 0) ((L'.map (fun ρ => ((0 : ℂ) - ρ)⁻¹)).sum)
    have h2 := norm_add_le (Real.log y : ℂ) (deriv g 0 / g 0)
    have hlogy : ‖(Real.log y : ℂ)‖ = Real.log y := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg (by linarith))]
    have hcnt_le : ∀ ρ : ℂ, L'.count ρ ≤ L.count ρ := fun ρ => by
      have h := hperm.count_eq (a := ρ)
      rw [List.count_cons] at h
      omega
    have hlen_le : (L'.length : ℝ) ≤ (L.length : ℝ) := by
      exact_mod_cast List.length_erase_le
    have hsum_bd := hsum_L' L' h0_not_L' hcnt_le hlen_le
    linarith
  · -- Odd character: L(0) ≠ 0
    have hL0 : χ.LFunction 0 ≠ 0 := (ContourCore.LFunction_order_at_zero hd χ hprim).1 ho
    have h0_not_L : ∀ ρ ∈ L, ρ ≠ 0 := fun ρ hρ h0 => hL0 (h0 ▸ (hL_mem ρ hρ).2)
    have hlogd0 : deriv χ.LFunction 0 / χ.LFunction 0 =
        deriv g 0 / g 0 + (L.map (fun ρ => ((0 : ℂ) - ρ)⁻¹)).sum := by
      have hfeq : χ.LFunction = fun w => (L.map (fun ρ => w - ρ)).prod * g w := funext hfac
      rw [hfeq]
      exact LandauDecomp.logDeriv_list_prod_mul L g 0 hg_at0 hg0_ne (fun ρ hρ => (h0_not_L ρ hρ).symm)
    have hres_eq : res0 = -(deriv g 0 / g 0 + (L.map (fun ρ => ((0 : ℂ) - ρ)⁻¹)).sum) := by
      dsimp only [res0]; simp only [ho, ↓reduceIte, hlogd0]
    rw [hres_eq, norm_neg]
    have h1 := norm_add_le (deriv g 0 / g 0) ((L.map (fun ρ => ((0 : ℂ) - ρ)⁻¹)).sum)
    have hsum_bd := hsum_L' L h0_not_L (fun _ => le_rfl) le_rfl
    have hlogy0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
    linarith

set_option maxHeartbeats 1200000 in
/-- Master contour-shift theorem valid for every primitive character `χ` mod `d > 2`. -/
theorem contour_shift_all_primitive :
    ∃ A : ℝ, 0 < A ∧ ∀ (d : ℕ) [NeZero d], 2 < d →
      ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        ∀ y : ℝ, 2 ≤ y → ∀ T : ℝ, 2 ≤ T → T ≤ y →
          ∃ Z : Multiset ℂ,
            (∀ ρ ∈ Z, χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T) ∧
            (∀ ρ : ℂ, (Z.count ρ : ℕ∞) ≤ analyticOrderAt χ.LFunction ρ) ∧
            ‖(((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t in (-T)..T,
              -(deriv χ.LFunction (((1 + 1 / Real.log y : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
                  χ.LFunction (((1 + 1 / Real.log y : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
                (y : ℂ) ^ (((1 + 1 / Real.log y : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
                (((1 + 1 / Real.log y : ℝ) : ℂ) + (t : ℂ) * Complex.I)) +
              (Z.map fun ρ => (y : ℂ) ^ ρ / ρ).sum -
              (((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t in (-T)..T,
              -(deriv χ.LFunction (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
                  χ.LFunction (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
                (y : ℂ) ^ (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
                (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ≤
              A * (y * (Real.log ((d : ℝ) * y)) ^ 2 / T +
                y ^ (1 / 2 : ℝ) * (Real.log ((d : ℝ) * y)) ^ 2) +
              ((Z.filter fun ρ => |ρ.im| < 1).map fun ρ => 1 / ‖ρ‖).sum := by
  obtain ⟨C_L, hC_L_pos, hDecomp⟩ := LandauDecomp.landau_decomp_LFunction
  -- Pick a clean explicit constant A
  set A : ℝ := 100 * (1 + C_L + C_L ^ 2) * (Real.exp 1 + 1)
  have hA_pos : 0 < A := by positivity
  refine ⟨A, hA_pos, ?_⟩
  intro d hNZ hd χ hprim y hy T hT2 hTy
  have hy_pos : 0 < y := by linarith
  have hT_pos : 0 < T := by linarith
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlogy_pos : 0 < Real.log y := Real.log_pos (by linarith)
  have hlogy_ge : (2 / 3 : ℝ) < Real.log y := by
    have h1 : Real.exp (2 / 3 : ℝ) < 2 := by
      have he1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
      have hcube : (Real.exp (2 / 3 : ℝ)) ^ 3 = (Real.exp 1) ^ 2 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; ring
      have hlt8 : (Real.exp (2 / 3 : ℝ)) ^ 3 < 2 ^ 3 := by
        rw [hcube]
        nlinarith [Real.exp_pos 1]
      by_contra hge; push Not at hge
      have : (2 : ℝ) ^ 3 ≤ (Real.exp (2 / 3 : ℝ)) ^ 3 := pow_le_pow_left₀ (by norm_num) hge 3
      linarith
    have := Real.log_lt_log (Real.exp_pos _) (h1.trans_le hy)
    rwa [Real.log_exp] at this
  set c : ℝ := 1 + 1 / Real.log y with hc_def
  have hc_gt1 : 1 < c := by rw [hc_def]; linarith [div_pos one_pos hlogy_pos]
  have hc_le : c ≤ 5 / 2 := by
    rw [hc_def]
    have : 1 / Real.log y ≤ 3 / 2 := by rw [div_le_iff₀ hlogy_pos]; linarith
    linarith
  have hdy_ge6 : (6 : ℝ) ≤ (d : ℝ) * y := by nlinarith
  set Λ : ℝ := Real.log ((d : ℝ) * y) with hΛ_def
  have hΛ_ge1 : (1 : ℝ) ≤ Λ := by
    have h1 : Real.exp 1 ≤ (d : ℝ) * y := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  have hΛ_pos : 0 < Λ := by linarith
  have hlogy_le_Λ : Real.log y ≤ Λ :=
    Real.log_le_log hy_pos (by nlinarith)
  have hlog2d_le_Λ : Real.log ((d : ℝ) * 2) ≤ Λ :=
    Real.log_le_log (by positivity) (by nlinarith)
  have hlogT_le_2Λ : Real.log ((d : ℝ) * (|T - 1 / 2| + 2)) ≤ 2 * Λ := by
    have h1 : |T - 1 / 2| + 2 ≤ 2 * y := by
      rw [abs_of_nonneg (by linarith)]; linarith
    have h2 : (d : ℝ) * (|T - 1 / 2| + 2) ≤ ((d : ℝ) * y) ^ 2 := by nlinarith
    have := Real.log_le_log (by positivity) h2
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have hlognegT_le_2Λ : Real.log ((d : ℝ) * (|-(T - 1 / 2)| + 2)) ≤ 2 * Λ := by
    rw [abs_neg]; exact hlogT_le_2Λ
  -- Apply Landau decomposition at t₀ = 0, t₀ = T - 1/2, t₀ = -(T - 1/2)
  obtain ⟨L0, g0, hg0_d, hfac0, hL0_m, hL0_c, hL0_len, hg0_ne, hg0_bd⟩ := hDecomp d hd χ hprim 0
  obtain ⟨Lp, gp, hgp_d, hfacp, hLp_m, hLp_c, hLp_len, hgp_ne, hgp_bd⟩ := hDecomp d hd χ hprim (T - 1 / 2)
  obtain ⟨Lm, gm, hgm_d, hfacm, hLm_m, hLm_c, hLm_len, hgm_ne, hgm_bd⟩ := hDecomp d hd χ hprim (-(T - 1 / 2))
  -- Choose T_pos ∈ (T - 1, T) avoiding Lp.map Complex.im, and T_neg ∈ (T - 1, T) avoiding -(Lm.map Complex.im)
  let Sp : Finset ℝ := (Lp.map Complex.im).toFinset
  let Sm : Finset ℝ := (Lm.map (fun ρ => -ρ.im)).toFinset
  obtain ⟨T_pos, hTp_gt, hTp_lt, hTp_sep⟩ := ContourCore.pigeonhole_Ioo (T - 1) T (by linarith) Sp
  obtain ⟨T_neg, hTn_gt, hTn_lt, hTn_sep⟩ := ContourCore.pigeonhole_Ioo (T - 1) T (by linarith) Sm
  have hTp_ge1 : 1 ≤ T_pos := by linarith
  have hTn_ge1 : 1 ≤ T_neg := by linarith
  have hTp_half : T / 2 ≤ T_pos := by linarith
  have hTn_half : T / 2 ≤ T_neg := by linarith
  have hSp_card : (Sp.card : ℝ) ≤ 2 * C_L * Λ := by
    have h1 : Sp.card ≤ Lp.length := by
      calc Sp.card ≤ (Lp.map Complex.im).length := List.toFinset_card_le _
        _ = Lp.length := List.length_map _
    have h2 : (Sp.card : ℝ) ≤ (Lp.length : ℝ) := by exact_mod_cast h1
    nlinarith [hLp_len, hlogT_le_2Λ]
  have hSm_card : (Sm.card : ℝ) ≤ 2 * C_L * Λ := by
    have h1 : Sm.card ≤ Lm.length := by
      calc Sm.card ≤ (Lm.map (fun ρ => -ρ.im)).length := List.toFinset_card_le _
        _ = Lm.length := List.length_map _
    have h2 : (Sm.card : ℝ) ≤ (Lm.length : ℝ) := by exact_mod_cast h1
    nlinarith [hLm_len, hlognegT_le_2Λ]
  have hLp_len_bd : (Lp.length : ℝ) ≤ 2 * C_L * Λ :=
    hLp_len.trans ((mul_le_mul_of_nonneg_left hlogT_le_2Λ hC_L_pos.le).trans_eq (by ring))
  have hLm_len_bd : (Lm.length : ℝ) ≤ 2 * C_L * Λ :=
    hLm_len.trans ((mul_le_mul_of_nonneg_left hlognegT_le_2Λ hC_L_pos.le).trans_eq (by ring))
  have hgp_bd_Λ : ∀ z ∈ closedBall ((2 : ℂ) + ((T - 1 / 2 : ℝ) : ℂ) * I) (13 / 5),
      ‖deriv gp z / gp z‖ ≤ 2 * C_L * Λ := fun z hz =>
    (hgp_bd z hz).trans ((mul_le_mul_of_nonneg_left hlogT_le_2Λ hC_L_pos.le).trans_eq (by ring))
  have hgm_bd_Λ : ∀ z ∈ closedBall ((2 : ℂ) + ((-(T - 1 / 2) : ℝ) : ℂ) * I) (13 / 5),
      ‖deriv gm z / gm z‖ ≤ 2 * C_L * Λ := fun z hz =>
    (hgm_bd z hz).trans ((mul_le_mul_of_nonneg_left hlognegT_le_2Λ hC_L_pos.le).trans_eq (by ring))
  -- Helper: bound ‖deriv L s / L s‖ on top/bottom horizontal segments and vertical tails
  have htop_sep : ∀ ρ ∈ Lp, 1 / (2 * (2 * C_L * Λ + 1)) ≤ |T_pos - ρ.im| := by
    intro ρ hρ
    have hm : ρ.im ∈ Sp := List.mem_toFinset.mpr (List.mem_map.mpr ⟨ρ, hρ, rfl⟩)
    have h1 := hTp_sep ρ.im hm
    have hnum : T - (T - 1) = 1 := by ring
    rw [hnum] at h1
    have hp1 : (0 : ℝ) < 2 * ((Sp.card : ℝ) + 1) := by positivity
    have hp2 : 2 * ((Sp.card : ℝ) + 1) ≤ 2 * (2 * C_L * Λ + 1) := by linarith
    exact (one_div_le_one_div_of_le hp1 hp2).trans h1
  have hbot_sep : ∀ ρ ∈ Lm, 1 / (2 * (2 * C_L * Λ + 1)) ≤ |(-T_neg) - ρ.im| := by
    intro ρ hρ
    have hm : -ρ.im ∈ Sm := List.mem_toFinset.mpr (List.mem_map.mpr ⟨ρ, hρ, rfl⟩)
    have h1 := hTn_sep (-ρ.im) hm
    have hnum : T - (T - 1) = 1 := by ring
    rw [hnum] at h1
    have habs : |(-T_neg) - ρ.im| = |T_neg - (-ρ.im)| := by
      rw [← abs_neg]; congr 1; ring
    rw [habs]
    have hp1 : (0 : ℝ) < 2 * ((Sm.card : ℝ) + 1) := by positivity
    have hp2 : 2 * ((Sm.card : ℝ) + 1) ≤ 2 * (2 * C_L * Λ + 1) := by linarith
    exact (one_div_le_one_div_of_le hp1 hp2).trans h1
  -- No zeros on top and bottom segments
  have hno_top : ∀ σ : ℝ, -1 / 2 ≤ σ → σ ≤ c → χ.LFunction ((σ : ℂ) + (T_pos : ℂ) * I) ≠ 0 := by
    intro σ hσ1 hσ2
    have hmem : ((σ : ℂ) + (T_pos : ℂ) * I) ∈ closedBall ((2 : ℂ) + ((T - 1 / 2 : ℝ) : ℂ) * I) (13 / 5) :=
      mem_cb_13_5 hσ1 (hσ2.trans hc_le) (abs_le.mpr ⟨by linarith, by linarith⟩)
    rw [hfacp]
    refine mul_ne_zero ?_ (hgp_ne _ (closedBall_subset_closedBall (by norm_num) hmem))
    refine List.prod_ne_zero ?_
    intro h0
    obtain ⟨ρ, hρ, hsub⟩ := List.mem_map.mp h0
    have him : T_pos - ρ.im = 0 := by
      have := congrArg Complex.im hsub; simpa using this
    have hpos : (0 : ℝ) < 1 / (2 * (2 * C_L * Λ + 1)) := by positivity
    have hle := htop_sep ρ hρ
    rw [him, abs_zero] at hle
    linarith
  have hno_bot : ∀ σ : ℝ, -1 / 2 ≤ σ → σ ≤ c → χ.LFunction ((σ : ℂ) + ((-T_neg : ℝ) : ℂ) * I) ≠ 0 := by
    intro σ hσ1 hσ2
    have hmem : ((σ : ℂ) + ((-T_neg : ℝ) : ℂ) * I) ∈ closedBall ((2 : ℂ) + ((-(T - 1 / 2) : ℝ) : ℂ) * I) (13 / 5) :=
      mem_cb_13_5 hσ1 (hσ2.trans hc_le) (abs_le.mpr ⟨by linarith, by linarith⟩)
    rw [hfacm]
    refine mul_ne_zero ?_ (hgm_ne _ (closedBall_subset_closedBall (by norm_num) hmem))
    refine List.prod_ne_zero ?_
    intro h0
    obtain ⟨ρ, hρ, hsub⟩ := List.mem_map.mp h0
    have him : (-T_neg) - ρ.im = 0 := by
      have := congrArg Complex.im hsub; simpa using this
    have hpos : (0 : ℝ) < 1 / (2 * (2 * C_L * Λ + 1)) := by positivity
    have hle := hbot_sep ρ hρ
    rw [him, abs_zero] at hle
    linarith
  -- Apply the rectangle residue identity!
  let g : ℂ → ℂ := fun s => -(deriv χ.LFunction s / χ.LFunction s) * (y : ℂ) ^ s / s
  let res0 : ℂ := if χ.Odd then -(deriv χ.LFunction 0 / χ.LFunction 0)
    else -((Real.log y : ℂ) + deriv (dslope χ.LFunction 0) 0 / deriv χ.LFunction 0)
  obtain ⟨Z, hZ_mem, hZ_cnt_in, hZ_cnt_le, hrect⟩ :=
    RectResidue.perron_rect_residue hd χ hprim y c T_pos T_neg hy hc_gt1
      (by linarith) (by linarith) hno_top hno_bot
  -- Z satisfies all target properties
  refine ⟨Z, ?_, hZ_cnt_le, ?_⟩
  · intro ρ hρ
    obtain ⟨h1, h2, h3, h4, h5⟩ := hZ_mem ρ hρ
    exact ⟨h1, h2, h3, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  -- Express the [-T, T] integrals via [-T_neg, T_pos] + top tail [T_pos, T] + bottom tail [-T, -T_neg]
  have hχ1 : χ ≠ 1 := by
    rintro rfl
    rw [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_one] at hprim
    omega
  have hL_diff : Differentiable ℂ χ.LFunction := DirichletCharacter.differentiable_LFunction hχ1
  have hL_an : AnalyticOnNhd ℂ χ.LFunction Set.univ :=
    hL_diff.differentiableOn.analyticOnNhd isOpen_univ
  have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy_pos.ne'
  have hg_cont_line : ∀ σ : ℝ, (∀ t : ℝ, χ.LFunction ((σ : ℂ) + (t : ℂ) * I) ≠ 0 ∧ (σ : ℂ) + (t : ℂ) * I ≠ 0) →
      Continuous (fun t : ℝ => g ((σ : ℂ) + (t : ℂ) * I)) := by
    intro σ hne
    refine continuous_iff_continuousAt.mpr fun t => ?_
    obtain ⟨hL, hs0⟩ := hne t
    have hdiff : DifferentiableAt ℂ g ((σ : ℂ) + (t : ℂ) * I) :=
      ((((hL_an _ (Set.mem_univ _)).deriv.differentiableAt.div (hL_diff _) hL).neg).mul
        (differentiableAt_id.const_cpow (Or.inl hy0))).div differentiableAt_id hs0
    have hline : Continuous (fun u : ℝ => (σ : ℂ) + (u : ℂ) * I) := by fun_prop
    exact ContinuousAt.comp (f := fun u : ℝ => (σ : ℂ) + (u : ℂ) * I) (g := g)
      hdiff.continuousAt hline.continuousAt
  have hg_cont_c : Continuous (fun t : ℝ => g ((c : ℂ) + (t : ℂ) * I)) :=
    hg_cont_line c fun t =>
      ⟨DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) (by simp; linarith),
       fun h => by have := congrArg Complex.re h; simp at this; linarith⟩
  have hg_cont_mhalf : Continuous (fun t : ℝ => g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) :=
    hg_cont_line (-1 / 2) fun t =>
      ⟨ContourCore.LFunction_ne_zero_of_re_le_zero hd χ hprim _ (by simp; norm_num) (by simp; norm_num)
        (fun h => by have := congrArg Complex.re h; simp at this),
       fun h => by have := congrArg Complex.re h; simp at this⟩
  have hsplit_int : ∀ f : ℝ → ℂ, Continuous f →
      ∫ t in (-T)..T, f t =
        (∫ t in (-T)..(-T_neg), f t) + (∫ t in (-T_neg)..T_pos, f t) + (∫ t in T_pos..T, f t) := by
    intro f hf
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (μ := MeasureTheory.volume) (-T) (-T_neg))
      (hf.intervalIntegrable (μ := MeasureTheory.volume) (-T_neg) T_pos)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (μ := MeasureTheory.volume) (-T) T_pos)
      (hf.intervalIntegrable (μ := MeasureTheory.volume) T_pos T)
    rw [← h2, ← h1]
  -- Algebraic decomposition of the target LHS
  set k : ℂ := ((1 / (2 * Real.pi) : ℝ) : ℂ)
  have hk_norm : ‖k‖ ≤ 1 := by
    dsimp only [k]
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [div_le_one (by positivity)]
    linarith [Real.pi_gt_three]
  have hLHS_eq :
      (k * ∫ t in (-T)..T, g ((c : ℂ) + (t : ℂ) * I)) + (Z.map fun ρ => (y : ℂ) ^ ρ / ρ).sum -
        (k * ∫ t in (-T)..T, g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) =
      res0 + k * I * ((∫ σ in (-1 / 2 : ℝ)..c, g ((σ : ℂ) + ((-T_neg : ℝ) : ℂ) * I)) -
                      (∫ σ in (-1 / 2 : ℝ)..c, g ((σ : ℂ) + (T_pos : ℂ) * I))) +
      k * (∫ t in (-T)..(-T_neg), g ((c : ℂ) + (t : ℂ) * I)) +
      k * (∫ t in T_pos..T, g ((c : ℂ) + (t : ℂ) * I)) -
      k * (∫ t in (-T)..(-T_neg), g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) -
      k * (∫ t in T_pos..T, g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) := by
    rw [hsplit_int _ hg_cont_c, hsplit_int _ hg_cont_mhalf]
    linear_combination hrect
  -- Change the goal's LHS to match hLHS_eq
  change ‖(k * ∫ t in (-T)..T, g ((c : ℂ) + (t : ℂ) * I)) + (Z.map fun ρ => (y : ℂ) ^ ρ / ρ).sum -
    (k * ∫ t in (-T)..T, g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I))‖ ≤ _
  rw [hLHS_eq]
  -- Now bound each of the 6 pieces!
  -- Piece 1: ‖res0‖
  have hres0_bd : ‖res0‖ ≤ Real.log y + 2 * C_L * Real.log ((d : ℝ) * 2) +
      ((Z.filter fun ρ => |ρ.im| < 1).map fun ρ => 1 / ‖ρ‖).sum :=
    norm_res0_le hd χ hprim y hy C_L hC_L_pos L0 g0 (by simpa using hg0_d) hfac0
      (by simpa using hL0_m) (by simpa using hL0_c) (by simpa using hL0_len)
      (by simpa using hg0_ne) (by simpa using hg0_bd) Z
      (fun ρ h1 h2 h3 => hZ_cnt_in ρ h1 h2 (by linarith [(abs_lt.mp h3).1]) (by linarith [(abs_lt.mp h3).2]))
  -- Helper for pointwise ‖deriv L / L‖ via (Lp, gp) or (Lm, gm)
  have hlogd_bound_gen : ∀ (t₀ : ℝ) (L' : List ℂ) (g' : ℂ → ℂ) (z : ℂ) (δ : ℝ),
      0 < δ →
      z ∈ closedBall ((2 : ℂ) + (t₀ : ℂ) * I) (13 / 5) →
      DifferentiableOn ℂ g' (closedBall ((2 : ℂ) + (t₀ : ℂ) * I) (39 / 10)) →
      (∀ w : ℂ, χ.LFunction w = (L'.map (fun ρ => w - ρ)).prod * g' w) →
      (∀ w ∈ closedBall ((2 : ℂ) + (t₀ : ℂ) * I) (13 / 4), g' w ≠ 0) →
      ‖deriv g' z / g' z‖ ≤ 2 * C_L * Λ →
      (L'.length : ℝ) ≤ 2 * C_L * Λ →
      (∀ ρ ∈ L', δ ≤ ‖z - ρ‖) →
      ‖deriv χ.LFunction z / χ.LFunction z‖ ≤ 2 * C_L * Λ + (2 * C_L * Λ) / δ := by
    intro t₀ L' g' z δ hδ hz_cb hg'_d hfac' hg'_ne hg'_bd hL'_len hsep
    have hg'_at : DifferentiableAt ℂ g' z :=
      (hg'_d.mono ball_subset_closedBall).differentiableAt
        (isOpen_ball.mem_nhds (closedBall_subset_ball (by norm_num) hz_cb))
    have hne : ∀ ρ ∈ L', z ≠ ρ := fun ρ hρ h => by
      have := hsep ρ hρ; rw [h, sub_self, norm_zero] at this; linarith
    have hfeq : χ.LFunction = fun w => (L'.map (fun ρ => w - ρ)).prod * g' w := funext hfac'
    have hld : deriv χ.LFunction z / χ.LFunction z =
        deriv g' z / g' z + (L'.map (fun ρ => (z - ρ)⁻¹)).sum := by
      rw [hfeq]
      exact LandauDecomp.logDeriv_list_prod_mul L' g' z hg'_at
        (hg'_ne z (closedBall_subset_closedBall (by norm_num) hz_cb)) hne
    rw [hld]
    have hsum_bd : ‖(L'.map (fun ρ => (z - ρ)⁻¹)).sum‖ ≤ (L'.length : ℝ) / δ := by
      have h1 : ‖(L'.map (fun ρ => (z - ρ)⁻¹)).sum‖ ≤ (L'.map (fun ρ => ‖(z - ρ)⁻¹‖)).sum := by
        clear hsep hne hld hfeq hL'_len hfac'
        induction L' with
        | nil => simp
        | cons r t ih =>
          simp only [List.map_cons, List.sum_cons]
          exact (norm_add_le _ _).trans (add_le_add le_rfl ih)
      have h2 : (L'.map (fun ρ => ‖(z - ρ)⁻¹‖)).sum ≤ (L'.length : ℝ) * (1 / δ) := by
        clear h1 hne hld hfeq hL'_len hfac'
        induction L' with
        | nil => simp
        | cons r t ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          have hr : ‖(z - r)⁻¹‖ ≤ 1 / δ := by
            rw [norm_inv, one_div]; exact inv_anti₀ hδ (hsep r List.mem_cons_self)
          have ht := ih (fun q hq => hsep q (List.mem_cons_of_mem r hq))
          linarith
      linarith [show (L'.length : ℝ) * (1 / δ) = (L'.length : ℝ) / δ by ring]
    have hdiv_le : (L'.length : ℝ) / δ ≤ (2 * C_L * Λ) / δ :=
      div_le_div_of_nonneg_right hL'_len hδ.le
    exact (norm_add_le _ _).trans (add_le_add hg'_bd (hsum_bd.trans hdiv_le))
  -- Bounds on g(s) on horizontal segments: |y^s| ≤ e * y, |s| ≥ T/2
  have hy_c : y ^ c = Real.exp 1 * y := by
    rw [hc_def, Real.rpow_add hy_pos, Real.rpow_one, Real.rpow_def_of_pos hy_pos,
      mul_one_div_cancel hlogy_pos.ne', mul_comm]
  have hM_horiz_bd : ∀ σ : ℝ, -1 / 2 ≤ σ → σ ≤ c →
      ‖(y : ℂ) ^ ((σ : ℂ) + (T_pos : ℂ) * I)‖ ≤ Real.exp 1 * y ∧
      ‖(y : ℂ) ^ ((σ : ℂ) + ((-T_neg : ℝ) : ℂ) * I)‖ ≤ Real.exp 1 * y := by
    intro σ _ hσ2
    rw [norm_cpow_y hy_pos, norm_cpow_y hy_pos]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
    have h1 : y ^ σ ≤ y ^ c := Real.rpow_le_rpow_of_exponent_le (by linarith) hσ2
    rw [hy_c] at h1
    exact ⟨h1, h1⟩
  set M_H : ℝ := (2 * C_L * Λ + 2 * C_L * Λ * (2 * (2 * C_L * Λ + 1))) * (Real.exp 1 * y) / (T / 2)
  have htop_int_bd : ‖∫ σ in (-1 / 2 : ℝ)..c, g ((σ : ℂ) + (T_pos : ℂ) * I)‖ ≤ 3 * M_H := by
    have hpt : ∀ σ ∈ Set.uIoc (-1 / 2 : ℝ) c, ‖g ((σ : ℂ) + (T_pos : ℂ) * I)‖ ≤ M_H := by
      intro σ hσ
      rw [Set.uIoc_of_le (by linarith)] at hσ
      have hmem : ((σ : ℂ) + (T_pos : ℂ) * I) ∈ closedBall ((2 : ℂ) + ((T - 1 / 2 : ℝ) : ℂ) * I) (13 / 5) :=
        mem_cb_13_5 hσ.1.le (hσ.2.trans hc_le) (abs_le.mpr ⟨by linarith, by linarith⟩)
      have hld := hlogd_bound_gen (T - 1 / 2) Lp gp _ (1 / (2 * (2 * C_L * Λ + 1))) (by positivity)
        hmem hgp_d hfacp hgp_ne (hgp_bd_Λ _ hmem) hLp_len_bd
        (fun ρ hρ => (htop_sep ρ hρ).trans (by
          have : |((σ : ℂ) + (T_pos : ℂ) * I - ρ).im| = |T_pos - ρ.im| := by simp
          rw [← this]; exact Complex.abs_im_le_norm _))
      have hld' : ‖deriv χ.LFunction ((σ : ℂ) + (T_pos : ℂ) * I) /
          χ.LFunction ((σ : ℂ) + (T_pos : ℂ) * I)‖ ≤
          2 * C_L * Λ + 2 * C_L * Λ * (2 * (2 * C_L * Λ + 1)) := by
        rwa [one_div, div_inv_eq_mul] at hld
      have hnorm_s : T / 2 ≤ ‖(σ : ℂ) + (T_pos : ℂ) * I‖ := by
        have hTp_pos : 0 < T_pos := by linarith only [hTp_ge1]
        have him : |((σ : ℂ) + (T_pos : ℂ) * I).im| = T_pos := by simp [abs_of_pos hTp_pos]
        linarith only [him, hTp_half, Complex.abs_im_le_norm ((σ : ℂ) + (T_pos : ℂ) * I)]
      dsimp only [g, M_H]
      rw [norm_div, norm_mul, norm_neg]
      exact div_le_div₀ (by positivity)
        (mul_le_mul hld' (hM_horiz_bd σ hσ.1.le hσ.2).1 (norm_nonneg _) (by positivity))
        (by positivity) hnorm_s
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hlen : |c - (-1 / 2 : ℝ)| ≤ 3 := by rw [abs_of_nonneg (by linarith)]; linarith
    exact h1.trans (mul_le_mul_of_nonneg_left hlen (by positivity) |>.trans_eq (mul_comm _ _))
  have hbot_int_bd : ‖∫ σ in (-1 / 2 : ℝ)..c, g ((σ : ℂ) + ((-T_neg : ℝ) : ℂ) * I)‖ ≤ 3 * M_H := by
    have hpt : ∀ σ ∈ Set.uIoc (-1 / 2 : ℝ) c, ‖g ((σ : ℂ) + ((-T_neg : ℝ) : ℂ) * I)‖ ≤ M_H := by
      intro σ hσ
      rw [Set.uIoc_of_le (by linarith)] at hσ
      have hmem : ((σ : ℂ) + ((-T_neg : ℝ) : ℂ) * I) ∈ closedBall ((2 : ℂ) + ((-(T - 1 / 2) : ℝ) : ℂ) * I) (13 / 5) :=
        mem_cb_13_5 hσ.1.le (hσ.2.trans hc_le) (abs_le.mpr ⟨by linarith, by linarith⟩)
      have hld := hlogd_bound_gen (-(T - 1 / 2)) Lm gm _ (1 / (2 * (2 * C_L * Λ + 1))) (by positivity)
        hmem hgm_d hfacm hgm_ne (hgm_bd_Λ _ hmem) hLm_len_bd
        (fun ρ hρ => (hbot_sep ρ hρ).trans (by
          have : |((σ : ℂ) + ((-T_neg : ℝ) : ℂ) * I - ρ).im| = |(-T_neg) - ρ.im| := by simp
          rw [← this]; exact Complex.abs_im_le_norm _))
      have hld' : ‖deriv χ.LFunction ((σ : ℂ) + ((-T_neg : ℝ) : ℂ) * I) /
          χ.LFunction ((σ : ℂ) + ((-T_neg : ℝ) : ℂ) * I)‖ ≤
          2 * C_L * Λ + 2 * C_L * Λ * (2 * (2 * C_L * Λ + 1)) := by
        rwa [one_div, div_inv_eq_mul] at hld
      have hnorm_s : T / 2 ≤ ‖(σ : ℂ) + ((-T_neg : ℝ) : ℂ) * I‖ := by
        have hTn_pos : 0 < T_neg := by linarith only [hTn_ge1]
        have him : |((σ : ℂ) + ((-T_neg : ℝ) : ℂ) * I).im| = T_neg := by
          simp [abs_neg, abs_of_pos hTn_pos]
        linarith only [him, hTn_half, Complex.abs_im_le_norm ((σ : ℂ) + ((-T_neg : ℝ) : ℂ) * I)]
      dsimp only [g, M_H]
      rw [norm_div, norm_mul, norm_neg]
      exact div_le_div₀ (by positivity)
        (mul_le_mul hld' (hM_horiz_bd σ hσ.1.le hσ.2).2 (norm_nonneg _) (by positivity))
        (by positivity) hnorm_s
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hlen : |c - (-1 / 2 : ℝ)| ≤ 3 := by rw [abs_of_nonneg (by linarith)]; linarith
    exact h1.trans (mul_le_mul_of_nonneg_left hlen (by positivity) |>.trans_eq (mul_comm _ _))
  -- Bounds on right vertical tails [T_pos, T] and [-T, -T_neg] on Re s = c
  set M_R : ℝ := (2 * C_L * Λ + 2 * C_L * Λ * Λ) * (Real.exp 1 * y) / (T / 2)
  have hrt_top_bd : ‖∫ t in T_pos..T, g ((c : ℂ) + (t : ℂ) * I)‖ ≤ M_R := by
    have hpt : ∀ t ∈ Set.uIoc T_pos T, ‖g ((c : ℂ) + (t : ℂ) * I)‖ ≤ M_R := by
      intro t ht
      rw [Set.uIoc_of_le hTp_lt.le] at ht
      have hmem : ((c : ℂ) + (t : ℂ) * I) ∈ closedBall ((2 : ℂ) + ((T - 1 / 2 : ℝ) : ℂ) * I) (13 / 5) :=
        mem_cb_13_5 (by linarith only [hc_gt1]) hc_le
          (abs_le.mpr ⟨by linarith only [ht.1, ht.2, hTp_gt, hTp_lt], by linarith only [ht.1, ht.2, hTp_gt, hTp_lt]⟩)
      have hld := hlogd_bound_gen (T - 1 / 2) Lp gp _ (1 / Real.log y) (by positivity)
        hmem hgp_d hfacp hgp_ne (hgp_bd_Λ _ hmem) hLp_len_bd
        (fun ρ hρ => by
          have hre_lt : ρ.re < 1 := by
            by_contra hge; push Not at hge
            exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) hge (hLp_m ρ hρ).2
          have hre : 1 / Real.log y ≤ ((c : ℂ) + (t : ℂ) * I - ρ).re := by simp [hc_def]; linarith
          exact hre.trans (le_trans (le_abs_self _) (Complex.abs_re_le_norm _)))
      have hld' : ‖deriv χ.LFunction ((c : ℂ) + (t : ℂ) * I) / χ.LFunction ((c : ℂ) + (t : ℂ) * I)‖ ≤
          2 * C_L * Λ + 2 * C_L * Λ * Λ := by
        have h1 : (2 * C_L * Λ) / (1 / Real.log y) = 2 * C_L * Λ * Real.log y := by rw [one_div, div_inv_eq_mul]
        rw [h1] at hld
        have h2 := mul_le_mul_of_nonneg_left hlogy_le_Λ (by positivity : 0 ≤ 2 * C_L * Λ)
        linarith only [hld, h2]
      have hnorm_s : T / 2 ≤ ‖(c : ℂ) + (t : ℂ) * I‖ := by
        have ht_pos : 0 < t := by linarith only [ht.1, hTp_ge1]
        have him : |((c : ℂ) + (t : ℂ) * I).im| = t := by simp [abs_of_pos ht_pos]
        linarith only [him, ht.1, hTp_half, Complex.abs_im_le_norm ((c : ℂ) + (t : ℂ) * I)]
      have hys : ‖(y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)‖ = Real.exp 1 * y := by
        rw [norm_cpow_y hy_pos]; simp [hy_c]
      dsimp only [g, M_R]
      rw [norm_div, norm_mul, norm_neg, hys]
      exact div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_right hld' (by positivity)) (by positivity) hnorm_s
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hlen : |T - T_pos| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
    exact h1.trans ((mul_le_mul_of_nonneg_left hlen (show 0 ≤ M_R by positivity)).trans_eq (mul_one _))
  have hrt_bot_bd : ‖∫ t in (-T)..(-T_neg), g ((c : ℂ) + (t : ℂ) * I)‖ ≤ M_R := by
    have hpt : ∀ t ∈ Set.uIoc (-T) (-T_neg), ‖g ((c : ℂ) + (t : ℂ) * I)‖ ≤ M_R := by
      intro t ht
      rw [Set.uIoc_of_le (by linarith)] at ht
      have hmem : ((c : ℂ) + (t : ℂ) * I) ∈ closedBall ((2 : ℂ) + ((-(T - 1 / 2) : ℝ) : ℂ) * I) (13 / 5) :=
        mem_cb_13_5 (by linarith only [hc_gt1]) hc_le
          (abs_le.mpr ⟨by linarith only [ht.1, ht.2, hTn_gt, hTn_lt], by linarith only [ht.1, ht.2, hTn_gt, hTn_lt]⟩)
      have hld := hlogd_bound_gen (-(T - 1 / 2)) Lm gm _ (1 / Real.log y) (by positivity)
        hmem hgm_d hfacm hgm_ne (hgm_bd_Λ _ hmem) hLm_len_bd
        (fun ρ hρ => by
          have hre_lt : ρ.re < 1 := by
            by_contra hge; push Not at hge
            exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) hge (hLm_m ρ hρ).2
          have hre : 1 / Real.log y ≤ ((c : ℂ) + (t : ℂ) * I - ρ).re := by simp [hc_def]; linarith
          exact hre.trans (le_trans (le_abs_self _) (Complex.abs_re_le_norm _)))
      have hld' : ‖deriv χ.LFunction ((c : ℂ) + (t : ℂ) * I) / χ.LFunction ((c : ℂ) + (t : ℂ) * I)‖ ≤
          2 * C_L * Λ + 2 * C_L * Λ * Λ := by
        have h1 : (2 * C_L * Λ) / (1 / Real.log y) = 2 * C_L * Λ * Real.log y := by rw [one_div, div_inv_eq_mul]
        rw [h1] at hld
        have h2 := mul_le_mul_of_nonneg_left hlogy_le_Λ (by positivity : 0 ≤ 2 * C_L * Λ)
        linarith only [hld, h2]
      have hnorm_s : T / 2 ≤ ‖(c : ℂ) + (t : ℂ) * I‖ := by
        have ht_le : t ≤ 0 := by linarith only [ht.2, hTn_ge1]
        have him : |((c : ℂ) + (t : ℂ) * I).im| = -t := by simp [abs_of_nonpos ht_le]
        linarith only [him, ht.2, hTn_half, Complex.abs_im_le_norm ((c : ℂ) + (t : ℂ) * I)]
      have hys : ‖(y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)‖ = Real.exp 1 * y := by
        rw [norm_cpow_y hy_pos]; simp [hy_c]
      dsimp only [g, M_R]
      rw [norm_div, norm_mul, norm_neg, hys]
      exact div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_right hld' (by positivity)) (by positivity) hnorm_s
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hlen : |(-T_neg) - (-T)| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
    exact h1.trans ((mul_le_mul_of_nonneg_left hlen (show 0 ≤ M_R by positivity)).trans_eq (mul_one _))
  -- Bounds on left vertical tails [T_pos, T] and [-T, -T_neg] on Re s = -1/2
  -- Every zero ρ in Lp or Lm has ρ.re ∈ (-∞, -1] ∪ [0, 1), so |-1/2 - ρ.re| ≥ 1/2!
  have hre_sep_mhalf : ∀ ρ : ℂ, χ.LFunction ρ = 0 → (1 / 2 : ℝ) ≤ |(-1 / 2 : ℝ) - ρ.re| := by
    intro ρ hLρ
    by_cases h0 : ρ = 0
    · subst h0; norm_num
    · by_cases hre0 : 0 < ρ.re
      · rw [abs_of_nonpos (by linarith)]; linarith
      · push Not at hre0
        have hre_le : ρ.re ≤ -1 := by
          by_contra hgt; push Not at hgt
          exact ContourCore.LFunction_ne_zero_of_re_le_zero hd χ hprim ρ hre0 hgt h0 hLρ
        rw [abs_of_nonneg (by linarith)]; linarith
  set M_L : ℝ := 12 * C_L * Λ
  have hlt_top_bd : ‖∫ t in T_pos..T, g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ M_L := by
    have hpt : ∀ t ∈ Set.uIoc T_pos T, ‖g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ M_L := by
      intro t ht
      rw [Set.uIoc_of_le hTp_lt.le] at ht
      have hmem : (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) ∈ closedBall ((2 : ℂ) + ((T - 1 / 2 : ℝ) : ℂ) * I) (13 / 5) :=
        mem_cb_13_5 le_rfl (by norm_num)
          (abs_le.mpr ⟨by linarith only [ht.1, ht.2, hTp_gt, hTp_lt], by linarith only [ht.1, ht.2, hTp_gt, hTp_lt]⟩)
      have hld := hlogd_bound_gen (T - 1 / 2) Lp gp _ (1 / 2) (by norm_num)
        hmem hgp_d hfacp hgp_ne (hgp_bd_Λ _ hmem) hLp_len_bd
        (fun ρ hρ => (hre_sep_mhalf ρ (hLp_m ρ hρ).2).trans (by
          have : |(((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I - ρ).re| = |(-1 / 2 : ℝ) - ρ.re| := by simp
          rw [← this]; exact Complex.abs_re_le_norm _))
      have hnorm_s : (1 / 2 : ℝ) ≤ ‖((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I‖ := by
        have : |(((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I).re| = 1 / 2 := by simp; norm_num
        linarith only [this, Complex.abs_re_le_norm (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)]
      have hys : ‖(y : ℂ) ^ (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ 1 := by
        rw [norm_cpow_y hy_pos]; simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hy]) (by norm_num)
      dsimp only [g, M_L]
      rw [norm_div, norm_mul, norm_neg]
      have hnum : ‖deriv χ.LFunction (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) /
          χ.LFunction (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ *
          ‖(y : ℂ) ^ (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ 6 * C_L * Λ := by
        have h1 : ‖deriv χ.LFunction (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) /
            χ.LFunction (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ 6 * C_L * Λ := by linarith only [hld]
        exact (mul_le_mul_of_nonneg_left hys (norm_nonneg _)).trans ((mul_one _).le.trans h1)
      have hdiv := div_le_div₀ (by positivity) hnum (by norm_num : (0 : ℝ) < 1 / 2) hnorm_s
      linarith only [hdiv]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hlen : |T - T_pos| ≤ 1 := by rw [abs_of_nonneg (by linarith only [hTp_lt])]; linarith only [hTp_gt]
    exact h1.trans ((mul_le_mul_of_nonneg_left hlen (show 0 ≤ M_L by positivity)).trans_eq (mul_one _))
  have hlt_bot_bd : ‖∫ t in (-T)..(-T_neg), g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ M_L := by
    have hpt : ∀ t ∈ Set.uIoc (-T) (-T_neg), ‖g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ M_L := by
      intro t ht
      rw [Set.uIoc_of_le (by linarith only [hTn_lt])] at ht
      have hmem : (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) ∈ closedBall ((2 : ℂ) + ((-(T - 1 / 2) : ℝ) : ℂ) * I) (13 / 5) :=
        mem_cb_13_5 le_rfl (by norm_num) (abs_le.mpr ⟨by linarith only [ht.1, ht.2, hTn_gt, hTn_lt], by linarith only [ht.1, ht.2, hTn_gt, hTn_lt]⟩)
      have hld := hlogd_bound_gen (-(T - 1 / 2)) Lm gm _ (1 / 2) (by norm_num)
        hmem hgm_d hfacm hgm_ne (hgm_bd_Λ _ hmem) hLm_len_bd
        (fun ρ hρ => (hre_sep_mhalf ρ (hLm_m ρ hρ).2).trans (by
          have : |(((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I - ρ).re| = |(-1 / 2 : ℝ) - ρ.re| := by simp
          rw [← this]; exact Complex.abs_re_le_norm _))
      have hnorm_s : (1 / 2 : ℝ) ≤ ‖((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I‖ := by
        have : |(((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I).re| = 1 / 2 := by simp; norm_num
        linarith only [this, Complex.abs_re_le_norm (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)]
      have hys : ‖(y : ℂ) ^ (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ 1 := by
        rw [norm_cpow_y hy_pos]; simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hy]) (by norm_num)
      dsimp only [g, M_L]
      rw [norm_div, norm_mul, norm_neg]
      have hnum : ‖deriv χ.LFunction (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) /
          χ.LFunction (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ *
          ‖(y : ℂ) ^ (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ 6 * C_L * Λ := by
        have h1 : ‖deriv χ.LFunction (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) /
            χ.LFunction (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ 6 * C_L * Λ := by linarith only [hld]
        exact (mul_le_mul_of_nonneg_left hys (norm_nonneg _)).trans ((mul_one _).le.trans h1)
      have hdiv := div_le_div₀ (by positivity) hnum (by norm_num : (0 : ℝ) < 1 / 2) hnorm_s
      linarith only [hdiv]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hlen : |(-T_neg) - (-T)| ≤ 1 := by rw [abs_of_nonneg (by linarith only [hTn_lt])]; linarith only [hTn_gt]
    exact h1.trans ((mul_le_mul_of_nonneg_left hlen (show 0 ≤ M_L by positivity)).trans_eq (mul_one _))
  -- Combine all 6 pieces by triangle inequality!
  have htri :
      ‖res0 + k * I * ((∫ σ in (-1 / 2 : ℝ)..c, g ((σ : ℂ) + ((-T_neg : ℝ) : ℂ) * I)) -
                      (∫ σ in (-1 / 2 : ℝ)..c, g ((σ : ℂ) + (T_pos : ℂ) * I))) +
       k * (∫ t in (-T)..(-T_neg), g ((c : ℂ) + (t : ℂ) * I)) +
       k * (∫ t in T_pos..T, g ((c : ℂ) + (t : ℂ) * I)) -
       k * (∫ t in (-T)..(-T_neg), g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) -
       k * (∫ t in T_pos..T, g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I))‖ ≤
      ‖res0‖ + 6 * M_H + 2 * M_R + 2 * M_L := by
    have hb1 : ‖k * I * ((∫ σ in (-1 / 2 : ℝ)..c, g ((σ : ℂ) + ((-T_neg : ℝ) : ℂ) * I)) -
        (∫ σ in (-1 / 2 : ℝ)..c, g ((σ : ℂ) + (T_pos : ℂ) * I)))‖ ≤ 6 * M_H := by
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one]
      calc ‖k‖ * ‖(∫ σ in (-1 / 2 : ℝ)..c, g ((σ : ℂ) + ((-T_neg : ℝ) : ℂ) * I)) -
            (∫ σ in (-1 / 2 : ℝ)..c, g ((σ : ℂ) + (T_pos : ℂ) * I))‖
          ≤ 1 * (3 * M_H + 3 * M_H) :=
            mul_le_mul hk_norm ((norm_sub_le _ _).trans (add_le_add hbot_int_bd htop_int_bd))
              (norm_nonneg _) zero_le_one
        _ = 6 * M_H := by ring
    have hb2 : ‖k * (∫ t in (-T)..(-T_neg), g ((c : ℂ) + (t : ℂ) * I))‖ ≤ M_R := by
      rw [norm_mul]
      calc ‖k‖ * ‖∫ t in (-T)..(-T_neg), g ((c : ℂ) + (t : ℂ) * I)‖
          ≤ 1 * M_R := mul_le_mul hk_norm hrt_bot_bd (norm_nonneg _) zero_le_one
        _ = M_R := one_mul _
    have hb3 : ‖k * (∫ t in T_pos..T, g ((c : ℂ) + (t : ℂ) * I))‖ ≤ M_R := by
      rw [norm_mul]
      calc ‖k‖ * ‖∫ t in T_pos..T, g ((c : ℂ) + (t : ℂ) * I)‖
          ≤ 1 * M_R := mul_le_mul hk_norm hrt_top_bd (norm_nonneg _) zero_le_one
        _ = M_R := one_mul _
    have hb4 : ‖k * (∫ t in (-T)..(-T_neg), g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I))‖ ≤ M_L := by
      rw [norm_mul]
      calc ‖k‖ * ‖∫ t in (-T)..(-T_neg), g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖
          ≤ 1 * M_L := mul_le_mul hk_norm hlt_bot_bd (norm_nonneg _) zero_le_one
        _ = M_L := one_mul _
    have hb5 : ‖k * (∫ t in T_pos..T, g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I))‖ ≤ M_L := by
      rw [norm_mul]
      calc ‖k‖ * ‖∫ t in T_pos..T, g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖
          ≤ 1 * M_L := mul_le_mul hk_norm hlt_top_bd (norm_nonneg _) zero_le_one
        _ = M_L := one_mul _
    calc _ ≤ ‖res0 + k * I * ((∫ σ in (-1 / 2 : ℝ)..c, g ((σ : ℂ) + ((-T_neg : ℝ) : ℂ) * I)) -
                (∫ σ in (-1 / 2 : ℝ)..c, g ((σ : ℂ) + (T_pos : ℂ) * I))) +
                k * (∫ t in (-T)..(-T_neg), g ((c : ℂ) + (t : ℂ) * I)) +
                k * (∫ t in T_pos..T, g ((c : ℂ) + (t : ℂ) * I)) -
                k * (∫ t in (-T)..(-T_neg), g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I))‖ +
              ‖k * (∫ t in T_pos..T, g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I))‖ := norm_sub_le _ _
      _ ≤ ‖res0 + k * I * ((∫ σ in (-1 / 2 : ℝ)..c, g ((σ : ℂ) + ((-T_neg : ℝ) : ℂ) * I)) -
                (∫ σ in (-1 / 2 : ℝ)..c, g ((σ : ℂ) + (T_pos : ℂ) * I))) +
                k * (∫ t in (-T)..(-T_neg), g ((c : ℂ) + (t : ℂ) * I)) +
                k * (∫ t in T_pos..T, g ((c : ℂ) + (t : ℂ) * I))‖ +
              ‖k * (∫ t in (-T)..(-T_neg), g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I))‖ +
              ‖k * (∫ t in T_pos..T, g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I))‖ :=
            add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ ‖res0 + k * I * ((∫ σ in (-1 / 2 : ℝ)..c, g ((σ : ℂ) + ((-T_neg : ℝ) : ℂ) * I)) -
                (∫ σ in (-1 / 2 : ℝ)..c, g ((σ : ℂ) + (T_pos : ℂ) * I))) +
                k * (∫ t in (-T)..(-T_neg), g ((c : ℂ) + (t : ℂ) * I))‖ +
              ‖k * (∫ t in T_pos..T, g ((c : ℂ) + (t : ℂ) * I))‖ +
              ‖k * (∫ t in (-T)..(-T_neg), g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I))‖ +
              ‖k * (∫ t in T_pos..T, g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I))‖ :=
            add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
      _ ≤ ‖res0 + k * I * ((∫ σ in (-1 / 2 : ℝ)..c, g ((σ : ℂ) + ((-T_neg : ℝ) : ℂ) * I)) -
                (∫ σ in (-1 / 2 : ℝ)..c, g ((σ : ℂ) + (T_pos : ℂ) * I)))‖ +
              ‖k * (∫ t in (-T)..(-T_neg), g ((c : ℂ) + (t : ℂ) * I))‖ +
              ‖k * (∫ t in T_pos..T, g ((c : ℂ) + (t : ℂ) * I))‖ +
              ‖k * (∫ t in (-T)..(-T_neg), g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I))‖ +
              ‖k * (∫ t in T_pos..T, g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I))‖ :=
            add_le_add (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl) le_rfl
      _ ≤ ‖res0‖ + ‖k * I * ((∫ σ in (-1 / 2 : ℝ)..c, g ((σ : ℂ) + ((-T_neg : ℝ) : ℂ) * I)) -
                (∫ σ in (-1 / 2 : ℝ)..c, g ((σ : ℂ) + (T_pos : ℂ) * I)))‖ +
              ‖k * (∫ t in (-T)..(-T_neg), g ((c : ℂ) + (t : ℂ) * I))‖ +
              ‖k * (∫ t in T_pos..T, g ((c : ℂ) + (t : ℂ) * I))‖ +
              ‖k * (∫ t in (-T)..(-T_neg), g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I))‖ +
              ‖k * (∫ t in T_pos..T, g (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I))‖ :=
            add_le_add (add_le_add (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl) le_rfl) le_rfl
      _ ≤ ‖res0‖ + 6 * M_H + 2 * M_R + 2 * M_L := by linarith only [hb1, hb2, hb3, hb4, hb5]
  -- Final algebraic comparison with A * (y * Λ^2 / T + y^(1/2) * Λ^2) + low_zero_sum
  have hΛ_le_Λ2 : Λ ≤ Λ ^ 2 := by
    simpa [sq] using mul_le_mul_of_nonneg_left hΛ_ge1 hΛ_pos.le
  have hy_half_ge1 : (1 : ℝ) ≤ y ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith only [hy]) (by norm_num)
  have hMH_le : 6 * M_H ≤ (12 * (6 * C_L + 8 * C_L ^ 2) * Real.exp 1) * (y * Λ ^ 2 / T) := by
    dsimp only [M_H]
    have hnum : 2 * C_L * Λ + 2 * C_L * Λ * (2 * (2 * C_L * Λ + 1)) ≤ (6 * C_L + 8 * C_L ^ 2) * Λ ^ 2 := by
      have h1 : 6 * C_L * Λ ≤ 6 * C_L * Λ ^ 2 := mul_le_mul_of_nonneg_left hΛ_le_Λ2 (by positivity)
      linarith only [h1]
    have h1 : 6 * ((2 * C_L * Λ + 2 * C_L * Λ * (2 * (2 * C_L * Λ + 1))) * (Real.exp 1 * y) / (T / 2)) =
        12 * (2 * C_L * Λ + 2 * C_L * Λ * (2 * (2 * C_L * Λ + 1))) * Real.exp 1 * (y / T) := by ring
    rw [h1]
    have h2 : 12 * (2 * C_L * Λ + 2 * C_L * Λ * (2 * (2 * C_L * Λ + 1))) * Real.exp 1 * (y / T) ≤
        12 * ((6 * C_L + 8 * C_L ^ 2) * Λ ^ 2) * Real.exp 1 * (y / T) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnum (by norm_num)) (Real.exp_pos 1).le) (by positivity)
    exact h2.trans_eq (by ring)
  have hMR_le : 2 * M_R ≤ (4 * (4 * C_L) * Real.exp 1) * (y * Λ ^ 2 / T) := by
    dsimp only [M_R]
    have hnum : 2 * C_L * Λ + 2 * C_L * Λ * Λ ≤ (4 * C_L) * Λ ^ 2 := by
      have h1 : 2 * C_L * Λ ≤ 2 * C_L * Λ ^ 2 := mul_le_mul_of_nonneg_left hΛ_le_Λ2 (by positivity)
      linarith only [h1]
    have h1 : 2 * ((2 * C_L * Λ + 2 * C_L * Λ * Λ) * (Real.exp 1 * y) / (T / 2)) =
        4 * (2 * C_L * Λ + 2 * C_L * Λ * Λ) * Real.exp 1 * (y / T) := by ring
    rw [h1]
    have h2 : 4 * (2 * C_L * Λ + 2 * C_L * Λ * Λ) * Real.exp 1 * (y / T) ≤
        4 * ((4 * C_L) * Λ ^ 2) * Real.exp 1 * (y / T) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnum (by norm_num)) (Real.exp_pos 1).le) (by positivity)
    exact h2.trans_eq (by ring)
  have hrest_le : Real.log y + 2 * C_L * Real.log ((d : ℝ) * 2) + 2 * M_L ≤
      (1 + 26 * C_L) * (y ^ (1 / 2 : ℝ) * Λ ^ 2) := by
    dsimp only [M_L]
    have h1 : Real.log y + 2 * C_L * Real.log ((d : ℝ) * 2) + 2 * (12 * C_L * Λ) ≤ (1 + 26 * C_L) * Λ := by
      have h1a := mul_le_mul_of_nonneg_left hlog2d_le_Λ (by positivity : 0 ≤ 2 * C_L)
      linarith only [hlogy_le_Λ, h1a]
    have h2 : Λ ≤ y ^ (1 / 2 : ℝ) * Λ ^ 2 :=
      hΛ_le_Λ2.trans (by simpa using mul_le_mul_of_nonneg_right hy_half_ge1 (sq_nonneg Λ))
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hcoeff1 : 12 * (6 * C_L + 8 * C_L ^ 2) * Real.exp 1 + 4 * (4 * C_L) * Real.exp 1 ≤ A := by
    dsimp only [A]
    have he := (Real.exp_pos 1).le
    have hC := hC_L_pos.le
    have hC2 := sq_nonneg C_L
    nlinarith only [he, hC, hC2]
  have hcoeff2 : 1 + 26 * C_L ≤ A := by
    dsimp only [A]
    have he := (Real.exp_pos 1).le
    have hC := hC_L_pos.le
    have hC2 := sq_nonneg C_L
    nlinarith only [he, hC, hC2]
  have hfinal1 : 6 * M_H + 2 * M_R ≤ A * (y * Λ ^ 2 / T) := by
    have hpos : 0 ≤ y * Λ ^ 2 / T := by positivity
    have hsum : 6 * M_H + 2 * M_R ≤
        (12 * (6 * C_L + 8 * C_L ^ 2) * Real.exp 1 + 4 * (4 * C_L) * Real.exp 1) * (y * Λ ^ 2 / T) := by
      linarith only [hMH_le, hMR_le]
    exact hsum.trans (mul_le_mul_of_nonneg_right hcoeff1 hpos)
  have hfinal2 : Real.log y + 2 * C_L * Real.log ((d : ℝ) * 2) + 2 * M_L ≤ A * (y ^ (1 / 2 : ℝ) * Λ ^ 2) := by
    have hpos : 0 ≤ y ^ (1 / 2 : ℝ) * Λ ^ 2 := by positivity
    exact hrest_le.trans (mul_le_mul_of_nonneg_right hcoeff2 hpos)
  linarith only [htri, hres0_bd, hfinal1, hfinal2]

end Assembly

end OMA.P_merikoski_contour_shift

theorem OMA.solution :
    OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  obtain ⟨A, hA, hmain⟩ := OMA.P_merikoski_contour_shift.Assembly.contour_shift_all_primitive
  exact ⟨A, hA, fun d hNZ hd χ hprim _ y hy T hT2 hTy => hmain d hd χ hprim y hy T hT2 hTy⟩
