import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos5.erdos_5.variants.merikoski_measure.R1.H1.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H2.lean (via LTS Wiki)
-- Credit: @bigdegenenergy (3-fold Abel summation method, extended here to 4-fold Abel summation
-- to reach Re z > -3 and cover closedBall (2 + t * I) 4 for all d > 1 and χ ≠ 1).

namespace OMA.P_Erdos5_merikoski_R2_H2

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
    OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2.H2 := by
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

end OMA.P_Erdos5_merikoski_R2_H2

theorem OMA.solution :
    OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2.H2 :=
  OMA.P_Erdos5_merikoski_R2_H2.main_bound
