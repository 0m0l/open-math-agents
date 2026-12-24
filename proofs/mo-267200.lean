import OMAStatements.S_mo_267200
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

open OMA.S_mo_267200

namespace OMA.P_mo_267200

noncomputable def w (t : ℝ) (n : ℕ) : ℂ := (n : ℂ) ^ (-(1 / 2 : ℂ) - Complex.I * (t : ℂ))
noncomputable def b (n : ℕ) : ℝ := (Real.sqrt (n : ℝ))⁻¹
def c (t : ℝ) : ℝ := 1 + 2 * |t|
def p (f : ℕ → ℂ) (n : ℕ) : ℂ := ∑ i ∈ Finset.Icc 1 n, f i

lemma p_succ (f : ℕ → ℂ) (n : ℕ) : p f (n + 1) = p f n + f (n + 1) := by
  have h : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [p, h, Finset.sum_insert (by simp), add_comm]
  rfl

lemma w_form (t : ℝ) (n : ℕ) :
    w t n = (b n : ℂ) ^ (1 + 2 * Complex.I * (t : ℂ)) := by
  have h := Complex.cpow_mul_ofReal_nonneg (Nat.cast_nonneg n) (-(1 / 2 : ℝ))
    (1 + 2 * Complex.I * (t : ℂ))
  rw [Real.rpow_neg (Nat.cast_nonneg n), ← Real.sqrt_eq_rpow] at h
  apply Eq.trans _ h
  unfold w
  rw [Complex.ofReal_natCast]
  congr 1
  push_cast
  ring

lemma b_pos {n : ℕ} (hn : 0 < n) : 0 < b n := by
  unfold b
  positivity

lemma b_anti {m n : ℕ} (hm : 0 < m) (h : m ≤ n) : b n ≤ b m :=
  inv_anti₀ (Real.sqrt_pos.2 (by exact_mod_cast hm)) (Real.sqrt_le_sqrt (by exact_mod_cast h))

lemma w_norm (t : ℝ) {n : ℕ} (hn : 0 < n) : ‖w t n‖ = b n := by
  rw [w_form, Complex.norm_cpow_eq_rpow_re_of_pos (b_pos hn)]
  have h : (1 + 2 * Complex.I * (t : ℂ)).re = 1 := by
    norm_num [Complex.add_re, Complex.mul_re, Complex.mul_im]
  rw [h, Real.rpow_one]

lemma w_diff (t : ℝ) {n : ℕ} (hn : 0 < n) :
    ‖w t n - w t (n + 1)‖ ≤ c t * (b n - b (n + 1)) := by
  let z : ℂ := 1 + 2 * Complex.I * (t : ℂ)
  have hz : z.re = 1 := by norm_num [z, Complex.add_re, Complex.mul_re, Complex.mul_im]
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  have hd (x : ℝ) (hx : 0 < x) : ‖z * (x : ℂ) ^ (z - 1)‖ ≤ c t := by
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.sub_re, hz,
      Complex.one_re, sub_self, Real.rpow_zero, mul_one]
    refine (norm_add_le _ _).trans ?_
    norm_num [z, c, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have ha : 0 < b (n + 1) := b_pos (by omega)
  have hab := b_anti hn (Nat.le_succ n)
  rw [w_form, w_form]
  exact norm_image_sub_le_of_norm_deriv_le_segment'
    (fun x hx => (hasDerivAt_ofReal_cpow_const (ha.trans_le hx.1).ne' hz0).hasDerivWithinAt)
    (fun x hx => hd x (ha.trans_le hx.1)) (b n) ⟨hab, le_rfl⟩

lemma trivial_bound (χ : ℕ → ℂ) (t : ℝ) (hχ : ∀ n, ‖χ n‖ ≤ 1) (n : ℕ) :
    ‖p (fun i => χ i * w t i) n‖ ≤ 2 * Real.sqrt (n : ℝ) := by
  induction n with
  | zero => simp [p]
  | succ n ih =>
    rw [p_succ]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, w_norm t (Nat.succ_pos n)]
    have h := mul_le_mul_of_nonneg_right (hχ (n + 1)) (b_pos (Nat.succ_pos n)).le
    have hp : 0 < Real.sqrt (↑(n + 1) : ℝ) := by positivity
    have hb : b (n + 1) ≤ 2 * Real.sqrt (↑(n + 1) : ℝ) - 2 * Real.sqrt (n : ℝ) := by
      rw [b, ← one_div, div_le_iff₀ hp]
      have h1 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (n + 1))
      have h0 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
      push_cast at h1
      push_cast
      nlinarith [sq_nonneg (Real.sqrt ((n : ℝ) + 1) - Real.sqrt (n : ℝ))]
    change ‖p (fun i => χ i * w t i) n‖ + ‖χ (n + 1)‖ * b (n + 1) ≤ _
    linarith

lemma tail (χ : ℕ → ℂ) (t C : ℝ) (hC : 0 ≤ C) (k n : ℕ) (hkn : k ≤ n)
    (hχ : ∀ j, ‖p χ j - p χ k‖ ≤ C) :
    ‖p (fun i => χ i * w t i) n - p (fun i => χ i * w t i) k‖ ≤ C * c t * b (k + 1) := by
  let s := p (fun i => χ i * w t i)
  let a := fun j => p χ j - p χ k
  let e := fun j => s j - s k - a j * w t (j + 1)
  have hc : 1 ≤ c t := by unfold c; linarith [abs_nonneg t]
  have he (j : ℕ) (hj : k ≤ j) : ‖e j‖ ≤ C * c t * (b (k + 1) - b (j + 1)) := by
    induction j, hj using Nat.le_induction with
    | base => simp [e, a]
    | succ j hj ih =>
      have heq : e (j + 1) = e j + a (j + 1) * (w t (j + 1) - w t (j + 1 + 1)) := by
        simp only [e, a, s, p_succ _ j]
        ring
      rw [heq]
      have hd : ‖a (j + 1) * (w t (j + 1) - w t (j + 1 + 1))‖ ≤
          C * (c t * (b (j + 1) - b (j + 1 + 1))) := by
        rw [norm_mul]
        exact mul_le_mul (hχ (j + 1)) (w_diff t (Nat.succ_pos j)) (norm_nonneg _) hC
      exact (norm_add_le _ _).trans ((add_le_add ih hd).trans (by ring_nf; rfl))
  have heq : s n - s k = e n + a n * w t (n + 1) := by simp only [e]; abel
  change ‖s n - s k‖ ≤ _
  rw [heq]
  have hd : ‖a n * w t (n + 1)‖ ≤ C * b (n + 1) := by
    rw [norm_mul, w_norm t (Nat.succ_pos n)]
    exact mul_le_mul_of_nonneg_right (hχ n) (b_pos (Nat.succ_pos n)).le
  refine (norm_add_le _ _).trans ((add_le_add (he n hkn) hd).trans ?_)
  have hh := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC hc)
      (b_pos (Nat.succ_pos n)).le
  linarith

end OMA.P_mo_267200

open OMA.P_mo_267200

theorem OMA.solution : type_of% @OMA.S_mo_267200.main := by
  intro χ M t N hM hχ hP
  change ∀ j, ‖p χ j‖ ≤ M at hP
  change ‖p (fun i => χ i * w t i) N‖ ≤ min _ (min (M * c t) (4 * Real.sqrt (M * c t)))
  let A := M * c t
  have hA : 0 ≤ A := by unfold A c; positivity
  refine le_min (trivial_bound χ t hχ N) (le_min ?_ ?_)
  · simpa [p, b] using tail χ t M hM 0 N (Nat.zero_le N) (by simpa [p] using hP)
  · let k := ⌊A⌋₊
    have hk : (k : ℝ) ≤ A := Nat.floor_le hA
    have hnk : A ≤ (↑(k + 1) : ℝ) := by exact_mod_cast (Nat.lt_floor_add_one A).le
    have hs := Real.sqrt_le_sqrt hk
    by_cases hN : N ≤ k
    · have hh : Real.sqrt (N : ℝ) ≤ Real.sqrt (k : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast hN)
      linarith [trivial_bound χ t hχ N, Real.sqrt_nonneg A]
    · have ht := tail χ t (2 * M) (by positivity) k N (by omega) (fun j =>
          (norm_sub_le _ _).trans (by linarith [hP j, hP k]))
      have hb : A * b (k + 1) ≤ Real.sqrt A := by
        unfold b
        rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
        exact (Real.sq_sqrt hA).symm.le.trans (by
          rw [pow_two]
          exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hnk) (Real.sqrt_nonneg A))
      let s := p (fun i => χ i * w t i)
      have he : s N = (s N - s k) + s k := by abel
      change ‖s N‖ ≤ 4 * Real.sqrt A
      rw [he]
      refine (norm_add_le _ _).trans (add_le_add ht (trivial_bound χ t hχ k)) |>.trans ?_
      change 2 * M * c t * b (k + 1) + 2 * Real.sqrt (k : ℝ) ≤ 4 * Real.sqrt A
      rw [show 2 * M * c t * b (k + 1) = 2 * (A * b (k + 1)) by unfold A; ring]
      linarith
