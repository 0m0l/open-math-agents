import OMAStatements.S_arxiv_1912_10971
import Mathlib

namespace OMA.W276b

open OMA.S_arxiv_1912_10971

def G (n k : ℕ) (i : Fin (n + 2)) : Prop := k ≤ i.val ∧ i.val + k ≤ n + 1

def H (n k : ℕ) (v : Trace n) : Prop :=
  ∀ i b, 0 ≤ v (i, b) ∧ v (i, b) ≤ 1 ∧ (G n k i → v (i, b) = 1) ∧ (¬ G n k i → v (i, b) < 1)

lemma step (n k : ℕ) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (v : Trace n) (hv : H n k v) :
    H n (k + 1) (advance r v) := by
  intro i b
  simp only [advance, G]
  split_ifs with h0 hb h1 hb' hb''
  · obtain ⟨a1, a2, -, -⟩ := hv ⟨1, by omega⟩ false
    refine ⟨by nlinarith, by nlinarith, by omega, fun _ => by nlinarith⟩
  · refine ⟨le_refl _, by norm_num, by omega, fun _ => by norm_num⟩
  · obtain ⟨a1, a2, a3, a4⟩ := hv (previous i) true
    obtain ⟨c1, c2, c3, c4⟩ := hv ⟨i.val + 1, h1⟩ false
    have hp : (previous i).val = i.val - 1 := rfl
    simp only [G] at a3 a4 c3 c4
    rw [hp] at a3 a4
    refine ⟨by nlinarith, by nlinarith, fun hg => ?_, fun hg => ?_⟩
    · rw [a3 (by omega), c3 (by omega)]; ring
    · by_cases hx : k ≤ i.val - 1 ∧ i.val - 1 + k ≤ n + 1
      · have := c4 (by omega); nlinarith
      · have := a4 hx; nlinarith
  · obtain ⟨a1, a2, a3, a4⟩ := hv (previous i) true
    obtain ⟨c1, c2, c3, c4⟩ := hv ⟨i.val + 1, h1⟩ false
    have hp : (previous i).val = i.val - 1 := rfl
    simp only [G] at a3 a4 c3 c4
    rw [hp] at a3 a4
    refine ⟨by nlinarith, by nlinarith, fun hg => ?_, fun hg => ?_⟩
    · rw [a3 (by omega), c3 (by omega)]; ring
    · by_cases hx : k ≤ i.val - 1 ∧ i.val - 1 + k ≤ n + 1
      · have := c4 (by omega); nlinarith
      · have := a4 hx; nlinarith
  · refine ⟨le_refl _, by norm_num, by omega, fun _ => by norm_num⟩
  · obtain ⟨a1, a2, -, -⟩ := hv (previous i) true
    refine ⟨by nlinarith, by nlinarith, by omega, fun _ => by nlinarith⟩

lemma HP (n : ℕ) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    ∀ k, H n k (power r (ones n) k) := by
  intro k
  induction k with
  | zero =>
    intro i b
    simp only [power, ones, G]
    refine ⟨by norm_num, le_refl _, by simp, fun h => absurd ⟨by omega, by omega⟩ h⟩
  | succ k ih => exact step n k r hr0 hr1 _ ih

lemma dom (n : ℕ) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (v w : Trace n)
    (h : ∀ x, |v x| ≤ w x) : ∀ x, |advance r v x| ≤ advance r w x := by
  rintro ⟨i, b⟩
  simp only [advance]
  have h1r : 0 < 1 - r := by linarith
  split_ifs
  · rw [abs_mul, abs_of_pos h1r]; exact mul_le_mul_of_nonneg_left (h _) h1r.le
  · simp
  · calc _ ≤ |r * v (previous i, true)| + |(1 - r) * v (⟨i.val + 1, by omega⟩, false)| :=
          abs_add_le _ _
      _ ≤ _ := by
          rw [abs_mul, abs_mul, abs_of_pos hr0, abs_of_pos h1r]
          exact add_le_add (mul_le_mul_of_nonneg_left (h _) hr0.le)
            (mul_le_mul_of_nonneg_left (h _) h1r.le)
  · calc _ ≤ |(1 - r) * v (previous i, true)| + |r * v (⟨i.val + 1, by omega⟩, false)| :=
          abs_add_le _ _
      _ ≤ _ := by
          rw [abs_mul, abs_mul, abs_of_pos hr0, abs_of_pos h1r]
          exact add_le_add (mul_le_mul_of_nonneg_left (h _) h1r.le)
            (mul_le_mul_of_nonneg_left (h _) hr0.le)
  · simp
  · rw [abs_mul, abs_of_pos h1r]; exact mul_le_mul_of_nonneg_left (h _) h1r.le

lemma dom_pow (n : ℕ) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (v : Trace n)
    (hv : ‖v‖ ≤ 1) : ∀ k x, |power r v k x| ≤ power r (ones n) k x := by
  intro k
  induction k with
  | zero =>
    intro x
    simp only [power, ones]
    have := norm_le_pi_norm v x
    rw [Real.norm_eq_abs] at this
    linarith
  | succ k ih => exact dom n r hr0 hr1 _ _ ih

end OMA.W276b

open OMA.W276b OMA.S_arxiv_1912_10971 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1912_10971.main := by
  intro n r hr0 hr1 k
  have hP := HP n r hr0 hr1 k
  have hnonneg : 0 ≤ ‖power r (ones n) k‖ := norm_nonneg _
  refine ⟨⟨⟨ones n, ?_, rfl⟩, ?_⟩, ?_, ?_⟩
  · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun x => ?_)
    simp [ones]
  · rintro a ⟨v, hv, rfl⟩
    refine (pi_norm_le_iff_of_nonneg hnonneg).mpr (fun x => ?_)
    rw [Real.norm_eq_abs]
    refine (dom_pow n r hr0 hr1 v hv k x).trans ?_
    have := norm_le_pi_norm (power r (ones n) k) x
    rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans this
  · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun x => ?_)
    obtain ⟨i, b⟩ := x
    obtain ⟨a1, a2, -, -⟩ := hP i b
    rw [Real.norm_eq_abs, abs_of_nonneg a1]; exact a2
  · constructor
    · intro hlt
      by_contra hk
      have hi : k < n + 2 := by omega
      obtain ⟨-, -, a3, -⟩ := hP ⟨k, hi⟩ true
      have h1 := a3 ⟨le_refl _, by simp only; omega⟩
      have := norm_le_pi_norm (power r (ones n) k) (⟨k, hi⟩, true)
      rw [Real.norm_eq_abs, h1] at this
      norm_num at this
      linarith
    · intro hk
      refine (pi_norm_lt_iff zero_lt_one).mpr (fun x => ?_)
      obtain ⟨i, b⟩ := x
      obtain ⟨a1, -, -, a4⟩ := hP i b
      rw [Real.norm_eq_abs, abs_of_nonneg a1]
      exact a4 (fun hg => by obtain ⟨g1, g2⟩ := hg; omega)
