import OMAStatements.S_mo_485192
import Mathlib

namespace OMA.P485192
open OMA.S_mo_485192

lemma shift (f : ℤ → ℂ) (hf : f ∈ U) (e : ℤ ≃ ℤ) (he : ∀ k : ℤ, |(k : ℝ)| ≤ 1 + |((e k : ℤ) : ℝ)|)
    (a : ℝ) (ha : 0 < a) :
    Summable (fun k : ℤ => ‖f (e k)‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|)) ∧
    (∑' k : ℤ, ‖f (e k)‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|)) ≤
      Real.exp (2 * a) * (∑' k : ℤ, ‖f k‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|)) := by
  have hs : Summable (fun k => ‖f (e k)‖ ^ 2 * Real.exp (2 * a * |((e k : ℤ) : ℝ)|)) :=
    (e.summable_iff (f := fun k : ℤ => ‖f k‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|))).2 (hf a ha)
  have bound : ∀ k : ℤ, ‖f (e k)‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|) ≤
      Real.exp (2 * a) * (‖f (e k)‖ ^ 2 * Real.exp (2 * a * |((e k : ℤ) : ℝ)|)) := by
    intro k
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have := he k
    nlinarith
  have hsum : Summable (fun k : ℤ => ‖f (e k)‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|)) :=
    Summable.of_nonneg_of_le (fun k => by positivity) bound (hs.mul_left _)
  refine ⟨hsum, ?_⟩
  refine (Summable.tsum_le_tsum bound hsum (hs.mul_left _)).trans (le_of_eq ?_)
  rw [tsum_mul_left]
  congr 1
  exact e.tsum_eq (fun k : ℤ => ‖f k‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|))

lemma qbound (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (m k : ℤ) (hm : |(m : ℝ)| = |(k : ℝ)|)
    (a : ℝ) (x : ℂ) :
    ‖(q : ℂ) ^ m * x‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|) ≤
      ‖x‖ ^ 2 * Real.exp (2 * (a + -Real.log q) * |(k : ℝ)|) := by
  have hL : Real.log q < 0 := Real.log_neg hq0 hq1
  have hn : ‖(q : ℂ) ^ m‖ = Real.exp (Real.log q * m) := by
    rw [norm_zpow, Complex.norm_real, Real.norm_of_nonneg hq0.le, ← Real.rpow_intCast,
      Real.rpow_def_of_pos hq0]
  rw [norm_mul, mul_pow, hn, mul_comm (Real.exp _ ^ 2), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have h1 : (m : ℝ) * Real.log q ≤ |(m : ℝ) * Real.log q| := le_abs_self _
  rw [abs_mul, hm, abs_of_neg hL] at h1
  push_cast
  nlinarith

lemma vpart (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (f : ℤ → ℂ) (hf : f ∈ U) (j : ℤ → ℤ)
    (hj : ∀ k : ℤ, |((j k : ℤ) : ℝ)| = |(k : ℝ)|) (a : ℝ) (ha : 0 < a) :
    Summable (fun k : ℤ => ‖(q : ℂ) ^ (j k) * f k‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|)) ∧
    (∑' k : ℤ, ‖(q : ℂ) ^ (j k) * f k‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|)) ≤
      ∑' k : ℤ, ‖f k‖ ^ 2 * Real.exp (2 * (a + -Real.log q) * |(k : ℝ)|) := by
  have hL : Real.log q < 0 := Real.log_neg hq0 hq1
  have hs := hf (a + -Real.log q) (by linarith)
  have bound := fun k => qbound q hq0 hq1 (j k) k (hj k) a (f k)
  have hsum := Summable.of_nonneg_of_le (fun k => by positivity) bound hs
  exact ⟨hsum, Summable.tsum_le_tsum bound hsum hs⟩

end OMA.P485192

open OMA.S_mo_485192 OMA.P485192 in
theorem OMA.solution : type_of% @OMA.S_mo_485192.main := by
  intro q hq0 hq1
  have hu : ∀ k : ℤ, |(k : ℝ)| ≤ 1 + |(((Equiv.addRight (1 : ℤ)) k : ℤ) : ℝ)| := by
    intro k
    simp only [Equiv.coe_addRight]
    push_cast
    have := abs_sub_abs_le_abs_sub ((k : ℝ)) ((k : ℝ) + 1)
    rw [show (k : ℝ) - ((k : ℝ) + 1) = -1 by ring, abs_neg, abs_one] at this
    linarith
  have hui : ∀ k : ℤ, |(k : ℝ)| ≤ 1 + |(((Equiv.subRight (1 : ℤ)) k : ℤ) : ℝ)| := by
    intro k
    simp only [Equiv.subRight_apply]
    push_cast
    have := abs_sub_abs_le_abs_sub ((k : ℝ)) ((k : ℝ) - 1)
    rw [show (k : ℝ) - ((k : ℝ) - 1) = 1 by ring, abs_one] at this
    linarith
  have hid : ∀ k : ℤ, |(((id k : ℤ)) : ℝ)| = |(k : ℝ)| := fun k => rfl
  have hneg : ∀ k : ℤ, |(((-k : ℤ)) : ℝ)| = |(k : ℝ)| := fun k => by push_cast; exact abs_neg _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a _
    simp [summable_zero]
  · intro f g hf hg a ha
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
      (((hf a ha).mul_left 2).add ((hg a ha).mul_left 2))
    have h1 : ‖f k + g k‖ ^ 2 ≤ 2 * ‖f k‖ ^ 2 + 2 * ‖g k‖ ^ 2 := by
      have := norm_add_le (f k) (g k)
      have h0 : 0 ≤ ‖f k + g k‖ := norm_nonneg _
      nlinarith [sq_nonneg (‖f k‖ - ‖g k‖)]
    have hw : 0 < Real.exp (2 * a * |(k : ℝ)|) := Real.exp_pos _
    simp only [Pi.add_apply]
    nlinarith
  · intro c f hf a ha
    refine ((hf a ha).mul_left (‖c‖ ^ 2)).congr (fun k => ?_)
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
    ring
  · intro f hf ε hε
    have ht := tendsto_tsum_compl_atTop_zero (fun k : ℤ => ‖f k‖ ^ 2)
    have hε2 : 0 < ε ^ 2 := by positivity
    obtain ⟨T, hT⟩ := (ht.eventually (gt_mem_nhds hε2)).exists
    classical
    refine ⟨fun k => if k ∈ T then f k else 0, ?_, ?_, ?_⟩
    · intro a ha
      apply summable_of_ne_finset_zero (s := T)
      intro k hk
      simp [hk]
    · refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hf
      by_cases hk : k ∈ T <;> simp [hk]
    · have : (fun k => ‖f k - (if k ∈ T then f k else 0)‖ ^ 2) =
          Set.indicator ((↑T : Set ℤ)ᶜ) (fun k => ‖f k‖ ^ 2) := by
        funext k
        by_cases hk : k ∈ T <;> simp [hk]
      rw [this, ← tsum_subtype]
      exact hT
  · intro f hf a ha
    exact hf a ha
  · intro a b ha hab
    have hc : 0 < 2 * (b - a) := by linarith
    have hg : Summable (fun n : ℕ => Real.exp (-(2 * (b - a))) ^ n) :=
      summable_geometric_of_lt_one (Real.exp_pos _).le ((Real.exp_lt_one_iff.2 (by linarith)))
      |>.congr fun n => rfl
    apply Summable.of_nat_of_neg
    · refine hg.congr fun n => ?_
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      rw [abs_of_nonneg (by positivity)]
      ring
    · refine hg.congr fun n => ?_
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      rw [abs_neg, abs_of_nonneg (by positivity)]
      ring
  · intro f hf a ha
    exact (shift f hf (Equiv.addRight 1) hu a ha).1
  · intro f hf a ha
    exact (shift f hf (Equiv.subRight 1) hui a ha).1
  · intro f hf a ha
    exact (vpart q hq0 hq1 f hf id hid a ha).1
  · intro f hf a ha
    exact (vpart q hq0 hq1 f hf (fun k => -k) hneg a ha).1
  · intro f hf a ha
    exact (shift f hf (Equiv.addRight 1) hu a ha).2
  · intro f hf a ha
    exact (shift f hf (Equiv.subRight 1) hui a ha).2
  · intro f hf a ha
    exact (vpart q hq0 hq1 f hf id hid a ha).2
  · intro f hf a ha
    exact (vpart q hq0 hq1 f hf (fun k => -k) hneg a ha).2
  · intro f _
    funext k
    have hq : (q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
    simp only [u, v]
    rw [zpow_add_one₀ hq]
    ring
