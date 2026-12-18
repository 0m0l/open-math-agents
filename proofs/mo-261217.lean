import OMAStatements.S_mo_261217
import Mathlib

open OMA.S_mo_261217

namespace M2

lemma ps (x : ℝ) (k : ℕ) : poch x (k + 1) = poch x k * (x + k) := by
  simp [poch, Finset.prod_range_succ]

lemma pp {x : ℝ} (hx : 0 < x) (k : ℕ) : 0 < poch x k := by
  unfold poch
  exact Finset.prod_pos fun i _ => by positivity

lemma ge2 (t : ℕ → ℝ) (r : ℝ) (h0 : t 0 = 1) (hnn : ∀ k, 0 ≤ t k) (hr0 : 0 ≤ r)
    (hr1 : r < 1) (hstep : ∀ k, t (k + 1) ≤ r * t k) :
    Summable t ∧ ∑' k, t k ≤ (1 - r)⁻¹ := by
  have hle : ∀ k, t k ≤ r ^ k := by
    intro k
    induction k with
    | zero => simp [h0]
    | succ k ih =>
      calc t (k + 1) ≤ r * t k := hstep k
        _ ≤ r * r ^ k := mul_le_mul_of_nonneg_left ih hr0
        _ = r ^ (k + 1) := by ring
  have hg := summable_geometric_of_lt_one hr0 hr1
  have hs : Summable t := Summable.of_nonneg_of_le hnn hle hg
  refine ⟨hs, ?_⟩
  rw [← tsum_geometric_of_lt_one hr0 hr1]
  exact hs.tsum_le_tsum hle hg

lemma F1 (a b c z r : ℝ) (ha : 0 < a := by norm_num) (hb : 0 < b := by norm_num)
    (hc : 0 < c := by norm_num) (hz : 0 ≤ z := by norm_num) (hr0 : 0 ≤ r := by norm_num) (hr1 : r < 1 := by norm_num)
    (hstep : ∀ k : ℕ, (a + k) * (b + k) * z ≤ r * ((c + k) * (k + 1))) :
    0 ≤ F21 a b c z ∧ F21 a b c z ≤ (1 - r)⁻¹ := by
  let t : ℕ → ℝ := fun k => poch a k * poch b k / (poch c k * k.factorial) * z ^ k
  have hnn : ∀ k, 0 ≤ t k := fun k => by
    have := pp ha k; have := pp hb k; have := pp hc k
    positivity
  have hrec : ∀ k, t (k + 1) = t k * ((a + k) * (b + k) * z / ((c + k) * (k + 1))) := by
    intro k
    have := pp hc k
    have : (0 : ℝ) < c + k := by positivity
    simp only [t, ps, Nat.factorial_succ, pow_succ]
    push_cast
    field_simp
  have hst : ∀ k, t (k + 1) ≤ r * t k := by
    intro k
    rw [hrec, mul_comm r]
    apply mul_le_mul_of_nonneg_left _ (hnn k)
    have : (0 : ℝ) < (c + k) * (k + 1) := by positivity
    rw [div_le_iff₀ this]
    exact hstep k
  have h0 : t 0 = 1 := by simp [t, poch]
  obtain ⟨hs, hle⟩ := ge2 t r h0 hnn hr0 hr1 hst
  exact ⟨tsum_nonneg hnn, hle⟩

lemma F4 (a₁ a₂ a₃ a₄ b₁ b₂ b₃ w r : ℝ) (h1 : 0 < a₁ := by norm_num) (h2 : 0 < a₂ := by norm_num)
    (h3 : 0 < a₃ := by norm_num) (h4 : 0 < a₄ := by norm_num) (g1 : 0 < b₁ := by norm_num)
    (g2 : 0 < b₂ := by norm_num) (g3 : 0 < b₃ := by norm_num) (hw : 0 ≤ w := by norm_num)
    (hr0 : 0 ≤ r := by norm_num) (hr1 : r < 1 := by norm_num)
    (hstep : ∀ k : ℕ, (a₁ + k) * (a₂ + k) * (a₃ + k) * (a₄ + k) * w ≤
      r * ((b₁ + k) * (b₂ + k) * (b₃ + k) * (k + 1))) :
    1 + a₁ * a₂ * a₃ * a₄ / (b₁ * b₂ * b₃) * w ≤ F43 a₁ a₂ a₃ a₄ b₁ b₂ b₃ w := by
  let t : ℕ → ℝ := fun k => poch a₁ k * poch a₂ k * poch a₃ k * poch a₄ k /
    (poch b₁ k * poch b₂ k * poch b₃ k * k.factorial) * w ^ k
  have hnn : ∀ k, 0 ≤ t k := fun k => by
    have := pp h1 k; have := pp h2 k; have := pp h3 k
    have := pp h4 k; have := pp g1 k; have := pp g2 k
    have := pp g3 k
    positivity
  have hrec : ∀ k, t (k + 1) = t k * ((a₁ + k) * (a₂ + k) * (a₃ + k) * (a₄ + k) * w /
      ((b₁ + k) * (b₂ + k) * (b₃ + k) * (k + 1))) := by
    intro k
    have := pp g1 k; have := pp g2 k; have := pp g3 k
    have : (0 : ℝ) < b₁ + k := by positivity
    have : (0 : ℝ) < b₂ + k := by positivity
    have : (0 : ℝ) < b₃ + k := by positivity
    simp only [t, ps, Nat.factorial_succ, pow_succ]
    push_cast
    field_simp
  have hst : ∀ k, t (k + 1) ≤ r * t k := by
    intro k
    rw [hrec, mul_comm r]
    apply mul_le_mul_of_nonneg_left _ (hnn k)
    have : (0 : ℝ) < (b₁ + k) * (b₂ + k) * (b₃ + k) * (k + 1) := by positivity
    rw [div_le_iff₀ this]
    exact hstep k
  have h0 : t 0 = 1 := by simp [t, poch]
  obtain ⟨hs, -⟩ := ge2 t r h0 hnn hr0 hr1 hst
  have := hs.sum_le_tsum (Finset.range 2) (fun k _ => hnn k)
  have e : ∑ k ∈ Finset.range 2, t k = 1 + a₁ * a₂ * a₃ * a₄ / (b₁ * b₂ * b₃) * w := by
    simp [t, Finset.sum_range_succ, poch]
  rw [e] at this
  exact this

end M2

open M2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_261217.main) := by
  intro H
  have h := H (3 / 2) 2 3 ⟨1, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (1 / 10) (by norm_num) (by norm_num)
  have L1 := F1 (3 / 2) (3 / 2 + 1) (2 : ℝ) (1 / 10) (3 / 16) (hstep := fun k => by
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      push_cast
      nlinarith [sq_nonneg (k : ℝ)])
  have L2 := F1 (3 / 2) (3 / 2 + 1) (3 : ℝ) (1 / 10) (1 / 8) (hstep := fun k => by
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      push_cast
      nlinarith [sq_nonneg (k : ℝ)])
  have R := F4 (3 / 2) (3 / 2 + 1) (3 / 2 + 1 / 2) (3 / 2 + 1) (2 * (3 / 2) + 1) ((2 : ℕ) : ℝ) (2 * (3 / 2) - ((2 : ℕ) : ℝ)) (4 * (1 / 10) * (1 - 1 / 10)) (9 / 10) (hstep := fun k => by
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      push_cast
      nlinarith [pow_nonneg hk 2, pow_nonneg hk 3, pow_nonneg hk 4])
  rw [← h] at R
  have hprod : F21 (3 / 2) (3 / 2 + 1) (2 : ℝ) (1 / 10) *
      F21 (3 / 2) (3 / 2 + 1) (3 : ℝ) (1 / 10) ≤ (1 - 3 / 16)⁻¹ * (1 - 1 / 8)⁻¹ :=
    mul_le_mul L1.2 L2.2 L2.1 (by norm_num)
  norm_num at R hprod
  linarith
