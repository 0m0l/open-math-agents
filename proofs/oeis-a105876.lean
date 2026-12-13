import OMAStatements.S_oeis_a105876
import Mathlib

open OMA.S_oeis_a105876 in
theorem OMA.solution : type_of% @OMA.S_oeis_a105876.main := by
  intro hA
  have hsq : ¬ IsSquare (-4 : ℤ) := by
    rintro ⟨r, hr⟩
    nlinarith [mul_self_nonneg r]
  have hmax : ∀ k : ℕ, (∃ b : ℤ, b ^ k = -4) → k ≤ 1 := by
    rintro k ⟨b, hb⟩
    by_contra hk
    have hk2 : 2 ≤ k := by omega
    have habs : |b| ^ k = 4 := by
      rw [← abs_pow, hb]
      norm_num
    rcases le_or_gt |b| 1 with h1 | h1
    · have : |b| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg b) h1
      linarith
    · have h2 : (2 : ℤ) ≤ |b| := h1
      rcases Nat.lt_or_ge k 3 with h3 | h3
      · have hk' : k = 2 := by omega
        subst hk'
        nlinarith [sq_nonneg b]
      · have h8 : (2 : ℤ) ^ 3 ≤ |b| ^ k :=
          (pow_le_pow_left₀ (by norm_num) h2 3).trans (pow_le_pow_right₀ (by linarith) h3)
        norm_num at h8
        linarith
  have hsf : Squarefree (-1 : ℤ) := (isUnit_one.neg).squarefree
  have h := hA (-4) 1 (-1) 2 (by norm_num) hsq ⟨-4, by norm_num⟩ hmax hsf (by norm_num)
  have hd : artinDensity 1 (-1) = artinConstant := by
    unfold artinDensity
    rw [if_neg (by decide)]
    unfold artinFactor artinConstant
    refine tprod_congr (fun q => ?_)
    rw [if_neg (fun hq => q.prop.ne_one (Nat.dvd_one.mp hq))]
  rw [hd] at h
  exact h
