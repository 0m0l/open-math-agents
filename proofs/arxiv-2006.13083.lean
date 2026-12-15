import OMAStatements.S_arxiv_2006_13083
import Mathlib

open Polynomial

theorem OMA.vanish (g : ℤ[X]) (hg : g.coeff 0 = 0) (m k : ℕ) (h : k < m) :
    (g ^ m).coeff k = 0 := by
  have hX : X ∣ g := X_dvd_iff.mpr hg
  obtain ⟨q, hq⟩ := pow_dvd_pow_of_dvd hX m
  rw [hq, coeff_X_pow_mul']
  simp [show ¬ m ≤ k by omega]

theorem OMA.expand (g : ℤ[X]) (hg : g.coeff 0 = 0) (k n : ℕ) (hn : k ≤ n) :
    ((g + 1) ^ n).coeff k = ∑ m ∈ Finset.range (k+1), (g ^ m).coeff k * (n.choose m : ℤ) := by
  rw [add_pow, finsetSum_coeff]
  have : ∀ m, (g ^ m * 1 ^ (n - m) * (n.choose m : ℤ[X])).coeff k = (g ^ m).coeff k * (n.choose m : ℤ) := by
    intro m
    rw [one_pow, mul_one, ← Polynomial.C_eq_natCast, coeff_mul_C]
  simp only [this]
  symm
  apply Finset.sum_subset
  · intro x hx; simp at hx ⊢; omega
  · intro x hx hx'
    simp at hx hx'
    rw [OMA.vanish g hg x k (by omega), zero_mul]

theorem OMA.coeffPoly : ∀ f : Polynomial ℤ, (f.coeff 0 = 0 ∨ f.coeff 0 = 1) →
    ∀ k : ℕ, ∃ p : Polynomial ℚ, ∃ N : ℕ, ∀ n ≥ N,
      p.eval (n : ℚ) = (((f ^ n).coeff k : ℤ) : ℚ) := by
  intro f hf k
  rcases hf with h0 | h1
  · refine ⟨0, k+1, fun n hn => ?_⟩
    rw [OMA.vanish f h0 n k (by omega)]
    simp
  · set g := f - 1 with hgdef
    have hg : g.coeff 0 = 0 := by simp [g, h1]
    have hf : f = g + 1 := by simp [g]
    refine ⟨∑ m ∈ Finset.range (k+1), C (((g ^ m).coeff k : ℚ) / (m.factorial : ℚ)) * descPochhammer ℚ m, k, fun n hn => ?_⟩
    rw [hf, OMA.expand g hg k n hn, eval_finsetSum]
    push_cast
    apply Finset.sum_congr rfl
    intro m hm
    rw [eval_mul, eval_C, descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    have : (m.factorial : ℚ) ≠ 0 := by positivity
    field_simp

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_13083.main := by
  intro f hf j
  rcases lt_or_ge j 0 with hj | hj
  · refine ⟨0, 0, fun n _ => ?_⟩
    simp [OMA.S_arxiv_2006_13083.integerCoeff, not_le.mpr hj]
  · obtain ⟨p, N, hp⟩ := OMA.coeffPoly f hf j.toNat
    refine ⟨p, N, fun n hn => ?_⟩
    rw [hp n hn]
    simp [OMA.S_arxiv_2006_13083.integerCoeff, hj]
