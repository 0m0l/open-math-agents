import OMAStatements.S_mo_179242
import Mathlib

namespace OMA.P179242

noncomputable def f (s : ℝ) (p : ℕ) : ℝ := -Real.log (1 - (p : ℝ) ^ (-s))

theorem bounds_x (x : ℝ) (h0 : 0 < x) (h1 : x ≤ 1 / 2) :
    0 < -Real.log (1 - x) ∧ -Real.log (1 - x) ≤ 2 * x := by
  constructor
  · have : Real.log (1 - x) < 0 := Real.log_neg (by linarith) (by linarith)
    linarith
  · have h2 := Real.one_sub_inv_le_log_of_pos (show 0 < 1 - x by linarith)
    have h3 : (1 - x)⁻¹ ≤ 1 + 2 * x := by
      rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
      nlinarith
    linarith

theorem bounds (s : ℝ) (hs : 1 < s) (p : ℕ) (hp : p.Prime) :
    0 < f s p ∧ f s p ≤ 2 * (p : ℝ) ^ (-s) := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hx0 : 0 < (p : ℝ) ^ (-s) := Real.rpow_pos_of_pos (by linarith) _
  have hx1 : (p : ℝ) ^ (-s) ≤ 1 / 2 := by
    have h4 : (p : ℝ) ^ (-s) ≤ (p : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rw [Real.rpow_neg_one] at h4
    have h5 : (p : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2
    linarith
  exact bounds_x _ hx0 hx1

theorem nonneg (s : ℝ) (hs : 1 < s) (S : Set ℕ) (hS : ∀ p ∈ S, p.Prime) (n : ℕ) :
    0 ≤ S.indicator (f s) n := by
  by_cases hn : n ∈ S
  · rw [Set.indicator_of_mem hn]
    exact (bounds s hs n (hS n hn)).1.le
  · rw [Set.indicator_of_notMem hn]

theorem summ (s : ℝ) (hs : 1 < s) (S : Set ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Summable (S.indicator (f s)) := by
  have hg : Summable (fun n : ℕ => 2 * (n : ℝ) ^ (-s)) :=
    (Real.summable_nat_rpow.2 (by linarith)).mul_left 2
  refine Summable.of_nonneg_of_le (nonneg s hs S hS) (fun n => ?_) hg
  by_cases hn : n ∈ S
  · rw [Set.indicator_of_mem hn]
    exact (bounds s hs n (hS n hn)).2
  · rw [Set.indicator_of_notMem hn]
    have : 0 ≤ (n : ℝ) ^ (-s) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    linarith

theorem symm_prime (A B : Set ℕ) (hA : ∀ p ∈ A, p.Prime) (hB : ∀ p ∈ B, p.Prime) :
    ∀ p ∈ symmDiff A B, p.Prime := by
  intro p hp
  rcases Set.mem_symmDiff.1 hp with h | h
  · exact hA p h.1
  · exact hB p h.1

end OMA.P179242

open OMA.P179242 in
theorem OMA.solution : type_of% @OMA.S_mo_179242.main := by
  intro s hs d P Q R hP hQ hR
  have key : ∀ A B : Set ℕ, d A B = ∑' n, (symmDiff A B).indicator (f s) n :=
    fun A B => tsum_subtype (symmDiff A B) (f s)
  have hPQ := symm_prime P Q hP hQ
  have hQR := symm_prime Q R hQ hR
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [key, symmDiff_self]
    simp
  · rw [key, key, symmDiff_comm]
  · intro h0
    rw [key] at h0
    by_contra hne
    have hnon : (symmDiff P Q).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro he
      exact hne (symmDiff_eq_bot.1 he)
    obtain ⟨p, hp⟩ := hnon
    have hle := (summ s hs _ hPQ).le_tsum p (fun j _ => nonneg s hs _ hPQ j)
    rw [Set.indicator_of_mem hp] at hle
    linarith [(bounds s hs p (hPQ p hp)).1]
  · rw [key, key, key, ← Summable.tsum_add (summ s hs _ hPQ) (summ s hs _ hQR)]
    refine Summable.tsum_le_tsum (fun n => ?_) (summ s hs _ (symm_prime P R hP hR))
      ((summ s hs _ hPQ).add (summ s hs _ hQR))
    have hn : n ∈ symmDiff P R → n ∈ symmDiff P Q ∨ n ∈ symmDiff Q R := by
      simp only [Set.mem_symmDiff]
      tauto
    have a1 := nonneg s hs _ hPQ n
    have a2 := nonneg s hs _ hQR n
    by_cases h : n ∈ symmDiff P R
    · rw [Set.indicator_of_mem h]
      rcases hn h with h1 | h1
      · rw [Set.indicator_of_mem h1] at a1 ⊢
        linarith
      · rw [Set.indicator_of_mem h1] at a2 ⊢
        linarith
    · rw [Set.indicator_of_notMem h]
      linarith
