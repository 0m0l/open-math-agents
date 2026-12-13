import OMAReductions.R_oeis_a375262_R1
import Mathlib

namespace OMAProofA375262


lemma prod_ge (N : ℕ) :
    1 + ∑ k ∈ Finset.range N, (1 : ℚ) / (Nat.nth Nat.Prime k : ℚ) ≤
    ∏ k ∈ Finset.range N, (((Nat.nth Nat.Prime k : ℚ) + 1) / ((Nat.nth Nat.Prime k : ℚ) - 1)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hp : (Nat.nth Nat.Prime n).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n
    have h2 : (2 : ℚ) ≤ (Nat.nth Nat.Prime n : ℚ) := by exact_mod_cast hp.two_le
    set p : ℚ := (Nat.nth Nat.Prime n : ℚ)
    set S : ℚ := ∑ k ∈ Finset.range n, (1 : ℚ) / (Nat.nth Nat.Prime k : ℚ)
    have hS : 0 ≤ S := Finset.sum_nonneg fun k _ => by positivity
    have hp0 : 0 < p := by linarith
    have hr : 1 + 1 / p ≤ (p + 1) / (p - 1) := by
      have hpos : 0 < p - 1 := by linarith
      rw [le_div_iff₀ hpos]
      have e : (1 / p) * p = 1 := by field_simp
      have : 0 ≤ 1 / p := by positivity
      nlinarith
    have : 0 ≤ 1 / p := by positivity
    have h3 : (1 + S) * (1 + 1 / p) ≤ (∏ k ∈ Finset.range n, (((Nat.nth Nat.Prime k : ℚ) + 1) / ((Nat.nth Nat.Prime k : ℚ) - 1))) * ((p + 1) / (p - 1)) :=
      mul_le_mul ih hr (by positivity) (by linarith [ih])
    nlinarith [mul_nonneg hS this]

lemma main_aux : OMA.R_oeis_a375262_R1.H1 := by
  intro R
  by_contra hcon
  push_neg at hcon
  have hb : ∀ N : ℕ, ∑ k ∈ Finset.range N, (1 : ℝ) / (Nat.nth Nat.Prime k : ℝ) ≤ (R : ℝ) := by
    intro N
    have h1 := prod_ge N
    have h2 := hcon N
    have h3 : ∑ k ∈ Finset.range N, (1 : ℚ) / (Nat.nth Nat.Prime k : ℚ) ≤ R := by linarith
    have h4 : ((∑ k ∈ Finset.range N, (1 : ℚ) / (Nat.nth Nat.Prime k : ℚ) : ℚ) : ℝ) ≤ (R : ℝ) := by
      exact_mod_cast h3
    push_cast at h4
    exact h4
  have hsum : Summable (fun k : ℕ => (1 : ℝ) / (Nat.nth Nat.Prime k : ℝ)) :=
    summable_of_sum_range_le (fun k => by positivity) hb
  let f : ℕ → Nat.Primes := fun k => ⟨Nat.nth Nat.Prime k, Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k⟩
  have hinj : Function.Injective f := by
    intro a b h
    exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective (congrArg Subtype.val h)
  have hsurj : Function.Surjective f := by
    intro p
    refine ⟨Nat.count Nat.Prime p, ?_⟩
    apply Subtype.ext
    exact Nat.nth_count p.prop
  let e := Equiv.ofBijective f ⟨hinj, hsurj⟩
  have : Summable (fun p : Nat.Primes => (1 / p : ℝ)) := by
    rw [← e.summable_iff]
    exact hsum
  exact Nat.Primes.not_summable_one_div this

end OMAProofA375262

theorem OMA.solution : OMA.R_oeis_a375262_R1.H1 := OMAProofA375262.main_aux
