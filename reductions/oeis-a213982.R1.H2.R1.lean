import OMAReductions.R_oeis_a213982_R1
import Mathlib

/-!
Credit: @Zihanbubu
Source: OEIS A213982
Count empty windows disjointly inside consecutive gaps. Truncate
the list of primes used by the variance at the final endpoint.
-/
namespace OMA.R_oeis_a213982_R1_H2_R1
open Finset Filter
open scoped Classical

def H1 : Prop := ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, 0 < M ∧ ∀ᶠ N : ℕ in atTop,
  let p := Nat.nth Nat.Prime
  let L := ⌊(M:ℝ)*Real.log N⌋₊
  (∑ x ∈ range (p N), ((((range (N+1)).filter
    (fun i => x < p i ∧ p i ≤ x+L)).card : ℝ) - M)^2) ≤
      (M:ℝ)^2 * (ε * (N * Real.log N))

def H2 : Prop := ∀ (p : ℕ → ℕ), StrictMono p → ∀ (N L : ℕ) (M : ℝ),
  M^2 * (∑ n ∈ Icc 1 N, ((p n - p (n-1) - L : ℕ) : ℝ)) ≤
    ∑ x ∈ range (p N), ((((range (N+1)).filter
      (fun i => x < p i ∧ p i ≤ x+L)).card : ℝ) - M)^2

lemma empty_cost : H2 := by
  intro p hp N L M
  let V := fun x : ℕ => ((((range (N+1)).filter
      (fun i => x < p i ∧ p i ≤ x+L)).card : ℝ) - M)^2
  have nonneg (x : ℕ) : 0 ≤ V x := sq_nonneg _
  have gap (j : ℕ) :
      M^2 * ((p (j+1)-p j-L : ℕ) : ℝ) ≤ ∑ x ∈ Ico (p j) (p (j+1)), V x := by
    have empty (x : ℕ) (hx : x ∈ Ico (p j) (p (j+1)-L)) : V x = M^2 := by
      obtain ⟨lo,hi⟩ := mem_Ico.mp hx
      have zero : (range (N+1)).filter (fun i => x < p i ∧ p i ≤ x+L) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro i h
        obtain ⟨_,a,b⟩ := mem_filter.mp h
        rcases le_or_gt i j with h|h
        · exact a.not_ge ((hp.monotone h).trans lo)
        have := hp.monotone (show j+1 ≤ i by omega)
        omega
      simp [V,zero]
    calc
      _ = ∑ x ∈ Ico (p j) (p (j+1)-L), M^2 := by
        rw [sum_const,Nat.card_Ico,nsmul_eq_mul,mul_comm]
        rw [show p (j+1)-p j-L = p (j+1)-L-p j by omega]
      _ = ∑ x ∈ Ico (p j) (p (j+1)-L), V x := sum_congr rfl fun x hx => (empty x hx).symm
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro x hx
          simp only [mem_Ico] at *
          omega
        exact fun x _ _ => nonneg x
  have bound (j : ℕ) :
      M^2 * (∑ n ∈ Icc 1 j, ((p n - p (n-1) - L : ℕ) : ℝ)) ≤ ∑ x ∈ range (p j), V x := by
    induction j with
    | zero => simpa using (sum_nonneg (s := range (p 0)) fun x _ => nonneg x)
    | succ j ih =>
      have h : Icc 1 (j+1) = insert (j+1) (Icc 1 j) := by
        ext x
        simp only [mem_insert,mem_Icc]
        omega
      rw [h,sum_insert (by simp),Nat.add_sub_cancel,mul_add,add_comm,
        ← sum_range_add_sum_Ico V (hp.monotone (Nat.le_succ j))]
      exact add_le_add ih (gap j)
  exact bound N

theorem main : H1 → H2 → OMA.R_oeis_a213982_R1.H2 := by
  intro moment cost ε he
  obtain ⟨M,hm,h⟩ := moment ε he
  refine ⟨M,hm,?_⟩
  filter_upwards [h] with N hN
  let p := Nat.nth Nat.Prime
  let L := ⌊(M:ℝ)*Real.log N⌋₊
  have sub := cost p (Nat.nth_strictMono Nat.infinite_setOfPred_prime) N L M
  apply le_of_mul_le_mul_left _ (show 0 < (M:ℝ)^2 by positivity)
  refine le_trans ?_ (sub.trans hN)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply sum_le_sum
  intro n _
  have le : (L:ℝ) ≤ M*Real.log N :=
    Nat.floor_le (mul_nonneg (by positivity) (Real.log_natCast_nonneg _))
  have diff : (p n:ℝ) ≤ ((p n - p (n-1) - L : ℕ):ℝ) + p (n-1) + L := by
    exact_mod_cast (show p n ≤ p n - p (n-1) - L + p (n-1) + L by omega)
  apply max_le (by positivity)
  change (p n:ℝ) - p (n-1) - M * Real.log N ≤ _
  linarith

end OMA.R_oeis_a213982_R1_H2_R1
