import FormalConjectures.Wikipedia.Dickson
import Mathlib.Tactic

/-! A finite Haar identity for two translated prime indicators in dyadic odd blocks. -/

open Finset

namespace OMA.R_Dickson_generalized_twin_primes_R2

/-- The ordinary prime number theorem gives this one-prime lower bound in
fixed translates of dyadic blocks of odd integers. -/
def H1 : Prop := ∀ d : ℕ, ∃ T : ℕ, ∀ t ≥ T,
  2 * (2 : ℤ) ^ t < (t : ℤ) * ∑ i ∈ range (2 ^ t),
    (if (2 * (2 ^ t + i + d) + 1).Prime then (1 : ℤ) else 0)

/-- Signed correlation of successive dyadic residue-class imbalances. -/
def H2 : Prop := ∀ k : ℕ, 0 < k → ∀ T : ℕ, ∃ t ≥ T,
  let count (d j r : ℕ) : ℤ := ∑ i ∈ range (2 ^ (t - j)),
    if (2 * (2 ^ t + (r + 2 ^ j * i) + d) + 1).Prime then 1 else 0
  let bias (d j r : ℕ) := count d (j + 1) r - count d (j + 1) (2 ^ j + r);
  -(4 * ((2 : ℤ) ^ t) ^ 2) ≤ (t : ℤ) ^ 2 *
    ∑ j ∈ range t, (2 : ℤ) ^ j * ∑ r ∈ range (2 ^ j), bias 0 j r * bias k j r

lemma even_odd_sum (f : ℕ → ℤ) (n : ℕ) :
    ∑ i ∈ range (2 * n), f i = (∑ i ∈ range n, f (2 * i)) + ∑ i ∈ range n, f (2 * i + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega]
    simp only [sum_range_succ, ih]
    ring

/-- Each parent count is the sum of its two child residue counts. -/
lemma split_residue (f : ℕ → ℤ) (t j r : ℕ) (hj : j < t) :
    ∑ i ∈ range (2 ^ (t - j)), f (r + 2 ^ j * i) =
      (∑ i ∈ range (2 ^ (t - (j + 1))), f (r + 2 ^ (j + 1) * i)) +
        ∑ i ∈ range (2 ^ (t - (j + 1))), f (2 ^ j + r + 2 ^ (j + 1) * i) := by
  have he : t - j = (t - (j + 1)) + 1 := by omega
  rw [he, pow_succ', even_odd_sum]
  congr 1 <;> apply sum_congr rfl <;> intro i hi <;> congr 1 <;> rw [pow_succ] <;> ring

/-- Finite Haar identity in two binary residue trees. The finest common count is
exactly the product of the two root counts plus the signed detail terms, after scaling. -/
lemma residue_identity (a b : ℕ → ℕ → ℤ) (t : ℕ)
    (ha : ∀ j < t, ∀ r, a j r = a (j + 1) r + a (j + 1) (2 ^ j + r))
    (hb : ∀ j < t, ∀ r, b j r = b (j + 1) r + b (j + 1) (2 ^ j + r)) :
    (2 : ℤ) ^ t * (∑ r ∈ range (2 ^ t), a t r * b t r) = a 0 0 * b 0 0 +
      ∑ j ∈ range t, (2 : ℤ) ^ j * ∑ r ∈ range (2 ^ j),
        (a (j + 1) r - a (j + 1) (2 ^ j + r)) * (b (j + 1) r - b (j + 1) (2 ^ j + r)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have prev := ih (fun j hj => ha j (by omega)) (fun j hj => hb j (by omega))
    rw [sum_range_succ, ← add_assoc, ← prev]
    rw [show (2:ℕ) ^ (t + 1) = 2 ^ t + 2 ^ t by rw [pow_succ]; omega, sum_range_add]
    rw [pow_succ]
    have step : (2 : ℤ) * ((∑ r ∈ range (2 ^ t), a (t + 1) r * b (t + 1) r) +
        ∑ r ∈ range (2 ^ t), a (t + 1) (2 ^ t + r) * b (t + 1) (2 ^ t + r)) =
        (∑ r ∈ range (2 ^ t), a t r * b t r) + ∑ r ∈ range (2 ^ t),
        (a (t + 1) r - a (t + 1) (2 ^ t + r)) * (b (t + 1) r - b (t + 1) (2 ^ t + r)) := by
      rw [← sum_add_distrib, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro r hr
      rw [ha t (by omega) r, hb t (by omega) r]
      ring
    rw [mul_assoc, step, mul_add]

/-- The one-prime lower bound and the cofinal signed estimate imply the assigned conjecture. -/
theorem main : H1 → H2 → type_of% @Dickson.generalized_twin_primes := by
  intro one imbalance k hk
  apply Set.infinite_coe_iff.mpr
  apply Set.infinite_of_forall_exists_gt
  intro M
  obtain ⟨T₀, h₀⟩ := one 0
  obtain ⟨Tₖ, hₖ⟩ := one k
  obtain ⟨t, ht, hE⟩ := imbalance k hk (max M (max T₀ Tₖ))
  let f (d i : ℕ) : ℤ := if (2 * (2 ^ t + i + d) + 1).Prime then 1 else 0
  let a (d j r : ℕ) : ℤ := ∑ i ∈ range (2 ^ (t - j)), f d (r + 2 ^ j * i)
  let bias (d j r : ℕ) := a d (j + 1) r - a d (j + 1) (2 ^ j + r)
  let E : ℤ := ∑ j ∈ range t, (2 : ℤ) ^ j * ∑ r ∈ range (2 ^ j), bias 0 j r * bias k j r
  change - (4 * ((2 : ℤ) ^ t) ^ 2) ≤ (t : ℤ) ^ 2 * E at hE
  have split (d j : ℕ) (hj : j < t) (r : ℕ) :
      a d j r = a d (j + 1) r + a d (j + 1) (2 ^ j + r) := split_residue (f d) t j r hj
  have identity := residue_identity (a 0) (a k) t (split 0) (split k)
  change (2 : ℤ) ^ t * (∑ r ∈ range (2 ^ t), a 0 t r * a k t r) = a 0 0 0 * a k 0 0 + E at identity
  have root (d : ℕ) : a d 0 0 = ∑ i ∈ range (2 ^ t), f d i := by simp [a]
  have left : 2 * (2 : ℤ) ^ t < (t : ℤ) * a 0 0 0 := by
    rw [root]
    exact h₀ t (by omega)
  have right : 2 * (2 : ℤ) ^ t < (t : ℤ) * a k 0 0 := by
    rw [root]
    exact hₖ t (by omega)
  have product := mul_lt_mul_of_pos_right left (lt_trans (by positivity) right)
  have product' := mul_lt_mul_of_pos_left right (show 0 < 2 * (2 : ℤ) ^ t by positivity)
  have leaf (d r : ℕ) : a d t r = f d r := by simp [a]
  have witness : ∃ i ∈ range (2 ^ t), (2 * (2 ^ t + i) + 1).Prime ∧ (2 * (2 ^ t + i + k) + 1).Prime := by
    by_contra! none
    have hz : (∑ r ∈ range (2 ^ t), a 0 t r * a k t r) = 0 := by
      apply sum_eq_zero
      intro r hr
      rw [leaf, leaf]
      by_cases hp : (2 * (2 ^ t + r) + 1).Prime
      · simp [f, hp, none r hr hp]
      · simp [f, hp]
    rw [hz, mul_zero] at identity
    have scaled := congrArg (fun x : ℤ => (t : ℤ) ^ 2 * x) identity
    nlinarith only [product, product', hE, scaled]
  obtain ⟨i, hi, hp, hq⟩ := witness
  have large := t.lt_two_pow_self
  refine ⟨2 * (2 ^ t + i) + 1, ⟨hp, ?_⟩, by omega⟩
  simpa only [show 2 * (2 ^ t + i) + 1 + 2 * k = 2 * (2 ^ t + i + k) + 1 by omega] using hq

end OMA.R_Dickson_generalized_twin_primes_R2
