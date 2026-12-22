import FormalConjectures.Wikipedia.GoldbachConjecture
import Mathlib

/-!
# Cyclic correlation in two prime progressions

Write the target as 6m + r + s with r and s in {1,5}. Use the open
index interval 0 < a < m for both progressions. Orthogonality modulo m
then singles out a + b = m exactly. The two excluded endpoints matter
because otherwise the frequencies would also detect 0 or 2m.

The zero frequency contributes at least 4m² under the first estimate.
The second estimate permits a signed loss of 3m² across all other
frequencies. Both estimates remain open here. The finite range through
130 is checked independently.
-/

namespace OMA.R_GoldbachConjecture_goldbach_R6

open Finset

private def indices (m r : ℕ) : Finset ℕ :=
  (Ico 1 m).filter (fun a => Nat.Prime (6*a+r))

private noncomputable def weight (r a : ℕ) : ℝ := Real.log (6*a+r : ℕ)

private noncomputable def spectrum (m : ℕ) [NeZero m] (r : ℕ) (t : ZMod m) : ℂ :=
  ∑ a ∈ indices m r, (weight r a : ℂ) * ZMod.stdAddChar ((a : ZMod m) * t)

private lemma at_zero (m : ℕ) [NeZero m] (r : ℕ) :
    spectrum m r 0 = ((∑ a ∈ indices m r, weight r a : ℝ) : ℂ) := by
  simp [spectrum, AddChar.map_zero_eq_one]

private lemma orthogonal (m : ℕ) [NeZero m] (k : ℕ) (hk : 0 < k) (hu : k < 2*m) :
    (∑ t : ZMod m, ZMod.stdAddChar ((k : ZMod m) * t)) =
      if k = m then (m : ℂ) else 0 := by
  split
  · next he =>
      subst k
      simp [AddChar.map_zero_eq_one, ZMod.card]
  · next he =>
      have hn : (k : ZMod m) ≠ 0 := fun h =>
        he (Nat.eq_of_dvd_of_lt_two_mul hk.ne' ((ZMod.natCast_eq_zero_iff k m).mp h) hu)
      exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar m hn)

private lemma correlation (m : ℕ) [NeZero m] (r s : ℕ) :
    (∑ t : ZMod m, spectrum m r t * spectrum m s t) =
      ∑ a ∈ indices m r, ∑ b ∈ indices m s,
        (weight r a : ℂ) * (weight s b : ℂ) * (if a+b = m then (m : ℂ) else 0) := by
  unfold spectrum
  simp_rw [sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b hb => ?_
  obtain ⟨ha₁, ha₂⟩ := mem_Ico.mp (mem_filter.mp ha).1
  obtain ⟨hb₁, hb₂⟩ := mem_Ico.mp (mem_filter.mp hb).1
  rw [← orthogonal m (a+b) (by omega) (by omega), mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [Nat.cast_add, add_mul, AddChar.map_add_eq_mul]
  ring

/-- A lower bound for the logarithmic prime mass in each progression. -/
def H1 : Prop :=
  ∀ m : ℕ, 20 ≤ m → ∀ r : ℕ, r = 1 ∨ r = 5 →
    2 * (m : ℝ) ≤ ∑ a ∈ (Ico 1 m).filter (fun a => Nat.Prime (6*a+r)),
      Real.log (6*a+r : ℕ)

/-- One-sided cancellation in the nonzero frequencies, without taking
absolute values or conjugating either factor. -/
def H2 : Prop :=
  ∀ (m : ℕ) [NeZero m], 20 ≤ m → ∀ r s : ℕ, (r = 1 ∨ r = 5) → (s = 1 ∨ s = 5) →
    let F := fun (d : ℕ) (t : ZMod m) =>
      ∑ a ∈ (Ico 1 m).filter (fun a => Nat.Prime (6*a+d)),
        (Real.log (6*a+d : ℕ) : ℂ) * ZMod.stdAddChar ((a : ZMod m) * t)
    (-3 : ℝ) * (m : ℝ)^2 ≤ (∑ t ∈ (univ : Finset (ZMod m)).erase 0, F r t * F s t).re

section Proof

private lemma positive_mass (h1 : H1) (h2 : H2) (m : ℕ) [NeZero m] (hm : 20 ≤ m)
    (r s : ℕ) (hr : r = 1 ∨ r = 5) (hs : s = 1 ∨ s = 5) :
    0 < (∑ t : ZMod m, spectrum m r t * spectrum m s t).re := by
  have hminor : -3 * (m : ℝ)^2 ≤
      (∑ t ∈ (univ : Finset (ZMod m)).erase 0, spectrum m r t * spectrum m s t).re :=
    h2 m hm r s hr hs
  have hmajor : 2 * (m : ℝ) * (2 * m) ≤
      (∑ a ∈ indices m r, weight r a) * (∑ b ∈ indices m s, weight s b) :=
    mul_le_mul (h1 m hm r hr) (h1 m hm s hs) (by positivity)
      (le_trans (by positivity) (h1 m hm r hr))
  rw [← sum_erase_add _ _ (mem_univ (0 : ZMod m)), Complex.add_re, at_zero, at_zero,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  nlinarith only [hmajor, hminor, sq_pos_of_pos hm']

private lemma pair (h1 : H1) (h2 : H2) (m : ℕ) (hm : 20 ≤ m)
    (r s : ℕ) (hr : r = 1 ∨ r = 5) (hs : s = 1 ∨ s = 5) :
    ∃ p q : ℕ, Prime p ∧ Prime q ∧ 6*m+r+s = p+q := by
  let _ : NeZero m := ⟨by omega⟩
  have hpos := positive_mass h1 h2 m hm r s hr hs
  rw [correlation] at hpos
  obtain ⟨a, ha, hne⟩ := exists_ne_zero_of_sum_ne_zero
    (fun h => (ne_of_gt hpos) (congrArg Complex.re h))
  obtain ⟨b, hb, hab⟩ := exists_ne_zero_of_sum_ne_zero hne
  have he : a+b = m := by
    by_contra h
    simp [h] at hab
  exact ⟨6*a+r, 6*b+s, Nat.prime_iff.mp (mem_filter.mp ha).2,
    Nat.prime_iff.mp (mem_filter.mp hb).2, by omega⟩

private lemma small : ∀ i : Fin 66, 2 ≤ i.val →
    ∃ p : Fin 32, p.val ≤ 2*i.val ∧ p.val.Prime ∧ (2*i.val-p.val).Prime := by
  decide +kernel

end Proof

theorem main : H1 → H2 → type_of% @GoldbachConjecture.goldbach := by
  intro h1 h2 n hn he
  obtain ⟨i, hi⟩ := he
  by_cases h : n ≤ 130
  · obtain ⟨p, hp, hprim, hcomp⟩ := small ⟨i, by omega⟩ (by simp; omega)
    change p.val ≤ 2*i at hp
    exact ⟨p.val, 2*i-p.val, Nat.prime_iff.mp hprim, Nat.prime_iff.mp hcomp, by omega⟩
  by_cases h0 : n % 6 = 0
  · rw [show n = 6*(n/6-1)+1+5 by omega]
    exact pair h1 h2 _ (by omega) 1 5 (Or.inl rfl) (Or.inr rfl)
  by_cases h2' : n % 6 = 2
  · rw [show n = 6*(n/6)+1+1 by omega]
    exact pair h1 h2 _ (by omega) 1 1 (Or.inl rfl) (Or.inl rfl)
  rw [show n = 6*(n/6-1)+5+5 by omega]
  exact pair h1 h2 _ (by omega) 5 5 (Or.inr rfl) (Or.inr rfl)

end OMA.R_GoldbachConjecture_goldbach_R6
