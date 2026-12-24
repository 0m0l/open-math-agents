import OMAStatements.S_oeis_a332300
import Mathlib
open Finset ZMod Nat
namespace OMA.A332300
abbrev R (p : ℕ) [Fact p.Prime] := (Rat.padicValuation p).integer
variable {p : ℕ} [Fact p.Prime]
lemma I {x : ℚ} : x ∈ R p ↔ ¬ p ∣ x.den :=
  (Valuation.mem_integer_iff _ _).trans Rat.padicValuation_le_one_iff
lemma P {q : ℕ} (h : q.Prime) : (p : ℚ) * (1 / q) ∈ R p := by
  by_cases e : q = p
  · subst p
    simp [h.ne_zero]
  · apply mul_mem (natCast_mem _ _)
    simpa [I, h.ne_zero, prime_dvd_prime_iff_eq Fact.out h] using Ne.symm e
lemma B (i : ℕ) : (p : ℚ) * bernoulli i ∈ R p := by
  rcases even_or_odd' i with ⟨k, rfl | rfl⟩
  · obtain ⟨z, h⟩ := Bernoulli.vonStaudt_clausen k
    rw [eq_sub_of_add_eq h.symm, mul_sub, mul_sum]
    exact sub_mem (mul_mem (natCast_mem _ _) (intCast_mem _ _))
      (sum_mem fun q h => P (mem_filter.mp h).2.1)
  · cases k with
    | zero => simpa [bernoulli_one, neg_div, one_div] using neg_mem (P (p := p) prime_two)
    | succ k => rw [bernoulli_eq_zero_of_odd ⟨_, rfl⟩ (by omega)]; simp
lemma S (a : p.Prime) (j : 3 < p) :
    (p : ℤ) ^ 2 ∣ ∑ k ∈ range p, (k : ℤ) ^ (2 * p) := by
  let f (k : ℕ) := (k : ZMod (p ^ 2)) ^ (2 * p)
  let g (x : ZMod p) := f x.val
  have l (k : ℕ) : g k = f k := by
    suffices ∀ a b : ℕ, a ≡ b [MOD p] → f a = f b by
      exact this _ k (by simpa [val_natCast] using mod_modEq k p)
    intro a b h
    have e : (((a : ℤ) ^ p : ℤ) : ZMod (p ^ 2)) = ((b : ℤ) ^ p : ℤ) := by
      rw [intCast_eq_intCast_iff_dvd_sub]
      simpa using dvd_sub_pow_of_dvd_sub (modEq_iff_dvd.mp h) 1
    push_cast at e
    simp only [f, mul_comm 2 p, pow_mul, e]
  have m (k : ℕ) (h : 0 < k) (l : k < p) : (k : ZMod p) ≠ 0 :=
    fun e => l.not_ge (le_of_dvd h ((natCast_eq_zero_iff ..).mp e))
  have u (x : ZMod p) : g (2 * x) = 2 ^ (2 * p) * g x := by
    rw [show (2 * x : ZMod p) = ((2 * x.val : ℕ) : ZMod p) by simp, l]
    simp [f, g, mul_pow]
  have w : ∑ k ∈ range p, f k = ∑ x : ZMod p, g x :=
    sum_bij' (fun k _ => (k : ZMod p)) (fun x _ => x.val)
      (fun _ _ => mem_univ _) (fun x _ => mem_range.mpr (val_lt x))
      (fun k h => val_cast_of_lt (mem_range.mp h))
      (fun x _ => natCast_zmod_val x) (fun k _ => (l k).symm)
  have n : ¬ (p : ℤ) ∣ (2 : ℤ) ^ (2 * p) - 1 := by
    intro h
    have e := (intCast_zmod_eq_zero_iff_dvd _ _).mpr h
    push_cast at e
    rw [mul_comm, pow_mul, pow_card] at e
    apply m 3 (by decide) j
    push_cast
    linear_combination e
  apply (IsCoprime.pow_left ((prime_iff_prime_int.mp a).irreducible.coprime_iff_not_dvd.mpr n)).dvd_of_dvd_mul_left
  rw [← Nat.cast_pow, ← intCast_zmod_eq_zero_iff_dvd]
  push_cast
  change (2 ^ (2 * p) - 1) * ∑ k ∈ range p, f k = 0
  rw [w, sub_mul, one_mul, sub_eq_zero, mul_sum]
  simpa only [← u] using Fintype.sum_equiv (Equiv.mulLeft₀ (2 : ZMod p) (m 2 (by decide) (by omega))) (fun x => g (2 * x)) g (fun _ => rfl)
def T (p i : ℕ) : ℚ :=
  bernoulli i * ((2 * p + 1).choose i) * (p : ℚ) ^ (2 * p + 1 - i) / ((2 * p : ℕ) + 1 : ℚ)
lemma L {i : ℕ} (j : i < 2 * p) : T p i / (p : ℚ) ^ 2 ∈ R p := by
  have a := (Fact.out : p.Prime)
  have z : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 a.ne_zero
  have v : 1 / ((2 * p + 1 : ℕ) : ℚ) ∈ R p := by
    rw [I, one_div, Rat.inv_natCast_den, if_neg (Nat.succ_ne_zero _),
      Nat.dvd_add_right (dvd_mul_left p 2), Nat.dvd_one]
    exact a.ne_one
  unfold T
  by_cases h : i = 2 * p - 1
  · have := a.one_lt
    rw [bernoulli_eq_zero_of_odd ⟨p - 1, by omega⟩ (by omega)]
    simp
  · convert mul_mem (mul_mem (mul_mem (B i) (natCast_mem _ ((2 * p + 1).choose i)))
       (pow_mem (natCast_mem _ p) (2 * p - 2 - i))) v using 1
    rw [show 2 * p + 1 - i = (2 * p - 2 - i) + 3 by omega, pow_add]
    push_cast
    field_simp
end OMA.A332300
open OMA.A332300
theorem OMA.solution : type_of% @OMA.S_oeis_a332300.main := by
  intro p a j
  have : Fact p.Prime := ⟨a⟩
  have z : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 a.ne_zero
  obtain ⟨c, d⟩ := S a j
  have q : (∑ k ∈ range p, (k : ℚ) ^ (2 * p)) = (p : ℚ) ^ 2 * c := by exact_mod_cast d
  rw [sum_range_pow, sum_range_succ, choose_succ_self_right,
    show 2 * p + 1 - 2 * p = 1 by omega, pow_one] at q
  let y : ℚ := c - (∑ i ∈ range (2 * p), T p i) / (p : ℚ) ^ 2
  have k : y ∈ R p := by
    unfold y
    rw [sum_div]
    exact sub_mem (intCast_mem _ _) (sum_mem fun i j => L (mem_range.mp j))
  have e : bernoulli (2 * p) = p * y := by
    change (∑ i ∈ range (2 * p), T p i) + _ = _ at q
    push_cast at q
    unfold y
    field_simp at q ⊢
    linear_combination q
  rw [e, Rat.mul_num]
  have o := (a.coprime_iff_not_dvd.mpr (I.mp k)).mul_left y.reduced
  simp [Int.natAbs_mul, o.gcd_eq_one]
