import OMAReductions.R_oeis_a070788_R1
import Mathlib

/-!
# First collisions for Reverse and Add!

Credit: @pankajarm. Statement by Sudharsan Rajendiran (OEIS A070788).
This refines the same-class problem of @theopavlove (PR #292922).

No listed seed has a predecessor. At a first meeting away from the seeds, the
two distinct predecessors must therefore satisfy a digit constraint. With the
same number of digits their symmetric pair sums must agree *before* carrying.
For different widths, the larger number starts with one and ends with zero,
and the common value ends with one. Only the exclusion of these configurations
on the specified trajectories remains open.
-/

namespace OMA.R_oeis_a070788_R1_H2_R1
open OMA.S_oeis_a070788

/-- None of the 53 starting values belongs to the image of Reverse and Add. -/
def H1 : Prop := ∀ n : ℕ, T n ∉ terms

/-- Decimal evaluation is injective on symmetric words of fixed length with
coefficients from zero through eighteen, even though carries are possible. -/
def H2 : Prop :=
  ∀ a b : List ℕ, a.length = b.length → a.reverse = a → b.reverse = b →
    (∀ x ∈ a, x ≤ 18) → (∀ x ∈ b, x ≤ 18) →
    Nat.ofDigits 10 a = Nat.ofDigits 10 b → a = b

/-- The only possible carry across a width boundary. -/
def H3 : Prop :=
  ∀ n m : ℕ, (Nat.digits 10 n).length < (Nat.digits 10 m).length → T n = T m →
    let L := (Nat.digits 10 n).length
    10^L ≤ m ∧ m < 2*10^L ∧ m % 10 = 0 ∧ T n % 10 = 1

/-- Orbit exclusion at distinct predecessors. In the mixed-width window the
loss under reversal must not cancel the gap between the two predecessors. -/
def H4 : Prop :=
  ∀ x ∈ terms, ∀ y ∈ terms, x ≠ y → (3 ∣ x ↔ 3 ∣ y) → (9 ∣ x ↔ 9 ∣ y) →
    ∀ i j : ℕ,
      let n := T^[i] x
      let m := T^[j] y
      let a := Nat.digits 10 n
      let b := Nat.digits 10 m
      n ≠ m →
      (a.length = b.length →
        List.zipWith (· + ·) a a.reverse ≠ List.zipWith (· + ·) b b.reverse) ∧
      (a.length < b.length → 10^a.length ≤ m → m < 2*10^a.length →
        m % 10 = 0 → T n % 10 = 1 → rev n ≠ m - n + rev m)


lemma folded (n : ℕ) :
    let d := Nat.digits 10 n
    let w := List.zipWith (· + ·) d d.reverse
    w.length = d.length ∧ w.reverse = w ∧ (∀ x ∈ w, x ≤ 18) ∧ Nat.ofDigits 10 w = T n := by
  intro d w
  have heq : d.length = d.reverse.length := (List.length_reverse).symm
  refine ⟨by simp [w], ?_, ?_, ?_⟩
  · unfold w
    rw [List.reverse_zipWith heq, List.reverse_reverse]
    exact List.zipWith_comm_of_comm Nat.add_comm
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    unfold w at hi ⊢
    rw [List.getElem_zipWith]
    refine Nat.add_le_add (b := 9) (d := 9) ?_ ?_
    · exact Nat.le_of_lt_succ (Nat.digits_lt_base (m := n) (by decide : 1 < 10)
        (List.getElem_mem ..))
    · exact Nat.le_of_lt_succ (Nat.digits_lt_base (m := n) (by decide : 1 < 10)
        (List.mem_reverse.mp (List.getElem_mem ..)))
  · unfold w
    rw [← Nat.ofDigits_add_ofDigits_eq_ofDigits_zipWith_of_length_eq heq]
    simp only [d, Nat.ofDigits_digits, T, rev]

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a070788_R1.H2 := by
  intro hs hu hc ho
  have step : ∀ x ∈ terms, ∀ y ∈ terms, x ≠ y → (3 ∣ x ↔ 3 ∣ y) → (9 ∣ x ↔ 9 ∣ y) →
      ∀ i j : ℕ, T^[i] x ≠ T^[j] y →
      (Nat.digits 10 (T^[i] x)).length ≤ (Nat.digits 10 (T^[j] y)).length →
      T (T^[i] x) ≠ T (T^[j] y) := by
    intro x hx y hy hxy h3 h9 i j hne hw h
    have banned := ho x hx y hy hxy h3 h9 i j hne
    rcases hw.eq_or_lt with he|hl
    · obtain ⟨la, ra, ba, va⟩ := folded (T^[i] x)
      obtain ⟨lb, rb, bb, vb⟩ := folded (T^[j] y)
      exact banned.1 he (hu _ _ (la.trans (he.trans lb.symm)) ra rb ba bb
        (va.trans (h.trans vb.symm)))
    · obtain ⟨lo, hi, hz, ht⟩ := hc _ _ hl h
      apply banned.2 hl lo hi hz ht
      have hn := Nat.lt_base_pow_length_digits (m := T^[i] x) (show 1 < 10 by decide)
      change T^[i] x + rev (T^[i] x) = T^[j] y + rev (T^[j] y) at h
      omega
  intro x hx y hy hxy h3 h9 i
  induction i with
  | zero =>
    intro j
    cases j with
    | zero => exact hxy
    | succ j =>
      rw [Function.iterate_zero_apply, Function.iterate_succ_apply']
      exact fun h => hs _ (h ▸ hx)
  | succ i ih =>
    intro j
    rw [Function.iterate_succ_apply']
    cases j with
    | zero =>
      rw [Function.iterate_zero_apply]
      exact fun h => hs _ (h.symm ▸ hy)
    | succ j =>
      rw [Function.iterate_succ_apply']
      rcases le_total (Nat.digits 10 (T^[i] x)).length (Nat.digits 10 (T^[j] y)).length with h|h
      · exact step x hx y hy hxy h3 h9 i j (ih j) h
      · exact (step y hy x hx hxy.symm h3.symm h9.symm j i (ih j).symm h).symm

end OMA.R_oeis_a070788_R1_H2_R1
