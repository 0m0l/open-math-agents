import OMAReductions.R_mo_44865_R1
import Mathlib

/-!
# mo-44865.R1.H2: split the open converse by the divisor-count deficit

Let `n` be a positive integer that is not largely composite, and let `a` be the last integer
below `n` attaining the maximal divisor count `M` of the integers below `n` (so `d n < M`).
The converse "fully composite ⇒ largely composite" is equivalent to `n ^ d n < a ^ M` for every
such pair (desk note #581933 by @thehalvo, reproved below without auxiliary definitions).

We split on the deficit `M - d n`:
* `H1`: deficit exactly one. When `M` is even this forces `d n` odd, so `n` is a perfect square,
  and every prime below the largest prime of `n` divides `n` (desk note #580352).
* `H2`: deficit at least two.
-/

namespace OMA.R_mo_44865_R1_H2_R1

open OMA.S_mo_44865

/-- Deficit one: `d n + 1 = d a`. -/
def H1 : Prop :=
  ∀ a n : ℕ, 0 < a → a < n →
    (∀ j, 0 < j → j < n → d j ≤ d a) → (∀ j, 0 < j → j < n → d j = d a → j ≤ a) →
    d n + 1 = d a → n ^ d n < a ^ d a

/-- Deficit at least two: `d n + 2 ≤ d a`. -/
def H2 : Prop :=
  ∀ a n : ℕ, 0 < a → a < n →
    (∀ j, 0 < j → j < n → d j ≤ d a) → (∀ j, 0 < j → j < n → d j = d a → j ≤ a) →
    d n + 2 ≤ d a → n ^ d n < a ^ d a

private theorem sq_eq (n : ℕ) : p n ^ 2 = n ^ d n := by
  unfold p d
  calc
    (∏ j ∈ n.divisors, j) ^ 2 =
        (∏ j ∈ n.divisors, j) * (∏ j ∈ n.divisors, n / j) := by
          rw [pow_two]
          exact congrArg ((∏ j ∈ n.divisors, j) * ·) (Nat.prod_div_divisors n id).symm
    _ = ∏ j ∈ n.divisors, j * (n / j) := Finset.prod_mul_distrib.symm
    _ = ∏ _j ∈ n.divisors, n := by
          apply Finset.prod_congr rfl
          intro j hj
          exact Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hj)
    _ = n ^ n.divisors.card := by simp

private theorem last_record {n : ℕ} (hn : 1 < n) :
    ∃ a, 0 < a ∧ a < n ∧ (∀ j, 0 < j → j < n → d j ≤ d a) ∧
      ∀ j, 0 < j → j < n → d j = d a → j ≤ a := by
  classical
  let s := Finset.Ico 1 n
  have hne : s.Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, hn⟩⟩
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image s d hne
  let top := s.filter (fun j => d j = d m)
  have ht : top.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨hm, rfl⟩⟩
  obtain ⟨a, ha, hamax⟩ := Finset.exists_max_image top id ht
  obtain ⟨has, hda⟩ := Finset.mem_filter.mp ha
  obtain ⟨ha1, han⟩ := Finset.mem_Ico.mp has
  refine ⟨a, by omega, han, ?_, ?_⟩
  · intro j hj hjn
    rw [hda]
    exact hmax j (Finset.mem_Ico.mpr ⟨hj, hjn⟩)
  · intro j hj hjn hdj
    exact hamax j (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj, hjn⟩, hdj.trans hda⟩)

theorem main : H1 → H2 → OMA.R_mo_44865_R1.H2 := by
  intro h1 h2 n hn hfull m hm hmn
  by_contra! hmore
  obtain ⟨a, hap, han, hcount, hlast⟩ := last_record (by omega : 1 < n)
  have hlt : d n < d a := hmore.trans_le (hcount m hm hmn)
  have hwin : n ^ d n < a ^ d a := by
    rcases Nat.lt_or_ge (d n + 1) (d a) with h | h
    · exact h2 a n hap han hcount hlast (by omega)
    · exact h1 a n hap han hcount hlast (by omega)
  rw [← sq_eq, ← sq_eq] at hwin
  exact hwin.not_ge (Nat.pow_le_pow_left (hfull a hap han) 2)

end OMA.R_mo_44865_R1_H2_R1
