import FormalConjectures.ErdosProblems.«11»
import Mathlib.Data.Nat.Squarefree

/-! The fixed-offset certificate below separates the bounded range from the open remainder. -/

namespace OMA.R_Erdos11_erdos_11_variants_two_pow_two_R2

-- Credit: @bigdegenenergy

/-- Below 1000, it suffices to search a fixed list of seven offsets. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → 1 < n → n < 1000 →
    Squarefree (n - 2) ∨ Squarefree (n - 3) ∨ Squarefree (n - 4) ∨
    Squarefree (n - 5) ∨ Squarefree (n - 6) ∨ Squarefree (n - 9) ∨
    Squarefree (n - 17)

/-- The remaining range, with no restriction on the exponents. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 1000 ≤ n →
    ∃ k l m : ℕ, Squarefree k ∧ n = k + 2 ^ l + 2 ^ m

/-- Test square divisors with roots from 2 through 31; larger ones cannot divide
    a positive number below 1000. The test at 2 also excludes zero. -/
lemma squarefree_of_test {k : ℕ} (hk : k < 1000)
    (h : (List.range 30).all (fun j => k % ((j + 2) * (j + 2)) != 0) = true) :
    Squarefree k := by
  have hkpos : 0 < k := by
    by_contra! hzero
    have h4 := List.all_eq_true.mp h 0 (by simp)
    have he : k = 0 := by omega
    simp [he] at h4
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp hd
  have hp2 := hp.two_le
  have hle := Nat.le_of_dvd hkpos hd
  have hp32 : p < 32 := by
    by_contra! h32
    have hsq := Nat.mul_le_mul h32 h32
    omega
  have ht := List.all_eq_true.mp h (p - 2) (List.mem_range.mpr (by omega))
  have he : p - 2 + 2 = p := by omega
  simp [he, Nat.dvd_iff_mod_eq_zero.mp hd] at ht

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma bounded_offsets : H1 := by
  have checked : ∀ i : Fin 1000, (i : ℕ) % 2 = 1 → 1 < (i : ℕ) →
      ([2, 3, 4, 5, 6, 9, 17] : List ℕ).any (fun t =>
        (List.range 30).all (fun j => ((i : ℕ) - t) % ((j + 2) * (j + 2)) != 0)) = true := by
    decide
  intro n hodd hn hlt
  obtain ⟨t, ht, htest⟩ := List.any_eq_true.mp (checked ⟨n, hlt⟩ (Nat.odd_iff.mp hodd) hn)
  have hs : Squarefree (n - t) := squarefree_of_test ((Nat.sub_le n t).trans_lt hlt) htest
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tauto

/-- Squarefreeness rules out zero, so the subtraction of the offset is exact. -/
private lemma of_offset (n l m : ℕ) (h : Squarefree (n - (2 ^ l + 2 ^ m))) :
    ∃ k l m : ℕ, Squarefree k ∧ n = k + 2 ^ l + 2 ^ m := by
  have hne := h.ne_zero
  exact ⟨n - (2 ^ l + 2 ^ m), l, m, h, by omega⟩

theorem main : H1 → H2 → type_of% @Erdos11.erdos_11.variants.two_pow_two := by
  intro hsmall hlarge n hodd hn
  by_cases hlt : n < 1000
  · rcases hsmall n hodd hn hlt with h | h | h | h | h | h | h
    · exact of_offset n 0 0 h
    · exact of_offset n 0 1 h
    · exact of_offset n 1 1 h
    · exact of_offset n 0 2 h
    · exact of_offset n 1 2 h
    · exact of_offset n 0 3 h
    · exact of_offset n 0 4 h
  · exact hlarge n hodd (Nat.le_of_not_gt hlt)

end OMA.R_Erdos11_erdos_11_variants_two_pow_two_R2
