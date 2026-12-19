import OMAStatements.S_mo_486512
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_486512.main := by
  refine ⟨?_, ?_, ?_, ?_, 1, 1, by norm_num, by norm_num, 2, Nat.prime_two, by norm_num, ?_⟩
  · rintro d m n ⟨x, y, rfl⟩ ⟨u, v, rfl⟩
    refine ⟨x * u + d * y * v, ((x : ℤ) * v - y * u).natAbs, ?_⟩
    zify
    rw [sq_abs]
    ring
  · intro m x y hsq h hc p hp hpm
    rw [one_mul] at h
    have hs : IsSquare (-1 : ZMod m) := ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_coprime h hc
    have hm0 : m ≠ 0 := hsq.ne_zero
    have hmem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpm, hm0⟩
    have h3 := Nat.mod_four_ne_three_of_mem_primeFactors_of_isSquare_neg_one hmem hs
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq h3
    exact ⟨a, b, by rw [one_mul]; exact hab.symm⟩
  · exact (Nat.prime_five).squarefree
  · have h6 : (6 : ℕ) = 2 * 3 := by norm_num
    rw [h6, Nat.squarefree_mul_iff]
    exact ⟨by norm_num, Nat.prime_two.squarefree, Nat.prime_three.squarefree⟩
  · rintro ⟨a, b, h⟩
    have hb : b = 0 := by
      by_contra hb
      have : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr hb
      nlinarith
    subst hb
    have ha : a ≤ 1 := by nlinarith
    interval_cases a <;> simp at h
