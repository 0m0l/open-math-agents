import OMAStatements.S_mo_280144
import Mathlib

namespace OMA.MO280144

open OMA.S_mo_280144

open OMA.S_mo_280144

theorem main' : 
    ∀ (n m : ℕ), 1 ≤ n → 2*m = 3*n →
    ∀ (C R V : Type) [CommRing C] [CommRing R] [AddCommGroup V]
      (target : C →+ ℚ) (source : R →+ ℚ) (f : C →+* R)
      (ι : V →+ R) (q : V → ℚ) (c degree : ℚ) (A B : C) (a b : V),
    A^2 = 0 → B^(3*n) = 0 → target ((A+B)^(3*n)) ≠ 0 →
    degree ≠ 0 → (∀ x, source (f x) = degree * target x) →
    f A = ι a → f B = ι b →
    c ≠ 0 → (∀ x, source ((ι x)^(2*m)) = c * q x ^ m) →
    (∀ x y, q (x+y) + q (x-y) = 2*q x + 2*q y) → False
    := by
  intro n m hn hmn C R V _ _ _ target source f ι q c degree A B a b hA hB hT hdeg hsrc hfA hfB hc hq hpar
  obtain ⟨K, hK⟩ : ∃ K, 3 * n = K + 1 := ⟨3 * n - 1, by omega⟩
  have hm2 : 2 * m = K + 1 := by omega
  rw [hK] at hB hT
  simp only [hm2] at hq
  have L : ∀ (t : C) (k : ℕ), (A + t)^(k+1) = t^(k+1) + ((k : C) + 1) * A * t^k := by
    intro t k
    induction k with
    | zero =>
      push_cast
      ring
    | succ k ih =>
      push_cast
      linear_combination (A + t) * ih + ((k : C) + 1) * t^k * hA
  have hAB : (A + B)^(K+1) = ((K : C) + 1) * A * B^K := by rw [L B K, hB, zero_add]
  have hA2B : (A + (B + B))^(K+1) = 2^K * (A + B)^(K+1) := by
    have h0 : (B + B)^(K+1) = 0 := by rw [← two_mul, mul_pow, hB, mul_zero]
    rw [L (B + B) K, hAB, h0]
    ring
  have e1 : ι (a + b) = f (A + B) := by rw [map_add ι, map_add f, hfA, hfB]
  have e2 : ι (a + (b + b)) = f (A + (B + B)) := by rw [map_add ι, map_add ι, map_add f, map_add f, hfA, hfB]
  have h1 : c * q (a + b) ^ m = degree * target ((A + B)^(K+1)) := by rw [← hq (a + b), e1, ← map_pow f, hsrc]
  have h2 : c * q (a + (b + b)) ^ m = degree * target ((A + (B + B))^(K+1)) := by rw [← hq (a + (b + b)), e2, ← map_pow f, hsrc]
  have h3 : target ((A + (B + B))^(K+1)) = (2:ℚ)^K * target ((A + B)^(K+1)) := by
    have e : (A + (B + B))^(K+1) = (2^K : ℕ) • (A + B)^(K+1) := by rw [hA2B, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [e, map_nsmul, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hm0 : m ≠ 0 := by omega
  have hApow : A^(K+1) = 0 := by
    obtain ⟨j, hj⟩ : ∃ j, K + 1 = 2 + j := ⟨K - 1, by omega⟩
    rw [hj, pow_add, hA, zero_mul]
  have hqa : q a = 0 := by
    have h := hq a
    rw [← hfA, ← map_pow f, hApow, map_zero, map_zero] at h
    rcases mul_eq_zero.mp h.symm with hc0 | hq0
    · exact absurd hc0 hc
    · exact (pow_eq_zero_iff hm0).mp hq0
  have hqb : q b = 0 := by
    have h := hq b
    rw [← hfB, ← map_pow f, hB, map_zero, map_zero] at h
    rcases mul_eq_zero.mp h.symm with hc0 | hq0
    · exact absurd hc0 hc
    · exact (pow_eq_zero_iff hm0).mp hq0
  have hq2 : q (a + (b + b)) = 2 * q (a + b) := by
    have h := hpar (a + b) b
    rw [add_assoc, add_sub_cancel_right, hqa, hqb] at h
    linarith
  rw [hq2, mul_pow, h3] at h2
  have hX : degree * target ((A + B)^(K+1)) ≠ 0 := mul_ne_zero hdeg hT
  have h4 : (2:ℚ)^m * (degree * target ((A + B)^(K+1))) = 2^K * (degree * target ((A + B)^(K+1))) := by linear_combination h2 - (2:ℚ)^m * h1
  have h5 : (2:ℚ)^m = 2^K := mul_right_cancel₀ hX h4
  have h5' : (2:ℕ)^m = 2^K := by exact_mod_cast h5
  have h6 : m = K := Nat.pow_right_injective (le_refl 2) h5'
  omega

end OMA.MO280144

theorem OMA.solution : type_of% @OMA.S_mo_280144.main := by
  exact OMA.MO280144.main'
