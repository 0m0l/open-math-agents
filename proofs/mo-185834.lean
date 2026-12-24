import OMAStatements.S_mo_185834
import Mathlib

-- MathOverflow 185834, the comment. Graded commutativity with x = y = β of odd degree n gives
-- β² = (-1)^{n²} β² = -β², so 2β² = 0; β² is a unit, hence 2 = 0 in A.

namespace OMA.Proof_mo_185834

theorem main_proof : ∀ (A : Type) [Ring A] (𝒜 : ℤ → AddSubgroup A) [SetLike.GradedMonoid 𝒜],
    (∀ (i j : ℤ) (x y : A), x ∈ 𝒜 i → y ∈ 𝒜 j → x * y = ((-1 : ℤ) ^ (i * j).natAbs) • (y * x)) →
    ∀ (n : ℤ) (β : A), Odd n → β ∈ 𝒜 n → IsUnit β → ∀ a : A, 2 • a = 0 := by
  intro A _ 𝒜 _ hcomm n β hn hβ hu a
  have h := hcomm n n β β hβ hβ
  have hodd : Odd (n * n).natAbs := Int.natAbs_odd.mpr (hn.mul hn)
  rw [hodd.neg_one_pow, neg_one_zsmul] at h
  obtain ⟨u, rfl⟩ := hu
  have h2 : (2 : A) * ((u * u : Aˣ) : A) = 0 := by
    rw [Units.val_mul, two_mul]
    nth_rewrite 1 [h]
    rw [neg_add_cancel]
  have h3 : (2 : A) = 0 := (Units.mul_left_eq_zero (u * u)).mp h2
  rw [nsmul_eq_mul, Nat.cast_ofNat, h3, zero_mul]

end OMA.Proof_mo_185834

open OMA.Proof_mo_185834 in
theorem OMA.solution : type_of% @OMA.S_mo_185834.main := main_proof
