import OMAStatements.S_mo_264814
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_264814.main := by
  intro a d n hd
  have h : ((Finset.range (n+1)).product (Finset.range (n+1))).image
      (fun ij => (a+d*ij.1)+(a+d*ij.2)) =
      (Finset.range (2*n+1)).image (fun k : ℕ => 2*a + d*k) := by
    ext z
    simp only [Finset.product_eq_sprod, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
    constructor
    · rintro ⟨i, j, ⟨hi, hj⟩, rfl⟩
      exact ⟨i + j, by omega, by push_cast; ring⟩
    · rintro ⟨k, hk, rfl⟩
      by_cases hkn : k ≤ n
      · exact ⟨k, 0, ⟨by omega, by omega⟩, by push_cast; ring⟩
      · exact ⟨n, k - n, ⟨by omega, by omega⟩, by
          rw [Nat.cast_sub (by omega)]; ring⟩
  rw [h, Finset.card_image_of_injective, Finset.card_range]
  intro k l hkl
  have : (d : ℤ) * k = d * l := by simpa using hkl
  exact_mod_cast mul_left_cancel₀ hd.ne' this
