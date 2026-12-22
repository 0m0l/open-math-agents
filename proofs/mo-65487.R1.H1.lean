import OMAReductions.R_mo_65487_R1
import Mathlib

open ArithmeticFunction in
theorem OMA.solution : OMA.R_mo_65487_R1.H1 := fun z _ hz hs => by
  have key n : Odd n → Odd (sigma 1 n) → IsSquare n := by
    induction n using Nat.recOnPosPrimePosCoprime with
    | zero => simp
    | one => simp
    | prime_pow p k hp hk =>
      intro hn hσ
      rw [sigma_one_apply_prime_pow hp, Finset.odd_sum_iff_odd_card_odd] at hσ
      simp [fun i => ((Nat.odd_pow_iff hk.ne').1 hn).pow (n := i), Nat.odd_iff] at hσ
      exact ⟨p ^ (k / 2), by rw [← pow_add]; congr 1; omega⟩
    | coprime a b _ _ hab ha hb =>
      rw [isMultiplicative_sigma.map_mul_of_coprime hab, Nat.odd_mul, Nat.odd_mul]
      exact fun h h' => (ha h.1 h'.1).mul (hb h.2 h'.2)
  obtain ⟨r, hr⟩ := key _ ⟨z - 1, by omega⟩ (hs ▸ Nat.odd_mul.2 ⟨by decide, hz⟩)
  exact ⟨r, by rw [hr, sq]⟩
