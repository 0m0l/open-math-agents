import OMAStatements.S_oeis_a380137

/-!
The eleven-step trajectory and the small exponent cases are checked by the kernel.
After one step all prime factors belong to {2, 3, 5, 7}. A product with factors
2 and 5 ends in zero. In the remaining family containing 5, even a single even
digit forces the following digit product to end in zero or to equal zero.
-/

namespace OMA.R_oeis_a380137_R1

open OMA.S_oeis_a380137

private lemma shift_iter (n k : ℕ) :
    iterDigitProduct (digitProduct n) k = iterDigitProduct n (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg digitProduct ih

private lemma trailing_zero {n : ℕ} (hpos : 0 < n) (hd : 10 ∣ n) : digitProduct n = 0 := by
  rw [digitProduct, Nat.digits_def' (by decide : 1 < 10) hpos, Nat.mod_eq_zero_of_dvd hd]
  simp

private lemma factor_digits (ds : List ℕ) (h : ∀ d ∈ ds, d < 10) :
    ds.prod = 0 ∨ ∃ a b c d : ℕ, ds.prod = 2^a * 3^b * 5^c * 7^d := by
  induction ds with
  | nil => exact Or.inr ⟨0, 0, 0, 0, by simp⟩
  | cons k ks ih =>
    by_cases hk : k = 0
    · simp [hk]
    obtain hz | ⟨a, b, c, d, hp⟩ := ih (fun j hj => h j (by simp [hj]))
    · simp [hz]
    have table : ∀ v : Fin 10, v.val ≠ 0 →
        ∃ i j l m : Fin 4, v.val = 2^i.val * 3^j.val * 5^l.val * 7^m.val := by decide
    obtain ⟨i, j, l, m, hv⟩ := table ⟨k, h k (by simp)⟩ hk
    refine Or.inr ⟨i.val + a, j.val + b, l.val + c, m.val + d, ?_⟩
    change k * ks.prod = _
    change k = _ at hv
    rw [hv, hp]
    simp only [pow_add]
    ring

private lemma lower_witness : iterDigitProduct 277777788888899 11 = 0 ∧
    ∀ k : Fin 11, 10 ≤ iterDigitProduct 277777788888899 k.val := by
  decide +kernel

private lemma small_triples : ∀ a b c : Fin 13, a.val + b.val + c.val ≤ 12 →
    iterDigitProduct (2^a.val * 3^b.val * 7^c.val) 10 < 10 ∧
    iterDigitProduct (3^a.val * 5^b.val * 7^c.val) 10 < 10 := by
  decide +kernel

private lemma last_digit_five (a b c : ℕ) : (3^a * 5^(b+1) * 7^c) % 10 = 5 := by
  have odd_factor : Odd (3^a * 5^b * 7^c : ℕ) :=
    ((show Odd (3 : ℕ) by decide).pow.mul (show Odd (5 : ℕ) by decide).pow).mul
      (show Odd (7 : ℕ) by decide).pow
  obtain ⟨k, hk⟩ := odd_factor
  rw [show 3^a * 5^(b+1) * 7^c = (3^a * 5^b * 7^c) * 5 by rw [pow_succ]; ring]
  omega

private lemma digits_odd_of_last_five {x : ℕ} (hx : x % 10 = 5)
    (hn : ¬ 10 ∣ digitProduct x) : ∀ d ∈ Nat.digits 10 x, Odd d := by
  have hlast : 5 ∈ Nat.digits 10 x := by
    rw [Nat.digits_def' (by decide : 1 < 10) (by omega : 0 < x), hx]
    simp
  intro d hd
  by_contra hodd
  have htwo : 2 ∣ d := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hodd)
  have hx2 : 2 ∣ digitProduct x := htwo.trans (List.dvd_prod hd)
  have hx5 : 5 ∣ digitProduct x := List.dvd_prod hlast
  exact hn ((show Nat.Coprime 2 5 by decide).mul_dvd_of_dvd_of_dvd hx2 hx5)

/-- The family with no factor of five. -/
def H1 : Prop := ∀ a b c : ℕ, 12 < a + b + c →
  let x := 2^a * 3^b * 7^c
  ¬ 10 ∣ digitProduct x → iterDigitProduct x 10 < 10

/-- The odd family with a positive power of five. -/
def H2 : Prop := ∀ a b c : ℕ, 0 < b → 12 < a + b + c →
  let x := 3^a * 5^b * 7^c
  (∀ d ∈ Nat.digits 10 x, Odd d) → iterDigitProduct x 10 < 10

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a380137.main := by
  intro h1 h2
  constructor
  · refine ⟨277777788888899, ?_⟩
    rintro ⟨k, hk, hsmall⟩
    exact (Nat.not_lt_of_ge (lower_witness.2 ⟨k, by omega⟩)) hsmall
  intro n
  let x := digitProduct n
  have lift {k : ℕ} (hk : k ≤ 10) (hs : iterDigitProduct x k < 10) :
      ∃ j ≤ 11, iterDigitProduct n j < 10 :=
    ⟨k + 1, by omega, (shift_iter n k) ▸ hs⟩
  by_cases hx0 : x = 0
  · exact lift (k := 0) (by decide) (by change x < 10; omega)
  by_cases hnext : 10 ∣ digitProduct x
  · by_cases hz : digitProduct x = 0
    · exact lift (k := 1) (by decide) (by change digitProduct x < 10; omega)
    · have hz' := trailing_zero (Nat.pos_of_ne_zero hz) hnext
      exact lift (k := 2) (by decide) (by change digitProduct (digitProduct x) < 10; omega)
  have hfree : ¬ 10 ∣ x := fun hx => hnext ((trailing_zero (Nat.pos_of_ne_zero hx0) hx) ▸ dvd_zero _)
  have hfactor := factor_digits (Nat.digits 10 n) (fun _ hd => Nat.digits_lt_base (by decide) hd)
  change x = 0 ∨ ∃ a b c d : ℕ, x = 2^a * 3^b * 5^c * 7^d at hfactor
  obtain hz | ⟨a, b, c, d, hx⟩ := hfactor
  · exact (hx0 hz).elim
  apply lift (k := 10) le_rfl
  cases c with
  | zero =>
    simp only [pow_zero, mul_one] at hx
    rw [hx] at hnext ⊢
    by_cases hs : a + b + d ≤ 12
    · exact (small_triples ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨d, by omega⟩ hs).1
    · exact h1 a b d (by omega) hnext
  | succ c =>
    cases a with
    | zero =>
      simp only [pow_zero, one_mul] at hx
      rw [hx] at hnext ⊢
      by_cases hs : b + (c + 1) + d ≤ 12
      · exact (small_triples ⟨b, by omega⟩ ⟨c + 1, by omega⟩ ⟨d, by omega⟩ hs).2
      · exact h2 b (c + 1) d (by omega) (by omega)
          (digits_odd_of_last_five (last_digit_five b c d) hnext)
    | succ a =>
      exfalso
      apply hfree
      refine ⟨2^a * 3^b * 5^c * 7^d, ?_⟩
      rw [hx, pow_succ 2, pow_succ 5]
      ring

end OMA.R_oeis_a380137_R1
