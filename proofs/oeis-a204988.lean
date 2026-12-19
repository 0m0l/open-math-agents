import OMAStatements.S_oeis_a204988

/-!
Velin Yanev's conjecture, statement #6851, first Lean proof #8431.
Andrew Howroyd gives the factorization in OEIS A204988 and the second-index
formula in A204987 (2018). We formalize both using the criterion for every
collision, including the case of odd part 1.
-/

namespace OMA.P_oeis_a204988

open OMA.S_oeis_a204988

private theorem period (m d : ℕ) :
    m ∣ 2 ^ d - 1 ↔ orderOf (2 : ZMod m) ∣ d := by
  rw [← Nat.modEq_iff_dvd' Nat.one_le_two_pow, ← ZMod.natCast_eq_natCast_iff,
    orderOf_dvd_iff_pow_eq_one]
  simp [eq_comm]

/-- The lower index must meet the valuation threshold, and the difference of
the indices must be a multiple of the multiplicative order on the odd part. -/
theorem collision {m j d : ℕ} (v : ℕ) (hm : Odd m) (hd : 0 < d) :
    2 ^ v * m ∣ 2 ^ (j + d) - 2 ^ j ↔
      v ≤ j ∧ orderOf (2 : ZMod m) ∣ d := by
  rw [← period, pow_add, ← Nat.mul_sub_one]
  constructor
  · intro h
    have ho := Nat.Even.sub_odd Nat.one_le_two_pow ((Nat.even_pow' hd.ne').2 even_two) odd_one
    have hv := ((Nat.coprime_two_left.mpr ho).pow_left v).dvd_of_dvd_mul_right
      ((dvd_mul_right _ _).trans h)
    exact ⟨(Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hv,
      ((Nat.coprime_two_right.mpr hm).pow_right j).dvd_of_dvd_mul_left
        ((dvd_mul_left _ _).trans h)⟩
  · rintro ⟨hv, h⟩
    exact mul_dvd_mul (pow_dvd_pow 2 hv) h

theorem first_pair (v : ℕ) {m : ℕ} (hm : Odd m) :
    kmin (2 ^ v * m) = max v 1 + orderOf (2 : ZMod m) ∧
    a (2 ^ v * m) = max v 1 := by
  let w := max v 1
  let t := orderOf (2 : ZMod m)
  have ht : 0 < t := Nat.pos_of_dvd_of_pos
    ((period m _).mp ((Nat.modEq_iff_dvd' Nat.one_le_two_pow).mp
      (Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr hm)).symm)) (Nat.totient_pos.mpr hm.pos)
  have hit := (collision (j := w) v hm ht).mpr ⟨le_max_left _ _, dvd_refl t⟩
  have least : kmin (2 ^ v * m) = w + t := by
    apply IsLeast.csInf_eq
    refine ⟨⟨w, le_max_right _ _, by omega, hit⟩, ?_⟩
    rintro k ⟨j, hj, hjk, h⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk.le
    obtain ⟨hv, hdiv⟩ := (collision v hm (by omega)).mp h
    exact Nat.add_le_add (max_le hv hj) (Nat.le_of_dvd (by omega) hdiv)
  refine ⟨least, ?_⟩
  unfold a
  rw [least]
  apply IsLeast.csInf_eq
  refine ⟨⟨le_max_right _ _, by omega, hit⟩, ?_⟩
  rintro j ⟨hj, hjk, h⟩
  obtain ⟨d, he⟩ := Nat.exists_eq_add_of_le hjk.le
  rw [he] at h
  exact max_le ((collision v hm (by omega)).mp h).1 hj

end OMA.P_oeis_a204988

theorem OMA.solution : type_of% @OMA.S_oeis_a204988.main := by
  intro n hn
  obtain ⟨v, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
  rw [(OMA.P_oeis_a204988.first_pair v hm).2,
    padicValNat.mul (by positivity) hm.pos.ne', padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd (Nat.not_even_iff_odd.mpr hm ∘ even_iff_two_dvd.mpr), add_zero]
  cases v with
  | zero => simp [Nat.odd_iff.mp hm]
  | succ v => simp [pow_succ, Nat.mul_mod]
