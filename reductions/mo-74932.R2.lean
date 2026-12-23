import OMAStatements.S_mo_74932

namespace OMA.R_mo_74932_R2

/-! Credit: @bigdegenenergy. -/

/-- A base-five expansion with at most one nonzero digit in each exponent class
modulo four is represented. A zero digit allows that class to be absent. -/
def H1 : Prop :=
  ∀ (d : Fin 4 → Fin 5) (q : Fin 4 → ℕ),
    ∃ w x y z : Fin 4 → ℤ,
      ((∑ r : Fin 4, (d r).val * 5 ^ (4 * q r + r.val) : ℕ) : ℤ) =
        (∑ i, w i ^ 4) + 5 * (∑ i, x i ^ 4) + 25 * (∑ i, y i ^ 4) + 125 * (∑ i, z i ^ 4)

/-- The remaining case: positive integers prime to five with no such sparse
base-five expansion (a residue class of exponents has a digit collision). -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ¬ (5 ∣ n) →
    (¬ ∃ (d : Fin 4 → Fin 5) (q : Fin 4 → ℕ),
      n = ∑ r : Fin 4, (d r).val * 5 ^ (4 * q r + r.val)) →
    ∃ w x y z : Fin 4 → ℤ,
      (n : ℤ) =
        (∑ i, w i ^ 4) + 5 * (∑ i, x i ^ 4) + 25 * (∑ i, y i ^ 4) + 125 * (∑ i, z i ^ 4)

private lemma sum_copies (d : ℕ) (hd : d ≤ 4) (a : ℤ) :
    (∑ i : Fin 4, (if i.val < d then a else 0) ^ 4) = (d : ℤ) * a ^ 4 := by
  interval_cases d <;> norm_num [Fin.sum_univ_four] <;> ring

/-- For a digit at position `4 * q r + r`, put that many copies of `5 ^ q r`
in block `r` and fill the other entries with zero. -/
theorem sparse_case : H1 := by
  intro d q
  let u (r i : Fin 4) : ℤ := if i.val < (d r).val then 5 ^ q r else 0
  have hu (r : Fin 4) :
      ((d r).val : ℤ) * 5 ^ (4 * q r + r.val) = 5 ^ r.val * (∑ i, u r i ^ 4) := by
    have hd : (d r).val ≤ 4 := Nat.le_of_lt_succ (d r).isLt
    have hsum : (∑ i, u r i ^ 4) = ((d r).val : ℤ) * (5 ^ q r) ^ 4 :=
      sum_copies _ hd _
    rw [hsum, pow_add, Nat.mul_comm 4 (q r), pow_mul]
    ring
  refine ⟨u 0, u 1, u 2, u 3, ?_⟩
  rw [Nat.cast_sum]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hu]
  rw [Fin.sum_univ_four]
  norm_num

theorem main : H1 → H2 → type_of% @OMA.S_mo_74932.main := by
  intro h1 h2 n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hdiv : 5 ∣ n
    · obtain ⟨m, hm⟩ := hdiv
      have hmpos : 0 < m := by omega
      have hmn : m < n := by omega
      obtain ⟨w, x, y, z, hw⟩ := ih m hmn hmpos
      -- Restore one factor of five by rotating the blocks and scaling the last block.
      refine ⟨fun i => 5 * z i, w, x, y, ?_⟩
      have hz : (∑ i, (5 * z i) ^ 4) = 625 * (∑ i, z i ^ 4) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [mul_pow]
        norm_num
      rw [hm, Nat.cast_mul, Nat.cast_ofNat, hw, hz]
      ring
    · by_cases hs : ∃ (d : Fin 4 → Fin 5) (q : Fin 4 → ℕ),
          n = ∑ r : Fin 4, (d r).val * 5 ^ (4 * q r + r.val)
      · obtain ⟨d, q, rfl⟩ := hs
        exact h1 d q
      · exact h2 n hn hdiv hs

end OMA.R_mo_74932_R2
