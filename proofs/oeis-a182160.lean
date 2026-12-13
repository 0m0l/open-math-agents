import OMAStatements.S_oeis_a182160

/- Michel Lagneau's digit-power problem, OEIS A182160. First Lean proof
#30429. The invariant digit-length criterion comes from desk note #67876.
It also bounds the first repetition for arbitrary digit weights in any base. -/

namespace DigitWeightOrbit

def step (b : ℕ) (w : ℕ → ℕ) (n : ℕ) := ((Nat.digits b n).map w).sum

/-- A block of D digits gives at most D*C + 1 possible states after the first step. -/
theorem collision {b C D s : ℕ} {w : ℕ → ℕ} (base : 1 < b)
    (weight : ∀ d < b, w d ≤ C) (fits : D*C < b^D) (start : s < b^D) :
    ∃ i j, i < j ∧ j ≤ D*C+2 ∧ (step b w)^[i] s = (step b w)^[j] s := by
  have bound {n : ℕ} (h : n < b^D) : step b w n ≤ D*C := by
    have hlen := (Nat.digits_length_le_iff base n).mpr h
    have small : ∀ x ∈ (b.digits n).map w, x ≤ C := by
      simpa using fun d (hd : d ∈ b.digits n) => weight d (Nat.digits_lt_base base hd)
    exact (List.sum_le_card_nsmul _ _ small).trans (by simpa using Nat.mul_le_mul_right C hlen)
  have inv : Set.MapsTo (step b w) (Set.Iic (D*C)) (Set.Iic (D*C)) :=
    fun _ hx => bound (lt_of_le_of_lt hx fits)
  obtain ⟨i, hi, j, hj, ne, eq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (D*C+2)) (t := Finset.range (D*C+1))
    (f := fun k => (step b w)^[k+1] s) (by simp)
    (fun k _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (inv.iterate k (bound start))))
  simp only [Finset.mem_range] at hi hj
  rcases ne.lt_or_gt with h | h
  · exact ⟨i+1, j+1, by omega, by omega, eq⟩
  · exact ⟨j+1, i+1, by omega, by omega, eq.symm⟩

/-- The first two binomial terms already dominate the largest possible digit sum. -/
theorem powerFits {b e D : ℕ} (base : 1 < b) (h : e < D) : D*(b-1)^e < b^D := by
  have expansion := pow_add_mul_le_add_pow (Nat.zero_le (b-1)) (Nat.zero_le (2*(b-1)+1)) D
  rw [mul_one, Nat.sub_add_cancel (by omega : 1 ≤ b)] at expansion
  apply (Nat.mul_le_mul_left D (Nat.pow_le_pow_right (by omega) (show e ≤ D-1 by omega))).trans_lt
  exact (Nat.lt_add_of_pos_left (pow_pos (by omega : 0 < b-1) D)).trans_le expansion

end DigitWeightOrbit

open DigitWeightOrbit in
theorem OMA.solution : type_of% @OMA.S_oeis_a182160.main := by
  intro e _ s
  let D := max (e+1) (Nat.digits 10 s).length
  have fits := powerFits (by decide : 1 < 10) (show e < D by dsimp [D]; omega)
  obtain ⟨i,j,h,_,eq⟩ := collision (w := fun d => d^e) (by decide : 1 < 10)
    (fun d hd => Nat.pow_le_pow_left (by omega) e) fits
    ((Nat.digits_length_le_iff (by decide) s).mp (le_max_right _ _))
  exact ⟨i,j,h,eq⟩
