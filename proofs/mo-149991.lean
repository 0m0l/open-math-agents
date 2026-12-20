import OMAStatements.S_mo_149991
import Mathlib

-- Problem: mo-149991
-- Upstream: https://mathoverflow.net/questions/149991
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_149991 Finset

namespace OMA.Aux_mo_149991

lemma sums (f : ℕ → ℕ) (n : ℕ) :
    sumUpTo f n = ∑ i ∈ range (n+1), f i := by
  induction n with
  | zero => simp [sumUpTo]
  | succ n ih => rw [sumUpTo, ih, sum_range_succ _ (n+1)]

lemma sumsZ (f : ℕ → ℤ) (n : ℕ) :
    sumUpToZ f n = ∑ i ∈ range (n+1), f i := by
  induction n with
  | zero => simp [sumUpToZ]
  | succ n ih => rw [sumUpToZ, ih, sum_range_succ _ (n+1)]

lemma hasse (p : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    mulSeries p (hasseQ p) f n = f n % p := by
  rw [mulSeries, sums, sum_range_succ']
  simp [hasseQ, Nat.mod_mul_mod]

def quotient (A H : ℕ → ℤ) (u : ℤ) (n : ℕ) : ℤ :=
  u * (H (n+1) - ∑ i ∈ range n,
    if _h : i < n then A (n+1-i) * quotient A H u i else 0)
termination_by n

lemma localEq (A H : ℕ → ℤ) (u m : ℤ) (ha : A 0 ≡ 0 [ZMOD m])
    (hu : u * A 1 ≡ 1 [ZMOD m]) (n : ℕ) :
    sumUpToZ (fun k => A k * quotient A H u (n+1-k)) (n+1) ≡ H (n+1) [ZMOD m] := by
  let Q := quotient A H u
  let S := ∑ i ∈ range n, A (n+1-i) * Q i
  have eq : Q n = u * (H (n+1) - S) := by
    unfold Q
    rw [quotient]
    congr 2
    exact sum_congr rfl fun i hi => dif_pos (mem_range.mp hi)
  rw [sumsZ, ← sum_range_reflect]
  simp only [Nat.add_sub_cancel]
  have rev : (∑ i ∈ range (n+1+1), A (n+1-i) * Q (n+1-(n+1-i))) =
      ∑ i ∈ range (n+1+1), A (n+1-i) * Q i := by
    apply sum_congr rfl
    intro i hi
    rw [Nat.sub_sub_self (Nat.le_of_lt_succ (mem_range.mp hi))]
  rw [rev, sum_range_succ, sum_range_succ]
  simp only [Nat.sub_self, Nat.add_sub_cancel_left]
  change S + A 1 * Q n + A 0 * Q (n+1) ≡ _ [ZMOD m]
  rw [eq, show A 1 * (u * (H (n+1) - S)) = u * A 1 * (H (n+1) - S) by ring]
  exact ((Int.ModEq.refl S).add (hu.mul (Int.ModEq.refl _)) |>.add
    (ha.mul (Int.ModEq.refl _))).trans (by simp)

end OMA.Aux_mo_149991

open OMA.Aux_mo_149991

theorem OMA.solution : type_of% @OMA.S_mo_149991.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp f n
    refine ⟨?_, hasse p f n, ?_, ?_, ?_⟩
    · simp [Up, Vp, Nat.mul_div_cancel_left _ hp]
    · simp [Up, hasse]
    · unfold thetaOp Vp
      split
      · rename_i h
        exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h) _)
      · simp
    · simp [Up, thetaOp, Nat.mul_assoc]
  · intro p hp f g n
    simp only [Up, mulSeries, sums, Nat.mod_mod]
    let F := fun k => f k * Vp p g (p*n-k)
    have sub : (range (n+1)).image (p * ·) ⊆ range (p*n+1) := by
      intro k hk
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.mul_le_mul_left p
        (Nat.le_of_lt_succ (mem_range.mp hi))))
    have e : (∑ k ∈ range (p*n+1), F k) = ∑ i ∈ range (n+1), F (p*i) := by
      rw [← sum_subset sub (f := F), sum_image]
      · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp h
      · intro k hk hn
        have le := Nat.le_of_lt_succ (mem_range.mp hk)
        unfold F Vp
        split
        · rename_i h
          obtain ⟨i, rfl⟩ := (Nat.dvd_sub_iff_right le (dvd_mul_right p n)).mp
            (Nat.dvd_of_mod_eq_zero h)
          exact (hn (mem_image.mpr ⟨i, mem_range.mpr (Nat.lt_succ_of_le
            (Nat.le_of_mul_le_mul_left le hp)), rfl⟩)).elim
        · simp
    rw [e]
    apply Nat.ModEq.sum
    intro i _
    simp only [F, Vp, ← Nat.mul_sub, Nat.mul_mod_right, if_true,
      Nat.mul_div_cancel_left _ hp]
    exact (Nat.mod_modEq _ _).symm.mul (Nat.mod_modEq _ _)
  · intro p _ f df n
    simp [Up, hasse]
  · intro p _ A H ha hu
    have hz : A 0 ≡ 0 [ZMOD (p : ℤ)] := by simpa [Int.ModEq] using ha
    constructor
    · rintro ⟨Q, hQ⟩
      rw [← hQ 0, mulSeriesZ, sumUpToZ]
      simpa [Int.ModEq] using hz.mul (Int.ModEq.refl (Q (0-0)))
    · intro h
      obtain ⟨u, hu⟩ := hu
      refine ⟨quotient A H u, ?_⟩
      rintro (_ | n)
      · rw [h, mulSeriesZ, sumUpToZ]
        simpa [Int.ModEq] using hz.mul (Int.ModEq.refl (quotient A H u (0-0)))
      · exact localEq A H u p hz hu n
