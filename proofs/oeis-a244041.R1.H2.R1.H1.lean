import OMAReductions.R_oeis_a244041_R1_H2_R1
import Mathlib

-- Credit: @jeonbik

open Filter
open OMA.R_oeis_a244041_R1

private theorem sum_blocks {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ∑ n ∈ Finset.range (m * 4), f n =
      ∑ r ∈ Finset.range 4, ∑ q ∈ Finset.range m, f (4*q+r) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih]
    simp_rw [Finset.sum_range_succ (n := m)]
    rw [Finset.sum_add_distrib]
    simp [Nat.mul_comm]

private theorem residue_sum (a b : ℕ) (ha : a % 2 = 1) :
    (∑ r ∈ Finset.range 4, (if (a*r+b) % 4 = 0 then 4 else 1 : ℕ)) = 7 := by
  let c := a % 4
  let d := b % 4
  have hc : c = 1 ∨ c = 3 := by dsimp [c]; omega
  have hd : d ≤ 3 := by dsimp [d]; omega
  have hr (r : ℕ) : (a*r+b) % 4 = (c*r+d) % 4 := by
    dsimp [c,d]
    simp [Nat.add_mod, Nat.mul_mod]
  simp_rw [hr]
  rcases hc with h | h <;> rw [h] <;> interval_cases d <;> decide

section

variable (zeros : ℕ → ℕ → ℕ) (hz : ∀ n, zeros 0 n = 0)
  (hs : ∀ i n, zeros (i+1) n = (if n % 4 = 0 then 1 else 0) + zeros i (3 * (n/4)))

include hz hs

/-- An exact moment identity on every odd arithmetic progression of length 4^k. -/
private theorem zero_digit_moment (k a b : ℕ) (ha : a % 2 = 1) :
    ∑ n ∈ Finset.range (4^k), 4 ^ zeros k (a*n+b) = 7^k := by
  induction k generalizing a b with
  | zero => simp [hz]
  | succ k ih =>
    rw [pow_succ, sum_blocks]
    have inner (r : ℕ) :
        (∑ q ∈ Finset.range (4^k), 4 ^ zeros (k+1) (a*(4*q+r)+b)) =
          (if (a*r+b)%4 = 0 then 4 else 1) * 7^k := by
      have rearr (q : ℕ) : a*(4*q+r)+b = a*r+b+4*(a*q) := by ring
      have digit (q : ℕ) : (a*(4*q+r)+b)%4 = (a*r+b)%4 := by rw [rearr]; omega
      have next (q : ℕ) : 3 * ((a*(4*q+r)+b)/4) = (3*a)*q + 3*((a*r+b)/4) := by
        rw [rearr, Nat.add_mul_div_left _ _ (by decide : 0 < 4)]
        ring
      simp_rw [hs, digit, next, pow_add]
      rw [← Finset.mul_sum, ih (3*a) (3*((a*r+b)/4)) (by omega)]
      split_ifs <;> simp
    simp_rw [inner]
    rw [← Finset.sum_mul, residue_sum a b ha, pow_succ, mul_comm]

/-- At most a (7/8)^k fraction of any such progression has half or more zero digits. -/
private theorem many_zero_bound (k a b : ℕ) (ha : a % 2 = 1) :
    ((Finset.range (4^k)).filter (fun n => k ≤ 2 * zeros k (a*n+b))).card * 2^k ≤ 7^k := by
  let S := (Finset.range (4^k)).filter (fun n => k ≤ 2 * zeros k (a*n+b))
  calc S.card * 2^k = ∑ _n ∈ S, 2^k := by simp
       _ ≤ ∑ n ∈ S, 4 ^ zeros k (a*n+b) := by
         apply Finset.sum_le_sum
         intro n hn
         have h := (Finset.mem_filter.mp hn).2
         calc 2^k ≤ 2^(2*zeros k (a*n+b)) := Nat.pow_le_pow_right (by decide) h
              _ = 4 ^ zeros k (a*n+b) := by rw [pow_mul]; norm_num
       _ ≤ ∑ n ∈ Finset.range (4^k), 4 ^ zeros k (a*n+b) :=
         Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
       _ = 7^k := zero_digit_moment zeros hz hs k a b ha

end


private theorem iter_le_aux (n k : ℕ) : (fun m : ℕ => 3 * (m / 4))^[k] n ≤ n - k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have : ∀ x : ℕ, 3 * (x / 4) ≤ x - 1 := fun x => by omega
    have h := this ((fun m : ℕ => 3 * (m / 4))^[k] n)
    omega

private theorem zeros_and_nonzeros (k n : ℕ) :
    let f := fun m : ℕ => 3 * (m / 4)
    let z := ((Finset.range k).filter fun i => f^[i] n % 4 = 0).card
    let nz := ((Finset.range n).filter fun i => f^[i] n % 4 ≠ 0).card
    k ≤ z + nz := by
  dsimp only
  let f := fun m : ℕ => 3 * (m / 4)
  have sub : ((Finset.range k).filter fun i => f^[i] n % 4 ≠ 0) ⊆
      ((Finset.range n).filter fun i => f^[i] n % 4 ≠ 0) := by
    intro i hi
    obtain ⟨_, h⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, h⟩
    by_contra! hi
    have h0 : f^[i] n = 0 := Nat.eq_zero_of_le_zero (by
      simpa only [Nat.sub_eq_zero_of_le hi] using iter_le_aux n i)
    simp [h0] at h
  have tot := Finset.card_filter_add_card_filter_not
    (s := Finset.range k) (fun i => f^[i] n % 4 = 0)
  rw [Finset.card_range] at tot
  exact tot.symm.trans_le (Nat.add_le_add_left (Finset.card_le_card sub) _)

/-- The counting branch is unconditional. -/
theorem OMA.solution : OMA.R_oeis_a244041_R1_H2_R1.H1 := by
  let f := fun m : ℕ => 3 * (m / 4)
  let z := fun k n : ℕ => ((Finset.range k).filter fun i => f^[i] n % 4 = 0).card
  let nz := fun n : ℕ => ((Finset.range n).filter fun i => f^[i] n % 4 ≠ 0).card
  have hz : ∀ n, z 0 n = 0 := by simp [z]
  have hs (k n : ℕ) : z (k+1) n = (if n%4 = 0 then 1 else 0) + z k (3*(n/4)) := by
    simp only [z, Finset.card_filter, Finset.sum_range_succ', Function.iterate_succ_apply,
      Function.iterate_zero_apply]
    exact Nat.add_comm _ _
  change ∀ k n : ℕ, 2*nz n ≤ k →
    ((Finset.range (4^k)).filter fun m => nz m ≤ nz n).card * 2^k ≤ 7^k
  intro k n hn
  have sub : ((Finset.range (4^k)).filter fun m => nz m ≤ nz n) ⊆
      ((Finset.range (4^k)).filter fun m => k ≤ 2*z k m) := by
    intro m hm
    obtain ⟨hmem, hle⟩ := Finset.mem_filter.mp hm
    have hsum : k ≤ z k m + nz m := zeros_and_nonzeros k m
    exact Finset.mem_filter.mpr ⟨hmem, by omega⟩
  have h := many_zero_bound z hz hs k 1 0 (by decide)
  simp only [one_mul, add_zero] at h
  exact (Nat.mul_le_mul_right _ (Finset.card_le_card sub)).trans h

