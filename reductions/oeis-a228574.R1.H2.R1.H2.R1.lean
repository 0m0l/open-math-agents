import OMAReductions.R_oeis_a228574_R1_H2_R1

-- Reduction oeis-a228574.R1.H2.R1.H2.R1 of step oeis-a228574.R1.H2.R1.H2
-- Credit: @bravehon8690

namespace OMA.R_oeis_a228574_R1_H2_R1_H2_R1

open Matrix

/- A row combination which isolates the last column forces the last
coordinate of every kernel vector to vanish. -/
theorem extend {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (prev : (A.submatrix Fin.castSucc Fin.castSucc).det ≠ 0)
    (c : Fin (n+1) → ℤ)
    (hz : ∀ i : Fin n, (c ᵥ* A) i.castSucc = 0)
    (hn : (c ᵥ* A) (Fin.last n) ≠ 0) : A.det ≠ 0 := by
  intro he
  obtain ⟨v,hv,e⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
  have h : (c ᵥ* A) ⬝ᵥ v = 0 := by rw [← dotProduct_mulVec,e,dotProduct_zero]
  unfold dotProduct at h
  rw [Fin.sum_univ_castSucc] at h
  simp only [hz,zero_mul,Finset.sum_const_zero,zero_add] at h
  have last := (mul_eq_zero.mp h).resolve_left hn
  have small : A.submatrix Fin.castSucc Fin.castSucc *ᵥ (fun i => v i.castSucc) = 0 := by
    funext i
    have hrow := congrFun e i.castSucc
    unfold Matrix.mulVec dotProduct at hrow
    rw [Fin.sum_univ_castSucc,last,mul_zero,add_zero] at hrow
    exact hrow
  have rest := Matrix.eq_zero_of_mulVec_eq_zero prev small
  apply hv
  funext i
  exact Fin.lastCases (motive := fun j => v j = 0) last (fun j => congrFun rest j) i

/-- The prefix excludes the unknown final bit. If the predicted
corner is nonintegral, neither possible completion can cancel. -/
theorem tail_step {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (prev : (A.submatrix Fin.castSucc Fin.castSucc).det ≠ 0)
    (c : Fin (n+1) → ℤ)
    (hz : ∀ i : Fin n, (c ᵥ* A) i.castSucc = 0)
    (bad : ¬ c (Fin.last n) ∣ ∑ i : Fin n, c i.castSucc * A i.castSucc (Fin.last n)) :
    A.det ≠ 0 := by
  apply extend A prev c hz
  intro he
  unfold Matrix.vecMul dotProduct at he
  rw [Fin.sum_univ_castSucc] at he
  apply bad
  exact ⟨-A (Fin.last n) (Fin.last n),by rw [mul_neg]; exact eq_neg_of_add_eq_zero_left he⟩

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8000 in
theorem cert10 (prev : (Matrix.of fun i j : Fin 10 => if Nat.Prime (4*(i.val+j.val)+5) then (1:ℤ) else 0).det ≠ 0) :
    (Matrix.of fun i j : Fin 11 => if Nat.Prime (4*(i.val+j.val)+5) then (1:ℤ) else 0).det ≠ 0 := by
  refine extend (n := 10) _ prev ![-13,11,-10,5,-7,-1,9,-9,9,0,9] ?_ ?_
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8000 in
theorem cert11 (prev : (Matrix.of fun i j : Fin 11 => if Nat.Prime (4*(i.val+j.val)+5) then (1:ℤ) else 0).det ≠ 0) :
    (Matrix.of fun i j : Fin 12 => if Nat.Prime (4*(i.val+j.val)+5) then (1:ℤ) else 0).det ≠ 0 := by
  refine extend (n := 11) _ prev ![13,2,-3,-5,-6,-12,-22,-4,4,13,17,13] ?_ ?_
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8000 in
theorem cert12 (prev : (Matrix.of fun i j : Fin 12 => if Nat.Prime (4*(i.val+j.val)+5) then (1:ℤ) else 0).det ≠ 0) :
    (Matrix.of fun i j : Fin 13 => if Nat.Prime (4*(i.val+j.val)+5) then (1:ℤ) else 0).det ≠ 0 := by
  refine extend (n := 12) _ prev ![2,1,0,-1,-1,-2,-4,-2,0,2,3,3,1] ?_ ?_
  · decide +kernel
  · decide +kernel

/-- Finite seed for the induction. -/
def H1 : Prop := (Matrix.of fun i j : Fin 10 => if Nat.Prime (4*(i.val+j.val)+5) then (1:ℤ) else 0).det ≠ 0

/-- For the tail, require a nonintegral prediction from the first 2n bits.
This sufficient condition is stronger than just missing the next bit. -/
def H2 : Prop :=
  ∀ n : ℕ, 13 ≤ n → (Matrix.of fun i j : Fin n => if Nat.Prime (4*(i.val+j.val)+5) then (1:ℤ) else 0).det ≠ 0 →
    ∃ c : Fin (n+1) → ℤ,
      (∀ i : Fin n, (c ᵥ* (Matrix.of fun i j : Fin (n+1) => if Nat.Prime (4*(i.val+j.val)+5) then (1:ℤ) else 0)) i.castSucc = 0) ∧
      ¬ c (Fin.last n) ∣ ∑ i : Fin n, c i.castSucc *
        (if Nat.Prime (4*(i.val+n)+5) then (1:ℤ) else 0)

theorem main : H1 → H2 → OMA.R_oeis_a228574_R1_H2_R1.H2 := by
  intro seed tail
  have all (n : ℕ) (hn : 10 ≤ n) : (Matrix.of fun i j : Fin n => if Nat.Prime (4*(i.val+j.val)+5) then (1:ℤ) else 0).det ≠ 0 := by
    induction n, hn using Nat.le_induction with
    | base => exact seed
    | succ n hn ih =>
      by_cases h : 13 ≤ n
      · obtain ⟨c,hz,bad⟩ := tail n h ih
        exact tail_step (n := n) (Matrix.of fun i j : Fin (n+1) => if Nat.Prime (4*(i.val+j.val)+5) then (1:ℤ) else 0) ih c hz bad
      interval_cases n
      · exact cert10 ih
      · exact cert11 ih
      · exact cert12 ih
  apply And.right (OMA.R_oeis_a228574_R1_H2_R1.converse ?_)
  intro n hn
  rw [OMA.R_oeis_a228574_R1_H2_R1.four_blocks]
  exact pow_ne_zero _ (all n hn)

end OMA.R_oeis_a228574_R1_H2_R1_H2_R1
