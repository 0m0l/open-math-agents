import OMAReductions.R_OeisA228591_conjecture_R1

-- Reduction OeisA228591.conjecture.R1.H2.R1 of step OeisA228591.conjecture.R1.H2
-- Credit: @Falcury

namespace OMA.R_OeisA228591_conjecture_R1_H2_R1

/- A failed extension gives an impulse at the last coordinate of the
first-difference matrix. No inversion over the rationals is needed. -/

open Matrix

lemma impulse {k : ℕ} (D : Matrix (Fin k) (Fin k) ℤ) (t : Fin k)
    (b : Fin k → ℤ) (d : ℤ) (h : D *ᵥ b = d • Pi.single t 1) (j : Fin k) :
    d * D.adjugate j t = D.det * b j := by
  have he := congrArg (fun v => D.adjugate *ᵥ v) h
  change D.adjugate *ᵥ (D *ᵥ b) = D.adjugate *ᵥ (d • Pi.single t 1) at he
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
    Matrix.one_mulVec, Matrix.mulVec_smul, Matrix.mulVec_single_one] at he
  exact congrFun he.symm j

/-- At singular orders, a maximal minor of the first k-1 difference
rows survives. It suffices, for example, to rule out consecutive
singular orders, using the bottom-right cofactor. -/
def H1 : Prop := ∀ (s k : ℕ), s ∈ ({1, 2} : Finset ℕ) → ∀ hk : 8 ≤ k,
  let p (n : ℕ) : ℤ := if Nat.Prime (2*(n+s)+1) then 1 else 0
  let D : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun i j =>
    p (i.val+1+j.val) - p (i.val+j.val)
  let t : Fin k := ⟨k-1, by omega⟩
  D.det = 0 → ∃ j, D.adjugate j t ≠ 0

/-- At regular orders there is only one distinguished cofactor vector
to test. If unbalanced, its weight on composites in row zero is nonzero. -/
def H2 : Prop := ∀ (s k : ℕ), s ∈ ({1, 2} : Finset ℕ) → ∀ hk : 8 ≤ k,
  let p (n : ℕ) : ℤ := if Nat.Prime (2*(n+s)+1) then 1 else 0
  let D : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun i j =>
    p (i.val+1+j.val) - p (i.val+j.val)
  let t : Fin k := ⟨k-1, by omega⟩
  D.det ≠ 0 → (∑ j, D.adjugate j t) ≠ 0 →
    (∑ j, p j.val * D.adjugate j t) ≠ ∑ j, D.adjugate j t

theorem main : H1 → H2 → OMA.R_OeisA228591_conjecture_R1.H2 := by
  intro singular regular s k hs hk b unbal windows
  let p (n : ℕ) : ℤ := if Nat.Prime (2*(n+s)+1) then 1 else 0
  let D : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun i j =>
    p (i.val+1+j.val) - p (i.val+j.val)
  let t : Fin k := ⟨k-1, by omega⟩
  let P (i : ℕ) := ∑ j : Fin k, p (i+j.val) * b j
  let T := ∑ j, b j
  have eqP (i : ℕ) : P i =
      ∑ j : Fin k, if Nat.Prime (2*(i+j.val+s)+1) then b j else 0 := by
    simp [P, p, ite_mul]
  have first (i : ℕ) (hi : i < k) : P i = T := (eqP i).trans (windows i hi)
  rw [← eqP]
  by_contra fail
  let d := P k - T
  have hd : d ≠ 0 := sub_ne_zero.mpr fail
  have boundary : D *ᵥ b = d • Pi.single t 1 := by
    funext i
    have row : (D *ᵥ b) i = P (i.val+1) - P i.val := by
      simp only [Matrix.mulVec, dotProduct, D, Matrix.of_apply, sub_mul,
        Finset.sum_sub_distrib, P]
    rw [row, first i.val i.isLt]
    by_cases hit : i = t
    · subst i
      have ht : t.val + 1 = k := by dsimp [t]; omega
      rw [ht]
      simp [d]
    · have hlt : i.val + 1 < k := by
        have hne : i.val ≠ t.val := fun e => hit (Fin.ext e)
        dsimp [t] at hne
        omega
      rw [first _ hlt]
      simp [Pi.single_eq_of_ne hit]
  have core := impulse D t b d boundary
  have reg : D.det ≠ 0 := by
    intro hz
    obtain ⟨j, hj⟩ := singular s k hs hk hz
    exact mul_ne_zero hd hj ((core j).trans (by rw [hz, zero_mul]))
  have total : d * (∑ j, D.adjugate j t) = D.det * T := by
    dsimp only [T]
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => core j
  have nz : (∑ j, D.adjugate j t) ≠ 0 := by
    intro hz
    exact mul_ne_zero reg unbal (total.symm.trans (by rw [hz, mul_zero]))
  apply regular s k hs hk reg nz
  apply mul_left_cancel₀ hd
  rw [total, ← first 0 (by omega)]
  simp only [P, zero_add, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_left_comm d, core j, mul_left_comm]

end OMA.R_OeisA228591_conjecture_R1_H2_R1
