import OMAReductions.R_oeis_a230811_R1

/-!
Keep just the two multiples of 3 and the multiple of 5. On the first
two the order of -2 must be odd, and on the third the order of -4 must
be odd. Each cofactor at 3 also needs a prime in one of two residue
classes satisfying a divisibility condition involving the other factors.
-/

namespace OMA.R_oeis_a230811_R1_H2_R1

open OMA.S_oeis_a230811

def H1 : Prop :=
  ∀ n : ℕ, n.Prime ∨ IsSPSP2 n →
    (3 ∣ n → ∃ d : ℕ, d ∣ n-1 ∧ Odd d ∧ (-2 : ZMod n)^d = 1) ∧
    (5 ∣ n → ∃ d : ℕ, d ∣ n-1 ∧ Odd d ∧ (-4 : ZMod n)^d = 1)

def H2 : Prop :=
  ∀ u : ℕ, (u % 24 = 17 ∨ u % 24 = 19) →
    (∃ d : ℕ, d ∣ 3*u-1 ∧ Odd d ∧ (-2 : ZMod (3*u))^d = 1) →
    ∃ q ∈ u.primeFactors, q < u ∧
      let e := orderOf (-2 : ZMod q)
      1 < e ∧ e ∣ 3*(u/q)-1 ∧
        ((q % 24 = 17 ∧ 8*e ∣ q-1) ∨ (q % 24 = 19 ∧ 6*e ∣ q-1))

def H3 : Prop :=
  ¬ ∃ m w : ℕ, m % 840 ∈ ({41,281,401,449,521,569} : Finset ℕ) ∧
    (w+2 = 3*m ∨ w = 3*m+2) ∧ 5 ∣ w ∧ ¬ 25 ∣ w ∧
    (∃ d : ℕ, d ∣ w-1 ∧ Odd d ∧ (-4 : ZMod w)^d = 1) ∧
    ∀ u : ℕ, u = m ∨ u = m+2 →
      (∃ d : ℕ, d ∣ 3*u-1 ∧ Odd d ∧ (-2 : ZMod (3*u))^d = 1) ∧
      ∃ q ∈ u.primeFactors, q < u ∧
        let e := orderOf (-2 : ZMod q)
        1 < e ∧ e ∣ 3*(u/q)-1 ∧
          ((q % 24 = 17 ∧ 8*e ∣ q-1) ∨ (q % 24 = 19 ∧ 6*e ∣ q-1))

theorem main : H1 → H2 → H3 → OMA.R_oeis_a230811_R1.H2 := by
  intro signs factors no x res n0 n1 n2 n3 n4 n5
  by_contra! h
  have pass (i : ℕ) (hi : i < 6) : (x+2*i).Prime ∨ IsSPSP2 (x+2*i) :=
    or_iff_not_imp_left.mpr (h i hi)
  have layout : ∃ i j : ℕ, i ≤ 2 ∧ j < 6 ∧ 3 ∣ x+2*i ∧ 5 ∣ x+2*j ∧
      (j+1=i ∨ j=i+1) ∧
      ((x+2*i)/3 % 840 ∈ ({41,281,401,449,521,569} : Finset ℕ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at res ⊢
    rcases res with h0|h0|h0|h0|h0|h0|h0|h0|h0|h0
    · exact ⟨1,2,by omega⟩
    · exact ⟨2,3,by omega⟩
    · exact ⟨1,2,by omega⟩
    · exact ⟨0,1,by omega⟩
    · exact ⟨2,3,by omega⟩
    · exact ⟨2,1,by omega⟩
    · exact ⟨2,3,by omega⟩
    · exact ⟨1,2,by omega⟩
    · exact ⟨0,1,by omega⟩
    · exact ⟨2,1,by omega⟩
  obtain ⟨i,j,hi,hj,a,b,adj,rm⟩ := layout
  let m := (x+2*i)/3
  have eq : 3*m = x+2*i := Nat.mul_div_cancel' a
  have w : ¬ 25 ∣ x+2*j := by interval_cases j <;> omega
  unfold H3 at no
  apply no
  refine ⟨m,x+2*j,rm,by omega,b,w,(signs _ (pass j hj)).2 b,?_⟩
  intro u hu
  have cls : u%24 = 17 ∨ u%24 = 19 := by
    change m%840 ∈ _ at rm
    simp only [Finset.mem_insert, Finset.mem_singleton] at rm
    omega
  have ok : (3*u).Prime ∨ IsSPSP2 (3*u) := by
    rcases hu with rfl|rfl
    · rw [eq]
      exact pass i (by omega)
    · rw [show 3*(m+2) = x+2*(i+3) by omega]
      exact pass (i+3) (by omega)
  have z := (signs _ ok).1 (dvd_mul_right _ _)
  exact ⟨z,factors _ cls z⟩

end OMA.R_oeis_a230811_R1_H2_R1
