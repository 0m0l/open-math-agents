import OMAReductions.R_oeis_a230811_R1_H2_R1

/-!
Exclude small first cofactors by checking a prime divisor below the
square root and the compatible complementary factors. Only the first
of the three congruences is needed in this finite range.
-/

namespace OMA.R_oeis_a230811_R1_H2_R1_H3_R1

def H1 : Prop :=
  ∀ m : ℕ, m % 840 ∈ ({41,281,401,449,521,569} : Finset ℕ) →
    (∃ q ∈ m.primeFactors, q < m) →
    (∃ d : ℕ, d ∣ 3*m-1 ∧ Odd d ∧ (-2 : ZMod (3*m))^d = 1) →
    100000000 < m

def H2 : Prop :=
  ¬ ∃ m w : ℕ, 100000000 < m ∧ m % 840 ∈ ({41,281,401,449,521,569} : Finset ℕ) ∧
    (w+2 = 3*m ∨ w = 3*m+2) ∧ 5 ∣ w ∧ ¬ 25 ∣ w ∧
    (∃ d : ℕ, d ∣ w-1 ∧ Odd d ∧ (-4 : ZMod w)^d = 1) ∧
    ∀ u : ℕ, u = m ∨ u = m+2 →
      (∃ d : ℕ, d ∣ 3*u-1 ∧ Odd d ∧ (-2 : ZMod (3*u))^d = 1) ∧
      ∃ q ∈ u.primeFactors, q < u ∧
        let e := orderOf (-2 : ZMod q)
        1 < e ∧ e ∣ 3*(u/q)-1 ∧
          ((q % 24 = 17 ∧ 8*e ∣ q-1) ∨ (q % 24 = 19 ∧ 6*e ∣ q-1))

theorem main : H1 → H2 → OMA.R_oeis_a230811_R1_H2_R1.H3 := by
  rintro bound no ⟨m,w,res,adj,dv,avoid,test,both⟩
  obtain ⟨hit,q,hq,lt,_⟩ := both m (Or.inl rfl)
  exact no ⟨m,w,bound m res ⟨q,hq,lt⟩ hit,res,adj,dv,avoid,test,both⟩

end OMA.R_oeis_a230811_R1_H2_R1_H3_R1
