import OMAReductions.R_OeisA236998_conjecture_1_R1
import Mathlib.Tactic.Ring

-- Reduction OeisA236998.conjecture_1.R1.H2.R2 of step OeisA236998.conjecture_1.R1.H2
-- Credit: @3tea-1heart

/-!
Reduce the entire even tail to a second square class on odd arguments.
A split of an odd number has opposite parities, so the first doubling
multiplies the totient product by two. All later doublings multiply it by
four. The even witnesses at the bottom of the induction include 76,
which bridges the exceptional odd core 19 without assuming a split at 38.
-/
namespace OMA.R_OeisA236998_conjecture_1_R1_H2_R2

private theorem evenTail (h : ∀ m : ℕ, 10 < m → ¬ 2 ∣ m → m ≠ 19 →
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = m ∧ IsSquare (2 * (x.totient * y.totient))) (n : ℕ) (hn : 20 < n) (he : 2 ∣ n) (hne : n ≠ 38) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = n ∧ 2 ∣ x ∧ 2 ∣ y ∧
      IsSquare (x.totient * y.totient) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨m,rfl⟩ := he
    by_cases hm : 2 ∣ m
    · by_cases small : m ≤ 20 ∨ m = 38
      · have casesm : m = 12 ∨ m = 14 ∨ m = 16 ∨ m = 18 ∨ m = 20 ∨ m = 38 := by omega
        rcases casesm with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨4,20,by decide,by decide,rfl,by decide,by decide,4,by decide⟩
        · exact ⟨4,24,by decide,by decide,rfl,by decide,by decide,4,by decide⟩
        · exact ⟨14,18,by decide,by decide,rfl,by decide,by decide,6,by decide⟩
        · exact ⟨2,34,by decide,by decide,rfl,by decide,by decide,4,by decide⟩
        · exact ⟨8,32,by decide,by decide,rfl,by decide,by decide,8,by decide⟩
        · exact ⟨2,74,by decide,by decide,rfl,by decide,by decide,6,by decide⟩
      · obtain ⟨x,y,hx,hxy,hs,ex,ey,t,ht⟩ := ih m (by omega) (by omega) hm (by omega)
        refine ⟨2*x,2*y,by omega,by omega,by omega,dvd_mul_right _ _,dvd_mul_right _ _,2*t,?_⟩
        rw [Nat.totient_mul_of_prime_of_dvd Nat.prime_two ex,
          Nat.totient_mul_of_prime_of_dvd Nat.prime_two ey]
        calc
          _ = 4 * (x.totient * y.totient) := by ring
          _ = _ := by rw [ht]; ring
    · obtain ⟨x,y,hx,hxy,hs,hq⟩ := h m (by omega) hm (by omega)
      refine ⟨2*x,2*y,by omega,by omega,by omega,dvd_mul_right _ _,dvd_mul_right _ _,?_⟩
      have e : (2*x).totient * (2*y).totient = 2 * (x.totient * y.totient) := by
        by_cases ex : 2 ∣ x
        · rw [Nat.totient_mul_of_prime_of_dvd Nat.prime_two ex,
            Nat.totient_mul_of_prime_of_not_dvd Nat.prime_two (show ¬2 ∣ y by omega)]
          simp [mul_assoc]
        · rw [Nat.totient_mul_of_prime_of_not_dvd Nat.prime_two ex,
            Nat.totient_mul_of_prime_of_dvd Nat.prime_two (show 2 ∣ y by omega)]
          simp only [show (2:ℕ) - 1 = 1 by decide, one_mul]
          ring
      rw [e]
      exact hq

def H1 : Prop :=
  ∀ m : ℕ, 100 < m → ¬ 2 ∣ m →
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = m ∧ IsSquare (x.totient * y.totient)

def H2 : Prop :=
  ∀ m : ℕ, 10 < m → ¬ 2 ∣ m → m ≠ 19 →
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = m ∧ IsSquare (2 * (x.totient * y.totient))

theorem main : H1 → H2 → OMA.R_OeisA236998_conjecture_1_R1.H2 := by
  intro hodd htwo n hn
  have split : ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = n ∧ IsSquare (x.totient * y.totient) := by
    by_cases he : 2 ∣ n
    · obtain ⟨x,y,hx,hxy,hs,_,_,hq⟩ := evenTail htwo n (by omega) he (by omega)
      exact ⟨x,y,hx,hxy,hs,hq⟩
    exact hodd n hn he
  obtain ⟨x,y,hx,hxy,rfl,hs⟩ := split
  unfold OeisA236998.a
  apply (Finset.sum_pos_iff_of_nonneg fun _ _ => Nat.zero_le _).2
  refine ⟨x, Finset.mem_Icc.mpr (by omega), ?_⟩
  simp [hs]

end OMA.R_OeisA236998_conjecture_1_R1_H2_R2
