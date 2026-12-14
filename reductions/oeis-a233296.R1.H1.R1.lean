import OMAReductions.R_oeis_a233296_R1
import Mathlib

/-! A common order certificate for both neighbours of a multiple of an odd prime.
A non-identity entry modulo every prime divisor is enforced by a single unit
entry of A−I. When m < (2p−1)², each local order p rules out a small factor.
The size restriction in the supply step is sufficient and is not assumed to be necessary. -/

namespace OMA.R_oeis_a233296_R1_H1_R1
open OMA.S_oeis_a233296

def H1 : Prop :=
  ∀ m p : ℕ, p.Prime → 2 < p → 2 ≤ m → m%2 = 1 → (p ∣ m+1 ∨ p ∣ m-1) →
    m < (2*p-1)^2 →
    (m.Prime ↔ ∃ A : Matrix (Fin 2) (Fin 2) (ZMod m), A^p = 1 ∧
      ∃ i j, IsUnit (A i j - (1 : Matrix (Fin 2) (Fin 2) (ZMod m)) i j))

/-- The outstanding supply problem. The minus case at 12 is treated directly. -/
def H2 : Prop :=
  ∀ n b : ℕ, (b = 2 ∧ 1 < n) ∨ (b = 0 ∧ 2 < n) →
    ¬ ((n-1)*2+b-1).Prime → ¬ (n = 12 ∧ b = 0) →
    ∃ t : ℕ, 0 < t ∧ 2*t+1 < n ∧
      let p := prime (n-2*t)
      let m := 2*t*p+b-1
      m < (2*p-1)^2 ∧
      ∃ A : Matrix (Fin 2) (Fin 2) (ZMod m), A^p = 1 ∧
        ∃ i j, IsUnit (A i j - (1 : Matrix (Fin 2) (Fin 2) (ZMod m)) i j)

theorem main : H1 → H2 → OMA.R_oeis_a233296_R1.H1 := by
  intro criterion supply n b hn he
  have clear (m : ℕ) (hm : m.Prime) (q : ℕ) (hq : q.Prime) (hs : q^2 ≤ m) : ¬ q ∣ m := by
    intro hd
    have := (Nat.prime_dvd_prime_iff_eq hq hm).mp hd
    nlinarith [hq.two_le]
  by_cases h : n = 12 ∧ b = 0
  · obtain ⟨rfl,rfl⟩ := h
    refine ⟨5,by decide,by decide,clear _ ?_⟩
    change (10 * Nat.nth Nat.Prime 1 + 0 - 1).Prime
    rw [Nat.nth_prime_one_eq_three]
    norm_num
  obtain ⟨t,ht,htn,hb,hA⟩ := supply n b hn he h
  let p := prime (n-2*t)
  let m := 2*t*p+b-1
  have hp : p.Prime := Nat.prime_nth_prime _
  have hp2 : 2 < p := by
    rw [← Nat.nth_prime_zero_eq_two]
    exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (show 0 < n-2*t-1 by omega)
  have heq : m = 2*(t*p)+b-1 := by unfold m; rw [mul_assoc]
  have htp : 0 < t*p := Nat.mul_pos ht hp.pos
  have htp' := Nat.le_mul_of_pos_left p ht
  have hd : p ∣ m+1 ∨ p ∣ m-1 := by
    rcases hn with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact Or.inr ⟨2*t,by rw [mul_comm p,mul_assoc]; omega⟩
    · exact Or.inl ⟨2*t,by rw [mul_comm p,mul_assoc]; omega⟩
  exact ⟨t,ht,htn,clear m ((criterion m p hp hp2 (by omega) (by omega) hd hb).mpr hA)⟩

end OMA.R_oeis_a233296_R1_H1_R1
