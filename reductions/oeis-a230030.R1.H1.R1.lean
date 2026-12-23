import OMAReductions.R_oeis_a230030_R1
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace OMA.R_oeis_a230030_R1_H1_R1

private theorem tailDigits (n : ℕ) (h : ∀ d ∈ Nat.digits 5 n, d ≤ 1) :
    ∀ d ∈ Nat.digits 5 (n/5), d ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn, Nat.digits_zero]
  · intro d hd
    apply h d
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 5) hn]
    exact List.mem_cons_of_mem _ hd

private theorem units {n : ℕ} (h : ∀ d ∈ Nat.digits 5 n, d ≤ 1) : n%5 ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn]
  · apply h
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 5) hn]
    exact List.mem_cons_self

private theorem residues (n : ℕ) (hn : n%5 = 1) (hs : n^2/5%5 ≤ 1) :
    n%25 = 1 ∨ n%25 = 16 := by
  let r := n%25
  let k := n/25
  have expand : n = r + k*25 := by
    simpa only [r,k,Nat.mul_comm 25] using (Nat.mod_add_div n 25).symm
  have hr : r<25 := Nat.mod_lt _ (by decide)
  have r1 : r%5=1 := by omega
  have sq : n^2 = r^2 + (10*r*k+125*k^2)*5 := by rw [expand]; ring
  rw [sq,Nat.add_mul_div_right _ _ (by decide : 0<5)] at hs
  have hmod : (10*r*k+125*k^2)%5=0 := by
    rw [show 10*r*k+125*k^2 = (2*r*k+25*k^2)*5 by ring]
    simp
  rw [Nat.add_mod (r^2/5),hmod,add_zero,Nat.mod_mod] at hs
  have vals : r=1 ∨ r=6 ∨ r=11 ∨ r=16 ∨ r=21 := by omega
  change r=1 ∨ r=16
  rcases vals with e|e|e|e|e
  · exact Or.inl e
  · norm_num [e] at hs
  · norm_num [e] at hs
  · exact Or.inr e
  · norm_num [e] at hs

/-- The suffix is 01. Classify the remaining digits after removing it. -/
def H1 : Prop := ∀ k : ℕ, (∀ d ∈ Nat.digits 5 (25*k^2 + 2*k), d ≤ 1) →
  25*k+1 = 1 ∨ 25*k+1 = 6132750376 ∨ ∃ j : ℕ,
    25*k+1 = 25*(5^(j+4))^4+15*(5^(j+4))^3+3*5^(j+4)+1-4*(5^(j+4))^2

/-- The suffix is 11. This branch has no listed positive root. -/
def H2 : Prop := ∀ k : ℕ, ∃ d ∈ Nat.digits 5 (25*k^2 + 32*k + 10), 1 < d

theorem main : H1 → H2 → OMA.R_oeis_a230030_R1.H1 := by
  intro h1 h16 n ht hn
  have low := tailDigits _ ht.2
  have top : ∀ d ∈ Nat.digits 5 (n^2/25), d ≤ 1 := by
    simpa only [Nat.div_div_eq_div_mul] using tailDigits _ low
  have expand : n = n%25 + (n/25)*25 := by
    simpa only [Nat.mul_comm 25] using (Nat.mod_add_div n 25).symm
  rcases residues n hn (units low) with h|h
  · have eq : n = 25*(n/25)+1 := by omega
    have q : n^2/25 = 25*(n/25)^2 + 2*(n/25) := by
      calc
        _ = ((25*(n/25)+1)^2)/25 := congrArg (fun r : ℕ => r^2/25) eq
        _ = _ := by
          rw [show (25*(n/25)+1)^2 = 1+(25*(n/25)^2+2*(n/25))*25 by ring,
            Nat.add_mul_div_right _ _ (by decide : 0<25)]
          omega
    rw [q] at top
    simpa only [← eq] using h1 (n/25) top
  · have eq : n = 25*(n/25)+16 := by omega
    have q : n^2/25 = 25*(n/25)^2 + 32*(n/25) + 10 := by
      calc
        _ = ((25*(n/25)+16)^2)/25 := congrArg (fun r : ℕ => r^2/25) eq
        _ = _ := by
          rw [show (25*(n/25)+16)^2 = 256+(25*(n/25)^2+32*(n/25))*25 by ring,
            Nat.add_mul_div_right _ _ (by decide : 0<25)]
          omega
    rw [q] at top
    obtain ⟨d,hd,bad⟩ := h16 (n/25)
    exact (bad.not_ge (top d hd)).elim

end OMA.R_oeis_a230030_R1_H1_R1
