import OMAReductions.R_oeis_a230030_R1
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! The two forced two-digit suffixes give independent digit-polynomial
    classification problems. Their upper polynomials come from removing
    the exact suffix of the square before applying the digit constraint. -/
namespace OMA.R_oeis_a230030_R1_H2_R1

private theorem lower_suffix (n : ℕ) (h : ∀ d ∈ Nat.digits 5 n, d ≤ 1) :
    ∀ d ∈ Nat.digits 5 (n/5), d ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn, Nat.digits_zero]
  · intro d hd
    apply h d
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 5) hn]
    exact List.mem_cons_of_mem _ hd

private theorem head_digit {n : ℕ} (hn : n ≠ 0)
    (h : ∀ d ∈ Nat.digits 5 n, d ≤ 1) : n%5 ≤ 1 := by
  apply h
  rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 5) hn]
  exact List.mem_cons_self

private theorem residues (n : ℕ) (hn : n%5 = 4) (hs : n^2/5%5 ≤ 1) :
    n%25 = 9 ∨ n%25 = 24 := by
  let r := n%25
  let k := n/25
  have expand : n = r + k*25 := by
    simpa only [r,k,Nat.mul_comm 25] using (Nat.mod_add_div n 25).symm
  have hr : r<25 := Nat.mod_lt _ (by decide)
  have r4 : r%5=4 := by omega
  have sq : n^2 = r^2 + (10*r*k+125*k^2)*5 := by rw [expand]; ring
  rw [sq,Nat.add_mul_div_right _ _ (by decide : 0<5)] at hs
  have hmod : (10*r*k+125*k^2)%5=0 := by
    rw [show 10*r*k+125*k^2 = (2*r*k+25*k^2)*5 by ring]
    simp
  rw [Nat.add_mod (r^2/5),hmod,add_zero,Nat.mod_mod] at hs
  have vals : r=4 ∨ r=9 ∨ r=14 ∨ r=19 ∨ r=24 := by omega
  change r=9 ∨ r=24
  rcases vals with e|e|e|e|e
  · norm_num [e] at hs
  · exact Or.inl e
  · norm_num [e] at hs
  · norm_num [e] at hs
  · exact Or.inr e

def H1 : Prop := ∀ k : ℕ, (∀ d ∈ Nat.digits 5 (25*k^2 + 18*k + 3), d ≤ 1) →
  k = 33569121436

def H2 : Prop := ∀ k : ℕ, (∀ d ∈ Nat.digits 5 (25*k^2 + 48*k + 23), d ≤ 1) →
  k = 38911 ∨ k = 122050934

theorem main : H1 → H2 → OMA.R_oeis_a230030_R1.H2 := by
  intro h9 h24 n ht hn
  have hp : n^2/5 ≠ 0 := by
    have h4 : 4 ≤ n := by omega
    have hv : 16 ≤ n^2 := by nlinarith
    omega
  have low := lower_suffix _ ht.2
  have digit := head_digit hp low
  have top : ∀ d ∈ Nat.digits 5 (n^2/25), d ≤ 1 := by
    simpa only [Nat.div_div_eq_div_mul] using lower_suffix _ low
  have expand : n = n%25 + (n/25)*25 := by
    simpa only [Nat.mul_comm 25] using (Nat.mod_add_div n 25).symm
  rcases residues n hn digit with h|h
  · have q : n^2/25 = 25*(n/25)^2 + 18*(n/25) + 3 := by
      calc
        _ = ((n/25*25+9)^2)/25 := by congr 2; omega
        _ = _ := by
          rw [show (n/25*25+9)^2 = 81 + (25*(n/25)^2+18*(n/25))*25 by ring]
          rw [Nat.add_mul_div_right _ _ (by decide : 0<25)]
          omega
    rw [q] at top
    exact Or.inr (Or.inr (by have eq := h9 _ top; omega))
  · have q : n^2/25 = 25*(n/25)^2 + 48*(n/25) + 23 := by
      calc
        _ = ((n/25*25+24)^2)/25 := by congr 2; omega
        _ = _ := by
          rw [show (n/25*25+24)^2 = 576 + (25*(n/25)^2+48*(n/25))*25 by ring]
          rw [Nat.add_mul_div_right _ _ (by decide : 0<25)]
          omega
    rw [q] at top
    rcases h24 _ top with eq|eq
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))

end OMA.R_oeis_a230030_R1_H2_R1
