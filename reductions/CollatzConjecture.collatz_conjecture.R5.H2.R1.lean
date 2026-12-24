import OMAReductions.R_CollatzConjecture_collatz_conjecture_R5

-- Credit: @ledester
/- A forward and backward descent sieve. The remaining starts need only
meet a smaller positive orbit, with no prescribed meeting time. -/
namespace OMA.R_CollatzConjecture_collatz_conjecture_R5_H2_R1

open CollatzConjecture

def H1 : Prop := ∀ n : ℕ, n % 3 = 0 →
    (n % 32 = 7 ∨ n % 32 = 15 ∨ n % 32 = 27 ∨ n % 32 = 31) →
    ∃ m : ℕ, 0 < m ∧ m < n ∧ ∃ i j : ℕ, collatzStep^[i] n = collatzStep^[j] m

def H2 : Prop := ∀ n : ℕ, (n % 9 = 1 ∨ n % 9 = 7) →
    (n % 32 = 7 ∨ n % 32 = 15 ∨ n % 32 = 27 ∨ n % 32 = 31) →
    ∃ m : ℕ, 0 < m ∧ m < n ∧ ∃ i j : ℕ, collatzStep^[i] n = collatzStep^[j] m

section Proof

private theorem shift {x y : ℕ} (h : collatzStep x = y) :
    (∃ t : ℕ, collatzStep^[t] x = 1) ↔ (∃ t : ℕ, collatzStep^[t] y = 1) := by
  subst y
  constructor
  · rintro ⟨_ | t, ht⟩
    · change x = 1 at ht
      subst x
      exact ⟨2, by decide⟩
    · exact ⟨t, by simpa only [Function.iterate_succ_apply] using ht⟩
  · rintro ⟨t, ht⟩
    exact ⟨t+1, by rwa [Function.iterate_succ_apply]⟩

private theorem along (x t : ℕ) :
    (∃ i : ℕ, collatzStep^[i] x = 1) ↔
    (∃ i : ℕ, collatzStep^[i] (collatzStep^[t] x) = 1) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (shift rfl)

private theorem one (k : ℕ) :
    (∃ t : ℕ, collatzStep^[t] (4*k+1) = 1) ↔
    (∃ t : ℕ, collatzStep^[t] (3*k+1) = 1) := by
  rw [shift (x := 4*k+1) (y := 12*k+4) (by rw [collatzStep, if_neg (by rw [Nat.even_iff]; omega)]; omega)]
  rw [shift (x := 12*k+4) (y := 6*k+2) (by rw [collatzStep, if_pos (by rw [Nat.even_iff]; omega)]; omega)]
  rw [shift (x := 6*k+2) (y := 3*k+1) (by rw [collatzStep, if_pos (by rw [Nat.even_iff]; omega)]; omega)]

private theorem three (k : ℕ) :
    (∃ t : ℕ, collatzStep^[t] (16*k+3) = 1) ↔
    (∃ t : ℕ, collatzStep^[t] (9*k+2) = 1) := by
  rw [shift (x := 16*k+3) (y := 48*k+10) (by rw [collatzStep, if_neg (by rw [Nat.even_iff]; omega)]; omega)]
  rw [shift (x := 48*k+10) (y := 24*k+5) (by rw [collatzStep, if_pos (by rw [Nat.even_iff]; omega)]; omega)]
  rw [shift (x := 24*k+5) (y := 72*k+16) (by rw [collatzStep, if_neg (by rw [Nat.even_iff]; omega)]; omega)]
  rw [shift (x := 72*k+16) (y := 36*k+8) (by rw [collatzStep, if_pos (by rw [Nat.even_iff]; omega)]; omega)]
  rw [shift (x := 36*k+8) (y := 18*k+4) (by rw [collatzStep, if_pos (by rw [Nat.even_iff]; omega)]; omega)]
  rw [shift (x := 18*k+4) (y := 9*k+2) (by rw [collatzStep, if_pos (by rw [Nat.even_iff]; omega)]; omega)]

private theorem eleven (k : ℕ) :
    (∃ t : ℕ, collatzStep^[t] (32*k+11) = 1) ↔
    (∃ t : ℕ, collatzStep^[t] (27*k+10) = 1) := by
  rw [shift (x := 32*k+11) (y := 96*k+34) (by rw [collatzStep, if_neg (by rw [Nat.even_iff]; omega)]; omega)]
  rw [shift (x := 96*k+34) (y := 48*k+17) (by rw [collatzStep, if_pos (by rw [Nat.even_iff]; omega)]; omega)]
  rw [shift (x := 48*k+17) (y := 144*k+52) (by rw [collatzStep, if_neg (by rw [Nat.even_iff]; omega)]; omega)]
  rw [shift (x := 144*k+52) (y := 72*k+26) (by rw [collatzStep, if_pos (by rw [Nat.even_iff]; omega)]; omega)]
  rw [shift (x := 72*k+26) (y := 36*k+13) (by rw [collatzStep, if_pos (by rw [Nat.even_iff]; omega)]; omega)]
  rw [shift (x := 36*k+13) (y := 108*k+40) (by rw [collatzStep, if_neg (by rw [Nat.even_iff]; omega)]; omega)]
  rw [shift (x := 108*k+40) (y := 54*k+20) (by rw [collatzStep, if_pos (by rw [Nat.even_iff]; omega)]; omega)]
  rw [shift (x := 54*k+20) (y := 27*k+10) (by rw [collatzStep, if_pos (by rw [Nat.even_iff]; omega)]; omega)]

private theorem twentythree (k : ℕ) :
    (∃ t : ℕ, collatzStep^[t] (32*k+23) = 1) ↔
    (∃ t : ℕ, collatzStep^[t] (27*k+20) = 1) := by
  rw [shift (x := 32*k+23) (y := 96*k+70) (by rw [collatzStep, if_neg (by rw [Nat.even_iff]; omega)]; omega)]
  rw [shift (x := 96*k+70) (y := 48*k+35) (by rw [collatzStep, if_pos (by rw [Nat.even_iff]; omega)]; omega)]
  rw [shift (x := 48*k+35) (y := 144*k+106) (by rw [collatzStep, if_neg (by rw [Nat.even_iff]; omega)]; omega)]
  rw [shift (x := 144*k+106) (y := 72*k+53) (by rw [collatzStep, if_pos (by rw [Nat.even_iff]; omega)]; omega)]
  rw [shift (x := 72*k+53) (y := 216*k+160) (by rw [collatzStep, if_neg (by rw [Nat.even_iff]; omega)]; omega)]
  rw [shift (x := 216*k+160) (y := 108*k+80) (by rw [collatzStep, if_pos (by rw [Nat.even_iff]; omega)]; omega)]
  rw [shift (x := 108*k+80) (y := 54*k+40) (by rw [collatzStep, if_pos (by rw [Nat.even_iff]; omega)]; omega)]
  rw [shift (x := 54*k+40) (y := 27*k+20) (by rw [collatzStep, if_pos (by rw [Nat.even_iff]; omega)]; omega)]

private theorem backTwo (k : ℕ) :
    (∃ t : ℕ, collatzStep^[t] (2*k+1) = 1) ↔
    (∃ t : ℕ, collatzStep^[t] (3*k+2) = 1) := by
  rw [shift (x := 2*k+1) (y := 6*k+4) (by rw [collatzStep, if_neg (by rw [Nat.even_iff]; omega)]; omega)]
  rw [shift (x := 6*k+4) (y := 3*k+2) (by rw [collatzStep, if_pos (by rw [Nat.even_iff]; omega)]; omega)]

private theorem backFour (k : ℕ) :
    (∃ t : ℕ, collatzStep^[t] (8*k+3) = 1) ↔
    (∃ t : ℕ, collatzStep^[t] (9*k+4) = 1) := by
  rw [shift (x := 8*k+3) (y := 24*k+10) (by rw [collatzStep, if_neg (by rw [Nat.even_iff]; omega)]; omega)]
  rw [shift (x := 24*k+10) (y := 12*k+5) (by rw [collatzStep, if_pos (by rw [Nat.even_iff]; omega)]; omega)]
  rw [shift (x := 12*k+5) (y := 36*k+16) (by rw [collatzStep, if_neg (by rw [Nat.even_iff]; omega)]; omega)]
  rw [shift (x := 36*k+16) (y := 18*k+8) (by rw [collatzStep, if_pos (by rw [Nat.even_iff]; omega)]; omega)]
  rw [shift (x := 18*k+8) (y := 9*k+4) (by rw [collatzStep, if_pos (by rw [Nat.even_iff]; omega)]; omega)]

private theorem reaches (h₁ : H1) (h₂ : H2) (n : ℕ) (hn : 0 < n) :
    ∃ t : ℕ, collatzStep^[t] n = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases base : n = 1
    · exact ⟨0, base⟩
    by_cases even : n % 2 = 0
    · exact (shift (x := n) (y := n/2) (by rw [collatzStep, if_pos (Nat.even_iff.mpr even)])).mpr
        (ih _ (by omega) (by omega))
    by_cases hone : n % 4 = 1
    · rw [show n = 4*(n/4)+1 by omega]
      exact (one (n/4)).mpr (ih _ (by omega) (by omega))
    by_cases hthree : n % 16 = 3
    · rw [show n = 16*(n/16)+3 by omega]
      exact (three (n/16)).mpr (ih _ (by omega) (by omega))
    by_cases heleven : n % 32 = 11
    · rw [show n = 32*(n/32)+11 by omega]
      exact (eleven (n/32)).mpr (ih _ (by omega) (by omega))
    by_cases htwentythree : n % 32 = 23
    · rw [show n = 32*(n/32)+23 by omega]
      exact (twentythree (n/32)).mpr (ih _ (by omega) (by omega))
    by_cases hbackTwo : n % 3 = 2
    · rw [show n = 3*(n/3)+2 by omega]
      exact (backTwo (n/3)).mp (ih _ (by omega) (by omega))
    by_cases hbackFour : n % 9 = 4
    · rw [show n = 9*(n/9)+4 by omega]
      exact (backFour (n/9)).mp (ih _ (by omega) (by omega))
    have rem : n % 32 = 7 ∨ n % 32 = 15 ∨ n % 32 = 27 ∨ n % 32 = 31 := by omega
    obtain ⟨m, pos, lt, i, j, meet⟩ :=
      (em (n % 3 = 0)).elim (fun h => h₁ n h rem) (fun h => h₂ n (by omega) rem)
    apply (along n i).mpr
    rw [meet]
    exact (along m j).mp (ih m lt pos)

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R5.H2 := by
  intro h₁ h₂ k
  obtain ⟨t, ht⟩ := reaches h₁ h₂ (4*k+3) (by omega)
  exact ⟨t, decide_eq_true ht⟩

end Proof
end OMA.R_CollatzConjecture_collatz_conjecture_R5_H2_R1

