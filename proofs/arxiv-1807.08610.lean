import OMAStatements.S_arxiv_1807_08610
import Mathlib

namespace OMA.X180708610
open OMA.S_arxiv_1807_08610

theorem qsym (S : Steps) (n : ℕ) : ∀ x y : ℤ, walks S n x y = walks S n y x := by
  induction n with
  | zero => intro x y; simp only [walks]; split_ifs <;> omega
  | succ n ih =>
    intro x y
    simp only [walks]
    rw [ih (x-1) (y-1), ih (x+1) (y+1), ih (x-1) y, ih x (y-1), ih (x+1) y, ih x (y+1)]
    have e : (x < 0 ∧ y < 0) ↔ (y < 0 ∧ x < 0) := and_comm
    simp only [e]
    split_ifs <;> ring

theorem qneg (S : Steps) (n : ℕ) (x y : ℤ) (h : x < 0 ∧ y < 0) : walks S n x y = 0 := by
  cases n with
  | zero => simp only [walks]; rw [if_neg (by omega)]
  | succ n => simp only [walks]; rw [if_pos h]

theorem qsucc (S : Steps) (n : ℕ) (x y : ℤ) (h : ¬ (x < 0 ∧ y < 0)) :
    walks S (n+1) x y = flag S.ne * walks S n (x-1) (y-1) + flag S.sw * walks S n (x+1) (y+1) +
      flag S.en * (walks S n (x-1) y + walks S n x (y-1)) +
      flag S.ws * (walks S n (x+1) y + walks S n x (y+1)) := by
  rw [walks, if_neg h]

theorem qlp (f : ℤ → ℤ → ℤ) (x y : ℤ) (h : 0 ≤ x ∧ y < x) : lower f x y = f x y := by
  rw [lower, if_pos h]
theorem qln (f : ℤ → ℤ → ℤ) (x y : ℤ) (h : ¬ (0 ≤ x ∧ y < x)) : lower f x y = 0 := by
  rw [lower, if_neg h]
theorem qdp (f : ℤ → ℤ → ℤ) (x y : ℤ) (h : 0 ≤ x ∧ x = y) : diag f x y = f x y := by
  rw [diag, if_pos h]
theorem qdn (f : ℤ → ℤ → ℤ) (x y : ℤ) (h : ¬ (0 ≤ x ∧ x = y)) : diag f x y = 0 := by
  rw [diag, if_neg h]
theorem qap (f : ℤ → ℤ → ℤ) (x y : ℤ) (h : x = 0 ∧ y < 0) : axis f x y = f x y := by
  rw [axis, if_pos h]
theorem qan (f : ℤ → ℤ → ℤ) (x y : ℤ) (h : ¬ (x = 0 ∧ y < 0)) : axis f x y = 0 := by
  rw [axis, if_neg h]
theorem qop (f : ℤ → ℤ → ℤ) (x y : ℤ) (h : x = 0 ∧ y = 0) : origin f x y = f x y := by
  obtain ⟨rfl, rfl⟩ := h; rw [origin, if_pos ⟨rfl, rfl⟩]
theorem qon (f : ℤ → ℤ → ℤ) (x y : ℤ) (h : ¬ (x = 0 ∧ y = 0)) : origin f x y = 0 := by
  rw [origin, if_neg h]

end OMA.X180708610

open OMA.S_arxiv_1807_08610 OMA.X180708610 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1807_08610.main := by
  intro S x y
  constructor
  · simp only [lower, diag, walks]
    by_cases h : x = 0 ∧ y = 0
    · obtain ⟨rfl, rfl⟩ := h; simp
    · rw [if_neg h]; split_ifs <;> omega
  · intro n
    dsimp only
    obtain h1 | h1 | h1 | h1 | h1 : y < x - 1 ∨ y = x - 1 ∨ y = x ∨ y = x + 1 ∨ x + 1 < y := by omega
    all_goals
      obtain h2 | h2 | h2 | h2 : x < -1 ∨ x = -1 ∨ x = 0 ∨ 0 < x := by omega
      all_goals
        obtain h3 | h3 | h3 : y < -1 ∨ y = -1 ∨ -1 < y := by omega
        all_goals
          first
          | (exfalso; omega)
          | (try subst h1
             simp (disch := omega) only [qlp, qln, qdp, qdn, qap, qan, qop, qon, qsucc, qneg]
             try simp only [qsym S n (x-1) x, qsym S n x (x+1)]
             try simp only [qsym S n (y-1) y, qsym S n y (y+1)]
             ring1)
