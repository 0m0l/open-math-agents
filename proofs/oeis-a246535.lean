import OMAStatements.S_oeis_a246535
import Mathlib
namespace OMA.A246535H

def dF : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | f + 1, b, m => if m = 0 then [] else (m % b) :: dF f b (m / b)

theorem dF_eq : ∀ f b m : ℕ, 2 ≤ b → m ≤ f → dF f b m = Nat.digits b m := by
  intro f
  induction f with
  | zero => intro b m _ hm; have : m = 0 := by omega
            subst this; simp [dF]
  | succ f ih =>
    intro b m hb hm
    by_cases h0 : m = 0
    · subst h0; simp [dF]
    · rw [dF, if_neg h0, Nat.digits_def' (by omega) (by omega)]
      congr 1
      apply ih b (m / b) hb
      have : m / b < m := Nat.div_lt_self (by omega) (by omega)
      omega

theorem dist_eq (b m : ℕ) (hb : 2 ≤ b) :
    OMA.S_oeis_a246535.distinct b m = (dF m b m).toFinset.card := by
  rw [OMA.S_oeis_a246535.distinct, dF_eq m b m hb le_rfl]

theorem part1 : ∀ n m : ℕ, 0 < n →
    (OMA.S_oeis_a246535.Good n m ↔
      ∀ b : ℕ, 2 ≤ b → b ^ n ≤ m → OMA.S_oeis_a246535.distinct b m ≤ n) := by
  intro n m _
  constructor
  · intro h b hb _; exact h b hb
  · intro h b hb
    by_cases hbm : b ^ n ≤ m
    · exact h b hb hbm
    · push Not at hbm
      have hl : (Nat.digits b m).length ≤ n := (Nat.digits_length_le_iff (by omega) m).mpr hbm
      exact (List.toFinset_card_le _).trans hl

theorem chk1 : ∀ b ∈ Finset.Icc 2 37, (dF 2610787117 b 2610787117).toFinset.card ≤ 6 := by
  decide +kernel

theorem chk2 : (dF 2610787118 8 2610787118).toFinset.card = 7 := by decide +kernel
theorem chk3 : (dF 2610787117 7 2610787117).toFinset.card = 5 := by decide +kernel
theorem chk4 : (dF 2610787118 37 2610787118).toFinset.card = 5 := by decide +kernel

end OMA.A246535H

open OMA.A246535H in
theorem OMA.solution : type_of% @OMA.S_oeis_a246535.main := by
  refine ⟨part1, ?_, ?_, ?_, ?_⟩
  · rw [part1 6 _ (by norm_num)]
    intro b hb hbm
    have hb37 : b ≤ 37 := by
      by_contra hc
      push Not at hc
      have : 38 ^ 6 ≤ b ^ 6 := Nat.pow_le_pow_left hc 6
      norm_num at this
      omega
    rw [dist_eq b _ hb]
    exact chk1 b (Finset.mem_Icc.mpr ⟨hb, hb37⟩)
  · intro h
    have := h 8 (by norm_num)
    rw [dist_eq 8 _ (by norm_num), chk2] at this
    omega
  · rw [dist_eq 7 _ (by norm_num), chk3]
  · rw [dist_eq 37 _ (by norm_num), chk4]
