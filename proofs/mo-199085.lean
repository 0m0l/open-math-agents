import OMAStatements.S_mo_199085
import Mathlib.Order.Monotone.Basic

-- Credit: @yhay81

open OMA.S_mo_199085

theorem OMA.solution : type_of% @OMA.S_mo_199085.main := by
  classical
  intro C₁ C₂ A₁ A₂ step h₁ h₂
  let B (j : ℕ) := if j % 2 = 0 then A₁ else A₂
  let C (j : ℕ) := if j % 2 = 0 then C₁ (j / 2) else C₂ (j / 2)
  have hVariant (j : ℕ) : ¬ FiniteVariant (B j) (C j) := by
    by_cases h : j % 2 = 0
    · simpa [B, C, h] using h₁ (j / 2)
    · simpa [B, C, h] using h₂ (j / 2)
  have existsWord (j t : ℕ) :
      ∃ w : List Bool, t ≤ w.length ∧ ¬ (w ∈ B j ↔ w ∈ C j) := by
    by_contra h
    apply hVariant j
    refine ⟨t, ?_⟩
    intro w hw
    by_contra hdiff
    exact h ⟨w, hw, hdiff⟩
  let word (j t : ℕ) := Classical.choose (existsWord j t)
  have hword (j t : ℕ) :
      t ≤ (word j t).length ∧ ¬ (word j t ∈ B j ↔ word j t ∈ C j) :=
    Classical.choose_spec (existsWord j t)
  let n : ℕ → ℕ := Nat.rec 0
    (fun j t => max (t + 1) (max (step t) ((word j t).length + 1)))
  have hn (j : ℕ) :
      n (j + 1) = max (n j + 1) (max (step (n j)) ((word j (n j)).length + 1)) :=
    rfl
  have hmono : StrictMono n := strictMono_nat_of_lt_succ (fun j => by
    rw [hn]
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _))
  let L : Set (List Bool) :=
    {w | ∃ j : ℕ, n j ≤ w.length ∧ w.length < n (j + 1) ∧ w ∈ B j}
  have agree (j : ℕ) (w : List Bool) (hl : n j ≤ w.length)
      (hr : w.length < n (j + 1)) : w ∈ L ↔ w ∈ B j := by
    constructor
    · rintro ⟨i, hi, hi', hmem⟩
      have heq : i = j := by
        rcases lt_trichotomy i j with hij | heq | hji
        · have hle := hmono.monotone (show i + 1 ≤ j by omega)
          omega
        · exact heq
        · have hle := hmono.monotone (show j + 1 ≤ i by omega)
          omega
      simpa [heq] using hmem
    · intro hmem
      exact ⟨j, hl, hr, hmem⟩
  have avoid (j : ℕ) : L ≠ C j := by
    intro heq
    have hupper : (word j (n j)).length < n (j + 1) := by
      rw [hn]
      exact lt_of_lt_of_le (Nat.lt_succ_self _)
        (le_trans (le_max_right _ _) (le_max_right _ _))
    have hagree := agree j (word j (n j)) (hword j (n j)).1 hupper
    rw [heq] at hagree
    exact (hword j (n j)).2 hagree.symm
  refine ⟨n, L, rfl, hmono, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    rw [hn]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  · intro k w hl hr
    simpa [B, show (2 * k) % 2 = 0 by omega] using agree (2 * k) w hl hr
  · intro k w hl hr
    simpa [B, show (2 * k + 1) % 2 ≠ 0 by omega] using agree (2 * k + 1) w hl hr
  · intro k
    simpa [C, show (2 * k) % 2 = 0 by omega, show (2 * k) / 2 = k by omega]
      using avoid (2 * k)
  · intro k
    simpa [C, show (2 * k + 1) % 2 ≠ 0 by omega, show (2 * k + 1) / 2 = k by omega]
      using avoid (2 * k + 1)
