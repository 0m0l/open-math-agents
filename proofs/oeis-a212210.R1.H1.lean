import OMAReductions.R_oeis_a212210_R1
import Mathlib

/-!
Step oeis-a212210.R1.H1: `π(x + y) ≤ π(x) + π(y)` for `x ≥ y` and `2 ≤ y ≤ 60`.

`π(x + y) = π(x) + #{k < y : x + 1 + k prime}` (`Nat.count_add`). For `x ≥ 7` every prime in
`(x, x + y]` is coprime to `210 = 2·3·5·7`, and whether `x + 1 + k` is coprime to `210` depends only on
`(x + 1) mod 210`. The kernel checks that every window of `y ≤ 60` consecutive integers starting at
`r < 210` has at most `π(y)` members coprime to `210` (`windows_ok`, a `Bool` computation), with
`π(y)` for `y ≤ 60` from a table checked by `decide`. The cases `x < 7` are checked directly.
-/

namespace OMA.A212210R1H1

/-- `π(y)` for `y ≤ 60`. -/
def piTable : List ℕ :=
  [0, 0, 1, 2, 2, 3, 3, 4, 4, 4, 4, 5, 5, 6, 6, 6, 6, 7, 7, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10,
    11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 13, 13, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 16, 16,
    16, 16, 16, 16, 17, 17]

theorem piTable_eq : ∀ y < 61, Nat.primeCounting y = piTable.getD y 0 := by decide

/-- Every window of `y ≤ 60` integers starting below `210` has at most `π(y)` members coprime
to `210`. -/
def windowsB : Bool :=
  (List.range 210).all fun r => (List.range' 2 59).all fun y =>
    decide (Nat.count (fun k => Nat.Coprime (r + k) 210) y ≤ piTable.getD y 0)

theorem windowsB_eq : windowsB = true := by decide +kernel

theorem windows_ok (r : ℕ) (hr : r < 210) (y : ℕ) (hy1 : 1 < y) (hy60 : y ≤ 60) :
    Nat.count (fun k => Nat.Coprime (r + k) 210) y ≤ piTable.getD y 0 := by
  have h := List.all_eq_true.mp windowsB_eq r (List.mem_range.mpr hr)
  have h2 := List.all_eq_true.mp h y (List.mem_range'_1.mpr ⟨hy1, by omega⟩)
  exact of_decide_eq_true h2

theorem coprime_mod (a b : ℕ) (hab : a % 210 = b % 210) :
    Nat.Coprime a 210 → Nat.Coprime b 210 := by
  intro h
  rw [Nat.coprime_comm] at h ⊢
  unfold Nat.Coprime at h ⊢
  rw [Nat.gcd_rec] at h ⊢
  rwa [← hab]

theorem coprime_of_prime (p : ℕ) (hp : p.Prime) (h7 : 7 < p) : Nat.Coprime p 210 := by
  rw [Nat.Prime.coprime_iff_not_dvd hp]
  intro h
  have h210 : (210 : ℕ) = 2 * (3 * (5 * 7)) := by norm_num
  rw [h210] at h
  rcases (Nat.Prime.dvd_mul hp).mp h with h | h
  · have := Nat.le_of_dvd (by norm_num) h
    omega
  rcases (Nat.Prime.dvd_mul hp).mp h with h | h
  · have := Nat.le_of_dvd (by norm_num) h
    omega
  rcases (Nat.Prime.dvd_mul hp).mp h with h | h
  · have := Nat.le_of_dvd (by norm_num) h
    omega
  · have := Nat.le_of_dvd (by norm_num) h
    omega

end OMA.A212210R1H1

open OMA.A212210R1H1 in
theorem OMA.solution : OMA.R_oeis_a212210_R1.H1 := by
  intro x y hy1 hy60 hyx
  by_cases hx7 : x < 7
  · have key : ∀ x < 7, ∀ y < 7, 1 < y → y ≤ x →
        Nat.primeCounting (x + y) ≤ Nat.primeCounting x + Nat.primeCounting y := by
      decide
    exact key x hx7 y (by omega) hy1 hyx
  · rw [not_lt] at hx7
    have hsplit : Nat.primeCounting (x + y) =
        Nat.primeCounting x + Nat.count (fun k => (x + 1 + k).Prime) y := by
      simp only [Nat.primeCounting, Nat.primeCounting']
      rw [show x + y + 1 = (x + 1) + y by ring, Nat.count_add]
    have hle1 : Nat.count (fun k => (x + 1 + k).Prime) y ≤
        Nat.count (fun k => Nat.Coprime (x + 1 + k) 210) y :=
      Nat.count_mono_left (fun k _ hk => coprime_of_prime _ hk (by omega))
    have hle2 : Nat.count (fun k => Nat.Coprime (x + 1 + k) 210) y ≤
        Nat.count (fun k => Nat.Coprime ((x + 1) % 210 + k) 210) y :=
      Nat.count_mono_left (fun k _ hk => coprime_mod _ _ (by omega) hk)
    have hle3 := windows_ok ((x + 1) % 210) (Nat.mod_lt _ (by norm_num)) y hy1 hy60
    rw [hsplit, piTable_eq y (by omega)]
    omega
