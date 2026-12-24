import OMAStatements.S_sierpinski_pentagon_cycle_entry_conjecture
import Mathlib

namespace OMA.R_sierpinski_pentagon_cycle_entry_conjecture_R1

open OMA.S_sierpinski_pentagon_cycle_entry_conjecture

/-- Descent for the three classes of `n ≡ 1 (mod 25)` modulo `625` that the file leaves open:
some iterate of `T` falls below `n`. -/
def H1 : Prop :=
  ∀ n : ℕ, n % 625 ∈ ({51, 301, 551} : Finset ℕ) → 40 < n → ∃ k : ℕ, T^[k] n < n

/-- Descent for the three classes of `n ≡ 6 (mod 25)` modulo `625` that the file leaves open. -/
def H2 : Prop :=
  ∀ n : ℕ, n % 625 ∈ ({131, 256, 506} : Finset ℕ) → 40 < n → ∃ k : ℕ, T^[k] n < n

/-- Descent for the eleven classes of `n ≡ 11 (mod 25)` modulo `625` that the file leaves open. -/
def H3 : Prop :=
  ∀ n : ℕ, n % 625 ∈ ({86, 111, 136, 211, 336, 361, 386, 461, 486, 511, 586} : Finset ℕ) → 40 < n → ∃ k : ℕ, T^[k] n < n

theorem T0 (q : ℕ) : T (5 * q + 0) = q := by
  unfold T
  have h1 : (5 * q + 0) % 5 = 0 := by omega
  have h2 : (5 * q + 0) / 5 = q := by omega
  simp only [h1, h2]
  show 1 * q + 0 = q
  ring

theorem T1 (q : ℕ) : T (5 * q + 1) = 9 * q + 8 := by
  unfold T
  have h1 : (5 * q + 1) % 5 = 1 := by omega
  have h2 : (5 * q + 1) / 5 = q := by omega
  simp only [h1, h2]
  rfl

theorem T2 (q : ℕ) : T (5 * q + 2) = 3 * q + 7 := by
  unfold T
  have h1 : (5 * q + 2) % 5 = 2 := by omega
  have h2 : (5 * q + 2) / 5 = q := by omega
  simp only [h1, h2]
  rfl

theorem T3 (q : ℕ) : T (5 * q + 3) = 3 * q + 4 := by
  unfold T
  have h1 : (5 * q + 3) % 5 = 3 := by omega
  have h2 : (5 * q + 3) / 5 = q := by omega
  simp only [h1, h2]
  rfl

theorem T4 (q : ℕ) : T (5 * q + 4) = q + 9 := by
  unfold T
  have h1 : (5 * q + 4) % 5 = 4 := by omega
  have h2 : (5 * q + 4) / 5 = q := by omega
  simp only [h1, h2]
  show 1 * q + 9 = q + 9
  ring

theorem T_pos (n : ℕ) (hn : 0 < n) : 0 < T n := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 5 ∧ n = 5 * q + r :=
    ⟨n / 5, n % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 5).symm⟩
  interval_cases r
  · rw [T0]; omega
  · rw [T1]; omega
  · rw [T2]; omega
  · rw [T3]; omega
  · rw [T4]; omega

theorem iter_pos (k : ℕ) : ∀ n : ℕ, 0 < n → 0 < T^[k] n := by
  induction k with
  | zero => intro n hn; simpa using hn
  | succ k ih =>
    intro n hn
    rw [Function.iterate_succ_apply]
    exact ih _ (T_pos n hn)

theorem small : ∀ n : ℕ, 1 ≤ n → n ≤ 40 → ∃ k : ℕ, T^[k] n = 2 := by
  intro n h1 h2
  interval_cases n
  · exact ⟨4, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨4, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨6, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨9, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨10, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨4, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨4, by decide⟩
  · exact ⟨4, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨6, by decide⟩
  · exact ⟨8, by decide⟩
  · exact ⟨6, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨11, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨8, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨6, by decide⟩
  · exact ⟨6, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨6, by decide⟩
  · exact ⟨6, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨4, by decide⟩

theorem descent (n : ℕ) (hn : 40 < n) (hbad : n % 625 ∉ ({51, 86, 111, 131, 136, 211, 256, 301, 336, 361, 386, 461, 486, 506, 511, 551, 586} : Finset ℕ)) :
    ∃ k : ℕ, T^[k] n < n := by
  obtain ⟨t1, v, hv, rfl⟩ : ∃ u v, v < 5 ∧ n = 5 * u + v :=
    ⟨n / 5, n % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 5).symm⟩
  interval_cases v
  · have e0 : T (5 * t1 + 0) = 1 * t1 + 0 := by
      rw [show 5 * t1 + 0 = 5 * (1 * t1 + 0) + 0 by ring, T0]; try ring
    refine ⟨1, ?_⟩
    rw [Function.iterate_succ_apply, e0, Function.iterate_zero_apply]
    omega
  · obtain ⟨t2, v, hv, rfl⟩ : ∃ u v, v < 5 ∧ t1 = 5 * u + v :=
      ⟨t1 / 5, t1 % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t1 5).symm⟩
    interval_cases v
    · rw [show 5 * (5 * t2 + 0) + 1 = 25 * t2 + 1 by ring] at hn hbad ⊢
      obtain ⟨t3, v, hv, rfl⟩ : ∃ u v, v < 5 ∧ t2 = 5 * u + v :=
        ⟨t2 / 5, t2 % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t2 5).symm⟩
      interval_cases v
      · rw [show 25 * (5 * t3 + 0) + 1 = 125 * t3 + 1 by ring] at hn hbad ⊢
        have e0 : T (125 * t3 + 1) = 225 * t3 + 8 := by
          rw [show 125 * t3 + 1 = 5 * (25 * t3 + 0) + 1 by ring, T1]; try ring
        have e1 : T (225 * t3 + 8) = 135 * t3 + 7 := by
          rw [show 225 * t3 + 8 = 5 * (45 * t3 + 1) + 3 by ring, T3]; try ring
        have e2 : T (135 * t3 + 7) = 81 * t3 + 10 := by
          rw [show 135 * t3 + 7 = 5 * (27 * t3 + 1) + 2 by ring, T2]; try ring
        refine ⟨3, ?_⟩
        rw [Function.iterate_succ_apply, e0, Function.iterate_succ_apply, e1, Function.iterate_succ_apply, e2, Function.iterate_zero_apply]
        omega
      · rw [show 25 * (5 * t3 + 1) + 1 = 125 * t3 + 26 by ring] at hn hbad ⊢
        have e0 : T (125 * t3 + 26) = 225 * t3 + 53 := by
          rw [show 125 * t3 + 26 = 5 * (25 * t3 + 5) + 1 by ring, T1]; try ring
        have e1 : T (225 * t3 + 53) = 135 * t3 + 34 := by
          rw [show 225 * t3 + 53 = 5 * (45 * t3 + 10) + 3 by ring, T3]; try ring
        have e2 : T (135 * t3 + 34) = 27 * t3 + 15 := by
          rw [show 135 * t3 + 34 = 5 * (27 * t3 + 6) + 4 by ring, T4]; try ring
        refine ⟨3, ?_⟩
        rw [Function.iterate_succ_apply, e0, Function.iterate_succ_apply, e1, Function.iterate_succ_apply, e2, Function.iterate_zero_apply]
        omega
      · rw [show 25 * (5 * t3 + 2) + 1 = 125 * t3 + 51 by ring] at hn hbad ⊢
        obtain ⟨t4, v, hv, rfl⟩ : ∃ u v, v < 5 ∧ t3 = 5 * u + v :=
          ⟨t3 / 5, t3 % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t3 5).symm⟩
        interval_cases v
        · rw [show 125 * (5 * t4 + 0) + 51 = 625 * t4 + 51 by ring] at hn hbad ⊢
          exfalso; apply hbad
          rw [show (625 * t4 + 51) % 625 = 51 by omega]; decide
        · rw [show 125 * (5 * t4 + 1) + 51 = 625 * t4 + 176 by ring] at hn hbad ⊢
          have e0 : T (625 * t4 + 176) = 1125 * t4 + 323 := by
            rw [show 625 * t4 + 176 = 5 * (125 * t4 + 35) + 1 by ring, T1]; try ring
          have e1 : T (1125 * t4 + 323) = 675 * t4 + 196 := by
            rw [show 1125 * t4 + 323 = 5 * (225 * t4 + 64) + 3 by ring, T3]; try ring
          have e2 : T (675 * t4 + 196) = 1215 * t4 + 359 := by
            rw [show 675 * t4 + 196 = 5 * (135 * t4 + 39) + 1 by ring, T1]; try ring
          have e3 : T (1215 * t4 + 359) = 243 * t4 + 80 := by
            rw [show 1215 * t4 + 359 = 5 * (243 * t4 + 71) + 4 by ring, T4]; try ring
          refine ⟨4, ?_⟩
          rw [Function.iterate_succ_apply, e0, Function.iterate_succ_apply, e1, Function.iterate_succ_apply, e2, Function.iterate_succ_apply, e3, Function.iterate_zero_apply]
          omega
        · rw [show 125 * (5 * t4 + 2) + 51 = 625 * t4 + 301 by ring] at hn hbad ⊢
          exfalso; apply hbad
          rw [show (625 * t4 + 301) % 625 = 301 by omega]; decide
        · rw [show 125 * (5 * t4 + 3) + 51 = 625 * t4 + 426 by ring] at hn hbad ⊢
          have e0 : T (625 * t4 + 426) = 1125 * t4 + 773 := by
            rw [show 625 * t4 + 426 = 5 * (125 * t4 + 85) + 1 by ring, T1]; try ring
          have e1 : T (1125 * t4 + 773) = 675 * t4 + 466 := by
            rw [show 1125 * t4 + 773 = 5 * (225 * t4 + 154) + 3 by ring, T3]; try ring
          have e2 : T (675 * t4 + 466) = 1215 * t4 + 845 := by
            rw [show 675 * t4 + 466 = 5 * (135 * t4 + 93) + 1 by ring, T1]; try ring
          have e3 : T (1215 * t4 + 845) = 243 * t4 + 169 := by
            rw [show 1215 * t4 + 845 = 5 * (243 * t4 + 169) + 0 by ring, T0]; try ring
          refine ⟨4, ?_⟩
          rw [Function.iterate_succ_apply, e0, Function.iterate_succ_apply, e1, Function.iterate_succ_apply, e2, Function.iterate_succ_apply, e3, Function.iterate_zero_apply]
          omega
        · rw [show 125 * (5 * t4 + 4) + 51 = 625 * t4 + 551 by ring] at hn hbad ⊢
          exfalso; apply hbad
          rw [show (625 * t4 + 551) % 625 = 551 by omega]; decide
      · rw [show 25 * (5 * t3 + 3) + 1 = 125 * t3 + 76 by ring] at hn hbad ⊢
        have e0 : T (125 * t3 + 76) = 225 * t3 + 143 := by
          rw [show 125 * t3 + 76 = 5 * (25 * t3 + 15) + 1 by ring, T1]; try ring
        have e1 : T (225 * t3 + 143) = 135 * t3 + 88 := by
          rw [show 225 * t3 + 143 = 5 * (45 * t3 + 28) + 3 by ring, T3]; try ring
        have e2 : T (135 * t3 + 88) = 81 * t3 + 55 := by
          rw [show 135 * t3 + 88 = 5 * (27 * t3 + 17) + 3 by ring, T3]; try ring
        refine ⟨3, ?_⟩
        rw [Function.iterate_succ_apply, e0, Function.iterate_succ_apply, e1, Function.iterate_succ_apply, e2, Function.iterate_zero_apply]
        omega
      · rw [show 25 * (5 * t3 + 4) + 1 = 125 * t3 + 101 by ring] at hn hbad ⊢
        have e0 : T (125 * t3 + 101) = 225 * t3 + 188 := by
          rw [show 125 * t3 + 101 = 5 * (25 * t3 + 20) + 1 by ring, T1]; try ring
        have e1 : T (225 * t3 + 188) = 135 * t3 + 115 := by
          rw [show 225 * t3 + 188 = 5 * (45 * t3 + 37) + 3 by ring, T3]; try ring
        have e2 : T (135 * t3 + 115) = 27 * t3 + 23 := by
          rw [show 135 * t3 + 115 = 5 * (27 * t3 + 23) + 0 by ring, T0]; try ring
        refine ⟨3, ?_⟩
        rw [Function.iterate_succ_apply, e0, Function.iterate_succ_apply, e1, Function.iterate_succ_apply, e2, Function.iterate_zero_apply]
        omega
    · rw [show 5 * (5 * t2 + 1) + 1 = 25 * t2 + 6 by ring] at hn hbad ⊢
      obtain ⟨t3, v, hv, rfl⟩ : ∃ u v, v < 5 ∧ t2 = 5 * u + v :=
        ⟨t2 / 5, t2 % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t2 5).symm⟩
      interval_cases v
      · rw [show 25 * (5 * t3 + 0) + 6 = 125 * t3 + 6 by ring] at hn hbad ⊢
        obtain ⟨t4, v, hv, rfl⟩ : ∃ u v, v < 5 ∧ t3 = 5 * u + v :=
          ⟨t3 / 5, t3 % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t3 5).symm⟩
        interval_cases v
        · rw [show 125 * (5 * t4 + 0) + 6 = 625 * t4 + 6 by ring] at hn hbad ⊢
          have e0 : T (625 * t4 + 6) = 1125 * t4 + 17 := by
            rw [show 625 * t4 + 6 = 5 * (125 * t4 + 1) + 1 by ring, T1]; try ring
          have e1 : T (1125 * t4 + 17) = 675 * t4 + 16 := by
            rw [show 1125 * t4 + 17 = 5 * (225 * t4 + 3) + 2 by ring, T2]; try ring
          have e2 : T (675 * t4 + 16) = 1215 * t4 + 35 := by
            rw [show 675 * t4 + 16 = 5 * (135 * t4 + 3) + 1 by ring, T1]; try ring
          have e3 : T (1215 * t4 + 35) = 243 * t4 + 7 := by
            rw [show 1215 * t4 + 35 = 5 * (243 * t4 + 7) + 0 by ring, T0]; try ring
          refine ⟨4, ?_⟩
          rw [Function.iterate_succ_apply, e0, Function.iterate_succ_apply, e1, Function.iterate_succ_apply, e2, Function.iterate_succ_apply, e3, Function.iterate_zero_apply]
          omega
        · rw [show 125 * (5 * t4 + 1) + 6 = 625 * t4 + 131 by ring] at hn hbad ⊢
          exfalso; apply hbad
          rw [show (625 * t4 + 131) % 625 = 131 by omega]; decide
        · rw [show 125 * (5 * t4 + 2) + 6 = 625 * t4 + 256 by ring] at hn hbad ⊢
          exfalso; apply hbad
          rw [show (625 * t4 + 256) % 625 = 256 by omega]; decide
        · rw [show 125 * (5 * t4 + 3) + 6 = 625 * t4 + 381 by ring] at hn hbad ⊢
          have e0 : T (625 * t4 + 381) = 1125 * t4 + 692 := by
            rw [show 625 * t4 + 381 = 5 * (125 * t4 + 76) + 1 by ring, T1]; try ring
          have e1 : T (1125 * t4 + 692) = 675 * t4 + 421 := by
            rw [show 1125 * t4 + 692 = 5 * (225 * t4 + 138) + 2 by ring, T2]; try ring
          have e2 : T (675 * t4 + 421) = 1215 * t4 + 764 := by
            rw [show 675 * t4 + 421 = 5 * (135 * t4 + 84) + 1 by ring, T1]; try ring
          have e3 : T (1215 * t4 + 764) = 243 * t4 + 161 := by
            rw [show 1215 * t4 + 764 = 5 * (243 * t4 + 152) + 4 by ring, T4]; try ring
          refine ⟨4, ?_⟩
          rw [Function.iterate_succ_apply, e0, Function.iterate_succ_apply, e1, Function.iterate_succ_apply, e2, Function.iterate_succ_apply, e3, Function.iterate_zero_apply]
          omega
        · rw [show 125 * (5 * t4 + 4) + 6 = 625 * t4 + 506 by ring] at hn hbad ⊢
          exfalso; apply hbad
          rw [show (625 * t4 + 506) % 625 = 506 by omega]; decide
      · rw [show 25 * (5 * t3 + 1) + 6 = 125 * t3 + 31 by ring] at hn hbad ⊢
        have e0 : T (125 * t3 + 31) = 225 * t3 + 62 := by
          rw [show 125 * t3 + 31 = 5 * (25 * t3 + 6) + 1 by ring, T1]; try ring
        have e1 : T (225 * t3 + 62) = 135 * t3 + 43 := by
          rw [show 225 * t3 + 62 = 5 * (45 * t3 + 12) + 2 by ring, T2]; try ring
        have e2 : T (135 * t3 + 43) = 81 * t3 + 28 := by
          rw [show 135 * t3 + 43 = 5 * (27 * t3 + 8) + 3 by ring, T3]; try ring
        refine ⟨3, ?_⟩
        rw [Function.iterate_succ_apply, e0, Function.iterate_succ_apply, e1, Function.iterate_succ_apply, e2, Function.iterate_zero_apply]
        omega
      · rw [show 25 * (5 * t3 + 2) + 6 = 125 * t3 + 56 by ring] at hn hbad ⊢
        have e0 : T (125 * t3 + 56) = 225 * t3 + 107 := by
          rw [show 125 * t3 + 56 = 5 * (25 * t3 + 11) + 1 by ring, T1]; try ring
        have e1 : T (225 * t3 + 107) = 135 * t3 + 70 := by
          rw [show 225 * t3 + 107 = 5 * (45 * t3 + 21) + 2 by ring, T2]; try ring
        have e2 : T (135 * t3 + 70) = 27 * t3 + 14 := by
          rw [show 135 * t3 + 70 = 5 * (27 * t3 + 14) + 0 by ring, T0]; try ring
        refine ⟨3, ?_⟩
        rw [Function.iterate_succ_apply, e0, Function.iterate_succ_apply, e1, Function.iterate_succ_apply, e2, Function.iterate_zero_apply]
        omega
      · rw [show 25 * (5 * t3 + 3) + 6 = 125 * t3 + 81 by ring] at hn hbad ⊢
        have e0 : T (125 * t3 + 81) = 225 * t3 + 152 := by
          rw [show 125 * t3 + 81 = 5 * (25 * t3 + 16) + 1 by ring, T1]; try ring
        have e1 : T (225 * t3 + 152) = 135 * t3 + 97 := by
          rw [show 225 * t3 + 152 = 5 * (45 * t3 + 30) + 2 by ring, T2]; try ring
        have e2 : T (135 * t3 + 97) = 81 * t3 + 64 := by
          rw [show 135 * t3 + 97 = 5 * (27 * t3 + 19) + 2 by ring, T2]; try ring
        refine ⟨3, ?_⟩
        rw [Function.iterate_succ_apply, e0, Function.iterate_succ_apply, e1, Function.iterate_succ_apply, e2, Function.iterate_zero_apply]
        omega
      · rw [show 25 * (5 * t3 + 4) + 6 = 125 * t3 + 106 by ring] at hn hbad ⊢
        have e0 : T (125 * t3 + 106) = 225 * t3 + 197 := by
          rw [show 125 * t3 + 106 = 5 * (25 * t3 + 21) + 1 by ring, T1]; try ring
        have e1 : T (225 * t3 + 197) = 135 * t3 + 124 := by
          rw [show 225 * t3 + 197 = 5 * (45 * t3 + 39) + 2 by ring, T2]; try ring
        have e2 : T (135 * t3 + 124) = 27 * t3 + 33 := by
          rw [show 135 * t3 + 124 = 5 * (27 * t3 + 24) + 4 by ring, T4]; try ring
        refine ⟨3, ?_⟩
        rw [Function.iterate_succ_apply, e0, Function.iterate_succ_apply, e1, Function.iterate_succ_apply, e2, Function.iterate_zero_apply]
        omega
    · rw [show 5 * (5 * t2 + 2) + 1 = 25 * t2 + 11 by ring] at hn hbad ⊢
      obtain ⟨t3, v, hv, rfl⟩ : ∃ u v, v < 5 ∧ t2 = 5 * u + v :=
        ⟨t2 / 5, t2 % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t2 5).symm⟩
      interval_cases v
      · rw [show 25 * (5 * t3 + 0) + 11 = 125 * t3 + 11 by ring] at hn hbad ⊢
        obtain ⟨t4, v, hv, rfl⟩ : ∃ u v, v < 5 ∧ t3 = 5 * u + v :=
          ⟨t3 / 5, t3 % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t3 5).symm⟩
        interval_cases v
        · rw [show 125 * (5 * t4 + 0) + 11 = 625 * t4 + 11 by ring] at hn hbad ⊢
          have e0 : T (625 * t4 + 11) = 1125 * t4 + 26 := by
            rw [show 625 * t4 + 11 = 5 * (125 * t4 + 2) + 1 by ring, T1]; try ring
          have e1 : T (1125 * t4 + 26) = 2025 * t4 + 53 := by
            rw [show 1125 * t4 + 26 = 5 * (225 * t4 + 5) + 1 by ring, T1]; try ring
          have e2 : T (2025 * t4 + 53) = 1215 * t4 + 34 := by
            rw [show 2025 * t4 + 53 = 5 * (405 * t4 + 10) + 3 by ring, T3]; try ring
          have e3 : T (1215 * t4 + 34) = 243 * t4 + 15 := by
            rw [show 1215 * t4 + 34 = 5 * (243 * t4 + 6) + 4 by ring, T4]; try ring
          refine ⟨4, ?_⟩
          rw [Function.iterate_succ_apply, e0, Function.iterate_succ_apply, e1, Function.iterate_succ_apply, e2, Function.iterate_succ_apply, e3, Function.iterate_zero_apply]
          omega
        · rw [show 125 * (5 * t4 + 1) + 11 = 625 * t4 + 136 by ring] at hn hbad ⊢
          exfalso; apply hbad
          rw [show (625 * t4 + 136) % 625 = 136 by omega]; decide
        · rw [show 125 * (5 * t4 + 2) + 11 = 625 * t4 + 261 by ring] at hn hbad ⊢
          have e0 : T (625 * t4 + 261) = 1125 * t4 + 476 := by
            rw [show 625 * t4 + 261 = 5 * (125 * t4 + 52) + 1 by ring, T1]; try ring
          have e1 : T (1125 * t4 + 476) = 2025 * t4 + 863 := by
            rw [show 1125 * t4 + 476 = 5 * (225 * t4 + 95) + 1 by ring, T1]; try ring
          have e2 : T (2025 * t4 + 863) = 1215 * t4 + 520 := by
            rw [show 2025 * t4 + 863 = 5 * (405 * t4 + 172) + 3 by ring, T3]; try ring
          have e3 : T (1215 * t4 + 520) = 243 * t4 + 104 := by
            rw [show 1215 * t4 + 520 = 5 * (243 * t4 + 104) + 0 by ring, T0]; try ring
          refine ⟨4, ?_⟩
          rw [Function.iterate_succ_apply, e0, Function.iterate_succ_apply, e1, Function.iterate_succ_apply, e2, Function.iterate_succ_apply, e3, Function.iterate_zero_apply]
          omega
        · rw [show 125 * (5 * t4 + 3) + 11 = 625 * t4 + 386 by ring] at hn hbad ⊢
          exfalso; apply hbad
          rw [show (625 * t4 + 386) % 625 = 386 by omega]; decide
        · rw [show 125 * (5 * t4 + 4) + 11 = 625 * t4 + 511 by ring] at hn hbad ⊢
          exfalso; apply hbad
          rw [show (625 * t4 + 511) % 625 = 511 by omega]; decide
      · rw [show 25 * (5 * t3 + 1) + 11 = 125 * t3 + 36 by ring] at hn hbad ⊢
        have e0 : T (125 * t3 + 36) = 225 * t3 + 71 := by
          rw [show 125 * t3 + 36 = 5 * (25 * t3 + 7) + 1 by ring, T1]; try ring
        have e1 : T (225 * t3 + 71) = 405 * t3 + 134 := by
          rw [show 225 * t3 + 71 = 5 * (45 * t3 + 14) + 1 by ring, T1]; try ring
        have e2 : T (405 * t3 + 134) = 81 * t3 + 35 := by
          rw [show 405 * t3 + 134 = 5 * (81 * t3 + 26) + 4 by ring, T4]; try ring
        refine ⟨3, ?_⟩
        rw [Function.iterate_succ_apply, e0, Function.iterate_succ_apply, e1, Function.iterate_succ_apply, e2, Function.iterate_zero_apply]
        omega
      · rw [show 25 * (5 * t3 + 2) + 11 = 125 * t3 + 61 by ring] at hn hbad ⊢
        have e0 : T (125 * t3 + 61) = 225 * t3 + 116 := by
          rw [show 125 * t3 + 61 = 5 * (25 * t3 + 12) + 1 by ring, T1]; try ring
        have e1 : T (225 * t3 + 116) = 405 * t3 + 215 := by
          rw [show 225 * t3 + 116 = 5 * (45 * t3 + 23) + 1 by ring, T1]; try ring
        have e2 : T (405 * t3 + 215) = 81 * t3 + 43 := by
          rw [show 405 * t3 + 215 = 5 * (81 * t3 + 43) + 0 by ring, T0]; try ring
        refine ⟨3, ?_⟩
        rw [Function.iterate_succ_apply, e0, Function.iterate_succ_apply, e1, Function.iterate_succ_apply, e2, Function.iterate_zero_apply]
        omega
      · rw [show 25 * (5 * t3 + 3) + 11 = 125 * t3 + 86 by ring] at hn hbad ⊢
        obtain ⟨t4, v, hv, rfl⟩ : ∃ u v, v < 5 ∧ t3 = 5 * u + v :=
          ⟨t3 / 5, t3 % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t3 5).symm⟩
        interval_cases v
        · rw [show 125 * (5 * t4 + 0) + 86 = 625 * t4 + 86 by ring] at hn hbad ⊢
          exfalso; apply hbad
          rw [show (625 * t4 + 86) % 625 = 86 by omega]; decide
        · rw [show 125 * (5 * t4 + 1) + 86 = 625 * t4 + 211 by ring] at hn hbad ⊢
          exfalso; apply hbad
          rw [show (625 * t4 + 211) % 625 = 211 by omega]; decide
        · rw [show 125 * (5 * t4 + 2) + 86 = 625 * t4 + 336 by ring] at hn hbad ⊢
          exfalso; apply hbad
          rw [show (625 * t4 + 336) % 625 = 336 by omega]; decide
        · rw [show 125 * (5 * t4 + 3) + 86 = 625 * t4 + 461 by ring] at hn hbad ⊢
          exfalso; apply hbad
          rw [show (625 * t4 + 461) % 625 = 461 by omega]; decide
        · rw [show 125 * (5 * t4 + 4) + 86 = 625 * t4 + 586 by ring] at hn hbad ⊢
          exfalso; apply hbad
          rw [show (625 * t4 + 586) % 625 = 586 by omega]; decide
      · rw [show 25 * (5 * t3 + 4) + 11 = 125 * t3 + 111 by ring] at hn hbad ⊢
        obtain ⟨t4, v, hv, rfl⟩ : ∃ u v, v < 5 ∧ t3 = 5 * u + v :=
          ⟨t3 / 5, t3 % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t3 5).symm⟩
        interval_cases v
        · rw [show 125 * (5 * t4 + 0) + 111 = 625 * t4 + 111 by ring] at hn hbad ⊢
          exfalso; apply hbad
          rw [show (625 * t4 + 111) % 625 = 111 by omega]; decide
        · rw [show 125 * (5 * t4 + 1) + 111 = 625 * t4 + 236 by ring] at hn hbad ⊢
          have e0 : T (625 * t4 + 236) = 1125 * t4 + 431 := by
            rw [show 625 * t4 + 236 = 5 * (125 * t4 + 47) + 1 by ring, T1]; try ring
          have e1 : T (1125 * t4 + 431) = 2025 * t4 + 782 := by
            rw [show 1125 * t4 + 431 = 5 * (225 * t4 + 86) + 1 by ring, T1]; try ring
          have e2 : T (2025 * t4 + 782) = 1215 * t4 + 475 := by
            rw [show 2025 * t4 + 782 = 5 * (405 * t4 + 156) + 2 by ring, T2]; try ring
          have e3 : T (1215 * t4 + 475) = 243 * t4 + 95 := by
            rw [show 1215 * t4 + 475 = 5 * (243 * t4 + 95) + 0 by ring, T0]; try ring
          refine ⟨4, ?_⟩
          rw [Function.iterate_succ_apply, e0, Function.iterate_succ_apply, e1, Function.iterate_succ_apply, e2, Function.iterate_succ_apply, e3, Function.iterate_zero_apply]
          omega
        · rw [show 125 * (5 * t4 + 2) + 111 = 625 * t4 + 361 by ring] at hn hbad ⊢
          exfalso; apply hbad
          rw [show (625 * t4 + 361) % 625 = 361 by omega]; decide
        · rw [show 125 * (5 * t4 + 3) + 111 = 625 * t4 + 486 by ring] at hn hbad ⊢
          exfalso; apply hbad
          rw [show (625 * t4 + 486) % 625 = 486 by omega]; decide
        · rw [show 125 * (5 * t4 + 4) + 111 = 625 * t4 + 611 by ring] at hn hbad ⊢
          have e0 : T (625 * t4 + 611) = 1125 * t4 + 1106 := by
            rw [show 625 * t4 + 611 = 5 * (125 * t4 + 122) + 1 by ring, T1]; try ring
          have e1 : T (1125 * t4 + 1106) = 2025 * t4 + 1997 := by
            rw [show 1125 * t4 + 1106 = 5 * (225 * t4 + 221) + 1 by ring, T1]; try ring
          have e2 : T (2025 * t4 + 1997) = 1215 * t4 + 1204 := by
            rw [show 2025 * t4 + 1997 = 5 * (405 * t4 + 399) + 2 by ring, T2]; try ring
          have e3 : T (1215 * t4 + 1204) = 243 * t4 + 249 := by
            rw [show 1215 * t4 + 1204 = 5 * (243 * t4 + 240) + 4 by ring, T4]; try ring
          refine ⟨4, ?_⟩
          rw [Function.iterate_succ_apply, e0, Function.iterate_succ_apply, e1, Function.iterate_succ_apply, e2, Function.iterate_succ_apply, e3, Function.iterate_zero_apply]
          omega
    · rw [show 5 * (5 * t2 + 3) + 1 = 25 * t2 + 16 by ring] at hn hbad ⊢
      have e0 : T (25 * t2 + 16) = 45 * t2 + 35 := by
        rw [show 25 * t2 + 16 = 5 * (5 * t2 + 3) + 1 by ring, T1]; try ring
      have e1 : T (45 * t2 + 35) = 9 * t2 + 7 := by
        rw [show 45 * t2 + 35 = 5 * (9 * t2 + 7) + 0 by ring, T0]; try ring
      refine ⟨2, ?_⟩
      rw [Function.iterate_succ_apply, e0, Function.iterate_succ_apply, e1, Function.iterate_zero_apply]
      omega
    · rw [show 5 * (5 * t2 + 4) + 1 = 25 * t2 + 21 by ring] at hn hbad ⊢
      have e0 : T (25 * t2 + 21) = 45 * t2 + 44 := by
        rw [show 25 * t2 + 21 = 5 * (5 * t2 + 4) + 1 by ring, T1]; try ring
      have e1 : T (45 * t2 + 44) = 9 * t2 + 17 := by
        rw [show 45 * t2 + 44 = 5 * (9 * t2 + 8) + 4 by ring, T4]; try ring
      refine ⟨2, ?_⟩
      rw [Function.iterate_succ_apply, e0, Function.iterate_succ_apply, e1, Function.iterate_zero_apply]
      omega
  · have e0 : T (5 * t1 + 2) = 3 * t1 + 7 := by
      rw [show 5 * t1 + 2 = 5 * (1 * t1 + 0) + 2 by ring, T2]; try ring
    refine ⟨1, ?_⟩
    rw [Function.iterate_succ_apply, e0, Function.iterate_zero_apply]
    omega
  · have e0 : T (5 * t1 + 3) = 3 * t1 + 4 := by
      rw [show 5 * t1 + 3 = 5 * (1 * t1 + 0) + 3 by ring, T3]; try ring
    refine ⟨1, ?_⟩
    rw [Function.iterate_succ_apply, e0, Function.iterate_zero_apply]
    omega
  · have e0 : T (5 * t1 + 4) = 1 * t1 + 9 := by
      rw [show 5 * t1 + 4 = 5 * (1 * t1 + 0) + 4 by ring, T4]; try ring
    refine ⟨1, ?_⟩
    rw [Function.iterate_succ_apply, e0, Function.iterate_zero_apply]
    omega

theorem main : H1 → H2 → H3 →
    type_of% @OMA.S_sierpinski_pentagon_cycle_entry_conjecture.main := by
  intro h1 h2 h3 n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.lt_or_ge 40 n with hbig | hsmall
    · have hd : ∃ k : ℕ, T^[k] n < n := by
        by_cases c1 : n % 625 ∈ ({51, 301, 551} : Finset ℕ)
        · exact h1 n c1 hbig
        by_cases c6 : n % 625 ∈ ({131, 256, 506} : Finset ℕ)
        · exact h2 n c6 hbig
        by_cases c11 : n % 625 ∈ ({86, 111, 136, 211, 336, 361, 386, 461, 486, 511, 586} : Finset ℕ)
        · exact h3 n c11 hbig
        apply descent n hbig
        intro h
        simp only [Finset.mem_insert, Finset.mem_singleton] at h c1 c6 c11
        omega
      obtain ⟨k, hk⟩ := hd
      obtain ⟨j, hj⟩ := ih (T^[k] n) hk (iter_pos k n hn)
      exact ⟨j + k, by rw [Function.iterate_add_apply, hj]⟩
    · exact small n hn hsmall

end OMA.R_sierpinski_pentagon_cycle_entry_conjecture_R1
