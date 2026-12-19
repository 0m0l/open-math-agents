import OMAStatements.S_oeis_a372283
import Mathlib

namespace OMA.AuxA372283

open OMA.S_oeis_a372283

theorem oddPart_succ_even (f n : ℕ) (h : n % 2 = 0) : oddPart (f + 1) n = oddPart f (n / 2) := by
  show (if n % 2 = 0 then oddPart f (n / 2) else n) = _
  rw [if_pos h]

theorem oddPart_succ_odd (f n : ℕ) (h : ¬ n % 2 = 0) : oddPart (f + 1) n = n := by
  show (if n % 2 = 0 then oddPart f (n / 2) else n) = _
  rw [if_neg h]

theorem C_even (n : ℕ) (h : n % 2 = 0) : C n = n / 2 := by
  unfold OMA.S_oeis_a372283.C
  rw [if_pos h]

theorem C_odd (n : ℕ) (h : ¬ n % 2 = 0) : C n = 3 * n + 1 := by
  unfold OMA.S_oeis_a372283.C
  rw [if_neg h]

theorem reach_oddPart (f : ℕ) : ∀ n : ℕ, ∃ a, C^[a] n = oddPart f n := by
  induction f with
  | zero =>
    intro n
    exact ⟨0, rfl⟩
  | succ f ih =>
    intro n
    by_cases h : n % 2 = 0
    · obtain ⟨a, ha⟩ := ih (n / 2)
      refine ⟨a + 1, ?_⟩
      rw [Function.iterate_succ_apply, C_even n h, ha, oddPart_succ_even f n h]
    · refine ⟨0, ?_⟩
      rw [oddPart_succ_odd f n h]
      rfl

theorem oddPart_odd (f : ℕ) : ∀ n : ℕ, 0 < n → n < 2 ^ f → oddPart f n % 2 = 1 := by
  induction f with
  | zero =>
    intro n hn hlt
    rw [pow_zero] at hlt
    omega
  | succ f ih =>
    intro n hn hlt
    by_cases h : n % 2 = 0
    · rw [oddPart_succ_even f n h]
      apply ih
      · omega
      · rw [pow_succ] at hlt
        omega
    · rw [oddPart_succ_odd f n h]
      omega

theorem R_odd (n : ℕ) : R n % 2 = 1 := by
  unfold OMA.S_oeis_a372283.R
  exact oddPart_odd _ _ (by omega) (by first | exact Nat.lt_two_pow_self | exact Nat.lt_two_pow_self _)

theorem reach_R (n : ℕ) (hn : n % 2 = 1) : ∃ b, C^[b] n = R n := by
  obtain ⟨a, ha⟩ := reach_oddPart (3 * n + 1) (3 * n + 1)
  refine ⟨a + 1, ?_⟩
  rw [Function.iterate_succ_apply, C_odd n (by omega), ha]
  rfl

theorem reach_iter (i : ℕ) : ∀ n : ℕ, n % 2 = 1 → ∃ b, C^[b] n = R^[i] n := by
  induction i with
  | zero =>
    intro n hn
    exact ⟨0, rfl⟩
  | succ i ih =>
    intro n hn
    obtain ⟨b, hb⟩ := reach_R n hn
    obtain ⟨b', hb'⟩ := ih (R n) (R_odd n)
    refine ⟨b' + b, ?_⟩
    rw [Function.iterate_add_apply, hb, hb', Function.iterate_succ_apply]

theorem to_odd : ∀ m : ℕ, 0 < m → ∃ a, (C^[a] m) % 2 = 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    by_cases h : m % 2 = 0
    · obtain ⟨a, ha⟩ := ih (m / 2) (by omega) (by omega)
      refine ⟨a + 1, ?_⟩
      rw [Function.iterate_succ_apply, C_even m h]
      exact ha
    · refine ⟨0, ?_⟩
      show m % 2 = 1
      omega

theorem descend (f : ℕ) :
    ∀ n j : ℕ, C^[j] n = 1 → ∃ j', j' ≤ j ∧ C^[j'] (oddPart f n) = 1 := by
  induction f with
  | zero =>
    intro n j h
    exact ⟨j, le_refl _, h⟩
  | succ f ih =>
    intro n j h
    by_cases he : n % 2 = 0
    · rw [oddPart_succ_even f n he]
      cases j with
      | zero =>
        exfalso
        have h1 : n = 1 := h
        omega
      | succ j =>
        rw [Function.iterate_succ_apply, C_even n he] at h
        obtain ⟨j', hj', h'⟩ := ih (n / 2) j h
        exact ⟨j', by omega, h'⟩
    · rw [oddPart_succ_odd f n he]
      exact ⟨j, le_refl _, h⟩

theorem collatz_to_R : ∀ j m : ℕ, m % 2 = 1 → C^[j] m = 1 → ∃ i, R^[i] m = 1 := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro m hm h
    by_cases h1 : m = 1
    · exact ⟨0, h1⟩
    · cases j with
      | zero =>
        exfalso
        have h2 : m = 1 := h
        exact h1 h2
      | succ j =>
        rw [Function.iterate_succ_apply, C_odd m (by omega)] at h
        obtain ⟨j', hj', h'⟩ := descend (3 * m + 1) (3 * m + 1) j h
        obtain ⟨i, hi⟩ := ih j' (by omega) (R m) (R_odd m) h'
        refine ⟨i + 1, ?_⟩
        rw [Function.iterate_succ_apply]
        exact hi

end OMA.AuxA372283

theorem OMA.solution : type_of% @OMA.S_oeis_a372283.main := by
  constructor
  · intro h k hk
    obtain ⟨j, hj⟩ := h (2 * k - 1) (by omega)
    obtain ⟨i, hi⟩ := OMA.AuxA372283.collatz_to_R j (2 * k - 1) (by omega) hj
    refine ⟨i + 1, by omega, ?_⟩
    show OMA.S_oeis_a372283.R^[i + 1 - 1] (2 * k - 1) = 1
    rw [Nat.add_sub_cancel]
    exact hi
  · intro h m hm
    obtain ⟨a, ha⟩ := OMA.AuxA372283.to_odd m hm
    obtain ⟨m', hm'⟩ : ∃ m', m' = OMA.S_oeis_a372283.C^[a] m := ⟨_, rfl⟩
    rw [← hm'] at ha
    obtain ⟨n, hn0, hn⟩ := h ((m' + 1) / 2) (by omega)
    have hn' : OMA.S_oeis_a372283.R^[n - 1] (2 * ((m' + 1) / 2) - 1) = 1 := hn
    have he : 2 * ((m' + 1) / 2) - 1 = m' := by omega
    rw [he] at hn'
    obtain ⟨b, hb⟩ := OMA.AuxA372283.reach_iter (n - 1) m' ha
    refine ⟨b + a, ?_⟩
    rw [Function.iterate_add_apply, ← hm', hb, hn']
