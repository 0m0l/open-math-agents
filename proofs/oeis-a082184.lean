import OMAStatements.S_oeis_a082184
import Mathlib

/-!
Disproof at `i = 2143`. `b 2143 = 34321` exceeds `b j` for every `2 ≤ j < 2143`, so 2143 is a
partial maximum, but `T 2143 = 34255 + ... + 34321` (67 terms), so 2143 is not in A068194.
For each `j < 2143` a pair `(k, m)` with `T j + T k = T m`, `0 < k`, `m < 34321` is found by a
search over the difference `r = m - k = 1, 2, ...` inside one kernel computation, with no stored table.
-/

open OMA.S_oeis_a082184

namespace A082184

theorem tt (n : ℕ) : 2 * T n = n * (n + 1) :=
  Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd

theorem sm : StrictMono T :=
  strictMono_nat_of_lt_succ fun n => by have := tt n; have := tt (n + 1); nlinarith

abbrev P (j : ℕ) : Prop := ∃ k m, 0 < k ∧ m < 34321 ∧ T j + T k = T m

/-- Tries the difference `r = m - k`: then `k = (j (j + 1) / r - r - 1) / 2`. -/
def ok (j r : ℕ) : Bool :=
  match (j * (j + 1) / r - r - 1) / 2 with
  | 0 => false
  | k + 1 => k + 1 + r < 34321 && T j + T (k + 1) == T (k + 1 + r)

def g (j : ℕ) : ℕ → Bool
  | 0 => false
  | r + 1 => ok j (j - r) || g j r

def all : ℕ → Bool
  | 0 => true
  | j + 1 => (j < 2 || g j j) && all j

theorem g_s (j : ℕ) : ∀ r, g j r = true → P j
  | r + 1, h => by
    rw [g, Bool.or_eq_true] at h
    rcases h with h | h
    · unfold ok at h
      split at h
      · cases h
      · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
        exact ⟨_, _, Nat.succ_pos _, h.1, h.2⟩
    · exact g_s j r h

theorem all_s : ∀ n, all n = true → ∀ j, 2 ≤ j → j < n → P j
  | n + 1, h, j, h2, hj => by
    rw [all, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h' | rfl
    · exact all_s n h.2 j h2 h'
    · exact g_s _ _ (h.1.resolve_left (by omega))

theorem sp {n k m : ℕ} (hk : 0 < k) (he : T n + T k = T m) :
    0 < c n ∧ c n ≤ k ∧ T n + T (c n) = T (b n) := by
  obtain ⟨h0, m', hm'⟩ : c n ∈ {k : ℕ | 0 < k ∧ ∃ m, T n + T k = T m} :=
    Nat.sInf_mem ⟨k, hk, m, he⟩
  exact ⟨h0, Nat.sInf_le ⟨hk, m, he⟩,
    Nat.sInf_mem (s := {m | T n + T (c n) = T m}) ⟨m', hm'⟩⟩

theorem lo (k m : ℕ) (hk : 0 < k) (h : T 2143 + T k = T m) : 34321 ≤ m := by
  have t : T 2143 = 2297296 := by decide
  obtain ⟨r, rfl⟩ : ∃ r, m = k + r := ⟨m - k, by have := sm.lt_iff_lt.1 (show T k < T m by omega); omega⟩
  have hr : r * (2 * k + r + 1) = 4594592 := by
    have := tt k; have := tt (k + r); nlinarith
  have hr1 : r < 2143 := by
    by_contra hc
    have := Nat.mul_le_mul (not_lt.1 hc) (le_refl (2 * k + r + 1))
    omega
  have d := (by decide +kernel : ∀ r < 2143, 4594592 % r = 0 →
    (4594592 / r + r) % 2 = 1 → 68643 ≤ 4594592 / r + r) r hr1 (Nat.mod_eq_zero_of_dvd ⟨_, hr.symm⟩)
  rw [Nat.div_eq_of_eq_mul_right (by rcases r with _ | r <;> simp_all) hr.symm] at d
  omega

theorem a1 : all 2143 = true := by decide +kernel

theorem a2 : ∑ i ∈ Finset.range 67, (34255 + i) = T 2143 := by decide +kernel

end A082184

open A082184 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a082184.main) := fun h => by
  have e := (h.1 2143 ⟨by norm_num, fun j h2 hj => ?_⟩).1.2 34255 67 (by norm_num)
    (by norm_num) a2
  · omega
  obtain ⟨k, m, hk, hm, he⟩ := all_s 2143 a1 j h2 hj
  obtain ⟨_, h1, h3⟩ := sp hk he
  obtain ⟨h4, _, h5⟩ := sp (n := 2143) (k := 34254) (m := 34321) (by norm_num) (by decide)
  have := lo _ _ h4 h5
  have := sm.le_iff_le.1 (show T (b j) ≤ T m by have := sm.monotone h1; omega)
  omega
