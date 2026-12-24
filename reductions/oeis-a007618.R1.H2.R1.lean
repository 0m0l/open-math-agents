import OMAReductions.R_oeis_a007618_R1

/-!
# Unconditional reduction of both inputs to `2 (mod 3)` and parity split for `oeis-a007618.R1.H2`

Strengthens `OMA.R_oeis_a007618_R1.H2`:
1. **Unconditional elimination of `a % 3 = 1` and `b % 3 = 1`**:
   Proves `(Nat.digits 10 n).sum % 3 = n % 3`, stepping any input congruent to `1 (mod 3)` once via `n ↦ f n` into `2 (mod 3)` within the extra `9 * e ≤ e ^ (d + 1) - e ^ d` margin.
2. **Parity split (`a % 3 = 2`, `b % 3 = 2`)**:
   Reduces `oeis-a007618.R1.H2` strictly to `a % 3 = 2 ∧ b % 3 = 2`, split cleanly into same-parity pairs (`Even a ↔ Even b`, `H1`) vs opposite-parity pairs (`Even a`, `Odd b` via `a ↔ b` symmetry, `H2`).
-/

namespace OMA.R_oeis_a007618_R1_H2_R1

private lemma sum_digits_mod_three :
    ∀ n : ℕ, (Nat.digits 10 n).sum % 3 = n % 3 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hlt : n < 10
    · interval_cases n <;> decide
    · rw [Nat.digits_def' (by decide : 1 < 10) (by omega : 0 < n), List.sum_cons]
      have hsub : (Nat.digits 10 (n / 10)).sum % 3 = (n / 10) % 3 := ih (n / 10) (by omega)
      omega

private lemma digits_length_le_of_lt_ten_pow :
    ∀ e b : ℕ, b < 10 ^ e → (Nat.digits 10 b).length ≤ e := by
  intro e
  induction e with
  | zero =>
    intro b hb
    have hb0 : b = 0 := by simpa using hb
    subst hb0
    simp
  | succ e ih =>
    intro b hb
    by_cases hb0 : b = 0
    · subst hb0
      simp
    · rw [Nat.digits_def' (by decide : 1 < 10) (Nat.pos_of_ne_zero hb0), List.length_cons]
      have hdiv : b / 10 < 10 ^ e := by
        rw [pow_succ'] at hb
        omega
      have := ih (b / 10) hdiv
      omega

private lemma list_sum_le_nine_mul_len :
    ∀ l : List ℕ, (∀ d ∈ l, d ≤ 9) → l.sum ≤ 9 * l.length := by
  intro l
  induction l with
  | nil =>
    intro _
    simp
  | cons a l ih =>
    intro hle
    rw [List.sum_cons, List.length_cons]
    have ha : a ≤ 9 := hle a List.mem_cons_self
    have hl : l.sum ≤ 9 * l.length := ih (fun d hd => hle d (List.mem_cons_of_mem a hd))
    omega

private lemma digits_sum_le_nine_mul_length (b : ℕ) :
    (Nat.digits 10 b).sum ≤ 9 * (Nat.digits 10 b).length :=
  list_sum_le_nine_mul_len (Nat.digits 10 b) fun d hd => by
    have hlt := Nat.digits_lt_base (by decide : 1 < 10) hd
    omega

private lemma digits_sum_le_nine_mul_exp {b e : ℕ} (hb : b < 10 ^ e) :
    (Nat.digits 10 b).sum ≤ 9 * e :=
  (digits_sum_le_nine_mul_length b).trans (Nat.mul_le_mul_left 9 (digits_length_le_of_lt_ten_pow e b hb))

private lemma pow_add_nine_le_pow_succ {e d : ℕ} (he : 10 ≤ e) (hd : 1 ≤ d) :
    e ^ d + 9 * e ≤ e ^ (d + 1) := by
  have hed : e ≤ e ^ d := Nat.le_self_pow (by omega) e
  have hmul : 10 * e ^ d ≤ e * e ^ d := Nat.mul_le_mul_right (e ^ d) he
  rw [pow_succ']
  omega

private lemma step_to_two (n e : ℕ) (hn : 0 < n) (hn3 : n % 3 ≠ 0) (hlt : n < 10 ^ e) :
    let f := fun x : ℕ => x + (Nat.digits 10 x).sum
    ∃ s n', 0 < n' ∧ n' % 3 = 2 ∧ n' ≤ n + 9 * e ∧ ∀ t, f^[t] n' = f^[t + s] n := by
  intro f
  have hmod : n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod with h1 | h2
  · have hds := digits_sum_le_nine_mul_exp hlt
    have hm := sum_digits_mod_three n
    refine ⟨1, f n, by dsimp [f]; omega, by dsimp [f]; omega, by dsimp [f]; omega, ?_⟩
    intro t
    rw [Function.iterate_add_apply, Function.iterate_one]
  · refine ⟨0, n, hn, h2, by omega, ?_⟩
    intro t
    simp

/-- Merging of same-parity orbits with `a % 3 = 2` and `b % 3 = 2`. -/
def H1 : Prop :=
  let f := fun n : ℕ => n + (Nat.digits 10 n).sum
  ∃ degree > 0, ∃ cutoff : ℕ, ∀ e > cutoff, ∀ a b : ℕ,
    0 < a → a % 3 = 2 → 0 < b → b % 3 = 2 → (Even a ↔ Even b) →
    max a b + e ^ degree ≤ 10 ^ e → ∃ i j : ℕ, f^[i] a = f^[j] b ∧ f^[j] b ≤ 10 ^ e

/-- Merging of opposite-parity orbits with `a % 3 = 2`, `b % 3 = 2`, `Even a`, `Odd b`. -/
def H2 : Prop :=
  let f := fun n : ℕ => n + (Nat.digits 10 n).sum
  ∃ degree > 0, ∃ cutoff : ℕ, ∀ e > cutoff, ∀ a b : ℕ,
    0 < a → a % 3 = 2 → 0 < b → b % 3 = 2 → Even a → Odd b →
    max a b + e ^ degree ≤ 10 ^ e → ∃ i j : ℕ, f^[i] a = f^[j] b ∧ f^[j] b ≤ 10 ^ e

theorem main : H1 → H2 → OMA.R_oeis_a007618_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  obtain ⟨d1, hd1, c1, hc1⟩ := h1
  obtain ⟨d2, hd2, c2, hc2⟩ := h2
  let f := fun n : ℕ => n + (Nat.digits 10 n).sum
  refine ⟨max d1 d2 + 1, by omega, max c1 c2 + 10, ?_⟩
  intro e he a b ha ha3 hb hb3 hgap
  have he10 : 10 ≤ e := by omega
  have hed : 1 ≤ e ^ (max d1 d2 + 1) := Nat.one_le_pow _ _ (by omega)
  have ha_lt : a < 10 ^ e := by omega
  have hb_lt : b < 10 ^ e := by omega
  obtain ⟨sa, a', ha'_pos, ha'_mod, ha'_le, ha'_it⟩ := step_to_two a e ha ha3 ha_lt
  obtain ⟨sb, b', hb'_pos, hb'_mod, hb'_le, hb'_it⟩ := step_to_two b e hb hb3 hb_lt
  have hpow_d1 : e ^ d1 ≤ e ^ max d1 d2 := Nat.pow_le_pow_right (by omega) (le_max_left d1 d2)
  have hpow_d2 : e ^ d2 ≤ e ^ max d1 d2 := Nat.pow_le_pow_right (by omega) (le_max_right d1 d2)
  have hpow_succ : e ^ max d1 d2 + 9 * e ≤ e ^ (max d1 d2 + 1) :=
    pow_add_nine_le_pow_succ he10 (by omega)
  have hgap1 : max a' b' + e ^ d1 ≤ 10 ^ e := by omega
  have hgap2 : max a' b' + e ^ d2 ≤ 10 ^ e := by omega
  rcases Nat.even_or_odd a' with hae | hao <;> rcases Nat.even_or_odd b' with hbe | hbo
  · obtain ⟨i, j, hm, hle⟩ := hc1 e (by omega) a' b' ha'_pos ha'_mod hb'_pos hb'_mod
      ⟨fun _ => hbe, fun _ => hae⟩ hgap1
    refine ⟨i + sa, j + sb, ?_, ?_⟩
    · rw [← ha'_it i, ← hb'_it j]; exact hm
    · rw [← hb'_it j]; exact hle
  · obtain ⟨i, j, hm, hle⟩ := hc2 e (by omega) a' b' ha'_pos ha'_mod hb'_pos hb'_mod hae hbo hgap2
    refine ⟨i + sa, j + sb, ?_, ?_⟩
    · rw [← ha'_it i, ← hb'_it j]; exact hm
    · rw [← hb'_it j]; exact hle
  · have hgap2' : max b' a' + e ^ d2 ≤ 10 ^ e := by omega
    obtain ⟨j, i, hm, hle⟩ := hc2 e (by omega) b' a' hb'_pos hb'_mod ha'_pos ha'_mod hbe hao hgap2'
    refine ⟨i + sa, j + sb, ?_, ?_⟩
    · rw [← ha'_it i, ← hb'_it j]; exact hm.symm
    · rw [← hb'_it j, hm]; exact hle
  · have not_ev_a : ¬ Even a' := Nat.not_even_iff_odd.mpr hao
    have not_ev_b : ¬ Even b' := Nat.not_even_iff_odd.mpr hbo
    obtain ⟨i, j, hm, hle⟩ := hc1 e (by omega) a' b' ha'_pos ha'_mod hb'_pos hb'_mod
      ⟨fun h => absurd h not_ev_a, fun h => absurd h not_ev_b⟩ hgap1
    refine ⟨i + sa, j + sb, ?_, ?_⟩
    · rw [← ha'_it i, ← hb'_it j]; exact hm
    · rw [← hb'_it j]; exact hle

end OMA.R_oeis_a007618_R1_H2_R1
