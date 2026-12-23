import OMAReductions.R_oeis_a069748_R1_H1_R1
import Mathlib

namespace N14A069748e7

/-- Base-10 digits, least significant first, with fuel. -/
def dg : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, n => if n = 0 then [] else n % 10 :: dg f (n / 10)

theorem dg_eq : ∀ f n : ℕ, n < 10 ^ f → dg f n = Nat.digits 10 n := by
  intro f
  induction f with
  | zero =>
    intro n h
    rw [pow_zero] at h
    have hn : n = 0 := by omega
    subst hn
    simp [dg]
  | succ f ih =>
    intro n h
    by_cases hn : n = 0
    · subst hn
      simp [dg]
    · have hlt : n / 10 < 10 ^ f := by
        rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 10)]
        rw [pow_succ] at h
        exact h
      rw [dg, if_neg hn, Nat.digits_def' (by norm_num : 1 < 10) (Nat.pos_of_ne_zero hn), ih (n / 10) hlt]

/-- `k` is not a 6-digit-window palindrome, or its cube is not a palindrome. -/
def ok (k : ℕ) : Bool :=
  !decide ((dg 6 k).reverse = dg 6 k) ||
    (decide (k ^ 3 < 10 ^ 18) && !decide ((dg 18 (k ^ 3)).reverse = dg 18 (k ^ 3)))

theorem ok_spec {k : ℕ} (h : ok k = true) (hp : (dg 6 k).reverse = dg 6 k) :
    k ^ 3 < 10 ^ 18 ∧ (dg 18 (k ^ 3)).reverse ≠ dg 18 (k ^ 3) := by
  unfold ok at h
  rw [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_false_iff_not, decide_eq_true_eq] at h
  rcases h with h | h
  · exact absurd hp h
  · exact h

def loop (b : ℕ) : ℕ → Bool
  | 0 => true
  | f + 1 => ok (b + 10 * f) && loop b f

theorem loop_spec (b : ℕ) : ∀ f, loop b f = true → ∀ i, i < f → ok (b + 10 * i) = true := by
  intro f
  induction f with
  | zero => intro _ i hi; omega
  | succ f ih =>
    intro h i hi
    rw [loop, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge i f with hlt | hge
    · exact ih h.2 i hlt
    · have hi' : i = f := by omega
      rw [hi']
      exact h.1

theorem c0 : loop 1007 5000 = true := by decide +kernel

theorem c1 : loop 51007 5000 = true := by decide +kernel

theorem c2 : loop 101007 5000 = true := by decide +kernel

theorem c3 : loop 151007 5000 = true := by decide +kernel

theorem c4 : loop 201007 5000 = true := by decide +kernel

theorem c5 : loop 251007 5000 = true := by decide +kernel

theorem c6 : loop 301007 5000 = true := by decide +kernel

theorem c7 : loop 351007 5000 = true := by decide +kernel

theorem c8 : loop 401007 5000 = true := by decide +kernel

theorem c9 : loop 451007 5000 = true := by decide +kernel

theorem c10 : loop 501007 5000 = true := by decide +kernel

theorem c11 : loop 551007 5000 = true := by decide +kernel

theorem c12 : loop 601007 5000 = true := by decide +kernel

theorem c13 : loop 651007 5000 = true := by decide +kernel

theorem c14 : loop 701007 5000 = true := by decide +kernel

theorem c15 : loop 751007 5000 = true := by decide +kernel

theorem c16 : loop 801007 5000 = true := by decide +kernel

theorem c17 : loop 851007 5000 = true := by decide +kernel

theorem c18 : loop 901007 5000 = true := by decide +kernel

theorem c19 : loop 951007 4900 = true := by decide +kernel

theorem allok (k : ℕ) (h1 : 1000 ≤ k) (h2 : k < 1000000) (h3 : k % 10 = 7) :
    ok k = true := by
  by_cases g0 : k < 51007
  · have e : k = 1007 + 10 * ((k - 1007) / 10) := by omega
    rw [e]
    exact loop_spec 1007 5000 c0 ((k - 1007) / 10) (by omega)
  by_cases g1 : k < 101007
  · have e : k = 51007 + 10 * ((k - 51007) / 10) := by omega
    rw [e]
    exact loop_spec 51007 5000 c1 ((k - 51007) / 10) (by omega)
  by_cases g2 : k < 151007
  · have e : k = 101007 + 10 * ((k - 101007) / 10) := by omega
    rw [e]
    exact loop_spec 101007 5000 c2 ((k - 101007) / 10) (by omega)
  by_cases g3 : k < 201007
  · have e : k = 151007 + 10 * ((k - 151007) / 10) := by omega
    rw [e]
    exact loop_spec 151007 5000 c3 ((k - 151007) / 10) (by omega)
  by_cases g4 : k < 251007
  · have e : k = 201007 + 10 * ((k - 201007) / 10) := by omega
    rw [e]
    exact loop_spec 201007 5000 c4 ((k - 201007) / 10) (by omega)
  by_cases g5 : k < 301007
  · have e : k = 251007 + 10 * ((k - 251007) / 10) := by omega
    rw [e]
    exact loop_spec 251007 5000 c5 ((k - 251007) / 10) (by omega)
  by_cases g6 : k < 351007
  · have e : k = 301007 + 10 * ((k - 301007) / 10) := by omega
    rw [e]
    exact loop_spec 301007 5000 c6 ((k - 301007) / 10) (by omega)
  by_cases g7 : k < 401007
  · have e : k = 351007 + 10 * ((k - 351007) / 10) := by omega
    rw [e]
    exact loop_spec 351007 5000 c7 ((k - 351007) / 10) (by omega)
  by_cases g8 : k < 451007
  · have e : k = 401007 + 10 * ((k - 401007) / 10) := by omega
    rw [e]
    exact loop_spec 401007 5000 c8 ((k - 401007) / 10) (by omega)
  by_cases g9 : k < 501007
  · have e : k = 451007 + 10 * ((k - 451007) / 10) := by omega
    rw [e]
    exact loop_spec 451007 5000 c9 ((k - 451007) / 10) (by omega)
  by_cases g10 : k < 551007
  · have e : k = 501007 + 10 * ((k - 501007) / 10) := by omega
    rw [e]
    exact loop_spec 501007 5000 c10 ((k - 501007) / 10) (by omega)
  by_cases g11 : k < 601007
  · have e : k = 551007 + 10 * ((k - 551007) / 10) := by omega
    rw [e]
    exact loop_spec 551007 5000 c11 ((k - 551007) / 10) (by omega)
  by_cases g12 : k < 651007
  · have e : k = 601007 + 10 * ((k - 601007) / 10) := by omega
    rw [e]
    exact loop_spec 601007 5000 c12 ((k - 601007) / 10) (by omega)
  by_cases g13 : k < 701007
  · have e : k = 651007 + 10 * ((k - 651007) / 10) := by omega
    rw [e]
    exact loop_spec 651007 5000 c13 ((k - 651007) / 10) (by omega)
  by_cases g14 : k < 751007
  · have e : k = 701007 + 10 * ((k - 701007) / 10) := by omega
    rw [e]
    exact loop_spec 701007 5000 c14 ((k - 701007) / 10) (by omega)
  by_cases g15 : k < 801007
  · have e : k = 751007 + 10 * ((k - 751007) / 10) := by omega
    rw [e]
    exact loop_spec 751007 5000 c15 ((k - 751007) / 10) (by omega)
  by_cases g16 : k < 851007
  · have e : k = 801007 + 10 * ((k - 801007) / 10) := by omega
    rw [e]
    exact loop_spec 801007 5000 c16 ((k - 801007) / 10) (by omega)
  by_cases g17 : k < 901007
  · have e : k = 851007 + 10 * ((k - 851007) / 10) := by omega
    rw [e]
    exact loop_spec 851007 5000 c17 ((k - 851007) / 10) (by omega)
  by_cases g18 : k < 951007
  · have e : k = 901007 + 10 * ((k - 901007) / 10) := by omega
    rw [e]
    exact loop_spec 901007 5000 c18 ((k - 901007) / 10) (by omega)
  have e : k = 951007 + 10 * ((k - 951007) / 10) := by omega
  rw [e]
  exact loop_spec 951007 4900 c19 ((k - 951007) / 10) (by omega)

end N14A069748e7

theorem OMA.solution : OMA.R_oeis_a069748_R1_H1_R1.H2 := by
  intro k d h1 h2 h3 _ _ h6
  unfold OMA.S_oeis_a069748.IsPalindrome10 at h6 ⊢
  have hk : k < 10 ^ 6 := lt_of_lt_of_le h2 (by norm_num)
  have hk' : k < 1000000 := lt_of_lt_of_le h2 (by norm_num)
  rw [← N14A069748e7.dg_eq 6 k hk] at h6
  obtain ⟨hlt, hne⟩ := N14A069748e7.ok_spec (N14A069748e7.allok k h1 hk' h3) h6
  rw [← N14A069748e7.dg_eq 18 (k ^ 3) hlt]
  exact hne
