import OMAStatements.S_oeis_a349576

namespace OMA.R_oeis_a349576_R2

open OMA.S_oeis_a349576

/-- Eventual periodicity with a multiple-of-3 period cannot occur if gcd = 1 eventually. -/
def H1 : Prop :=
  ¬ ∃ N p : ℕ, 0 < p ∧ 3 ∣ p ∧
    (∀ n, N ≤ n → a (n + p) = a n) ∧
    (∀ n, N ≤ n → (pair n).2.gcd (pair n).1 = 1)

/-- Eventual periodicity with a multiple-of-3 period cannot occur if gcd > 1 infinitely often. -/
def H2 : Prop :=
  ¬ ∃ N p : ℕ, 0 < p ∧ 3 ∣ p ∧
    (∀ n, N ≤ n → a (n + p) = a n) ∧
    (∀ M, ∃ n, M ≤ n ∧ 1 < (pair n).2.gcd (pair n).1)

/-- Exact mod-4 3-cycle invariant for all pairs in the orbit of (1, 5). -/
lemma pair_mod4 (n : ℕ) :
    ((pair n).1 % 4 = 1 ∧ (pair n).2 % 4 = 1 ∧ n % 3 = 0) ∨
    ((pair n).1 % 4 = 1 ∧ (pair n).2 % 4 = 3 ∧ n % 3 = 1) ∨
    ((pair n).1 % 4 = 3 ∧ (pair n).2 % 4 = 1 ∧ n % 3 = 2) := by
  induction n with
  | zero =>
    left
    decide
  | succ n ih =>
    let x := (pair n).1
    let y := (pair n).2
    let g := y.gcd x
    let q := (y + x) / g
    have hdvd : g ∣ y + x := Nat.dvd_add (Nat.gcd_dvd_left y x) (Nat.gcd_dvd_right y x)
    have hmul : q * g = y + x := Nat.div_mul_cancel hdvd
    have hgdvd : g ∣ y := Nat.gcd_dvd_left y x
    have hyodd : y % 2 = 1 := by
      rcases ih with ⟨_, hy, _⟩ | ⟨_, hy, _⟩ | ⟨_, hy, _⟩ <;> omega
    have hgodd : g % 2 = 1 := by
      by_contra hne
      have hg0 : g % 2 = 0 := by omega
      have h2g : 2 ∣ g := Nat.dvd_of_mod_eq_zero hg0
      have h2y : 2 ∣ y := Nat.dvd_trans h2g hgdvd
      omega
    have hmul4 : (q % 4) * (g % 4) % 4 = (y + x) % 4 := by
      rw [← Nat.mul_mod, hmul]
    have hg4 : g % 4 = 1 ∨ g % 4 = 3 := by omega
    change (y % 4 = 1 ∧ (q + 1) % 4 = 1 ∧ (n + 1) % 3 = 0) ∨
           (y % 4 = 1 ∧ (q + 1) % 4 = 3 ∧ (n + 1) % 3 = 1) ∨
           (y % 4 = 3 ∧ (q + 1) % 4 = 1 ∧ (n + 1) % 3 = 2)
    rcases ih with ⟨hx, hy, _hn⟩ | ⟨hx, hy, _hn⟩ | ⟨hx, hy, _hn⟩
    · right; left
      have hsum4 : (y + x) % 4 = 2 := by omega
      rw [hsum4] at hmul4
      have hq4 : q % 4 = 2 := by
        rcases hg4 with h | h <;> rw [h] at hmul4 <;> omega
      refine ⟨hy, by omega, by omega⟩
    · right; right
      have hsum4 : (y + x) % 4 = 0 := by omega
      rw [hsum4] at hmul4
      have hq4 : q % 4 = 0 := by
        rcases hg4 with h | h <;> rw [h] at hmul4 <;> omega
      refine ⟨hy, by omega, by omega⟩
    · left
      have hsum4 : (y + x) % 4 = 0 := by omega
      rw [hsum4] at hmul4
      have hq4 : q % 4 = 0 := by
        rcases hg4 with h | h <;> rw [h] at hmul4 <;> omega
      refine ⟨hy, by omega, by omega⟩

lemma pair_pos (n : ℕ) : 0 < (pair n).1 ∧ 0 < (pair n).2 := by
  rcases pair_mod4 n with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> omega

lemma a_mod4 (n : ℕ) (_hn : 1 ≤ n) :
    a n % 4 = if (n - 1) % 3 = 2 then 3 else 1 := by
  dsimp [a]
  rcases pair_mod4 (n - 1) with ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩ <;>
    simp [h1, h3]

lemma period_dvd_three {N p : ℕ} (hp : 0 < p) (h : ∀ n, N ≤ n → a (n + p) = a n) : 3 ∣ p := by
  let n := 3 * (N + 1)
  have hn1 : 1 ≤ n := by omega
  have hnN : N ≤ n := by omega
  have hn3 : (n - 1) % 3 = 2 := by omega
  have ha1 : a n % 4 = 3 := by
    rw [a_mod4 n hn1, if_pos hn3]
  have ha2 : a (n + p) % 4 = 3 := by
    rw [h n hnN, ha1]
  have hnp3 : (n + p - 1) % 3 = 2 := by
    rw [a_mod4 (n + p) (by omega)] at ha2
    split_ifs at ha2 with hif
    · exact hif
    · omega
  exact Nat.dvd_of_mod_eq_zero (by omega)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a349576.main := by
  intro h1 h2 ⟨N, p, hp, hper⟩
  have h3 : 3 ∣ p := period_dvd_three hp hper
  by_cases htail : ∃ M : ℕ, ∀ n, M ≤ n → (pair n).2.gcd (pair n).1 = 1
  · rcases htail with ⟨M, hM⟩
    apply h1
    refine ⟨max N M, p, hp, h3, ?_, ?_⟩
    · intro n hn
      exact hper n (le_trans (le_max_left N M) hn)
    · intro n hn
      exact hM n (le_trans (le_max_right N M) hn)
  · apply h2
    refine ⟨N, p, hp, h3, hper, ?_⟩
    intro M
    by_contra hnone
    push Not at hnone
    apply htail
    refine ⟨M, fun n hn => ?_⟩
    have hle := hnone n hn
    have hpos : 0 < (pair n).2.gcd (pair n).1 :=
      Nat.gcd_pos_of_pos_left _ (pair_pos n).2
    omega

end OMA.R_oeis_a349576_R2
