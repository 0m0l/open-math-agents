import OMAReductions.R_oeis_a213677_R1_H4_R1

/-! Further periodic exclusions for the 99 modulo 120 branch of
https://oeis.org/A213677. All extra exclusions apply uniformly, not just
on a bounded table of exponents. -/
-- Credit: @kimihiro64

namespace OMA.R_oeis_a213677_R1_H4_R1_H3_R1

open OMA.R_oeis_a213677_R1_H4_R1

private theorem remaining (k : ℕ) (h99 : k % 120 = 99) (e0 : k % 100 ≠ 19) :
    k % 600 = 99 ∨ k % 600 = 339 ∨ k % 600 = 459 ∨ k % 600 = 579 := by
  have m120 : (k % 600) % 120 = k % 120 := Nat.mod_mod_of_dvd k (by decide)
  have m100 : (k % 600) % 100 = k % 100 := Nat.mod_mod_of_dvd k (by decide)
  omega


def H1 : Prop :=
  {k : ℕ | k % 600 = 99 ∧
    (k % 11 ≠ 5 ∧ k % 28 ≠ 19 ∧ k % 23 ≠ 15 ∧ k % 35 ≠ 32) ∧
    (k % 52 ≠ 43 ∧
      k % 51 ≠ 9 ∧
      k % 51 ≠ 18 ∧
      k % 58 ≠ 21 ∧
      k % 82 ≠ 31 ∧
      k % 196 ≠ 83 ∧
      k % 106 ≠ 17 ∧
      k % 83 ≠ 13) ∧
    (2 ^ k - 9).Prime ∧ (2 ^ k + 3).Prime}.Finite

def H2 : Prop :=
  {k : ℕ | k % 600 = 339 ∧
    (k % 11 ≠ 5 ∧ k % 28 ≠ 19 ∧ k % 23 ≠ 15 ∧ k % 35 ≠ 32) ∧
    (k % 52 ≠ 43 ∧
      k % 51 ≠ 9 ∧
      k % 51 ≠ 18 ∧
      k % 58 ≠ 21 ∧
      k % 82 ≠ 31 ∧
      k % 196 ≠ 83 ∧
      k % 106 ≠ 17 ∧
      k % 83 ≠ 13) ∧
    (2 ^ k - 9).Prime ∧ (2 ^ k + 3).Prime}.Finite

def H3 : Prop :=
  {k : ℕ | k % 600 = 459 ∧
    (k % 11 ≠ 5 ∧ k % 28 ≠ 19 ∧ k % 23 ≠ 15 ∧ k % 35 ≠ 32) ∧
    (k % 52 ≠ 43 ∧
      k % 51 ≠ 9 ∧
      k % 51 ≠ 18 ∧
      k % 58 ≠ 21 ∧
      k % 82 ≠ 31 ∧
      k % 196 ≠ 83 ∧
      k % 106 ≠ 17 ∧
      k % 83 ≠ 13) ∧
    (2 ^ k - 9).Prime ∧ (2 ^ k + 3).Prime}.Finite

def H4 : Prop :=
  {k : ℕ | k % 600 = 579 ∧
    (k % 11 ≠ 5 ∧ k % 28 ≠ 19 ∧ k % 23 ≠ 15 ∧ k % 35 ≠ 32) ∧
    (k % 52 ≠ 43 ∧
      k % 51 ≠ 9 ∧
      k % 51 ≠ 18 ∧
      k % 58 ≠ 21 ∧
      k % 82 ≠ 31 ∧
      k % 196 ≠ 83 ∧
      k % 106 ≠ 17 ∧
      k % 83 ≠ 13) ∧
    (2 ^ k - 9).Prime ∧ (2 ^ k + 3).Prime}.Finite

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a213677_R1_H4_R1.H3 := by
  intro h1 h2 h3 h4
  refine (h1.union (h2.union (h3.union h4))).subset ?_
  intro k hk
  obtain ⟨⟨h99, hold⟩, hp, hq⟩ := hk
  have hk12 : 12 ≤ k := by omega
  have hbig : 4096 ≤ 2 ^ k :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk12)
  have e0 : k % 100 ≠ 19 := by
    intro he
    have hm := pow_mod_of (p := 101) (o := 100) (by norm_num [Nat.ModEq]) k
    rw [he] at hm
    norm_num at hm
    exact not_prime_of_dvd hq (p := 101) (by omega) (by norm_num) (by omega)
  have e1 : k % 52 ≠ 43 := by
    intro he
    have hm := pow_mod_of (p := 53) (o := 52) (by norm_num [Nat.ModEq]) k
    rw [he] at hm
    norm_num at hm
    exact not_prime_of_dvd hq (p := 53) (by omega) (by norm_num) (by omega)
  have e2 : k % 51 ≠ 9 := by
    intro he
    have hm := pow_mod_of (p := 103) (o := 51) (by norm_num [Nat.ModEq]) k
    rw [he] at hm
    norm_num at hm
    exact not_prime_of_dvd hq (p := 103) (by omega) (by norm_num) (by omega)
  have e3 : k % 51 ≠ 18 := by
    intro he
    have hm := pow_mod_of (p := 103) (o := 51) (by norm_num [Nat.ModEq]) k
    rw [he] at hm
    norm_num at hm
    exact not_prime_of_dvd hp (p := 103) (by omega) (by norm_num) (by omega)
  have e4 : k % 58 ≠ 21 := by
    intro he
    have hm := pow_mod_of (p := 59) (o := 58) (by norm_num [Nat.ModEq]) k
    rw [he] at hm
    norm_num at hm
    exact not_prime_of_dvd hq (p := 59) (by omega) (by norm_num) (by omega)
  have e5 : k % 82 ≠ 31 := by
    intro he
    have hm := pow_mod_of (p := 83) (o := 82) (by norm_num [Nat.ModEq]) k
    rw [he] at hm
    norm_num at hm
    exact not_prime_of_dvd hq (p := 83) (by omega) (by norm_num) (by omega)
  have e6 : k % 196 ≠ 83 := by
    intro he
    have hm := pow_mod_of (p := 197) (o := 196) (by norm_num [Nat.ModEq]) k
    rw [he] at hm
    norm_num at hm
    exact not_prime_of_dvd hq (p := 197) (by omega) (by norm_num) (by omega)
  have e7 : k % 106 ≠ 17 := by
    intro he
    have hm := pow_mod_of (p := 107) (o := 106) (by norm_num [Nat.ModEq]) k
    rw [he] at hm
    norm_num at hm
    exact not_prime_of_dvd hq (p := 107) (by omega) (by norm_num) (by omega)
  have e8 : k % 83 ≠ 13 := by
    intro he
    have hm := pow_mod_of (p := 167) (o := 83) (by norm_num [Nat.ModEq]) k
    rw [he] at hm
    norm_num at hm
    exact not_prime_of_dvd hp (p := 167) (by omega) (by norm_num) (by omega)
  have ex := And.intro e1 (And.intro e2 (And.intro e3 (And.intro e4 (And.intro e5 (And.intro e6 (And.intro e7 e8))))))
  rcases remaining k h99 e0 with hr | hr | hr | hr
  · exact Or.inl ⟨hr, hold, ex, hp, hq⟩
  · exact Or.inr (Or.inl ⟨hr, hold, ex, hp, hq⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hr, hold, ex, hp, hq⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hr, hold, ex, hp, hq⟩))

end OMA.R_oeis_a213677_R1_H4_R1_H3_R1

