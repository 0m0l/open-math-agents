import OMAReductions.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3_H3_R2_H1_R1

/-!
Reduction R1 for `OeisA245211.conjecture.R2.H3.R1.H2.R1.H2.R1.H2.R1.H4.R3.H3.R2.H1.R1.H1`.

Unconditionally proves the lower bound `2 ^ (r - 1) ≤ s i` on every folded cycle value `s i`,
converting primality refutation into existence of a proper modular divisor `1 < q < 2 ^ (r - 1)`
dividing `s i`, and partitions the 5 finite cases `{119, 143, 145, 155, 175}` into three
modular-obstruction targets (`{119, 145}`, `{143, 155}`, `{175}`).
-/

namespace OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3_H3_R2_H1_R1_H1_R1

open scoped Fin.CommRing

/-- Modular obstruction for `r ∈ {119, 145}`: every valid factorization tuple `d`
    admits an index `i` and a divisor `1 < q < 2 ^ (r - 1)` of the folded value. -/
def H1 : Prop :=
  ∀ (r : ℕ) [NeZero r], r = 119 ∨ r = 145 →
    ∀ d : Fin r → ℕ, (∏ i, d i) = 2 ^ r + 1 → d 0 % 3 = 0 → d 1 % 3 = 2 →
    (∀ i : Fin r, i ≠ 0 → i ≠ 1 → d i % 3 = 1) →
    ∃ (i : Fin r) (q : ℕ), 1 < q ∧ q < 2 ^ (r - 1) ∧
      q ∣ (List.range r).foldl (fun s (j : ℕ) => d (i + (Nat.cast j : Fin r)) * s + 2 ^ j) 0

/-- Modular obstruction for `r ∈ {143, 155}`: every valid factorization tuple `d`
    admits an index `i` and a divisor `1 < q < 2 ^ (r - 1)` of the folded value. -/
def H2 : Prop :=
  ∀ (r : ℕ) [NeZero r], r = 143 ∨ r = 155 →
    ∀ d : Fin r → ℕ, (∏ i, d i) = 2 ^ r + 1 → d 0 % 3 = 0 → d 1 % 3 = 2 →
    (∀ i : Fin r, i ≠ 0 → i ≠ 1 → d i % 3 = 1) →
    ∃ (i : Fin r) (q : ℕ), 1 < q ∧ q < 2 ^ (r - 1) ∧
      q ∣ (List.range r).foldl (fun s (j : ℕ) => d (i + (Nat.cast j : Fin r)) * s + 2 ^ j) 0

/-- Modular obstruction for `r = 175`: every valid factorization tuple `d`
    admits an index `i` and a divisor `1 < q < 2 ^ 174` of the folded value. -/
def H3 : Prop :=
  ∀ (r : ℕ) [NeZero r], r = 175 →
    ∀ d : Fin r → ℕ, (∏ i, d i) = 2 ^ r + 1 → d 0 % 3 = 0 → d 1 % 3 = 2 →
    (∀ i : Fin r, i ≠ 0 → i ≠ 1 → d i % 3 = 1) →
    ∃ (i : Fin r) (q : ℕ), 1 < q ∧ q < 2 ^ (r - 1) ∧
      q ∣ (List.range r).foldl (fun s (j : ℕ) => d (i + (Nat.cast j : Fin r)) * s + 2 ^ j) 0

private lemma foldl_ge_two_pow_pred {r : ℕ} [NeZero r] (hr : 1 ≤ r) (d : Fin r → ℕ) (i : Fin r) :
    2 ^ (r - 1) ≤
      (List.range r).foldl (fun s (j : ℕ) => d (i + (Nat.cast j : Fin r)) * s + 2 ^ j) 0 := by
  have hrange : List.range r = List.range (r - 1) ++ [r - 1] := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega]
    exact List.range_succ
  rw [hrange, List.foldl_append, List.foldl_cons, List.foldl_nil]
  omega

private lemma not_prime_of_proper_dvd {n q : ℕ} (hq1 : 1 < q) (hqn : q < n) (hdvd : q ∣ n) :
    ¬ n.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd q hdvd with h1 | hself <;> omega

theorem main : H1 → H2 → H3 →
    OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3_H3_R2_H1_R1.H1 := by
  intro h1 h2 h3 r _ hr d hprod hd0 hd1 hdrest
  have hr_cases : (r = 119 ∨ r = 145) ∨ (r = 143 ∨ r = 155) ∨ r = 175 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with hr | hr | hr | hr | hr <;> tauto
  have hr1 : 1 ≤ r := by
    rcases hr_cases with (hr' | hr') | (hr' | hr') | hr' <;> omega
  have hw : ∃ (i : Fin r) (q : ℕ), 1 < q ∧ q < 2 ^ (r - 1) ∧
      q ∣ (List.range r).foldl (fun s (j : ℕ) => d (i + (Nat.cast j : Fin r)) * s + 2 ^ j) 0 := by
    rcases hr_cases with h119 | h143 | h175
    · exact h1 r h119 d hprod hd0 hd1 hdrest
    · exact h2 r h143 d hprod hd0 hd1 hdrest
    · exact h3 r h175 d hprod hd0 hd1 hdrest
  rcases hw with ⟨i, q, hq1, hq_lt, hqdvd⟩
  have hge := foldl_ge_two_pow_pred hr1 d i
  exact ⟨i, not_prime_of_proper_dvd hq1 (lt_of_lt_of_le hq_lt hge) hqdvd⟩

end OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3_H3_R2_H1_R1_H1_R1
