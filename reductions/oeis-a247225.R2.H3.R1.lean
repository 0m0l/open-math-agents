import OMAReductions.R_oeis_a247225_R2

/-!
# A247225, reduction R2.H3.R1: splitting odd prime vs. odd composite challengers

At any even-lane step `r ≥ 8` with `l := terms (3 * r)` and `Even (l.getD 2 0)`, any unused odd
challenger `o ∉ l` sharing a factor with the even anchor `l.getD 2 0` satisfies `1 < o` and falls
into two disjoint cases:

* If `o` is prime, then `1 < Nat.gcd o (l.getD 2 0)` forces `o ∣ l.getD 2 0`. Combined with
  `2 ∣ l.getD 2 0` and `Odd o`, this yields `2 * o ∣ l.getD 2 0`. Since `prefix_invariant` gives
  `0 < l.getD 2 0`, we obtain `2 * o ≤ l.getD 2 0`, which contradicts `H1` (every odd prime up to
  half the even anchor has already appeared in `l`).
* If `o` is composite (`1 < o` and `¬ o.Prime`), then `H2` supplies a smaller unused even candidate
  `e < o` coprime to `l.getD 0 0 * l.getD 1 0`, completely removing the gcd-with-anchor condition.
-/

namespace OMA.R_oeis_a247225_R2_H3_R1

open OMA.S_oeis_a247225 (terms)

/-- Every odd prime at most half the even anchor `l.getD 2 0` has already appeared in `l`. -/
def H1 : Prop :=
  ∀ r : ℕ, 8 ≤ r → let l := terms (3 * r)
    Even (l.getD 2 0) →
    ∀ p : ℕ, p.Prime → Odd p → 2 * p ≤ l.getD 2 0 → p ∈ l

/-- The unused even frontier beats every unused odd composite `o`, regardless of `l.getD 2 0`. -/
def H2 : Prop :=
  ∀ r : ℕ, 8 ≤ r → let l := terms (3 * r)
    Even (l.getD 2 0) →
    ∀ o : ℕ, Odd o → 1 < o → ¬ o.Prime → o ∉ l →
      ∃ e : ℕ, 0 < e ∧ Even e ∧ e < o ∧ e ∉ l ∧
        Nat.Coprime e (l.getD 0 0 * l.getD 1 0)

theorem two_mul_dvd_of_prime_odd_gcd {x o : ℕ}
    (hx : Even x) (ho : Odd o) (hp : o.Prime) (hg : 1 < Nat.gcd o x) :
    2 * o ∣ x := by
  have hgo : Nat.gcd o x = o := by
    rcases hp.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_left o x) with h1 | hself
    · omega
    · exact hself
  have hodvd : o ∣ x := hgo ▸ Nat.gcd_dvd_right o x
  have h2dvd : 2 ∣ x := even_iff_two_dvd.mp hx
  have hcop : Nat.Coprime 2 o := by
    rw [Nat.prime_two.coprime_iff_not_dvd]
    intro h2o
    exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr h2o)
  exact hcop.mul_dvd_of_dvd_of_dvd h2dvd hodvd

theorem main : H1 → H2 → OMA.R_oeis_a247225_R2.H3 := by
  intro h1 h2 r hr
  dsimp only
  intro heven o hodd hnotin hgcd
  by_cases hp : o.Prime
  · have h2odvd : 2 * o ∣ (terms (3 * r)).getD 2 0 :=
      two_mul_dvd_of_prime_odd_gcd heven hodd hp hgcd
    have hpos : 0 < (terms (3 * r)).getD 2 0 := by
      have hinv := OMA.R_oeis_a247225_R2.prefix_invariant (3 * r)
      omega
    have hle : 2 * o ≤ (terms (3 * r)).getD 2 0 := Nat.le_of_dvd hpos h2odvd
    exact False.elim (hnotin (h1 r hr heven o hp hodd hle))
  · have hopos : 0 < o := by
      rcases hodd with ⟨k, rfl⟩
      omega
    have ho1 : 1 < o := lt_of_lt_of_le hgcd (Nat.gcd_le_left _ hopos)
    exact h2 r hr heven o hodd ho1 hp hnotin

end OMA.R_oeis_a247225_R2_H3_R1
