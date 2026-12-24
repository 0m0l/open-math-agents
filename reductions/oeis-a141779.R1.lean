import OMAStatements.S_oeis_a141779

-- Reduction oeis-a141779.R1 of A141779: Numbers k such that A120292(k) is composite.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a141779_R1

open scoped BigOperators

/-- Normalize the rational determinant after evaluating its rank-one term. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    let X := (∑ i : Fin n, (1 + Nat.nth Nat.Prime i.val)) - 1
    let P := ∏ i : Fin n, (1 + Nat.nth Nat.Prime i.val)
    OMA.S_oeis_a141779.A120292 n = X / X.gcd P

/-- Once the reduced numerator exceeds five, the denominator absorbs the whole
valuation of each prime whose cube fits in the unnormalized numerator. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    let X := (∑ i : Fin n, (1 + Nat.nth Nat.Prime i.val)) - 1
    let P := ∏ i : Fin n, (1 + Nat.nth Nat.Prime i.val)
    5 < X / X.gcd P →
      ∀ p : ℕ, p.Prime → p ^ 3 ≤ X → X.factorization p ≤ P.factorization p

private lemma pow_length_le_prod {p : ℕ} (l : List ℕ) (hp : ∀ q ∈ l, p ≤ q) :
    p ^ l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons q l ih =>
    simp only [List.length_cons, List.prod_cons, pow_succ']
    exact Nat.mul_le_mul (hp q (by simp)) (ih (fun a ha => hp a (by simp [ha])))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a141779.main := by
  intro hformula hcancel n hn hm hprime
  let X := (∑ i : Fin n, (1 + Nat.nth Nat.Prime i.val)) - 1
  let P := ∏ i : Fin n, (1 + Nat.nth Nat.Prime i.val)
  let m := X / X.gcd P
  have hEq : OMA.S_oeis_a141779.A120292 n = m := hformula n hn
  rw [hEq] at hm hprime ⊢
  by_cases hsmall : m ≤ 5
  · have hm4 : m = 4 := by
      rcases (show m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 by omega) with h | h | h | h
      · exact (hprime (h.symm ▸ Nat.prime_two)).elim
      · exact (hprime (h.symm ▸ Nat.prime_three)).elim
      · exact h
      · exact (hprime (h.symm ▸ (by decide : Nat.Prime 5))).elim
    rw [hm4]
    change ((2 : ℕ) ^ 2).primeFactorsList.length = 2
    simp [Nat.prime_two.primeFactorsList_pow]
  have hX : X ≠ 0 := by
    intro hx
    simp [m, hx] at hm
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr (by intro i hi; omega)
  have hprod := Nat.prod_primeFactorsList (by omega : m ≠ 0)
  have hUpper : m.primeFactorsList.length ≤ 2 := by
    by_contra! hlen
    let p := m.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega : m ≠ 1)
    have hmin : ∀ q ∈ m.primeFactorsList, p ≤ q := fun q hq =>
      Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hq).two_le
        (Nat.dvd_of_mem_primeFactorsList hq)
    have hcube : p ^ 3 ≤ X := calc
      p ^ 3 ≤ p ^ m.primeFactorsList.length := Nat.pow_le_pow_right hp.pos (by omega)
      _ ≤ m.primeFactorsList.prod := pow_length_le_prod _ hmin
      _ = m := hprod
      _ ≤ X := Nat.div_le_self _ _
    have hval := hcancel n hn (by omega : 5 < m) p hp hcube
    have hval' : X.factorization p ⊓ P.factorization p = X.factorization p :=
      inf_eq_left.mpr hval
    have hv := (hp.dvd_iff_one_le_factorization (by omega : m ≠ 0)).mp (Nat.minFac_dvd m)
    change 1 ≤ (X / X.gcd P).factorization p at hv
    rw [Nat.factorization_div (Nat.gcd_dvd_left X P), Nat.factorization_gcd hX hP,
      Finsupp.tsub_apply, Finsupp.inf_apply, hval'] at hv
    omega
  have hzero : m.primeFactorsList.length ≠ 0 := by
    intro hlen
    have h := (Nat.primeFactorsList_eq_nil m).mp (List.length_eq_zero_iff.mp hlen)
    omega
  have hone : m.primeFactorsList.length ≠ 1 := by
    intro hlen
    obtain ⟨p, hp⟩ := List.length_eq_one_iff.mp hlen
    have hPprime := Nat.prime_of_mem_primeFactorsList (show p ∈ m.primeFactorsList by simp [hp])
    have heq : p = m := by simpa [hp] using hprod
    exact hprime (heq ▸ hPprime)
  omega

end OMA.R_oeis_a141779_R1
