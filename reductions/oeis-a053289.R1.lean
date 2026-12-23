import OMAStatements.S_oeis_a053289
import Mathlib

-- Reduction oeis-a053289.R1 of A053289: First differences of consecutive perfect powers (A001597).
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
This is the standard implication `abc ⇒ Pillai`, carried out entirely in `ℕ`.

Fix `k ≥ 1` and a solution `x ^ p - y ^ q = k` with `x, y, p, q ≥ 2`, so `x ^ p = y ^ q + k`.
Divide by `g = gcd (y ^ q) k` to get a coprime triple `A + B = A + B` with `y ^ q = g * A`,
`k = g * B` and `x ^ p = g * (A + B)`. Every prime of `A * B * (A + B)` divides `y * k * x`
(radicals ignore exponents), so `H1` with `ε = 1/10` gives

  `(A + B) ^ 10 ≤ C * (y * k * x) ^ 11`, and `x ^ p ≤ k * (A + B)` because `g ≤ k`,

hence `(x ^ p) ^ 10 ≤ C * k ^ 21 * (x * y) ^ 11`. Away from the diagonal one of the exponents is
at least `3`, which gives `(x * y) ^ 6 ≤ (x ^ p) ^ 5`: for `p ≥ 3` because
`(x * y) ^ 6 = (x ^ 3) ^ 2 * (y ^ 2) ^ 3`, and symmetrically for `q ≥ 3`. Raising the displayed
bound to the sixth power and cancelling `(x ^ p) ^ 55` leaves `(x ^ p) ^ 5 ≤ (C * k ^ 21) ^ 6`,
so `x ^ p` is bounded; then `x, y ≤ x ^ p` and `p, q < 2 ^ p, 2 ^ q ≤ x ^ p` are bounded too.
The diagonal `p = q = 2` is not reached by this estimate (there `(x * y) ^ 6 ≤ (x ^ p) ^ 6`), and
it is elementary: `(x - y) (x + y) = k` forces `x + y ≤ k`. That case is `H2`.

So the whole solution set sits in a box, which is finite.

`H1` is the abc conjecture in integer form with `ε = 1/10` (a consequence of the usual
`c ≤ C_ε rad(abc) ^ (1 + ε)`), and `H2` is the diagonal bound.
-/

namespace OMA.R_oeis_a053289_R1

open OMA.S_oeis_a053289

private lemma lt_two_pow (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h : 0 < 2 ^ n := pow_pos (by norm_num) n
    rw [pow_succ]
    omega

/-- Radicals ignore exponents: every prime of `y ^ q * k * x ^ p` divides `y * k * x`. -/
private lemma rad_dvd {x y k p q : ℕ} (hx : 0 < x) (hy : 0 < y) (hk : 0 < k)
    (hp : p ≠ 0) (hq : q ≠ 0) :
    (∏ r ∈ (y ^ q * k * x ^ p).primeFactors, r) ∣ y * k * x := by
  have hy' : (y : ℕ) ^ q ≠ 0 := by positivity
  have hx' : (x : ℕ) ^ p ≠ 0 := by positivity
  have h1 : (y ^ q * k * x ^ p).primeFactors = (y * k * x).primeFactors := by
    rw [Nat.primeFactors_mul (by positivity) hx', Nat.primeFactors_mul hy' (by positivity),
      Nat.primeFactors_mul (by positivity) (by positivity),
      Nat.primeFactors_mul (by positivity) (by positivity),
      Nat.primeFactors_pow _ hq, Nat.primeFactors_pow _ hp]
  rw [h1]
  exact Nat.prod_primeFactors_dvd _

/-- Off the diagonal one exponent is at least three, which beats the radical. -/
private lemma six_le {x y p q N : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hxp : x ^ p = N) (hyq : y ^ q ≤ N) (h3 : 3 ≤ p ∨ 3 ≤ q) :
    (x * y) ^ 6 ≤ N ^ 5 := by
  rcases h3 with h3 | h3
  · have hx3 : x ^ 3 ≤ N := hxp ▸ Nat.pow_le_pow_right (by omega) h3
    have hy2 : y ^ 2 ≤ N := le_trans (Nat.pow_le_pow_right (by omega) hq) hyq
    calc (x * y) ^ 6 = (x ^ 3) ^ 2 * (y ^ 2) ^ 3 := by ring
      _ ≤ N ^ 2 * N ^ 3 := Nat.mul_le_mul (Nat.pow_le_pow_left hx3 2) (Nat.pow_le_pow_left hy2 3)
      _ = N ^ 5 := by ring
  · have hy3 : y ^ 3 ≤ N := le_trans (Nat.pow_le_pow_right (by omega) h3) hyq
    have hx2 : x ^ 2 ≤ N := hxp ▸ Nat.pow_le_pow_right (by omega) hp
    calc (x * y) ^ 6 = (x ^ 2) ^ 3 * (y ^ 3) ^ 2 := by ring
      _ ≤ N ^ 3 * N ^ 2 := Nat.mul_le_mul (Nat.pow_le_pow_left hx2 3) (Nat.pow_le_pow_left hy3 2)
      _ = N ^ 5 := by ring

/-- The abc conjecture in integer form with `ε = 1/10`: for coprime `a + b = c`,
`c ^ 10 ≤ C * rad (a * b * c) ^ 11`, where the radical is the product of the distinct
primes of `a * b * c`. -/
def H1 : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    c ^ 10 ≤ C * (∏ r ∈ (a * b * c).primeFactors, r) ^ 11

/-- The diagonal case of Pillai's equation: a difference of two squares `x ^ 2 - y ^ 2 = k`
with `x, y ≥ 2` and `k ≥ 1` forces `x ≤ k`. -/
def H2 : Prop := ∀ k x y : ℕ, 1 ≤ k → 2 ≤ x → 2 ≤ y → x ^ 2 - y ^ 2 = k → x ≤ k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a053289.main := by
  intro habc hdiag
  obtain ⟨C, hC, hABC⟩ := habc
  intro k hk
  refine Set.Finite.subset (Set.Finite.prod (Set.finite_Iic ((C * k ^ 21) ^ 6 + k + 2))
    (Set.Finite.prod (Set.finite_Iic ((C * k ^ 21) ^ 6 + k + 2))
      (Set.Finite.prod (Set.finite_Iic ((C * k ^ 21) ^ 6 + k + 2))
        (Set.finite_Iic ((C * k ^ 21) ^ 6 + k + 2))))) ?_
  rintro ⟨x, y, p, q⟩ ⟨hx, hy, hp, hq, heq⟩
  dsimp only at hx hy hp hq heq
  have hxpos : 0 < x := by omega
  have hypos : 0 < y := by omega
  have hNpos : 0 < x ^ p := pow_pos hxpos p
  have hYpos : 0 < y ^ q := pow_pos hypos q
  have hNY : x ^ p = y ^ q + k := by omega
  -- the bound on `x ^ p`, off the diagonal
  have key : 3 ≤ p ∨ 3 ≤ q → x ^ p ≤ (C * k ^ 21) ^ 6 := by
    intro h3
    set g := Nat.gcd (y ^ q) k with hgdef
    have hgpos : 0 < g := by rw [hgdef]; exact Nat.gcd_pos_of_pos_right _ (by omega)
    obtain ⟨A, hA⟩ : g ∣ y ^ q := by rw [hgdef]; exact Nat.gcd_dvd_left _ _
    obtain ⟨B, hB⟩ : g ∣ k := by rw [hgdef]; exact Nat.gcd_dvd_right _ _
    have hApos : 0 < A := by
      rcases Nat.eq_zero_or_pos A with rfl | h
      · rw [Nat.mul_zero] at hA; omega
      · exact h
    have hBpos : 0 < B := by
      rcases Nat.eq_zero_or_pos B with rfl | h
      · rw [Nat.mul_zero] at hB; omega
      · exact h
    have hcop : Nat.Coprime A B := by
      have h := Nat.coprime_div_gcd_div_gcd (m := y ^ q) (n := k) (by rw [hgdef] at hgpos; exact hgpos)
      rw [← hgdef, hA, hB, Nat.mul_div_cancel_left _ hgpos, Nat.mul_div_cancel_left _ hgpos] at h
      exact h
    have hNg : x ^ p = g * (A + B) := by
      rw [Nat.mul_add, ← hA, ← hB]; exact hNY
    -- abc applied to the coprime triple
    have habc' := hABC A B (A + B) hApos hBpos rfl hcop
    -- the radical bound
    have hdvd1 : A * B * (A + B) ∣ y ^ q * k * x ^ p :=
      mul_dvd_mul (mul_dvd_mul ⟨g, hA.trans (Nat.mul_comm _ _)⟩ ⟨g, hB.trans (Nat.mul_comm _ _)⟩)
        ⟨g, hNg.trans (Nat.mul_comm _ _)⟩
    have hrad1 : (∏ r ∈ (A * B * (A + B)).primeFactors, r) ∣
        (∏ r ∈ (y ^ q * k * x ^ p).primeFactors, r) :=
      Finset.prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono hdvd1 (by positivity))
    have hradle : (∏ r ∈ (A * B * (A + B)).primeFactors, r) ≤ y * k * x :=
      Nat.le_of_dvd (by positivity)
        (hrad1.trans (rad_dvd hxpos hypos (by omega) (by omega) (by omega)))
    -- the abc bound in terms of x, y, k
    have hstep1 : (A + B) ^ 10 ≤ C * (y * k * x) ^ 11 :=
      le_trans habc' (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hradle 11))
    have hgle : g ≤ k := Nat.le_of_dvd (by omega) ⟨B, hB⟩
    have hstep2 : x ^ p ≤ k * (A + B) := by
      rw [hNg]; exact Nat.mul_le_mul_right _ hgle
    have hstep3 : (x ^ p) ^ 10 ≤ C * k ^ 21 * (x * y) ^ 11 := by
      calc (x ^ p) ^ 10 ≤ (k * (A + B)) ^ 10 := Nat.pow_le_pow_left hstep2 10
        _ = k ^ 10 * (A + B) ^ 10 := by ring
        _ ≤ k ^ 10 * (C * (y * k * x) ^ 11) := Nat.mul_le_mul_left _ hstep1
        _ = C * k ^ 21 * (x * y) ^ 11 := by ring
    have hsix : (x * y) ^ 6 ≤ (x ^ p) ^ 5 := six_le hx hy hp hq rfl (by omega) h3
    have hstep4 : (x ^ p) ^ 60 ≤ (C * k ^ 21) ^ 6 * (x ^ p) ^ 55 := by
      calc (x ^ p) ^ 60 = ((x ^ p) ^ 10) ^ 6 := by ring
        _ ≤ (C * k ^ 21 * (x * y) ^ 11) ^ 6 := Nat.pow_le_pow_left hstep3 6
        _ = (C * k ^ 21) ^ 6 * ((x * y) ^ 6) ^ 11 := by ring
        _ ≤ (C * k ^ 21) ^ 6 * ((x ^ p) ^ 5) ^ 11 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsix 11)
        _ = (C * k ^ 21) ^ 6 * (x ^ p) ^ 55 := by ring
    have hcancel : (x ^ p) ^ 5 ≤ (C * k ^ 21) ^ 6 := by
      have hpos55 : 0 < (x ^ p) ^ 55 := pow_pos hNpos 55
      refine Nat.le_of_mul_le_mul_right ?_ hpos55
      calc (x ^ p) ^ 5 * (x ^ p) ^ 55 = (x ^ p) ^ 60 := by ring
        _ ≤ (C * k ^ 21) ^ 6 * (x ^ p) ^ 55 := hstep4
    exact le_trans (Nat.le_self_pow (by norm_num) _) hcancel
  -- assemble the box bound
  have hfour : x ≤ (C * k ^ 21) ^ 6 + k + 2 ∧ y ≤ (C * k ^ 21) ^ 6 + k + 2 ∧
      p ≤ (C * k ^ 21) ^ 6 + k + 2 ∧ q ≤ (C * k ^ 21) ^ 6 + k + 2 := by
    have hxN : x ≤ x ^ p := Nat.le_self_pow (n := p) (by omega) x
    have hyN : y ≤ y ^ q := Nat.le_self_pow (n := q) (by omega) y
    have h2p : 2 ^ p ≤ x ^ p := Nat.pow_le_pow_left hx p
    have h2q : 2 ^ q ≤ y ^ q := Nat.pow_le_pow_left hy q
    have hltp : p < 2 ^ p := lt_two_pow p
    have hltq : q < 2 ^ q := lt_two_pow q
    rcases (show 3 ≤ p ∨ 3 ≤ q ∨ (p = 2 ∧ q = 2) from by omega) with h3 | h3 | ⟨hp2, hq2⟩
    · have hN := key (Or.inl h3)
      omega
    · have hN := key (Or.inr h3)
      omega
    · have hxk : x ≤ k := hdiag k x y hk hx hy (by subst hp2; subst hq2; exact heq)
      have hyltx : y < x := by
        by_contra hcon
        push_neg at hcon
        have h := Nat.pow_le_pow_left hcon 2
        subst hp2
        subst hq2
        omega
      omega
  exact ⟨hfour.1, hfour.2.1, hfour.2.2.1, hfour.2.2.2⟩

end OMA.R_oeis_a053289_R1
