import FormalConjectures.ErdosProblems.«1108»
import Mathlib

-- Reduction Erdos1108.erdos_1108.parts.i.R2 of Erdős Problem 1108 — i
-- Credit: @MBimrose
--
-- Splits the target along the *least factorial-base digit* `r` of a sum of distinct factorials.
-- The case `r ≥ 2` with no digit in `(r, 2r)` is DISCHARGED here (it is empty, see
-- `exists_digit_lt_two_mul`), by a Bertrand + `p`-adic argument; the two hypotheses that remain
-- are the case where the digit `1` occurs (`H1`, which contains every `n! + 1` that is a `k`-th
-- power, e.g. Brocard's problem for squares) and the case `r ≥ 2` with a digit in `(r, 2r)`
-- (`H2`).  This is the same shape as the merged split of the square case by quadratic residues
-- modulo `7!`: one part is empty, and the residue part is the open content.
--
-- The `p`-adic and Bertrand lemmas below are the standard ones and are proved here directly, so
-- this file is self-contained and needs no external proof file.
--
-- Each `H` becomes its own step once this file is accepted.  Proving all of them closes the problem.

namespace OMA.R_Erdos1108_erdos_1108_parts_i_R2

/-! ## The discharged case: the digit-gap lemma -/

/-- Bertrand's postulate in the form used below: for `2 ≤ r` there is a prime `p` with
`r/2 < p ≤ r`. -/
theorem exists_prime_half_le (r : ℕ) (hr : 2 ≤ r) :
    ∃ p : ℕ, p.Prime ∧ r < 2 * p ∧ p ≤ r := by
  obtain ⟨p, hpp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (r / 2) (by omega)
  refine ⟨p, hpp, ?_, ?_⟩
  · have hdm : 2 * (r / 2) + r % 2 = r := Nat.div_add_mod r 2
    have hmod : r % 2 < 2 := Nat.mod_lt r (by norm_num)
    omega
  · omega

/-- Legendre: for a prime `p` with `p ≤ r < 2p`, the exponent of `p` in `r!` is `1`. -/
theorem padicValNat_factorial_eq_one {p r : ℕ} (hp : p.Prime)
    (hpr : p ≤ r) (hrp : r < 2 * p) : padicValNat p r.factorial = 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp1 : 1 < p := hp.one_lt
  have hsq : r < p ^ 2 := by
    have h2 : 2 * p ≤ p ^ 2 := by nlinarith [hp.two_le]
    omega
  have hlog : Nat.log p r < 2 := by
    rw [Nat.log_lt_iff_lt_pow hp1 (by omega)]
    exact hsq
  rw [padicValNat_factorial (p := p) (n := r) (b := 2) hlog]
  have hIco : Finset.Ico 1 2 = ({1} : Finset ℕ) := by decide
  rw [hIco, Finset.sum_singleton, pow_one]
  exact Nat.div_eq_of_lt_le (by simpa using hpr) hrp

/-- `p ^ 2 ∣ n!` as soon as `2p ≤ n` (the factors `p` and `2p` are both present). -/
theorem sq_dvd_factorial {p n : ℕ} (hp : p.Prime) (hn : 2 * p ≤ n) : p ^ 2 ∣ n.factorial := by
  have hp2 : 2 ≤ p := hp.two_le
  have hfac : (2 * p).factorial = (2 * p) * (2 * p - 1).factorial := by
    have h := Nat.factorial_succ (2 * p - 1)
    rw [Nat.sub_add_cancel (by omega)] at h
    exact h
  have hdiv1 : p ∣ (2 * p - 1).factorial := Nat.dvd_factorial hp.pos (by omega)
  have hdiv2 : p ∣ 2 * p := ⟨2, by ring⟩
  have hsq : p ^ 2 ∣ (2 * p).factorial := by
    rw [hfac, pow_two]
    exact Nat.mul_dvd_mul hdiv2 hdiv1
  exact dvd_trans hsq (Nat.factorial_dvd_factorial hn)

/-- If `p ≤ r < 2p` (`p` prime) then `p ^ 2 ∤ r!`. -/
theorem not_sq_dvd_factorial {p r : ℕ} (hp : p.Prime)
    (hpr : p ≤ r) (hrp : r < 2 * p) : ¬ p ^ 2 ∣ r.factorial := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hval : padicValNat p r.factorial = 1 := padicValNat_factorial_eq_one hp hpr hrp
  intro h
  have h2 : 2 ≤ padicValNat p r.factorial :=
    (padicValNat_dvd_iff_le (p := p) (a := r.factorial) (n := 2)
      (Nat.factorial_ne_zero r)).mp h
  omega

/-- **The digit-gap lemma.**  Let `a = ∑_{n ∈ S} n!` be a `k`-th power with `k ≥ 2`, all indices
positive, and let `r = min S ≥ 2`.  Then `S` has an element strictly between `r` and `2r`.

Equivalently: **no** `k`-th power (`k ≥ 2`) that is a sum of distinct positive factorials has a
digit set whose least index `r` satisfies `r ≥ 2` and which has no digit in `(r, 2r)`.

Proof.  Take a prime `p` with `r/2 < p ≤ r` (Bertrand).  Then `v_p(r!) = 1`, and `p ∣ i!` for
every `i ∈ S` because `i ≥ r ≥ p`; hence `p ∣ a = m^k`, so `p ∣ m`.  If `S` has no digit in
`(r, 2r)`, then every `i ∈ S` with `i ≠ r` satisfies `2r ≤ i`, so `2p ≤ i` and `p^2 ∣ i!`; hence
`p^2 ∣ a - r!`, while `p^2 ∤ r!`.  So `p^2 ∤ a`, contradicting `p^2 ∣ m^k = a`. -/
theorem exists_digit_lt_two_mul {m k : ℕ} {S : Finset ℕ}
    (hS : ∀ n ∈ S, 0 < n) (hk : 2 ≤ k) (hm : m ^ k = ∑ n ∈ S, n.factorial)
    {r : ℕ} (hrS : r ∈ S) (hmin : ∀ i ∈ S, r ≤ i) (hr2 : 2 ≤ r)
    (hgap : ∀ i ∈ S, i ≤ r ∨ 2 * r ≤ i) : False := by
  obtain ⟨p, hpp, hrp, hpr⟩ := exists_prime_half_le r hr2
  have hp2 : 2 ≤ p := hpp.two_le
  -- `p` divides every summand
  have hpdvd_sum : p ∣ ∑ n ∈ S, n.factorial :=
    Finset.dvd_sum fun i hi => Nat.dvd_factorial hpp.pos (by have := hmin i hi; omega)
  have hpdvd_m : p ∣ m := by
    rw [← hm] at hpdvd_sum
    exact hpp.dvd_of_dvd_pow hpdvd_sum
  have hsq_dvd_m : p ^ 2 ∣ m ^ k := by
    obtain ⟨u, rfl⟩ := hpdvd_m
    rw [mul_pow]
    exact Dvd.dvd.mul_right (Nat.pow_dvd_pow p hk) _
  -- the tail is divisible by `p ^ 2`
  have hsplit : ∑ n ∈ S, n.factorial = r.factorial + ∑ n ∈ S.erase r, n.factorial := by
    have h := Finset.sum_erase_add S (fun n => n.factorial) hrS
    rw [← h, Nat.add_comm]
  have hsq_tail : p ^ 2 ∣ ∑ n ∈ S.erase r, n.factorial :=
    Finset.dvd_sum fun i hi => by
      have hiS : i ∈ S := Finset.mem_of_mem_erase hi
      have hne : i ≠ r := Finset.ne_of_mem_erase hi
      rcases hgap i hiS with h | h
      · exact absurd (le_antisymm h (hmin i hiS)) hne
      · exact sq_dvd_factorial hpp (by have := hmin i hiS; omega)
  -- but `r!` is not, so the whole sum is not
  have hsq_not : ¬ p ^ 2 ∣ ∑ n ∈ S, n.factorial := by
    intro h
    have hmem : p ^ 2 ∣ r.factorial + ∑ n ∈ S.erase r, n.factorial := by
      rw [← hsplit]; exact h
    have hsub := Nat.dvd_sub hmem hsq_tail
    rw [Nat.add_sub_cancel_right] at hsub
    exact not_sq_dvd_factorial hpp hpr hrp hsub
  exact hsq_not (by rw [← hm]; exact hsq_dvd_m)

/-! ## The two hypotheses that remain -/

/-- **H1** (the Brocard-hard half).  Only finitely many `k`-th powers (`k ≥ 2`) among the sums of
distinct positive factorials have a digit set that contains `1`.

For squares this contains every `n! + 1` with `n ≥ 7` (digits `{1, n}`), so `H1` implies that
`n! + 1` is a square only finitely often — Brocard's problem, open since 1876.  It is therefore
*not* the half that one should expect to close cheaply; it is recorded as a hypothesis because the
digit-gap lemma below cannot touch it (`1` is its own least digit and is not `≥ 2`). -/
def H1 : Prop :=
  Set.Finite {a : ℕ | a ∈ Erdos1108.FactorialSums ∧
    ∃ (m k : ℕ), 2 ≤ k ∧ m ^ k = a ∧
      ∃ S : Finset ℕ, (∀ n ∈ S, 0 < n) ∧ 1 ∈ S ∧ a = ∑ n ∈ S, n.factorial}

/-- **H2** (what the digit-gap lemma leaves).  Only finitely many `k`-th powers (`k ≥ 2`) among
the sums of distinct positive factorials have a digit set whose least index `r` is `≥ 2` and which
has a digit in the open interval `(r, 2r)`.

By `exists_digit_lt_two_mul` the extra condition is automatic for `r ≥ 2`, so together with `H1`
this covers every `k`-th power in `FactorialSums`; what is left open is exactly the `p`-adic
content of the digits above the first gap. -/
def H2 : Prop :=
  Set.Finite {a : ℕ | a ∈ Erdos1108.FactorialSums ∧
    ∃ (m k : ℕ), 2 ≤ k ∧ m ^ k = a ∧
      ∃ S : Finset ℕ, (∀ n ∈ S, 0 < n) ∧
        (∃ r ∈ S, (∀ i ∈ S, r ≤ i) ∧ ∃ s ∈ S, r < s ∧ s < 2 * r) ∧
        a = ∑ n ∈ S, n.factorial}

/-- Every `k`-th power in `FactorialSums` (`k ≥ 2`) is either counted by `H1` (its digit set
contains `1`) or by `H2` (its least digit is `≥ 2`, and then `exists_digit_lt_two_mul` supplies a
digit in `(r, 2r)`); the remaining value is `0`, from the empty digit set. -/
theorem main : H1 → H2 → type_of% @Erdos1108.erdos_1108.parts.i := by
  intro h1 h2 k hk
  refine Set.Finite.subset ((Set.finite_singleton (0 : ℕ)).union (h1.union h2)) ?_
  rintro a ⟨⟨S, hS, rfl⟩, m, hm⟩
  rcases S.eq_empty_or_nonempty with h0 | hne
  · left
    simp [h0]
  · right
    by_cases h1in : 1 ∈ S
    · left
      exact ⟨⟨S, hS, rfl⟩, m, k, hk, hm, S, hS, h1in, rfl⟩
    · right
      have hr2 : 2 ≤ S.min' hne := by
        have hpos := hS (S.min' hne) (Finset.min'_mem S hne)
        have hne1 : S.min' hne ≠ 1 := fun h => h1in (h ▸ Finset.min'_mem S hne)
        omega
      have hex : ∃ s ∈ S, S.min' hne < s ∧ s < 2 * (S.min' hne) := by
        by_contra hc
        push_neg at hc
        refine exists_digit_lt_two_mul hS hk hm (Finset.min'_mem S hne)
          (fun i hi => Finset.min'_le S i hi) hr2 (fun i hi => ?_)
        rcases Nat.lt_or_ge i (2 * (S.min' hne)) with h | h
        · rcases Nat.lt_or_ge (S.min' hne) i with hlt | hle
          · have hge := (hc i hi) hlt
            omega
          · exact Or.inl hle
        · exact Or.inr h
      obtain ⟨s, hsS, hrs, hs2r⟩ := hex
      refine ⟨⟨S, hS, rfl⟩, m, k, hk, hm, S, hS, ?_, rfl⟩
      exact ⟨S.min' hne, Finset.min'_mem S hne, fun i hi => Finset.min'_le S i hi,
        s, hsS, hrs, hs2r⟩

end OMA.R_Erdos1108_erdos_1108_parts_i_R2
