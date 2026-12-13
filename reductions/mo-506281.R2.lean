import OMAStatements.S_mo_506281

/-!
# A terminal-prime counting test for an odd-cube witness

Credit: @WahajAB.
Starting with a deficient m that already contains the cube, append a
fresh prime r to the first power. Scan only initial sums of the divisors
of m. Each divisor w gives a pair of explicit endpoints; a rise in the
count of primes not dividing m certifies a witness. No condition on the
location of the cubed prime among the factors, no subset-sum search and
no descent to an unknown smaller witness are required.

This uses the small-divisor observation of YizhiJiao and Hiphex (see
mo-506281.R3). YizhiJiao's earlier excess certificate starts at twice
an odd number and puts the excess below every odd prime factor.
Source: github.com/YizhiJiao/open-math-agents, branch
oma/mo-506281-excess-certificate, reductions/mo-506281.R2.lean,
blob c01296a3fa4c911e800b1cfa8c653dc0b38c7202.

Motivated also by SRestia's 884-core construction, here we allow an
arbitrary core and an arbitrary cumulative divisor cutoff. The appended
prime alone must exceed the excess. We use a prime-count difference
rather than prescribing a prime, an exponent or a residue. Each test
after choosing m is finite.
-/

namespace OMA.R_mo_506281_R2

open Finset

/-- Exact prime-count criterion for crossing a cumulative gap. -/
def H1 : Prop :=
  ∀ m w : ℕ, w ∈ m.divisors →
    let s := ∑ i ∈ m.divisors, i
    let B := ∑ i ∈ m.divisors.filter (· < w), i
    let D := 2*m - s
    let c := fun t : ℕ => ((range (t+1)).filter (fun r => r.Prime ∧ ¬r ∣ m)).card
    s < 2*m →
    (c (max ((s-w)/D) (s/(D+1))) < c ((s-B-1)/D) ↔
      ∃ r h : ℕ, r.Prime ∧ ¬r ∣ m ∧
        (∑ i ∈ (m*r).divisors, i) = 2*(m*r)+h ∧ B < h ∧ h < min w r)

/-- Any prime factor exceeding the excess precludes every abundant proper divisor. -/
def H2 : Prop :=
  ∀ n r : ℕ, r.Prime → r ∣ n → (∑ i ∈ n.divisors, i) < 2*n+r →
    ∀ d ∈ n.properDivisors, ¬ d.Abundant

/-- Search the deficient bases. The cubed prime is already present before extension. -/
def H3 : Prop :=
  ∃ m : ℕ, (∃ p ∈ m.primeFactors, Odd p ∧ p^3 ∣ m) ∧
    let s := ∑ i ∈ m.divisors, i
    let D := 2*m - s
    let c := fun t : ℕ => ((range (t+1)).filter (fun r => r.Prime ∧ ¬r ∣ m)).card
    s < 2*m ∧ ∃ w ∈ m.divisors,
      let B := ∑ i ∈ m.divisors.filter (· < w), i
      c (max ((s-w)/D) (s/(D+1))) < c ((s-B-1)/D)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_506281.main := by
  rintro count small ⟨m, ⟨p, hp, ho, hd⟩, hm, w, hw, hc⟩
  obtain ⟨hprime, _, hn⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨r, h, hr, _, he, hB, hlt⟩ := (count m w hw hm).mp hc
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hlt
  have ha : 0 < h := (Nat.zero_le _).trans_lt hB
  have hsum : (∑ i ∈ (m*r).properDivisors, i) = m*r+h := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at he
    omega
  refine ⟨p, m*r, hprime, ho, Nat.mul_pos (Nat.pos_of_ne_zero hn) hr.pos,
    dvd_mul_of_dvd_left hd r, ⟨show m*r < ∑ i ∈ (m*r).properDivisors, i by omega, ?_⟩, ?_⟩
  · rintro ⟨_, s, hs, hval⟩
    let t := (m*r).properDivisors \ s
    have ht : ∑ i ∈ t, i = h := by
      have ep : (∑ i ∈ t, i) + ∑ i ∈ s, i = ∑ i ∈ (m*r).properDivisors, i := sum_sdiff hs
      omega
    have sub : t ⊆ m.divisors.filter (· < w) := by
      intro i hi
      have le : i ≤ h := ht ▸ single_le_sum (f := fun j => j) (fun _ _ => Nat.zero_le _) hi
      have dvd := (Nat.mem_properDivisors.mp (mem_sdiff.mp hi).1).1
      have pos := Nat.pos_of_dvd_of_pos dvd (Nat.mul_pos (Nat.pos_of_ne_zero hn) hr.pos)
      have co := (hr.coprime_iff_not_dvd.mpr
        (fun e : r ∣ i => (le.trans_lt h₂).not_ge (Nat.le_of_dvd pos e))).symm
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨co.dvd_of_dvd_mul_right dvd, hn⟩,
        le.trans_lt h₁⟩
    apply hB.not_ge
    rw [← ht]
    exact sum_le_sum_of_subset sub
  · exact fun d hdm hweird =>
      small (m*r) r hr (dvd_mul_left _ _) (by omega) d hdm hweird.1

end OMA.R_mo_506281_R2
