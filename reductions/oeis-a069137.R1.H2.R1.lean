import OMAReductions.R_oeis_a069137_R1

/-!
# Reduce the six-cubes obstruction descent by a finite local sieve

Credit: @Deldor14 (Codex). Target: oeis-a069137.R1.H2.
The parent reduction introduced the bounded residual and its obstruction count.
Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a069137.R1.lean

The first step constructs a seed avoiding any eligible finite collection T of
primes equal to 11 modulo 12. A companion proof uses a Stepanov character-sum
bound on affine progressions, a cubic residue mask, and Chebyshev estimates.
The second step retains the original exchange only for obstruction ranks k
such that for every eligible T there exist k distinct primes 3 mod 4 outside
T whose product d satisfies 100 d^3 ≤ n^2. The output of the exchange is
unrestricted. When the test fails, the seed itself gives a smaller rank.
-/

namespace OMA.R_oeis_a069137_R1_H2_R1
open Finset

private theorem product_bound {n p a v m : ℕ}
    (eq : n=4*p^3+a^3+v^3+6*p*m) (bound : m ≤ p^2) {s : ℕ} (le : s ≤ m) :
    100*s^3 ≤ n^2 := by
  have pm := Nat.mul_le_mul_left p bound
  have ps := Nat.mul_le_mul_left p le
  have l : 10*p*s ≤ n := by nlinarith only [eq,pm,ps,Nat.zero_le (a^3),Nat.zero_le (v^3)]
  have l2 := Nat.pow_le_pow_left l 2
  have s3 := Nat.mul_le_mul_right (s^2) (le_trans le bound)
  nlinarith only [l2,s3]

/-- Finite local exclusions for a bounded two-cube residual, with explicit threshold. -/
def H1 : Prop := ∀ T : Finset ℕ, (∀ q ∈ T, Nat.Prime q ∧ q%12=11) →
  ∀ n : ℕ, 800*(max (10^12) ((8000000*(6*∏ q ∈ T,q)+800)^2))^3 < n →
  ∃ p a v m : ℕ, n=4*p^3+a^3+v^3+6*p*m ∧ m ≤ p^2 ∧ ∀ q ∈ T, ¬ q ∣ m

/-- Descend only when the rank survives every eligible prime-product test. -/
def H2 : Prop := ∃ B : ℕ, ∀ n : ℕ, B<n → ∀ p a v m : ℕ,
  n=4*p^3+a^3+v^3+6*p*m → m ≤ p^2 →
  let bad := fun s : ℕ => s.primeFactors.filter fun q => q%4=3 ∧ ¬ Even (padicValNat q s)
  (bad m).Nonempty →
  (∀ T : Finset ℕ, (∀ q ∈ T, Nat.Prime q ∧ q%12=11) →
    800*(max (10^12) ((8000000*(6*∏ q ∈ T,q)+800)^2))^3 < n →
    ∃ S : Finset ℕ, S.card=(bad m).card ∧ (∀ q ∈ S, q.Prime ∧ q%4=3 ∧ q∉T) ∧
      100*(∏ q ∈ S,q)^3 ≤ n^2) →
  ∃ P A V M : ℕ, n=4*P^3+A^3+V^3+6*P*M ∧ M ≤ P^2 ∧
    (bad M).card < (bad m).card

theorem main : H1 → H2 → OMA.R_oeis_a069137_R1.H2 := by
  classical
  rintro seed ⟨B,h⟩
  refine ⟨B,fun n hn p a v m eq bound obs => ?_⟩
  let bad := fun s : ℕ => s.primeFactors.filter fun q => q%4=3 ∧ ¬ Even (padicValNat q s)
  change (bad m).Nonempty at obs
  by_contra noExchange
  apply noExchange
  apply h n hn p a v m eq bound obs
  intro T primes large
  obtain ⟨P,A,V,M,good,small,clean⟩ := seed T primes n large
  have hsize : (bad m).card ≤ (bad M).card :=
    le_of_not_gt (fun smaller => noExchange ⟨P,A,V,M,good,small,smaller⟩)
  obtain ⟨S,sub,card⟩ := Finset.exists_subset_card_eq hsize
  have factors : ∀ q ∈ S, q ∈ M.primeFactors :=
    fun q hq => (Finset.mem_filter.mp (sub hq)).1
  have classes : ∀ q ∈ S, q.Prime ∧ q%4=3 ∧ q∉T := by
    intro q hq
    have mem := factors q hq
    exact ⟨Nat.prime_of_mem_primeFactors mem,(Finset.mem_filter.mp (sub hq)).2.1,
      fun hqT => clean q hqT (Nat.dvd_of_mem_primeFactors mem)⟩
  have divides := Finset.prod_primes_dvd M (fun q hq => (classes q hq).1.prime)
    (fun q hq => Nat.dvd_of_mem_primeFactors (factors q hq))
  have nz : 0 < M := by
    obtain ⟨q,hq⟩ := Finset.card_pos.mp (lt_of_lt_of_le (Finset.card_pos.mpr obs) hsize)
    exact Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq).1).2.2
  exact ⟨S,card,classes,product_bound good small (Nat.le_of_dvd nz divides)⟩

end OMA.R_oeis_a069137_R1_H2_R1
