import OMAReductions.R_oeis_a066919_R1_H1_R1

/-!
# Large primes in successive divisor sums for OEIS A066919

Suppose n is a positive square and n and σ(n) are both B-smooth.
Then n divides (B!)^(2 B! + 1). The reason is local: if a prime
power p^e occurs exactly in n, the geometric sum through p^e is
odd and divides σ(n). Lifting the exponent for each of its prime
factors bounds this sum by (p^(B!) − 1)(e + 1), forcing e ≤ 2 B! + 1.

Consequently any infinite orbit of squares has a prime above B in
every consecutive pair after an explicit threshold. The remaining
case must satisfy this simultaneously for all B.
-/

namespace OMA.R_oeis_a066919_R1_H1_R1_H2_R1

open OMA.S_oeis_a066919 (sigma)

/-- The length of an odd, smooth geometric sum is bounded independently of its base. -/
def H1 : Prop :=
  ∀ p e B : ℕ, 2 ≤ p → Odd (∑ i ∈ Finset.range (e+1), p^i) →
    (∀ q : ℕ, q.Prime → q ∣ (∑ i ∈ Finset.range (e+1), p^i) → q ≤ B) →
    e ≤ 2 * B.factorial + 1

/-- Extract a long odd geometric divisor of σ(n) whenever the proposed
smooth-number bound fails for a B-smooth square n. -/
def H2 : Prop :=
  ∀ n B M : ℕ, 0 < n → IsSquare n →
    (∀ q : ℕ, q.Prime → q ∣ n → q ≤ B) →
    ¬ n ∣ B.factorial ^ M →
    ∃ p e : ℕ, p.Prime ∧ M < e ∧ Odd (∑ i ∈ Finset.range (e+1), p^i) ∧
      (∑ i ∈ Finset.range (e+1), p^i) ∣ sigma n

/-- Exclude an infinite square orbit with uniform escape from each finite prime set. -/
def H3 : Prop :=
  ∀ r : ℕ, Odd r → 1 < r → ¬ Squarefree r → ¬ IsPrimePow r →
    (∀ k : ℕ, IsSquare (sigma^[k] (r^2))) →
    (∀ B k : ℕ, B.factorial ^ (2 * B.factorial + 1) ≤ k →
      ∃ q : ℕ, q.Prime ∧ B < q ∧ q ∣ sigma^[k] (r^2) * sigma^[k+1] (r^2)) →
    False

theorem main : H1 → H2 → H3 → OMA.R_oeis_a066919_R1_H1_R1.H2 := by
  intro bound extract escape r hr h1 ns np _
  by_contra! hall
  apply escape r hr h1 ns np hall
  let x (i : ℕ) := sigma^[i] (r^2)
  have step (i : ℕ) : x (i+1) = sigma (x i) := Function.iterate_succ_apply' _ _ _
  have growth (i : ℕ) : i + 2 ≤ x i := by
    induction i with
    | zero =>
      change 0+2 ≤ r^2
      nlinarith
    | succ i ih =>
      rw [step]
      have := OMA.R_oeis_a066919_R1.succ_le_sigma (show 1 < x i by omega)
      omega
  intro B k hk
  by_contra! h
  have sm (q : ℕ) (hq : q.Prime) (d : q ∣ x k * x (k+1)) : q ≤ B :=
    le_of_not_gt (fun lt => h q hq lt d)
  have g := growth k
  obtain ⟨p,e,hp,large,odd,d⟩ := extract (x k) B (2 * B.factorial + 1)
    (by omega) (hall k) (fun q hq dvd => sm q hq (dvd_mul_of_dvd_left dvd _))
    (fun dv => by have := Nat.le_of_dvd (by positivity) dv; omega)
  apply (not_le_of_gt large)
  apply bound p e B hp.two_le odd
  intro q hq dvd
  apply sm q hq
  rw [step]
  exact dvd_mul_of_dvd_right (dvd.trans d) _

end OMA.R_oeis_a066919_R1_H1_R1_H2_R1
