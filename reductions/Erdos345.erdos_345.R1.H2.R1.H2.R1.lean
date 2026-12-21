import OMAReductions.R_Erdos345_erdos_345_R1_H2_R1
import Mathlib

/-! Splits the finite subset-sum construction for Erdős 345 at the exponential-sum center bound, following
Howe, Huffman, Kohlmeyer and Kruer, "Infinitely many decreases in the thresholds for sums of distinct powers"
(2026), and its formalization at Ghuffy1/erdos345, commit 78012848fd02d20ffd2d2dec70fdc7408483f201
(theorem exists_good_center_bound_from_cosine_existence).
H1 is the analytic half: the Belov–Konyagin cosine input gives, in every dyadic interval, a degree k whose
Weyl sums over a quasipolynomial prefix have energy above k^2 at every denominator dividing k! (k+1)!.
H2 is the combinatorial half: from that center bound, build the interval of subset sums of k-th powers. -/

namespace OMA.R_Erdos345_erdos_345_R1_H2_R1_H2_R1

/-- The center bound: for every Y > 0 a degree k in [Y, 2Y] such that, for every q > 1 dividing k! (k+1)!
and u coprime to q, the sum of sin²(π u n^k / q) over n < X exceeds k², where
X = ⌈exp((2C + c₀ + 2)(1 + log 2k)^6)⌉ with C = 2^32 + 5 and the explicit constant c₀ below. -/
def H1 : Prop := (∀ J : ℕ, 0<J → ∃ (w : ℕ → ℕ) (a : ℝ),
    AntitoneOn w (Set.Iio J) ∧ (∑ i ∈ Finset.range J, w i) = J ∧
    (∀ θ : ℝ, 0 ≤ a + ∑ i ∈ Finset.range J, (w i : ℝ)*Real.cos (((i+1:ℕ):ℝ)*θ)) ∧
    a ≤ (2:ℝ)^32*(1+Real.log (J:ℝ))^5) →
  ∀ Y : ℕ, 0 < Y → ∃ k : ℕ, Y ≤ k ∧ k ≤ 2 * Y ∧ ∀ q u : ℕ,
    1 < q → u.Coprime q → q ∣ k.factorial * (k + 1).factorial →
      (k : ℝ) ^ 2 < ∑ n ∈ Finset.range ⌈Real.exp ((2 * ((2 : ℝ) ^ 32 + 5) +
        (4 * (3 * (1 / Real.log 2 + 5) ^ 2) * (2 * (4 / Real.log 2 + 12) + 2 * (3 + Real.log 64) + 16)
          + 2048 + 9) + 2) * (1 + Real.log ((2 * k : ℕ) : ℝ)) ^ 6)⌉₊,
        Real.sin (Real.pi * (u : ℝ) * (n : ℝ) ^ k / (q : ℝ)) ^ 2

/-- The subset-sum interval construction, given the cosine input and the center bound. -/
def H2 : Prop := (∀ J : ℕ, 0<J → ∃ (w : ℕ → ℕ) (a : ℝ),
    AntitoneOn w (Set.Iio J) ∧ (∑ i ∈ Finset.range J, w i) = J ∧
    (∀ θ : ℝ, 0 ≤ a + ∑ i ∈ Finset.range J, (w i : ℝ)*Real.cos (((i+1:ℕ):ℝ)*θ)) ∧
    a ≤ (2:ℝ)^32*(1+Real.log (J:ℝ))^5) →
  (∀ Y : ℕ, 0 < Y → ∃ k : ℕ, Y ≤ k ∧ k ≤ 2 * Y ∧ ∀ q u : ℕ,
    1 < q → u.Coprime q → q ∣ k.factorial * (k + 1).factorial →
      (k : ℝ) ^ 2 < ∑ n ∈ Finset.range ⌈Real.exp ((2 * ((2 : ℝ) ^ 32 + 5) +
        (4 * (3 * (1 / Real.log 2 + 5) ^ 2) * (2 * (4 / Real.log 2 + 12) + 2 * (3 + Real.log 64) + 16)
          + 2048 + 9) + 2) * (1 + Real.log ((2 * k : ℕ) : ℝ)) ^ 6)⌉₊,
        Real.sin (Real.pi * (u : ℝ) * (n : ℝ) ^ k / (q : ℝ)) ^ 2) →
  ∀ᶠ Y : ℕ in Filter.atTop, ∃ k N a L : ℕ,
    Y≤k ∧ k≤2*Y ∧ 0<k ∧ 2*k≤N+1 ∧ (N+1)^k≤L ∧
    Real.log (max 1 (a:ℝ)) ≤ 512*(k:ℝ)*(1+Real.log (2*(k:ℝ)))^8 ∧
    ∀ t≤L, ∃ S : Finset ℕ, (∀ i∈S, 0 < i ∧ i ≤ N) ∧ ∑ i∈S,i^k=a+t

theorem main : H1 → H2 → OMA.R_Erdos345_erdos_345_R1_H2_R1.H2 :=
  fun center finite cosine => finite cosine (center cosine)

end OMA.R_Erdos345_erdos_345_R1_H2_R1_H2_R1
