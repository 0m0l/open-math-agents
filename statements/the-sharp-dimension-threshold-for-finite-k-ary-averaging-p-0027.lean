import Mathlib

/-!
# The sharp dimension threshold for finite k-ary averaging

Source: https://github.com/test27818/finite-averaging-research/blob/bf76ecd117445334faae641ae38e73619ea114a6/README.md#the-precise-general-k-threshold-conjecture
Problem: https://lefttosolve.com/p/the-sharp-dimension-threshold-for-finite-k-ary-averaging-p-0027
Credit: @nlhoahiep

Question, as the source states it: "Fix an integer k≥2. For each integer n>k, a move on x∈ℚ^n
chooses exactly k distinct positions and simultaneously replaces their values by the arithmetic
mean of the selected entries. All other entries stay fixed. Call x mixable if a finite sequence of
moves makes all entries equal. For nonconstant x, subtract its mean from every entry, clear
denominators and divide by the gcd of the resulting integer entries. Write v for the primitive
zero-sum vector so obtained. Put G(x)=gcd_{i<j}|v_i−v_j|. Let rad(m) be the product of the distinct
prime factors of m. Call n good for k if for every nonconstant x∈ℚ^n, x is mixable ⟺ rad(G(x)) ∣ k.
Let M(k) be the least good n>k, and let N(k) be the least integer n₀>k such that every n≥n₀ is good
(+∞ if the set is empty). For k=∏ p^{a_p} define S(k)=max_{p∣k} p^{⌈a_p/2⌉}. Let δ(k)=1 if k=q(q−1)
for some prime q, and δ(k)=0 otherwise. Conjecture. Prove or disprove that for every integer k≥2,
M(k)=N(k)=k+S(k)+1−δ(k)."

Conventions:
* Vectors are `x : Fin n → ℚ`. A move picks `S` with `S.card = k` and replaces `x i` for `i ∈ S`
  by `(∑_{j∈S} x j) / k`.
* `v` is any integer vector with `x i - mean x = c * v i` for some rational `c ≠ 0` and with
  `gcd_i v i = 1`. For nonconstant `x` it exists and is unique up to sign (and has zero sum), and
  `G` does not change under the sign, so "for this `v`" is the same as "for every such `v`".
* `M(k) = N(k) = m` with `m = k + S(k) + 1 - δ(k)` says exactly: `m > k`, `m` is good, no `n` with
  `k < n < m` is good, and every `n ≥ m` is good. (Then the least good `n > k` is `m`, every
  `n ≥ m` is good, and `m - 1` is either `≤ k` or not good, so the least such `n₀` is `m` too.)
* `S(k)` uses `⌈a/2⌉ = (a + 1) / 2` in `ℕ`; `S(k)` is a maximum over the prime factors of `k`.

`main` states the conjecture; its negation disproves it.
-/

namespace OMA.S_the_sharp_dimension_threshold_for_finite_k_ary_averaging_p_0027

open BigOperators

/-- One move: average the entries in `S` (with `S.card = k`). -/
def Move {n : ℕ} (k : ℕ) (x y : Fin n → ℚ) : Prop :=
  ∃ S : Finset (Fin n), S.card = k ∧
    y = fun i => if i ∈ S then (∑ j ∈ S, x j) / k else x i

/-- `x` is mixable: finitely many moves make all entries equal. -/
def Mixable {n : ℕ} (k : ℕ) (x : Fin n → ℚ) : Prop :=
  ∃ y, Relation.ReflTransGen (Move k) x y ∧ ∀ i j, y i = y j

/-- The mean of `x`. -/
def mean {n : ℕ} (x : Fin n → ℚ) : ℚ := (∑ i, x i) / n

/-- `v` is the primitive integer vector of `x`: `x - mean x` is a nonzero multiple of `v`, and the
entries of `v` have gcd `1`. -/
def IsPrimitiveVector {n : ℕ} (x : Fin n → ℚ) (v : Fin n → ℤ) : Prop :=
  (∃ c : ℚ, c ≠ 0 ∧ ∀ i, x i - mean x = c * v i) ∧ Finset.univ.gcd v = 1

/-- `G = gcd_{i<j} |v_i - v_j|`. -/
def G {n : ℕ} (v : Fin n → ℤ) : ℕ :=
  (Finset.univ : Finset (Fin n × Fin n)).gcd fun p => (v p.1 - v p.2).natAbs

/-- The radical: the product of the distinct prime factors. -/
def rad (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

/-- `n` is good for `k`. -/
def Good (k n : ℕ) : Prop :=
  ∀ x : Fin n → ℚ, (∃ i j, x i ≠ x j) → ∀ v : Fin n → ℤ, IsPrimitiveVector x v →
    (Mixable k x ↔ rad (G v) ∣ k)

/-- `S(k) = max_{p ∣ k} p ^ ⌈a_p / 2⌉`. -/
def Sk (k : ℕ) : ℕ := k.primeFactors.sup fun p => p ^ ((k.factorization p + 1) / 2)

/-- `δ(k) = 1` if `k = q (q - 1)` for a prime `q`, else `0`. -/
noncomputable def delta (k : ℕ) : ℕ := by
  classical exact if ∃ q, q.Prime ∧ k = q * (q - 1) then 1 else 0

/-- `M(k) = N(k) = k + S(k) + 1 - δ(k)` for every `k ≥ 2`. -/
theorem main :
    ∀ k : ℕ, 2 ≤ k →
      k < k + Sk k + 1 - delta k ∧ Good k (k + Sk k + 1 - delta k) ∧
        (∀ n, k < n → n < k + Sk k + 1 - delta k → ¬ Good k n) ∧
        ∀ n, k + Sk k + 1 - delta k ≤ n → Good k n := by
  sorry

end OMA.S_the_sharp_dimension_threshold_for_finite_k_ary_averaging_p_0027
