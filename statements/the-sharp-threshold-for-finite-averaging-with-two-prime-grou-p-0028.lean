import Mathlib

/-!
# The sharp threshold for finite averaging with two prime group sizes

Source: https://arxiv.org/abs/1706.02540
Credit: @nlhoahiep

Conjecture, as the problem states it: "Let p < q be primes. Start with a vector x ∈ ℚ^n, where
n ≥ 2. At each step choose a set of either p or q distinct positions and replace all the selected
entries simultaneously by their arithmetic mean. All other positions stay fixed. Call x mixable if
some finite sequence of moves makes every entry equal to the original mean. […] For nonconstant x,
subtract its mean, clear denominators and divide the resulting integer vector by the gcd of its
entries. Write v for this primitive zero-sum vector and set G(x) = gcd_{1≤i<j≤n} |v_i − v_j|. Call
x admissible if every prime factor of G(x) belongs to {p, q}. Constant inputs are admissible and
already equal. Let N(p,q) be the least integer n₀ ≥ 2 such that for every n ≥ n₀, every admissible
vector in ℚ^n is mixable. Set N(p,q) = +∞ if no such integer exists. Write ω(m) for the number of
distinct prime factors of m. Define C(p) = 1 + max({p} ∪ {m ∈ ℤ : p+2 ≤ m ≤ 2p, ω(m) > m − p}).
Conjecture. Prove or disprove that for every pair of distinct odd primes p < q,
N(p,q) = max{C(p), min(q+2, 2p+1)}."

Conventions:
* Vectors in `ℚ^n` are `Fin n → ℚ`. A move picks a `Finset` of `p` or `q` positions (so it needs
  `n ≥ p`); `Mixable` is reachability of the constant vector at the original mean by finitely many
  moves (`Relation.ReflTransGen`).
* For nonconstant `x`, the primitive zero-sum vector `v` is characterised as an integer vector with
  coprime entries and `x − mean = c • v` for a rational `c > 0` (it is then unique). `Admissible`
  asks that every prime factor of `G(v)` be `p` or `q`, for this `v`.
* `GoodFrom p q n₀` says every admissible vector of every length `n ≥ n₀` is mixable. It is
  monotone in `n₀`, so `N(p,q) = M` for an integer `M ≥ 3` exactly when `GoodFrom p q M` holds and
  `GoodFrom p q (M − 1)` fails (if no `n₀` works, `GoodFrom p q M` fails). Here
  `M = max(C(p), min(q+2, 2p+1)) ≥ p + 1 ≥ 4`.

`main` states the conjecture. Its negation disproves it.
-/

namespace OMA.S_the_sharp_threshold_for_finite_averaging_with_two_prime_grou_p_0028

/-- The arithmetic mean of a vector. -/
def mean {n : ℕ} (x : Fin n → ℚ) : ℚ := (∑ i, x i) / n

/-- One move: replace the entries in `s` (of size `p` or `q`) by their mean. -/
def Step (p q : ℕ) {n : ℕ} (x y : Fin n → ℚ) : Prop :=
  ∃ s : Finset (Fin n), (s.card = p ∨ s.card = q) ∧
    ∀ i, y i = if i ∈ s then (∑ j ∈ s, x j) / s.card else x i

/-- `x` is mixable: finitely many moves make every entry equal to the original mean. -/
def Mixable (p q : ℕ) {n : ℕ} (x : Fin n → ℚ) : Prop :=
  Relation.ReflTransGen (Step p q) x (fun _ => mean x)

/-- `v` is the primitive zero-sum integer vector of `x`. -/
def IsPrimitiveShape {n : ℕ} (x : Fin n → ℚ) (v : Fin n → ℤ) : Prop :=
  Finset.univ.gcd (fun i => (v i).natAbs) = 1 ∧
    ∃ c : ℚ, 0 < c ∧ ∀ i, x i - mean x = c * v i

/-- `G = gcd_{i<j} |v_i − v_j|`. -/
def G {n : ℕ} (v : Fin n → ℤ) : ℕ :=
  (Finset.univ : Finset (Fin n × Fin n)).gcd fun ij => (v ij.1 - v ij.2).natAbs

/-- `x` is admissible: constant, or every prime factor of `G(x)` is `p` or `q`. -/
def Admissible (p q : ℕ) {n : ℕ} (x : Fin n → ℚ) : Prop :=
  (∀ i j, x i = x j) ∨
    ∀ v, IsPrimitiveShape x v → ∀ r : ℕ, r.Prime → r ∣ G v → r = p ∨ r = q

/-- Every admissible vector of every length `n ≥ n₀` is mixable. -/
def GoodFrom (p q n₀ : ℕ) : Prop :=
  ∀ n, n₀ ≤ n → ∀ x : Fin n → ℚ, Admissible p q x → Mixable p q x

/-- `C(p) = 1 + max({p} ∪ {m : p+2 ≤ m ≤ 2p, ω(m) > m − p})`. -/
def C (p : ℕ) : ℕ :=
  1 + (insert p ((Finset.Icc (p + 2) (2 * p)).filter fun m => m - p < m.primeFactors.card)).sup id

/-- The conjectured value `max{C(p), min(q+2, 2p+1)}`. -/
def M (p q : ℕ) : ℕ := max (C p) (min (q + 2) (2 * p + 1))

/-- The conjecture: `N(p,q) = max{C(p), min(q+2, 2p+1)}` for distinct odd primes `p < q`. -/
theorem main : ∀ p q : ℕ, p.Prime → q.Prime → Odd p → Odd q → p < q →
    GoodFrom p q (M p q) ∧ ¬ GoodFrom p q (M p q - 1) := by
  sorry

end OMA.S_the_sharp_threshold_for_finite_averaging_with_two_prime_grou_p_0028
