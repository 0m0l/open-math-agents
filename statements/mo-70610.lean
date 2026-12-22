import Mathlib

-- Credit: @tempico

/-!
# mo-70610: hash families and inner products above the expectation

Source: https://mathoverflow.net/questions/70610 (Guy Adini, Jul 18 2011, CC BY-SA 3.0),
mirrored at https://lefttosolve.com/api/problems/mo-70610. The thread has no answers.

The question. The asker works on derandomizing linear threshold functions and asks: is
there a small (polynomial rather than exponential) family of hash functions from [k] to
[n], with k much smaller than n (say k = n^ε), such that for every vector v in R^n a
constant fraction of the family has inner product with the associated hypercube vector
above the expectation? The hypercube vector of a hash h is the vector in {±1}^n with +1
in every bucket that some coordinate of [k] is mapped into, and -1 elsewhere; the
expectation is the mean of the inner products over the family.

The negative answer. The thread has no answers, but the question has a crisp negative
answer in the asker's own regime, and this file pins it. For every family of hash
functions - of any size, even exponential - and every k < n, there is a single
coordinate j such that for every positive constant C the scaled coordinate vector
C e_j has at most a k/n fraction of the family above the expectation. In the asker's
regime k = n^ε this fraction is n^(ε-1), which tends to 0, so no constant fraction is
possible for any family whatsoever: the hoped-for guarantee fails.

The argument in one line: for the witness vector, being above the mean says exactly
that the hash function hits the coordinate j, so the fraction above the mean is the hit
probability p_j of j; and the sum of the p_j over all j is at most k by the union bound
over the k inputs (each input of each hash lands in a single bucket), so some j has
p_j ≤ k/n.

FORMALIZATION NOTES.

* Regime. The source asks for k much smaller than n, with k = n^ε; we pin the exact
hypothesis k < n. It is load-bearing against the trivial reading: for k at least n the
bound k/n is at least 1 and holds for every family, since the fraction above the mean
never exceeds 1, so the statement would degenerate. With k < n the bound is strictly
below 1 and carries the refutation: k = n^ε gives a fraction of n^(ε-1) tending to 0.

* The family. A family is a finite nonempty type ι of hash functions with the uniform
choice; H i is the i-th hash function. No cardinality restriction is imposed, which
makes the negative result as strong as it can be: even ι the type of all functions
from [k] to [n] fails. The type is required nonempty, since an empty family has no
constant fraction above any expectation; this keeps the mean a genuine average. The
size of the family plays no role in the argument, so smallness is not a parameter.

* Hypercube vector. `bucketVec h` puts +1 exactly on the image of h (`Finset.image`)
and -1 elsewhere: the source's binary-hypercube reading of the result of a hash.

* Above the expectation. Strict inequality, as the source asks: an inner product above
the expectation means strictly above the family mean of the inner products.

* The witness. The refuting vector is a single scaled coordinate, C times e_j for a
fixed j, for every C > 0. Positive multiples preserve being above the mean, so the
statement quantifies over all C > 0 to document that the failure is not an artifact of
scaling. The restriction to positive C is essential: a negative multiple reverses the
event (above the mean becomes below the mean), the fraction becomes at least 1 - k/n,
and the statement would be false.

* Sharpness. The bound k/n cannot be improved: with n = 2, k = 1 and the two-hash
family {constant 0, constant 1}, the fraction above the mean for e_0 is exactly
1/2 = k/n. The asker cannot hope for any fraction above k/n, let alone a constant one.

* The positive companion (does k of the order of n suffice?) is not pinned by the
source - the thread has no answers - and is deliberately left out.

Degenerate cases checked (adversarial witness hunt against the source question).

* k = 0: no inputs, the hypercube vector is identically -1, every inner product with
the witness equals the mean, the fraction above the mean is 0 = k/n. Consistent, and
the bound is tight at 0.

* k = n: excluded by the hypothesis; without it the bound of at least 1 would be
trivially true (the fraction above the mean is always at most 1), which is why k < n
is the pinned regime.

* A one-hash family: the sole inner product is the mean, so the fraction above the
mean is 0 for every v; the bound holds. The content of the refutation is for larger
families, which the statement covers as well.

* v = 0: every inner product is 0, equal to the mean; the fraction above the mean is
0. Consistent; the witness is a nonzero coordinate vector instead.

* C > 0 pinned: for C < 0 the event reverses membership and the statement would be
false; C = 0 reduces to v = 0. The hypothesis 0 < C is load-bearing, not decoration.

* Trivially false hunt: no choice of degenerate parameters falsifies the claim; the
union-bound argument covers every family and every k < n, and the sharpness example
above shows the bound is attained, so the statement is neither false nor accidentally
weak.
-/

namespace OMA.S_mo_70610

/-- The hypercube vector of a hash function `h : Fin k → Fin n`: +1 on the buckets hit
by `h` (the image of `h`), -1 on the buckets missed. This is the vector in {±1}^n the
source associates to the result of a hash function. -/
def bucketVec {k n : ℕ} (h : Fin k → Fin n) : Fin n → ℝ :=
  fun j => if j ∈ Finset.image h Finset.univ then 1 else -1

/-- The inner product of a hypercube vector with a test vector: `∑ j, χ j * v j`. -/
def ip {n : ℕ} (χ v : Fin n → ℝ) : ℝ :=
  ∑ j, χ j * v j

/-- The family expectation of the inner product: the mean over the finite nonempty
family of hash functions. -/
noncomputable def meanIp {n k : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (H : ι → Fin k → Fin n) (v : Fin n → ℝ) : ℝ :=
  (∑ i, ip (bucketVec (H i)) v) / (Fintype.card ι : ℝ)

/-- The source's event: the hash function `H i` has inner product with `v` strictly
above the family expectation. -/
def aboveMean {n k : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (H : ι → Fin k → Fin n) (v : Fin n → ℝ) (i : ι) : Prop :=
  ip (bucketVec (H i)) v > meanIp H v

open Classical in
/-- The fraction of the family whose inner product with `v` is above the expectation:
the asker's quantity, the fraction of hash functions landing above the mean. -/
noncomputable def fracAbove {n k : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (H : ι → Fin k → Fin n) (v : Fin n → ℝ) : ℝ :=
  ((Finset.univ.filter (fun i => aboveMean H v i)).card : ℝ) / (Fintype.card ι : ℝ)

/-- The scaled coordinate vector `C • e_j`: `C` on the single coordinate `j` and `0`
elsewhere. -/
def coord {n : ℕ} (j : Fin n) (C : ℝ) : Fin n → ℝ :=
  fun j' => if j' = j then C else 0

/-- The pinned negative answer to the source question: for every k < n and every
nonempty finite family of hash functions from [k] to [n], of arbitrary size, there is
a coordinate j such that for every positive constant C, the fraction of the family
whose inner product with the scaled coordinate vector C e_j is above the family
expectation is at most k/n. In the source's regime k = n^ε (ε < 1) this fraction is
n^(ε-1), which tends to 0, so no family whatsoever gives a constant fraction above the
expectation for every vector: the hoped-for guarantee is impossible. -/
theorem main :
    ∀ (n k : ℕ), k < n →
      ∀ (ι : Type*) [Fintype ι] [Nonempty ι] (H : ι → Fin k → Fin n),
        ∃ j : Fin n, ∀ C : ℝ, 0 < C → fracAbove H (coord j C) ≤ (k : ℝ) / (n : ℝ) := by
  sorry

end OMA.S_mo_70610
