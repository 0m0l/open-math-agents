import OMAReductions.R_oeis_a254576_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Reduction oeis-a254576.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R2 of step oeis-a254576.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @El-Mallakh

/-! Split of the equation-level core (step H2 of the merged n-world reduction module
OMAReductions.R_oeis_a254576_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1, PR #234721: no n with
n != 0, Squarefree n, n = 95 mod 96, coprime to 15, omega(n) >= 98, and >= 113 prime
factors > 541 satisfies n + 1 = 3 * phi(n)) by the certificate-forced boundary on
|L| := #{q in n.primeFactors : q > 541}: the bounded branch |L| <= 844 dies by the
density argument, the rigid branch |L| >= 845 is the equation-level core that survives
every density bound. Both hypotheses drop the redundant 113 bound (H2's 845 <= |L|
implies it; H1 never uses it), so each step is strictly stronger than the target branch
it replaces, and main is the 6-line case split. The mathematics lives in the two steps.

== H1 blueprint: the density kill (every ingredient below is banked and kernel-checked) ==
Setup: S = n.primeFactors, A = S.filter (fun q => q <= 541), L = S.filter (541 < .);
phi(n) = prod (q - 1) (phi_eq_prod_pred, banked); P(X) := prod over q in X of (1 - 1/q);
heq forces P(S) = 1/3 + 1/(3n) > 1/3.
1. factor_ge_7 (banked): all factors >= 7, hence A is a subset of smallPrimes97 (the
   97-prime list [7, 541], banked def; the list IS all primes in [7, 541]).
2. pairwise_no_dvd_pred (copy from the merged omega=97 proof, ns OMA.A254576E97):
   distinct q, r in S never satisfy q | r - 1 - forced by heq.
3. Cover: O' := smallPrimes97 minus A satisfies the 14 witness clauses
   (q in O' OR Wq subset O') for q in C := {7,11,13,17,19,31,37,41,47,61,73,97,173,179},
   Wq := {w in smallPrimes97 : q < w and w % q = 1}; a w in Wq and A would give q | w - 1.
4. boost >= B14 (missing lemma #1 - plan verified; NO 2^14 case split in Lean):
   boost(X) := prod over q in X of (q : Rat)/(q - 1) satisfies boost(O') >= B14N/B14D
   for every clause-satisfying O'. Per-clause by_cases (head q in O' / witnesses
   Wq subset O'); heads disjoint from all witness sets (14x14 grid, kernel decide);
   the chosen union is disjoint, so its boost factors; per-clause Nat certificates
   q * prod_{Wq}(w-1) >= (q-1) * prod_{Wq} w (14 decides, max product 36 digits);
   submultiplicativity boost(X)*boost(Y) >= boost(X union Y); and boost(U) = B14N/B14D
   EXACTLY for U = the union of all 14 Wq (49 elements; one 228-digit cross-multiplied
   decide - the omega98_large_cap_cert_B14 pattern). Evidence (exact integers, this
   turn): unsloth-tmp/t279_sync/reconstruct_b14.py (min over ALL 2^14 clause
   assignments == B14N/B14D, diff 0.0, argmin = all-witnesses cover) and
   unsloth-tmp/t283_decomp_verify.py (CHECK1-5 all PASS; constants parsed from the
   banked proof file).
5. P(A) = (M97/R97) * boost(O') since A and O' partition smallPrimes97
   (M97/R97 = m97 = 0.3328120642..., banked defs) >= (M97/R97) * (B14N/B14D).
6. PminU(844) ordering (missing lemma #2 - variable size): for any finset T of primes
   > 541 with T.card <= 844, P(T) >= P844N/P844D (P844N/P844D = the product over the
   844 smallest such primes = 0.7090065485..., literals banked and re-verified exact
   this turn). Template: min_at_96_smallest (merged omega=97 file, line ~195).
   Kernel facts: the 844th smallest prime > 541 is 7457 (the 944th prime overall;
   the next is 7459); membership via a decide over Finset.Icc 547 7457 (6911
   integers - chunk if recursion depth bites) or a generated 844-element list; the
   product comparison cross-multiplied.
7. n >= nmin98 := R97 * 547 (omega >= 98 distinct factors >= 7; same ordering
   machinery as 6; the merged proof carries the R97 version of this step).
8. Kill: P(S) = P(A)*P(L) >= (M97/R97)*(B14N/B14D)*(P844N/P844D) >
   (nmin98 + 1)/(3*nmin98) >= 1/3 + 1/(3n) = P(S) - the strict middle inequality IS
   the banked omega98_large_cap_cert_B14 (decide +kernel, RC=0; relative margin
   6.8e-5 re-verified exact this turn; equivalently P844 exceeds the density cap
   0.7089580226 by 4.85e-5 absolute). Contradiction.

== H2 blueprint: the equation-level wall ==
|L| >= 845. Density saturation is REAL, not an artifact (t82 constructive witness:
A = small97 without {7} plus 845 primes > 547 satisfies every density window
simultaneously; the boost window at |L| = 845 is [B14, ~1.41284]; the UB cover boost
B* <= 1.4245 caps density arguments at 909; the per-factor bound (546/547)^|L| gives
0.2137 at 845 vs the needed >= 0.7090). Banked rigidity filters available to any
attack: mod4_parity (#{q = 3 mod 4} is ODD - kernel-checked, in the skeleton file
proofs/oeis-a254576.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.lean), two_pow_dvd_prod +
phi_eq_prod_pred (2^omega divides phi(n) => n = 3 mod 4), factor_ge_7, and the
pinned-tree facts (desk note 2628375): true-prefix identity D = (prod(S')+1)/(r-1)
with r-1 | prod(S')+1 (finitely branching tree), pair dead-end (q1-3)(q2-3) > 7
kills omega = 3, ratio-jump kill at omega <= 43. Exact landing: 3*prod(q-1) - prod(q)
= 1, width ~1e-2700; congruence content exhausted (per-prime identities collapse to
heq; Giuga congruences automatic). Vectors: (i) exact-integer invariant search over
the finitely branching pinned tree; (ii) pinned-residue counting over L with the
kernel mod-4 parity filter; (iii) a genuinely new equation-level idea.

main: by_cases on |L| <= 844; omega closes the complement (845 <= |L|). The target's
113 bound is redundant: H2 implies it, H1 ignores it.
-/

namespace OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2

/-- Bounded branch (|L| <= 844): the density kill - recipe and banked ingredients in
the header (items 1-8); the two missing lemmas (boost >= B14, PminU(844) ordering) are
proved HERE, inside this step, and the banked omega98_large_cap_cert_B14 closes it. -/
def H1 : Prop := ∀ n : ℕ, n ≠ 0 → Squarefree n → n % 96 = 95 → ¬ 3 ∣ n → ¬ 5 ∣ n →
  98 ≤ n.primeFactors.card →
  (n.primeFactors.filter (fun q => 541 < q)).card ≤ 844 →
  n + 1 ≠ 3 * n.totient

/-- Rigid branch (|L| >= 845): the equation-level core that survives every density
bound (t82: constructive saturation real at |L| = 845; congruence content exhausted).
Attack vectors in the header. Strictly stronger than the target branch (845 <= |L|
implies both 98 <= omega and 113 <= |L|). -/
def H2 : Prop := ∀ n : ℕ, n ≠ 0 → Squarefree n → n % 96 = 95 → ¬ 3 ∣ n → ¬ 5 ∣ n →
  845 ≤ (n.primeFactors.filter (fun q => 541 < q)).card →
  n + 1 ≠ 3 * n.totient

theorem main : H1 → H2 → OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn0 hsq h95 h3 h5 hge98 _
  by_cases hc : (n.primeFactors.filter (fun q => 541 < q)).card ≤ 844
  · exact h1 n hn0 hsq h95 h3 h5 hge98 hc
  · exact h2 n hn0 hsq h95 h3 h5 (by omega)

end OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2
