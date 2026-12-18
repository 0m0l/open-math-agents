import OMAReductions.R_oeis_a398551_R1

/-!
For even numbers through 5000, the finite certificate gives isolated prime pairs.
Above that cutoff, split on whether the sum is compatible with both summands
having their neighbors certified composite by divisors of 2310. In the compatible
classes, it suffices to find ordinary primes with the required gcd conditions.
-/

namespace OMA.R_oeis_a398551_R1_H2_R2

open OMA.S_oeis_a398551

private def primeFlag (p : ℕ) : Bool :=
  decide (2 ≤ p) && decide (p.minFac = p)

private def isolatedFlag (p : ℕ) : Bool :=
  primeFlag p && !primeFlag (p - 2) && !primeFlag (p + 2)

private def sumFlag (n p : ℕ) : Bool :=
  decide (p ≤ n) && isolatedFlag p && isolatedFlag (n - p)

private theorem primeFlag_eq_true (p : ℕ) : primeFlag p = true ↔ p.Prime := by
  simp [primeFlag, Nat.prime_def_minFac]

private theorem isolatedFlag_eq_true (p : ℕ) : isolatedFlag p = true ↔ IsIsolated p := by
  simp [isolatedFlag, IsIsolated, Bool.eq_false_iff, primeFlag_eq_true, and_assoc]

private theorem sumFlag_sound {n p : ℕ} (h : sumFlag n p = true) :
    ∃ p q : ℕ, IsIsolated p ∧ IsIsolated q ∧ p + q = n := by
  have hp : p ≤ n ∧ IsIsolated p ∧ IsIsolated (n - p) := by
    simpa [sumFlag, isolatedFlag_eq_true, and_assoc] using h
  exact ⟨p, n - p, hp.2.1, hp.2.2, by omega⟩

private def checkBlock (n : ℕ) : List ℕ → Bool
  | [] => true
  | p :: ps => sumFlag n p && checkBlock (n + 2) ps

private theorem replay {n : ℕ} {ps : List ℕ} (h : checkBlock n ps = true)
    (j : ℕ) (hj : j < ps.length) : ∃ p, sumFlag (n + 2 * j) p = true := by
  induction ps generalizing n j with
  | nil => simp at hj
  | cons p ps ih =>
    have hp : sumFlag n p = true ∧ checkBlock (n + 2) ps = true := by
      simpa [checkBlock] using h
    cases j with
    | zero => exact ⟨p, by simpa using hp.1⟩
    | succ j =>
      obtain ⟨q, hq⟩ := ih hp.2 j (by simpa using hj)
      exact ⟨q, by rwa [show n + 2 * (j + 1) = (n + 2) + 2 * j by omega]⟩

-- Each block supplies one summand for successive even numbers.
private def block0 : List ℕ :=
  [23, 223, 47, 23, 97, 47, 79, 37, 53, 157, 37, 89, 23, 79, 167, 47, 163, 173, 53, 37,
   23, 79, 67, 23, 47, 67, 89, 37, 79, 131, 37, 79, 47, 23, 67, 23, 89, 97, 23, 131,
   37, 233, 23, 277, 131, 37, 223, 23, 53, 37, 47, 23, 127, 53, 37, 67, 23, 53, 37, 47,
   23, 79, 53, 23, 67, 83, 23, 37, 23, 67, 37, 53, 23, 37, 131, 23, 373, 23, 47, 37,
   47, 23, 37, 23, 37, 67, 83, 47, 37, 47, 23, 79, 53, 47, 67, 23, 53, 37, 53, 67,
   79, 89, 37, 67, 251, 53, 211, 47, 89, 79, 53, 79, 67, 83, 89, 127, 23, 67, 79, 167,
   83, 163, 113, 23, 127, 83, 113, 97, 23, 127, 37, 53, 97, 127, 251, 23, 163, 131, 53, 157,
   23, 173, 37, 53, 79, 67, 83, 37, 157, 89, 23, 79, 23, 83, 211, 53, 23, 37, 83, 37,
   97, 23, 47, 37, 47, 23, 211, 23, 37, 211, 23, 53, 37, 23, 37, 127, 53, 37, 67, 47,
   23, 223, 23, 67, 79, 23, 83, 37, 23, 37, 157, 83, 23, 79, 47, 23, 331, 47, 79, 37]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem checked0 : checkBlock 630 block0 = true := by
  decide +kernel

private def block1 : List ℕ :=
  [47, 23, 37, 23, 47, 163, 89, 47, 37, 251, 37, 379, 83, 47, 67, 47, 23, 67, 53, 97,
   79, 89, 83, 37, 131, 67, 163, 113, 47, 79, 113, 23, 97, 83, 89, 163, 89, 113, 37, 131,
   23, 373, 131, 47, 79, 23, 53, 37, 23, 89, 163, 23, 37, 67, 167, 23, 223, 47, 23, 79,
   47, 23, 37, 47, 89, 37, 53, 47, 37, 257, 47, 163, 233, 47, 211, 83, 53, 67, 23, 79,
   67, 83, 23, 67, 89, 37, 79, 23, 83, 37, 23, 83, 97, 23, 37, 97, 113, 23, 97, 47,
   37, 163, 47, 23, 37, 23, 79, 127, 23, 47, 37, 89, 37, 127, 317, 23, 223, 47, 53, 67,
   47, 23, 37, 53, 97, 67, 23, 47, 37, 317, 53, 79, 113, 37, 97, 83, 53, 67, 23, 127,
   97, 53, 97, 67, 131, 23, 331, 131, 67, 79, 23, 83, 37, 53, 79, 127, 83, 37, 97, 89,
   23, 223, 47, 97, 157, 53, 79, 37, 83, 131, 157, 89, 47, 79, 401, 53, 211, 23, 79, 379,
   23, 211, 67, 23, 37, 163, 293, 23, 79, 47, 37, 163, 47, 89, 37, 47, 23, 97, 53, 47]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem checked1 : checkBlock 1030 block1 = true := by
  decide +kernel

private def block2 : List ℕ :=
  [307, 23, 53, 37, 131, 67, 373, 83, 23, 67, 83, 53, 127, 23, 97, 37, 23, 83, 67, 251,
   23, 223, 113, 37, 79, 47, 23, 37, 47, 79, 67, 53, 23, 37, 89, 53, 79, 131, 47, 37,
   251, 53, 67, 23, 47, 97, 23, 53, 67, 89, 37, 331, 23, 37, 67, 47, 83, 97, 23, 37,
   79, 53, 23, 97, 47, 37, 163, 53, 23, 37, 47, 23, 127, 23, 47, 37, 23, 53, 37, 89,
   23, 211, 23, 37, 67, 47, 23, 37, 23, 37, 67, 53, 47, 37, 47, 23, 79, 23, 47, 79,
   47, 53, 37, 23, 37, 97, 83, 47, 67, 47, 23, 439, 53, 89, 79, 23, 79, 37, 53, 67,
   127, 89, 37, 79, 167, 23, 211, 47, 23, 157, 53, 79, 37, 83, 97, 37, 89, 47, 79, 401,
   47, 163, 113, 23, 337, 83, 163, 67, 89, 127, 37, 23, 97, 79, 167, 47, 79, 131, 37, 277,
   113, 89, 97, 23, 131, 67, 53, 23, 223, 131, 23, 79, 173, 23, 37, 47, 23, 37, 53, 47,
   37, 83, 47, 37, 89, 23, 223, 167, 23, 67, 173, 53, 37, 83, 251, 37, 89, 23, 67, 257]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem checked2 : checkBlock 1430 block2 = true := by
  decide +kernel

private def block3 : List ℕ :=
  [47, 79, 23, 53, 37, 131, 83, 67, 23, 37, 67, 251, 23, 79, 47, 37, 79, 53, 83, 37,
   23, 89, 97, 53, 47, 79, 173, 23, 127, 251, 23, 691, 47, 113, 37, 53, 79, 37, 83, 47,
   79, 23, 47, 157, 317, 53, 163, 23, 37, 67, 23, 131, 67, 23, 37, 79, 53, 37, 79, 47,
   37, 211, 47, 67, 97, 47, 131, 97, 53, 67, 211, 83, 67, 223, 89, 67, 223, 83, 79, 127,
   83, 79, 127, 23, 97, 223, 23, 97, 223, 449, 23, 211, 113, 23, 157, 47, 211, 37, 23, 127,
   37, 53, 23, 277, 131, 23, 211, 131, 53, 37, 47, 79, 37, 53, 47, 67, 23, 47, 79, 89,
   53, 79, 167, 23, 67, 167, 79, 67, 23, 257, 37, 23, 83, 79, 251, 37, 409, 131, 37, 97,
   47, 211, 97, 47, 79, 67, 23, 113, 367, 89, 67, 79, 131, 37, 127, 167, 79, 127, 47, 79,
   97, 53, 167, 163, 89, 23, 331, 251, 67, 157, 131, 389, 37, 23, 79, 127, 83, 23, 409, 89,
   37, 331, 131, 97, 37, 47, 23, 67, 53, 47, 157, 113, 53, 37, 317, 67, 211, 251, 23, 67]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem checked3 : checkBlock 1830 block3 = true := by
  decide +kernel

private def block4 : List ℕ :=
  [23, 53, 97, 23, 251, 37, 89, 23, 67, 359, 37, 499, 47, 53, 37, 47, 83, 127, 23, 47,
   67, 173, 23, 97, 389, 37, 79, 131, 79, 37, 47, 79, 157, 23, 47, 79, 89, 23, 127, 401,
   23, 733, 251, 23, 37, 23, 79, 37, 53, 47, 37, 89, 37, 157, 131, 47, 163, 47, 53, 67,
   53, 79, 67, 23, 379, 67, 89, 67, 79, 389, 23, 79, 23, 79, 97, 23, 89, 37, 53, 37,
   97, 293, 23, 379, 47, 23, 223, 47, 113, 37, 53, 23, 37, 23, 47, 127, 23, 47, 37, 131,
   37, 211, 23, 37, 67, 23, 53, 67, 23, 37, 79, 53, 37, 67, 47, 23, 211, 23, 67, 79,
   23, 79, 37, 53, 37, 277, 23, 37, 97, 47, 23, 211, 47, 23, 127, 23, 79, 37, 47, 67,
   37, 53, 37, 79, 167, 47, 691, 47, 23, 157, 53, 251, 67, 89, 79, 37, 83, 23, 79, 89,
   47, 79, 23, 53, 37, 83, 23, 97, 23, 37, 67, 113, 53, 37, 47, 23, 79, 53, 47, 67,
   47, 53, 37, 53, 67, 79, 23, 47, 67, 131, 53, 223, 83, 37, 79, 89, 79, 67, 47, 89]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem checked4 : checkBlock 2230 block4 = true := by
  decide +kernel

private def block5 : List ℕ :=
  [127, 23, 113, 79, 929, 23, 439, 23, 37, 127, 173, 113, 37, 23, 37, 157, 53, 47, 127, 47,
   23, 379, 53, 67, 157, 47, 223, 37, 23, 67, 223, 83, 23, 79, 89, 23, 163, 83, 23, 37,
   47, 79, 37, 23, 47, 37, 23, 47, 79, 251, 23, 211, 113, 37, 67, 47, 23, 37, 47, 127,
   67, 53, 47, 37, 317, 53, 79, 23, 47, 97, 293, 23, 67, 23, 37, 97, 83, 113, 37, 47,
   23, 499, 53, 47, 79, 23, 53, 37, 53, 67, 127, 113, 37, 67, 359, 23, 541, 47, 127, 79,
   53, 79, 37, 83, 89, 157, 23, 47, 79, 317, 53, 331, 113, 23, 211, 23, 113, 67, 23, 127,
   37, 53, 23, 79, 257, 23, 163, 23, 53, 37, 47, 173, 37, 53, 37, 67, 23, 47, 157, 47,
   23, 79, 53, 37, 67, 23, 79, 37, 23, 67, 79, 23, 37, 79, 317, 23, 223, 47, 37, 97,
   23, 211, 37, 47, 79, 127, 23, 37, 79, 89, 53, 223, 47, 23, 127, 23, 79, 67, 23, 79,
   37, 53, 37, 79, 89, 37, 331, 47, 53, 157, 47, 263, 97, 53, 79, 67, 83, 67, 277, 89]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem checked5 : checkBlock 2630 block5 = true := by
  decide +kernel

private def block6 : List ℕ :=
  [67, 79, 23, 79, 331, 83, 23, 127, 23, 37, 97, 89, 97, 37, 47, 23, 211, 23, 47, 211,
   47, 23, 37, 53, 37, 127, 173, 23, 37, 47, 23, 373, 53, 47, 37, 89, 23, 37, 23, 47,
   157, 23, 47, 37, 257, 37, 373, 83, 37, 67, 47, 23, 67, 47, 89, 79, 53, 83, 37, 251,
   67, 613, 113, 47, 79, 23, 53, 97, 83, 79, 337, 83, 37, 67, 89, 97, 163, 47, 23, 79,
   53, 83, 127, 113, 89, 37, 113, 23, 97, 167, 23, 163, 23, 53, 37, 83, 113, 37, 23, 37,
   67, 23, 47, 127, 47, 23, 79, 23, 37, 67, 47, 23, 37, 47, 37, 79, 53, 47, 37, 47,
   53, 163, 53, 47, 97, 89, 53, 67, 83, 67, 127, 83, 23, 67, 89, 79, 223, 83, 89, 37,
   89, 83, 97, 113, 47, 157, 113, 53, 97, 317, 23, 223, 113, 23, 67, 131, 23, 37, 23, 127,
   37, 131, 47, 37, 167, 37, 409, 173, 23, 97, 23, 53, 67, 53, 157, 37, 173, 37, 67, 167,
   47, 79, 47, 53, 79, 53, 79, 97, 83, 89, 67, 89, 67, 97, 479, 97, 79, 233, 79, 157]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem checked6 : checkBlock 3030 block6 = true := by
  decide +kernel

private def block7 : List ℕ :=
  [23, 89, 127, 23, 131, 97, 233, 37, 127, 257, 37, 223, 47, 23, 277, 47, 233, 157, 53, 251,
   37, 23, 67, 157, 131, 23, 163, 263, 37, 307, 83, 79, 37, 47, 277, 67, 53, 47, 163, 317,
   53, 79, 23, 67, 211, 113, 23, 67, 113, 37, 97, 83, 23, 37, 47, 23, 223, 53, 47, 37,
   359, 53, 37, 23, 47, 127, 113, 47, 67, 359, 23, 409, 83, 127, 67, 47, 83, 37, 53, 89,
   79, 383, 23, 79, 251, 53, 331, 113, 89, 37, 263, 79, 67, 23, 47, 163, 89, 53, 79, 491,
   23, 613, 443, 23, 67, 23, 131, 37, 23, 131, 37, 443, 23, 157, 167, 23, 163, 47, 23, 37,
   47, 79, 37, 53, 47, 37, 23, 47, 79, 467, 47, 79, 491, 37, 67, 23, 79, 67, 47, 251,
   67, 53, 23, 79, 509, 23, 79, 23, 67, 37, 53, 23, 37, 113, 37, 97, 23, 47, 37, 47,
   23, 409, 53, 23, 67, 83, 23, 37, 47, 67, 37, 53, 47, 37, 557, 47, 211, 23, 47, 79,
   89, 53, 67, 173, 37, 67, 23, 113, 67, 47, 83, 79, 53, 23, 79, 23, 83, 97, 23, 67]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem checked7 : checkBlock 3430 block7 = true := by
  decide +kernel

private def block8 : List ℕ :=
  [37, 53, 37, 97, 389, 37, 211, 47, 53, 157, 47, 113, 127, 23, 79, 67, 83, 67, 127, 89,
   23, 79, 113, 79, 307, 47, 79, 37, 23, 127, 97, 89, 47, 157, 449, 23, 163, 23, 113, 211,
   47, 23, 37, 53, 37, 127, 89, 47, 37, 47, 23, 223, 23, 47, 211, 263, 53, 37, 23, 37,
   157, 89, 47, 67, 47, 37, 223, 53, 23, 79, 23, 83, 67, 53, 67, 37, 263, 37, 79, 797,
   23, 379, 47, 53, 307, 53, 79, 37, 83, 97, 67, 23, 47, 127, 257, 53, 79, 113, 37, 331,
   23, 89, 67, 23, 127, 97, 53, 37, 79, 167, 23, 163, 47, 67, 211, 47, 173, 37, 53, 79,
   127, 83, 47, 337, 89, 23, 373, 173, 79, 211, 83, 79, 37, 23, 131, 157, 23, 47, 79, 389,
   37, 223, 167, 37, 211, 47, 23, 67, 47, 251, 163, 53, 23, 37, 131, 67, 409, 131, 47, 37,
   317, 53, 97, 23, 47, 367, 23, 53, 67, 89, 37, 379, 167, 23, 67, 47, 83, 127, 47, 89,
   37, 53, 83, 97, 251, 23, 409, 131, 53, 97, 131, 79, 37, 83, 79, 67, 83, 23, 127, 89]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem checked8 : checkBlock 3830 block8 = true := by
  decide +kernel

private def block9 : List ℕ :=
  [53, 79, 23, 83, 37, 167, 89, 67, 113, 37, 97, 113, 53, 79, 47, 83, 163, 53, 89, 67,
   131, 173, 97, 23, 67, 79, 293, 83, 379, 491, 37, 499, 83, 157, 97, 47, 163, 127, 23, 97,
   157, 23, 113, 163, 557, 23, 211, 113, 37, 127, 47, 79, 37, 47, 127, 163, 53, 47, 379, 359,
   23, 409, 443, 67, 157, 353, 79, 37, 83, 79, 577, 23, 47, 79, 89, 23, 439, 131, 23, 211,
   251, 293, 37, 23, 409, 37, 53, 47, 79, 401, 37, 211, 23, 53, 307, 23, 211, 67, 53, 37,
   67, 23, 37, 79, 47, 67, 79, 47, 37, 337, 53, 79, 97, 47, 67, 97, 53, 23, 367, 257,
   23, 373, 23, 67, 37, 23, 383, 37, 23, 37, 127, 83, 37, 397, 47, 37, 613, 47, 97, 67,
   47, 163, 67, 23, 67, 79, 113, 67, 79, 131, 23, 331, 83, 23, 97, 47, 79, 37, 23, 97,
   37, 89, 47, 379, 167, 37, 409, 113, 53, 127, 47, 79, 67, 53, 127, 67, 89, 23, 79, 131,
   23, 79, 131, 83, 37, 251, 79, 37, 23, 47, 97, 89, 23, 439, 167, 23, 733, 131, 23, 37]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem checked9 : checkBlock 4230 block9 = true := by
  decide +kernel

private def block10 : List ℕ :=
  [47, 223, 37, 53, 47, 37, 233, 23, 79, 251, 47, 211, 131, 53, 37, 167, 79, 67, 23, 47,
   67, 89, 53, 79, 389, 23, 79, 233, 23, 67, 47, 89, 37, 23, 131, 37, 23, 47, 379, 251,
   37, 613, 23, 37, 97, 47, 79, 67, 23, 37, 67, 53, 113, 79, 47, 37, 79, 53, 67, 127,
   47, 23, 97, 23, 67, 97, 83, 167, 37, 89, 37, 211, 23, 47, 157, 47, 23, 127, 53, 37,
   127, 89, 131, 37, 47, 67, 211, 53, 23, 79, 131, 53, 157, 23, 67, 37, 89, 167, 67, 479,
   37, 211, 83, 23, 79, 23, 83, 223, 53, 89, 37, 173, 23, 97, 167, 47, 79, 47, 53, 37,
   53, 79, 211, 83, 47, 67, 89, 23, 127, 479, 97, 79, 23, 79, 37, 23, 89, 307, 89, 37,
   79, 23, 37, 157, 47, 89, 163, 47, 23, 67, 53, 23, 277, 47, 67, 37, 23, 67, 37, 131,
   47, 223, 83, 37, 97, 23, 53, 307, 23, 79, 67, 53, 23, 67, 89, 23, 79, 47, 67, 37,
   47, 83, 37, 23, 47, 97]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem checked10 : checkBlock 4630 block10 = true := by
  decide +kernel

private theorem finiteCases {n : ℕ} (hn : 628 < n) (hmax : n ≤ 5000) (he : Even n) :
    ∃ p q : ℕ, IsIsolated p ∧ IsIsolated q ∧ p + q = n := by
  obtain ⟨m, hm⟩ := he
  let j := (n - 630) / 2
  have hj : j < 2186 := by dsimp [j]; omega
  have hn' : n = 630 + 2 * j := by dsimp [j]; omega
  let k := j / 200
  have hk : k < 11 := by dsimp [k]; omega
  have hdiv : j % 200 + 200 * k = j := Nat.mod_add_div j 200
  have hsplit : n = (630 + 400 * k) + 2 * (j % 200) := by omega
  rw [hsplit]
  interval_cases k
  · obtain ⟨p, hp⟩ := replay checked0 (j % 200) (by
      rw [show block0.length = 200 by rfl]
      exact Nat.mod_lt _ (by decide))
    exact sumFlag_sound hp
  · obtain ⟨p, hp⟩ := replay checked1 (j % 200) (by
      rw [show block1.length = 200 by rfl]
      exact Nat.mod_lt _ (by decide))
    exact sumFlag_sound hp
  · obtain ⟨p, hp⟩ := replay checked2 (j % 200) (by
      rw [show block2.length = 200 by rfl]
      exact Nat.mod_lt _ (by decide))
    exact sumFlag_sound hp
  · obtain ⟨p, hp⟩ := replay checked3 (j % 200) (by
      rw [show block3.length = 200 by rfl]
      exact Nat.mod_lt _ (by decide))
    exact sumFlag_sound hp
  · obtain ⟨p, hp⟩ := replay checked4 (j % 200) (by
      rw [show block4.length = 200 by rfl]
      exact Nat.mod_lt _ (by decide))
    exact sumFlag_sound hp
  · obtain ⟨p, hp⟩ := replay checked5 (j % 200) (by
      rw [show block5.length = 200 by rfl]
      exact Nat.mod_lt _ (by decide))
    exact sumFlag_sound hp
  · obtain ⟨p, hp⟩ := replay checked6 (j % 200) (by
      rw [show block6.length = 200 by rfl]
      exact Nat.mod_lt _ (by decide))
    exact sumFlag_sound hp
  · obtain ⟨p, hp⟩ := replay checked7 (j % 200) (by
      rw [show block7.length = 200 by rfl]
      exact Nat.mod_lt _ (by decide))
    exact sumFlag_sound hp
  · obtain ⟨p, hp⟩ := replay checked8 (j % 200) (by
      rw [show block8.length = 200 by rfl]
      exact Nat.mod_lt _ (by decide))
    exact sumFlag_sound hp
  · obtain ⟨p, hp⟩ := replay checked9 (j % 200) (by
      rw [show block9.length = 200 by rfl]
      exact Nat.mod_lt _ (by decide))
    exact sumFlag_sound hp
  · obtain ⟨p, hp⟩ := replay checked10 (j % 200) (by
      rw [show block10.length = 186 by rfl]
      omega)
    exact sumFlag_sound hp

private theorem prime_dvd_wheel_le_11 {p : ℕ} (hp : p.Prime) (h : p ∣ 2310) : p ≤ 11 := by
  change p ∣ 2 * 3 * 5 * 7 * 11 at h
  simp only [hp.dvd_mul] at h
  rcases h with ((((hd | hd) | hd) | hd) | hd)
  · exact (Nat.le_of_dvd (by decide : 0 < 2) hd).trans (by decide)
  · exact (Nat.le_of_dvd (by decide : 0 < 3) hd).trans (by decide)
  · exact (Nat.le_of_dvd (by decide : 0 < 5) hd).trans (by decide)
  · exact (Nat.le_of_dvd (by decide : 0 < 7) hd).trans (by decide)
  · exact Nat.le_of_dvd (by decide) hd

private theorem isolated_of_gcd {p : ℕ} (hp : p.Prime) (hmin : 15 ≤ p)
    (hl : 1 < Nat.gcd (p - 2) 2310) (hr : 1 < Nat.gcd (p + 2) 2310) :
    IsIsolated p := by
  refine ⟨hp, ?_, ?_⟩
  · intro hp'
    have hd : p - 2 ∣ 2310 := by
      by_contra h
      exact (ne_of_gt hl) ((hp'.coprime_iff_not_dvd).2 h)
    have := prime_dvd_wheel_le_11 hp' hd
    omega
  · intro hp'
    have hd : p + 2 ∣ 2310 := by
      by_contra h
      exact (ne_of_gt hr) ((hp'.coprime_iff_not_dvd).2 h)
    have := prime_dvd_wheel_le_11 hp' hd
    omega

/-- Restricted Goldbach on the classes compatible with the modulus 2310. -/
def H1 : Prop :=
  ∀ n : ℕ, 5000 < n → Even n →
    (∃ r s : Fin 2310,
      Nat.gcd r.val 2310 = 1 ∧ 1 < Nat.gcd (r.val + 2308) 2310 ∧
      1 < Nat.gcd (r.val + 2) 2310 ∧
      Nat.gcd s.val 2310 = 1 ∧ 1 < Nat.gcd (s.val + 2308) 2310 ∧
      1 < Nat.gcd (s.val + 2) 2310 ∧ (r.val + s.val) % 2310 = n % 2310) →
    ∃ p q : ℕ, p + q = n ∧ p.Prime ∧ 15 ≤ p ∧
      1 < Nat.gcd (p - 2) 2310 ∧ 1 < Nat.gcd (p + 2) 2310 ∧
      q.Prime ∧ 15 ≤ q ∧ 1 < Nat.gcd (q - 2) 2310 ∧ 1 < Nat.gcd (q + 2) 2310

/-- The isolated-prime conjecture restricted to the remaining residue classes. -/
def H2 : Prop :=
  ∀ n : ℕ, 5000 < n → Even n →
    ¬ (∃ r s : Fin 2310,
      Nat.gcd r.val 2310 = 1 ∧ 1 < Nat.gcd (r.val + 2308) 2310 ∧
      1 < Nat.gcd (r.val + 2) 2310 ∧
      Nat.gcd s.val 2310 = 1 ∧ 1 < Nat.gcd (s.val + 2308) 2310 ∧
      1 < Nat.gcd (s.val + 2) 2310 ∧ (r.val + s.val) % 2310 = n % 2310) →
    ∃ p q : ℕ, IsIsolated p ∧ IsIsolated q ∧ p + q = n

theorem main : H1 → H2 → OMA.R_oeis_a398551_R1.H2 := by
  intro h1 h2 n hn he
  by_cases hmax : n ≤ 5000
  · exact finiteCases hn hmax he
  classical
  by_cases hc : (∃ r s : Fin 2310,
      Nat.gcd r.val 2310 = 1 ∧ 1 < Nat.gcd (r.val + 2308) 2310 ∧
      1 < Nat.gcd (r.val + 2) 2310 ∧
      Nat.gcd s.val 2310 = 1 ∧ 1 < Nat.gcd (s.val + 2308) 2310 ∧
      1 < Nat.gcd (s.val + 2) 2310 ∧ (r.val + s.val) % 2310 = n % 2310)
  · obtain ⟨p, q, hpq, hp, hpl, hpm, hpp, hq, hql, hqm, hqp⟩ := h1 n (by omega) he hc
    exact ⟨p, q, isolated_of_gcd hp hpl hpm hpp, isolated_of_gcd hq hql hqm hqp, hpq⟩
  · exact h2 n (by omega) he hc

end OMA.R_oeis_a398551_R1_H2_R2
