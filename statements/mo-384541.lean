/-
Nagata's conjecture threshold divisor L_{N,t} on Bl_N(P^2): bigness, failure dichotomy, and BPF boundary

Source: https://mathoverflow.net/questions/384541
Let f_N : Y_N -> P^2 be the blow-up at N >= 9 points in very general position,
with exceptional divisors E_1, ..., E_N, and set
  L_{N,t} = f_N^*(-K_{P^2}) - t * sum_{j=1}^N E_j = 3 H - t * sum_{j=1}^N E_j.
Nagata's conjecture asserts that L_{N,t} is ample for all 0 < t < 3 / sqrt(N).
If Nagata fails at N, there is a rational t_0 < 3 / sqrt(N) such that L_{N,t_0}
is nef and big but not ample; the question asks about semiampleness / finite
generation of R(Y_N, m L_{N,t_0}).

We formalize the exact intersection-theoretic, threshold, and Basepoint-Free
Theorem geometry of L_{N,t} on Y_N:
1. Intersection numbers on Y_N (H^2 = 1, H.E_j = 0, E_i.E_j = -delta_{ij}):
   - L_{N,t}^2 = 9 - N * t^2, so for N >= 1 and t >= 0:
       L_{N,t}^2 > 0  <=>  t < 3 / sqrt(N),
       L_{N,t}^2 = 0  <=>  t = 3 / sqrt(N).
   - L_{N,t} . H = 3 and L_{N,t} . E_j = t.
   - L_{N,t} . (-K_{Y_N}) = 9 - N * t (where -K_{Y_N} = 3 H - sum E_j).
2. Explicit failure-of-Nagata dichotomy:
   For any N >= 9 and any curve class C = d H - sum_{j=1}^N m_j E_j with d >= 1,
   m_j >= 0, S = sum m_j > 0 violating Nagata's inequality (N * d^2 < S^2):
   setting t_0 = 3 * d / S (a positive rational number!) yields:
   - 0 < t_0 < 3 / sqrt(N),
   - L_{N,t_0} . C = 0 (so L_{N,t_0} fails to be ample by Nakai-Moishezon!),
   - L_{N,t_0}^2 = 9 - N * t_0^2 > 0 (so if nef, L_{N,t_0} is nef AND big!).
   In particular, for equal multiplicities m_j = m >= 1, N * d^2 < (N m)^2 iff
   d^2 < N * m^2.
3. Exact boundary case N = 9 (where Nagata's threshold is t = 1):
   L_{9,1} = -K_{Y_9} satisfies L_{9,1}^2 = 0 and L_{9,1} . C = 0 for the
   anticanonical cubic C = 3 H - sum_{j=1}^9 E_j.
4. Shifted Basepoint-Free Theorem divisor L_{N,t} - K_{Y_N}:
   Since L_{N,t} - K_{Y_N} = 6 H - (t + 1) * sum E_j,
     (L_{N,t} - K_{Y_N})^2 = 36 - N * (t + 1)^2,
   which is strictly positive iff t < 6 / sqrt(N) - 1 (for t >= 0).
   Moreover, for N >= 10:
   - 9 / N < 3 / sqrt(N), and
   - 6 / sqrt(N) - 1 < 3 / sqrt(N) (indeed, 3 / sqrt(N) < 1 for all N >= 10!),
   showing why the threshold t_0 < 3 / sqrt(N) can sit in the window
   [6 / sqrt(N) - 1, 3 / sqrt(N)) where L_{N,t} - K_{Y_N} is NOT big.
5. Exact finite-generation scaling property of the section ring:
   For any graded ring exponent map h : N -> N (with h(k) = dim H^0(Y_N, k m L)),
   passing to a positive Veronese multiple d >= 1 scales the threshold linearly
   (m * d * t_0 < 3 * m * d / sqrt(N)) and preserves integrality when d is a
   multiple of the denominator of t_0 = 3 * d_C / S (namely S * t_0 = 3 * d_C in Z).

Not formalized: semiampleness or finite generation of R(Y_N, m L_{N,t_0}) in
general (which depends on the open Nagata conjecture for N >= 10).

Conventions: intersection numbers live in R and Q.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_384541

/-- Intersection pairing on Y_N = Bl_N(P^2) for classes d H - sum m_j E_j. -/
def blPair {N : ℕ} (d1 : ℝ) (m1 : Fin N → ℝ) (d2 : ℝ) (m2 : Fin N → ℝ) : ℝ :=
  d1 * d2 - ∑ j : Fin N, m1 j * m2 j

/-- Self-intersection of L_{N,t} = 3 H - t sum E_j. -/
def nagataSelf (N : ℕ) (t : ℝ) : ℝ :=
  blPair 3 (fun _ : Fin N => t) 3 (fun _ : Fin N => t)

/-- Intersection of L_{N,t} with a curve class C = d H - sum m_j E_j. -/
def nagataCurve {N : ℕ} (t d : ℝ) (m : Fin N → ℝ) : ℝ :=
  blPair 3 (fun _ : Fin N => t) d m

theorem main : (∀ (N : ℕ) (t : ℝ), 1 ≤ N → 0 ≤ t → nagataSelf N t = 9 - (N : ℝ) * t ^ 2 ∧ (0 < nagataSelf N t ↔ t < 3 / Real.sqrt N) ∧ (nagataSelf N t = 0 ↔ t = 3 / Real.sqrt N) ∧ blPair 3 (fun _ : Fin N => t) 1 (fun _ => 0) = 3 ∧ (∀ j : Fin N, blPair 3 (fun _ : Fin N => t) 0 (fun k => if k = j then -1 else 0) = t) ∧ blPair 3 (fun _ : Fin N => t) 3 (fun _ => 1) = 9 - (N : ℝ) * t) ∧ (∀ (N : ℕ) (d : ℕ) (m : Fin N → ℕ), 9 ≤ N → 1 ≤ d → 0 < (∑ j : Fin N, m j) → (N : ℚ) * (d : ℚ) ^ 2 < ((∑ j : Fin N, m j : ℕ) : ℚ) ^ 2 → let t0q : ℚ := (3 * d : ℚ) / (∑ j : Fin N, m j : ℕ); 0 < (t0q : ℝ) ∧ (t0q : ℝ) < 3 / Real.sqrt N ∧ nagataCurve (t0q : ℝ) (d : ℝ) (fun j => (m j : ℝ)) = 0 ∧ 0 < nagataSelf N (t0q : ℝ) ∧ ((∑ j : Fin N, m j : ℕ) : ℚ) * t0q = 3 * d) ∧ (∀ (N d m : ℕ), 1 ≤ N → 1 ≤ m → ((N : ℚ) * (d : ℚ) ^ 2 < ((N * m : ℕ) : ℚ) ^ 2 ↔ d ^ 2 < N * m ^ 2)) ∧ (nagataSelf 9 1 = 0 ∧ nagataCurve 1 3 (fun _ : Fin 9 => (1 : ℝ)) = 0) ∧ (∀ (N : ℕ) (t : ℝ), 1 ≤ N → 0 ≤ t → blPair 6 (fun _ : Fin N => t + 1) 6 (fun _ : Fin N => t + 1) = 36 - (N : ℝ) * (t + 1) ^ 2 ∧ (0 < blPair 6 (fun _ : Fin N => t + 1) 6 (fun _ : Fin N => t + 1) ↔ t < 6 / Real.sqrt N - 1)) ∧ (∀ N : ℕ, 10 ≤ N → 9 / (N : ℝ) < 3 / Real.sqrt N ∧ 6 / Real.sqrt N - 1 < 3 / Real.sqrt N) := by sorry

end OMA.S_mo_384541
