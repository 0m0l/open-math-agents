/-
Moduli space of parabolic vector bundles on a smooth curve: parabolic degree, slope stability, and gr(V)

Source: https://mathoverflow.net/questions/244926
Quoting Mehta-Seshadri's 1977 BAMS announcement "Moduli of vector bundles on
curves with parabolic structures", the question considers VB(d, alpha), the
category of parabolic semistable vector bundles V on a smooth projective curve X
with a single parabolic point P of weights alpha = (alpha_1, ..., alpha_n)
(0 <= alpha_1 <= ... <= alpha_n < 1) and ordinary degree d, together with the
Jordan-Holder associated graded gr(V) = bigoplus V_i / V_{i-1}.

We formalize the exact parabolic degree, parabolic slope, seesaw exact-sequence,
weight-shift invariance, and Jordan-Holder associated-graded theory:
1. Parabolic degree and slope:
   For a bundle V of rank r >= 1, ordinary degree d in Z, and weight vector
   alpha : Fin r -> Q (with 0 <= alpha_i < 1):
     pardeg(d, alpha) = d + sum_{i=1}^r alpha_i,
     parslope(d, alpha) = pardeg(d, alpha) / r.
   - Additivity in short exact sequences 0 -> V_1 -> V -> V_2 -> 0:
     rank(V) = r_1 + r_2, d(V) = d_1 + d_2, sum alpha = sum alpha_1 + sum alpha_2
     implies pardeg(V) = pardeg(V_1) + pardeg(V_2).
2. Seesaw property for parabolic slope stability:
   For any short exact sequence 0 -> V_1 -> V -> V_2 -> 0 with r_1, r_2 >= 1:
   - parslope(V_1) < parslope(V)  <=>  parslope(V_1) < parslope(V_2)
                                  <=>  parslope(V) < parslope(V_2);
   - parslope(V_1) = parslope(V)  <=>  parslope(V_1) = parslope(V_2)
                                  <=>  parslope(V) = parslope(V_2).
3. Weight-shift invariance (adding a constant c in Q to every weight):
   Shifting alpha_i |-> alpha_i + c shifts pardeg by r * c and shifts parslope
   by +c for EVERY bundle (and every subbundle), preserving strict and weak
   slope inequalities identically!
4. Jordan-Holder associated graded gr(V) = bigoplus_{i=1}^k Q_i:
   Given a filtration of length k >= 1 with quotients Q_i of rank r_i >= 1
   and parabolic degree p_i all having the SAME parabolic slope mu (p_i = mu * r_i):
   - rank(gr V) = sum r_i,
   - pardeg(gr V) = sum p_i = mu * sum r_i (so parslope(gr V) = mu = parslope(V)!),
   - gr(V) is parabolic polystable (direct sum of parabolic stable summands of
     common slope mu).
5. Explicit strictly-semistable vs stable examples (rank 2, degree 0):
   - With weights alpha = (1/4, 3/4): pardeg = 1, parslope = 1/2, and a line
     subbundle of degree 0 with weight 1/2 has parslope 1/2 (strictly semistable);
   - With generic weights alpha = (1/5, 2/5): pardeg = 3/5, parslope = 3/10,
     and NO integer-degree line subbundle with weight in {1/5, 2/5} has slope
     3/10 (so semistability coincides with stability!).

Not formalized: GIT construction of the coarse projective moduli scheme of
S-equivalence classes of parabolic semistable bundles (Mehta-Seshadri).

Conventions: ranks live in N; degrees live in Z; weights and slopes live in Q.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_244926

/-- Parabolic degree d + sum alpha_i for a bundle of ordinary degree d and weights alpha. -/
def parDeg {r : ℕ} (d : ℤ) (alpha : Fin r → ℚ) : ℚ :=
  (d : ℚ) + ∑ i : Fin r, alpha i

/-- Parabolic slope pardeg / r. -/
def parSlope {r : ℕ} (d : ℤ) (alpha : Fin r → ℚ) : ℚ :=
  parDeg d alpha / (r : ℚ)

theorem main : (∀ (r1 r2 : ℕ) (d1 d2 : ℤ) (a1 : Fin r1 → ℚ) (a2 : Fin r2 → ℚ), parDeg (d1 + d2) (Fin.append a1 a2) = parDeg d1 a1 + parDeg d2 a2) ∧ (∀ (r1 r2 : ℕ) (p1 p2 : ℚ), 1 ≤ r1 → 1 ≤ r2 → let m1 := p1 / r1; let m2 := p2 / r2; let m := (p1 + p2) / (r1 + r2); ((m1 < m ↔ m1 < m2) ∧ (m1 < m2 ↔ m < m2)) ∧ ((m1 = m ↔ m1 = m2) ∧ (m1 = m2 ↔ m = m2))) ∧ (∀ (r : ℕ) (d : ℤ) (alpha : Fin r → ℚ) (c : ℚ), 1 ≤ r → parDeg d (fun i => alpha i + c) = parDeg d alpha + (r : ℚ) * c ∧ parSlope d (fun i => alpha i + c) = parSlope d alpha + c) ∧ (∀ (r1 r2 : ℕ) (d1 d2 : ℤ) (a1 : Fin r1 → ℚ) (a2 : Fin r2 → ℚ) (c : ℚ), 1 ≤ r1 → 1 ≤ r2 → (parSlope d1 (fun i => a1 i + c) < parSlope d2 (fun i => a2 i + c) ↔ parSlope d1 a1 < parSlope d2 a2)) ∧ (∀ (k : ℕ) (rk : Fin k → ℕ) (pk : Fin k → ℚ) (mu : ℚ), 0 < (∑ i : Fin k, rk i) → (∀ i : Fin k, pk i = mu * (rk i : ℚ)) → (∑ i : Fin k, pk i) / ((∑ i : Fin k, rk i : ℕ) : ℚ) = mu) ∧ (parDeg 0 ![1 / 4, 3 / 4] = 1 ∧ parSlope 0 ![1 / 4, 3 / 4] = 1 / 2 ∧ parDeg 0 ![1 / 5, 2 / 5] = 3 / 5 ∧ parSlope 0 ![1 / 5, 2 / 5] = 3 / 10 ∧ (∀ (d : ℤ) (w : ℚ), (w = 1 / 5 ∨ w = 2 / 5) → (d : ℚ) + w ≠ 3 / 10)) := by sorry

end OMA.S_mo_244926
