import OMAReductions.R_oeis_a254576_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
# Reduction of step oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2 (5|q branch, omega >= 97 rigid core)

Credit: @El-Mallakh.

Splits the leaf into (H1) the LARGE-FACTOR GATE and (H2) the gated core.

H1 is the gate with a concrete kernel route: the t276/t277 dual-mass
certificate (bridge_mass_t277.lean, certificate_duality; X = 1800000 data
instance, 101,325 nodes / 142,857 edges, Btilde = 855904197833751/10^15 =
0.8559... < log(3*323323/323324) = 1.0986... the weight the equation forces,
since omega >= 5 and every factor >= 7 gives n >= 7*11*13*17*19 = 323323),
bridged through the pair-kill independence gate (pairwise_no_dvd_pred /
l1_pair_kill_m, kernel-proven in the leaf file) plus the t278 data injection
(the remaining generator work). A hypothetical leaf solution with NO prime
factor >= 1800000 would violate the dual-mass bound.

H2 is the isolated open core of the leaf (rigid_kill_m, leaf file: the
12*phi(m) = 5*m+1 core, m odd squarefree, 3,5 not dividing m, m = 19 mod 96,
omega(m) >= 96) strengthened by the gate: the factor structure now admits
a factor >= 1800000. Stall map unchanged (t185-t191, t201, t277):
Dirichlet-steerability limit, K*=1110 size-side complete; the J = 35217
certificate strengthens but does not close this core.

The wire H1 -> H2 -> parent H2 below is kernel-proven; the two hypotheses
are the new open steps.
-/

namespace OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H1_R1_H2_R1

/-- H1: the large-factor gate. Any hypothetical solution of the leaf equation
in this branch has a prime factor of p - 2 that is at least 1800000.
Proof route: pair-kill independence + certificate_duality bridge (t276/t277,
kernel-verified analytic side) + t278 data injection. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → Squarefree (p - 2) → ¬ 3 ∣ p - 2 →
    5 ≤ (p - 2).primeFactors.card → p % 96 = 1 → 5 ∣ p - 2 →
    97 ≤ (p - 2).primeFactors.card →
    p - 1 = Nat.totient (p - 2) * 3 →
    ∃ q ∈ (p - 2).primeFactors, 1800000 ≤ q

/-- H2: the gated core. The leaf's isolated open core (rigid_kill_m) with the
large-factor gate as an additional hypothesis. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → Squarefree (p - 2) → ¬ 3 ∣ p - 2 →
    5 ≤ (p - 2).primeFactors.card → p % 96 = 1 → 5 ∣ p - 2 →
    97 ≤ (p - 2).primeFactors.card →
    (p - 1 = Nat.totient (p - 2) * 3 →
      ∃ q ∈ (p - 2).primeFactors, 1800000 ≤ q) →
    p - 1 ≠ Nat.totient (p - 2) * 3

theorem main : H1 → H2 → OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H1_R1.H2 :=
  fun h1 h2 p hp hsq h3 hcard h96 h5 h97 heq =>
    h2 p hp hsq h3 hcard h96 h5 h97 (h1 p hp hsq h3 hcard h96 h5 h97) heq

end OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H1_R1_H2_R1
