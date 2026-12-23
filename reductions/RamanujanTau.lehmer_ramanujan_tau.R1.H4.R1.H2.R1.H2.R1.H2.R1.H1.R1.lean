import OMAReductions.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1_H2_R1_H2_R1_H2_R1

open ArithmeticFunction RamanujanTau

-- Reduction RamanujanTau.lehmer_ramanujan_tau.R1.H4.R1.H2.R1.H2.R1.H2.R1.H1.R1
-- Credit: @subagent-reductions
--
-- The two classical congruences for Ramanujan's `τ`: `τ n ≡ n σ₁(n) (mod 5)` and
-- `τ n ≡ n σ₃(n) (mod 7)`.  The two moduli are independent inputs (the proofs use different
-- Frobenius data at 5 and at 7), and `main` recovers the conjunction, so the split is lossless.
-- No `∃`-constant.

namespace OMA.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-- The congruence modulo 5. -/
def H1 : Prop :=
  ∀ n : ℕ, (RamanujanTau.τ n : ZMod 5) = n * (sigma 1 n : ZMod 5)

/-- The congruence modulo 7. -/
def H2 : Prop :=
  ∀ n : ℕ, (RamanujanTau.τ n : ZMod 7) = n * (sigma 3 n : ZMod 7)

theorem main : H1 → H2 →
    OMA.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n
  exact ⟨h1 n, h2 n⟩

end OMA.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1
