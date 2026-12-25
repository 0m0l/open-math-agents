import OMAReductions.R_oeis_a324296_R1_H2_R1
import Mathlib

-- Credit: @pankajarm. Power lifts for arbitrary positive exponents.
-- Credit: @wzwzwz9394, desk note #2414773, for the affine lifting idea.
-- The first-order formula below holds for every positive exponent.

private lemma power_remainder (r M q k : ℕ) :
    ∃ z : ℕ, (r + M*q)^(k+1) =
      r^(k+1) + M*((k+1)*r^k*q + M*z) := by
  induction k with
  | zero =>
    exact ⟨0, by ring⟩
  | succ k ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨(k+1)*r^k*q*q + z*(r + M*q), ?_⟩
    rw [pow_succ (r + M*q) (k+1), hz]
    ring

theorem OMA.solution : OMA.R_oeis_a324296_R1_H2_R1.H1 := by
  intro n d k hd hk
  cases k with
  | zero => omega
  | succ k =>
    let M := 10^d
    let r := n % M
    let q := n / M
    have hM : 0 < M := by unfold M; positivity
    have h100 : 100 ∣ M := Nat.pow_dvd_pow 10 hd
    obtain ⟨z,hz⟩ := power_remainder r M q k
    have hn : r + M*q = n := Nat.mod_add_div n M
    rw [hn] at hz
    change n^(k+1) / M % 100 = (r^(k+1) / M + (k+1)*r^k*(q % 100)) % 100
    obtain ⟨w,hw⟩ := dvd_mul_of_dvd_left h100 z
    rw [hz, Nat.add_mul_div_left _ _ hM, ← Nat.add_assoc, hw, Nat.add_mul_mod_self_left]
    exact (((Nat.mod_modEq q 100).symm.mul_left ((k+1)*r^k)).add_left (r^(k+1) / M))
