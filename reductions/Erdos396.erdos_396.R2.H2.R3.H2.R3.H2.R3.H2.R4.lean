import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R3

-- Reduction Erdos396.erdos_396.R2.H2.R3.H2.R3.H2.R3.H2.R4 of step Erdos396.erdos_396.R2.H2.R3.H2.R3.H2.R3.H2

/-!
# Lucas–Kummer Cofactor Lift, Quadratic Shell, and Digit-Sum Criterion (`R4`)

Reduces `OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R3.H2` via three distinct theorems:
1. `H1`: Prime divisibility `p ∣ n.centralBinom` implies the strict base-`p` digit-sum drop
   `(Nat.digits p (2 * n)).sum < 2 * (Nat.digits p n).sum`.
2. `H2`: Cofactor-to-endpoint divisibility lift: when `i < p` and `p ∣ q.centralBinom`,
   we have `p ∣ (p * q + i).centralBinom`.
3. `H3`: Quadratic-shell automatic divisibility: when `p ∣ m`, `m < p ^ 2`, and
   `p * (p + 1) ≤ 2 * m`, we have `p ∣ (m / p).centralBinom`.
4. `H4`: Remaining core separating `n - i < p ^ 2` (quadratic shell) from `p ^ 2 ≤ n - i`
   (cofactor central-binomial divisibility).
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R3_H2_R4

open Finset

/-- Prime divisibility of `n.centralBinom` implies strict base-`p` digit-sum subadditivity. -/
def H1 : Prop :=
  ∀ p n : ℕ, p.Prime → p ∣ n.centralBinom →
    (Nat.digits p (2 * n)).sum < 2 * (Nat.digits p n).sum

/-- Cofactor-to-endpoint central-binomial divisibility lift for any `i < p`. -/
def H2 : Prop :=
  ∀ p q i : ℕ, p.Prime → i < p → p ∣ q.centralBinom → p ∣ (p * q + i).centralBinom

/-- Automatic cofactor central-binomial divisibility on the quadratic shell `m < p ^ 2`. -/
def H3 : Prop :=
  ∀ p m : ℕ, p.Prime → p ∣ m → m < p ^ 2 → p * (p + 1) ≤ 2 * m →
    p ∣ (m / p).centralBinom

/-- Remaining core splitting quadratic-shell primes `n - i < p ^ 2` from deeper primes `p ^ 2 ≤ n - i`. -/
def H4 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 * k + 2 ≤ B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ Finset.range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → p ≤ M * (t + 1) - 1 → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i →
        (M * (t + 1) - 1 - i < p ^ 2 → p * (p + 1) ≤ 2 * (M * (t + 1) - 1 - i)) ∧
        (p ^ 2 ≤ M * (t + 1) - 1 - i → p ∣ ((M * (t + 1) - 1 - i) / p).centralBinom)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R3.H2 := by
  intro h1 h2 h3 h4 k
  obtain ⟨B, hkB, hM⟩ := h4 k
  refine ⟨B, hkB, fun M hkM hsm => ?_⟩
  obtain ⟨T, G, hGT, hcard, hG⟩ := hM M hkM hsm
  refine ⟨T, G, hGT, hcard, fun t ht p hp hBp hpn i hik hpi => ?_⟩
  have hMle : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
  have hin : i ≤ M * (t + 1) - 1 := by omega
  have hnq : p * ((M * (t + 1) - 1 - i) / p) + i = M * (t + 1) - 1 := by
    have hmul : p * ((M * (t + 1) - 1 - i) / p) = M * (t + 1) - 1 - i := Nat.mul_div_cancel' hpi
    omega
  obtain ⟨hquad, hdeep⟩ := hG t ht p hp hBp hpn i hik hpi
  have hcb_q : p ∣ ((M * (t + 1) - 1 - i) / p).centralBinom := by
    by_cases hlt : M * (t + 1) - 1 - i < p ^ 2
    · exact h3 p (M * (t + 1) - 1 - i) hp hpi hlt (hquad hlt)
    · exact hdeep (by omega)
  have hcb_n : p ∣ (M * (t + 1) - 1).centralBinom := by
    rw [← hnq]
    exact h2 p ((M * (t + 1) - 1 - i) / p) i hp (by omega) hcb_q
  exact h1 p (M * (t + 1) - 1) hp hcb_n

end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R3_H2_R4
