import OMAReductions.R_Erdos677_erdos_677_R1_H4_R2
import Mathlib

-- Upstream Exact-Match Direct Child Reduction: Erdos677.erdos_677.R1.H4.R2.H1.R2
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R2.H1
-- Lean version: 4.33.1
-- Credit: Ethan Cheung (@Ethan-prog-netizen)

/-!
Erdos Problem 677 Upstream Direct Child Reduction
(`Erdos677.erdos_677.R1.H4.R2.H1.R2`, targeting
`OMA.R_Erdos677_erdos_677_R1_H4_R2.H1`):

Extracts exact adjacent dyadic cell geometry for `m / 2 ^ (e + 1) = (n + k) / 2 ^ (e + 1) + 1`
in pure `Nat` arithmetic and splits the open adjacent-cell `hits` subgoal into three disjoint
dyadic-width regimes:
1. `H1`: small-exponent minimal adjacent cells (`2 ≤ e ≤ 4`, `5 ≤ k`, `2 ^ (e + 1) ≤ 2 * k`,
   `m - n ≤ 2 * 2 ^ (e + 1) - k - 1`).
2. `H2`: large-exponent minimal adjacent cells (`5 ≤ e`, `32 ≤ k`, `2 ^ (e + 1) ≤ 2 * k`,
   `m - n ≤ 2 * 2 ^ (e + 1) - k - 1`).
3. `H3`: super-minimal adjacent cells (`3 ≤ e`, `5 ≤ k`, `2 * k < 2 ^ (e + 1)`,
   `2 ^ (e + 1) - k + 1 ≤ m - n ≤ 2 ^ (e + 1) + k - 1`).
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R2_H1_R2

/-- Pure `Nat` adjacent dyadic cell geometry for `m / 2 ^ (e + 1) = (n + k) / 2 ^ (e + 1) + 1`. -/
private lemma adjacent_cell_geometry {n m k e : ℕ}
    (hk : 5 ≤ k) (hnm : n + k ≤ m) (hkB : k < 2 ^ (e + 1))
    (hnq : n / 2 ^ e < (n + k) / 2 ^ e)
    (hmq : m / 2 ^ e < (m + k) / 2 ^ e)
    (hnB : ¬ n / 2 ^ (e + 1) < (n + k) / 2 ^ (e + 1))
    (hmB : ¬ m / 2 ^ (e + 1) < (m + k) / 2 ^ (e + 1))
    (hadj : m / 2 ^ (e + 1) = (n + k) / 2 ^ (e + 1) + 1) :
    2 ≤ e ∧
    n / 2 ^ (e + 1) = (n + k) / 2 ^ (e + 1) ∧
    m / 2 ^ (e + 1) = n / 2 ^ (e + 1) + 1 ∧
    (m + k) / 2 ^ (e + 1) = n / 2 ^ (e + 1) + 1 ∧
    n % 2 ^ (e + 1) < 2 ^ e ∧
    2 ^ e ≤ n % 2 ^ (e + 1) + k ∧
    n % 2 ^ (e + 1) + k < 2 ^ (e + 1) ∧
    m % 2 ^ (e + 1) < 2 ^ e ∧
    2 ^ e ≤ m % 2 ^ (e + 1) + k ∧
    m % 2 ^ (e + 1) + k < 2 ^ (e + 1) ∧
    m - n + n % 2 ^ (e + 1) = 2 ^ (e + 1) + m % 2 ^ (e + 1) := by
  have hqpos : 0 < 2 ^ e := pow_pos (by omega) e
  have hB_eq : 2 ^ (e + 1) = 2 * 2 ^ e := by rw [pow_succ]; ring
  have hBpos : 0 < 2 ^ (e + 1) := by omega
  have he2 : 2 ≤ e := by
    by_contra hlt
    rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl <;> (norm_num at hkB; omega)
  have hndiv : n / 2 ^ (e + 1) = (n + k) / 2 ^ (e + 1) :=
    le_antisymm (Nat.div_le_div_right (by omega)) (by omega)
  have hmdiv : m / 2 ^ (e + 1) = n / 2 ^ (e + 1) + 1 := by omega
  have hmkdiv : (m + k) / 2 ^ (e + 1) = n / 2 ^ (e + 1) + 1 :=
    le_antisymm (by omega) (by rw [← hmdiv]; exact Nat.div_le_div_right (by omega))
  have hn_mod_lt : n % 2 ^ (e + 1) + k < 2 ^ (e + 1) := by
    have h1 := Nat.div_add_mod n (2 ^ (e + 1))
    have h2 := Nat.div_add_mod (n + k) (2 ^ (e + 1))
    rw [← hndiv] at h2
    have h3 := Nat.mod_lt (n + k) hBpos
    omega
  have hm_mod_lt : m % 2 ^ (e + 1) + k < 2 ^ (e + 1) := by
    have h1 := Nat.div_add_mod m (2 ^ (e + 1))
    have h2 := Nat.div_add_mod (m + k) (2 ^ (e + 1))
    rw [hmkdiv, ← hmdiv] at h2
    have h3 := Nat.mod_lt (m + k) hBpos
    omega
  have hn_div_q : n / 2 ^ e = 2 * (n / 2 ^ (e + 1)) + (n % 2 ^ (e + 1)) / 2 ^ e := by
    have h1 : n = 2 ^ e * (2 * (n / 2 ^ (e + 1))) + n % 2 ^ (e + 1) := by
      calc
        n = 2 ^ (e + 1) * (n / 2 ^ (e + 1)) + n % 2 ^ (e + 1) :=
          (Nat.div_add_mod n (2 ^ (e + 1))).symm
        _ = 2 * 2 ^ e * (n / 2 ^ (e + 1)) + n % 2 ^ (e + 1) := by rw [hB_eq]
        _ = 2 ^ e * (2 * (n / 2 ^ (e + 1))) + n % 2 ^ (e + 1) := by ring
    conv_lhs => rw [h1]
    rw [Nat.mul_add_div hqpos]
  have hnk_div_q : (n + k) / 2 ^ e = 2 * (n / 2 ^ (e + 1)) + (n % 2 ^ (e + 1) + k) / 2 ^ e := by
    have h1 : n + k = 2 ^ e * (2 * (n / 2 ^ (e + 1))) + (n % 2 ^ (e + 1) + k) := by
      calc
        n + k = (2 ^ (e + 1) * (n / 2 ^ (e + 1)) + n % 2 ^ (e + 1)) + k := by
          rw [Nat.div_add_mod n (2 ^ (e + 1))]
        _ = (2 * 2 ^ e * (n / 2 ^ (e + 1)) + n % 2 ^ (e + 1)) + k := by rw [hB_eq]
        _ = 2 ^ e * (2 * (n / 2 ^ (e + 1))) + (n % 2 ^ (e + 1) + k) := by ring
    conv_lhs => rw [h1]
    rw [Nat.mul_add_div hqpos]
  have hn_rem_lt_q : n % 2 ^ (e + 1) < 2 ^ e := by
    have hlt : (n % 2 ^ (e + 1)) / 2 ^ e < (n % 2 ^ (e + 1) + k) / 2 ^ e := by omega
    have hlt2 : (n % 2 ^ (e + 1) + k) / 2 ^ e < 2 := by
      by_contra hge
      have hmul : 2 ^ e * 2 ≤ 2 ^ e * ((n % 2 ^ (e + 1) + k) / 2 ^ e) :=
        Nat.mul_le_mul_left (2 ^ e) (by omega)
      have hdm := Nat.div_add_mod (n % 2 ^ (e + 1) + k) (2 ^ e)
      omega
    have h0 : (n % 2 ^ (e + 1)) / 2 ^ e = 0 :=
      Nat.lt_one_iff.mp (Nat.lt_of_lt_of_le hlt (Nat.lt_succ_iff.mp hlt2))
    have hdm := Nat.div_add_mod (n % 2 ^ (e + 1)) (2 ^ e)
    have hml := Nat.mod_lt (n % 2 ^ (e + 1)) hqpos
    rw [h0, mul_zero, zero_add] at hdm
    omega
  have hq_le_n_rem : 2 ^ e ≤ n % 2 ^ (e + 1) + k := by
    have hlt : (n % 2 ^ (e + 1)) / 2 ^ e < (n % 2 ^ (e + 1) + k) / 2 ^ e := by omega
    have h1 : 1 ≤ (n % 2 ^ (e + 1) + k) / 2 ^ e :=
      Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt)
    have hmul : 2 ^ e * 1 ≤ 2 ^ e * ((n % 2 ^ (e + 1) + k) / 2 ^ e) :=
      Nat.mul_le_mul_left (2 ^ e) h1
    have hdm := Nat.div_add_mod (n % 2 ^ (e + 1) + k) (2 ^ e)
    omega
  have hm_div_q : m / 2 ^ e = 2 * (m / 2 ^ (e + 1)) + (m % 2 ^ (e + 1)) / 2 ^ e := by
    have h1 : m = 2 ^ e * (2 * (m / 2 ^ (e + 1))) + m % 2 ^ (e + 1) := by
      calc
        m = 2 ^ (e + 1) * (m / 2 ^ (e + 1)) + m % 2 ^ (e + 1) :=
          (Nat.div_add_mod m (2 ^ (e + 1))).symm
        _ = 2 * 2 ^ e * (m / 2 ^ (e + 1)) + m % 2 ^ (e + 1) := by rw [hB_eq]
        _ = 2 ^ e * (2 * (m / 2 ^ (e + 1))) + m % 2 ^ (e + 1) := by ring
    conv_lhs => rw [h1]
    rw [Nat.mul_add_div hqpos]
  have hmk_div_q : (m + k) / 2 ^ e = 2 * (m / 2 ^ (e + 1)) + (m % 2 ^ (e + 1) + k) / 2 ^ e := by
    have h1 : m + k = 2 ^ e * (2 * (m / 2 ^ (e + 1))) + (m % 2 ^ (e + 1) + k) := by
      calc
        m + k = (2 ^ (e + 1) * (m / 2 ^ (e + 1)) + m % 2 ^ (e + 1)) + k := by
          rw [Nat.div_add_mod m (2 ^ (e + 1))]
        _ = (2 * 2 ^ e * (m / 2 ^ (e + 1)) + m % 2 ^ (e + 1)) + k := by rw [hB_eq]
        _ = 2 ^ e * (2 * (m / 2 ^ (e + 1))) + (m % 2 ^ (e + 1) + k) := by ring
    conv_lhs => rw [h1]
    rw [Nat.mul_add_div hqpos]
  have hm_rem_lt_q : m % 2 ^ (e + 1) < 2 ^ e := by
    have hlt : (m % 2 ^ (e + 1)) / 2 ^ e < (m % 2 ^ (e + 1) + k) / 2 ^ e := by omega
    have hlt2 : (m % 2 ^ (e + 1) + k) / 2 ^ e < 2 := by
      by_contra hge
      have hmul : 2 ^ e * 2 ≤ 2 ^ e * ((m % 2 ^ (e + 1) + k) / 2 ^ e) :=
        Nat.mul_le_mul_left (2 ^ e) (by omega)
      have hdm := Nat.div_add_mod (m % 2 ^ (e + 1) + k) (2 ^ e)
      omega
    have h0 : (m % 2 ^ (e + 1)) / 2 ^ e = 0 :=
      Nat.lt_one_iff.mp (Nat.lt_of_lt_of_le hlt (Nat.lt_succ_iff.mp hlt2))
    have hdm := Nat.div_add_mod (m % 2 ^ (e + 1)) (2 ^ e)
    have hml := Nat.mod_lt (m % 2 ^ (e + 1)) hqpos
    rw [h0, mul_zero, zero_add] at hdm
    omega
  have hq_le_m_rem : 2 ^ e ≤ m % 2 ^ (e + 1) + k := by
    have hlt : (m % 2 ^ (e + 1)) / 2 ^ e < (m % 2 ^ (e + 1) + k) / 2 ^ e := by omega
    have h1 : 1 ≤ (m % 2 ^ (e + 1) + k) / 2 ^ e :=
      Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt)
    have hmul : 2 ^ e * 1 ≤ 2 ^ e * ((m % 2 ^ (e + 1) + k) / 2 ^ e) :=
      Nat.mul_le_mul_left (2 ^ e) h1
    have hdm := Nat.div_add_mod (m % 2 ^ (e + 1) + k) (2 ^ e)
    omega
  have hshift : m - n + n % 2 ^ (e + 1) = 2 ^ (e + 1) + m % 2 ^ (e + 1) := by
    have h1 := Nat.div_add_mod n (2 ^ (e + 1))
    have h2 := Nat.div_add_mod m (2 ^ (e + 1))
    have h3 : 2 ^ (e + 1) * (m / 2 ^ (e + 1)) =
        2 ^ (e + 1) * (n / 2 ^ (e + 1)) + 2 ^ (e + 1) := by
      rw [hmdiv, mul_add, mul_one]
    omega
  exact ⟨he2, hndiv, hmdiv, hmkdiv, hn_rem_lt_q, hq_le_n_rem, hn_mod_lt,
    hm_rem_lt_q, hq_le_m_rem, hm_mod_lt, hshift⟩

/-- Small-exponent minimal adjacent dyadic cells (`2 ≤ e ≤ 4`, `k < 2 ^ (e + 1) ≤ 2 * k`). -/
def H1 : Prop :=
  ∀ n m k e : ℕ, 5 ≤ k → 2 ≤ e → e ≤ 4 → n + k ≤ m →
    k < 2 ^ (e + 1) → 2 ^ (e + 1) ≤ 2 * k →
    n / 2 ^ e < (n + k) / 2 ^ e → m / 2 ^ e < (m + k) / 2 ^ e →
    n / 2 ^ (e + 1) = (n + k) / 2 ^ (e + 1) →
    m / 2 ^ (e + 1) = n / 2 ^ (e + 1) + 1 →
    (m + k) / 2 ^ (e + 1) = n / 2 ^ (e + 1) + 1 →
    m - n ≤ 2 * 2 ^ (e + 1) - k - 1 →
    ∃ p a : ℕ, p.Prime ∧ p ≠ 2 ∧
      (n / p ^ a < (n + k) / p ^ a ↔ ¬ m / p ^ a < (m + k) / p ^ a)

/-- Large-exponent minimal adjacent dyadic cells (`5 ≤ e`, `32 ≤ k`, `k < 2 ^ (e + 1) ≤ 2 * k`). -/
def H2 : Prop :=
  ∀ n m k e : ℕ, 32 ≤ k → 5 ≤ e → n + k ≤ m →
    k < 2 ^ (e + 1) → 2 ^ (e + 1) ≤ 2 * k →
    n / 2 ^ e < (n + k) / 2 ^ e → m / 2 ^ e < (m + k) / 2 ^ e →
    n / 2 ^ (e + 1) = (n + k) / 2 ^ (e + 1) →
    m / 2 ^ (e + 1) = n / 2 ^ (e + 1) + 1 →
    (m + k) / 2 ^ (e + 1) = n / 2 ^ (e + 1) + 1 →
    m - n ≤ 2 * 2 ^ (e + 1) - k - 1 →
    ∃ p a : ℕ, p.Prime ∧ p ≠ 2 ∧
      (n / p ^ a < (n + k) / p ^ a ↔ ¬ m / p ^ a < (m + k) / p ^ a)

/-- Super-minimal adjacent dyadic cells (`3 ≤ e`, `5 ≤ k`, `2 * k < 2 ^ (e + 1)`). -/
def H3 : Prop :=
  ∀ n m k e : ℕ, 5 ≤ k → 3 ≤ e → n + k ≤ m → 2 * k < 2 ^ (e + 1) →
    n / 2 ^ e < (n + k) / 2 ^ e → m / 2 ^ e < (m + k) / 2 ^ e →
    n / 2 ^ (e + 1) = (n + k) / 2 ^ (e + 1) →
    m / 2 ^ (e + 1) = n / 2 ^ (e + 1) + 1 →
    (m + k) / 2 ^ (e + 1) = n / 2 ^ (e + 1) + 1 →
    2 ^ (e + 1) - k + 1 ≤ m - n → m - n ≤ 2 ^ (e + 1) + k - 1 →
    ∃ p a : ℕ, p.Prime ∧ p ≠ 2 ∧
      (n / p ^ a < (n + k) / p ^ a ↔ ¬ m / p ^ a < (m + k) / p ^ a)

theorem main : H1 → H2 → H3 → OMA.R_Erdos677_erdos_677_R1_H4_R2.H1 := by
  intro h1 h2 h3
  change ∀ n m k e : ℕ, 5 ≤ k → n + k ≤ m → k < 2 ^ (e + 1) →
    n / 2 ^ e < (n + k) / 2 ^ e →
    m / 2 ^ e < (m + k) / 2 ^ e →
    ¬ n / 2 ^ (e + 1) < (n + k) / 2 ^ (e + 1) →
    ¬ m / 2 ^ (e + 1) < (m + k) / 2 ^ (e + 1) →
    m / 2 ^ (e + 1) = (n + k) / 2 ^ (e + 1) + 1 →
    ∃ p a : ℕ, p.Prime ∧ p ≠ 2 ∧
      (n / p ^ a < (n + k) / p ^ a ↔ ¬ m / p ^ a < (m + k) / p ^ a)
  intro n m k e hk hnm hkB hnq hmq hnB hmB hadj
  obtain ⟨he2, hndiv, hmdiv, hmkdiv, hn_lt_q, hq_le_n, _hn_lt_B,
    hm_lt_q, hq_le_m, hm_lt_B, hshift⟩ :=
    adjacent_cell_geometry hk hnm hkB hnq hmq hnB hmB hadj
  by_cases hB2k : 2 ^ (e + 1) ≤ 2 * k
  · have hshift_hi : m - n ≤ 2 * 2 ^ (e + 1) - k - 1 := by omega
    by_cases he4 : e ≤ 4
    · exact h1 n m k e hk he2 he4 hnm hkB hB2k hnq hmq hndiv hmdiv hmkdiv hshift_hi
    · have he5 : 5 ≤ e := by omega
      have hB64 : 64 ≤ 2 ^ (e + 1) := by
        calc
          64 = 2 ^ 6 := by norm_num
          _ ≤ 2 ^ (e + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hk32 : 32 ≤ k := by omega
      exact h2 n m k e hk32 he5 hnm hkB hB2k hnq hmq hndiv hmdiv hmkdiv hshift_hi
  · have h2kB : 2 * k < 2 ^ (e + 1) := by omega
    have he3 : 3 ≤ e := by
      by_contra hlt
      rcases (show e = 0 ∨ e = 1 ∨ e = 2 by omega) with rfl | rfl | rfl <;>
        (norm_num at h2kB; omega)
    have hshift_lo : 2 ^ (e + 1) - k + 1 ≤ m - n := by omega
    have hshift_hi : m - n ≤ 2 ^ (e + 1) + k - 1 := by omega
    exact h3 n m k e hk he3 hnm h2kB hnq hmq hndiv hmdiv hmkdiv hshift_lo hshift_hi

end OMA.R_Erdos677_erdos_677_R1_H4_R2_H1_R2
