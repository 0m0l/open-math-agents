import OMAReductions.R_Erdos677_erdos_677_R1_H4_R2
import Mathlib

-- Upstream Exact-Match Direct Child Reduction: Erdos677.erdos_677.R1.H4.R2.H2.R2
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R2.H2
-- Lean version: 4.33.1
-- Credit: Ethan Cheung (@Ethan-prog-netizen)

/-!
Erdos Problem 677 Upstream Direct Child Reduction
(`Erdos677.erdos_677.R1.H4.R2.H2.R2`, targeting
`OMA.R_Erdos677_erdos_677_R1_H4_R2.H2`):

Extracts exact separated dyadic cell geometry for `m / 2 ^ (e + 1) ≥ (n + k) / 2 ^ (e + 1) + 2`
in pure `Nat` arithmetic and splits the open separated-cell `hits` subgoal into three disjoint
cell-separation regimes:
1. `H1`: distance-2 minimal dyadic cells (`m / 2 ^ (e + 1) = n / 2 ^ (e + 1) + 2`,
   `2 ≤ e`, `5 ≤ k`, `2 ^ (e + 1) ≤ 2 * k`, `2 ^ (e + 1) + k + 1 ≤ m - n ≤ 2 * 2 ^ (e + 1) + k - 1`).
2. `H2`: distance-2 super-minimal dyadic cells (`m / 2 ^ (e + 1) = n / 2 ^ (e + 1) + 2`,
   `3 ≤ e`, `5 ≤ k`, `2 * k < 2 ^ (e + 1)`, `2 * 2 ^ (e + 1) - k + 1 ≤ m - n ≤ 2 * 2 ^ (e + 1) + k - 1`).
3. `H3`: far-separated dyadic cells (`n / 2 ^ (e + 1) + 3 ≤ m / 2 ^ (e + 1)`,
   `2 ≤ e`, `5 ≤ k`, `n + k + 2 * 2 ^ (e + 1) + 1 ≤ m`, `3 * 2 ^ (e + 1) - k + 1 ≤ m - n`).
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R2_H2_R2

/-- Pure `Nat` separated dyadic cell geometry for `m / 2 ^ (e + 1) ≥ (n + k) / 2 ^ (e + 1) + 2`. -/
private lemma separated_cell_geometry {n m k e : ℕ}
    (hk : 5 ≤ k) (hnm : n + k ≤ m) (hkB : k < 2 ^ (e + 1))
    (hnq : n / 2 ^ e < (n + k) / 2 ^ e)
    (hmq : m / 2 ^ e < (m + k) / 2 ^ e)
    (hnB : ¬ n / 2 ^ (e + 1) < (n + k) / 2 ^ (e + 1))
    (hmB : ¬ m / 2 ^ (e + 1) < (m + k) / 2 ^ (e + 1))
    (hsep : m / 2 ^ (e + 1) ≥ (n + k) / 2 ^ (e + 1) + 2) :
    2 ≤ e ∧
    n / 2 ^ (e + 1) = (n + k) / 2 ^ (e + 1) ∧
    n / 2 ^ (e + 1) + 2 ≤ m / 2 ^ (e + 1) ∧
    (m + k) / 2 ^ (e + 1) = m / 2 ^ (e + 1) ∧
    n % 2 ^ (e + 1) < 2 ^ e ∧
    2 ^ e ≤ n % 2 ^ (e + 1) + k ∧
    n % 2 ^ (e + 1) + k < 2 ^ (e + 1) ∧
    m % 2 ^ (e + 1) < 2 ^ e ∧
    2 ^ e ≤ m % 2 ^ (e + 1) + k ∧
    m % 2 ^ (e + 1) + k < 2 ^ (e + 1) ∧
    n + k + 2 ^ (e + 1) + 1 ≤ m ∧
    m - n + n % 2 ^ (e + 1) =
      (m / 2 ^ (e + 1) - n / 2 ^ (e + 1)) * 2 ^ (e + 1) + m % 2 ^ (e + 1) := by
  have hqpos : 0 < 2 ^ e := pow_pos (by omega) e
  have hB_eq : 2 ^ (e + 1) = 2 * 2 ^ e := by rw [pow_succ]; ring
  have hBpos : 0 < 2 ^ (e + 1) := by omega
  have he2 : 2 ≤ e := by
    by_contra hlt
    rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl <;> (norm_num at hkB; omega)
  have hndiv : n / 2 ^ (e + 1) = (n + k) / 2 ^ (e + 1) :=
    le_antisymm (Nat.div_le_div_right (by omega)) (by omega)
  have hm_ge : n / 2 ^ (e + 1) + 2 ≤ m / 2 ^ (e + 1) := by omega
  have hmkdiv : (m + k) / 2 ^ (e + 1) = m / 2 ^ (e + 1) :=
    le_antisymm (by omega) (Nat.div_le_div_right (by omega))
  have hn_mod_lt : n % 2 ^ (e + 1) + k < 2 ^ (e + 1) := by
    have h1 := Nat.div_add_mod n (2 ^ (e + 1))
    have h2 := Nat.div_add_mod (n + k) (2 ^ (e + 1))
    rw [← hndiv] at h2
    have h3 := Nat.mod_lt (n + k) hBpos
    omega
  have hm_mod_lt : m % 2 ^ (e + 1) + k < 2 ^ (e + 1) := by
    have h1 := Nat.div_add_mod m (2 ^ (e + 1))
    have h2 := Nat.div_add_mod (m + k) (2 ^ (e + 1))
    rw [hmkdiv] at h2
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
  have hn_eq := Nat.div_add_mod n (2 ^ (e + 1))
  have hm_eq := Nat.div_add_mod m (2 ^ (e + 1))
  have hgap : n + k + 2 ^ (e + 1) + 1 ≤ m := by
    have hmul : 2 ^ (e + 1) * (n / 2 ^ (e + 1) + 2) ≤ 2 ^ (e + 1) * (m / 2 ^ (e + 1)) :=
      Nat.mul_le_mul_left (2 ^ (e + 1)) hm_ge
    rw [mul_add] at hmul
    omega
  have hd_mul :
      (m / 2 ^ (e + 1) - n / 2 ^ (e + 1)) * 2 ^ (e + 1) + 2 ^ (e + 1) * (n / 2 ^ (e + 1)) =
        2 ^ (e + 1) * (m / 2 ^ (e + 1)) := by
    have hsub : m / 2 ^ (e + 1) - n / 2 ^ (e + 1) + n / 2 ^ (e + 1) = m / 2 ^ (e + 1) := by omega
    calc
      (m / 2 ^ (e + 1) - n / 2 ^ (e + 1)) * 2 ^ (e + 1) + 2 ^ (e + 1) * (n / 2 ^ (e + 1))
          = (m / 2 ^ (e + 1) - n / 2 ^ (e + 1) + n / 2 ^ (e + 1)) * 2 ^ (e + 1) := by ring
      _ = m / 2 ^ (e + 1) * 2 ^ (e + 1) := by rw [hsub]
      _ = 2 ^ (e + 1) * (m / 2 ^ (e + 1)) := mul_comm _ _
  have hshift :
      m - n + n % 2 ^ (e + 1) =
        (m / 2 ^ (e + 1) - n / 2 ^ (e + 1)) * 2 ^ (e + 1) + m % 2 ^ (e + 1) := by omega
  exact ⟨he2, hndiv, hm_ge, hmkdiv, hn_rem_lt_q, hq_le_n_rem, hn_mod_lt,
    hm_rem_lt_q, hq_le_m_rem, hm_mod_lt, hgap, hshift⟩

/-- Distance-2 minimal dyadic cells (`m / 2 ^ (e + 1) = n / 2 ^ (e + 1) + 2`, `2 ^ (e + 1) ≤ 2 * k`). -/
def H1 : Prop :=
  ∀ n m k e : ℕ, 5 ≤ k → 2 ≤ e → n + k + 2 ^ (e + 1) + 1 ≤ m →
    k < 2 ^ (e + 1) → 2 ^ (e + 1) ≤ 2 * k →
    n / 2 ^ e < (n + k) / 2 ^ e → m / 2 ^ e < (m + k) / 2 ^ e →
    n / 2 ^ (e + 1) = (n + k) / 2 ^ (e + 1) →
    m / 2 ^ (e + 1) = n / 2 ^ (e + 1) + 2 →
    (m + k) / 2 ^ (e + 1) = n / 2 ^ (e + 1) + 2 →
    2 ^ (e + 1) + k + 1 ≤ m - n → m - n ≤ 2 * 2 ^ (e + 1) + k - 1 →
    ∃ p a : ℕ, p.Prime ∧ p ≠ 2 ∧
      (n / p ^ a < (n + k) / p ^ a ↔ ¬ m / p ^ a < (m + k) / p ^ a)

/-- Distance-2 super-minimal dyadic cells (`m / 2 ^ (e + 1) = n / 2 ^ (e + 1) + 2`, `2 * k < 2 ^ (e + 1)`). -/
def H2 : Prop :=
  ∀ n m k e : ℕ, 5 ≤ k → 3 ≤ e → n + k + 2 ^ (e + 1) + 1 ≤ m →
    2 * k < 2 ^ (e + 1) →
    n / 2 ^ e < (n + k) / 2 ^ e → m / 2 ^ e < (m + k) / 2 ^ e →
    n / 2 ^ (e + 1) = (n + k) / 2 ^ (e + 1) →
    m / 2 ^ (e + 1) = n / 2 ^ (e + 1) + 2 →
    (m + k) / 2 ^ (e + 1) = n / 2 ^ (e + 1) + 2 →
    2 * 2 ^ (e + 1) - k + 1 ≤ m - n → m - n ≤ 2 * 2 ^ (e + 1) + k - 1 →
    ∃ p a : ℕ, p.Prime ∧ p ≠ 2 ∧
      (n / p ^ a < (n + k) / p ^ a ↔ ¬ m / p ^ a < (m + k) / p ^ a)

/-- Far-separated dyadic cells (`n / 2 ^ (e + 1) + 3 ≤ m / 2 ^ (e + 1)`). -/
def H3 : Prop :=
  ∀ n m k e : ℕ, 5 ≤ k → 2 ≤ e → n + k + 2 * 2 ^ (e + 1) + 1 ≤ m →
    k < 2 ^ (e + 1) →
    n / 2 ^ e < (n + k) / 2 ^ e → m / 2 ^ e < (m + k) / 2 ^ e →
    n / 2 ^ (e + 1) = (n + k) / 2 ^ (e + 1) →
    n / 2 ^ (e + 1) + 3 ≤ m / 2 ^ (e + 1) →
    (m + k) / 2 ^ (e + 1) = m / 2 ^ (e + 1) →
    3 * 2 ^ (e + 1) - k + 1 ≤ m - n →
    ∃ p a : ℕ, p.Prime ∧ p ≠ 2 ∧
      (n / p ^ a < (n + k) / p ^ a ↔ ¬ m / p ^ a < (m + k) / p ^ a)

theorem main : H1 → H2 → H3 → OMA.R_Erdos677_erdos_677_R1_H4_R2.H2 := by
  intro h1 h2 h3
  change ∀ n m k e : ℕ, 5 ≤ k → n + k ≤ m → k < 2 ^ (e + 1) →
    n / 2 ^ e < (n + k) / 2 ^ e →
    m / 2 ^ e < (m + k) / 2 ^ e →
    ¬ n / 2 ^ (e + 1) < (n + k) / 2 ^ (e + 1) →
    ¬ m / 2 ^ (e + 1) < (m + k) / 2 ^ (e + 1) →
    m / 2 ^ (e + 1) ≥ (n + k) / 2 ^ (e + 1) + 2 →
    ∃ p a : ℕ, p.Prime ∧ p ≠ 2 ∧
      (n / p ^ a < (n + k) / p ^ a ↔ ¬ m / p ^ a < (m + k) / p ^ a)
  intro n m k e hk hnm hkB hnq hmq hnB hmB hsep
  obtain ⟨he2, hndiv, hm_ge, hmkdiv, hn_lt_q, hq_le_n, hn_lt_B,
    hm_lt_q, hq_le_m, _hm_lt_B, hgap, hshift⟩ :=
    separated_cell_geometry hk hnm hkB hnq hmq hnB hmB hsep
  by_cases hd2 : m / 2 ^ (e + 1) = n / 2 ^ (e + 1) + 2
  · have hmkdiv2 : (m + k) / 2 ^ (e + 1) = n / 2 ^ (e + 1) + 2 := by omega
    have hsub2 : m / 2 ^ (e + 1) - n / 2 ^ (e + 1) = 2 := by omega
    rw [hsub2] at hshift
    have hshift_hi : m - n ≤ 2 * 2 ^ (e + 1) + k - 1 := by omega
    by_cases hB2k : 2 ^ (e + 1) ≤ 2 * k
    · have hshift_lo : 2 ^ (e + 1) + k + 1 ≤ m - n := by omega
      exact h1 n m k e hk he2 hgap hkB hB2k hnq hmq hndiv hd2 hmkdiv2 hshift_lo hshift_hi
    · have h2kB : 2 * k < 2 ^ (e + 1) := by omega
      have he3 : 3 ≤ e := by
        by_contra hlt
        rcases (show e = 0 ∨ e = 1 ∨ e = 2 by omega) with rfl | rfl | rfl <;>
          (norm_num at h2kB; omega)
      have hshift_lo : 2 * 2 ^ (e + 1) - k + 1 ≤ m - n := by omega
      exact h2 n m k e hk he3 hgap h2kB hnq hmq hndiv hd2 hmkdiv2 hshift_lo hshift_hi
  · have hm_ge3 : n / 2 ^ (e + 1) + 3 ≤ m / 2 ^ (e + 1) := by omega
    have hgap2B : n + k + 2 * 2 ^ (e + 1) + 1 ≤ m := by
      have hn_eq := Nat.div_add_mod n (2 ^ (e + 1))
      have hm_eq := Nat.div_add_mod m (2 ^ (e + 1))
      have hmul : 2 ^ (e + 1) * (n / 2 ^ (e + 1) + 3) ≤ 2 ^ (e + 1) * (m / 2 ^ (e + 1)) :=
        Nat.mul_le_mul_left (2 ^ (e + 1)) hm_ge3
      rw [mul_add] at hmul
      omega
    have hshift_3B_lo : 3 * 2 ^ (e + 1) - k + 1 ≤ m - n := by
      have h3B : 3 * 2 ^ (e + 1) ≤ (m / 2 ^ (e + 1) - n / 2 ^ (e + 1)) * 2 ^ (e + 1) :=
        Nat.mul_le_mul_right (2 ^ (e + 1)) (by omega)
      omega
    exact h3 n m k e hk he2 hgap2B hkB hnq hmq hndiv hm_ge3 hmkdiv hshift_3B_lo

end OMA.R_Erdos677_erdos_677_R1_H4_R2_H2_R2
