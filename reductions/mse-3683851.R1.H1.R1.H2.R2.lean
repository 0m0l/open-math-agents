import OMAReductions.R_mse_3683851_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mse_3683851_R1_H1_R1_H2_R2

-- The finite initial range.
def H1 : Prop :=
  ∀ n k : ℕ, 126 < n → n ≤ 100000000 → n ≤ k ^ 2 →
    ∃ p : ℕ, p.Prime ∧ n ≤ p ∧ p < n + k

-- Strict records among gaps with a left endpoint at least 127.
def H2 : Prop :=
  ∀ p q : ℕ, 100000000 ≤ p → p.Prime → q.Prime → p < q →
    (∀ r, p < r → r < q → ¬ r.Prime) →
    (∀ a b, 127 ≤ a → a < p → a.Prime → b.Prime → a < b →
      (∀ r, a < r → r < b → ¬ r.Prime) → b - a < q - p) →
      (q - p - 1) ^ 2 ≤ p

theorem consecutive_after (p : ℕ) :
    ∃ q, q.Prime ∧ p < q ∧ ∀ r, p < r → r < q → ¬ r.Prime := by
  classical
  have h : ∃ q, p < q ∧ q.Prime := Nat.exists_infinite_primes (p + 1)
  obtain ⟨hpq, hq⟩ := Nat.find_spec h
  refine ⟨Nat.find h, hq, hpq, ?_⟩
  intro r hrp hrq hr
  exact Nat.find_min h hrq ⟨hrp, hr⟩

private theorem gap_bound (h1 : H1) (h2 : H2) {p q : ℕ} (hp : 127 ≤ p)
    (hpPrime : p.Prime) (hqPrime : q.Prime) (hpq : p < q)
    (hbetween : ∀ r, p < r → r < q → ¬ r.Prime) : (q - p - 1) ^ 2 ≤ p := by
  classical
  -- Use the first gap at least as long as the given gap.
  have hex : ∃ a, 127 ≤ a ∧ a.Prime ∧ ∃ b, b.Prime ∧ a < b ∧
      (∀ r, a < r → r < b → ¬ r.Prime) ∧ q - p ≤ b - a :=
    ⟨p, hp, hpPrime, q, hqPrime, hpq, hbetween, le_rfl⟩
  let a := Nat.find hex
  obtain ⟨ha, haPrime, b, hbPrime, hab, habBetween, hgap⟩ := Nat.find_spec hex
  have hap : a ≤ p := Nat.find_min' hex
    ⟨hp, hpPrime, q, hqPrime, hpq, hbetween, le_rfl⟩
  have hsquare : (b - a - 1) ^ 2 ≤ a := by
    by_cases hlarge : 100000000 ≤ a
    · apply h2 a b hlarge haPrime hbPrime hab habBetween
      intro c d hc hca hcPrime hdPrime hcd hcdBetween
      by_contra! hle
      exact Nat.find_min hex hca ⟨hc, hcPrime, d, hdPrime, hcd, hcdBetween, hgap.trans hle⟩
    · by_contra! hlt
      obtain ⟨r, hr, har, hrb⟩ := h1 (a + 1) (b - a - 1)
        (by omega) (by omega) hlt
      exact habBetween r (by omega) (by omega) hr
  have hsub : q - p - 1 ≤ b - a - 1 := by omega
  calc
    (q - p - 1) ^ 2 ≤ (b - a - 1) ^ 2 := Nat.pow_le_pow_left hsub _
    _ ≤ a := hsquare
    _ ≤ p := hap

private theorem windows (h1 : H1) (h2 : H2) (n k : ℕ) (hn : 126 < n) (hnk : n ≤ k ^ 2) :
    ∃ p : ℕ, p.Prime ∧ n ≤ p ∧ p < n + k := by
  by_cases hnp : n.Prime
  · have hk : k ≠ 0 := by
      rintro rfl
      simp at hnk
      omega
    exact ⟨n, hnp, le_rfl, by omega⟩
  have hpRange : 127 ≤ n - 1 := by
    by_contra! h
    have he : n = 127 := by omega
    exact hnp (he ▸ (by norm_num : Nat.Prime 127))
  let p := Nat.findGreatest Nat.Prime (n - 1)
  have hp127 : 127 ≤ p := Nat.le_findGreatest hpRange (by norm_num)
  have hp : p.Prime := Nat.findGreatest_spec hpRange (by norm_num : Nat.Prime 127)
  have hpn : p < n := by
    have := Nat.findGreatest_le (P := Nat.Prime) (n - 1)
    omega
  obtain ⟨q, hq, hpq, hbetween⟩ := consecutive_after p
  have hnq : n ≤ q := by
    by_contra! h
    exact Nat.findGreatest_is_greatest hpq (by omega : q ≤ n - 1) hq
  have hgap := gap_bound h1 h2 hp127 hp hq hpq hbetween
  have hk : q - p - 1 < k := by
    by_contra! h
    have hh := Nat.pow_le_pow_left h 2
    omega
  exact ⟨q, hq, hnq, by omega⟩

theorem main : H1 → H2 → OMA.R_mse_3683851_R1_H1_R1.H2 := by
  intro h1 h2
  exact windows h1 h2

end OMA.R_mse_3683851_R1_H1_R1_H2_R2
