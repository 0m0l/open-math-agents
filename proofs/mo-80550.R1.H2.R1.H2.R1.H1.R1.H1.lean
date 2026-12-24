import OMAReductions.R_mo_80550_R1_H2_R1_H2_R1_H1_R1

/-!
# Right-offset ratio monotonicity for `mo-80550.R1.H2.R1.H2.R1.H1.R1.H1`

For positive integers `s ≤ t` and `i < r` with `i + r = v ≥ 2`, every factor
`k ∈ Finset.range v` satisfies the strict inequality
`(s + k + 1) * (s + v + k + 1) * (t + i + k + 1) ^ 2 < (t + k + 1) * (t + v + k + 1) * (s + r + k + 1) ^ 2`.
Multiplying over `k ∈ Finset.range v` gives `P (2 * v) s * P v (t + i) ^ 2 < P (2 * v) t * P v (s + r) ^ 2`.
-/

namespace OMA.Mo80550H1

private lemma prod_double_eq (v z : ℕ) :
    (∏ k ∈ Finset.range (2 * v), (z + k + 1)) =
      ∏ k ∈ Finset.range v, ((z + k + 1) * (z + v + k + 1)) := by
  rw [two_mul, Finset.prod_range_add, Finset.prod_mul_distrib]
  refine congrArg _ (Finset.prod_congr rfl fun k _ => ?_)
  ring

private lemma factor_lt {i v r t s k : ℕ} (hir : i < r) (hsum : i + r = v) (hst : s ≤ t) :
    (s + k + 1) * (s + v + k + 1) * (t + i + k + 1) ^ 2 <
      (t + k + 1) * (t + v + k + 1) * (s + r + k + 1) ^ 2 := by
  have h1 : (s + k + 1) * (s + v + k + 1) * (t + i + k + 1) ^ 2 <
      (s + k + 1) * (s + v + k + 1) * (t + r + k + 1) ^ 2 := by
    have hpos : 0 < (s + k + 1) * (s + v + k + 1) := by positivity
    have hsq : (t + i + k + 1) ^ 2 < (t + r + k + 1) ^ 2 := by nlinarith
    exact Nat.mul_lt_mul_of_pos_left hsq hpos
  have h2 : (s + k + 1) * (s + v + k + 1) * (t + r + k + 1) ^ 2 ≤
      (t + k + 1) * (t + v + k + 1) * (s + r + k + 1) ^ 2 := by
    zify
    have hdiff : ((t : ℤ) + k + 1) * ((t : ℤ) + v + k + 1) * ((s : ℤ) + r + k + 1) ^ 2 -
        ((s : ℤ) + k + 1) * ((s : ℤ) + v + k + 1) * ((t : ℤ) + r + k + 1) ^ 2 =
        ((t : ℤ) - s) *
          (((r : ℤ) - i) * ((s : ℤ) + k + 1) * ((t : ℤ) + k + 1) +
            (r : ℤ) ^ 2 * ((s : ℤ) + k + 1 + ((t : ℤ) + k + 1) + v)) := by
      have hvz : (v : ℤ) = i + r := by exact_mod_cast hsum.symm
      rw [hvz]
      ring
    have hts : (0 : ℤ) ≤ (t : ℤ) - s := by omega
    have hri : (0 : ℤ) ≤ (r : ℤ) - i := by omega
    have hnonneg : (0 : ℤ) ≤ ((t : ℤ) - s) *
        (((r : ℤ) - i) * ((s : ℤ) + k + 1) * ((t : ℤ) + k + 1) +
          (r : ℤ) ^ 2 * ((s : ℤ) + k + 1 + ((t : ℤ) + k + 1) + v)) := by
      positivity
    linarith
  exact lt_of_lt_of_le h1 h2

end OMA.Mo80550H1

theorem OMA.solution : OMA.R_mo_80550_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro i v r t s _ hv hir hsum _ _ _ _ _ _ hst _
  have hne : (Finset.range v).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hprod :
      ∏ k ∈ Finset.range v, ((s + k + 1) * (s + v + k + 1) * (t + i + k + 1) ^ 2) <
      ∏ k ∈ Finset.range v, ((t + k + 1) * (t + v + k + 1) * (s + r + k + 1) ^ 2) :=
    Finset.prod_lt_prod_of_nonempty (fun k _ => by positivity)
      (fun k _ => OMA.Mo80550H1.factor_lt hir hsum hst) hne
  have hlhs :
      ∏ k ∈ Finset.range v, ((s + k + 1) * (s + v + k + 1) * (t + i + k + 1) ^ 2) =
      (∏ k ∈ Finset.range (2 * v), (s + k + 1)) * (∏ k ∈ Finset.range v, (t + i + k + 1)) ^ 2 := by
    rw [Finset.prod_mul_distrib, ← Finset.prod_pow, OMA.Mo80550H1.prod_double_eq]
  have hrhs :
      ∏ k ∈ Finset.range v, ((t + k + 1) * (t + v + k + 1) * (s + r + k + 1) ^ 2) =
      (∏ k ∈ Finset.range (2 * v), (t + k + 1)) * (∏ k ∈ Finset.range v, (s + r + k + 1)) ^ 2 := by
    rw [Finset.prod_mul_distrib, ← Finset.prod_pow, OMA.Mo80550H1.prod_double_eq]
  rw [hlhs, hrhs] at hprod
  exact ne_of_gt hprod
