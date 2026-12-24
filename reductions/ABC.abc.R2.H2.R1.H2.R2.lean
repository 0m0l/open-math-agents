import OMAReductions.R_ABC_abc_R2_H2_R1

/-!
# Iterated quartic lift: from fourth-power to sixteenth-power differences

`ABC.abc.R2.H2.R1.H2` asks for a uniform bound on `v` over coprime pairs `0 < u < v` whose
collapsed radical `rad u * rad (v ^ 4 - u ^ 4) * rad v` raised to `1 + 1 / k` is below `v ^ 4`.

The quartic map of `ABC.abc.R2` sends a coprime triple `A + B = C` to
`A ^ 4 + B (C + A) (C ^ 2 + A ^ 2) = C ^ 4`. Applied to `u ^ 4 + (v ^ 4 - u ^ 4) = v ^ 4` it
gives the sixteenth-power difference `v ^ 16 - u ^ 16 = (v ^ 4 - u ^ 4) (v ^ 4 + u ^ 4) (v ^ 8 + u ^ 8)`.
Its radical grows by at most `(v ^ 4 + u ^ 4) (v ^ 8 + u ^ 8) ≤ 4 * (v ^ 4) ^ 3`, so an
exceptional fourth-power pair at exponent `1 + 1 / k` is an exceptional sixteenth-power pair
at exponent `1 + δ` with `δ = 1 / (8 (k + 1))` (the radical transfer lemma of `ABC.abc.R2`),
once `v ^ 4` is large. Iterating the lift therefore reduces the step to the thinner family in
which both outer terms are sixteenth powers.

* `H1` (elementary): `rad (v ^ 16 - u ^ 16) ≤ 4 * v ^ 12 * rad (v ^ 4 - u ^ 4)` for `u < v`.
* `H2` (the height bound on the sixteenth-power family): for every `k ≥ 1` there is `M`
  bounding `v` whenever `0 < u < v` are coprime and
  `(rad u * rad (v ^ 16 - u ^ 16) * rad v) ^ (1 + 1 / k) < v ^ 16`.
-/

namespace OMA.R_ABC_abc_R2_H2_R1_H2_R2

/-- The radical of the sixteenth-power difference exceeds that of the fourth-power difference
by at most the factor `4 * v ^ 12`. -/
def H1 : Prop :=
  ∀ u v : ℕ, u < v →
    ABC.radical (v ^ 16 - u ^ 16) ≤ 4 * v ^ 12 * ABC.radical (v ^ 4 - u ^ 4)

/-- Height bound for exceptional sixteenth-power differences, with reciprocal-integer
exponents. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ M : ℕ, ∀ u v : ℕ, 0 < u → u < v → u.Coprime v →
    ((ABC.radical u * ABC.radical (v ^ 16 - u ^ 16) * ABC.radical v : ℕ) : ℝ) ^
      (1 + (1 : ℝ) / (k : ℝ)) < (v : ℝ) ^ 16 → v ≤ M

lemma one_le_radical (n : ℕ) : 1 ≤ ABC.radical n := by
  unfold ABC.radical
  exact Finset.one_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).one_le

theorem main : H1 → H2 → OMA.R_ABC_abc_R2_H2_R1.H2 := by
  intro h1 h2 k hk
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hε : (0 : ℝ) < 1 / (k : ℝ) := by positivity
  obtain ⟨δ, hδ, N, hN⟩ := OMA.R_ABC_abc_R2.radical_transfer (1 / (k : ℝ)) hε
  obtain ⟨k', hk'⟩ := exists_nat_gt (1 / δ)
  have hk'0 : (0 : ℝ) < (k' : ℝ) := lt_trans (by positivity) hk'
  have hk'1 : 1 ≤ k' := Nat.cast_pos.mp hk'0
  have hk'δ : (1 : ℝ) / (k' : ℝ) ≤ δ := by
    have hmul : (1 : ℝ) < (k' : ℝ) * δ := (div_lt_iff₀ hδ).mp hk'
    rw [div_le_iff₀ hk'0]
    linarith
  obtain ⟨M', hM'⟩ := h2 k' hk'1
  refine ⟨max N M', fun u v hu huv hcop hlt => ?_⟩
  by_cases hNv : N ≤ v ^ 4
  · have hRr : ABC.radical u * ABC.radical (v ^ 16 - u ^ 16) * ABC.radical v ≤
        4 * (v ^ 4) ^ 3 * (ABC.radical u * ABC.radical (v ^ 4 - u ^ 4) * ABC.radical v) := by
      have h := h1 u v huv
      calc ABC.radical u * ABC.radical (v ^ 16 - u ^ 16) * ABC.radical v
          ≤ ABC.radical u * (4 * v ^ 12 * ABC.radical (v ^ 4 - u ^ 4)) * ABC.radical v := by
            gcongr
        _ = 4 * (v ^ 4) ^ 3 *
              (ABC.radical u * ABC.radical (v ^ 4 - u ^ 4) * ABC.radical v) := by ring
    have hR1 : 1 ≤ ABC.radical u * ABC.radical (v ^ 16 - u ^ 16) * ABC.radical v := by
      simpa using Nat.mul_le_mul (Nat.mul_le_mul (one_le_radical u)
        (one_le_radical (v ^ 16 - u ^ 16))) (one_le_radical v)
    generalize ABC.radical u * ABC.radical (v ^ 4 - u ^ 4) * ABC.radical v = r at hlt hRr
    have hv4 : 0 < v ^ 4 := pow_pos (by omega) 4
    have hrlt : (r : ℝ) ^ (1 + 1 / (k : ℝ)) < ((v ^ 4 : ℕ) : ℝ) := by
      push_cast
      exact hlt
    have hT := hN (v ^ 4) r _ hNv hv4 hrlt hRr
    have hR1' : (1 : ℝ) ≤
        ((ABC.radical u * ABC.radical (v ^ 16 - u ^ 16) * ABC.radical v : ℕ) : ℝ) :=
      Nat.one_le_cast.mpr hR1
    have hle := Real.rpow_le_rpow_of_exponent_le hR1'
      (by linarith : 1 + 1 / (k' : ℝ) ≤ 1 + δ)
    have hcast : ((v ^ 4 : ℕ) : ℝ) ^ 4 = (v : ℝ) ^ 16 := by
      push_cast
      ring
    have hfin : ((ABC.radical u * ABC.radical (v ^ 16 - u ^ 16) * ABC.radical v : ℕ) : ℝ) ^
        (1 + 1 / (k' : ℝ)) < (v : ℝ) ^ 16 := by linarith
    exact (hM' u v hu huv hcop hfin).trans (le_max_right _ _)
  · have hv : v ≤ v ^ 4 := Nat.le_self_pow (by norm_num) v
    exact le_max_of_le_left (by omega)

end OMA.R_ABC_abc_R2_H2_R1_H2_R2
