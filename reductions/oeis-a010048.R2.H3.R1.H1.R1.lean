import OMAReductions.R_oeis_a010048_R2_H3_R1

/-!
# Reduction R1 for OEIS A010048.R2.H3.R1.H1: integral monic lifting and Gauss reduction

Unconditionally proves:
1. `dickson 1 (1 : ℤ) k` is monic of degree `k` for every `k ≥ 1`.
2. The half-degree Dickson polynomial `Q : ℚ[X]` lifts to a monic, primitive integer
   polynomial `Q_Z : ℤ[X]` of degree `m` satisfying `Q_Z.map (Int.castRingHom ℚ) = Q`.
3. By Gauss's lemma, `Irreducible Q ↔ Irreducible Q_Z`, and because `Q_Z` is monic,
   any degree-1 factor of `Q_Z` in `ℤ[X]` has leading coefficient `±1` and hence yields
   an integer root `a : ℤ` of `Q_Z`.

Splits `OMA.R_oeis_a010048_R2_H3_R1.H1` into two clean integer-polynomial hypotheses:
- `H1`: `Q_Z` has no integer roots for `m > 10` with `2 * m ≠ 2 ^ r`.
- `H2`: `Q_Z` admits no factorization `f * g` in `ℤ[X]` with `2 ≤ f.natDegree` and
  `2 ≤ g.natDegree` for `m > 10` with `2 * m ≠ 2 ^ r`.
-/

namespace OMA.R_oeis_a010048_R2_H3_R1_H1_R1

open Finset Polynomial OMA.S_oeis_a010048 OMA.R_oeis_a010048_R2_H3_R1

private lemma dickson_int_deg_monic :
    ∀ k : ℕ, 1 ≤ k → (dickson 1 (1 : ℤ) k).natDegree = k ∧ (dickson 1 (1 : ℤ) k).Monic
  | 0, hk => absurd hk (by omega)
  | 1, _ => by
    simp [dickson_one]
  | 2, _ => by
    have h2 : dickson 1 (1 : ℤ) 2 = X ^ 2 - C (2 : ℤ) := by
      rw [dickson_two]
      norm_num
    rw [h2]
    exact ⟨by compute_degree!, monic_X_pow_sub_C (2 : ℤ) (by omega)⟩
  | k + 3, _ => by
    have ih1 := dickson_int_deg_monic (k + 2) (by omega)
    have ih0 := dickson_int_deg_monic (k + 1) (by omega)
    rw [dickson_add_two, map_one, one_mul]
    have hX : (X * dickson 1 (1 : ℤ) (k + 2)).Monic := monic_X.mul ih1.2
    have hXdeg : (X * dickson 1 (1 : ℤ) (k + 2)).natDegree = k + 3 := by
      rw [natDegree_mul X_ne_zero ih1.2.ne_zero, natDegree_X, ih1.1]
      omega
    have hlt : (dickson 1 (1 : ℤ) (k + 1)).natDegree < (X * dickson 1 (1 : ℤ) (k + 2)).natDegree := by
      rw [ih0.1, hXdeg]
      omega
    have hdeg_lt : (dickson 1 (1 : ℤ) (k + 1)).degree < (X * dickson 1 (1 : ℤ) (k + 2)).degree :=
      degree_lt_degree hlt
    exact ⟨by rw [natDegree_sub_eq_left_of_natDegree_lt hlt, hXdeg], hX.sub_of_left hdeg_lt⟩

private lemma fibonomial_self_eq_one (n : ℕ) : fibonomial n n = 1 := by
  unfold fibonomial
  have h1 : (∏ i ∈ range n, Nat.fib (n - i)) = ∏ i ∈ range n, Nat.fib (i + 1) := by
    rw [← Finset.prod_range_reflect (fun i => Nat.fib (i + 1)) n]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hi' : i < n := Finset.mem_range.mp hi
    congr 1
    omega
  rw [h1]
  have hpos : 0 < ∏ i ∈ range n, Nat.fib (i + 1) :=
    Finset.prod_pos fun i _ => Nat.fib_pos.mpr (Nat.succ_pos i)
  exact Nat.div_self hpos

private lemma Q_Z_monic_deg (m : ℕ) (hm : 1 ≤ m) :
    let Q_Z : ℤ[X] := C (fibonomial (2 * m) m : ℤ) +
      ∑ i ∈ range m, C (fibonomial (2 * m) (m + i + 1) : ℤ) * dickson 1 (1 : ℤ) (i + 1)
    Q_Z.Monic ∧ Q_Z.natDegree = m := by
  intro Q_Z
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hsplit : Q_Z =
      (C (fibonomial (2 * (k + 1)) (k + 1) : ℤ) +
        ∑ i ∈ range k, C (fibonomial (2 * (k + 1)) (k + 1 + i + 1) : ℤ) *
          dickson 1 (1 : ℤ) (i + 1)) +
      dickson 1 (1 : ℤ) (k + 1) := by
    simp only [Q_Z, Finset.sum_range_succ]
    have hidx : k + 1 + k + 1 = 2 * (k + 1) := by omega
    rw [hidx, fibonomial_self_eq_one, Nat.cast_one, map_one, one_mul, add_assoc]
  have htop := dickson_int_deg_monic (k + 1) (by omega)
  have hlow_le : (C (fibonomial (2 * (k + 1)) (k + 1) : ℤ) +
      ∑ i ∈ range k, C (fibonomial (2 * (k + 1)) (k + 1 + i + 1) : ℤ) *
        dickson 1 (1 : ℤ) (i + 1)).natDegree ≤ k := by
    refine le_trans (natDegree_add_le _ _) (max_le (by simp) ?_)
    refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
    have hi' : i < k := Finset.mem_range.mp hi
    refine le_trans (natDegree_C_mul_le _ _) ?_
    rw [(dickson_int_deg_monic (i + 1) (by omega)).1]
    omega
  have hlt : (C (fibonomial (2 * (k + 1)) (k + 1) : ℤ) +
      ∑ i ∈ range k, C (fibonomial (2 * (k + 1)) (k + 1 + i + 1) : ℤ) *
        dickson 1 (1 : ℤ) (i + 1)).natDegree < (dickson 1 (1 : ℤ) (k + 1)).natDegree := by
    rw [htop.1]
    omega
  have hdeg_lt : (C (fibonomial (2 * (k + 1)) (k + 1) : ℤ) +
      ∑ i ∈ range k, C (fibonomial (2 * (k + 1)) (k + 1 + i + 1) : ℤ) *
        dickson 1 (1 : ℤ) (i + 1)).degree < (dickson 1 (1 : ℤ) (k + 1)).degree :=
    degree_lt_degree hlt
  rw [hsplit]
  exact ⟨htop.2.add_of_right hdeg_lt, by rw [natDegree_add_eq_right_of_natDegree_lt hlt, htop.1]⟩

private lemma Q_Z_map_eq (m : ℕ) :
    (C (fibonomial (2 * m) m : ℤ) +
      ∑ i ∈ range m, C (fibonomial (2 * m) (m + i + 1) : ℤ) * dickson 1 (1 : ℤ) (i + 1)).map
        (Int.castRingHom ℚ) =
    C (fibonomial (2 * m) m : ℚ) +
      ∑ i ∈ range m, C (fibonomial (2 * m) (m + i + 1) : ℚ) * dickson 1 (1 : ℚ) (i + 1) := by
  simp [Polynomial.map_add, Polynomial.map_sum, Polynomial.map_mul, map_dickson]

private lemma isUnit_int_of_natDegree_eq_zero {f g : ℤ[X]}
    (hmon : (f * g).Monic) (hf0 : f.natDegree = 0) : IsUnit f := by
  have hlc : IsUnit f.leadingCoeff := by
    have hmul : f.leadingCoeff * g.leadingCoeff = 1 := by
      rw [← leadingCoeff_mul, hmon.leadingCoeff]
    exact isUnit_iff_exists_inv.mpr ⟨g.leadingCoeff, hmul⟩
  have heq : C (f.coeff 0) = f := (eq_C_of_natDegree_eq_zero hf0).symm
  rw [leadingCoeff, hf0] at hlc
  rw [← heq]
  exact hlc.map C

private lemma exists_int_root_of_natDegree_eq_one {f g : ℤ[X]}
    (hmon : (f * g).Monic) (hf1 : f.natDegree = 1) : ∃ a : ℤ, f.eval a = 0 := by
  have hlc_unit : IsUnit (f.coeff 1) := by
    have hmul : f.leadingCoeff * g.leadingCoeff = 1 := by
      rw [← leadingCoeff_mul, hmon.leadingCoeff]
    have hu : IsUnit f.leadingCoeff := isUnit_iff_exists_inv.mpr ⟨g.leadingCoeff, hmul⟩
    rwa [leadingCoeff, hf1] at hu
  have hsq : (f.coeff 1) * (f.coeff 1) = 1 := by
    rcases Int.isUnit_iff.mp hlc_unit with h | h <;> rw [h] <;> ring
  refine ⟨-(f.coeff 1) * f.coeff 0, ?_⟩
  rw [eval_eq_sum_range, hf1, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pow_zero, mul_one, pow_one]
  linear_combination -(f.coeff 0) * hsq

/-- `H1`: For `m > 10` with `2 * m ≠ 2 ^ r`, the monic integer lift `Q_Z` has no integer root. -/
def H1 : Prop :=
  ∀ m : ℕ, 10 < m → (∀ r : ℕ, 2 * m ≠ 2 ^ r) → ∀ a : ℤ,
    (C (fibonomial (2 * m) m : ℤ) +
      ∑ i ∈ range m, C (fibonomial (2 * m) (m + i + 1) : ℤ) * dickson 1 (1 : ℤ) (i + 1)).eval a ≠ 0

/-- `H2`: For `m > 10` with `2 * m ≠ 2 ^ r`, the monic integer lift `Q_Z` admits no factorization
`f * g` in `ℤ[X]` with `2 ≤ f.natDegree` and `2 ≤ g.natDegree`. -/
def H2 : Prop :=
  ∀ m : ℕ, 10 < m → (∀ r : ℕ, 2 * m ≠ 2 ^ r) → ∀ f g : ℤ[X],
    (C (fibonomial (2 * m) m : ℤ) +
      ∑ i ∈ range m, C (fibonomial (2 * m) (m + i + 1) : ℤ) * dickson 1 (1 : ℤ) (i + 1)) = f * g →
    2 ≤ f.natDegree → 2 ≤ g.natDegree → False

theorem main : H1 → H2 → OMA.R_oeis_a010048_R2_H3_R1.H1 := by
  intro h1 h2 m hm hpow
  dsimp only
  set Q_Z : ℤ[X] := C (fibonomial (2 * m) m : ℤ) +
    ∑ i ∈ range m, C (fibonomial (2 * m) (m + i + 1) : ℤ) * dickson 1 (1 : ℤ) (i + 1)
  have hQ_info := Q_Z_monic_deg m (by omega)
  have hmon : Q_Z.Monic := hQ_info.1
  have hdeg : Q_Z.natDegree = m := hQ_info.2
  rw [← Q_Z_map_eq m]
  rw [← (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hmon.isPrimitive)]
  refine ⟨?_, ?_⟩
  · intro hu
    have h0 : Q_Z.natDegree = 0 := natDegree_eq_zero_of_isUnit hu
    omega
  · intro f g hfg
    have hmon_fg : (f * g).Monic := hfg ▸ hmon
    have hf_ne : f ≠ 0 := left_ne_zero_of_mul (hfg ▸ hmon.ne_zero)
    have hg_ne : g ≠ 0 := right_ne_zero_of_mul (hfg ▸ hmon.ne_zero)
    have hsum : f.natDegree + g.natDegree = m := by
      rw [← natDegree_mul hf_ne hg_ne, ← hfg, hdeg]
    by_cases hf0 : f.natDegree = 0
    · exact Or.inl (isUnit_int_of_natDegree_eq_zero hmon_fg hf0)
    · by_cases hg0 : g.natDegree = 0
      · have hmon_gf : (g * f).Monic := by rwa [mul_comm]
        exact Or.inr (isUnit_int_of_natDegree_eq_zero hmon_gf hg0)
      · exfalso
        by_cases hf1 : f.natDegree = 1
        · obtain ⟨a, ha⟩ := exists_int_root_of_natDegree_eq_one hmon_fg hf1
          exact h1 m hm hpow a (by change Q_Z.eval a = 0; rw [hfg, eval_mul, ha, zero_mul])
        · by_cases hg1 : g.natDegree = 1
          · have hmon_gf : (g * f).Monic := by rwa [mul_comm]
            obtain ⟨a, ha⟩ := exists_int_root_of_natDegree_eq_one hmon_gf hg1
            exact h1 m hm hpow a (by change Q_Z.eval a = 0; rw [hfg, eval_mul, ha, mul_zero])
          · exact h2 m hm hpow f g hfg (by omega) (by omega)

end OMA.R_oeis_a010048_R2_H3_R1_H1_R1
