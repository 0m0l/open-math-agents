-- Credit: @MBimrose
import OMAReductions.R_oeis_a197988_R1
import Mathlib
/-!
# A197988, sub-reduction R1.H2.R3: the reflection branch's generating function

`OMA.R_oeis_a197988_R1.H2` says the reflection-fixed marked classes have the generating
function `X(2X^5+3X^4+4X^3+4X^2+4X+1) / ((1-X)^2(1+X)^2(1+X+X^2))`.

This file removes the whole power-series/algebra part of that step.  The closed form
`r n = n-1 + (if n odd then 1 else n) - (if 3 | n then 1 else 0)` (with `r 0 = 0`) of the
reflection counts is proved to satisfy the identity (`series_identity`, sorry-free, by
coefficient comparison and a 7-term linear recurrence), and the only remaining input is the
per-`n` combinatorial count `H1`, plus the conjugacy fact `H2` that all involutions of
`Equiv.Perm (Fin 3)` other than the identity are conjugate to `swap 0 1`.
-/
namespace OMA.R_oeis_a197988_R1_H2_R3
open OMA.S_oeis_a197988 PowerSeries MulAction
open scoped Pointwise
noncomputable section

/-- The corner subgroup of a marked class, exactly as in `OMA.R_oeis_a197988_R1.H2`. -/
private noncomputable abbrev symm (n : ℕ) (c : Classes (boundary n)) : Subgroup (Equiv.Perm (Fin 3)) := by
    classical
    let M := c.out.val
    let d := if h : ∃ z ∈ outside M, boundaryWord M z = boundary n ∨
        boundaryWord M z = (boundary n).reverse then Classical.choose h else M.root
    let corners (i : Fin 3) : Set (Fin M.size) :=
      let j := (2*n+1)*i.val
      let k := if boundaryWord M d = boundary n then j else (boundary n).length-2-j
      let z := (face M ^ k) d
      {z,M.flip z}
    let D : Subgroup (Equiv.Perm (Fin M.size)) :=
      Subgroup.centralizer {M.flip} ⊓
      (stabilizer (ConjAct (Equiv.Perm (Fin M.size))) ({M.turn,M.turn⁻¹} : Set _)).comap
        (ConjAct.toConjAct : Equiv.Perm (Fin M.size) ≃* _).toMonoidHom ⊓
      stabilizer (Equiv.Perm (Fin M.size)) {z | z ∈ outside M ∨ M.flip z ∈ outside M}
    exact Subgroup.closure {s | ∃ h ∈ D, ∀ i, h • corners i = corners (s i)}

/-- Marked classes fixed by `g`: the count that `OMA.R_oeis_a197988_R1.H2` constrains. -/
private noncomputable abbrev fixed (n : ℕ) (g : Equiv.Perm (Fin 3)) : ℕ :=
  Nat.card (Σ c : Classes (boundary n), fixedBy ((Equiv.Perm (Fin 3)) ⧸ symm n c) g)

/-- The mod-6 closed form of the reflection counts (Ledger L402/L674), without `% 6`:
`r n = n - 1 + (if n odd then 1 else n) - (if 3 | n then 1 else 0)`, and `r 0 = 0`. -/
private def r (n : ℕ) : ℚ :=
  if n = 0 then 0
  else (n : ℚ) - 1 + (if n % 2 = 1 then (1 : ℚ) else (n : ℚ)) - (if n % 3 = 0 then 1 else 0)

theorem r_zero : r 0 = 0 := by simp [r]

theorem r_1 : r 1 = 1 := by norm_num [r]

theorem r_2 : r 2 = 3 := by norm_num [r]

theorem r_3 : r 3 = 2 := by norm_num [r]

theorem r_4 : r 4 = 7 := by norm_num [r]

theorem r_5 : r 5 = 5 := by norm_num [r]

theorem r_6 : r 6 = 10 := by norm_num [r]

theorem r_7 : r 7 = 7 := by norm_num [r]

theorem r_8 : r 8 = 15 := by norm_num [r]

theorem r_9 : r 9 = 8 := by norm_num [r]

/-- The 7-term weight vector `1,1,-1,-2,-1,1,1` annihilates `r`: the weights sum to 0, and
they vanish on every parity class, on every class of `j` modulo 3, and `sum_j d_j * j = 0`. -/
theorem r_comb (m : ℕ) (hm : 7 ≤ m) :
    r m + r (m - 1) - r (m - 2) - 2 * r (m - 3) - r (m - 4) + r (m - 5) + r (m - 6) = 0 := by
  have h0 : m ≠ 0 := by omega
  have nz1 : m - 1 ≠ 0 := by omega
  have nz2 : m - 2 ≠ 0 := by omega
  have nz3 : m - 3 ≠ 0 := by omega
  have nz4 : m - 4 ≠ 0 := by omega
  have nz5 : m - 5 ≠ 0 := by omega
  have nz6 : m - 6 ≠ 0 := by omega
  have hm1 : 1 ≤ m := by omega
  have hm2 : 2 ≤ m := by omega
  have hm3 : 3 ≤ m := by omega
  have hm4 : 4 ≤ m := by omega
  have hm5 : 5 ≤ m := by omega
  have hm6 : 6 ≤ m := by omega
  have c1 : ((m - 1 : ℕ) : ℚ) = (m : ℚ) - 1 := by rw [Nat.cast_sub hm1]; norm_num
  have c2 : ((m - 2 : ℕ) : ℚ) = (m : ℚ) - 2 := by rw [Nat.cast_sub hm2]; norm_num
  have c3 : ((m - 3 : ℕ) : ℚ) = (m : ℚ) - 3 := by rw [Nat.cast_sub hm3]; norm_num
  have c4 : ((m - 4 : ℕ) : ℚ) = (m : ℚ) - 4 := by rw [Nat.cast_sub hm4]; norm_num
  have c5 : ((m - 5 : ℕ) : ℚ) = (m : ℚ) - 5 := by rw [Nat.cast_sub hm5]; norm_num
  have c6 : ((m - 6 : ℕ) : ℚ) = (m : ℚ) - 6 := by rw [Nat.cast_sub hm6]; norm_num
  obtain ⟨s, hs, hms⟩ : ∃ s, s < 6 ∧ m % 6 = s := ⟨m % 6, Nat.mod_lt _ (by norm_num), rfl⟩
  interval_cases s
  · -- m % 6 = 0
    have hm2 : m % 2 = 0 := by omega
    have hm3 : m % 3 = 0 := by omega
    have hp1 : (m - 1) % 2 = 1 := by omega
    have hq1 : (m - 1) % 3 = 2 := by omega
    have hp2 : (m - 2) % 2 = 0 := by omega
    have hq2 : (m - 2) % 3 = 1 := by omega
    have hp3 : (m - 3) % 2 = 1 := by omega
    have hq3 : (m - 3) % 3 = 0 := by omega
    have hp4 : (m - 4) % 2 = 0 := by omega
    have hq4 : (m - 4) % 3 = 2 := by omega
    have hp5 : (m - 5) % 2 = 1 := by omega
    have hq5 : (m - 5) % 3 = 1 := by omega
    have hp6 : (m - 6) % 2 = 0 := by omega
    have hq6 : (m - 6) % 3 = 0 := by omega
    simp [r, h0, nz1, nz2, nz3, nz4, nz5, nz6, hm2, hm3, hp1, hq1, hp2, hq2, hp3, hq3, hp4, hq4, hp5, hq5, hp6, hq6]
    rw [c1, c2, c3, c4, c5, c6]
    ring
  · -- m % 6 = 1
    have hm2 : m % 2 = 1 := by omega
    have hm3 : m % 3 = 1 := by omega
    have hp1 : (m - 1) % 2 = 0 := by omega
    have hq1 : (m - 1) % 3 = 0 := by omega
    have hp2 : (m - 2) % 2 = 1 := by omega
    have hq2 : (m - 2) % 3 = 2 := by omega
    have hp3 : (m - 3) % 2 = 0 := by omega
    have hq3 : (m - 3) % 3 = 1 := by omega
    have hp4 : (m - 4) % 2 = 1 := by omega
    have hq4 : (m - 4) % 3 = 0 := by omega
    have hp5 : (m - 5) % 2 = 0 := by omega
    have hq5 : (m - 5) % 3 = 2 := by omega
    have hp6 : (m - 6) % 2 = 1 := by omega
    have hq6 : (m - 6) % 3 = 1 := by omega
    simp [r, h0, nz1, nz2, nz3, nz4, nz5, nz6, hm2, hm3, hp1, hq1, hp2, hq2, hp3, hq3, hp4, hq4, hp5, hq5, hp6, hq6]
    rw [c1, c2, c3, c4, c5, c6]
    ring
  · -- m % 6 = 2
    have hm2 : m % 2 = 0 := by omega
    have hm3 : m % 3 = 2 := by omega
    have hp1 : (m - 1) % 2 = 1 := by omega
    have hq1 : (m - 1) % 3 = 1 := by omega
    have hp2 : (m - 2) % 2 = 0 := by omega
    have hq2 : (m - 2) % 3 = 0 := by omega
    have hp3 : (m - 3) % 2 = 1 := by omega
    have hq3 : (m - 3) % 3 = 2 := by omega
    have hp4 : (m - 4) % 2 = 0 := by omega
    have hq4 : (m - 4) % 3 = 1 := by omega
    have hp5 : (m - 5) % 2 = 1 := by omega
    have hq5 : (m - 5) % 3 = 0 := by omega
    have hp6 : (m - 6) % 2 = 0 := by omega
    have hq6 : (m - 6) % 3 = 2 := by omega
    simp [r, h0, nz1, nz2, nz3, nz4, nz5, nz6, hm2, hm3, hp1, hq1, hp2, hq2, hp3, hq3, hp4, hq4, hp5, hq5, hp6, hq6]
    rw [c1, c2, c3, c4, c5, c6]
    ring
  · -- m % 6 = 3
    have hm2 : m % 2 = 1 := by omega
    have hm3 : m % 3 = 0 := by omega
    have hp1 : (m - 1) % 2 = 0 := by omega
    have hq1 : (m - 1) % 3 = 2 := by omega
    have hp2 : (m - 2) % 2 = 1 := by omega
    have hq2 : (m - 2) % 3 = 1 := by omega
    have hp3 : (m - 3) % 2 = 0 := by omega
    have hq3 : (m - 3) % 3 = 0 := by omega
    have hp4 : (m - 4) % 2 = 1 := by omega
    have hq4 : (m - 4) % 3 = 2 := by omega
    have hp5 : (m - 5) % 2 = 0 := by omega
    have hq5 : (m - 5) % 3 = 1 := by omega
    have hp6 : (m - 6) % 2 = 1 := by omega
    have hq6 : (m - 6) % 3 = 0 := by omega
    simp [r, h0, nz1, nz2, nz3, nz4, nz5, nz6, hm2, hm3, hp1, hq1, hp2, hq2, hp3, hq3, hp4, hq4, hp5, hq5, hp6, hq6]
    rw [c1, c2, c3, c4, c5, c6]
    ring
  · -- m % 6 = 4
    have hm2 : m % 2 = 0 := by omega
    have hm3 : m % 3 = 1 := by omega
    have hp1 : (m - 1) % 2 = 1 := by omega
    have hq1 : (m - 1) % 3 = 0 := by omega
    have hp2 : (m - 2) % 2 = 0 := by omega
    have hq2 : (m - 2) % 3 = 2 := by omega
    have hp3 : (m - 3) % 2 = 1 := by omega
    have hq3 : (m - 3) % 3 = 1 := by omega
    have hp4 : (m - 4) % 2 = 0 := by omega
    have hq4 : (m - 4) % 3 = 0 := by omega
    have hp5 : (m - 5) % 2 = 1 := by omega
    have hq5 : (m - 5) % 3 = 2 := by omega
    have hp6 : (m - 6) % 2 = 0 := by omega
    have hq6 : (m - 6) % 3 = 1 := by omega
    simp [r, h0, nz1, nz2, nz3, nz4, nz5, nz6, hm2, hm3, hp1, hq1, hp2, hq2, hp3, hq3, hp4, hq4, hp5, hq5, hp6, hq6]
    rw [c1, c2, c3, c4, c5, c6]
    ring
  · -- m % 6 = 5
    have hm2 : m % 2 = 1 := by omega
    have hm3 : m % 3 = 2 := by omega
    have hp1 : (m - 1) % 2 = 0 := by omega
    have hq1 : (m - 1) % 3 = 1 := by omega
    have hp2 : (m - 2) % 2 = 1 := by omega
    have hq2 : (m - 2) % 3 = 0 := by omega
    have hp3 : (m - 3) % 2 = 0 := by omega
    have hq3 : (m - 3) % 3 = 2 := by omega
    have hp4 : (m - 4) % 2 = 1 := by omega
    have hq4 : (m - 4) % 3 = 1 := by omega
    have hp5 : (m - 5) % 2 = 0 := by omega
    have hq5 : (m - 5) % 3 = 0 := by omega
    have hp6 : (m - 6) % 2 = 1 := by omega
    have hq6 : (m - 6) % 3 = 2 := by omega
    simp [r, h0, nz1, nz2, nz3, nz4, nz5, nz6, hm2, hm3, hp1, hq1, hp2, hq2, hp3, hq3, hp4, hq4, hp5, hq5, hp6, hq6]
    rw [c1, c2, c3, c4, c5, c6]
    ring



/-! ### Coefficient algebra -/

lemma coeff_X_pow_mk (k : ℕ) (f : ℕ → ℚ) (h0 : f 0 = 0) (m : ℕ) :
    coeff m ((X : ℚ⟦X⟧) ^ k * PowerSeries.mk f) = f (m - k) := by
  rw [coeff_X_pow_mul']
  by_cases h : k ≤ m
  · simp [h]
  · rw [if_neg h]
    have hk : m - k = 0 := by omega
    rw [hk, h0]

lemma coeff_X_mul_mk (f : ℕ → ℚ) (h0 : f 0 = 0) (m : ℕ) :
    coeff m ((X : ℚ⟦X⟧) * PowerSeries.mk f) = f (m - 1) := by
  have h := coeff_X_pow_mk 1 f h0 m
  simpa using h

lemma coeff_C_X_pow (c : ℚ) (k m : ℕ) :
    coeff m ((C c : ℚ⟦X⟧) * X ^ k) = if m = k then c else 0 := by
  rw [coeff_C_mul, coeff_X_pow]
  split_ifs <;> simp

/-- Coefficient of `D * PowerSeries.mk f` where `D = (1-X)^2 (1+X)^2 (1+X+X^2)`. -/
theorem coeff_D_mul (f : ℕ → ℚ) (h0 : f 0 = 0) (m : ℕ) :
    coeff m ((1 - (X : ℚ⟦X⟧)) ^ 2 * (1 + X) ^ 2 * (1 + X + X ^ 2) * PowerSeries.mk f)
      = f m + f (m - 1) - f (m - 2) - 2 * f (m - 3) - f (m - 4)
        + f (m - 5) + f (m - 6) := by
  have hD : (1 - (X : ℚ⟦X⟧)) ^ 2 * (1 + X) ^ 2 * (1 + X + X ^ 2)
      = 1 + X - X ^ 2 - 2 * X ^ 3 - X ^ 4 + X ^ 5 + X ^ 6 := by ring
  rw [hD, ← map_one (PowerSeries.C (R := ℚ)), ← map_ofNat PowerSeries.C (R := ℚ) 2]
  simp only [add_mul, sub_mul, map_add, map_sub, coeff_C_mul, coeff_mk,
    coeff_X_mul_mk _ h0, coeff_X_pow_mk _ _ h0, mul_assoc]
  ring

/-- Coefficients of the mirrored numerator `X (2X^5+3X^4+4X^3+4X^2+4X+1)`. -/
theorem coeff_P_num (m : ℕ) :
    coeff m ((X : ℚ⟦X⟧) * (2 * X ^ 5 + 3 * X ^ 4 + 4 * X ^ 3 + 4 * X ^ 2 + 4 * X + 1))
      = (if m = 1 then 1 else 0) + (if m = 2 then 4 else 0) + (if m = 3 then 4 else 0)
        + (if m = 4 then 4 else 0) + (if m = 5 then 3 else 0) + (if m = 6 then 2 else 0) := by
  have hP : (X : ℚ⟦X⟧) * (2 * X ^ 5 + 3 * X ^ 4 + 4 * X ^ 3 + 4 * X ^ 2 + 4 * X + 1)
      = C (1 : ℚ) * X ^ 1 + C (4 : ℚ) * X ^ 2 + C (4 : ℚ) * X ^ 3
        + C (4 : ℚ) * X ^ 4 + C (3 : ℚ) * X ^ 5 + C (2 : ℚ) * X ^ 6 := by
    rw [← map_one (PowerSeries.C (R := ℚ)), ← map_ofNat PowerSeries.C (R := ℚ) 4,
      ← map_ofNat PowerSeries.C (R := ℚ) 3, ← map_ofNat PowerSeries.C (R := ℚ) 2]
    ring
  rw [hP]
  simp only [map_add, coeff_C_X_pow]

/-- **The reflection series identity**, for the explicit closed form `r`. -/
theorem series_identity :
    PowerSeries.mk r * ((1 - (X : ℚ⟦X⟧)) ^ 2 * (1 + X) ^ 2 * (1 + X + X ^ 2))
      = X * (2 * X ^ 5 + 3 * X ^ 4 + 4 * X ^ 3 + 4 * X ^ 2 + 4 * X + 1) := by
  ext m
  rw [mul_comm, coeff_D_mul r r_zero m, coeff_P_num m]
  by_cases hm : m ≤ 6
  · interval_cases m <;> norm_num [r_zero, r_1, r_2, r_3, r_4, r_5, r_6]
  · have h : 7 ≤ m := by omega
    rw [r_comb m h]
    simp [show m ≠ 1 by omega, show m ≠ 2 by omega, show m ≠ 3 by omega,
      show m ≠ 4 by omega, show m ≠ 5 by omega, show m ≠ 6 by omega]

/-- Conjugating the acting permutation does not change the number of fixed cosets. -/
private def fixConj {G α : Type*} [Group G] [MulAction G α] (g k : G) :
    fixedBy α (k*g*k⁻¹) ≃ fixedBy α g where
  toFun x := ⟨k⁻¹ • x.1, by
    have h := x.2
    rw [mem_fixedBy] at h ⊢
    calc g • k⁻¹ • x.1 = k⁻¹ • (k*g*k⁻¹) • x.1 := by simp only [mul_smul, inv_smul_smul]
      _ = k⁻¹ • x.1 := by rw [h]⟩
  invFun x := ⟨k • x.1, by
    have h := x.2
    rw [mem_fixedBy] at h ⊢
    simp only [mul_smul, inv_smul_smul, h]⟩
  left_inv x := Subtype.ext (smul_inv_smul k x.1)
  right_inv x := Subtype.ext (inv_smul_smul k x.1)

/-- The fixed count is a class function on `Equiv.Perm (Fin 3)`. -/
private theorem same (n : ℕ) (g k : Equiv.Perm (Fin 3)) :
    fixed n (k * g * k⁻¹) = fixed n g :=
  Nat.card_congr (Equiv.sigmaCongrRight fun c : Classes (boundary n) =>
    fixConj (α := (Equiv.Perm (Fin 3)) ⧸ symm n c) g k)

/-- The reflection (`swap 0 1`) fixes exactly `r n` marked classes at boundary size `n`. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → (fixed n (Equiv.swap 0 1) : ℚ) = r n

/-- Every involution other than the identity of `Equiv.Perm (Fin 3)` is a conjugate of `swap 0 1`. -/
def H2 : Prop := ∀ g : Equiv.Perm (Fin 3), g ≠ 1 → g*g = 1 →
  ∃ k : Equiv.Perm (Fin 3), g = k * Equiv.swap 0 1 * k⁻¹

/-- Reduction R1.H2.R3: with the per-`n` reflection count as the only combinatorial input,
the series half of `OMA.R_oeis_a197988_R1.H2` is discharged by `series_identity`. -/
theorem main : H1 → H2 → OMA.R_oeis_a197988_R1.H2 := by
  intro hcount hconj
  refine ⟨fun n => fixed n (Equiv.swap 0 1), ?_, ?_⟩
  · intro n hn g hg hgg
    obtain ⟨k, rfl⟩ := hconj g hg hgg
    exact same n (Equiv.swap 0 1) k
  · have hmk : (PowerSeries.mk fun n : ℕ => if n = 0 then 0 else (fixed n (Equiv.swap 0 1) : ℚ))
        = PowerSeries.mk r := by
      ext m
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      rcases Nat.eq_zero_or_pos m with h | h
      · subst h; norm_num [r]
      · rw [if_neg (by omega)]
        exact hcount m h
    rw [hmk, series_identity]

end

end OMA.R_oeis_a197988_R1_H2_R3
