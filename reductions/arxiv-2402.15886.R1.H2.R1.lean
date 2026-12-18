import OMAReductions.R_arxiv_2402_15886_R1

/-!
If N + M < K, the positive terms in the alternating sum reduce to the
central Gaussian coefficient. At most one of the two possible negative
terms remains. The gap inequalities place its shifted support within the
central polynomial's support. The other branch handles the longer sums.
-/

namespace OMA.R_arxiv_2402_15886_R1_H2_R1

open OMA.S_arxiv_2402_15886 Polynomial

private theorem gaussian_coeff_nonneg : ∀ n r d : ℕ, 0 ≤ (gaussian n r).coeff d
  | 0, 0, d => by
    simp only [gaussian, coeff_one]
    split <;> norm_num
  | 0, r + 1, d => by simp [gaussian]
  | n + 1, 0, d => by
    simp only [gaussian, coeff_one]
    split <;> norm_num
  | n + 1, r + 1, d => by
    rw [gaussian, coeff_add, coeff_X_pow_mul']
    refine add_nonneg (gaussian_coeff_nonneg n (r + 1) d) ?_
    split
    · exact gaussian_coeff_nonneg n r _
    · exact le_rfl

private theorem gaussian_zero_of_gt : ∀ n r : ℕ, n < r → gaussian n r = 0
  | 0, 0, h => by omega
  | 0, r + 1, _ => rfl
  | n + 1, 0, h => by omega
  | n + 1, r + 1, h => by
    rw [gaussian, gaussian_zero_of_gt n (r + 1) (by omega),
      gaussian_zero_of_gt n r (by omega), mul_zero, add_zero]

private theorem gaussianAt_zero_of_outside {n : ℕ} {r : ℤ}
    (h : r < 0 ∨ (n : ℤ) < r) : gaussianAt n r = 0 := by
  unfold gaussianAt
  split_ifs with hr
  · rfl
  · exact gaussian_zero_of_gt n r.toNat (by omega)

private theorem shifted_bound {k s a e x : ℤ} (hk : 0 < k) (hs : 0 ≤ s)
    (hscale : e * k = a * s) (hgap : a ≤ k * x) : e ≤ s * x := by
  apply le_of_mul_le_mul_right _ hk
  calc
    e * k = a * s := hscale
    _ ≤ (k * x) * s := mul_le_mul_of_nonneg_right hgap hs
    _ = (s * x) * k := by ring

/-- A shifted Gaussian polynomial is dominated when its entire support fits
inside that of another Gaussian polynomial of the same upper index. -/
def H1 : Prop :=
  ∀ (L m : ℕ) (r : ℤ) (e d : ℕ), m ≤ L → 0 ≤ r → r ≤ (L : ℤ) →
    r * ((L : ℤ) - r) + (e : ℤ) ≤ (m : ℤ) * ((L : ℤ) - (m : ℤ)) →
    (X ^ e * gaussianAt L r).coeff d ≤ (gaussian L m).coeff d

/-- Positivity when the rectangle dimensions sum to at least the modulus. -/
def H2 : Prop :=
  ∀ K i N M alphaK betaK alphaI betaI : ℕ,
    4 ≤ K → 0 < i → i < K → 1 ≤ N → 1 ≤ M → K ≤ N + M →
    alphaI * K = alphaK * i → betaI * K = betaK * i →
    K ≤ alphaK + betaK → alphaK + betaK ≤ K * (K - 1) →
    (K = 4 → i = 2 → K < alphaK + betaK ∧ alphaK + betaK < K * (K - 1)) →
    let gap := (K : ℤ) * ((N : ℤ) - (M : ℤ) + (i : ℤ))
    (betaK : ℤ) ≤ gap → gap + (alphaK : ℤ) ≤ (K : ℤ) ^ 2 →
    ∀ d : ℕ, 0 ≤ (borweinSum K i N M alphaK betaK alphaI betaI).coeff d

theorem main : H1 → H2 → OMA.R_arxiv_2402_15886_R1.H2 := by
  intro hdom hlong K i N M a b ai bi hK hi hIK hN hM ha hb hlo hhi h4 gap hgl hgh d
  by_cases hlongCase : K ≤ N + M
  · exact hlong K i N M a b ai bi hK hi hIK hN hM hlongCase ha hb hlo hhi h4 hgl hgh d
  let L := M + N
  let B : ℤ := (N : ℤ) + (M : ℤ) + 1
  let I := Finset.Icc (-B) B
  let s : ℤ := (K : ℤ) - (i : ℤ)
  let pos (j : ℤ) : Polynomial ℤ :=
    X ^ (j * (((a : ℤ) + (b : ℤ)) * j + (b : ℤ) - ((ai : ℤ) + (bi : ℤ)))).toNat *
      gaussianAt L ((M : ℤ) - (K : ℤ) * j)
  let neg (j : ℤ) : Polynomial ℤ :=
    X ^ (((a : ℤ) + (b : ℤ)) * j ^ 2 + ((b : ℤ) + ((ai : ℤ) + (bi : ℤ))) * j +
        (bi : ℤ)).toNat * gaussianAt L ((M : ℤ) - (K : ℤ) * j - (i : ℤ))
  change 0 ≤ (∑ j ∈ I, (pos j - neg j)).coeff d
  have hL : (L : ℤ) = (M : ℤ) + (N : ℤ) := by simp [L]
  have hshort : (L : ℤ) < (K : ℤ) := by omega
  have hk : (0 : ℤ) < (K : ℤ) := by omega
  have hsEq : s = (K : ℤ) - (i : ℤ) := rfl
  have hs : 0 < s := by omega
  have hzero : (0 : ℤ) ∈ I := by
    change (0 : ℤ) ∈ Finset.Icc (-B) B
    exact Finset.mem_Icc.mpr ⟨by dsimp [B]; omega, by dsimp [B]; omega⟩
  have hminusOne : (-1 : ℤ) ∈ I := by
    change (-1 : ℤ) ∈ Finset.Icc (-B) B
    exact Finset.mem_Icc.mpr ⟨by dsimp [B]; omega, by dsimp [B]; omega⟩
  have hposZero : pos 0 = gaussian L M := by simp [pos, gaussianAt]
  have hpos : ∑ j ∈ I, pos j = gaussian L M := by
    rw [Finset.sum_eq_single (0 : ℤ), hposZero]
    · intro j _ hj
      have hout : (M : ℤ) - (K : ℤ) * j < 0 ∨
          (L : ℤ) < (M : ℤ) - (K : ℤ) * j := by
        rcases lt_or_gt_of_ne hj with h | h
        · have hk' : (K : ℤ) * j ≤ -(K : ℤ) := by
            simpa using mul_le_mul_of_nonneg_left (show j ≤ -1 by omega) hk.le
          exact Or.inr (by omega)
        · have hk' : (K : ℤ) ≤ (K : ℤ) * j := by
            simpa using mul_le_mul_of_nonneg_left (show 1 ≤ j by omega) hk.le
          exact Or.inl (by omega)
      simp only [pos, gaussianAt_zero_of_outside hout, mul_zero]
    · exact fun h => (h hzero).elim
  have hneg : ∑ j ∈ I, neg j = neg 0 + neg (-1) := by
    calc
      ∑ j ∈ I, neg j = ∑ j ∈ ({0, -1} : Finset ℤ), neg j := by
        symm
        apply Finset.sum_subset
        · intro j hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl
          · exact hzero
          · exact hminusOne
        · intro j _ hj
          have hj' : j ≠ 0 ∧ j ≠ -1 := by
            simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hj
          have hout : (M : ℤ) - (K : ℤ) * j - (i : ℤ) < 0 ∨
              (L : ℤ) < (M : ℤ) - (K : ℤ) * j - (i : ℤ) := by
            rcases lt_or_gt_of_ne hj'.1 with h | h
            · have hk' : (K : ℤ) * j ≤ -2 * (K : ℤ) := by
                simpa [mul_comm] using
                  mul_le_mul_of_nonneg_left (show j ≤ -2 by omega) hk.le
              exact Or.inr (by omega)
            · have hk' : (K : ℤ) ≤ (K : ℤ) * j := by
                simpa using mul_le_mul_of_nonneg_left (show 1 ≤ j by omega) hk.le
              exact Or.inl (by omega)
          simp only [neg, gaussianAt_zero_of_outside hout, mul_zero]
      _ = neg 0 + neg (-1) := by simp
  have haI : ai ≤ a := by
    by_contra! h
    have hmul := Nat.mul_lt_mul_of_pos_right h (by omega : 0 < K)
    have hmul' := Nat.mul_le_mul_left a (show i ≤ K by omega)
    omega
  have hnegZero : neg 0 = X ^ bi * gaussianAt L ((M : ℤ) - (i : ℤ)) := by simp [neg]
  have hnegMinus : neg (-1) = X ^ (a - ai) * gaussianAt L ((M : ℤ) + s) := by
    dsimp only [neg]
    rw [show ((a : ℤ) + b) * (-1) ^ 2 + ((b : ℤ) + (ai + (bi : ℤ))) * (-1) + bi
          = (a : ℤ) - ai by ring,
      show ((a : ℤ) - ai).toNat = a - ai by omega,
      show (M : ℤ) - (K : ℤ) * (-1) - i = (M : ℤ) + s by dsimp [s]; ring]
  rw [Finset.sum_sub_distrib, hpos, hneg, hnegZero, hnegMinus]
  have hupper : M ≤ L := by omega
  by_cases hactive0 : i ≤ M
  · have hout : (L : ℤ) < (M : ℤ) + s := by omega
    rw [gaussianAt_zero_of_outside (Or.inr hout), mul_zero, add_zero, coeff_sub]
    apply sub_nonneg.mpr
    have hshift : (bi : ℤ) ≤ (i : ℤ) * ((N : ℤ) - (M : ℤ) + i) :=
      shifted_bound hk (by omega) (by exact_mod_cast hb) hgl
    apply hdom L M ((M : ℤ) - i) bi d hupper (by omega) (by omega)
    calc
      ((M : ℤ) - i) * ((L : ℤ) - ((M : ℤ) - i)) + (bi : ℤ)
          ≤ ((M : ℤ) - i) * ((L : ℤ) - ((M : ℤ) - i)) +
              (i : ℤ) * ((N : ℤ) - (M : ℤ) + i) := by gcongr
      _ = (M : ℤ) * ((L : ℤ) - M) := by rw [hL]; ring
  · have hout : (M : ℤ) - i < 0 := by omega
    rw [gaussianAt_zero_of_outside (Or.inl hout), mul_zero, zero_add]
    by_cases hactive1 : s ≤ (N : ℤ)
    · rw [coeff_sub]
      apply sub_nonneg.mpr
      have hcast : ((a - ai : ℕ) : ℤ) = (a : ℤ) - ai := by omega
      have ha' : (ai : ℤ) * (K : ℤ) = (a : ℤ) * (i : ℤ) := by exact_mod_cast ha
      have hscale : ((a - ai : ℕ) : ℤ) * (K : ℤ) = (a : ℤ) * s := by
        rw [hcast, sub_mul, ha']
        simp [s, mul_sub]
      have hgap : (a : ℤ) ≤ (K : ℤ) * ((M : ℤ) - (N : ℤ) + s) := by
        dsimp [gap, s] at hgh ⊢
        nlinarith only [hgh]
      have hshift := shifted_bound hk hs.le hscale hgap
      apply hdom L M ((M : ℤ) + s) (a - ai) d hupper (by omega) (by omega)
      calc
        ((M : ℤ) + s) * ((L : ℤ) - ((M : ℤ) + s)) + ((a - ai : ℕ) : ℤ)
            ≤ ((M : ℤ) + s) * ((L : ℤ) - ((M : ℤ) + s)) +
                s * ((M : ℤ) - (N : ℤ) + s) := by gcongr
        _ = (M : ℤ) * ((L : ℤ) - M) := by rw [hL]; ring
    · have hout : (L : ℤ) < (M : ℤ) + s := by omega
      rw [gaussianAt_zero_of_outside (Or.inr hout), mul_zero, sub_zero]
      exact gaussian_coeff_nonneg L M d

end OMA.R_arxiv_2402_15886_R1_H2_R1
