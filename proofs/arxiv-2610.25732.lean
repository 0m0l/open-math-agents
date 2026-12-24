import OMAStatements.S_arxiv_2610_25732
import Mathlib

open OMA.S_arxiv_2610_25732

private lemma coeff_chernPoly {R : Type} [CommRing R] (d : ℕ) (c : ℕ → R) (j : ℕ) :
    (chernPoly d c).coeff j = if j ≤ d then c (d - j) else 0 := by
  unfold chernPoly
  rw [Polynomial.finsetSum_coeff]
  by_cases hj : j ≤ d
  · rw [if_pos hj, Finset.sum_eq_single (d - j)]
    · simp only [Polynomial.coeff_C_mul_X_pow, show d - (d - j) = j by omega, ↓reduceIte]
    · intro i hi hne
      have hle : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      simp only [Polynomial.coeff_C_mul_X_pow, show j ≠ d - i by omega, ↓reduceIte]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · rw [if_neg hj]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hle : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp only [Polynomial.coeff_C_mul_X_pow, show j ≠ d - i by omega, ↓reduceIte]

private lemma coeff_chernRev {R : Type} [CommRing R] (d : ℕ) (c : ℕ → R) (i : ℕ) :
    PowerSeries.coeff i (chernRev d c) = if i ≤ d then c i else 0 := by
  unfold chernRev
  rw [map_sum]
  by_cases hi : i ≤ d
  · rw [if_pos hi, Finset.sum_eq_single i]
    · simp [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    · intro j _ hne
      simp [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, hne.symm]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · rw [if_neg hi]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hle : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, show i ≠ j by omega]

private lemma coeff_sum_pow {R : Type} [CommRing R] (m : ℕ) (f : ℕ → R) (j : ℕ) :
    (∑ i ∈ Finset.range m, Polynomial.C (f i) * Polynomial.X ^ i).coeff j =
      if j < m then f j else 0 := by
  rw [Polynomial.finsetSum_coeff]
  by_cases hj : j < m
  · rw [if_pos hj, Finset.sum_eq_single j]
    · simp
    · intro i _ hne
      simp [hne.symm]
    · intro h; exact absurd (Finset.mem_range.mpr hj) h
  · rw [if_neg hj]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hlt : i < m := Finset.mem_range.mp hi
    simp [show j ≠ i by omega]

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_25732.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ _ d c hc0
    have hdeg_le : (chernPoly d c).natDegree ≤ d := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro j hj
      rw [coeff_chernPoly, if_neg (by omega)]
    have hcoeff_d : (chernPoly d c).coeff d = 1 := by
      rw [coeff_chernPoly, if_pos (le_refl d), Nat.sub_self, hc0]
    have hdeg : (chernPoly d c).natDegree = d := by
      apply le_antisymm hdeg_le
      exact Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff_d]; exact one_ne_zero)
    have hmonic : (chernPoly d c).Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hcoeff_d]
    have hc_const : PowerSeries.constantCoeff (chernRev d c) = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_chernRev, if_pos (Nat.zero_le d), hc0]
    have hunit : IsUnit (chernRev d c) :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hc_const]; exact isUnit_one)
    rcases hunit with ⟨u, hu⟩
    have hex : ∃! s : PowerSeries R, chernRev d c * s = 1 := by
      refine ⟨((u⁻¹ : (PowerSeries R)ˣ) : PowerSeries R),
        by rw [← hu]; exact u.mul_inv, fun s hs => ?_⟩
      rw [← hu] at hs
      calc s = 1 * s := (one_mul s).symm
        _ = (((u⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) * u.val) * s := by rw [u.inv_mul]
        _ = ((u⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) * (u.val * s) := mul_assoc _ _ _
        _ = ((u⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) * 1 := by rw [hs]
        _ = ((u⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) := mul_one _
    refine ⟨hmonic, hdeg, hex, fun s hs => ⟨?_, fun k hk => ?_⟩⟩
    · have h0 := congrArg PowerSeries.constantCoeff hs
      rw [map_mul, map_one, hc_const, one_mul] at h0
      rwa [PowerSeries.coeff_zero_eq_constantCoeff]
    · have hkk := congrArg (PowerSeries.coeff k) hs
      rw [PowerSeries.coeff_one, if_neg (by omega), PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b => PowerSeries.coeff a (chernRev d c) * PowerSeries.coeff b s)] at hkk
      have htrim : ∑ i ∈ Finset.range (k + 1),
            PowerSeries.coeff i (chernRev d c) * PowerSeries.coeff (k - i) s =
          ∑ i ∈ Finset.range (min k d + 1),
            PowerSeries.coeff i (chernRev d c) * PowerSeries.coeff (k - i) s := by
        symm
        apply Finset.sum_subset
        · intro i hi
          rw [Finset.mem_range] at hi ⊢
          omega
        · intro i hi hni
          rw [Finset.mem_range] at hi hni
          rw [coeff_chernRev, if_neg (by omega), zero_mul]
      rw [htrim] at hkk
      refine (Finset.sum_congr rfl fun i hi => ?_).trans hkk
      have hle : i ≤ d := by rw [Finset.mem_range] at hi; omega
      rw [coeff_chernRev, if_pos hle]
  · intro R _ n b c β Γ hc0 heq
    have hcoeff : ∀ j : ℕ,
        (if j < n + 1 then b j else 0) =
          (if j ≤ n then c (n - j) else 0) + (if j < n then β j else 0) := by
      intro j
      have hj := congrArg (fun p : Polynomial R => p.coeff j) heq
      rw [coeff_sum_pow, Polynomial.coeff_add,
        show (∑ i ∈ Finset.range (n + 1), Polynomial.C (c i) * Polynomial.X ^ (n - i)) =
          chernPoly n c from rfl,
        coeff_chernPoly, coeff_sum_pow] at hj
      exact hj
    refine ⟨?_, fun j hj => ?_⟩
    · have hn := hcoeff n
      simp only [show n < n + 1 by omega, ↓reduceIte, le_refl, Nat.sub_self, hc0,
        show ¬ n < n by omega, add_zero] at hn
      exact hn
    · have h := hcoeff j
      simp only [show j < n + 1 by omega, ↓reduceIte, show j ≤ n by omega, hj] at h
      exact h
  · intro Obj A _ cc zero tri h0 htri
    refine ⟨fun x y z h hx => by rw [htri x y z h, hx, zero_add],
            fun x y z h hz => by rw [htri x y z h, hz, add_zero],
            fun k F G hF hstep => ?_⟩
    induction k with
    | zero => simp [hF, h0]
    | succ m ih =>
      rw [Finset.sum_range_succ, ← ih (fun i hi => hstep i (by omega))]
      exact htri (F m) (F (m + 1)) (G m) (hstep m (by omega))
