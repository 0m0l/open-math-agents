import OMAReductions.R_arxiv_2401_05843_R1

-- Credit: @dynamicwebpaige

/-!
# Lower bound for Salem numbers of degree at most 8

Proof of `OMA.R_arxiv_2401_05843_R1.H1`: every Salem number `τ` with `(minpoly ℤ τ).natDegree ≤ 8`
satisfies `θ₁₂⁻¹ ≤ τ`.

Outline of the proof:
1. **Exact palindromic trace polynomial** (`exists_trace_poly`): for any palindromic `R : ℤ[X]`
   of degree at most `2 * m`, there exists `Q : ℤ[X]` of degree at most `m` with
   `R = liftPoly m Q`, so `eval z (R.map (algebraMap ℤ ℂ)) = z ^ m * eval (z + z⁻¹) (Q.map _)`.
2. **Factorization and root location**: applying this to `P := minpoly ℤ τ` (which is monic,
   self-reciprocal, and of even degree `2 * m` with `2 ≤ m ≤ 4` by `R1`), the trace polynomial `Q`
   is monic of degree `m` with `r₀ := τ + τ⁻¹` as a root. Separability of `P` over `ℂ` forces
   every other root `r` of `Q` to satisfy `r = (t : ℂ)` for some real `t ∈ [-2, 2]`.
3. **Nonzero integer values**: `Q.eval 2 = P.eval 1 ≠ 0`, `(-1)^m * Q.eval (-2) = P.eval (-1) ≠ 0`,
   and `Q.eval (-1) ≠ 0` (otherwise `(X + 1) ∣ Q` lifts to `(X ^ 2 + X + 1) ∣ P`, contradicting
   irreducibility of `P` of degree `≥ 4`). Hence
   `1 ≤ |(Q.eval 2 : ℝ)| ^ 3 * |(Q.eval (-1) : ℝ)| * |(Q.eval (-2) : ℝ)|`.
4. **Algebraic supremum bound**: for all `t ∈ [-2, 2]`,
   `(2 - t) ^ 3 * |1 + t| * (2 + t) ≤ 16`.
5. **Numerical closure**: writing `s := τ + τ⁻¹ > 2`, we obtain
   `1 ≤ (s - 2) ^ 3 * (s + 1) * (s + 2) * 16 ^ (m - 1) ≤ (s - 2) ^ 3 * (s + 1) * (s + 2) * 4096`.
   If `τ < b⁻¹` where `0 < b < 1` and `-1 + b + b ^ 12 = 0`, then `17 / 20 < b`, whence
   `s < b⁻¹ + b < 20 / 17 + 17 / 20 = 689 / 340`, yielding
   `(s - 2) ^ 3 * (s + 1) * (s + 2) * 4096 < 1`, contradiction.
-/

open Polynomial OMA.S_arxiv_2401_05843 OMA.R_arxiv_2401_05843_R1

section PalindromicLift

private noncomputable def liftPoly (d : ℕ) (S : ℤ[X]) : ℤ[X] :=
  ∑ i ∈ Finset.range (d + 1), C (S.coeff i) * (X ^ 2 + 1) ^ i * X ^ (d - i)

private lemma liftPoly_add (d : ℕ) (A B : ℤ[X]) :
    liftPoly d (A + B) = liftPoly d A + liftPoly d B := by
  unfold liftPoly
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.coeff_add, map_add]
  ring

private lemma liftPoly_zero (S : ℤ[X]) : liftPoly 0 S = C (S.coeff 0) := by
  simp [liftPoly]

private lemma liftPoly_C_mul_X_pow (d : ℕ) (c : ℤ) :
    liftPoly d (C c * X ^ d) = C c * (X ^ 2 + 1) ^ d := by
  unfold liftPoly
  rw [Finset.sum_range_succ]
  have hzero : ∑ i ∈ Finset.range d,
      C ((C c * X ^ d).coeff i) * (X ^ 2 + 1) ^ i * X ^ (d - i) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hne : i ≠ d := ne_of_lt (Finset.mem_range.mp hi)
    rw [Polynomial.coeff_C_mul_X_pow, if_neg hne, map_zero, zero_mul, zero_mul]
  rw [hzero, zero_add, Polynomial.coeff_C_mul_X_pow, if_pos rfl, Nat.sub_self, pow_zero, mul_one]

private lemma liftPoly_succ_of_natDegree_le {d : ℕ} {S : ℤ[X]} (hS : S.natDegree ≤ d) :
    liftPoly (d + 1) S = X * liftPoly d S := by
  unfold liftPoly
  rw [Finset.sum_range_succ]
  have htop : S.coeff (d + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw [htop, map_zero, zero_mul, zero_mul, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hsub : d + 1 - i = (d - i) + 1 := by omega
  rw [hsub, pow_succ']
  ring

private lemma liftPoly_succ_X_mul (d : ℕ) (S : ℤ[X]) :
    liftPoly (d + 1) (X * S) = (X ^ 2 + 1) * liftPoly d S := by
  unfold liftPoly
  rw [Finset.sum_range_succ']
  simp only [Polynomial.coeff_X_mul_zero, map_zero, zero_mul, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.coeff_X_mul, Nat.succ_sub_succ, pow_succ']
  ring

private lemma liftPoly_succ_X_add_one_mul {d : ℕ} {S : ℤ[X]} (hS : S.natDegree ≤ d) :
    liftPoly (d + 1) ((X + 1) * S) = (X ^ 2 + X + 1) * liftPoly d S := by
  have h1 : (X + 1) * S = X * S + S := by ring
  rw [h1, liftPoly_add, liftPoly_succ_X_mul, liftPoly_succ_of_natDegree_le hS]
  ring

private lemma X_sq_add_one_natDegree : (X ^ 2 + 1 : ℤ[X]).natDegree = 2 := by
  apply le_antisymm
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one]
    rw [if_neg (by omega), if_neg (by omega), add_zero]
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one]
    norm_num

private lemma X_sq_add_one_monic : (X ^ 2 + 1 : ℤ[X]).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, X_sq_add_one_natDegree]
  simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one]
  norm_num

private lemma X_sq_add_one_reverse : (X ^ 2 + 1 : ℤ[X]).reverse = X ^ 2 + 1 := by
  ext k
  rw [Polynomial.coeff_reverse, X_sq_add_one_natDegree]
  match k with
  | 0 =>
    simp only [Polynomial.revAt_le (by omega : 0 ≤ 2), Polynomial.coeff_add,
      Polynomial.coeff_X_pow, Polynomial.coeff_one]
    norm_num
  | 1 =>
    simp [Polynomial.revAt_le (by omega : 1 ≤ 2)]
  | 2 =>
    simp only [Polynomial.revAt_le (by omega : 2 ≤ 2), Polynomial.coeff_add,
      Polynomial.coeff_X_pow, Polynomial.coeff_one]
    norm_num
  | k + 3 =>
    rw [Polynomial.revAt_eq_self_of_lt (by omega)]

private lemma X_sq_add_one_pow_natDegree (n : ℕ) :
    ((X ^ 2 + 1 : ℤ[X]) ^ n).natDegree = 2 * n := by
  rw [X_sq_add_one_monic.natDegree_pow, X_sq_add_one_natDegree]
  ring

private lemma X_sq_add_one_pow_coeff_top (n : ℕ) :
    ((X ^ 2 + 1 : ℤ[X]) ^ n).coeff (2 * n) = 1 := by
  rw [← X_sq_add_one_pow_natDegree n]
  exact (X_sq_add_one_monic.pow n).leadingCoeff

private lemma X_sq_add_one_pow_coeff_zero (n : ℕ) :
    ((X ^ 2 + 1 : ℤ[X]) ^ n).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  simp

private lemma X_sq_add_one_pow_reverse (n : ℕ) :
    ((X ^ 2 + 1 : ℤ[X]) ^ n).reverse = (X ^ 2 + 1 : ℤ[X]) ^ n := by
  induction n with
  | zero => rw [pow_zero, ← Polynomial.C_1, Polynomial.reverse_C]
  | succ n ih =>
    rw [pow_succ, Polynomial.reverse_mul_of_domain, ih, X_sq_add_one_reverse]

private lemma X_sq_add_one_pow_palindromic (n : ℕ) :
    ∀ k ≤ 2 * n, ((X ^ 2 + 1 : ℤ[X]) ^ n).coeff k = ((X ^ 2 + 1 : ℤ[X]) ^ n).coeff (2 * n - k) := by
  intro k hk
  have hrev := congrArg (fun f : ℤ[X] => f.coeff k) (X_sq_add_one_pow_reverse n)
  rw [Polynomial.coeff_reverse, X_sq_add_one_pow_natDegree n, Polynomial.revAt_le hk] at hrev
  exact hrev.symm

private lemma exists_trace_poly :
    ∀ (m : ℕ) (R : ℤ[X]), R.natDegree ≤ 2 * m →
      (∀ k ≤ 2 * m, R.coeff k = R.coeff (2 * m - k)) →
      ∃ Q : ℤ[X], Q.natDegree ≤ m ∧ Q.coeff m = R.coeff (2 * m) ∧ R = liftPoly m Q := by
  intro m
  induction m with
  | zero =>
    intro R hdeg _
    refine ⟨C (R.coeff 0), by simp, by simp, ?_⟩
    rw [liftPoly_zero, Polynomial.coeff_C_zero]
    exact Polynomial.eq_C_of_natDegree_le_zero (by simpa using hdeg)
  | succ m ih =>
    intro R hdeg hpal
    set c : ℤ := R.coeff (2 * (m + 1))
    set R₁ : ℤ[X] := R - C c * (X ^ 2 + 1) ^ (m + 1)
    have hR₁_deg : R₁.natDegree ≤ 2 * (m + 1) := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le hdeg ?_)
      exact (Polynomial.natDegree_C_mul_le c _).trans (le_of_eq (X_sq_add_one_pow_natDegree (m + 1)))
    have hR₁_top : R₁.coeff (2 * (m + 1)) = 0 := by
      simp [R₁, c, X_sq_add_one_pow_coeff_top]
    have hR₁_zero : R₁.coeff 0 = 0 := by
      have hc0 : R.coeff 0 = c := by
        simpa [c] using hpal 0 (by omega)
      simp [R₁, hc0, X_sq_add_one_pow_coeff_zero]
    have hR₁_pal : ∀ k ≤ 2 * (m + 1), R₁.coeff k = R₁.coeff (2 * (m + 1) - k) := by
      intro k hk
      simp only [R₁, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      rw [hpal k hk, X_sq_add_one_pow_palindromic (m + 1) k hk]
    set R₂ : ℤ[X] := R₁.divX
    have hX_mul_R₂ : X * R₂ = R₁ := by
      have h := Polynomial.X_mul_divX_add R₁
      rw [hR₁_zero, map_zero, add_zero] at h
      exact h
    have hR₂_deg : R₂.natDegree ≤ 2 * m := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
      rw [show R₂.coeff k = R₁.coeff (k + 1) from Polynomial.coeff_divX]
      by_cases htop : k + 1 = 2 * (m + 1)
      · rw [htop]; exact hR₁_top
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hR₂_pal : ∀ k ≤ 2 * m, R₂.coeff k = R₂.coeff (2 * m - k) := by
      intro k hk
      rw [show R₂.coeff k = R₁.coeff (k + 1) from Polynomial.coeff_divX,
        show R₂.coeff (2 * m - k) = R₁.coeff ((2 * m - k) + 1) from Polynomial.coeff_divX]
      have hsub : 2 * (m + 1) - (k + 1) = (2 * m - k) + 1 := by omega
      rw [← hsub]
      exact hR₁_pal (k + 1) (by omega)
    obtain ⟨Q₂, hQ₂_deg, _, hQ₂_eq⟩ := ih R₂ hR₂_deg hR₂_pal
    refine ⟨C c * X ^ (m + 1) + Q₂, ?_, ?_, ?_⟩
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by omega))
      exact (Polynomial.natDegree_C_mul_le c _).trans (by simp)
    · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, if_pos rfl,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), add_zero]
    · rw [liftPoly_add, liftPoly_C_mul_X_pow, liftPoly_succ_of_natDegree_le hQ₂_deg,
        ← hQ₂_eq, hX_mul_R₂]
      simp [R₁]

private lemma eval_liftPoly_complex {d : ℕ} {Q : ℤ[X]} (hQ : Q.natDegree ≤ d)
    {z : ℂ} (hz : z ≠ 0) :
    ((liftPoly d Q).map (algebraMap ℤ ℂ)).eval z =
      z ^ d * (Q.map (algebraMap ℤ ℂ)).eval (z + z⁻¹) := by
  unfold liftPoly
  rw [Polynomial.map_sum, Polynomial.eval_finsetSum]
  have hQmap_deg : (Q.map (algebraMap ℤ ℂ)).natDegree < d + 1 :=
    Polynomial.natDegree_map_le.trans_lt (by omega)
  rw [Polynomial.eval_eq_sum_range' hQmap_deg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_C,
    Polynomial.map_X, Polynomial.map_one, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.coeff_map]
  have hfactor : z ^ 2 + 1 = z * (z + z⁻¹) := by
    field_simp [hz]
  rw [hfactor, mul_pow]
  have hpow : z ^ i * z ^ (d - i) = z ^ d := by
    rw [← pow_add, Nat.add_sub_of_le hid]
  calc
    (algebraMap ℤ ℂ) (Q.coeff i) * (z ^ i * (z + z⁻¹) ^ i) * z ^ (d - i)
        = (z ^ i * z ^ (d - i)) * ((algebraMap ℤ ℂ) (Q.coeff i) * (z + z⁻¹) ^ i) := by ring
    _ = z ^ d * ((algebraMap ℤ ℂ) (Q.coeff i) * (z + z⁻¹) ^ i) := by rw [hpow]

private lemma eval_liftPoly_one {d : ℕ} {Q : ℤ[X]} (hQ : Q.natDegree ≤ d) :
    (liftPoly d Q).eval 1 = Q.eval 2 := by
  unfold liftPoly
  rw [Polynomial.eval_finsetSum, Polynomial.eval_eq_sum_range' (show Q.natDegree < d + 1 by omega)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one, one_pow, mul_one]
  norm_num

private lemma eval_liftPoly_neg_one {d : ℕ} {Q : ℤ[X]} (hQ : Q.natDegree ≤ d) :
    (liftPoly d Q).eval (-1) = (-1 : ℤ) ^ d * Q.eval (-2) := by
  unfold liftPoly
  rw [Polynomial.eval_finsetSum,
    Polynomial.eval_eq_sum_range' (show Q.natDegree < d + 1 by omega), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one]
  have hneg2 : (-2 : ℤ) ^ i = (-1 : ℤ) ^ i * 2 ^ i := by
    rw [← mul_pow]
    norm_num
  have hpow : (-1 : ℤ) ^ (d - i) = (-1 : ℤ) ^ d * (-1 : ℤ) ^ i := by
    have hsq : (-1 : ℤ) ^ (2 * i) = 1 := by
      rw [pow_mul]
      norm_num
    calc
      (-1 : ℤ) ^ (d - i) = (-1 : ℤ) ^ (d - i) * (-1 : ℤ) ^ (2 * i) := by rw [hsq, mul_one]
      _ = (-1 : ℤ) ^ (d - i + 2 * i) := by rw [← pow_add]
      _ = (-1 : ℤ) ^ (d + i) := by congr 1; omega
      _ = (-1 : ℤ) ^ d * (-1 : ℤ) ^ i := by rw [pow_add]
  have h2 : ((-1 : ℤ) ^ 2 + 1) ^ i = 2 ^ i := by norm_num
  rw [h2, hneg2, hpow]
  ring

end PalindromicLift

section MultisetHelpers

private lemma multiset_norm_prod (S : Multiset ℂ) (f : ℂ → ℂ) :
    ‖(S.map f).prod‖ = (S.map (fun r => ‖f r‖)).prod := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

private lemma multiset_prod_map_mul (S : Multiset ℂ) (f g : ℂ → ℝ) :
    (S.map (fun r => f r * g r)).prod = (S.map f).prod * (S.map g).prod := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, ih]
    ring

private lemma multiset_prod_map_pow (S : Multiset ℂ) (f : ℂ → ℝ) (k : ℕ) :
    (S.map (fun r => f r ^ k)).prod = (S.map f).prod ^ k := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, ih, mul_pow]

private lemma multiset_prod_map_le_pow (S : Multiset ℂ) (f : ℂ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hf : ∀ r ∈ S, 0 ≤ f r ∧ f r ≤ B) :
    (S.map f).prod ≤ B ^ S.card := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := hf a (Multiset.mem_cons_self a s)
    have hs : ∀ r ∈ s, 0 ≤ f r ∧ f r ≤ B := fun r hr => hf r (Multiset.mem_cons_of_mem hr)
    have hprod_nonneg : 0 ≤ (s.map f).prod :=
      Multiset.prod_nonneg (fun x hx => by
        obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
        exact (hs r hr).1)
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
    exact mul_le_mul ha.2 (ih hs) hprod_nonneg hB

private lemma multiset_eval_prod_complex (S : Multiset ℂ) (f : ℂ → ℂ[X]) (z : ℂ) :
    ((S.map f).prod).eval z = (S.map (fun r => (f r).eval z)).prod := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

private lemma multiset_prod_const_mul_complex (S : Multiset ℂ) (c : ℂ) (f : ℂ → ℂ) :
    c ^ S.card * (S.map f).prod = (S.map (fun r => c * f r)).prod := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, pow_succ']
    calc
      c * c ^ s.card * (f a * (s.map f).prod)
          = (c * f a) * (c ^ s.card * (s.map f).prod) := by ring
      _ = (c * f a) * (s.map (fun r => c * f r)).prod := by rw [ih]

end MultisetHelpers

section AlgebraicBound

private lemma quad_natDegree_complex (r : ℂ) : (X ^ 2 - C r * X + 1 : ℂ[X]).natDegree = 2 := by
  apply le_antisymm
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_one]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    ring
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_one]
    norm_num

private lemma X_sq_add_X_add_one_natDegree : (X ^ 2 + X + 1 : ℤ[X]).natDegree = 2 := by
  apply le_antisymm
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X,
      Polynomial.coeff_one]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    ring
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X,
      Polynomial.coeff_one]
    norm_num

private lemma weight_bound_on_interval {t : ℝ} (ht1 : -2 ≤ t) (ht2 : t ≤ 2) :
    (2 - t) ^ 3 * |1 + t| * (2 + t) ≤ 16 := by
  by_cases h : -1 ≤ t
  · rw [abs_of_nonneg (by linarith)]
    have hid : 16 - (2 - t) ^ 3 * (1 + t) * (2 + t) =
        t ^ 2 * ((4 - t ^ 2) * (4 - t) + t ^ 2) := by ring
    have h4t2 : 0 ≤ 4 - t ^ 2 := by nlinarith
    have h4t : 0 ≤ 4 - t := by linarith
    have hnonneg : 0 ≤ t ^ 2 * ((4 - t ^ 2) * (4 - t) + t ^ 2) := by positivity
    linarith
  · rw [abs_of_neg (by linarith)]
    set u : ℝ := -1 - t
    have hu0 : 0 ≤ u := by linarith
    have hu1 : u ≤ 1 := by linarith
    have hrew : (2 - t) ^ 3 * -(1 + t) * (2 + t) = (3 + u) ^ 3 * (u * (1 - u)) := by
      simp only [u]; ring
    rw [hrew]
    have h3u : (3 + u) ^ 3 ≤ 64 := by
      calc
        (3 + u) ^ 3 ≤ (4 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
        _ = 64 := by norm_num
    have hu_quad : u * (1 - u) ≤ 1 / 4 := by nlinarith [sq_nonneg (u - 1 / 2)]
    have hu_prod_nonneg : 0 ≤ u * (1 - u) := by nlinarith
    have h3u_nonneg : 0 ≤ (3 + u) ^ 3 := by positivity
    nlinarith

private lemma salem_trace_lower_bound {τ : ℝ} (hτ : IsSalem τ) :
    ∃ m : ℕ, 2 * m = (minpoly ℤ τ).natDegree ∧ 2 ≤ m ∧
      1 ≤ ((τ + τ⁻¹) - 2) ^ 3 * ((τ + τ⁻¹) + 1) * ((τ + τ⁻¹) + 2) * (16 : ℝ) ^ (m - 1) := by
  set P : ℤ[X] := minpoly ℤ τ
  have hmon : P.Monic := salem_minpoly_monic hτ
  have hirr : Irreducible P := salem_minpoly_irreducible hτ
  have hirrQ : Irreducible (P.map (Int.castRingHom ℚ)) := salem_minpoly_map_rat_irreducible hτ
  have hrev : P.reverse = P := salem_minpoly_reverse hτ
  have ⟨heven, hge4⟩ := salem_minpoly_even_ge_four hτ
  obtain ⟨m, hm⟩ := heven
  change P.natDegree = m + m at hm
  change 4 ≤ P.natDegree at hge4
  have hdegP : 2 * m = P.natDegree := by omega
  have hm2 : 2 ≤ m := by omega
  have hP_pal : ∀ k ≤ 2 * m, P.coeff k = P.coeff (2 * m - k) := by
    intro k hk
    have h := congrArg (fun f : ℤ[X] => f.coeff k) hrev
    rw [Polynomial.coeff_reverse, ← hdegP, Polynomial.revAt_le hk] at h
    exact h.symm
  obtain ⟨Q, hQ_deg_le, hQ_top, hP_lift⟩ := exists_trace_poly m P (le_of_eq hdegP.symm) hP_pal
  have hQ_coeff_m : Q.coeff m = 1 := by
    rw [hQ_top, hdegP]
    exact hmon.leadingCoeff
  have hQ_deg : Q.natDegree = m :=
    le_antisymm hQ_deg_le (Polynomial.le_natDegree_of_ne_zero (by rw [hQ_coeff_m]; exact one_ne_zero))
  have hQ_monic : Q.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hQ_deg]
    exact hQ_coeff_m
  -- Nonzero integer values Q(2), Q(-2), Q(-1)
  have hQ2_ne : Q.eval 2 ≠ 0 := by
    rw [← eval_liftPoly_one hQ_deg_le, ← hP_lift]
    exact salem_minpoly_eval_one_ne hτ
  have hQm2_ne : Q.eval (-2) ≠ 0 := by
    intro h0
    have hP_m1 : P.eval (-1) = 0 := by
      rw [hP_lift, eval_liftPoly_neg_one hQ_deg_le, h0, mul_zero]
    exact salem_minpoly_eval_neg_one_ne hτ hP_m1
  have hQm1_ne : Q.eval (-1) ≠ 0 := by
    intro h0
    have hdvd : X - C (-1 : ℤ) ∣ Q := Polynomial.dvd_iff_isRoot.mpr h0
    have hX1 : X - C (-1 : ℤ) = X + 1 := by simp [sub_neg_eq_add]
    rw [hX1] at hdvd
    obtain ⟨Q₁, hQ₁⟩ := hdvd
    have hX1_ne : (X + 1 : ℤ[X]) ≠ 0 := by
      intro h
      have := congrArg (fun f : ℤ[X] => f.eval 0) h
      simp at this
    have hQ₁_ne : Q₁ ≠ 0 := by
      rintro rfl
      simp at hQ₁
      exact hQ_monic.ne_zero hQ₁
    have hX1_deg : (X + 1 : ℤ[X]).natDegree = 1 := Polynomial.natDegree_X_add_C 1
    have hQ₁_deg : Q₁.natDegree = m - 1 := by
      have hmul := Polynomial.natDegree_mul hX1_ne hQ₁_ne
      rw [← hQ₁, hQ_deg, hX1_deg] at hmul
      omega
    have hm_eq : m = (m - 1) + 1 := by omega
    have hP_fac : P = (X ^ 2 + X + 1) * liftPoly (m - 1) Q₁ := by
      rw [hP_lift, hQ₁, hm_eq]
      exact liftPoly_succ_X_add_one_mul (le_of_eq hQ₁_deg)
    rcases hirr.isUnit_or_isUnit hP_fac with hu1 | hu2
    · have h0' := Polynomial.natDegree_eq_zero_of_isUnit hu1
      rw [X_sq_add_X_add_one_natDegree] at h0'
      omega
    · have h0' := Polynomial.natDegree_eq_zero_of_isUnit hu2
      have hne1 : (X ^ 2 + X + 1 : ℤ[X]) ≠ 0 := by
        intro h
        have := congrArg Polynomial.natDegree h
        rw [X_sq_add_X_add_one_natDegree, Polynomial.natDegree_zero] at this
        omega
      have hne2 : liftPoly (m - 1) Q₁ ≠ 0 := hu2.ne_zero
      have hmul := Polynomial.natDegree_mul hne1 hne2
      rw [← hP_fac, X_sq_add_X_add_one_natDegree, h0', add_zero] at hmul
      omega
  -- Complex polynomials and splitting
  set PC : ℂ[X] := P.map (algebraMap ℤ ℂ)
  set QC : ℂ[X] := Q.map (algebraMap ℤ ℂ)
  have hPC_monic : PC.Monic := hmon.map (algebraMap ℤ ℂ)
  have hQC_monic : QC.Monic := hQ_monic.map (algebraMap ℤ ℂ)
  have hQC_splits : QC.Splits := IsAlgClosed.splits QC
  have hQC_card : QC.roots.card = m := by
    rw [← hQC_splits.natDegree_eq_card_roots, hQ_monic.natDegree_map, hQ_deg]
  -- Factorization PC = ∏ r ∈ QC.roots, (X^2 - C r * X + 1)
  have hPC_fac : PC = (QC.roots.map (fun r => X ^ 2 - C r * X + 1)).prod := by
    have hmulX : (PC - (QC.roots.map (fun r => X ^ 2 - C r * X + 1)).prod) * X = 0 := by
      refine Polynomial.funext fun z => ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_zero]
      by_cases hz : z = 0
      · simp [hz]
      · suffices hEq : PC.eval z = ((QC.roots.map (fun r => X ^ 2 - C r * X + 1)).prod).eval z by
          rw [hEq, sub_self, zero_mul]
        rw [show PC.eval z = z ^ m * QC.eval (z + z⁻¹) from by
          simpa [PC, QC, hP_lift] using eval_liftPoly_complex hQ_deg_le hz]
        rw [hQC_splits.eval_eq_prod_roots_of_monic hQC_monic (z + z⁻¹)]
        rw [← hQC_card, multiset_prod_const_mul_complex, multiset_eval_prod_complex]
        congr 1
        refine Multiset.map_congr rfl fun r _ => ?_
        simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
          Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one]
        field_simp [hz]
        ring
    have hX_ne : (X : ℂ[X]) ≠ 0 := Polynomial.X_ne_zero
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmulX).resolve_right hX_ne)
  -- Separability gives PC.roots.Nodup
  have hPC_nodup : PC.roots.Nodup := by
    have hsepQ : (P.map (Int.castRingHom ℚ)).Separable := hirrQ.separable
    have hsepC : ((P.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ)).Separable :=
      (Polynomial.separable_map (algebraMap ℚ ℂ)).mpr hsepQ
    have hcomp : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = algebraMap ℤ ℂ :=
      RingHom.ext_int _ _
    have hmap : (P.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) = PC := by
      rw [Polynomial.map_map, hcomp]
    rw [hmap] at hsepC
    exact Polynomial.nodup_roots hsepC
  -- Locate r₀ = τ + τ⁻¹ in QC.roots
  have hτ_pos : 0 < τ := by linarith [hτ.1]
  have hτ_ne : τ ≠ 0 := ne_of_gt hτ_pos
  have hτC_ne : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ_ne
  set s : ℝ := τ + τ⁻¹
  set r₀ : ℂ := (s : ℂ)
  have hr₀_eq : r₀ = (τ : ℂ) + (τ : ℂ)⁻¹ := by
    simp [r₀, s]
  have hPC_eval_τ : PC.eval (τ : ℂ) = 0 := by
    have haeval : Polynomial.aeval τ P = 0 := minpoly.aeval ℤ τ
    have hmap : Complex.ofReal (Polynomial.eval₂ (algebraMap ℤ ℝ) τ P) =
        Polynomial.eval₂ (algebraMap ℤ ℂ) (τ : ℂ) P := by
      have hcomp : (algebraMap ℝ ℂ).comp (algebraMap ℤ ℝ) = algebraMap ℤ ℂ :=
        RingHom.ext_int _ _
      change (algebraMap ℝ ℂ) (Polynomial.eval₂ (algebraMap ℤ ℝ) τ P) =
        Polynomial.eval₂ (algebraMap ℤ ℂ) ((algebraMap ℝ ℂ) τ) P
      rw [Polynomial.hom_eval₂, hcomp]
    have h0 : Polynomial.eval₂ (algebraMap ℤ ℂ) (τ : ℂ) P = 0 := by
      rw [← hmap]
      simpa [Polynomial.aeval_def] using congrArg Complex.ofReal haeval
    simpa [PC, Polynomial.eval_map] using h0
  have hr₀_mem : r₀ ∈ QC.roots := by
    rw [Polynomial.mem_roots hQC_monic.ne_zero, Polynomial.IsRoot]
    have hev := eval_liftPoly_complex hQ_deg_le hτC_ne
    rw [← hP_lift] at hev
    change PC.eval (τ : ℂ) = (τ : ℂ) ^ m * QC.eval ((τ : ℂ) + (τ : ℂ)⁻¹) at hev
    rw [hPC_eval_τ, ← hr₀_eq] at hev
    exact (mul_eq_zero.mp hev.symm).resolve_left (pow_ne_zero m hτC_ne)
  -- Every r ∈ S := QC.roots.erase r₀ is a real number in [-2, 2]
  set S : Multiset ℂ := QC.roots.erase r₀
  have hS_cons : r₀ ::ₘ S = QC.roots := Multiset.cons_erase hr₀_mem
  have hS_card : S.card = m - 1 := by
    rw [Multiset.card_erase_of_mem hr₀_mem, hQC_card]
    exact Nat.pred_eq_sub_one
  have hquad_r₀ : (X ^ 2 - C r₀ * X + 1 : ℂ[X]) = (X - C (τ : ℂ)) * (X - C (τ : ℂ)⁻¹) := by
    rw [hr₀_eq, map_add]
    have hmul : C (τ : ℂ) * C (τ : ℂ)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hτC_ne, map_one]
    calc
      X ^ 2 - (C (τ : ℂ) + C (τ : ℂ)⁻¹) * X + 1
          = X ^ 2 - (C (τ : ℂ) + C (τ : ℂ)⁻¹) * X + C (τ : ℂ) * C (τ : ℂ)⁻¹ := by rw [hmul]
      _ = (X - C (τ : ℂ)) * (X - C (τ : ℂ)⁻¹) := by ring
  have hS_real_bound : ∀ r ∈ S, ∃ t : ℝ, r = (t : ℂ) ∧ -2 ≤ t ∧ t ≤ 2 := by
    intro r hr
    set q_r : ℂ[X] := X ^ 2 - C r * X + 1
    set rest : ℂ[X] := ((S.erase r).map (fun u => X ^ 2 - C u * X + 1)).prod
    have hS_eq : r ::ₘ S.erase r = S := Multiset.cons_erase hr
    have hPC_split : PC = (X - C (τ : ℂ)) * ((X - C (τ : ℂ)⁻¹) * (q_r * rest)) := by
      rw [hPC_fac, ← hS_cons, Multiset.map_cons, Multiset.prod_cons, hquad_r₀,
        ← hS_eq, Multiset.map_cons, Multiset.prod_cons]
      ring
    have hPC_ne : PC ≠ 0 := hPC_monic.ne_zero
    have hmul1_ne : (X - C (τ : ℂ)) * ((X - C (τ : ℂ)⁻¹) * (q_r * rest)) ≠ 0 := by
      rwa [← hPC_split]
    have hmul2_ne : (X - C (τ : ℂ)⁻¹) * (q_r * rest) ≠ 0 := right_ne_zero_of_mul hmul1_ne
    have hmul3_ne : q_r * rest ≠ 0 := right_ne_zero_of_mul hmul2_ne
    have hqr_ne : q_r ≠ 0 := left_ne_zero_of_mul hmul3_ne
    have hPC_roots : PC.roots = {(τ : ℂ)} + ({(τ : ℂ)⁻¹} + (q_r.roots + rest.roots)) := by
      rw [hPC_split, Polynomial.roots_mul hmul1_ne, Polynomial.roots_mul hmul2_ne,
        Polynomial.roots_mul hmul3_ne, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    have hτ_not_in_qr : (τ : ℂ) ∉ q_r.roots := by
      rw [hPC_roots] at hPC_nodup
      have hdisj := (Multiset.nodup_add.mp hPC_nodup).2.2
      intro hmem
      have hmem2 : (τ : ℂ) ∈ ({(τ : ℂ)⁻¹} + (q_r.roots + rest.roots)) :=
        Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inl hmem)))
      exact Multiset.disjoint_left.mp hdisj (Multiset.mem_singleton_self (τ : ℂ)) hmem2
    have hqr_deg_ne : q_r.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree hqr_ne, quad_natDegree_complex r]
      decide
    obtain ⟨z, hz_eval⟩ := (IsAlgClosed.splits q_r).exists_eval_eq_zero hqr_deg_ne
    have hz_eq : z ^ 2 - r * z + 1 = 0 := by
      simpa [q_r] using hz_eval
    have hz_ne : z ≠ 0 := by
      intro h0
      rw [h0] at hz_eq
      norm_num at hz_eq
    have hr_sum : r = z + z⁻¹ := by
      field_simp [hz_ne]
      linear_combination -hz_eq
    have hzi_eval : q_r.eval z⁻¹ = 0 := by
      simp only [q_r, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one]
      field_simp [hz_ne]
      linear_combination hz_eq
    have hz_in_qr : z ∈ q_r.roots := (Polynomial.mem_roots hqr_ne).mpr hz_eval
    have hzi_in_qr : z⁻¹ ∈ q_r.roots := (Polynomial.mem_roots hqr_ne).mpr hzi_eval
    have hz_in_PC : z ∈ P.aroots ℂ := by
      change z ∈ PC.roots
      rw [hPC_roots]
      exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inr
        (Multiset.mem_add.mpr (Or.inl hz_in_qr)))))
    have hzi_in_PC : z⁻¹ ∈ P.aroots ℂ := by
      change z⁻¹ ∈ PC.roots
      rw [hPC_roots]
      exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inr
        (Multiset.mem_add.mpr (Or.inl hzi_in_qr)))))
    have hz_ne_τ : z ≠ (τ : ℂ) := fun h => hτ_not_in_qr (h ▸ hz_in_qr)
    have hzi_ne_τ : z⁻¹ ≠ (τ : ℂ) := fun h => hτ_not_in_qr (h ▸ hzi_in_qr)
    have hz_le1 : ‖z‖ ≤ 1 := hτ.2.2.1 z hz_in_PC hz_ne_τ
    have hzi_le1 : ‖z⁻¹‖ ≤ 1 := hτ.2.2.1 z⁻¹ hzi_in_PC hzi_ne_τ
    rw [norm_inv] at hzi_le1
    have hz_norm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
    have hz_ge1 : 1 ≤ ‖z‖ := by
      have hmul := mul_le_mul_of_nonneg_right hzi_le1 (le_of_lt hz_norm_pos)
      rwa [inv_mul_cancel₀ (ne_of_gt hz_norm_pos), one_mul] at hmul
    have hz_norm1 : ‖z‖ = 1 := le_antisymm hz_le1 hz_ge1
    have hz_mul_conj : z * starRingEnd ℂ z = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz_norm1]
      norm_num
    have hz_inv_conj : z⁻¹ = starRingEnd ℂ z := (eq_inv_of_mul_eq_one_right hz_mul_conj).symm
    refine ⟨2 * z.re, ?_, ?_, ?_⟩
    · rw [hr_sum, hz_inv_conj]
      apply Complex.ext
      · simp; ring
      · simp
    · have hre : |z.re| ≤ 1 := by rw [← hz_norm1]; exact Complex.abs_re_le_norm z
      linarith [(abs_le.mp hre).1]
    · have hre : |z.re| ≤ 1 := by rw [← hz_norm1]; exact Complex.abs_re_le_norm z
      linarith [(abs_le.mp hre).2]
  -- Evaluate norms of Q(2), Q(-1), Q(-2)
  have hQ_norm_eval : ∀ k : ℤ,
      |((Q.eval k : ℤ) : ℝ)| =
        ‖(k : ℂ) - r₀‖ * (S.map (fun r => ‖(k : ℂ) - r‖)).prod := by
    intro k
    have h1 : ((Q.eval k : ℤ) : ℂ) = QC.eval (k : ℂ) := by
      simp [QC, Polynomial.eval_map, Polynomial.eval₂_at_intCast]
    have h2 : QC.eval (k : ℂ) = (QC.roots.map (fun r => (k : ℂ) - r)).prod :=
      hQC_splits.eval_eq_prod_roots_of_monic hQC_monic (k : ℂ)
    have hnorm : |((Q.eval k : ℤ) : ℝ)| = ‖((Q.eval k : ℤ) : ℂ)‖ := by
      rw [show ((Q.eval k : ℤ) : ℂ) = (((Q.eval k : ℤ) : ℝ) : ℂ) by norm_cast,
        Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm, h1, h2, ← hS_cons, Multiset.map_cons, Multiset.prod_cons,
      norm_mul, multiset_norm_prod]
  have hs_gt2 : 2 < s := by
    have hsq : 0 < (τ - 1) ^ 2 := sq_pos_of_pos (by linarith [hτ.1])
    have hid : s - 2 = (τ - 1) ^ 2 / τ := by
      simp only [s]
      field_simp [hτ_ne]
      ring
    have hpos : 0 < s - 2 := by rw [hid]; exact div_pos hsq hτ_pos
    linarith
  have hnorm_r0_2 : ‖((2 : ℤ) : ℂ) - r₀‖ = s - 2 := by
    rw [show ((2 : ℤ) : ℂ) - r₀ = (((2 - s : ℝ) : ℂ)) by simp [r₀],
      Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    ring
  have hnorm_r0_m1 : ‖((-1 : ℤ) : ℂ) - r₀‖ = s + 1 := by
    rw [show ((-1 : ℤ) : ℂ) - r₀ = (((-1 - s : ℝ) : ℂ)) by simp [r₀],
      Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    ring
  have hnorm_r0_m2 : ‖((-2 : ℤ) : ℂ) - r₀‖ = s + 2 := by
    rw [show ((-2 : ℤ) : ℂ) - r₀ = (((-2 - s : ℝ) : ℂ)) by simp [r₀],
      Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    ring
  -- Integer lower bound 1 ≤ |Q(2)|^3 * |Q(-1)| * |Q(-2)|
  have hint_ge1 : ∀ k : ℤ, Q.eval k ≠ 0 → (1 : ℝ) ≤ |((Q.eval k : ℤ) : ℝ)| := by
    intro k hk
    have h1 : (1 : ℤ) ≤ |Q.eval k| := Int.one_le_abs hk
    exact_mod_cast h1
  have hprod_ge1 :
      (1 : ℝ) ≤ |((Q.eval 2 : ℤ) : ℝ)| ^ 3 * |((Q.eval (-1) : ℤ) : ℝ)| *
        |((Q.eval (-2) : ℤ) : ℝ)| := by
    have h2 := hint_ge1 2 hQ2_ne
    have hm1 := hint_ge1 (-1) hQm1_ne
    have hm2 := hint_ge1 (-2) hQm2_ne
    have h2_3 : (1 : ℝ) ≤ |((Q.eval 2 : ℤ) : ℝ)| ^ 3 := by
      simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) h2 3
    have h2m1 : (1 : ℝ) ≤ |((Q.eval 2 : ℤ) : ℝ)| ^ 3 * |((Q.eval (-1) : ℤ) : ℝ)| := by
      nlinarith
    nlinarith
  -- Combine with sup bound 16 on each r ∈ S
  have hprod_eq :
      |((Q.eval 2 : ℤ) : ℝ)| ^ 3 * |((Q.eval (-1) : ℤ) : ℝ)| * |((Q.eval (-2) : ℤ) : ℝ)| =
        (s - 2) ^ 3 * (s + 1) * (s + 2) *
          (S.map (fun r => ‖((2 : ℤ) : ℂ) - r‖ ^ 3 * ‖((-1 : ℤ) : ℂ) - r‖ *
            ‖((-2 : ℤ) : ℂ) - r‖)).prod := by
    rw [hQ_norm_eval 2, hQ_norm_eval (-1), hQ_norm_eval (-2),
      hnorm_r0_2, hnorm_r0_m1, hnorm_r0_m2]
    rw [multiset_prod_map_mul, multiset_prod_map_mul, multiset_prod_map_pow]
    ring
  have hS_prod_le :
      (S.map (fun r => ‖((2 : ℤ) : ℂ) - r‖ ^ 3 * ‖((-1 : ℤ) : ℂ) - r‖ *
        ‖((-2 : ℤ) : ℂ) - r‖)).prod ≤ (16 : ℝ) ^ (m - 1) := by
    rw [← hS_card]
    refine multiset_prod_map_le_pow S _ 16 (by norm_num) fun r hr => ?_
    refine ⟨by positivity, ?_⟩
    obtain ⟨t, rfl, ht1, ht2⟩ := hS_real_bound r hr
    have h2 : ‖((2 : ℤ) : ℂ) - (t : ℂ)‖ = 2 - t := by
      rw [show ((2 : ℤ) : ℂ) - (t : ℂ) = (((2 - t : ℝ) : ℂ)) by simp,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    have hm1 : ‖((-1 : ℤ) : ℂ) - (t : ℂ)‖ = |1 + t| := by
      rw [show ((-1 : ℤ) : ℂ) - (t : ℂ) = (((-(1 + t) : ℝ) : ℂ)) by simp; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_neg]
    have hm2 : ‖((-2 : ℤ) : ℂ) - (t : ℂ)‖ = 2 + t := by
      rw [show ((-2 : ℤ) : ℂ) - (t : ℂ) = (((-(2 + t) : ℝ) : ℂ)) by simp; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by linarith)]
    rw [h2, hm1, hm2]
    exact weight_bound_on_interval ht1 ht2
  have hs_fac_nonneg : 0 ≤ (s - 2) ^ 3 * (s + 1) * (s + 2) := by
    have h1 : 0 ≤ s - 2 := by linarith
    have h2 : 0 ≤ s + 1 := by linarith
    have h3 : 0 ≤ s + 2 := by linarith
    positivity
  refine ⟨m, hdegP, hm2, ?_⟩
  calc
    (1 : ℝ) ≤ |((Q.eval 2 : ℤ) : ℝ)| ^ 3 * |((Q.eval (-1) : ℤ) : ℝ)| *
          |((Q.eval (-2) : ℤ) : ℝ)| := hprod_ge1
    _ = (s - 2) ^ 3 * (s + 1) * (s + 2) *
          (S.map (fun r => ‖((2 : ℤ) : ℂ) - r‖ ^ 3 * ‖((-1 : ℤ) : ℂ) - r‖ *
            ‖((-2 : ℤ) : ℂ) - r‖)).prod := hprod_eq
    _ ≤ (s - 2) ^ 3 * (s + 1) * (s + 2) * (16 : ℝ) ^ (m - 1) :=
          mul_le_mul_of_nonneg_left hS_prod_le hs_fac_nonneg

end AlgebraicBound

theorem OMA.solution : OMA.R_arxiv_2401_05843_R1.H1 := by
  intro τ hτ hdeg8 b hb0 hb1 hbeq
  by_contra hnot
  have hlt : τ < b⁻¹ := lt_of_not_ge hnot
  obtain ⟨m, hdegP, _, hbound⟩ := salem_trace_lower_bound hτ
  have hm4 : m ≤ 4 := by omega
  have hpow_le : (16 : ℝ) ^ (m - 1) ≤ 4096 := by
    calc
      (16 : ℝ) ^ (m - 1) ≤ (16 : ℝ) ^ 3 :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      _ = 4096 := by norm_num
  have hτ_pos : 0 < τ := by linarith [hτ.1]
  have hτ_ne : τ ≠ 0 := ne_of_gt hτ_pos
  have hb_ne : b ≠ 0 := ne_of_gt hb0
  set s : ℝ := τ + τ⁻¹
  have hs_gt2 : 2 < s := by
    have hsq : 0 < (τ - 1) ^ 2 := sq_pos_of_pos (by linarith [hτ.1])
    have hid : s - 2 = (τ - 1) ^ 2 / τ := by
      simp only [s]; field_simp [hτ_ne]; ring
    have hpos : 0 < s - 2 := by rw [hid]; exact div_pos hsq hτ_pos
    linarith
  have hs_fac_nonneg : 0 ≤ (s - 2) ^ 3 * (s + 1) * (s + 2) := by
    have h1 : 0 ≤ s - 2 := by linarith
    have h2 : 0 ≤ s + 1 := by linarith
    have h3 : 0 ≤ s + 2 := by linarith
    positivity
  have h1_le : (1 : ℝ) ≤ (s - 2) ^ 3 * (s + 1) * (s + 2) * 4096 :=
    hbound.trans (mul_le_mul_of_nonneg_left hpow_le hs_fac_nonneg)
  -- Lower bound 17 / 20 < b from -1 + b + b ^ 12 = 0
  have hb_gt : (17 / 20 : ℝ) < b := by
    by_contra hnotb
    have hble : b ≤ 17 / 20 := le_of_not_gt hnotb
    have hpow : b ^ 12 ≤ (17 / 20 : ℝ) ^ 12 :=
      pow_le_pow_left₀ (le_of_lt hb0) hble 12
    have hsum : -1 + b + b ^ 12 ≤ -1 + (17 / 20 : ℝ) + (17 / 20 : ℝ) ^ 12 := by linarith
    rw [hbeq] at hsum
    norm_num at hsum
  -- Upper bound s = τ + τ⁻¹ < b⁻¹ + b < 689 / 340
  have hs_lt_b : s < b⁻¹ + b := by
    have hdiff : (b⁻¹ + b) - s = (b⁻¹ - τ) * (1 - b * τ⁻¹) := by
      simp only [s]
      field_simp [hτ_ne, hb_ne]
      ring
    have h1 : 0 < b⁻¹ - τ := by linarith
    have h2 : 0 < 1 - b * τ⁻¹ := by
      have hbt : b * τ⁻¹ < 1 := by
        calc
          b * τ⁻¹ < 1 * τ⁻¹ := mul_lt_mul_of_pos_right hb1 (inv_pos.mpr hτ_pos)
          _ = τ⁻¹ := one_mul _
          _ < 1 := inv_lt_one_of_one_lt₀ hτ.1
      linarith
    linarith [mul_pos h1 h2]
  have hb_lt_frac : b⁻¹ + b < 689 / 340 := by
    have hdiff : (20 / 17 + 17 / 20 : ℝ) - (b⁻¹ + b) =
        (20 / 17 - b⁻¹) * (1 - (17 / 20) * b) := by
      field_simp [hb_ne]
      ring
    have hinv_lt : b⁻¹ < 20 / 17 := by
      have h1 : (17 / 20 : ℝ)⁻¹ = 20 / 17 := by norm_num
      rw [← h1]
      exact inv_strictAnti₀ (by norm_num) hb_gt
    have h1 : 0 < 20 / 17 - b⁻¹ := by linarith
    have h2 : 0 < 1 - (17 / 20 : ℝ) * b := by nlinarith
    have hsum : (20 / 17 + 17 / 20 : ℝ) = 689 / 340 := by norm_num
    linarith [mul_pos h1 h2]
  have hs_lt : s < 689 / 340 := lt_trans hs_lt_b hb_lt_frac
  -- Final contradiction
  have hs2_lt : s - 2 < 9 / 340 := by linarith
  have hs2_pos : 0 < s - 2 := by linarith
  have hs2_cube : (s - 2) ^ 3 < (9 / 340 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ hs2_lt (le_of_lt hs2_pos) (by norm_num)
  have hsp1_lt : s + 1 < 1029 / 340 := by linarith
  have hsp2_lt : s + 2 < 1369 / 340 := by linarith
  have hprod_lt : (s - 2) ^ 3 * (s + 1) * (s + 2) * 4096 <
      (9 / 340 : ℝ) ^ 3 * (1029 / 340) * (1369 / 340) * 4096 := by
    have hA : (s - 2) ^ 3 * (s + 1) < (9 / 340 : ℝ) ^ 3 * (1029 / 340) :=
      mul_lt_mul'' hs2_cube hsp1_lt (by positivity) (by linarith)
    have hB : (s - 2) ^ 3 * (s + 1) * (s + 2) <
        (9 / 340 : ℝ) ^ 3 * (1029 / 340) * (1369 / 340) :=
      mul_lt_mul'' hA hsp2_lt (by positivity) (by linarith)
    linarith
  have hnum : (9 / 340 : ℝ) ^ 3 * (1029 / 340) * (1369 / 340) * 4096 < 1 := by norm_num
  linarith
