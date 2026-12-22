import OMAStatements.S_mo_202051

theorem OMA.solution : type_of% @OMA.S_mo_202051.main := by
  intro X Y Z P _ _ _ _ _ _ _ _ n k hk hkn piPull inc j p dx dy dz push E u C h1 h2 h3 h4 h5 h6 h7 D q
  have hpush : ∀ a, push (u^a) = OMA.S_mo_202051.coeff k C a := by
    intro a
    induction a using Nat.strong_induction_on with
    | _ a ih =>
      by_cases ha : a < k
      · rw [OMA.S_mo_202051.coeff, dif_pos ha]; exact h6 a ha
      · rw [OMA.S_mo_202051.coeff, dif_neg ha]
        have e : u^a = u^(a-k) * u^k := by rw [← pow_add]; congr 1; omega
        rw [e, h7, mul_neg, Finset.mul_sum, map_neg, map_sum]
        congr 1
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have hi := i.isLt
        rw [mul_left_comm, ← pow_add, h5, ih _ (by omega)]
  have key : ∀ m, dy (piPull (D^(n-(m+1))) * E^(m+1)) =
      (-1:ℚ)^m * dz (inc D^(n-(m+1)) * OMA.S_mo_202051.coeff k C m) := by
    intro m
    rw [pow_succ, ← mul_assoc, h4, map_mul, h2, map_pow j E, h3, neg_pow, ← hpush]
    have : ((-1:P)^m * u^m) = ((-1:ℚ)^m) • u^m := by
      rw [Algebra.smul_def]; simp
    rw [this, mul_smul_comm, map_smul, h5, map_smul, smul_eq_mul, map_pow]
  rw [add_comm, add_pow, Finset.sum_range_succ', map_add, map_sum]
  rw [add_comm]
  congr 1
  · simp [← map_pow, h1]
  · refine Finset.sum_congr rfl (fun a _ => ?_)
    have : (q • E) ^ (a + 1) * piPull D ^ (n - (a + 1)) * ((n.choose (a + 1) : ℕ) : Y)
        = ((n.choose (a+1) : ℚ) * q^(a+1)) • (piPull (D^(n-(a+1))) * E^(a+1)) := by
      rw [smul_pow, Algebra.smul_def, Algebra.smul_def, map_mul, map_pow, map_natCast, map_pow]
      ring
    rw [this, map_smul, smul_eq_mul, key]
    ring
