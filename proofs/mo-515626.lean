import OMAStatements.S_mo_515626

namespace OMA.MultiplicityProof

open Filter PowerSeries

private abbrev Series := PowerSeries ℚ

private noncomputable def delta : Series := 1 - PowerSeries.X

private def geometric : Series := PowerSeries.mk fun _ => 1

private lemma coeff_delta_succ (F : Series) (n : ℕ) :
    coeff (n + 1) (delta * F) = coeff (n + 1) F - coeff n F := by
  rw [mul_comm delta F, delta, mul_sub, mul_one, map_sub, coeff_succ_mul_X]

private lemma delta_geometric : delta * geometric = 1 := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    rw [mul_comm delta geometric, delta, mul_sub, mul_one, map_sub, coeff_zero_mul_X]
    simp [geometric, coeff_one]
  | succ n =>
    rw [coeff_delta_succ]
    simp [geometric, coeff_one]

private lemma coeff_geometric_mul (F : Series) (n : ℕ) :
    coeff n (geometric * F) = ∑ i ∈ Finset.range (n + 1), coeff i F := by
  rw [mul_comm, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i F * coeff j geometric)]
  simp [geometric]

private lemma coeff_delta_pow (F : Series) (d k : ℕ) :
    coeff (k + d) (delta ^ d * F) =
      (fwdDiff (1 : ℕ))^[d] (fun n => coeff n F) k := by
  induction d generalizing k with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ, pow_succ', mul_assoc, coeff_delta_succ,
      Function.iterate_succ_apply', fwdDiff]
    rw [show k + d + 1 = k + 1 + d by omega, ih, ih]

private lemma diff_eval (P : Polynomial ℚ) (F : Series) {N : ℕ}
    (h : ∀ k ≥ N, coeff k F = P.eval (k : ℚ)) (d : ℕ) :
    ∀ k ≥ N, (fwdDiff (1 : ℕ))^[d] (fun n => coeff n F) k =
      (fwdDiff (1 : ℚ))^[d] (fun x => P.eval x) (k : ℚ) := by
  induction d with
  | zero => exact h
  | succ d ih =>
    intro k hk
    simp only [Function.iterate_succ_apply', fwdDiff]
    rw [ih (k + 1) (by omega), ih k hk, Nat.cast_add, Nat.cast_one]

private lemma normalize (P : Polynomial ℚ) (F : Series)
    (h : ∀ᶠ k : ℕ in atTop, P.eval (k : ℚ) =
      ∑ i ∈ Finset.range (k + 1), coeff i F) :
    ∃ U : Polynomial ℚ, (U : Series) = delta ^ P.natDegree * F ∧
      U.eval 1 = OMA.S_mo_515626.multiplicity P := by
  let H := delta ^ P.natDegree * (geometric * F)
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  have hc : ∀ k ≥ N + P.natDegree,
      coeff k H = OMA.S_mo_515626.multiplicity P := by
    intro k hk
    have hshift : k - P.natDegree + P.natDegree = k := by omega
    change coeff k (delta ^ P.natDegree * (geometric * F)) = _
    rw [← hshift, coeff_delta_pow,
      diff_eval P (geometric * F) (fun n hn => (coeff_geometric_mul F n).trans (hN n hn).symm)
        P.natDegree (k - P.natDegree) (by omega)]
    rw [P.fwdDiff_iter_degree_eq_factorial]
    simp [OMA.S_mo_515626.multiplicity, mul_comm]
  let U := PowerSeries.trunc (N + P.natDegree + 1) (delta * H)
  have hU : (U : Series) = delta * H := by
    apply PowerSeries.ext
    intro k
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    split_ifs with hk
    · rfl
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
      rw [coeff_delta_succ, hc (j + 1) (by omega), hc j (by omega), sub_self]
  have hGF : geometric * (U : Series) = H := by
    rw [hU, ← mul_assoc, mul_comm geometric delta, delta_geometric, one_mul]
  refine ⟨U, ?_, ?_⟩
  · rw [hU]
    calc
      delta * H = delta ^ P.natDegree * ((delta * geometric) * F) := by dsimp [H]; ring
      _ = delta ^ P.natDegree * F := by rw [delta_geometric, one_mul]
  · let k := max U.natDegree (N + P.natDegree)
    have hdegree : U.natDegree < k + 1 := by dsimp [k]; omega
    have hlarge : N + P.natDegree ≤ k := le_max_right _ _
    calc
      U.eval 1 = ∑ i ∈ Finset.range (k + 1), coeff i (U : Series) := by
        rw [Polynomial.eval_eq_sum_range' hdegree]
        simp [Polynomial.coeff_coe]
      _ = coeff k (geometric * (U : Series)) := (coeff_geometric_mul _ _).symm
      _ = OMA.S_mo_515626.multiplicity P := by rw [hGF, hc k hlarge]

private lemma order_le (F : Series) (U V : Polynomial ℚ) (m n : ℕ)
    (hU : (U : Series) = delta ^ m * F) (hV : (V : Series) = delta ^ n * F)
    (hne : V.eval 1 ≠ 0) : n ≤ m := by
  by_contra! hlt
  have hn : n = n - m + m := by omega
  have hpoly : V = (1 - Polynomial.X) ^ (n - m) * U := by
    apply Polynomial.coe_injective
    push_cast
    rw [hU, hV, ← delta, ← mul_assoc, ← pow_add]
    exact congrArg (fun e => delta ^ e * F) hn
  apply hne
  rw [hpoly, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_X, sub_self, zero_pow (by omega), zero_mul]

private lemma multiplicity_ne_zero (P : Polynomial ℚ) (hp : P ≠ 0) :
    OMA.S_mo_515626.multiplicity P ≠ 0 := by
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    (Polynomial.leadingCoeff_ne_zero.mpr hp)

end OMA.MultiplicityProof

open Filter OMA.MultiplicityProof

theorem OMA.solution : type_of% @OMA.S_mo_515626.main := by
  intro a b P Q R hP hQ hR hPa hQb hRab
  let A : Series := PowerSeries.mk fun i => (a i : ℚ)
  let B : Series := PowerSeries.mk fun i => (b i : ℚ)
  obtain ⟨U, hU, hUe⟩ := normalize P A (by simpa [A] using hPa)
  obtain ⟨V, hV, hVe⟩ := normalize Q B (by simpa [B] using hQb)
  obtain ⟨W, hW, hWe⟩ := normalize R (A * B) (by
    filter_upwards [hRab] with k hk
    simpa [PowerSeries.coeff_mul, A, B] using hk)
  have hUV : ((U * V : Polynomial ℚ) : Series) =
      delta ^ (P.natDegree + Q.natDegree) * (A * B) := by
    rw [Polynomial.coe_mul, hU, hV, pow_add]
    ring
  have hWne : W.eval 1 ≠ 0 := hWe ▸ multiplicity_ne_zero R hR
  have hUVne : (U * V).eval 1 ≠ 0 := by
    rw [Polynomial.eval_mul, hUe, hVe]
    exact mul_ne_zero (multiplicity_ne_zero P hP) (multiplicity_ne_zero Q hQ)
  have hd : R.natDegree = P.natDegree + Q.natDegree :=
    le_antisymm (order_le (A * B) (U * V) W _ _ hUV hW hWne)
      (order_le (A * B) W (U * V) _ _ hW hUV hUVne)
  have he : W = U * V := by
    apply Polynomial.coe_injective
    rw [hW, hd, hUV]
  exact ⟨hd, by rw [← hWe, he, Polynomial.eval_mul, hUe, hVe]⟩
