import OMAStatements.S_mo_159096

/-!
The key step is to cancel just the first geometric factor. Its upper
boundary term cannot affect any queried coefficient. This gives two
smaller states even when some coordinates of the requested weight are
negative.
-/

-- Credit: @fallen-blossom

namespace CubicPlethysm

open OMA.S_mo_159096

variable {d : ℕ}

private theorem shift (j n : ℤ) (a u : Weight d) (P : Poly d) :
    (X j a * P).coeff (n, u) = P.coeff (n - j, u - a) := by
  rw [mul_comm, X, AddMonoidAlgebra.coeff_mul_single_apply, mul_one]
  rfl

private theorem power (a : Weight d) (j : ℕ) :
    X 1 a ^ j = X (j : ℤ) (j • a) := by
  simp [X, AddMonoidAlgebra.single_pow, Prod.smul_mk]

private theorem subtract (j n : ℤ) (a u : Weight d) (P : Poly d) :
    ((1 - X j a) * P).coeff (n, u) =
      P.coeff (n, u) - P.coeff (n - j, u - a) := by
  rw [sub_mul, one_mul, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, shift]

private theorem delta_coeff (r : List (Weight d)) (n : ℤ) (u : Weight d) :
    (delta r).coeff (n, u) = if n = 0 then difference r u else 0 := by
  induction r generalizing u with
  | nil =>
    simp only [delta, List.map_nil, List.prod_nil, AddMonoidAlgebra.one_def,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply, difference]
    by_cases hn : n = 0 <;> simp [Prod.ext_iff, hn, eq_comm]
  | cons a r ih =>
    have eq : delta (a :: r) = (1 - X 0 a) * delta r := by
      simp only [delta, List.map_cons, List.prod_cons]
    rw [eq, subtract, sub_zero, ih, ih, difference]
    split <;> simp

private theorem series_cons (N : ℕ) (a : Weight d) (w : List (Weight d)) :
    series N (a :: w) =
      (∑ j ∈ Finset.range (N + 1), X 1 a ^ j) * series N w := by
  simp only [series, List.map_cons, List.prod_cons, mul_assoc]

private theorem vanishes (N : ℕ) (w : List (Weight d)) (n : ℤ)
    (u : Weight d) (hn : n < 0) : (series N w).coeff (n, u) = 0 := by
  induction w generalizing n u with
  | nil =>
    simp only [series, List.map_nil, List.prod_nil, one_mul, delta_coeff, if_neg hn.ne]
  | cons a w ih =>
    rw [series_cons, Finset.sum_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro j _
    rw [power, shift]
    exact ih _ _ (by omega)

private theorem step (N : ℕ) (a : Weight d) (w : List (Weight d)) (n : ℤ)
    (u : Weight d) (hn : n ≤ N) :
    (series N (a :: w)).coeff (n, u) = (series N w).coeff (n, u) +
      (series N (a :: w)).coeff (n - 1, u - a) := by
  have e : (1 - X 1 a) * series N (a :: w) =
      (1 - X 1 a ^ (N + 1)) * series N w := by
    rw [series_cons, ← mul_assoc, mul_neg_geom_sum]
  rw [power] at e
  have c := congrArg (fun P : Poly d => P.coeff (n, u)) e
  rw [subtract, subtract, vanishes N w (n - ((N + 1 : ℕ) : ℤ)) _ (by omega), sub_zero] at c
  exact sub_eq_iff_eq_add.mp c

private theorem at_degree (N : ℕ) (w : List (Weight d)) (n : ℕ)
    (u : Weight d) (hn : n ≤ N) :
    (series N w).coeff ((n : ℤ), u) = table w n u := by
  induction w generalizing n u with
  | nil =>
    simp [series, delta_coeff, table]
  | cons a w ih =>
    induction n generalizing u with
    | zero =>
      rw [step N a w _ u (by omega), ih 0 u hn, vanishes N (a :: w) _ _ (by omega),
        add_zero, table, includeWeight]
    | succ n ind =>
      rw [step N a w _ u (by omega), ih _ u hn]
      rw [show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by omega, ind _ (by omega),
        table, includeWeight]

end CubicPlethysm

open OMA.S_mo_159096

theorem OMA.solution : type_of% @OMA.S_mo_159096.main := by
  intro d n u
  exact CubicPlethysm.at_degree n (cubics d) n u le_rfl
