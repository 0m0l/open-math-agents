import OMAStatements.S_oeis_a378145

-- Riordan triangle identities conjectured by Werner Schulte in OEIS A378145.
-- The Catalan equation gives a recurrence in the two exponents. Its finite
-- expansion has binomial coefficients by Pascal's rule.
-- Original formalization credited to @agchua.
open OMA.S_oeis_a378145 PowerSeries Finset

private theorem catalan_eq : Cx = 1 + X * Cx ^ 2 := by
  ext n
  cases n with
  | zero => simp [Cx]
  | succ n =>
    rw [map_add, coeff_one, if_neg (show n + 1 ≠ 0 by omega), zero_add,
      coeff_succ_X_mul, sq, coeff_mul]
    simp only [Cx, coeff_mk]
    exact_mod_cast catalan_succ' n

private noncomputable def V (g : PowerSeries ℤ) (n m k : ℕ) :=
  coeff n (g * (X * Cx) ^ k * Cx ^ m)

private theorem beyond (g : PowerSeries ℤ) (n m k : ℕ) (h : n < k) : V g n m k = 0 := by
  rw [V, show g * (X * Cx) ^ k * Cx ^ m = X ^ k * (g * Cx ^ k * Cx ^ m) by ring,
    coeff_X_pow_mul', if_neg (by omega)]

private theorem stepV (g : PowerSeries ℤ) (n m k : ℕ) :
    V g n (m+1) k = V g n m k + V g n (m+1) (k+1) := by
  unfold V
  rw [← map_add]
  congr 1
  linear_combination (g * (X * Cx) ^ k * Cx ^ m) * catalan_eq

private def layer (f : ℕ → ℤ) (m k d : ℕ) :=
  ∑ i ∈ range (d+1), ((i+m).choose i : ℤ) * f (i+k)

private theorem pascal (f : ℕ → ℤ) (m k d : ℕ) :
    layer f (m+1) k (d+1) = layer f m k (d+1) + layer f (m+1) (k+1) d := by
  unfold layer
  rw [sum_range_succ' _ (d+1), sum_range_succ' (fun i => ((i+m).choose i : ℤ) * f (i+k)) (d+1)]
  simp only [Nat.succ_add, Nat.choose_succ_succ, Nat.cast_add, add_mul, sum_add_distrib,
    Nat.choose_zero_right, Nat.cast_one, one_mul, zero_add, Nat.add_succ]
  ring

private theorem expand (g : PowerSeries ℤ) (n m k d : ℕ) (h : k+d=n) :
    V g n (m+1) k = layer (V g n 0) m k d := by
  induction d generalizing k m with
  | zero =>
    subst n
    simp only [layer, sum_range_one, Nat.choose_zero_right, Nat.cast_one, one_mul, zero_add]
    induction m with
    | zero => rw [stepV, beyond _ _ _ (k+1) (by omega), add_zero]
    | succ m ih => rw [stepV, beyond _ _ _ (k+1) (by omega), add_zero, ih]
  | succ d ih =>
    induction m with
    | zero =>
      rw [stepV, ih 0 (k+1) (by omega)]
      simp only [layer, Nat.add_zero, Nat.choose_self, Nat.cast_one, one_mul]
      rw [sum_range_succ' _ (d+1)]
      simp [add_assoc, add_left_comm, add_comm]
    | succ m hm => rw [stepV, hm, ih (m+1) (k+1) (by omega), pascal]

-- Combining adjacent columns gives coefficient k+1 on the k-th column.
private theorem weighted (c : ℕ → ℤ) (N : ℕ) :
    ∑ k ∈ range (N+1), ((1+k/2 : ℕ) : ℤ) * (c k + c (k+1)) =
      ∑ k ∈ range (N+1), ((k : ℤ)+1) * c k + ((1+N/2 : ℕ) : ℤ) * c (N+1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ _ (N+1), sum_range_succ (fun k => ((k : ℤ)+1) * c k) (N+1), ih]
    have h : ((1+N/2 : ℕ) : ℤ) + ((1+(N+1)/2 : ℕ) : ℤ) = (N : ℤ)+2 := by omega
    push_cast at *
    linear_combination c (N+1) * h

theorem OMA.solution : type_of% @OMA.S_oeis_a378145.main := by
  constructor
  · intro n k m hk hm
    cases m with
    | zero => omega
    | succ m =>
      have h := (expand (1+X*Cx) n m k (n-k) (by omega)).symm
      simp only [layer, V, pow_zero, mul_one] at h
      simpa [T, show (1+X*Cx) * (X*Cx)^(m+1+k) =
        X^(m+1) * ((1+X*Cx) * (X*Cx)^k * Cx^(m+1)) by ring,
        coeff_X_pow_mul] using h
  · intro n
    have ht (k : ℕ) : T n k = V 1 n 0 k + V 1 n 0 (k+1) := by
      simp only [T, V, one_mul, pow_zero, mul_one, ← map_add]
      congr 1
      ring
    have hc : (catalan (n+1) : ℤ) = V 1 n 2 0 := by
      have h := congrArg (coeff (n+1)) catalan_eq
      simpa [V, Cx, coeff_one, coeff_succ_X_mul] using h
    simp_rw [ht]
    rw [weighted, beyond _ _ _ (n+1) (by omega), mul_zero, add_zero, hc,
      expand 1 n 1 0 n (by omega)]
    simp [layer, Nat.choose_succ_self_right]
