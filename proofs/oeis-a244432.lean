import OMAStatements.S_oeis_a244432

namespace PellEGF

open OMA.S_oeis_a244432 PowerSeries

private noncomputable abbrev F : PowerSeries ℚ := PowerSeries.subst L (PowerSeries.exp ℚ)

private noncomputable def shift (p : PowerSeries ℚ) : PowerSeries ℚ :=
  p - C 2 * (p * X ^ 1) - p * X ^ 2

private theorem coeff_shift (p : PowerSeries ℚ) (n : ℕ) :
    coeff n (shift p) = coeff n p -
      2 * (if 1 ≤ n then coeff (n - 1) p else 0) -
      (if 2 ≤ n then coeff (n - 2) p else 0) := by
  simp only [shift, map_sub, coeff_C_mul, coeff_mul_X_pow']

private theorem coeff_dL (n : ℕ) :
    coeff n (derivative ℚ L) = (pell (n + 1) : ℚ) := by
  rw [coeff_derivative]
  simp [L, show (n : ℚ) + 1 ≠ 0 by positivity]

private theorem shift_dL : shift (derivative ℚ L) = 1 := by
  ext n
  rw [coeff_shift, coeff_one]
  rcases n with _ | _ | n
  · norm_num [coeff_dL, pell]
  · norm_num [coeff_dL, pell]
  · simp (disch := omega) only [if_pos, if_neg, coeff_dL,
      show n + 2 - 1 = n + 1 by omega]
    rw [pell.eq_3 (n + 1)]
    push_cast
    ring

private theorem L_zero : constantCoeff L = 0 := by simp [L]

/-- The Pell recurrence gives the first-order differential equation for the e.g.f. -/
private theorem equation : shift (derivative ℚ F) = F := by
  rw [F, derivative_subst (HasSubst.of_constantCoeff_zero' L_zero), derivative_exp]
  calc
    shift (F * derivative ℚ L) = F * shift (derivative ℚ L) := by unfold shift; ring
    _ = F := by simp [shift_dL]

private theorem a_zero : a 0 = 1 := by
  rw [a, Nat.factorial_zero, Nat.cast_one, one_mul,
    coeff_subst' (HasSubst.of_constantCoeff_zero' L_zero), finsum_eq_single _ 0]
  · simp
  · intro n hn
    simp [coeff_zero_eq_constantCoeff, L_zero, zero_pow hn]

private theorem a_one : a 1 = 1 := by
  have h := congrArg (coeff 0) equation
  rw [coeff_shift, coeff_derivative] at h
  norm_num at h
  rw [← coeff_zero_eq_constantCoeff] at h
  have h₀ : coeff 0 F = 1 := by simpa [a, F] using a_zero
  simpa [a, F] using h.trans h₀

private theorem a_rec (n : ℕ) :
    a (n + 2) = (2 * (n + 1 : ℚ) + 1) * a (n + 1) +
      (n + 1 : ℚ) * n * a n := by
  have h := congrArg (coeff (n + 1)) equation
  rw [coeff_shift] at h
  have h₁ : 1 ≤ n + 1 := by omega
  simp only [h₁, if_true, Nat.add_sub_cancel, coeff_derivative] at h
  cases n with
  | zero =>
    norm_num [a, F, Nat.factorial] at *
    linarith
  | succ n =>
    have h₂ : 2 ≤ n + 1 + 1 := by omega
    have h₃ : n + 1 + 1 - 2 = n := by omega
    simp only [h₂, if_true, h₃] at h
    simp only [a, ← show F = subst L (PowerSeries.exp ℚ) from rfl]
    rw [show n + 1 + 2 = (n + 1 + 1) + 1 by omega]
    rw [Nat.factorial_succ (n + 1 + 1), Nat.factorial_succ (n + 1)]
    rw [Nat.factorial_succ n]
    push_cast at h ⊢
    linear_combination ((n + 1 : ℚ) * (n + 2 : ℚ) * (n.factorial : ℚ)) * h


private def run {R : Type*} [Ring R] (b x y : R) : ℕ → R
  | 0 => x
  | 1 => y
  | i + 2 => (2 * (b + i + 1) + 1) * run b x y (i + 1) +
      (b + i + 1) * (b + i) * run b x y i

private abbrev seq := run (0 : ℤ) 1 1

private theorem seq_rec (n : ℕ) :
    seq (n + 2) = (2 * ((n : ℤ) + 1) + 1) * seq (n + 1) +
      ((n : ℤ) + 1) * n * seq n := by
  simpa only [zero_add] using run.eq_3 (0 : ℤ) 1 1 n

private theorem a_seq : ∀ n : ℕ, a n = (seq n : ℚ)
  | 0 => a_zero
  | 1 => a_one
  | n + 2 => by
    rw [a_rec, seq_rec, a_seq (n + 1), a_seq n]
    push_cast
    rfl

private theorem seq_shift (b : ℕ) (t x y : ℤ)
    (hx : seq b = t * x) (hy : seq (b + 1) = t * y) :
    ∀ i : ℕ, seq (b + i) = t * run (b : ℤ) x y i
  | 0 => hx
  | 1 => hy
  | i + 2 => by
    rw [← Nat.add_assoc, seq_rec, Nat.add_assoc,
      seq_shift b t x y hx hy (i + 1), seq_shift b t x y hx hy i, run]
    push_cast
    ring

private theorem run_map {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (b x y : R) :
    ∀ i, f (run b x y i) = run (f b) (f x) (f y) i
  | 0 => rfl
  | 1 => rfl
  | i + 2 => by
    simp only [run, map_add, map_mul, map_one, map_ofNat, map_natCast,
      run_map f b x y (i + 1), run_map f b x y i]

/-- Modulo seven, a block starting at an index divisible by seven has zero
outputs at offsets seven and eight, for any two starting values. -/
private theorem block (k : ℕ) (x y : ℤ) :
    (7 : ℤ) ∣ run ((7 * k : ℕ) : ℤ) x y 7 ∧
    (7 : ℤ) ∣ run ((7 * k : ℕ) : ℤ) x y 8 := by
  let cast := Int.castRingHom (ZMod 7)
  have base : cast (↑(7 * k : ℕ)) = 0 := by
    change ((↑(7 * k : ℕ) : ℤ) : ZMod 7) = 0
    simp [Nat.cast_mul, show (7 : ZMod 7) = 0 by decide]
  have outputs : ∀ u v : ZMod 7, run 0 u v 7 = 0 ∧ run 0 u v 8 = 0 := by decide
  refine And.imp (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp ?_
  change cast _ = 0 ∧ cast _ = 0
  simpa only [run_map, base] using outputs (cast x) (cast y)

private theorem block_ind (k : ℕ) :
    (7 : ℤ) ^ k ∣ seq (7 * k) ∧ (7 : ℤ) ^ k ∣ seq (7 * k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := ih
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := block k x y
    have step := seq_shift (7 * k) ((7 : ℤ) ^ k) x y hx hy
    rw [Nat.mul_succ, Nat.add_assoc, pow_succ]
    constructor
    · refine ⟨u, ?_⟩
      rw [step, hu, mul_assoc]
    · refine ⟨v, ?_⟩
      rw [step, hv, mul_assoc]

theorem result : type_of% @OMA.S_oeis_a244432.main := by
  intro k _ n hn
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := block_ind k
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hn
  refine ⟨run ((7 * k : ℕ) : ℤ) x y i, ?_⟩
  rw [a_seq, seq_shift _ _ _ _ hx hy]
  push_cast
  rfl

end PellEGF

theorem OMA.solution : type_of% @OMA.S_oeis_a244432.main := PellEGF.result
