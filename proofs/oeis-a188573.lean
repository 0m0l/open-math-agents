import OMAStatements.S_oeis_a188573

/- Kimberling's divisibility question for A188573. The first proof (#27446) and the
shortening #117236 use the original coefficient transition. Four steps factor as
eight times an integral unit, giving a return to a scalar for every positive modulus. -/

namespace OMA.A188573
open OMA.S_oeis_a188573 Matrix

private abbrev Mat (R : Type*) := Matrix (Fin 4) (Fin 4) R
private def T : Mat ℤ := !![1,2,3,0; 1,1,0,3; 1,0,1,2; 0,1,1,1]
private def U : (Mat ℤ)ˣ where
  val := !![10,12,15,24; 6,10,12,15; 5,8,10,12; 4,5,6,10]
  inv := !![10,12,-15,-24; 6,10,-12,-15; -5,-8,10,12; -4,-5,6,10]
  val_inv := by decide
  inv_val := by decide

private lemma fourth : T ^ 4 = (8 : Mat ℤ) * U := by decide

private def column (x : ℤ × ℤ × ℤ × ℤ) : Fin 4 → ℤ :=
  ![x.1, x.2.1, x.2.2.1, x.2.2.2]

private lemma coefficients (n : ℕ) : column (coeffs n) = (T ^ n).col 0 := by
  induction n with
  | zero => funext i; fin_cases i <;> rfl
  | succ n ih =>
    rw [pow_succ', coeffs, Function.iterate_succ_apply', ← coeffs]
    funext i
    simp only [Matrix.col_apply, Matrix.mul_apply, Fin.sum_univ_four]
    change _ = _ * (T ^ n).col 0 0 + _ * (T ^ n).col 0 1 +
      _ * (T ^ n).col 0 2 + _ * (T ^ n).col 0 3
    rw [← ih]
    fin_cases i <;> simp [T, column, step]

theorem all_moduli (m : ℕ) [NeZero m] :
    {n : ℕ | (m : ℤ) ∣ a n}.Infinite ∧
      ∃ N t : ℕ, 0 < t ∧ ∀ n, N ≤ n → ((m : ℤ) ∣ a (n+t) ↔ (m : ℤ) ∣ a n) := by
  let f : Mat ℤ →+* Mat (ZMod m) := (Int.castRingHom (ZMod m)).mapMatrix
  let B := f T
  let V := Units.map f.toMonoidHom U
  have test (n : ℕ) : (m : ℤ) ∣ a n ↔ (B ^ n) 3 0 = 0 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← map_pow]
    exact congrArg (fun z : ℤ => (z : ZMod m) = 0) (congrFun (coefficients n) 3) |>.to_iff
  have block : B ^ 4 = 8 * (V : Mat (ZMod m)) := by
    simpa [B, V, map_ofNat] using congrArg f fourth
  constructor
  · -- At every multiple of four times the unit order, the entire matrix is scalar.
    apply Set.infinite_of_not_bddAbove
    rintro ⟨b, hb⟩
    let k := orderOf V * (b+1)
    have cycle : V ^ k = 1 := by simp [k, pow_mul, pow_orderOf_eq_one]
    have hz : (m : ℤ) ∣ a (4*k) := by
      rw [test, pow_mul, block, (Nat.cast_commute 8 _).mul_pow, ← Units.val_pow_eq_pow_val, cycle]
      rw [Units.val_one, mul_one, show (8 : Mat (ZMod m)) ^ k = ((8^k : ℕ) : Mat (ZMod m)) from (Nat.cast_pow ..).symm]
      simp [Matrix.natCast_apply]
    have bound := hb hz
    have := Nat.le_mul_of_pos_left (b+1) (orderOf_pos V)
    change 4*k ≤ b at bound
    dsimp [k] at bound
    omega
  · -- A repeated power gives a common eventual period for all four coefficients.
    obtain ⟨i,j,hij,h⟩ := Set.finite_univ.exists_lt_map_eq_of_forall_mem
        (f := fun n : ℕ => B ^ n) (fun _ => Set.mem_univ _)
    refine ⟨i,j-i,by omega,fun n hn => ?_⟩
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [test, test, show i+r+(j-i) = j+r by omega, pow_add, ← h, ← pow_add]

end OMA.A188573

theorem OMA.solution : type_of% @OMA.S_oeis_a188573.main :=
  fun p hp => haveI : NeZero p := ⟨hp.ne_zero⟩; OMA.A188573.all_moduli p
