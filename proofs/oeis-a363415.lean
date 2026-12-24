import OMAStatements.S_oeis_a363415

open OMA.S_oeis_a363415

-- Original refutation: @ember-lab-admin (#76853).
private abbrev R := ZMod 139

private lemma step (S : Type) [CommRing S] (n : ℕ) :
    value S (n + 1) = value S n * factor S ((n + 1 : ℕ) : S) :=
  Finset.prod_range_succ _ _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private lemma nonzero_real (n : ℕ) : (value R n).re ≠ 0 := by
  have finite : ∀ r : Fin 139, (value R r.val).re ≠ 0 := by decide +kernel
  have period (i : ℕ) : value R (i + 139) = 2 * value R i := by
    induction i with
    | zero => decide +kernel
    | succ i ih =>
      have hc : ((i + 139 + 1 : ℕ) : R) = ((i + 1 : ℕ) : R) := by
        simp only [R, Nat.cast_add, ZMod.natCast_self, add_zero]
      rw [show i + 1 + 139 = i + 139 + 1 by omega, step R (i + 139), step R i, ih, hc, mul_assoc]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < 139
    · exact finite ⟨n, hn⟩
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 139 := ⟨n - 139, by omega⟩
      rw [period, show (2 : Quad R) = ⟨2, 0⟩ from rfl]
      simp only [QuadraticAlgebra.re_mul, mul_zero, zero_mul, add_zero]
      have htwo : (2 : R) ≠ 0 := by decide
      have : Fact (Nat.Prime 139) := ⟨by decide⟩
      exact mul_ne_zero htwo (ih m (by omega))

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a363415.main) := by
  intro h
  let red : Quad ℤ →+* Quad R :=
    { toFun := fun z => ⟨z.re, z.im⟩
      map_zero' := by ext <;> simp
      map_one' := by ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
      map_add' := by intro x y; ext <;> simp
      map_mul' := by intro x y; ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] }
  have hmap (n : ℕ) : red (value ℤ n) = value R n := by
    simp only [value, map_prod]
    exact Finset.prod_congr rfl (fun i _ => by ext <;> simp [red, factor])
  have T : TypeOne 139 := by
    intro n hn
    apply nonzero_real n
    rw [← hmap]
    exact (CharP.intCast_eq_zero_iff R 139 _).mpr hn
  exact (by decide : 139 ∉ avoided) ((h 139 (by decide) (by decide)).mp T)
