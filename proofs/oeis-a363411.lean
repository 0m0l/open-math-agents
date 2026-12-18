import OMAStatements.S_oeis_a363411
import Mathlib

/-!
Peter Bala's type-one prime question, https://oeis.org/A363411.
The first Lean proof (#48388) used a separate divisibility certificate for each
excluded prime. Here one full block gives a decision criterion for every odd
prime: negation permutes the factors modulo p and conjugates their product.
-/

namespace OMA.A363411
open OMA.S_oeis_a363411 Finset
open scoped QuadraticAlgebra

abbrev Q (R : Type) [CommRing R] := QuadraticAlgebra R (-3) 0
def factor (R : Type) [CommRing R] (k : ℕ) : Q R := ⟨1,k⟩
def block (R : Type) [CommRing R] (n : ℕ) := ∏ k ∈ range n, factor R k

theorem value (n : ℕ) : a n = ((block ℤ (n+1)).re : ℝ) := by
  let z : ℂ := (Real.sqrt 3 : ℂ) * Complex.I
  have hz : z*z = -3 := by
    dsimp [z]
    rw [mul_mul_mul_comm, Complex.I_mul_I]
    have h : (Real.sqrt 3 : ℂ) * Real.sqrt 3 = 3 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 3)
    rw [h]; norm_num
  let f : Q ℤ →ₐ[ℤ] ℂ := QuadraticAlgebra.lift ⟨z, by simpa using hz⟩
  have h : f (block ℤ (n+1)) = ∏ k ∈ range (n+1), (1 + (k : ℂ)*z) := by
    rw [block, map_prod]
    apply prod_congr rfl
    intro k _
    simp [f, QuadraticAlgebra.lift, factor]
  have hset : Icc 0 n = range (n+1) := by ext; simp
  unfold a
  rw [hset]
  rw [show (∏ k ∈ range (n+1), (1 + (k : ℂ) * Real.sqrt 3 * Complex.I)) = f (block ℤ (n+1)) by simpa [z, mul_assoc] using h.symm]
  simp [f, QuadraticAlgebra.lift, z]

theorem castBlock (p n : ℕ) :
    block (ZMod p) n = ⟨((block ℤ n).re : ZMod p), ((block ℤ n).im : ZMod p)⟩ := by
  induction n with
  | zero => ext <;> simp [block]
  | succ n ih =>
    simp only [block, prod_range_succ] at ih ⊢
    rw [ih]
    ext <;> simp [factor]

theorem type_iff (p : ℕ) : TypeOne p ↔ p.Prime ∧ ∀ n, (block (ZMod p) n).re ≠ 0 := by
  have aux (n : ℕ) : (block (ZMod p) (n+1)).re = 0 ↔ ∃ q : ℤ, a n = p * q := by
    rw [castBlock, value, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact exists_congr fun q => by norm_cast
  constructor
  · rintro ⟨hp,h⟩
    refine ⟨hp, ?_⟩
    intro n
    cases n with
    | zero => have : Fact p.Prime := ⟨hp⟩; simp [block]
    | succ n => exact fun he => h n ((aux n).mp he)
  · rintro ⟨hp,h⟩
    exact ⟨hp, fun n he => h (n+1) ((aux n).mpr he)⟩

theorem block_real {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    (block (ZMod p) p).im = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  let F := factor (ZMod p)
  have reflect : star (block (ZMod p) (p+1)) = block (ZMod p) (p+1) := by
    unfold block
    rw [star_prod, ← prod_range_reflect F (p+1)]
    apply prod_congr rfl
    intro k hk
    have hk' : k ≤ p := by simpa using mem_range.mp hk
    simp [F, factor, Nat.cast_sub hk']
  have hs := congrArg QuadraticAlgebra.im reflect
  rw [QuadraticAlgebra.im_star] at hs
  have he : -(block (ZMod p) p).im = (block (ZMod p) p).im := by
    simpa [block, prod_range_succ, factor] using hs
  have hz : (2:ZMod p) ≠ 0 := by
    have hlt : 2 < p := by have := hp.two_le; omega
    exact mt (ZMod.natCast_eq_zero_iff 2 p).mp (Nat.not_dvd_of_pos_of_lt (by decide) hlt)
  exact (mul_eq_zero.mp (show (2:ZMod p) * (block (ZMod p) p).im = 0 by linear_combination -he)).resolve_left hz

/-- A complete finite test, valid without a bound on the prime. -/
theorem finite_test (p : ℕ) : TypeOne p ↔
    p.Prime ∧ p ≠ 2 ∧ ∀ n ≤ p, (block (ZMod p) n).re ≠ 0 := by
  rw [type_iff]
  constructor
  · rintro ⟨hp,h⟩
    exact ⟨hp, fun he => by subst p; exact h 4 (by decide), fun n _ => h n⟩
  · rintro ⟨hp,h2,h⟩
    have : Fact p.Prime := ⟨hp⟩
    refine ⟨hp, fun n => ?_⟩
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n ≤ p
      · exact h n hn
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (by omega : p ≤ n)
      have shift : block (ZMod p) (p+m) = block (ZMod p) p * block (ZMod p) m := by
        simp [block, prod_range_add, factor]
      rw [shift, QuadraticAlgebra.re_mul, block_real hp h2]
      simpa using mul_ne_zero (h p le_rfl) (ih m (by have := hp.pos; omega))

end OMA.A363411

open OMA.A363411 OMA.S_oeis_a363411 in
theorem OMA.solution : type_of% @OMA.S_oeis_a363411.main := by
  ext p
  change TypeOne p ∧ p ≤ 101 ↔ _
  rw [finite_test]
  have table : ∀ p < 102, (Nat.Prime p ∧ p ≠ 2 ∧ ∀ n ≤ p, (block (ZMod p) n).re ≠ 0) ↔
      p ∈ ({3,11,17,23,29,41,47,53,59,83,89,101} : Finset ℕ) := by decide +kernel
  by_cases hp : p < 102
  · simpa [show p ≤ 101 by omega] using table p hp
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
