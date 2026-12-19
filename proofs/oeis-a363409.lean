import OMAStatements.S_oeis_a363409
import Mathlib

/-!
Peter Bala, OEIS A363409. First Lean proof in #48379, shortened in #68468.
The reflection used for A363411 gives a scaling law modulo every positive
integer here. Reflection negates the second coordinate, so twice that
coordinate vanishes, exactly the coefficient needed for the real part.
https://oeis.org/A363409
-/

namespace OMA.A363409
open OMA.S_oeis_a363409 Finset
open scoped QuadraticAlgebra

abbrev Q (R : Type) [CommRing R] := QuadraticAlgebra R (-2) 0
def factor (R : Type) [CommRing R] (k : ℕ) : Q R := ⟨1,k⟩
def block (R : Type) [CommRing R] (n : ℕ) := ∏ k ∈ range n, factor R k

theorem value (n : ℕ) : a n = ((block ℤ (n+1)).re : ℝ) := by
  let z := (Real.sqrt 2 : ℂ) * Complex.I
  have hz : z*z = -2 := by
    dsimp [z]
    rw [mul_mul_mul_comm, Complex.I_mul_I, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  let f : Q ℤ →ₐ[ℤ] ℂ := QuadraticAlgebra.lift ⟨z, by simpa using hz⟩
  let F (k : ℕ) := 1 + (k : ℂ) * Real.sqrt 2 * Complex.I
  have h : f (block ℤ (n+1)) = ∏ k ∈ range (n+1), F k := by
    rw [block, map_prod]
    exact prod_congr rfl fun k _ => by simp [f, QuadraticAlgebra.lift, factor, F, z, mul_assoc]
  have hs : range (n+1) = insert 0 (Icc 1 n) := by ext; simp; omega
  rw [hs, prod_insert (by simp)] at h
  unfold a
  simpa [F, f, QuadraticAlgebra.lift, z] using congrArg Complex.re h.symm

theorem castBlock (p n : ℕ) :
    block (ZMod p) n = ⟨((block ℤ n).re : ZMod p), ((block ℤ n).im : ZMod p)⟩ := by
  induction n with
  | zero => ext <;> simp [block]
  | succ n ih =>
    simp only [block, prod_range_succ] at ih ⊢
    rw [ih]
    ext <;> simp [factor]

theorem shift (p n : ℕ) :
    (block (ZMod p) (p+n)).re = (block (ZMod p) p).re * (block (ZMod p) n).re := by
  let F := factor (ZMod p)
  have reflect : star (block (ZMod p) (p+1)) = block (ZMod p) (p+1) := by
    unfold block
    rw [star_prod, ← prod_range_reflect F (p+1)]
    apply prod_congr rfl
    intro k hk
    have hk' : k ≤ p := by simpa using mem_range.mp hk
    simp [F, factor, Nat.cast_sub hk']
  have him := congrArg QuadraticAlgebra.im reflect
  rw [QuadraticAlgebra.im_star] at him
  have hh : -(block (ZMod p) p).im = (block (ZMod p) p).im := by
    simpa [block, prod_range_succ, factor] using him
  have eqn : block (ZMod p) (p+n) = block (ZMod p) p * block (ZMod p) n := by
    simp [block, prod_range_add, factor]
  rw [eqn, QuadraticAlgebra.re_mul]
  linear_combination (block (ZMod p) n).im * hh

theorem blocks (p k r : ℕ) :
    (block (ZMod p) (k*p+r)).re = (block (ZMod p) p).re ^ k * (block (ZMod p) r).re := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul, Nat.add_right_comm (k*p) p r, Nat.add_comm _ p,
      shift, ih, pow_succ]; ring

theorem finite_test (p : ℕ) : TypeOne p ↔
    p.Prime ∧ ∀ n ≤ p, (block (ZMod p) n).re ≠ 0 := by
  have aux (n : ℕ) : (block (ZMod p) (n+1)).re = 0 ↔ ∃ q : ℤ, a n = p * q := by
    rw [castBlock, value, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact exists_congr fun q => by norm_cast
  refine and_congr_right fun hp => ?_
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · intro h n _
    cases n with
    | zero => simp [block]
    | succ n => exact mt (aux n).mp (h n)
  · intro h n
    apply mt (aux n).mpr
    let m := n+1
    have e : m / p * p + m % p = m := Nat.div_add_mod' _ _
    change (block (ZMod p) m).re ≠ 0
    rw [← e, blocks]
    exact mul_ne_zero (pow_ne_zero _ (h p le_rfl)) (h _ (Nat.mod_lt _ hp.pos).le)

end OMA.A363409

open OMA.A363409 OMA.S_oeis_a363409 in
theorem OMA.solution : type_of% @OMA.S_oeis_a363409.main := by
  ext p
  change TypeOne p ∧ p ≤ 101 ↔ _
  rw [finite_test]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  by_cases h : p ≤ 101
  · simp only [h, and_true]
    revert p
    decide +kernel
  · omega
