import OMAStatements.S_oeis_a363413
import Mathlib

/-!
Peter Bala, OEIS A363413. First Lean proof in PR #48517.
The real-part test is reduced to one block for every prime by conjugating
the complete product. At a split prime, a square root of -1 supplies a
factor of zero norm, so the complete product vanishes. This adapts the reflection argument for A363411.
https://oeis.org/A363413
-/

namespace OMA.A363413
open OMA.S_oeis_a363413 Finset
open scoped QuadraticAlgebra

abbrev Q (R : Type) [CommRing R] := QuadraticAlgebra R (-1) 0
def factor (R : Type) [CommRing R] (k : ℕ) : Q R := ⟨1,2*k⟩
def block (R : Type) [CommRing R] (n : ℕ) := ∏ k ∈ range n, factor R k

theorem value (n : ℕ) : a n = ((block ℤ (n+1)).re : ℝ) := by
  let f : Q ℤ →ₐ[ℤ] ℂ := QuadraticAlgebra.lift ⟨Complex.I, by simp⟩
  have h : f (block ℤ (n+1)) = ∏ k ∈ range (n+1), (1 + (k : ℂ)*(2*Complex.I)) := by
    rw [block, map_prod]
    apply prod_congr rfl
    intro k _
    simp [f, QuadraticAlgebra.lift, factor]
    ring
  have hset : Icc 0 n = range (n+1) := by ext; simp
  unfold a
  rw [hset, ← h]
  simp [f, QuadraticAlgebra.lift]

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
  refine and_congr_right fun hp => ⟨fun h n => ?_, fun h n => mt (aux n).mpr (h (n+1))⟩
  cases n with
  | zero => have : Fact p.Prime := ⟨hp⟩; simp [block]
  | succ n => exact mt (aux n).mp (h n)

theorem block_real {p : ℕ} (hp : p.Prime) :
    (block (ZMod p) p).im = 0 := by
  by_cases h2 : p = 2
  · subst p; decide
  have : Fact p.Prime := ⟨hp⟩
  let F := factor (ZMod p)
  have reflect : star (block (ZMod p) (p+1)) = block (ZMod p) (p+1) := by
    unfold block
    rw [star_prod, ← prod_range_reflect F (p+1)]
    apply prod_congr rfl
    intro k hk
    have hk' : k ≤ p := by simpa using mem_range.mp hk
    simp [F, factor, Nat.cast_sub hk']
  apply (Ring.eq_self_iff_eq_zero_of_char_ne_two (R := ZMod p) (by rwa [ZMod.ringChar_zmod_n])).mp
  have him := congrArg QuadraticAlgebra.im reflect
  rw [QuadraticAlgebra.im_star] at him
  simpa [block, prod_range_succ, factor] using him

/-- Every prime congruent to one modulo four annihilates a complete block. -/
theorem split_zero {p : ℕ} (hp : p.Prime) (hs : p % 4 = 1) :
    (block (ZMod p) p).re = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨r,hr⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by omega)
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; omega)
  let k := (r / 2).val
  have hk : 2 * (k : ZMod p) = r := by simp [k]; field_simp
  have hz : (block (ZMod p) p).norm = 0 := by
    rw [block, map_prod]
    apply prod_eq_zero (mem_range.mpr (ZMod.val_lt (r / 2)))
    change 1*1 + 0*1*(2*(k : ZMod p)) - (-1)*(2*(k : ZMod p))*(2*(k : ZMod p)) = 0
    rw [hk]
    linear_combination -hr
  simpa [QuadraticAlgebra.norm_def, block_real hp] using hz

/-- A complete finite test, valid without a bound on the prime. -/
theorem finite_test (p : ℕ) : TypeOne p ↔
    p.Prime ∧ p % 4 ≠ 1 ∧ ∀ n ≤ p, (block (ZMod p) n).re ≠ 0 := by
  rw [type_iff]
  constructor
  · rintro ⟨hp,h⟩
    exact ⟨hp, fun hs => h p (split_zero hp hs), fun n _ => h n⟩
  · rintro ⟨hp,_,h⟩
    have : Fact p.Prime := ⟨hp⟩
    refine ⟨hp, fun n => ?_⟩
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n ≤ p
      · exact h n hn
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (by omega : p ≤ n)
      have shift : block (ZMod p) (p+m) = block (ZMod p) p * block (ZMod p) m := by
        simp [block, prod_range_add, factor]
      rw [shift, QuadraticAlgebra.re_mul, block_real hp]
      simpa using mul_ne_zero (h p le_rfl) (ih m (by have := hp.pos; omega))

end OMA.A363413

open OMA.A363413 OMA.S_oeis_a363413 in
theorem OMA.solution : type_of% @OMA.S_oeis_a363413.main := by
  ext p
  change TypeOne p ∧ p ≤ 79 ↔ _
  rw [finite_test]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  by_cases h : p ≤ 79
  · simp only [h, and_true]
    revert p
    decide +kernel
  · omega
