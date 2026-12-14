import OMAReductions.R_oeis_a393710_R1_H1_R1
import Mathlib

/-! Step oeis-a393710.R1.H1.R1.H3: hypothesis H3 of reduction oeis-a393710.R1.H1.R1
Credit: @nunukim
The character is `a ↦ J(n | a)` on the units of `ZMod (4 n)` (well defined because the Jacobi
symbol `J(n | b)` of an odd `b` only depends on `b mod 4 n`), and `0` on non-units.
If it takes the value `1` at a prime `p`, then the Legendre symbol of `n` at `p` is `1`. -/

namespace OMA.A393710H3

open scoped NumberTheorySymbols

/-- A unit of `ZMod (4 n)` has an odd representative. -/
lemma unit_odd {n : ℕ} (hn : 2 ≤ n) {a : ZMod (4 * n)} (ha : IsUnit a) : Odd a.val := by
  haveI : NeZero (4 * n) := ⟨by omega⟩
  have h : IsUnit ((a.val : ℕ) : ZMod (4 * n)) := by rwa [ZMod.natCast_zmod_val]
  rw [ZMod.isUnit_iff_coprime] at h
  rw [← Nat.not_even_iff_odd]
  rintro ⟨k, hk⟩
  have h2 : 2 ∣ Nat.gcd a.val (4 * n) := Nat.dvd_gcd ⟨k, by omega⟩ ⟨2 * n, by ring⟩
  rw [h] at h2
  omega

/-- The value function. -/
noncomputable def val (n : ℕ) (a : ZMod (4 * n)) : ℤ :=
  open Classical in if IsUnit a then J((n : ℤ) | a.val) else 0

lemma val_mul {n : ℕ} (hn : 2 ≤ n) (a b : ZMod (4 * n)) :
    val n (a * b) = val n a * val n b := by
  haveI : NeZero (4 * n) := ⟨by omega⟩
  unfold val
  by_cases ha : IsUnit a
  · by_cases hb : IsUnit b
    · have hoa := unit_odd hn ha
      have hob := unit_odd hn hb
      haveI : NeZero a.val := ⟨fun h => by rw [h] at hoa; exact Nat.not_odd_zero hoa⟩
      haveI : NeZero b.val := ⟨fun h => by rw [h] at hob; exact Nat.not_odd_zero hob⟩
      rw [if_pos ha, if_pos hb, if_pos (ha.mul hb), ZMod.val_mul, ← jacobiSym.mul_right,
        jacobiSym.mod_right (n : ℤ) (hoa.mul hob), Int.natAbs_natCast]
    · have : ¬ IsUnit (a * b) := fun h => hb (isUnit_of_mul_isUnit_right h)
      rw [if_neg hb, if_neg this, mul_zero]
  · have : ¬ IsUnit (a * b) := fun h => ha (isUnit_of_mul_isUnit_left h)
    rw [if_neg ha, if_neg this, zero_mul]

lemma val_one {n : ℕ} (hn : 2 ≤ n) : val n 1 = 1 := by
  haveI : Fact (1 < 4 * n) := ⟨by omega⟩
  unfold val
  rw [if_pos isUnit_one, ZMod.val_one, jacobiSym.one_right]

/-- The character. -/
noncomputable def chi (n : ℕ) (hn : 2 ≤ n) : DirichletCharacter ℂ (4 * n) where
  toFun a := (val n a : ℂ)
  map_one' := by rw [val_one hn]; simp
  map_mul' a b := by rw [val_mul hn]; push_cast; ring
  map_nonunit' a ha := by simp [val, ha]

theorem main : OMA.R_oeis_a393710_R1_H1_R1.H3 := by
  intro n hn _
  haveI : NeZero (4 * n) := ⟨by omega⟩
  refine ⟨chi n hn, ?_, ?_⟩
  · intro a
    change ((val n a : ℤ) : ℂ) = 0 ∨ ((val n a : ℤ) : ℂ) = 1 ∨ ((val n a : ℤ) : ℂ) = -1
    unfold val
    split_ifs
    · rcases jacobiSym.trichotomy (n : ℤ) a.val with h | h | h <;> rw [h] <;> simp
    · simp
  · intro p hp h1
    haveI : Fact p.Prime := ⟨hp⟩
    change ((val n (p : ZMod (4 * n)) : ℤ) : ℂ) = 1 at h1
    have h1' : val n (p : ZMod (4 * n)) = 1 := by exact_mod_cast h1
    unfold val at h1'
    by_cases hu : IsUnit ((p : ℕ) : ZMod (4 * n))
    · rw [if_pos hu, ZMod.val_natCast] at h1'
      have hcop := (ZMod.isUnit_iff_coprime p (4 * n)).mp hu
      have hodd : Odd p := by
        rw [← Nat.not_even_iff_odd]
        rintro ⟨k, hk⟩
        have h2 : 2 ∣ Nat.gcd p (4 * n) := Nat.dvd_gcd ⟨k, by omega⟩ ⟨2 * n, by ring⟩
        rw [hcop] at h2
        omega
      have hpn : ¬ p ∣ n := by
        intro hd
        have h2 : p ∣ Nat.gcd p (4 * n) := Nat.dvd_gcd dvd_rfl (hd.mul_left 4)
        rw [hcop] at h2
        exact hp.one_lt.ne' (Nat.dvd_one.mp h2)
      have hJ : J((n : ℤ) | p) = 1 := by
        rw [jacobiSym.mod_right (n : ℤ) hodd, Int.natAbs_natCast]; exact h1'
      rw [← jacobiSym.legendreSym.to_jacobiSym] at hJ
      have hn0 : ((n : ℤ) : ZMod p) ≠ 0 := by
        rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]; exact hpn
      obtain ⟨y, hy⟩ := (legendreSym.eq_one_iff p hn0).mp hJ
      rw [Int.cast_natCast] at hy hn0
      have hy0 : y ≠ 0 := by rintro rfl; exact hn0 (by simpa using hy)
      refine ⟨y.val, Finset.mem_Ico.mpr ⟨?_, ZMod.val_lt y⟩, ?_⟩
      · exact Nat.one_le_iff_ne_zero.mpr (fun h => hy0 ((ZMod.val_eq_zero y).mp h))
      · rw [← ZMod.natCast_eq_natCast_iff]
        push_cast
        rw [ZMod.natCast_zmod_val, hy, sq]
    · rw [if_neg hu] at h1'
      exact absurd h1' (by norm_num)

end OMA.A393710H3

theorem OMA.solution : OMA.R_oeis_a393710_R1_H1_R1.H3 := OMA.A393710H3.main
