import OMAStatements.S_mo_317060
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

open OMA.S_mo_317060

namespace OMA.P_mo_317060

private theorem square_ge_one {z : Int} (h : z ≠ 0) : 1 ≤ z * z := by
  have := mul_self_pos.mpr h
  omega

private theorem common_two (a b c d : Int) :
    (∀ x y : Int, 2 ∣ cubicIndex a b c d x y) ↔
      (2 ∣ a ∧ 2 ∣ d ∧ 2 ∣ (b + c)) := by
  constructor
  · intro h
    have ha : 2 ∣ a := by simpa [cubicIndex] using h 1 0
    have hd : 2 ∣ d := by simpa [cubicIndex] using h 0 1
    refine ⟨ha, hd, ?_⟩
    rw [show b + c = cubicIndex a b c d 1 1 - a - d by unfold cubicIndex; ring]
    exact dvd_sub (dvd_sub (h 1 1) ha) hd
  · rintro ⟨ha, hd, hbc⟩ x y
    have cast_zero (z : Int) : (z : ZMod 2) = 0 ↔ 2 ∣ z := by
      simpa using ZMod.intCast_zmod_eq_zero_iff_dvd z 2
    rw [← cast_zero a] at ha
    rw [← cast_zero d] at hd
    rw [← cast_zero (b + c), Int.cast_add] at hbc
    rw [← cast_zero (cubicIndex a b c d x y)]
    simp only [cubicIndex, Int.cast_add, Int.cast_mul, ha, hd, zero_mul, zero_add, add_zero]
    have binary : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases binary x with hx | hx <;> rcases binary y with hy | hy <;>
      simp [hx, hy, hbc]

private theorem even_square_ge_four {z : Int} (he : 2 ∣ z) (hn : z ≠ 0) :
    4 ≤ z * z := by
  obtain ⟨k, rfl⟩ := he
  have hk : k ≠ 0 := by intro hk; simp [hk] at hn
  nlinarith only [square_ge_one hk]

private theorem odd_coefficients (a b c d p : Int)
    (cancel : ∀ z : Int, p ∣ 2 * z → p ∣ z)
    (h : ∀ x y : Int, p ∣ cubicIndex a b c d x y) :
    p ∣ a ∧ p ∣ b ∧ p ∣ c ∧ p ∣ d := by
  have ha : p ∣ a := by simpa [cubicIndex] using h 1 0
  have hd : p ∣ d := by simpa [cubicIndex] using h 0 1
  have hp : p ∣ b + c := by
    rw [show b + c = cubicIndex a b c d 1 1 - a - d by unfold cubicIndex; ring]
    exact dvd_sub (dvd_sub (h 1 1) ha) hd
  have hm : p ∣ c - b := by
    rw [show c - b = cubicIndex a b c d 1 (-1) - a + d by unfold cubicIndex; ring]
    exact dvd_add (dvd_sub (h 1 (-1)) ha) hd
  refine ⟨ha, cancel b ?_, cancel c ?_, hd⟩
  · rw [show 2 * b = (b + c) - (c - b) by ring]
    exact dvd_sub hp hm
  · rw [show 2 * c = (b + c) + (c - b) by ring]
    exact dvd_add hp hm

private theorem prime_square_dvd {n m : Int} (hp : Nat.Prime n.natAbs)
    (h : m * m ∣ n) : m = 1 ∨ m = -1 :=
  Int.isUnit_iff.mp ((Int.prime_iff_natAbs_prime.mpr hp).squarefree m h)

end OMA.P_mo_317060

open OMA.P_mo_317060

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_317060.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t n
    refine ⟨?_, ?_, fun _ => square_ge_one, rfl⟩
    · unfold quadDisc quadTr quadMul det2
      ring
    · intro u y
      unfold quadElemDisc quadDisc quadTr quadMul det2
      ring
  · intro N
    induction N with
    | zero => intros; rfl
    | succ N ih =>
        intro ι h
        rw [sumFin, ih (fun k => ι k.castSucc) (fun k => h k.castSucc), h, Nat.cast_succ]
  · intro a b c d
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨u, x, y⟩ ⟨v, r, s⟩
      unfold cubicMul
      congr 1 <;> ring
    · rintro ⟨u, x, y⟩ ⟨v, r, s⟩ ⟨w, j, k⟩
      simp only [cubicMul]
      congr 1 <;> ring
    · rintro ⟨u, x, y⟩
      simp [cubicMul]
    · rintro ⟨u, x, y⟩ ⟨v, r, s⟩ ⟨w, j, k⟩
      simp only [cubicAdd, cubicMul]
      congr 1 <;> ring
    · unfold cubicDisc cubicTr cubicMul det3
      ring
    · intro u x y
      unfold cubicElemDisc cubicDisc cubicTr cubicMul det3 cubicIndex
      ring
  · intro a b c d
    refine ⟨common_two a b c d, ?_, odd_coefficients a b c d⟩
    intro ha hd hbc x y hn
    exact even_square_ge_four ((common_two a b c d).mpr ⟨ha, hd, hbc⟩ x y) hn
  · have h23 : cubicDisc 1 0 (-1) 1 = -23 := by decide
    have h503 : cubicDisc 2 1 (-1) 2 = -503 := by decide
    refine ⟨⟨h23, ?_, ?_⟩, ⟨h503, ?_, ?_⟩, ?_⟩
    · intro m h
      rw [h23] at h
      exact prime_square_dvd (by norm_num) h
    · refine ⟨fun _ _ => square_ge_one, 1, 0, ?_⟩
      decide
    · intro m h
      rw [h503] at h
      exact prime_square_dvd (by norm_num) h
    · refine ⟨?_, 1, 0, ?_⟩
      · intro x y hn
        exact even_square_ge_four
          ((common_two 2 1 (-1) 2).mpr (by decide) x y) hn
      · decide
    · intro N
      induction N with
      | zero => intros; simp [sumFin]
      | succ N ih =>
          intro ι hasCid2 h hcid
          let last : Fin (N + 1) := ⟨N, Nat.lt_succ_self N⟩
          have hprev := ih (fun k => ι k.castSucc) (fun k => hasCid2 k.castSucc)
            (fun k => h k.castSucc) (fun k => hcid k.castSucc)
          have hend : 1 + 3 * (if hasCid2 last = true then 1 else 0) ≤ ι last := by
            split
            · exact hcid last (by assumption)
            · simpa using h last
          simp only [sumFin, Nat.cast_succ]
          change _ + 3 * (_ + (if hasCid2 last = true then 1 else 0)) ≤ _ + ι last
          omega
