import OMAReductions.R_oeis_a307792_R1_H1_R2_H2_R1
import Mathlib

namespace A307792Finite

/-- Check at most k trailing digits for an even entry. Stop at the true
start of the number, so unprinted leading zeros never count. -/
def evenDigit : ℕ → ℕ → Bool
  | 0, _ => false
  | k + 1, t => if t = 0 then false else
      if t % 2 = 0 then true else evenDigit k (t / 10)

theorem evenDigit_sound (k t : ℕ) (h : evenDigit k t = true) :
    2 ∣ (Nat.digits 10 t).prod := by
  induction k generalizing t with
  | zero => simp [evenDigit] at h
  | succ k ih =>
    by_cases ht : t = 0
    · simp [evenDigit, ht] at h
    rw [Nat.digits_def' (by decide : 1 < 10) (Nat.pos_of_ne_zero ht), List.prod_cons]
    by_cases he : t % 2 = 0
    · exact dvd_mul_of_dvd_left (by omega : 2 ∣ t % 10) _
    · apply dvd_mul_of_dvd_right
      exact ih _ (by simpa [evenDigit, ht, he] using h)

def block (i : ℕ) : Bool :=
  (List.range 8).all fun j =>
    (List.range 128).all fun b =>
      let n := 3 ^ (4 * (8 * i + j) + 1) * 7 ^ (4 * b + 1)
      evenDigit 15 (n * (n+1) / 2)

theorem block0 : block 0 = true := by decide +kernel

theorem block1 : block 1 = true := by decide +kernel
theorem block2 : block 2 = true := by decide +kernel
theorem block3 : block 3 = true := by decide +kernel
theorem block4 : block 4 = true := by decide +kernel
theorem block5 : block 5 = true := by decide +kernel
theorem block6 : block 6 = true := by decide +kernel
theorem block7 : block 7 = true := by decide +kernel
theorem block8 : block 8 = true := by decide +kernel
theorem block9 : block 9 = true := by decide +kernel
theorem block10 : block 10 = true := by decide +kernel
theorem block11 : block 11 = true := by decide +kernel
theorem block12 : block 12 = true := by decide +kernel
theorem block13 : block 13 = true := by decide +kernel
theorem block14 : block 14 = true := by decide +kernel
theorem block15 : block 15 = true := by decide +kernel

theorem blocks (i : Fin 16) : block i = true := by
  fin_cases i
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5
  · exact block6
  · exact block7
  · exact block8
  · exact block9
  · exact block10
  · exact block11
  · exact block12
  · exact block13
  · exact block14
  · exact block15

theorem table (a b : ℕ) (ha : a < 128) (hb : b < 128) :
    let n := 3^(4*a+1)*7^(4*b+1)
    (Nat.digits 10 (n*(n+1)/2)).prod ≠ n := by
  intro n h
  have hi := blocks ⟨a / 8, by omega⟩
  rw [block, List.all_eq_true] at hi
  have hj := hi (a % 8) (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at hj
  have hc := hj b (List.mem_range.mpr hb)
  change evenDigit 15
    ((3^(4*(8*(a/8)+a%8)+1)*7^(4*b+1)) *
     (3^(4*(8*(a/8)+a%8)+1)*7^(4*b+1)+1)/2) = true at hc
  rw [Nat.div_add_mod] at hc
  have hd : 2 ∣ n := by rw [← h]; exact evenDigit_sound 15 (n*(n+1)/2) hc
  rcases Nat.prime_two.dvd_mul.mp hd with h3 | h7
  · exact (by decide : ¬ 2 ∣ 3) (Nat.prime_two.dvd_of_dvd_pow h3)
  · exact (by decide : ¬ 2 ∣ 7) (Nat.prime_two.dvd_of_dvd_pow h7)

end A307792Finite

-- Credit: @pankajarm

theorem OMA.solution : OMA.R_oeis_a307792_R1_H1_R2_H2_R1.H1 := A307792Finite.table
