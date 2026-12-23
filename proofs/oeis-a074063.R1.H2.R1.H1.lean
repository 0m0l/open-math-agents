import OMAReductions.R_oeis_a074063_R1_H2_R1
import Mathlib

/-!
Step oeis-a074063.R1.H2.R1.H1: an explicit arrangement of `1, …, 200`.

`vals` lists the arrangement (found by a depth-first search that tries the value with the fewest
remaining neighbours first). `σ` reads it off as a permutation of `Fin 200`, with inverse given by
`List.idxOf`; the kernel checks both inverse laws position by position. Each adjacent sum `a + b` and
sum of squares `a² + b²` is below `283²`, so it is prime when no `m` with `2 ≤ m ≤ 282`, `m < n`,
divides it (a composite `n` has `minFac n ^ 2 ≤ n`); the kernel runs these trial divisions as a
single `Bool` computation.
-/

namespace OMA.A074063R1H2R1H1

/-- The arrangement: position `i` holds `vals[i]`. -/
def vals : List ℕ := [191, 116, 11, 96, 101, 156, 181, 166, 61, 106, 31, 76, 91, 66, 131, 126, 151, 186, 41, 90, 49, 34, 139, 154, 199, 24, 149, 144, 89, 194, 179, 84, 19, 174, 109, 114, 79, 4, 99, 94, 69, 164, 189, 44, 119, 104, 159, 134, 39, 74, 29, 120, 187, 180, 167, 72, 157, 150, 47, 62, 137, 42, 97, 102, 7, 192, 77, 162, 107, 92, 17, 122, 147, 190, 169, 184, 129, 140, 59, 54, 125, 132, 145, 112, 67, 82, 115, 178, 73, 138, 173, 108, 83, 200, 197, 60, 71, 36, 1, 6, 55, 124, 25, 22, 117, 32, 5, 26, 81, 46, 21, 160, 121, 70, 37, 30, 193, 18, 163, 118, 175, 142, 127, 12, 185, 14, 9, 64, 165, 152, 195, 16, 111, 86, 95, 56, 171, 136, 75, 196, 85, 88, 153, 110, 183, 98, 93, 148, 43, 10, 103, 78, 133, 130, 141, 40, 33, 28, 15, 158, 53, 198, 13, 48, 65, 176, 161, 146, 35, 8, 23, 168, 113, 68, 123, 128, 105, 58, 135, 172, 177, 20, 143, 80, 51, 100, 27, 170, 3, 188, 63, 50, 57, 52, 87, 182, 155, 38, 45, 2]

/-- Position `i` holds the value `σ i + 1`. -/
def f (i : Fin 200) : Fin 200 := ⟨(vals.getD i.val 1 - 1) % 200, Nat.mod_lt _ (by norm_num)⟩

/-- The position of the value `j + 1`. -/
def g (j : Fin 200) : Fin 200 := ⟨(vals.idxOf (j.val + 1)) % 200, Nat.mod_lt _ (by norm_num)⟩

theorem hA : ∀ k < 200, 1 ≤ vals.getD k 1 ∧ vals.getD k 1 ≤ 200 ∧
    vals.idxOf (vals.getD k 1) = k := by
  decide +kernel

theorem hB : ∀ v < 200, vals.idxOf (v + 1) < 200 ∧ vals.getD (vals.idxOf (v + 1)) 1 = v + 1 := by
  decide +kernel

theorem g_f (i : Fin 200) : g (f i) = i := by
  obtain ⟨h1, h2, h3⟩ := hA i.val i.isLt
  apply Fin.ext
  show (vals.idxOf ((vals.getD i.val 1 - 1) % 200 + 1)) % 200 = i.val
  rw [Nat.mod_eq_of_lt (by omega : vals.getD i.val 1 - 1 < 200), Nat.sub_add_cancel h1, h3,
    Nat.mod_eq_of_lt i.isLt]

theorem f_g (j : Fin 200) : f (g j) = j := by
  obtain ⟨h1, h2⟩ := hB j.val j.isLt
  apply Fin.ext
  show (vals.getD ((vals.idxOf (j.val + 1)) % 200) 1 - 1) % 200 = j.val
  rw [Nat.mod_eq_of_lt h1, h2, Nat.add_sub_cancel, Nat.mod_eq_of_lt j.isLt]

/-- The arrangement as a permutation. -/
def σ : Fin 200 ≃ Fin 200 where
  toFun := f
  invFun := g
  left_inv := g_f
  right_inv := f_g

theorem σ_val (i : Fin 200) : ((σ i : Fin 200) : ℕ) + 1 = vals.getD i.val 1 := by
  obtain ⟨h1, h2, _⟩ := hA i.val i.isLt
  show (vals.getD i.val 1 - 1) % 200 + 1 = vals.getD i.val 1
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- Trial division by `2, …, 282`, for numbers below `283²`. -/
def checkB (n : ℕ) : Bool :=
  2 ≤ n && n < 283 * 283 && (List.range' 2 281).all (fun m => !(decide (m < n)) || n % m != 0)

theorem prime_of_checkB (n : ℕ) (h : checkB n = true) : n.Prime := by
  simp only [checkB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨h2, hlt⟩, hc⟩ := h
  by_contra hnp
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  have hmin2 : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
  have hm283 : n.minFac < 283 := by nlinarith
  have hmn : n.minFac < n := by nlinarith
  have hx := hc n.minFac (List.mem_range'_1.mpr ⟨hmin2, by omega⟩)
  have h0 : n % n.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)
  simp [h0, hmn] at hx

/-- All 199 adjacent sums and sums of squares pass the trial division. -/
def allOk : Bool :=
  (List.range 199).all (fun k => checkB (vals.getD k 1 + vals.getD (k + 1) 1) &&
    checkB (vals.getD k 1 ^ 2 + vals.getD (k + 1) 1 ^ 2))

theorem allOk_eq : allOk = true := by decide +kernel

end OMA.A074063R1H2R1H1

open OMA.A074063R1H2R1H1 in
theorem OMA.solution : OMA.R_oeis_a074063_R1_H2_R1.H1 := by
  refine ⟨σ, ?_⟩
  show ∀ i j : Fin 200, (j : ℕ) = (i : ℕ) + 1 →
    (((σ i : Fin 200) : ℕ) + 1 + (((σ j : Fin 200) : ℕ) + 1)).Prime ∧
      ((((σ i : Fin 200) : ℕ) + 1) ^ 2 + (((σ j : Fin 200) : ℕ) + 1) ^ 2).Prime
  intro i j hij
  rw [σ_val i, σ_val j, hij]
  have hi : i.val < 199 := by
    have := j.isLt
    omega
  have hk := List.all_eq_true.mp allOk_eq i.val (List.mem_range.mpr hi)
  rw [Bool.and_eq_true] at hk
  exact ⟨prime_of_checkB _ hk.1, prime_of_checkB _ hk.2⟩
