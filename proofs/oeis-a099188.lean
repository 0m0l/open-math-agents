import OMAStatements.S_oeis_a099188
import Mathlib

/-!
David W. Wilson's shortest lattice path conjecture, https://oeis.org/A099188.
Statement #31095, first proof #40503, intermediate shortening #175047.

We retain the Euclidean and parity bounds and the integral transformation
of Pythagorean edges. Allow signed diagonal endpoints in the descent.
For 0 ≤ n ≤ m, three axis edges reach (n,n) in length 2m. Above that
range the inverse transformation takes (n,m) to (3n-4m,3m-2n),
preserving the quadratic inequality and strictly decreasing m.
-/

namespace OMA.P_oeis_a099188

open OMA.S_oeis_a099188

private lemma lower_data {x y t : ℤ} (p : Path x y t) :
    (x : ℝ) + y ≤ Real.sqrt 2 * t ∧ (t - x - y) % 2 = 0 := by
  induction p with
  | zero => simp
  | edge x y t ht he =>
    refine ⟨?_, ?_⟩
    · have ht' : (0 : ℝ) ≤ t := by exact_mod_cast ht
      have he' : (x : ℝ) ^ 2 + (y : ℝ) ^ 2 = (t : ℝ) ^ 2 := by exact_mod_cast he
      have hr : (Real.sqrt 2 * t) ^ 2 = 2 * (t : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
      have hsq : ((x : ℝ) + y) ^ 2 ≤ (Real.sqrt 2 * t) ^ 2 := by
        nlinarith [sq_nonneg ((x : ℝ) - y)]
      nlinarith [mul_nonneg (Real.sqrt_nonneg 2) ht']
    · have hsq : ∀ a : ℤ, a ^ 2 % 2 = a % 2 := fun a => by
        rcases (show a % 2 = 0 ∨ a % 2 = 1 by omega) with h | h <;>
          rw [pow_two, Int.mul_emod, h] <;> decide
      have h := congrArg (· % 2) he
      change (x ^ 2 + y ^ 2) % 2 = t ^ 2 % 2 at h
      rw [Int.add_emod, hsq, hsq, hsq] at h; omega
  | join _ _ hp hq => exact ⟨by push_cast; linarith [hp.1, hq.1], by omega⟩

private lemma step {x y t : ℤ} (p : Path x y t) :
    Path (2 * x + y + 2 * t) (x + 2 * y + 2 * t) (2 * x + 2 * y + 3 * t) := by
  induction p with
  | zero => simpa using Path.zero
  | edge x y t ht he =>
    have hnn : 0 ≤ 2 * x + 2 * y + 3 * t := by
      have : (2 * x + 2 * y) ^ 2 ≤ (3 * t) ^ 2 := by nlinarith [sq_nonneg (x - y)]
      nlinarith
    exact Path.edge _ _ _ hnn (by
      have : (2 * x + y + 2 * t) ^ 2 + (x + 2 * y + 2 * t) ^ 2 - (2 * x + 2 * y + 3 * t) ^ 2 =
        x ^ 2 + y ^ 2 - t ^ 2 := by ring
      linarith)
  | join _ _ p q => convert Path.join p q using 1 <;> ring

private lemma reverseCoords {x y t : ℤ} (h : Path x y t) : Path (-x) (-y) t := by
  induction h with
  | zero => simpa using Path.zero
  | edge x y l hl he => exact Path.edge _ _ _ hl (by simpa using he)
  | join _ _ hp hq => simpa only [neg_add] using Path.join hp hq

private lemma diagonal (m : ℕ) :
    ∀ n : ℤ, n ^ 2 ≤ 2 * (m : ℤ) ^ 2 → Path n n (2 * m) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    suffices pos : ∀ n : ℤ, 0 ≤ n → n ^ 2 ≤ 2 * (m : ℤ) ^ 2 → Path n n (2 * m) by
      intro n hn
      rcases le_total 0 n with h | h
      · exact pos n h hn
      · simpa using reverseCoords (pos (-n) (by omega) (by simpa using hn))
    intro n hn hs
    by_cases h : n ≤ m
    · have p := Path.edge (m : ℤ) 0 m (by omega) (by ring)
      have q := Path.edge (n - m) 0 (m - n) (by omega) (by ring)
      have r := Path.edge 0 n n hn (by ring)
      convert Path.join (Path.join p q) r using 1 <;> ring
    · let v : ℤ := 3 * m - 2 * n
      let u : ℤ := 3 * n - 4 * m
      have hv : 0 ≤ v := by dsimp [v]; nlinarith
      have hc := Int.toNat_of_nonneg hv
      have hp := step (ih v.toNat (by dsimp [v] at *; omega) u
        (by rw [hc]; dsimp [u, v]; nlinarith))
      rw [hc] at hp
      dsimp [u, v] at hp
      convert hp using 1 <;> ring

theorem exact_diagonal (n : ℕ) :
    IsLeast {t : ℤ | Path (n : ℤ) n t} (2 * ⌈(n : ℝ) / Real.sqrt 2⌉) := by
  have hroot : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let m : ℤ := ⌈(n : ℝ) / Real.sqrt 2⌉
  have hm : 0 ≤ m := Int.ceil_nonneg (div_nonneg (Nat.cast_nonneg n) hroot.le)
  have hmn : m ≤ n := Int.ceil_le.mpr (by
    push_cast; exact (div_le_iff₀ hroot).2 (by nlinarith [Nat.cast_nonneg (α := ℝ) n]))
  have hb : (n : ℝ) ≤ Real.sqrt 2 * m := by
    simpa [mul_comm] using (div_le_iff₀ hroot).1 (Int.le_ceil _)
  have hb' : (n : ℤ) ^ 2 ≤ 2 * m ^ 2 := by
    have : (n : ℝ) ^ 2 ≤ 2 * (m : ℝ) ^ 2 := by
      nlinarith [mul_nonneg hroot.le (show (0 : ℝ) ≤ m by exact_mod_cast hm), Nat.cast_nonneg (α := ℝ) n]
    exact_mod_cast this
  refine ⟨?_, fun t ht => ?_⟩
  · have hp := diagonal m.toNat n (by simpa [Int.toNat_of_nonneg hm] using hb')
    simpa [m, Int.toNat_of_nonneg hm] using hp
  · obtain ⟨hbound, hpar⟩ := lower_data ht
    have hmq : m ≤ t / 2 := Int.ceil_le.mpr ((div_le_iff₀ hroot).2 (by
      have hq : (2 : ℝ) * ((t / 2 : ℤ) : ℝ) = t := by exact_mod_cast (show 2 * (t / 2) = t by omega)
      push_cast at hbound; nlinarith))
    omega

end OMA.P_oeis_a099188

theorem OMA.solution : type_of% @OMA.S_oeis_a099188.main := OMA.P_oeis_a099188.exact_diagonal
