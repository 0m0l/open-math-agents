import OMAStatements.S_oeis_a279486
import Mathlib

/-! The leading cubic saddle orbit has denominator 117 and primitive
numerators 23, 41, 49, 50 and their negatives. The Fourier amplitude
uses the indicated phase exponents modulo 1404. -/
namespace OMA.R_oeis_a279486_R1
open OMA.S_oeis_a279486

/-- Noncancellation on the 108 nonexceptional residue classes. -/
def H1 : Prop := ∀ r : Fin 117, r.val % 13 ≠ 11 →
    ∀ z : ℂ, IsPrimitiveRoot z 1404 → (([(23,1333),(41,199),(49,1151),(50,1387),(67,17),(68,253),(76,1205),(94,71)] : List (ℕ × ℕ)).map (fun m => z ^ ((m.2 + 1404 * 117 - 12*m.1*(r.val)) % 1404))).sum ≠ 0

/-- A finite check meeting an effective saddle approximation on these classes. -/
def H2 : Prop := ∃ (T : ℕ) (K D : ℝ), 0 < K ∧ 0 < D ∧
    (∀ n : ℕ, 353684 < n → n ≤ T → n % 13 ≠ 11 → c n ≠ 0) ∧
    ∀ n : ℕ, T < n → 353684 < n → n % 13 ≠ 11 →
    let z := Complex.exp (2 * Real.pi * Complex.I / 1404)
    let A := (([(23,1333),(41,199),(49,1151),(50,1387),(67,17),(68,253),(76,1205),(94,71)] : List (ℕ × ℕ)).map (fun m => z ^ ((m.2 + 1404 * 117 - 12*m.1*(n%117)) % 1404))).sum
    let scale := D * Real.exp (K * (n : ℝ) ^ (1 / 4 : ℝ)) / Real.sqrt n
    ‖(c n : ℂ) / (scale : ℂ) - A‖ ≤ ‖A‖ / 2

/-- The exceptional residue class where the leading orbit cancels. -/
def H3 : Prop := ∀ n : ℕ, 353684 < n → n % 13 = 11 → c n ≠ 0

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a279486.main := by
  intro orbit bound exceptional n hn
  by_cases he : n % 13 = 11
  · exact exceptional n hn he
  obtain ⟨T,K,D,_,_,finitePart,tail⟩ := bound
  by_cases ht : n ≤ T
  · exact finitePart n hn ht he
  intro hzero
  have h := tail n (by omega) hn he
  have hr : (n % 117) % 13 ≠ 11 := by omega
  have hp := orbit ⟨n % 117, Nat.mod_lt _ (by decide)⟩ hr _
    (Complex.isPrimitiveRoot_exp 1404 (by decide))
  dsimp only at h hp
  rw [hzero,Int.cast_zero,zero_div,zero_sub,norm_neg] at h
  have := norm_pos_iff.mpr hp
  linarith
end OMA.R_oeis_a279486_R1
