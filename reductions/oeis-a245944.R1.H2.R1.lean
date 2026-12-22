import OMAReductions.R_oeis_a245944_R1

-- Reduction oeis-a245944.R1.H2.R1 of step oeis-a245944.R1.H2
-- Credit: @mrcoven94

namespace OMA.R_oeis_a245944_R1_H2_R1

open OMA.S_oeis_a245944 (step)
open OMA.R_oeis_a245944_R1 (even_move odd_move prepend)

-- These classes have a fixed parity prefix whose last iterate lies below the start.
private theorem drop_7 (t : ℕ) :
    ∃ k, 4 < step^[k] (256 * t + 11) ∧ step^[k] (256 * t + 11) < 256 * t + 11 := by
  apply prepend (y := 768 * t + 26) (odd_move (by omega) (by omega))
  apply prepend (y := 384 * t + 15) (even_move (by omega) (by omega))
  apply prepend (y := 1152 * t + 38) (odd_move (by omega) (by omega))
  apply prepend (y := 576 * t + 21) (even_move (by omega) (by omega))
  apply prepend (y := 1728 * t + 56) (odd_move (by omega) (by omega))
  apply prepend (y := 864 * t + 30) (even_move (by omega) (by omega))
  apply prepend (y := 432 * t + 17) (even_move (by omega) (by omega))
  apply prepend (y := 1296 * t + 44) (odd_move (by omega) (by omega))
  apply prepend (y := 648 * t + 24) (even_move (by omega) (by omega))
  apply prepend (y := 324 * t + 14) (even_move (by omega) (by omega))
  apply prepend (y := 162 * t + 9) (even_move (by omega) (by omega))
  exact ⟨0, by simp only [Function.iterate_zero, id_eq]; omega⟩

private theorem drop_39 (t : ℕ) :
    ∃ k, 4 < step^[k] (256 * t + 43) ∧ step^[k] (256 * t + 43) < 256 * t + 43 := by
  apply prepend (y := 768 * t + 122) (odd_move (by omega) (by omega))
  apply prepend (y := 384 * t + 63) (even_move (by omega) (by omega))
  apply prepend (y := 1152 * t + 182) (odd_move (by omega) (by omega))
  apply prepend (y := 576 * t + 93) (even_move (by omega) (by omega))
  apply prepend (y := 1728 * t + 272) (odd_move (by omega) (by omega))
  apply prepend (y := 864 * t + 138) (even_move (by omega) (by omega))
  apply prepend (y := 432 * t + 71) (even_move (by omega) (by omega))
  apply prepend (y := 1296 * t + 206) (odd_move (by omega) (by omega))
  apply prepend (y := 648 * t + 105) (even_move (by omega) (by omega))
  apply prepend (y := 1944 * t + 308) (odd_move (by omega) (by omega))
  apply prepend (y := 972 * t + 156) (even_move (by omega) (by omega))
  apply prepend (y := 486 * t + 80) (even_move (by omega) (by omega))
  apply prepend (y := 243 * t + 42) (even_move (by omega) (by omega))
  exact ⟨0, by simp only [Function.iterate_zero, id_eq]; omega⟩

private theorem drop_59 (t : ℕ) :
    ∃ k, 4 < step^[k] (256 * t + 63) ∧ step^[k] (256 * t + 63) < 256 * t + 63 := by
  apply prepend (y := 768 * t + 182) (odd_move (by omega) (by omega))
  apply prepend (y := 384 * t + 93) (even_move (by omega) (by omega))
  apply prepend (y := 1152 * t + 272) (odd_move (by omega) (by omega))
  apply prepend (y := 576 * t + 138) (even_move (by omega) (by omega))
  apply prepend (y := 288 * t + 71) (even_move (by omega) (by omega))
  apply prepend (y := 864 * t + 206) (odd_move (by omega) (by omega))
  apply prepend (y := 432 * t + 105) (even_move (by omega) (by omega))
  apply prepend (y := 1296 * t + 308) (odd_move (by omega) (by omega))
  apply prepend (y := 648 * t + 156) (even_move (by omega) (by omega))
  apply prepend (y := 324 * t + 80) (even_move (by omega) (by omega))
  apply prepend (y := 162 * t + 42) (even_move (by omega) (by omega))
  exact ⟨0, by simp only [Function.iterate_zero, id_eq]; omega⟩

private theorem drop_123 (t : ℕ) :
    ∃ k, 4 < step^[k] (256 * t + 127) ∧ step^[k] (256 * t + 127) < 256 * t + 127 := by
  apply prepend (y := 768 * t + 374) (odd_move (by omega) (by omega))
  apply prepend (y := 384 * t + 189) (even_move (by omega) (by omega))
  apply prepend (y := 1152 * t + 560) (odd_move (by omega) (by omega))
  apply prepend (y := 576 * t + 282) (even_move (by omega) (by omega))
  apply prepend (y := 288 * t + 143) (even_move (by omega) (by omega))
  apply prepend (y := 864 * t + 422) (odd_move (by omega) (by omega))
  apply prepend (y := 432 * t + 213) (even_move (by omega) (by omega))
  apply prepend (y := 1296 * t + 632) (odd_move (by omega) (by omega))
  apply prepend (y := 648 * t + 318) (even_move (by omega) (by omega))
  apply prepend (y := 324 * t + 161) (even_move (by omega) (by omega))
  apply prepend (y := 972 * t + 476) (odd_move (by omega) (by omega))
  apply prepend (y := 486 * t + 240) (even_move (by omega) (by omega))
  apply prepend (y := 243 * t + 122) (even_move (by omega) (by omega))
  exact ⟨0, by simp only [Function.iterate_zero, id_eq]; omega⟩

private theorem drop_135 (t : ℕ) :
    ∃ k, 4 < step^[k] (256 * t + 139) ∧ step^[k] (256 * t + 139) < 256 * t + 139 := by
  apply prepend (y := 768 * t + 410) (odd_move (by omega) (by omega))
  apply prepend (y := 384 * t + 207) (even_move (by omega) (by omega))
  apply prepend (y := 1152 * t + 614) (odd_move (by omega) (by omega))
  apply prepend (y := 576 * t + 309) (even_move (by omega) (by omega))
  apply prepend (y := 1728 * t + 920) (odd_move (by omega) (by omega))
  apply prepend (y := 864 * t + 462) (even_move (by omega) (by omega))
  apply prepend (y := 432 * t + 233) (even_move (by omega) (by omega))
  apply prepend (y := 1296 * t + 692) (odd_move (by omega) (by omega))
  apply prepend (y := 648 * t + 348) (even_move (by omega) (by omega))
  apply prepend (y := 324 * t + 176) (even_move (by omega) (by omega))
  apply prepend (y := 162 * t + 90) (even_move (by omega) (by omega))
  exact ⟨0, by simp only [Function.iterate_zero, id_eq]; omega⟩

private theorem drop_187 (t : ℕ) :
    ∃ k, 4 < step^[k] (256 * t + 191) ∧ step^[k] (256 * t + 191) < 256 * t + 191 := by
  apply prepend (y := 768 * t + 566) (odd_move (by omega) (by omega))
  apply prepend (y := 384 * t + 285) (even_move (by omega) (by omega))
  apply prepend (y := 1152 * t + 848) (odd_move (by omega) (by omega))
  apply prepend (y := 576 * t + 426) (even_move (by omega) (by omega))
  apply prepend (y := 288 * t + 215) (even_move (by omega) (by omega))
  apply prepend (y := 864 * t + 638) (odd_move (by omega) (by omega))
  apply prepend (y := 432 * t + 321) (even_move (by omega) (by omega))
  apply prepend (y := 1296 * t + 956) (odd_move (by omega) (by omega))
  apply prepend (y := 648 * t + 480) (even_move (by omega) (by omega))
  apply prepend (y := 324 * t + 242) (even_move (by omega) (by omega))
  apply prepend (y := 162 * t + 123) (even_move (by omega) (by omega))
  exact ⟨0, by simp only [Function.iterate_zero, id_eq]; omega⟩

private theorem drop_199 (t : ℕ) :
    ∃ k, 4 < step^[k] (256 * t + 203) ∧ step^[k] (256 * t + 203) < 256 * t + 203 := by
  apply prepend (y := 768 * t + 602) (odd_move (by omega) (by omega))
  apply prepend (y := 384 * t + 303) (even_move (by omega) (by omega))
  apply prepend (y := 1152 * t + 902) (odd_move (by omega) (by omega))
  apply prepend (y := 576 * t + 453) (even_move (by omega) (by omega))
  apply prepend (y := 1728 * t + 1352) (odd_move (by omega) (by omega))
  apply prepend (y := 864 * t + 678) (even_move (by omega) (by omega))
  apply prepend (y := 432 * t + 341) (even_move (by omega) (by omega))
  apply prepend (y := 1296 * t + 1016) (odd_move (by omega) (by omega))
  apply prepend (y := 648 * t + 510) (even_move (by omega) (by omega))
  apply prepend (y := 324 * t + 257) (even_move (by omega) (by omega))
  apply prepend (y := 972 * t + 764) (odd_move (by omega) (by omega))
  apply prepend (y := 486 * t + 384) (even_move (by omega) (by omega))
  apply prepend (y := 243 * t + 194) (even_move (by omega) (by omega))
  exact ⟨0, by simp only [Function.iterate_zero, id_eq]; omega⟩

private theorem drop_219 (t : ℕ) :
    ∃ k, 4 < step^[k] (256 * t + 223) ∧ step^[k] (256 * t + 223) < 256 * t + 223 := by
  apply prepend (y := 768 * t + 662) (odd_move (by omega) (by omega))
  apply prepend (y := 384 * t + 333) (even_move (by omega) (by omega))
  apply prepend (y := 1152 * t + 992) (odd_move (by omega) (by omega))
  apply prepend (y := 576 * t + 498) (even_move (by omega) (by omega))
  apply prepend (y := 288 * t + 251) (even_move (by omega) (by omega))
  apply prepend (y := 864 * t + 746) (odd_move (by omega) (by omega))
  apply prepend (y := 432 * t + 375) (even_move (by omega) (by omega))
  apply prepend (y := 1296 * t + 1118) (odd_move (by omega) (by omega))
  apply prepend (y := 648 * t + 561) (even_move (by omega) (by omega))
  apply prepend (y := 1944 * t + 1676) (odd_move (by omega) (by omega))
  apply prepend (y := 972 * t + 840) (even_move (by omega) (by omega))
  apply prepend (y := 486 * t + 422) (even_move (by omega) (by omega))
  apply prepend (y := 243 * t + 213) (even_move (by omega) (by omega))
  exact ⟨0, by simp only [Function.iterate_zero, id_eq]; omega⟩

def H1 : Prop := ∀ n : ℕ, n % 3 ≠ 2 →
  (n % 256 = 71 ∨ n % 256 = 103 ∨ n % 256 = 167 ∨ n % 256 = 231) →
  ∃ k, 4 < step^[k] (n + 4) ∧ step^[k] (n + 4) < n + 4

def H2 : Prop := ∀ n : ℕ, n % 3 ≠ 2 →
  (n % 256 = 27 ∨ n % 256 = 91 ∨ n % 256 = 155 ∨ n % 256 = 251) →
  ∃ k, 4 < step^[k] (n + 4) ∧ step^[k] (n + 4) < n + 4

theorem main : H1 → H2 → OMA.R_oeis_a245944_R1.H2 := by
  intro h₁ h₂ n hn hmod
  let t := n / 256
  by_cases h7 : n % 256 = 7
  · have e : n + 4 = 256 * t + 11 := by dsimp [t]; omega
    simpa only [e] using drop_7 t
  by_cases h39 : n % 256 = 39
  · have e : n + 4 = 256 * t + 43 := by dsimp [t]; omega
    simpa only [e] using drop_39 t
  by_cases h59 : n % 256 = 59
  · have e : n + 4 = 256 * t + 63 := by dsimp [t]; omega
    simpa only [e] using drop_59 t
  by_cases h123 : n % 256 = 123
  · have e : n + 4 = 256 * t + 127 := by dsimp [t]; omega
    simpa only [e] using drop_123 t
  by_cases h135 : n % 256 = 135
  · have e : n + 4 = 256 * t + 139 := by dsimp [t]; omega
    simpa only [e] using drop_135 t
  by_cases h187 : n % 256 = 187
  · have e : n + 4 = 256 * t + 191 := by dsimp [t]; omega
    simpa only [e] using drop_187 t
  by_cases h199 : n % 256 = 199
  · have e : n + 4 = 256 * t + 203 := by dsimp [t]; omega
    simpa only [e] using drop_199 t
  by_cases h219 : n % 256 = 219
  · have e : n + 4 = 256 * t + 223 := by dsimp [t]; omega
    simpa only [e] using drop_219 t
  rcases hmod with h7 | h27
  · exact h₁ n hn (by omega)
  · exact h₂ n hn (by omega)

end OMA.R_oeis_a245944_R1_H2_R1
