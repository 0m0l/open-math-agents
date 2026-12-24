import OMAReductions.R_oeis_a245944_R1

/-!
# Split of step `oeis-a245944.R1.H1` (A245944, starting values `n + 4` with `n ≡ 15 (mod 16)`)

With `n = x - 4` the map `step` is the Collatz map: an even `x` goes to `x / 2 + 2`, which is
`n / 2 + 4`, and an odd `x` goes to `3 * x - 7`, which is `(3 * n + 1) + 4`. The parent step asks
that every `n ≡ 15 (mod 16)` with `n % 3 ≠ 2` reaches a smaller value above `4`.

The class `n ≡ 15 (mod 16)` consists of 16 classes modulo 256. On five of them the parities of the
first steps are forced by the residue and the trajectory drops below its start:

* `n ≡ 15 (mod 128)` (two classes modulo 256): 11 steps, `128 * t + 19 -> 81 * t + 14`;
* `n ≡ 79 (mod 256)`: 13 steps, `256 * t + 83 -> 243 * t + 80`;
* `n ≡ 95 (mod 256)`: 13 steps, `256 * t + 99 -> 243 * t + 95`;
* `n ≡ 175 (mod 256)`: 13 steps, `256 * t + 179 -> 243 * t + 171`.

These are proved here. The other 11 classes modulo 256 remain: `H1` holds the four with
`n ≡ 15 (mod 32)` and `H2` the seven with `n ≡ 31 (mod 32)`. The unresolved density goes from
`1/16` to `11/256`.
-/

namespace OMA.R_oeis_a245944_R1_H1_R1

open OMA.S_oeis_a245944 OMA.R_oeis_a245944_R1

private theorem drop_128_15 (t : ℕ) :
    ∃ k, 4 < step^[k] (128*t+19) ∧ step^[k] (128*t+19) < 128*t+19 := by
  apply prepend (y := 384*t+50) (odd_move (by omega) (by omega))
  apply prepend (y := 192*t+27) (even_move (by omega) (by omega))
  apply prepend (y := 576*t+74) (odd_move (by omega) (by omega))
  apply prepend (y := 288*t+39) (even_move (by omega) (by omega))
  apply prepend (y := 864*t+110) (odd_move (by omega) (by omega))
  apply prepend (y := 432*t+57) (even_move (by omega) (by omega))
  apply prepend (y := 1296*t+164) (odd_move (by omega) (by omega))
  apply prepend (y := 648*t+84) (even_move (by omega) (by omega))
  apply prepend (y := 324*t+44) (even_move (by omega) (by omega))
  apply prepend (y := 162*t+24) (even_move (by omega) (by omega))
  apply prepend (y := 81*t+14) (even_move (by omega) (by omega))
  exact ⟨0, by simp only [Function.iterate_zero, id_eq]; omega⟩

private theorem drop_256_79 (t : ℕ) :
    ∃ k, 4 < step^[k] (256*t+83) ∧ step^[k] (256*t+83) < 256*t+83 := by
  apply prepend (y := 768*t+242) (odd_move (by omega) (by omega))
  apply prepend (y := 384*t+123) (even_move (by omega) (by omega))
  apply prepend (y := 1152*t+362) (odd_move (by omega) (by omega))
  apply prepend (y := 576*t+183) (even_move (by omega) (by omega))
  apply prepend (y := 1728*t+542) (odd_move (by omega) (by omega))
  apply prepend (y := 864*t+273) (even_move (by omega) (by omega))
  apply prepend (y := 2592*t+812) (odd_move (by omega) (by omega))
  apply prepend (y := 1296*t+408) (even_move (by omega) (by omega))
  apply prepend (y := 648*t+206) (even_move (by omega) (by omega))
  apply prepend (y := 324*t+105) (even_move (by omega) (by omega))
  apply prepend (y := 972*t+308) (odd_move (by omega) (by omega))
  apply prepend (y := 486*t+156) (even_move (by omega) (by omega))
  apply prepend (y := 243*t+80) (even_move (by omega) (by omega))
  exact ⟨0, by simp only [Function.iterate_zero, id_eq]; omega⟩

private theorem drop_256_95 (t : ℕ) :
    ∃ k, 4 < step^[k] (256*t+99) ∧ step^[k] (256*t+99) < 256*t+99 := by
  apply prepend (y := 768*t+290) (odd_move (by omega) (by omega))
  apply prepend (y := 384*t+147) (even_move (by omega) (by omega))
  apply prepend (y := 1152*t+434) (odd_move (by omega) (by omega))
  apply prepend (y := 576*t+219) (even_move (by omega) (by omega))
  apply prepend (y := 1728*t+650) (odd_move (by omega) (by omega))
  apply prepend (y := 864*t+327) (even_move (by omega) (by omega))
  apply prepend (y := 2592*t+974) (odd_move (by omega) (by omega))
  apply prepend (y := 1296*t+489) (even_move (by omega) (by omega))
  apply prepend (y := 3888*t+1460) (odd_move (by omega) (by omega))
  apply prepend (y := 1944*t+732) (even_move (by omega) (by omega))
  apply prepend (y := 972*t+368) (even_move (by omega) (by omega))
  apply prepend (y := 486*t+186) (even_move (by omega) (by omega))
  apply prepend (y := 243*t+95) (even_move (by omega) (by omega))
  exact ⟨0, by simp only [Function.iterate_zero, id_eq]; omega⟩

private theorem drop_256_175 (t : ℕ) :
    ∃ k, 4 < step^[k] (256*t+179) ∧ step^[k] (256*t+179) < 256*t+179 := by
  apply prepend (y := 768*t+530) (odd_move (by omega) (by omega))
  apply prepend (y := 384*t+267) (even_move (by omega) (by omega))
  apply prepend (y := 1152*t+794) (odd_move (by omega) (by omega))
  apply prepend (y := 576*t+399) (even_move (by omega) (by omega))
  apply prepend (y := 1728*t+1190) (odd_move (by omega) (by omega))
  apply prepend (y := 864*t+597) (even_move (by omega) (by omega))
  apply prepend (y := 2592*t+1784) (odd_move (by omega) (by omega))
  apply prepend (y := 1296*t+894) (even_move (by omega) (by omega))
  apply prepend (y := 648*t+449) (even_move (by omega) (by omega))
  apply prepend (y := 1944*t+1340) (odd_move (by omega) (by omega))
  apply prepend (y := 972*t+672) (even_move (by omega) (by omega))
  apply prepend (y := 486*t+338) (even_move (by omega) (by omega))
  apply prepend (y := 243*t+171) (even_move (by omega) (by omega))
  exact ⟨0, by simp only [Function.iterate_zero, id_eq]; omega⟩

/-- The four remaining classes modulo 256 with `n ≡ 15 (mod 32)`. -/
def H1 : Prop := ∀ n : ℕ, n % 3 ≠ 2 →
  (n % 256 = 47 ∨ n % 256 = 111 ∨ n % 256 = 207 ∨ n % 256 = 239) →
  ∃ k, 4 < step^[k] (n+4) ∧ step^[k] (n+4) < n+4

/-- The seven remaining classes modulo 256 with `n ≡ 31 (mod 32)`. -/
def H2 : Prop := ∀ n : ℕ, n % 3 ≠ 2 → n % 32 = 31 → n % 256 ≠ 95 →
  ∃ k, 4 < step^[k] (n+4) ∧ step^[k] (n+4) < n+4

theorem main : H1 → H2 → OMA.R_oeis_a245944_R1.H1 := by
  intro h₁ h₂ n h3 h16
  by_cases c15 : n % 128 = 15
  · have he : n + 4 = 128*(n/128)+19 := by omega
    rw [he]
    exact drop_128_15 _
  by_cases c79 : n % 256 = 79
  · have he : n + 4 = 256*(n/256)+83 := by omega
    rw [he]
    exact drop_256_79 _
  by_cases c95 : n % 256 = 95
  · have he : n + 4 = 256*(n/256)+99 := by omega
    rw [he]
    exact drop_256_95 _
  by_cases c175 : n % 256 = 175
  · have he : n + 4 = 256*(n/256)+179 := by omega
    rw [he]
    exact drop_256_175 _
  by_cases c31 : n % 32 = 31
  · exact h₂ n h3 c31 c95
  · exact h₁ n h3 (by omega)

end OMA.R_oeis_a245944_R1_H1_R1
