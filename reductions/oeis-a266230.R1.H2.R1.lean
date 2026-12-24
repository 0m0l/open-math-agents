import OMAReductions.R_oeis_a266230_R1
import Mathlib

/-
  Explicit witnesses for -150 ≤ m ≤ 150 of H2 of oeis-a266230.R1.
  Excluded cases (m = 0, sixth-power divisors, the two residue families) are contradictory.
  The leftover is the same statement for 150 < m.natAbs.
-/

namespace OMA.R_oeis_a266230_R1_H2_R1

private theorem exists_n150 (h0 : (-150 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-150 : ℤ)) (h1 : ¬ ((-150 : ℤ) ≤ 5 ∧ (-150 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-150 : ℤ) ∧ (-150 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-150 : ℤ)+x^2=y^3+z^3 :=
  ⟨1076, 1, 105, by decide, by decide, by decide, by decide⟩
private theorem exists_n149 (h0 : (-149 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-149 : ℤ)) (h1 : ¬ ((-149 : ℤ) ≤ 5 ∧ (-149 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-149 : ℤ) ∧ (-149 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-149 : ℤ)+x^2=y^3+z^3 :=
  ⟨1282, 7, 118, by decide, by decide, by decide, by decide⟩
private theorem exists_n148 (h0 : (-148 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-148 : ℤ)) (h1 : ¬ ((-148 : ℤ) ≤ 5 ∧ (-148 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-148 : ℤ) ∧ (-148 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-148 : ℤ)+x^2=y^3+z^3 :=
  ⟨34, 2, 10, by decide, by decide, by decide, by decide⟩
private theorem exists_n147 (h0 : (-147 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-147 : ℤ)) (h1 : ¬ ((-147 : ℤ) ≤ 5 ∧ (-147 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-147 : ℤ) ∧ (-147 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-147 : ℤ)+x^2=y^3+z^3 :=
  ⟨97, 1, 21, by decide, by decide, by decide, by decide⟩
private theorem exists_n146 (h0 : (-146 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-146 : ℤ)) (h1 : ¬ ((-146 : ℤ) ≤ 5 ∧ (-146 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-146 : ℤ) ∧ (-146 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-146 : ℤ)+x^2=y^3+z^3 :=
  ⟨111, 2, 23, by decide, by decide, by decide, by decide⟩
private theorem exists_n145 (h0 : (-145 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-145 : ℤ)) (h1 : ¬ ((-145 : ℤ) ≤ 5 ∧ (-145 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-145 : ℤ) ∧ (-145 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-145 : ℤ)+x^2=y^3+z^3 :=
  ⟨54, 3, 14, by decide, by decide, by decide, by decide⟩
private theorem exists_n144 (h0 : (-144 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-144 : ℤ)) (h1 : ¬ ((-144 : ℤ) ≤ 5 ∧ (-144 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-144 : ℤ) ∧ (-144 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-144 : ℤ)+x^2=y^3+z^3 :=
  ⟨19, 1, 6, by decide, by decide, by decide, by decide⟩
private theorem exists_n143 (h0 : (-143 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-143 : ℤ)) (h1 : ¬ ((-143 : ℤ) ≤ 5 ∧ (-143 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-143 : ℤ) ∧ (-143 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-143 : ℤ)+x^2=y^3+z^3 :=
  ⟨1076, 2, 105, by decide, by decide, by decide, by decide⟩
private theorem exists_n142 (h0 : (-142 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-142 : ℤ)) (h1 : ¬ ((-142 : ℤ) ≤ 5 ∧ (-142 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-142 : ℤ) ∧ (-142 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-142 : ℤ)+x^2=y^3+z^3 :=
  ⟨12, 1, 1, by decide, by decide, by decide, by decide⟩
private theorem exists_n141 (h0 : (-141 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-141 : ℤ)) (h1 : ¬ ((-141 : ℤ) ≤ 5 ∧ (-141 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-141 : ℤ) ∧ (-141 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-141 : ℤ)+x^2=y^3+z^3 :=
  ⟨13, 1, 3, by decide, by decide, by decide, by decide⟩
private theorem exists_n140 (h0 : (-140 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-140 : ℤ)) (h1 : ¬ ((-140 : ℤ) ≤ 5 ∧ (-140 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-140 : ℤ) ∧ (-140 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-140 : ℤ)+x^2=y^3+z^3 :=
  ⟨22, 1, 7, by decide, by decide, by decide, by decide⟩
private theorem exists_n139 (h0 : (-139 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-139 : ℤ)) (h1 : ¬ ((-139 : ℤ) ≤ 5 ∧ (-139 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-139 : ℤ) ∧ (-139 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-139 : ℤ)+x^2=y^3+z^3 :=
  ⟨218, 9, 36, by decide, by decide, by decide, by decide⟩
private theorem exists_n138 (h0 : (-138 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-138 : ℤ)) (h1 : ¬ ((-138 : ℤ) ≤ 5 ∧ (-138 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-138 : ℤ) ∧ (-138 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-138 : ℤ)+x^2=y^3+z^3 :=
  ⟨47, 7, 12, by decide, by decide, by decide, by decide⟩
private theorem exists_n137 (h0 : (-137 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-137 : ℤ)) (h1 : ¬ ((-137 : ℤ) ≤ 5 ∧ (-137 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-137 : ℤ) ∧ (-137 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-137 : ℤ)+x^2=y^3+z^3 :=
  ⟨173, 1, 31, by decide, by decide, by decide, by decide⟩
private theorem exists_n136 (h0 : (-136 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-136 : ℤ)) (h1 : ¬ ((-136 : ℤ) ≤ 5 ∧ (-136 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-136 : ℤ) ∧ (-136 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-136 : ℤ)+x^2=y^3+z^3 :=
  ⟨190, 3, 33, by decide, by decide, by decide, by decide⟩
private theorem exists_n135 (h0 : (-135 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-135 : ℤ)) (h1 : ¬ ((-135 : ℤ) ≤ 5 ∧ (-135 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-135 : ℤ) ∧ (-135 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-135 : ℤ)+x^2=y^3+z^3 :=
  ⟨12, 1, 2, by decide, by decide, by decide, by decide⟩
private theorem exists_n134 (h0 : (-134 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-134 : ℤ)) (h1 : ¬ ((-134 : ℤ) ≤ 5 ∧ (-134 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-134 : ℤ) ∧ (-134 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-134 : ℤ)+x^2=y^3+z^3 :=
  ⟨13, 2, 3, by decide, by decide, by decide, by decide⟩
private theorem exists_n133 (h0 : (-133 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-133 : ℤ)) (h1 : ¬ ((-133 : ℤ) ≤ 5 ∧ (-133 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-133 : ℤ) ∧ (-133 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-133 : ℤ)+x^2=y^3+z^3 :=
  ⟨22, 2, 7, by decide, by decide, by decide, by decide⟩
private theorem exists_n132 (h0 : (-132 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-132 : ℤ)) (h1 : ¬ ((-132 : ℤ) ≤ 5 ∧ (-132 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-132 : ℤ) ∧ (-132 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-132 : ℤ)+x^2=y^3+z^3 :=
  ⟨770, 4, 84, by decide, by decide, by decide, by decide⟩
private theorem exists_n131 (h0 : (-131 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-131 : ℤ)) (h1 : ¬ ((-131 : ℤ) ≤ 5 ∧ (-131 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-131 : ℤ) ∧ (-131 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-131 : ℤ)+x^2=y^3+z^3 :=
  ⟨14, 1, 4, by decide, by decide, by decide, by decide⟩
private theorem exists_n130 (h0 : (-130 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-130 : ℤ)) (h1 : ¬ ((-130 : ℤ) ≤ 5 ∧ (-130 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-130 : ℤ) ∧ (-130 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-130 : ℤ)+x^2=y^3+z^3 :=
  ⟨16, 1, 5, by decide, by decide, by decide, by decide⟩
private theorem exists_n129 (h0 : (-129 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-129 : ℤ)) (h1 : ¬ ((-129 : ℤ) ≤ 5 ∧ (-129 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-129 : ℤ) ∧ (-129 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-129 : ℤ)+x^2=y^3+z^3 :=
  ⟨34, 3, 10, by decide, by decide, by decide, by decide⟩
private theorem exists_n128 (h0 : (-128 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-128 : ℤ)) (h1 : ¬ ((-128 : ℤ) ≤ 5 ∧ (-128 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-128 : ℤ) ∧ (-128 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-128 : ℤ)+x^2=y^3+z^3 :=
  absurd (show ((2:ℕ):ℤ)^6 ∣ (-128 : ℤ) by decide) (hd 2 (by decide))
private theorem exists_n127 (h0 : (-127 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-127 : ℤ)) (h1 : ¬ ((-127 : ℤ) ≤ 5 ∧ (-127 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-127 : ℤ) ∧ (-127 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-127 : ℤ)+x^2=y^3+z^3 :=
  ⟨71, 1, 17, by decide, by decide, by decide, by decide⟩
private theorem exists_n126 (h0 : (-126 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-126 : ℤ)) (h1 : ¬ ((-126 : ℤ) ≤ 5 ∧ (-126 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-126 : ℤ) ∧ (-126 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-126 : ℤ)+x^2=y^3+z^3 :=
  ⟨39, 4, 11, by decide, by decide, by decide, by decide⟩
private theorem exists_n125 (h0 : (-125 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-125 : ℤ)) (h1 : ¬ ((-125 : ℤ) ≤ 5 ∧ (-125 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-125 : ℤ) ∧ (-125 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-125 : ℤ)+x^2=y^3+z^3 :=
  ⟨167, 15, 29, by decide, by decide, by decide, by decide⟩
private theorem exists_n124 (h0 : (-124 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-124 : ℤ)) (h1 : ¬ ((-124 : ℤ) ≤ 5 ∧ (-124 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-124 : ℤ) ∧ (-124 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-124 : ℤ)+x^2=y^3+z^3 :=
  ⟨14, 2, 4, by decide, by decide, by decide, by decide⟩
private theorem exists_n123 (h0 : (-123 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-123 : ℤ)) (h1 : ¬ ((-123 : ℤ) ≤ 5 ∧ (-123 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-123 : ℤ) ∧ (-123 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-123 : ℤ)+x^2=y^3+z^3 :=
  ⟨16, 2, 5, by decide, by decide, by decide, by decide⟩
private theorem exists_n122 (h0 : (-122 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-122 : ℤ)) (h1 : ¬ ((-122 : ℤ) ≤ 5 ∧ (-122 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-122 : ℤ) ∧ (-122 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-122 : ℤ)+x^2=y^3+z^3 :=
  ⟨23, 4, 7, by decide, by decide, by decide, by decide⟩
private theorem exists_n121 (h0 : (-121 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-121 : ℤ)) (h1 : ¬ ((-121 : ℤ) ≤ 5 ∧ (-121 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-121 : ℤ) ∧ (-121 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-121 : ℤ)+x^2=y^3+z^3 :=
  absurd ⟨by decide, by decide⟩ h1
private theorem exists_n120 (h0 : (-120 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-120 : ℤ)) (h1 : ¬ ((-120 : ℤ) ≤ 5 ∧ (-120 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-120 : ℤ) ∧ (-120 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-120 : ℤ)+x^2=y^3+z^3 :=
  ⟨43, 1, 12, by decide, by decide, by decide, by decide⟩
private theorem exists_n119 (h0 : (-119 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-119 : ℤ)) (h1 : ¬ ((-119 : ℤ) ≤ 5 ∧ (-119 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-119 : ℤ) ∧ (-119 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-119 : ℤ)+x^2=y^3+z^3 :=
  ⟨11, 1, 1, by decide, by decide, by decide, by decide⟩
private theorem exists_n118 (h0 : (-118 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-118 : ℤ)) (h1 : ¬ ((-118 : ℤ) ≤ 5 ∧ (-118 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-118 : ℤ) ∧ (-118 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-118 : ℤ)+x^2=y^3+z^3 :=
  ⟨386, 1, 53, by decide, by decide, by decide, by decide⟩
private theorem exists_n117 (h0 : (-117 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-117 : ℤ)) (h1 : ¬ ((-117 : ℤ) ≤ 5 ∧ (-117 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-117 : ℤ) ∧ (-117 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-117 : ℤ)+x^2=y^3+z^3 :=
  ⟨26, 6, 7, by decide, by decide, by decide, by decide⟩
private theorem exists_n116 (h0 : (-116 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-116 : ℤ)) (h1 : ¬ ((-116 : ℤ) ≤ 5 ∧ (-116 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-116 : ℤ) ∧ (-116 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-116 : ℤ)+x^2=y^3+z^3 :=
  ⟨12, 1, 3, by decide, by decide, by decide, by decide⟩
private theorem exists_n115 (h0 : (-115 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-115 : ℤ)) (h1 : ¬ ((-115 : ℤ) ≤ 5 ∧ (-115 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-115 : ℤ) ∧ (-115 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-115 : ℤ)+x^2=y^3+z^3 :=
  ⟨13, 3, 3, by decide, by decide, by decide, by decide⟩
private theorem exists_n114 (h0 : (-114 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-114 : ℤ)) (h1 : ¬ ((-114 : ℤ) ≤ 5 ∧ (-114 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-114 : ℤ) ∧ (-114 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-114 : ℤ)+x^2=y^3+z^3 :=
  ⟨22, 3, 7, by decide, by decide, by decide, by decide⟩
private theorem exists_n113 (h0 : (-113 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-113 : ℤ)) (h1 : ¬ ((-113 : ℤ) ≤ 5 ∧ (-113 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-113 : ℤ) ∧ (-113 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-113 : ℤ)+x^2=y^3+z^3 :=
  ⟨43, 2, 12, by decide, by decide, by decide, by decide⟩
private theorem exists_n112 (h0 : (-112 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-112 : ℤ)) (h1 : ¬ ((-112 : ℤ) ≤ 5 ∧ (-112 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-112 : ℤ) ∧ (-112 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-112 : ℤ)+x^2=y^3+z^3 :=
  ⟨11, 1, 2, by decide, by decide, by decide, by decide⟩
private theorem exists_n111 (h0 : (-111 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-111 : ℤ)) (h1 : ¬ ((-111 : ℤ) ≤ 5 ∧ (-111 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-111 : ℤ) ∧ (-111 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-111 : ℤ)+x^2=y^3+z^3 :=
  ⟨29, 1, 9, by decide, by decide, by decide, by decide⟩
private theorem exists_n110 (h0 : (-110 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-110 : ℤ)) (h1 : ¬ ((-110 : ℤ) ≤ 5 ∧ (-110 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-110 : ℤ) ∧ (-110 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-110 : ℤ)+x^2=y^3+z^3 :=
  ⟨3241, 8, 219, by decide, by decide, by decide, by decide⟩
private theorem exists_n109 (h0 : (-109 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-109 : ℤ)) (h1 : ¬ ((-109 : ℤ) ≤ 5 ∧ (-109 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-109 : ℤ) ∧ (-109 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-109 : ℤ)+x^2=y^3+z^3 :=
  ⟨12, 2, 3, by decide, by decide, by decide, by decide⟩
private theorem exists_n108 (h0 : (-108 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-108 : ℤ)) (h1 : ¬ ((-108 : ℤ) ≤ 5 ∧ (-108 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-108 : ℤ) ∧ (-108 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-108 : ℤ)+x^2=y^3+z^3 :=
  ⟨54, 4, 14, by decide, by decide, by decide, by decide⟩
private theorem exists_n107 (h0 : (-107 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-107 : ℤ)) (h1 : ¬ ((-107 : ℤ) ≤ 5 ∧ (-107 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-107 : ℤ) ∧ (-107 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-107 : ℤ)+x^2=y^3+z^3 :=
  ⟨18, 1, 6, by decide, by decide, by decide, by decide⟩
private theorem exists_n106 (h0 : (-106 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-106 : ℤ)) (h1 : ¬ ((-106 : ℤ) ≤ 5 ∧ (-106 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-106 : ℤ) ∧ (-106 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-106 : ℤ)+x^2=y^3+z^3 :=
  ⟨48, 1, 13, by decide, by decide, by decide, by decide⟩
private theorem exists_n105 (h0 : (-105 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-105 : ℤ)) (h1 : ¬ ((-105 : ℤ) ≤ 5 ∧ (-105 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-105 : ℤ) ∧ (-105 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-105 : ℤ)+x^2=y^3+z^3 :=
  ⟨59, 1, 15, by decide, by decide, by decide, by decide⟩
private theorem exists_n104 (h0 : (-104 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-104 : ℤ)) (h1 : ¬ ((-104 : ℤ) ≤ 5 ∧ (-104 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-104 : ℤ) ∧ (-104 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-104 : ℤ)+x^2=y^3+z^3 :=
  ⟨13, 1, 4, by decide, by decide, by decide, by decide⟩
private theorem exists_n103 (h0 : (-103 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-103 : ℤ)) (h1 : ¬ ((-103 : ℤ) ≤ 5 ∧ (-103 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-103 : ℤ) ∧ (-103 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-103 : ℤ)+x^2=y^3+z^3 :=
  ⟨317, 21, 45, by decide, by decide, by decide, by decide⟩
private theorem exists_n102 (h0 : (-102 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-102 : ℤ)) (h1 : ¬ ((-102 : ℤ) ≤ 5 ∧ (-102 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-102 : ℤ) ∧ (-102 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-102 : ℤ)+x^2=y^3+z^3 :=
  ⟨65, 3, 16, by decide, by decide, by decide, by decide⟩
private theorem exists_n101 (h0 : (-101 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-101 : ℤ)) (h1 : ¬ ((-101 : ℤ) ≤ 5 ∧ (-101 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-101 : ℤ) ∧ (-101 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-101 : ℤ)+x^2=y^3+z^3 :=
  ⟨71, 3, 17, by decide, by decide, by decide, by decide⟩
private theorem exists_n100 (h0 : (-100 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-100 : ℤ)) (h1 : ¬ ((-100 : ℤ) ≤ 5 ∧ (-100 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-100 : ℤ) ∧ (-100 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-100 : ℤ)+x^2=y^3+z^3 :=
  ⟨926, 1, 95, by decide, by decide, by decide, by decide⟩
private theorem exists_n99 (h0 : (-99 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-99 : ℤ)) (h1 : ¬ ((-99 : ℤ) ≤ 5 ∧ (-99 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-99 : ℤ) ∧ (-99 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-99 : ℤ)+x^2=y^3+z^3 :=
  ⟨15, 1, 5, by decide, by decide, by decide, by decide⟩
private theorem exists_n98 (h0 : (-98 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-98 : ℤ)) (h1 : ¬ ((-98 : ℤ) ≤ 5 ∧ (-98 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-98 : ℤ) ∧ (-98 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-98 : ℤ)+x^2=y^3+z^3 :=
  ⟨10, 1, 1, by decide, by decide, by decide, by decide⟩
private theorem exists_n97 (h0 : (-97 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-97 : ℤ)) (h1 : ¬ ((-97 : ℤ) ≤ 5 ∧ (-97 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-97 : ℤ) ∧ (-97 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-97 : ℤ)+x^2=y^3+z^3 :=
  ⟨21, 1, 7, by decide, by decide, by decide, by decide⟩
private theorem exists_n96 (h0 : (-96 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-96 : ℤ)) (h1 : ¬ ((-96 : ℤ) ≤ 5 ∧ (-96 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-96 : ℤ) ∧ (-96 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-96 : ℤ)+x^2=y^3+z^3 :=
  ⟨77, 1, 18, by decide, by decide, by decide, by decide⟩
private theorem exists_n95 (h0 : (-95 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-95 : ℤ)) (h1 : ¬ ((-95 : ℤ) ≤ 5 ∧ (-95 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-95 : ℤ) ∧ (-95 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-95 : ℤ)+x^2=y^3+z^3 :=
  ⟨236, 9, 38, by decide, by decide, by decide, by decide⟩
private theorem exists_n94 (h0 : (-94 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-94 : ℤ)) (h1 : ¬ ((-94 : ℤ) ≤ 5 ∧ (-94 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-94 : ℤ) ∧ (-94 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-94 : ℤ)+x^2=y^3+z^3 :=
  ⟨43, 3, 12, by decide, by decide, by decide, by decide⟩
private theorem exists_n93 (h0 : (-93 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-93 : ℤ)) (h1 : ¬ ((-93 : ℤ) ≤ 5 ∧ (-93 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-93 : ℤ) ∧ (-93 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-93 : ℤ)+x^2=y^3+z^3 :=
  ⟨11, 1, 3, by decide, by decide, by decide, by decide⟩
private theorem exists_n92 (h0 : (-92 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-92 : ℤ)) (h1 : ¬ ((-92 : ℤ) ≤ 5 ∧ (-92 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-92 : ℤ) ∧ (-92 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-92 : ℤ)+x^2=y^3+z^3 :=
  ⟨15, 2, 5, by decide, by decide, by decide, by decide⟩
private theorem exists_n91 (h0 : (-91 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-91 : ℤ)) (h1 : ¬ ((-91 : ℤ) ≤ 5 ∧ (-91 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-91 : ℤ) ∧ (-91 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-91 : ℤ)+x^2=y^3+z^3 :=
  ⟨10, 1, 2, by decide, by decide, by decide, by decide⟩
private theorem exists_n90 (h0 : (-90 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-90 : ℤ)) (h1 : ¬ ((-90 : ℤ) ≤ 5 ∧ (-90 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-90 : ℤ) ∧ (-90 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-90 : ℤ)+x^2=y^3+z^3 :=
  ⟨21, 2, 7, by decide, by decide, by decide, by decide⟩
private theorem exists_n89 (h0 : (-89 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-89 : ℤ)) (h1 : ¬ ((-89 : ℤ) ≤ 5 ∧ (-89 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-89 : ℤ) ∧ (-89 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-89 : ℤ)+x^2=y^3+z^3 :=
  ⟨77, 2, 18, by decide, by decide, by decide, by decide⟩
private theorem exists_n88 (h0 : (-88 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-88 : ℤ)) (h1 : ¬ ((-88 : ℤ) ≤ 5 ∧ (-88 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-88 : ℤ) ∧ (-88 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-88 : ℤ)+x^2=y^3+z^3 :=
  ⟨33, 1, 10, by decide, by decide, by decide, by decide⟩
private theorem exists_n87 (h0 : (-87 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-87 : ℤ)) (h1 : ¬ ((-87 : ℤ) ≤ 5 ∧ (-87 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-87 : ℤ) ∧ (-87 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-87 : ℤ)+x^2=y^3+z^3 :=
  ⟨1076, 4, 105, by decide, by decide, by decide, by decide⟩
private theorem exists_n86 (h0 : (-86 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-86 : ℤ)) (h1 : ¬ ((-86 : ℤ) ≤ 5 ∧ (-86 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-86 : ℤ) ∧ (-86 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-86 : ℤ)+x^2=y^3+z^3 :=
  ⟨11, 2, 3, by decide, by decide, by decide, by decide⟩
private theorem exists_n85 (h0 : (-85 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-85 : ℤ)) (h1 : ¬ ((-85 : ℤ) ≤ 5 ∧ (-85 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-85 : ℤ) ∧ (-85 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-85 : ℤ)+x^2=y^3+z^3 :=
  ⟨29, 3, 9, by decide, by decide, by decide, by decide⟩
private theorem exists_n84 (h0 : (-84 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-84 : ℤ)) (h1 : ¬ ((-84 : ℤ) ≤ 5 ∧ (-84 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-84 : ℤ) ∧ (-84 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-84 : ℤ)+x^2=y^3+z^3 :=
  ⟨10, 2, 2, by decide, by decide, by decide, by decide⟩
private theorem exists_n83 (h0 : (-83 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-83 : ℤ)) (h1 : ¬ ((-83 : ℤ) ≤ 5 ∧ (-83 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-83 : ℤ) ∧ (-83 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-83 : ℤ)+x^2=y^3+z^3 :=
  ⟨44, 5, 12, by decide, by decide, by decide, by decide⟩
private theorem exists_n82 (h0 : (-82 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-82 : ℤ)) (h1 : ¬ ((-82 : ℤ) ≤ 5 ∧ (-82 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-82 : ℤ) ∧ (-82 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-82 : ℤ)+x^2=y^3+z^3 :=
  ⟨63, 8, 15, by decide, by decide, by decide, by decide⟩
private theorem exists_n81 (h0 : (-81 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-81 : ℤ)) (h1 : ¬ ((-81 : ℤ) ≤ 5 ∧ (-81 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-81 : ℤ) ∧ (-81 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-81 : ℤ)+x^2=y^3+z^3 :=
  ⟨33, 2, 10, by decide, by decide, by decide, by decide⟩
private theorem exists_n80 (h0 : (-80 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-80 : ℤ)) (h1 : ¬ ((-80 : ℤ) ≤ 5 ∧ (-80 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-80 : ℤ) ∧ (-80 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-80 : ℤ)+x^2=y^3+z^3 :=
  ⟨48, 3, 13, by decide, by decide, by decide, by decide⟩
private theorem exists_n79 (h0 : (-79 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-79 : ℤ)) (h1 : ¬ ((-79 : ℤ) ≤ 5 ∧ (-79 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-79 : ℤ) ∧ (-79 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-79 : ℤ)+x^2=y^3+z^3 :=
  absurd ⟨by decide, by decide⟩ h1
private theorem exists_n78 (h0 : (-78 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-78 : ℤ)) (h1 : ¬ ((-78 : ℤ) ≤ 5 ∧ (-78 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-78 : ℤ) ∧ (-78 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-78 : ℤ)+x^2=y^3+z^3 :=
  ⟨302, 1, 45, by decide, by decide, by decide, by decide⟩
private theorem exists_n77 (h0 : (-77 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-77 : ℤ)) (h1 : ¬ ((-77 : ℤ) ≤ 5 ∧ (-77 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-77 : ℤ) ∧ (-77 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-77 : ℤ)+x^2=y^3+z^3 :=
  ⟨22, 4, 7, by decide, by decide, by decide, by decide⟩
private theorem exists_n76 (h0 : (-76 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-76 : ℤ)) (h1 : ¬ ((-76 : ℤ) ≤ 5 ∧ (-76 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-76 : ℤ) ∧ (-76 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-76 : ℤ)+x^2=y^3+z^3 :=
  ⟨106, 8, 22, by decide, by decide, by decide, by decide⟩
private theorem exists_n75 (h0 : (-75 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-75 : ℤ)) (h1 : ¬ ((-75 : ℤ) ≤ 5 ∧ (-75 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-75 : ℤ) ∧ (-75 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-75 : ℤ)+x^2=y^3+z^3 :=
  ⟨70, 9, 16, by decide, by decide, by decide, by decide⟩
private theorem exists_n74 (h0 : (-74 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-74 : ℤ)) (h1 : ¬ ((-74 : ℤ) ≤ 5 ∧ (-74 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-74 : ℤ) ∧ (-74 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-74 : ℤ)+x^2=y^3+z^3 :=
  ⟨926, 3, 95, by decide, by decide, by decide, by decide⟩
private theorem exists_n73 (h0 : (-73 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-73 : ℤ)) (h1 : ¬ ((-73 : ℤ) ≤ 5 ∧ (-73 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-73 : ℤ) ∧ (-73 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-73 : ℤ)+x^2=y^3+z^3 :=
  ⟨15, 3, 5, by decide, by decide, by decide, by decide⟩
private theorem exists_n72 (h0 : (-72 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-72 : ℤ)) (h1 : ¬ ((-72 : ℤ) ≤ 5 ∧ (-72 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-72 : ℤ) ∧ (-72 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-72 : ℤ)+x^2=y^3+z^3 :=
  ⟨9, 1, 2, by decide, by decide, by decide, by decide⟩
private theorem exists_n71 (h0 : (-71 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-71 : ℤ)) (h1 : ¬ ((-71 : ℤ) ≤ 5 ∧ (-71 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-71 : ℤ) ∧ (-71 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-71 : ℤ)+x^2=y^3+z^3 :=
  ⟨302, 2, 45, by decide, by decide, by decide, by decide⟩
private theorem exists_n70 (h0 : (-70 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-70 : ℤ)) (h1 : ¬ ((-70 : ℤ) ≤ 5 ∧ (-70 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-70 : ℤ) ∧ (-70 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-70 : ℤ)+x^2=y^3+z^3 :=
  ⟨14, 1, 5, by decide, by decide, by decide, by decide⟩
private theorem exists_n69 (h0 : (-69 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-69 : ℤ)) (h1 : ¬ ((-69 : ℤ) ≤ 5 ∧ (-69 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-69 : ℤ) ∧ (-69 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-69 : ℤ)+x^2=y^3+z^3 :=
  ⟨392, 42, 43, by decide, by decide, by decide, by decide⟩
private theorem exists_n68 (h0 : (-68 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-68 : ℤ)) (h1 : ¬ ((-68 : ℤ) ≤ 5 ∧ (-68 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-68 : ℤ) ∧ (-68 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-68 : ℤ)+x^2=y^3+z^3 :=
  ⟨14, 4, 4, by decide, by decide, by decide, by decide⟩
private theorem exists_n67 (h0 : (-67 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-67 : ℤ)) (h1 : ¬ ((-67 : ℤ) ≤ 5 ∧ (-67 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-67 : ℤ) ∧ (-67 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-67 : ℤ)+x^2=y^3+z^3 :=
  ⟨1874, 1, 152, by decide, by decide, by decide, by decide⟩
private theorem exists_n66 (h0 : (-66 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-66 : ℤ)) (h1 : ¬ ((-66 : ℤ) ≤ 5 ∧ (-66 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-66 : ℤ) ∧ (-66 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-66 : ℤ)+x^2=y^3+z^3 :=
  ⟨25, 6, 7, by decide, by decide, by decide, by decide⟩
private theorem exists_n65 (h0 : (-65 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-65 : ℤ)) (h1 : ¬ ((-65 : ℤ) ≤ 5 ∧ (-65 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-65 : ℤ) ∧ (-65 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-65 : ℤ)+x^2=y^3+z^3 :=
  ⟨9, 2, 2, by decide, by decide, by decide, by decide⟩
private theorem exists_n64 (h0 : (-64 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-64 : ℤ)) (h1 : ¬ ((-64 : ℤ) ≤ 5 ∧ (-64 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-64 : ℤ) ∧ (-64 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-64 : ℤ)+x^2=y^3+z^3 :=
  absurd (show ((2:ℕ):ℤ)^6 ∣ (-64 : ℤ) by decide) (hd 2 (by decide))
private theorem exists_n63 (h0 : (-63 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-63 : ℤ)) (h1 : ¬ ((-63 : ℤ) ≤ 5 ∧ (-63 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-63 : ℤ) ∧ (-63 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-63 : ℤ)+x^2=y^3+z^3 :=
  ⟨24, 1, 8, by decide, by decide, by decide, by decide⟩
private theorem exists_n62 (h0 : (-62 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-62 : ℤ)) (h1 : ¬ ((-62 : ℤ) ≤ 5 ∧ (-62 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-62 : ℤ) ∧ (-62 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-62 : ℤ)+x^2=y^3+z^3 :=
  ⟨8, 1, 1, by decide, by decide, by decide, by decide⟩
private theorem exists_n61 (h0 : (-61 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-61 : ℤ)) (h1 : ¬ ((-61 : ℤ) ≤ 5 ∧ (-61 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-61 : ℤ) ∧ (-61 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-61 : ℤ)+x^2=y^3+z^3 :=
  ⟨23, 5, 7, by decide, by decide, by decide, by decide⟩
private theorem exists_n60 (h0 : (-60 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-60 : ℤ)) (h1 : ¬ ((-60 : ℤ) ≤ 5 ∧ (-60 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-60 : ℤ) ∧ (-60 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-60 : ℤ)+x^2=y^3+z^3 :=
  ⟨1874, 2, 152, by decide, by decide, by decide, by decide⟩
private theorem exists_n59 (h0 : (-59 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-59 : ℤ)) (h1 : ¬ ((-59 : ℤ) ≤ 5 ∧ (-59 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-59 : ℤ) ∧ (-59 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-59 : ℤ)+x^2=y^3+z^3 :=
  ⟨20, 5, 6, by decide, by decide, by decide, by decide⟩
private theorem exists_n58 (h0 : (-58 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-58 : ℤ)) (h1 : ¬ ((-58 : ℤ) ≤ 5 ∧ (-58 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-58 : ℤ) ∧ (-58 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-58 : ℤ)+x^2=y^3+z^3 :=
  ⟨115, 10, 23, by decide, by decide, by decide, by decide⟩
private theorem exists_n57 (h0 : (-57 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-57 : ℤ)) (h1 : ¬ ((-57 : ℤ) ≤ 5 ∧ (-57 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-57 : ℤ) ∧ (-57 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-57 : ℤ)+x^2=y^3+z^3 :=
  ⟨53, 2, 14, by decide, by decide, by decide, by decide⟩
private theorem exists_n56 (h0 : (-56 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-56 : ℤ)) (h1 : ¬ ((-56 : ℤ) ≤ 5 ∧ (-56 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-56 : ℤ) ∧ (-56 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-56 : ℤ)+x^2=y^3+z^3 :=
  ⟨11, 1, 4, by decide, by decide, by decide, by decide⟩
private theorem exists_n55 (h0 : (-55 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-55 : ℤ)) (h1 : ¬ ((-55 : ℤ) ≤ 5 ∧ (-55 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-55 : ℤ) ∧ (-55 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-55 : ℤ)+x^2=y^3+z^3 :=
  ⟨8, 1, 2, by decide, by decide, by decide, by decide⟩
private theorem exists_n54 (h0 : (-54 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-54 : ℤ)) (h1 : ¬ ((-54 : ℤ) ≤ 5 ∧ (-54 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-54 : ℤ) ∧ (-54 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-54 : ℤ)+x^2=y^3+z^3 :=
  ⟨28, 1, 9, by decide, by decide, by decide, by decide⟩
private theorem exists_n53 (h0 : (-53 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-53 : ℤ)) (h1 : ¬ ((-53 : ℤ) ≤ 5 ∧ (-53 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-53 : ℤ) ∧ (-53 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-53 : ℤ)+x^2=y^3+z^3 :=
  ⟨9, 1, 3, by decide, by decide, by decide, by decide⟩
private theorem exists_n52 (h0 : (-52 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-52 : ℤ)) (h1 : ¬ ((-52 : ℤ) ≤ 5 ∧ (-52 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-52 : ℤ) ∧ (-52 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-52 : ℤ)+x^2=y^3+z^3 :=
  ⟨302, 3, 45, by decide, by decide, by decide, by decide⟩
private theorem exists_n51 (h0 : (-51 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-51 : ℤ)) (h1 : ¬ ((-51 : ℤ) ≤ 5 ∧ (-51 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-51 : ℤ) ∧ (-51 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-51 : ℤ)+x^2=y^3+z^3 :=
  ⟨74, 8, 17, by decide, by decide, by decide, by decide⟩
private theorem exists_n50 (h0 : (-50 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-50 : ℤ)) (h1 : ¬ ((-50 : ℤ) ≤ 5 ∧ (-50 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-50 : ℤ) ∧ (-50 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-50 : ℤ)+x^2=y^3+z^3 :=
  ⟨67, 7, 16, by decide, by decide, by decide, by decide⟩
private theorem exists_n49 (h0 : (-49 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-49 : ℤ)) (h1 : ¬ ((-49 : ℤ) ≤ 5 ∧ (-49 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-49 : ℤ) ∧ (-49 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-49 : ℤ)+x^2=y^3+z^3 :=
  ⟨11, 2, 4, by decide, by decide, by decide, by decide⟩
private theorem exists_n48 (h0 : (-48 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-48 : ℤ)) (h1 : ¬ ((-48 : ℤ) ≤ 5 ∧ (-48 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-48 : ℤ) ∧ (-48 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-48 : ℤ)+x^2=y^3+z^3 :=
  ⟨8, 2, 2, by decide, by decide, by decide, by decide⟩
private theorem exists_n47 (h0 : (-47 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-47 : ℤ)) (h1 : ¬ ((-47 : ℤ) ≤ 5 ∧ (-47 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-47 : ℤ) ∧ (-47 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-47 : ℤ)+x^2=y^3+z^3 :=
  ⟨7, 1, 1, by decide, by decide, by decide, by decide⟩
private theorem exists_n46 (h0 : (-46 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-46 : ℤ)) (h1 : ¬ ((-46 : ℤ) ≤ 5 ∧ (-46 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-46 : ℤ) ∧ (-46 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-46 : ℤ)+x^2=y^3+z^3 :=
  ⟨9, 2, 3, by decide, by decide, by decide, by decide⟩
private theorem exists_n45 (h0 : (-45 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-45 : ℤ)) (h1 : ¬ ((-45 : ℤ) ≤ 5 ∧ (-45 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-45 : ℤ) ∧ (-45 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-45 : ℤ)+x^2=y^3+z^3 :=
  ⟨30, 7, 8, by decide, by decide, by decide, by decide⟩
private theorem exists_n44 (h0 : (-44 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-44 : ℤ)) (h1 : ¬ ((-44 : ℤ) ≤ 5 ∧ (-44 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-44 : ℤ) ∧ (-44 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-44 : ℤ)+x^2=y^3+z^3 :=
  ⟨14, 3, 5, by decide, by decide, by decide, by decide⟩
private theorem exists_n43 (h0 : (-43 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-43 : ℤ)) (h1 : ¬ ((-43 : ℤ) ≤ 5 ∧ (-43 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-43 : ℤ) ∧ (-43 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-43 : ℤ)+x^2=y^3+z^3 :=
  ⟨13, 1, 5, by decide, by decide, by decide, by decide⟩
private theorem exists_n42 (h0 : (-42 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-42 : ℤ)) (h1 : ¬ ((-42 : ℤ) ≤ 5 ∧ (-42 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-42 : ℤ) ∧ (-42 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-42 : ℤ)+x^2=y^3+z^3 :=
  ⟨59, 4, 15, by decide, by decide, by decide, by decide⟩
private theorem exists_n41 (h0 : (-41 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-41 : ℤ)) (h1 : ¬ ((-41 : ℤ) ≤ 5 ∧ (-41 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-41 : ℤ) ∧ (-41 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-41 : ℤ)+x^2=y^3+z^3 :=
  ⟨1874, 3, 152, by decide, by decide, by decide, by decide⟩
private theorem exists_n40 (h0 : (-40 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-40 : ℤ)) (h1 : ¬ ((-40 : ℤ) ≤ 5 ∧ (-40 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-40 : ℤ) ∧ (-40 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-40 : ℤ)+x^2=y^3+z^3 :=
  ⟨7, 1, 2, by decide, by decide, by decide, by decide⟩
private theorem exists_n39 (h0 : (-39 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-39 : ℤ)) (h1 : ¬ ((-39 : ℤ) ≤ 5 ∧ (-39 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-39 : ℤ) ∧ (-39 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-39 : ℤ)+x^2=y^3+z^3 :=
  ⟨16, 1, 6, by decide, by decide, by decide, by decide⟩
private theorem exists_n38 (h0 : (-38 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-38 : ℤ)) (h1 : ¬ ((-38 : ℤ) ≤ 5 ∧ (-38 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-38 : ℤ) ∧ (-38 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-38 : ℤ)+x^2=y^3+z^3 :=
  ⟨53, 3, 14, by decide, by decide, by decide, by decide⟩
private theorem exists_n37 (h0 : (-37 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-37 : ℤ)) (h1 : ¬ ((-37 : ℤ) ≤ 5 ∧ (-37 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-37 : ℤ) ∧ (-37 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-37 : ℤ)+x^2=y^3+z^3 :=
  absurd ⟨by decide, by decide⟩ h1
private theorem exists_n36 (h0 : (-36 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-36 : ℤ)) (h1 : ¬ ((-36 : ℤ) ≤ 5 ∧ (-36 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-36 : ℤ) ∧ (-36 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-36 : ℤ)+x^2=y^3+z^3 :=
  ⟨8, 1, 3, by decide, by decide, by decide, by decide⟩
private theorem exists_n35 (h0 : (-35 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-35 : ℤ)) (h1 : ¬ ((-35 : ℤ) ≤ 5 ∧ (-35 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-35 : ℤ) ∧ (-35 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-35 : ℤ)+x^2=y^3+z^3 :=
  ⟨10, 1, 4, by decide, by decide, by decide, by decide⟩
private theorem exists_n34 (h0 : (-34 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-34 : ℤ)) (h1 : ¬ ((-34 : ℤ) ≤ 5 ∧ (-34 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-34 : ℤ) ∧ (-34 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-34 : ℤ)+x^2=y^3+z^3 :=
  ⟨6, 1, 1, by decide, by decide, by decide, by decide⟩
private theorem exists_n33 (h0 : (-33 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-33 : ℤ)) (h1 : ¬ ((-33 : ℤ) ≤ 5 ∧ (-33 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-33 : ℤ) ∧ (-33 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-33 : ℤ)+x^2=y^3+z^3 :=
  ⟨7, 2, 2, by decide, by decide, by decide, by decide⟩
private theorem exists_n32 (h0 : (-32 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-32 : ℤ)) (h1 : ¬ ((-32 : ℤ) ≤ 5 ∧ (-32 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-32 : ℤ) ∧ (-32 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-32 : ℤ)+x^2=y^3+z^3 :=
  ⟨16, 2, 6, by decide, by decide, by decide, by decide⟩
private theorem exists_n31 (h0 : (-31 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-31 : ℤ)) (h1 : ¬ ((-31 : ℤ) ≤ 5 ∧ (-31 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-31 : ℤ) ∧ (-31 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-31 : ℤ)+x^2=y^3+z^3 :=
  ⟨34, 5, 10, by decide, by decide, by decide, by decide⟩
private theorem exists_n30 (h0 : (-30 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-30 : ℤ)) (h1 : ¬ ((-30 : ℤ) ≤ 5 ∧ (-30 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-30 : ℤ) ∧ (-30 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-30 : ℤ)+x^2=y^3+z^3 :=
  ⟨37, 2, 11, by decide, by decide, by decide, by decide⟩
private theorem exists_n29 (h0 : (-29 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-29 : ℤ)) (h1 : ¬ ((-29 : ℤ) ≤ 5 ∧ (-29 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-29 : ℤ) ∧ (-29 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-29 : ℤ)+x^2=y^3+z^3 :=
  ⟨83, 1, 19, by decide, by decide, by decide, by decide⟩
private theorem exists_n28 (h0 : (-28 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-28 : ℤ)) (h1 : ¬ ((-28 : ℤ) ≤ 5 ∧ (-28 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-28 : ℤ) ∧ (-28 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-28 : ℤ)+x^2=y^3+z^3 :=
  ⟨10, 2, 4, by decide, by decide, by decide, by decide⟩
private theorem exists_n27 (h0 : (-27 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-27 : ℤ)) (h1 : ¬ ((-27 : ℤ) ≤ 5 ∧ (-27 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-27 : ℤ) ∧ (-27 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-27 : ℤ)+x^2=y^3+z^3 :=
  ⟨6, 1, 2, by decide, by decide, by decide, by decide⟩
private theorem exists_n26 (h0 : (-26 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-26 : ℤ)) (h1 : ¬ ((-26 : ℤ) ≤ 5 ∧ (-26 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-26 : ℤ) ∧ (-26 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-26 : ℤ)+x^2=y^3+z^3 :=
  ⟨1076, 5, 105, by decide, by decide, by decide, by decide⟩
private theorem exists_n25 (h0 : (-25 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-25 : ℤ)) (h1 : ¬ ((-25 : ℤ) ≤ 5 ∧ (-25 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-25 : ℤ) ∧ (-25 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-25 : ℤ)+x^2=y^3+z^3 :=
  ⟨33, 4, 10, by decide, by decide, by decide, by decide⟩
private theorem exists_n24 (h0 : (-24 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-24 : ℤ)) (h1 : ¬ ((-24 : ℤ) ≤ 5 ∧ (-24 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-24 : ℤ) ∧ (-24 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-24 : ℤ)+x^2=y^3+z^3 :=
  ⟨148, 13, 27, by decide, by decide, by decide, by decide⟩
private theorem exists_n23 (h0 : (-23 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-23 : ℤ)) (h1 : ¬ ((-23 : ℤ) ≤ 5 ∧ (-23 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-23 : ℤ) ∧ (-23 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-23 : ℤ)+x^2=y^3+z^3 :=
  ⟨5, 1, 1, by decide, by decide, by decide, by decide⟩
private theorem exists_n22 (h0 : (-22 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-22 : ℤ)) (h1 : ¬ ((-22 : ℤ) ≤ 5 ∧ (-22 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-22 : ℤ) ∧ (-22 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-22 : ℤ)+x^2=y^3+z^3 :=
  ⟨83, 2, 19, by decide, by decide, by decide, by decide⟩
private theorem exists_n21 (h0 : (-21 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-21 : ℤ)) (h1 : ¬ ((-21 : ℤ) ≤ 5 ∧ (-21 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-21 : ℤ) ∧ (-21 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-21 : ℤ)+x^2=y^3+z^3 :=
  ⟨7, 1, 3, by decide, by decide, by decide, by decide⟩
private theorem exists_n20 (h0 : (-20 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-20 : ℤ)) (h1 : ¬ ((-20 : ℤ) ≤ 5 ∧ (-20 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-20 : ℤ) ∧ (-20 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-20 : ℤ)+x^2=y^3+z^3 :=
  ⟨6, 2, 2, by decide, by decide, by decide, by decide⟩
private theorem exists_n19 (h0 : (-19 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-19 : ℤ)) (h1 : ¬ ((-19 : ℤ) ≤ 5 ∧ (-19 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-19 : ℤ) ∧ (-19 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-19 : ℤ)+x^2=y^3+z^3 :=
  ⟨784, 8, 85, by decide, by decide, by decide, by decide⟩
private theorem exists_n18 (h0 : (-18 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-18 : ℤ)) (h1 : ¬ ((-18 : ℤ) ≤ 5 ∧ (-18 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-18 : ℤ) ∧ (-18 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-18 : ℤ)+x^2=y^3+z^3 :=
  ⟨12, 1, 5, by decide, by decide, by decide, by decide⟩
private theorem exists_n17 (h0 : (-17 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-17 : ℤ)) (h1 : ¬ ((-17 : ℤ) ≤ 5 ∧ (-17 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-17 : ℤ) ∧ (-17 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-17 : ℤ)+x^2=y^3+z^3 :=
  ⟨19, 1, 7, by decide, by decide, by decide, by decide⟩
private theorem exists_n16 (h0 : (-16 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-16 : ℤ)) (h1 : ¬ ((-16 : ℤ) ≤ 5 ∧ (-16 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-16 : ℤ) ∧ (-16 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-16 : ℤ)+x^2=y^3+z^3 :=
  ⟨5, 1, 2, by decide, by decide, by decide, by decide⟩
private theorem exists_n15 (h0 : (-15 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-15 : ℤ)) (h1 : ¬ ((-15 : ℤ) ≤ 5 ∧ (-15 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-15 : ℤ) ∧ (-15 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-15 : ℤ)+x^2=y^3+z^3 :=
  ⟨302, 4, 45, by decide, by decide, by decide, by decide⟩
private theorem exists_n14 (h0 : (-14 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-14 : ℤ)) (h1 : ¬ ((-14 : ℤ) ≤ 5 ∧ (-14 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-14 : ℤ) ∧ (-14 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-14 : ℤ)+x^2=y^3+z^3 :=
  ⟨4, 1, 1, by decide, by decide, by decide, by decide⟩
private theorem exists_n13 (h0 : (-13 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-13 : ℤ)) (h1 : ¬ ((-13 : ℤ) ≤ 5 ∧ (-13 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-13 : ℤ) ∧ (-13 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-13 : ℤ)+x^2=y^3+z^3 :=
  ⟨16, 3, 6, by decide, by decide, by decide, by decide⟩
private theorem exists_n12 (h0 : (-12 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-12 : ℤ)) (h1 : ¬ ((-12 : ℤ) ≤ 5 ∧ (-12 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-12 : ℤ) ∧ (-12 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-12 : ℤ)+x^2=y^3+z^3 :=
  ⟨686, 46, 72, by decide, by decide, by decide, by decide⟩
private theorem exists_n11 (h0 : (-11 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-11 : ℤ)) (h1 : ¬ ((-11 : ℤ) ≤ 5 ∧ (-11 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-11 : ℤ) ∧ (-11 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-11 : ℤ)+x^2=y^3+z^3 :=
  ⟨47, 1, 13, by decide, by decide, by decide, by decide⟩
private theorem exists_n10 (h0 : (-10 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-10 : ℤ)) (h1 : ¬ ((-10 : ℤ) ≤ 5 ∧ (-10 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-10 : ℤ) ∧ (-10 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-10 : ℤ)+x^2=y^3+z^3 :=
  ⟨19, 2, 7, by decide, by decide, by decide, by decide⟩
private theorem exists_n9 (h0 : (-9 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-9 : ℤ)) (h1 : ¬ ((-9 : ℤ) ≤ 5 ∧ (-9 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-9 : ℤ) ∧ (-9 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-9 : ℤ)+x^2=y^3+z^3 :=
  ⟨5, 2, 2, by decide, by decide, by decide, by decide⟩
private theorem exists_n8 (h0 : (-8 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-8 : ℤ)) (h1 : ¬ ((-8 : ℤ) ≤ 5 ∧ (-8 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-8 : ℤ) ∧ (-8 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-8 : ℤ)+x^2=y^3+z^3 :=
  ⟨6, 1, 3, by decide, by decide, by decide, by decide⟩
private theorem exists_n7 (h0 : (-7 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-7 : ℤ)) (h1 : ¬ ((-7 : ℤ) ≤ 5 ∧ (-7 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-7 : ℤ) ∧ (-7 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-7 : ℤ)+x^2=y^3+z^3 :=
  ⟨3, 1, 1, by decide, by decide, by decide, by decide⟩
private theorem exists_n6 (h0 : (-6 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-6 : ℤ)) (h1 : ¬ ((-6 : ℤ) ≤ 5 ∧ (-6 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-6 : ℤ) ∧ (-6 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-6 : ℤ)+x^2=y^3+z^3 :=
  ⟨16, 5, 5, by decide, by decide, by decide, by decide⟩
private theorem exists_n5 (h0 : (-5 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-5 : ℤ)) (h1 : ¬ ((-5 : ℤ) ≤ 5 ∧ (-5 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-5 : ℤ) ∧ (-5 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-5 : ℤ)+x^2=y^3+z^3 :=
  ⟨5152, 43, 298, by decide, by decide, by decide, by decide⟩
private theorem exists_n4 (h0 : (-4 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-4 : ℤ)) (h1 : ¬ ((-4 : ℤ) ≤ 5 ∧ (-4 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-4 : ℤ) ∧ (-4 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-4 : ℤ)+x^2=y^3+z^3 :=
  ⟨47, 2, 13, by decide, by decide, by decide, by decide⟩
private theorem exists_n3 (h0 : (-3 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-3 : ℤ)) (h1 : ¬ ((-3 : ℤ) ≤ 5 ∧ (-3 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-3 : ℤ) ∧ (-3 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-3 : ℤ)+x^2=y^3+z^3 :=
  ⟨83, 3, 19, by decide, by decide, by decide, by decide⟩
private theorem exists_n2 (h0 : (-2 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-2 : ℤ)) (h1 : ¬ ((-2 : ℤ) ≤ 5 ∧ (-2 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-2 : ℤ) ∧ (-2 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-2 : ℤ)+x^2=y^3+z^3 :=
  ⟨2, 1, 1, by decide, by decide, by decide, by decide⟩
private theorem exists_n1 (h0 : (-1 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (-1 : ℤ)) (h1 : ¬ ((-1 : ℤ) ≤ 5 ∧ (-1 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (-1 : ℤ) ∧ (-1 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (-1 : ℤ)+x^2=y^3+z^3 :=
  ⟨6, 2, 3, by decide, by decide, by decide, by decide⟩
private theorem exists_p0 (h0 : (0 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (0 : ℤ)) (h1 : ¬ ((0 : ℤ) ≤ 5 ∧ (0 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (0 : ℤ) ∧ (0 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (0 : ℤ)+x^2=y^3+z^3 :=
  absurd rfl h0
private theorem exists_p1 (h0 : (1 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (1 : ℤ)) (h1 : ¬ ((1 : ℤ) ≤ 5 ∧ (1 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (1 : ℤ) ∧ (1 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (1 : ℤ)+x^2=y^3+z^3 :=
  ⟨1, 1, 1, by decide, by decide, by decide, by decide⟩
private theorem exists_p2 (h0 : (2 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (2 : ℤ)) (h1 : ¬ ((2 : ℤ) ≤ 5 ∧ (2 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (2 : ℤ) ∧ (2 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (2 : ℤ)+x^2=y^3+z^3 :=
  ⟨3703, 107, 232, by decide, by decide, by decide, by decide⟩
private theorem exists_p3 (h0 : (3 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (3 : ℤ)) (h1 : ¬ ((3 : ℤ) ≤ 5 ∧ (3 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (3 : ℤ) ∧ (3 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (3 : ℤ)+x^2=y^3+z^3 :=
  ⟨5, 1, 3, by decide, by decide, by decide, by decide⟩
private theorem exists_p4 (h0 : (4 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (4 : ℤ)) (h1 : ¬ ((4 : ℤ) ≤ 5 ∧ (4 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (4 : ℤ) ∧ (4 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (4 : ℤ)+x^2=y^3+z^3 :=
  ⟨43, 5, 12, by decide, by decide, by decide, by decide⟩
private theorem exists_p5 (h0 : (5 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (5 : ℤ)) (h1 : ¬ ((5 : ℤ) ≤ 5 ∧ (5 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (5 : ℤ) ∧ (5 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (5 : ℤ)+x^2=y^3+z^3 :=
  absurd ⟨by decide, by decide⟩ h1
private theorem exists_p6 (h0 : (6 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (6 : ℤ)) (h1 : ¬ ((6 : ℤ) ≤ 5 ∧ (6 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (6 : ℤ) ∧ (6 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (6 : ℤ)+x^2=y^3+z^3 :=
  ⟨386, 5, 53, by decide, by decide, by decide, by decide⟩
private theorem exists_p7 (h0 : (7 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (7 : ℤ)) (h1 : ¬ ((7 : ℤ) ≤ 5 ∧ (7 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (7 : ℤ) ∧ (7 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (7 : ℤ)+x^2=y^3+z^3 :=
  ⟨3, 2, 2, by decide, by decide, by decide, by decide⟩
private theorem exists_p8 (h0 : (8 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (8 : ℤ)) (h1 : ¬ ((8 : ℤ) ≤ 5 ∧ (8 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (8 : ℤ) ∧ (8 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (8 : ℤ)+x^2=y^3+z^3 :=
  ⟨1, 1, 2, by decide, by decide, by decide, by decide⟩
private theorem exists_p9 (h0 : (9 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (9 : ℤ)) (h1 : ¬ ((9 : ℤ) ≤ 5 ∧ (9 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (9 : ℤ) ∧ (9 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (9 : ℤ)+x^2=y^3+z^3 :=
  ⟨19, 3, 7, by decide, by decide, by decide, by decide⟩
private theorem exists_p10 (h0 : (10 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (10 : ℤ)) (h1 : ¬ ((10 : ℤ) ≤ 5 ∧ (10 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (10 : ℤ) ∧ (10 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (10 : ℤ)+x^2=y^3+z^3 :=
  ⟨5, 2, 3, by decide, by decide, by decide, by decide⟩
private theorem exists_p11 (h0 : (11 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (11 : ℤ)) (h1 : ¬ ((11 : ℤ) ≤ 5 ∧ (11 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (11 : ℤ) ∧ (11 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (11 : ℤ)+x^2=y^3+z^3 :=
  ⟨384, 19, 52, by decide, by decide, by decide, by decide⟩
private theorem exists_p12 (h0 : (12 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (12 : ℤ)) (h1 : ¬ ((12 : ℤ) ≤ 5 ∧ (12 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (12 : ℤ) ∧ (12 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (12 : ℤ)+x^2=y^3+z^3 :=
  ⟨4, 1, 3, by decide, by decide, by decide, by decide⟩
private theorem exists_p13 (h0 : (13 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (13 : ℤ)) (h1 : ¬ ((13 : ℤ) ≤ 5 ∧ (13 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (13 : ℤ) ∧ (13 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (13 : ℤ)+x^2=y^3+z^3 :=
  ⟨29, 5, 9, by decide, by decide, by decide, by decide⟩
private theorem exists_p14 (h0 : (14 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (14 : ℤ)) (h1 : ¬ ((14 : ℤ) ≤ 5 ∧ (14 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (14 : ℤ) ∧ (14 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (14 : ℤ)+x^2=y^3+z^3 :=
  ⟨70, 1, 17, by decide, by decide, by decide, by decide⟩
private theorem exists_p15 (h0 : (15 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (15 : ℤ)) (h1 : ¬ ((15 : ℤ) ≤ 5 ∧ (15 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (15 : ℤ) ∧ (15 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (15 : ℤ)+x^2=y^3+z^3 :=
  ⟨1, 2, 2, by decide, by decide, by decide, by decide⟩
private theorem exists_p16 (h0 : (16 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (16 : ℤ)) (h1 : ¬ ((16 : ℤ) ≤ 5 ∧ (16 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (16 : ℤ) ∧ (16 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (16 : ℤ)+x^2=y^3+z^3 :=
  ⟨7, 1, 4, by decide, by decide, by decide, by decide⟩
private theorem exists_p17 (h0 : (17 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (17 : ℤ)) (h1 : ¬ ((17 : ℤ) ≤ 5 ∧ (17 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (17 : ℤ) ∧ (17 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (17 : ℤ)+x^2=y^3+z^3 :=
  ⟨18, 5, 6, by decide, by decide, by decide, by decide⟩
private theorem exists_p18 (h0 : (18 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (18 : ℤ)) (h1 : ¬ ((18 : ℤ) ≤ 5 ∧ (18 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (18 : ℤ) ∧ (18 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (18 : ℤ)+x^2=y^3+z^3 :=
  ⟨6, 3, 3, by decide, by decide, by decide, by decide⟩
private theorem exists_p19 (h0 : (19 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (19 : ℤ)) (h1 : ¬ ((19 : ℤ) ≤ 5 ∧ (19 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (19 : ℤ) ∧ (19 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (19 : ℤ)+x^2=y^3+z^3 :=
  ⟨3, 1, 3, by decide, by decide, by decide, by decide⟩
private theorem exists_p20 (h0 : (20 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (20 : ℤ)) (h1 : ¬ ((20 : ℤ) ≤ 5 ∧ (20 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (20 : ℤ) ∧ (20 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (20 : ℤ)+x^2=y^3+z^3 :=
  ⟨18, 1, 7, by decide, by decide, by decide, by decide⟩
private theorem exists_p21 (h0 : (21 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (21 : ℤ)) (h1 : ¬ ((21 : ℤ) ≤ 5 ∧ (21 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (21 : ℤ) ∧ (21 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (21 : ℤ)+x^2=y^3+z^3 :=
  ⟨14, 1, 6, by decide, by decide, by decide, by decide⟩
private theorem exists_p22 (h0 : (22 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (22 : ℤ)) (h1 : ¬ ((22 : ℤ) ≤ 5 ∧ (22 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (22 : ℤ) ∧ (22 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (22 : ℤ)+x^2=y^3+z^3 :=
  ⟨2360, 29, 177, by decide, by decide, by decide, by decide⟩
private theorem exists_p23 (h0 : (23 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (23 : ℤ)) (h1 : ¬ ((23 : ℤ) ≤ 5 ∧ (23 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (23 : ℤ) ∧ (23 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (23 : ℤ)+x^2=y^3+z^3 :=
  ⟨7, 2, 4, by decide, by decide, by decide, by decide⟩
private theorem exists_p24 (h0 : (24 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (24 : ℤ)) (h1 : ¬ ((24 : ℤ) ≤ 5 ∧ (24 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (24 : ℤ) ∧ (24 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (24 : ℤ)+x^2=y^3+z^3 :=
  ⟨2, 1, 3, by decide, by decide, by decide, by decide⟩
private theorem exists_p25 (h0 : (25 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (25 : ℤ)) (h1 : ¬ ((25 : ℤ) ≤ 5 ∧ (25 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (25 : ℤ) ∧ (25 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (25 : ℤ)+x^2=y^3+z^3 :=
  ⟨15, 5, 5, by decide, by decide, by decide, by decide⟩
private theorem exists_p26 (h0 : (26 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (26 : ℤ)) (h1 : ¬ ((26 : ℤ) ≤ 5 ∧ (26 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (26 : ℤ) ∧ (26 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (26 : ℤ)+x^2=y^3+z^3 :=
  ⟨10, 1, 5, by decide, by decide, by decide, by decide⟩
private theorem exists_p27 (h0 : (27 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (27 : ℤ)) (h1 : ¬ ((27 : ℤ) ≤ 5 ∧ (27 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (27 : ℤ) ∧ (27 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (27 : ℤ)+x^2=y^3+z^3 :=
  ⟨1, 1, 3, by decide, by decide, by decide, by decide⟩
private theorem exists_p28 (h0 : (28 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (28 : ℤ)) (h1 : ¬ ((28 : ℤ) ≤ 5 ∧ (28 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (28 : ℤ) ∧ (28 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (28 : ℤ)+x^2=y^3+z^3 :=
  ⟨14, 2, 6, by decide, by decide, by decide, by decide⟩
private theorem exists_p29 (h0 : (29 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (29 : ℤ)) (h1 : ¬ ((29 : ℤ) ≤ 5 ∧ (29 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (29 : ℤ) ∧ (29 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (29 : ℤ)+x^2=y^3+z^3 :=
  ⟨6, 1, 4, by decide, by decide, by decide, by decide⟩
private theorem exists_p30 (h0 : (30 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (30 : ℤ)) (h1 : ¬ ((30 : ℤ) ≤ 5 ∧ (30 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (30 : ℤ) ∧ (30 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (30 : ℤ)+x^2=y^3+z^3 :=
  ⟨23, 6, 7, by decide, by decide, by decide, by decide⟩
private theorem exists_p31 (h0 : (31 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (31 : ℤ)) (h1 : ¬ ((31 : ℤ) ≤ 5 ∧ (31 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (31 : ℤ) ∧ (31 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (31 : ℤ)+x^2=y^3+z^3 :=
  ⟨2, 2, 3, by decide, by decide, by decide, by decide⟩
private theorem exists_p32 (h0 : (32 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (32 : ℤ)) (h1 : ¬ ((32 : ℤ) ≤ 5 ∧ (32 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (32 : ℤ) ∧ (32 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (32 : ℤ)+x^2=y^3+z^3 :=
  ⟨20, 6, 6, by decide, by decide, by decide, by decide⟩
private theorem exists_p33 (h0 : (33 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (33 : ℤ)) (h1 : ¬ ((33 : ℤ) ≤ 5 ∧ (33 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (33 : ℤ) ∧ (33 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (33 : ℤ)+x^2=y^3+z^3 :=
  ⟨10, 2, 5, by decide, by decide, by decide, by decide⟩
private theorem exists_p34 (h0 : (34 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (34 : ℤ)) (h1 : ¬ ((34 : ℤ) ≤ 5 ∧ (34 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (34 : ℤ) ∧ (34 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (34 : ℤ)+x^2=y^3+z^3 :=
  ⟨1, 2, 3, by decide, by decide, by decide, by decide⟩
private theorem exists_p35 (h0 : (35 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (35 : ℤ)) (h1 : ¬ ((35 : ℤ) ≤ 5 ∧ (35 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (35 : ℤ) ∧ (35 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (35 : ℤ)+x^2=y^3+z^3 :=
  ⟨45, 9, 11, by decide, by decide, by decide, by decide⟩
private theorem exists_p36 (h0 : (36 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (36 : ℤ)) (h1 : ¬ ((36 : ℤ) ≤ 5 ∧ (36 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (36 : ℤ) ∧ (36 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (36 : ℤ)+x^2=y^3+z^3 :=
  ⟨36, 1, 11, by decide, by decide, by decide, by decide⟩
private theorem exists_p37 (h0 : (37 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (37 : ℤ)) (h1 : ¬ ((37 : ℤ) ≤ 5 ∧ (37 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (37 : ℤ) ∧ (37 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (37 : ℤ)+x^2=y^3+z^3 :=
  ⟨2373, 93, 169, by decide, by decide, by decide, by decide⟩
private theorem exists_p38 (h0 : (38 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (38 : ℤ)) (h1 : ¬ ((38 : ℤ) ≤ 5 ∧ (38 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (38 : ℤ) ∧ (38 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (38 : ℤ)+x^2=y^3+z^3 :=
  ⟨4, 3, 3, by decide, by decide, by decide, by decide⟩
private theorem exists_p39 (h0 : (39 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (39 : ℤ)) (h1 : ¬ ((39 : ℤ) ≤ 5 ∧ (39 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (39 : ℤ) ∧ (39 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (39 : ℤ)+x^2=y^3+z^3 :=
  ⟨4586, 19, 276, by decide, by decide, by decide, by decide⟩
private theorem exists_p40 (h0 : (40 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (40 : ℤ)) (h1 : ¬ ((40 : ℤ) ≤ 5 ∧ (40 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (40 : ℤ) ∧ (40 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (40 : ℤ)+x^2=y^3+z^3 :=
  ⟨5, 1, 4, by decide, by decide, by decide, by decide⟩
private theorem exists_p41 (h0 : (41 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (41 : ℤ)) (h1 : ¬ ((41 : ℤ) ≤ 5 ∧ (41 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (41 : ℤ) ∧ (41 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (41 : ℤ)+x^2=y^3+z^3 :=
  ⟨52, 1, 14, by decide, by decide, by decide, by decide⟩
private theorem exists_p42 (h0 : (42 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (42 : ℤ)) (h1 : ¬ ((42 : ℤ) ≤ 5 ∧ (42 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (42 : ℤ) ∧ (42 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (42 : ℤ)+x^2=y^3+z^3 :=
  ⟨7, 3, 4, by decide, by decide, by decide, by decide⟩
private theorem exists_p43 (h0 : (43 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (43 : ℤ)) (h1 : ¬ ((43 : ℤ) ≤ 5 ∧ (43 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (43 : ℤ) ∧ (43 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (43 : ℤ)+x^2=y^3+z^3 :=
  ⟨36, 2, 11, by decide, by decide, by decide, by decide⟩
private theorem exists_p44 (h0 : (44 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (44 : ℤ)) (h1 : ¬ ((44 : ℤ) ≤ 5 ∧ (44 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (44 : ℤ) ∧ (44 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (44 : ℤ)+x^2=y^3+z^3 :=
  ⟨54, 6, 14, by decide, by decide, by decide, by decide⟩
private theorem exists_p45 (h0 : (45 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (45 : ℤ)) (h1 : ¬ ((45 : ℤ) ≤ 5 ∧ (45 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (45 : ℤ) ∧ (45 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (45 : ℤ)+x^2=y^3+z^3 :=
  ⟨9, 1, 5, by decide, by decide, by decide, by decide⟩
private theorem exists_p46 (h0 : (46 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (46 : ℤ)) (h1 : ¬ ((46 : ℤ) ≤ 5 ∧ (46 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (46 : ℤ) ∧ (46 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (46 : ℤ)+x^2=y^3+z^3 :=
  ⟨96, 1, 21, by decide, by decide, by decide, by decide⟩
private theorem exists_p47 (h0 : (47 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (47 : ℤ)) (h1 : ¬ ((47 : ℤ) ≤ 5 ∧ (47 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (47 : ℤ) ∧ (47 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (47 : ℤ)+x^2=y^3+z^3 :=
  ⟨5, 2, 4, by decide, by decide, by decide, by decide⟩
private theorem exists_p48 (h0 : (48 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (48 : ℤ)) (h1 : ¬ ((48 : ℤ) ≤ 5 ∧ (48 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (48 : ℤ) ∧ (48 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (48 : ℤ)+x^2=y^3+z^3 :=
  ⟨13, 1, 6, by decide, by decide, by decide, by decide⟩
private theorem exists_p49 (h0 : (49 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (49 : ℤ)) (h1 : ¬ ((49 : ℤ) ≤ 5 ∧ (49 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (49 : ℤ) ∧ (49 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (49 : ℤ)+x^2=y^3+z^3 :=
  ⟨4, 1, 4, by decide, by decide, by decide, by decide⟩
private theorem exists_p50 (h0 : (50 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (50 : ℤ)) (h1 : ¬ ((50 : ℤ) ≤ 5 ∧ (50 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (50 : ℤ) ∧ (50 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (50 : ℤ)+x^2=y^3+z^3 :=
  ⟨524, 1, 65, by decide, by decide, by decide, by decide⟩
private theorem exists_p51 (h0 : (51 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (51 : ℤ)) (h1 : ¬ ((51 : ℤ) ≤ 5 ∧ (51 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (51 : ℤ) ∧ (51 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (51 : ℤ)+x^2=y^3+z^3 :=
  ⟨385, 25, 51, by decide, by decide, by decide, by decide⟩
private theorem exists_p52 (h0 : (52 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (52 : ℤ)) (h1 : ¬ ((52 : ℤ) ≤ 5 ∧ (52 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (52 : ℤ) ∧ (52 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (52 : ℤ)+x^2=y^3+z^3 :=
  ⟨9, 2, 5, by decide, by decide, by decide, by decide⟩
private theorem exists_p53 (h0 : (53 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (53 : ℤ)) (h1 : ¬ ((53 : ℤ) ≤ 5 ∧ (53 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (53 : ℤ) ∧ (53 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (53 : ℤ)+x^2=y^3+z^3 :=
  ⟨96, 2, 21, by decide, by decide, by decide, by decide⟩
private theorem exists_p54 (h0 : (54 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (54 : ℤ)) (h1 : ¬ ((54 : ℤ) ≤ 5 ∧ (54 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (54 : ℤ) ∧ (54 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (54 : ℤ)+x^2=y^3+z^3 :=
  ⟨26, 1, 9, by decide, by decide, by decide, by decide⟩
private theorem exists_p55 (h0 : (55 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (55 : ℤ)) (h1 : ¬ ((55 : ℤ) ≤ 5 ∧ (55 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (55 : ℤ) ∧ (55 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (55 : ℤ)+x^2=y^3+z^3 :=
  ⟨17, 1, 7, by decide, by decide, by decide, by decide⟩
private theorem exists_p56 (h0 : (56 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (56 : ℤ)) (h1 : ¬ ((56 : ℤ) ≤ 5 ∧ (56 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (56 : ℤ) ∧ (56 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (56 : ℤ)+x^2=y^3+z^3 :=
  ⟨3, 1, 4, by decide, by decide, by decide, by decide⟩
private theorem exists_p57 (h0 : (57 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (57 : ℤ)) (h1 : ¬ ((57 : ℤ) ≤ 5 ∧ (57 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (57 : ℤ) ∧ (57 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (57 : ℤ)+x^2=y^3+z^3 :=
  ⟨76, 1, 18, by decide, by decide, by decide, by decide⟩
private theorem exists_p58 (h0 : (58 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (58 : ℤ)) (h1 : ¬ ((58 : ℤ) ≤ 5 ∧ (58 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (58 : ℤ) ∧ (58 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (58 : ℤ)+x^2=y^3+z^3 :=
  ⟨250, 27, 35, by decide, by decide, by decide, by decide⟩
private theorem exists_p59 (h0 : (59 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (59 : ℤ)) (h1 : ¬ ((59 : ℤ) ≤ 5 ∧ (59 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (59 : ℤ) ∧ (59 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (59 : ℤ)+x^2=y^3+z^3 :=
  ⟨992, 24, 99, by decide, by decide, by decide, by decide⟩
private theorem exists_p60 (h0 : (60 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (60 : ℤ)) (h1 : ¬ ((60 : ℤ) ≤ 5 ∧ (60 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (60 : ℤ) ∧ (60 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (60 : ℤ)+x^2=y^3+z^3 :=
  ⟨53, 5, 14, by decide, by decide, by decide, by decide⟩
private theorem exists_p61 (h0 : (61 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (61 : ℤ)) (h1 : ¬ ((61 : ℤ) ≤ 5 ∧ (61 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (61 : ℤ) ∧ (61 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (61 : ℤ)+x^2=y^3+z^3 :=
  ⟨2, 1, 4, by decide, by decide, by decide, by decide⟩
private theorem exists_p62 (h0 : (62 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (62 : ℤ)) (h1 : ¬ ((62 : ℤ) ≤ 5 ∧ (62 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (62 : ℤ) ∧ (62 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (62 : ℤ)+x^2=y^3+z^3 :=
  ⟨8, 1, 5, by decide, by decide, by decide, by decide⟩
private theorem exists_p63 (h0 : (63 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (63 : ℤ)) (h1 : ¬ ((63 : ℤ) ≤ 5 ∧ (63 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (63 : ℤ) ∧ (63 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (63 : ℤ)+x^2=y^3+z^3 :=
  ⟨3, 2, 4, by decide, by decide, by decide, by decide⟩
private theorem exists_p64 (h0 : (64 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (64 : ℤ)) (h1 : ¬ ((64 : ℤ) ≤ 5 ∧ (64 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (64 : ℤ) ∧ (64 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (64 : ℤ)+x^2=y^3+z^3 :=
  absurd (show ((2:ℕ):ℤ)^6 ∣ (64 : ℤ) by decide) (hd 2 (by decide))
private theorem exists_p65 (h0 : (65 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (65 : ℤ)) (h1 : ¬ ((65 : ℤ) ≤ 5 ∧ (65 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (65 : ℤ) ∧ (65 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (65 : ℤ)+x^2=y^3+z^3 :=
  ⟨1076, 6, 105, by decide, by decide, by decide, by decide⟩
private theorem exists_p66 (h0 : (66 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (66 : ℤ)) (h1 : ¬ ((66 : ℤ) ≤ 5 ∧ (66 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (66 : ℤ) ∧ (66 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (66 : ℤ)+x^2=y^3+z^3 :=
  ⟨5, 3, 4, by decide, by decide, by decide, by decide⟩
private theorem exists_p67 (h0 : (67 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (67 : ℤ)) (h1 : ¬ ((67 : ℤ) ≤ 5 ∧ (67 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (67 : ℤ) ∧ (67 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (67 : ℤ)+x^2=y^3+z^3 :=
  ⟨52, 3, 14, by decide, by decide, by decide, by decide⟩
private theorem exists_p68 (h0 : (68 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (68 : ℤ)) (h1 : ¬ ((68 : ℤ) ≤ 5 ∧ (68 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (68 : ℤ) ∧ (68 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (68 : ℤ)+x^2=y^3+z^3 :=
  ⟨110, 1, 23, by decide, by decide, by decide, by decide⟩
private theorem exists_p69 (h0 : (69 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (69 : ℤ)) (h1 : ¬ ((69 : ℤ) ≤ 5 ∧ (69 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (69 : ℤ) ∧ (69 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (69 : ℤ)+x^2=y^3+z^3 :=
  ⟨8, 2, 5, by decide, by decide, by decide, by decide⟩
private theorem exists_p70 (h0 : (70 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (70 : ℤ)) (h1 : ¬ ((70 : ℤ) ≤ 5 ∧ (70 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (70 : ℤ) ∧ (70 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (70 : ℤ)+x^2=y^3+z^3 :=
  ⟨28, 5, 9, by decide, by decide, by decide, by decide⟩
private theorem exists_p71 (h0 : (71 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (71 : ℤ)) (h1 : ¬ ((71 : ℤ) ≤ 5 ∧ (71 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (71 : ℤ) ∧ (71 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (71 : ℤ)+x^2=y^3+z^3 :=
  ⟨1, 2, 4, by decide, by decide, by decide, by decide⟩
private theorem exists_p72 (h0 : (72 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (72 : ℤ)) (h1 : ¬ ((72 : ℤ) ≤ 5 ∧ (72 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (72 : ℤ) ∧ (72 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (72 : ℤ)+x^2=y^3+z^3 :=
  ⟨21, 1, 8, by decide, by decide, by decide, by decide⟩
private theorem exists_p73 (h0 : (73 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (73 : ℤ)) (h1 : ¬ ((73 : ℤ) ≤ 5 ∧ (73 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (73 : ℤ) ∧ (73 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (73 : ℤ)+x^2=y^3+z^3 :=
  ⟨12, 1, 6, by decide, by decide, by decide, by decide⟩
private theorem exists_p74 (h0 : (74 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (74 : ℤ)) (h1 : ¬ ((74 : ℤ) ≤ 5 ∧ (74 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (74 : ℤ) ∧ (74 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (74 : ℤ)+x^2=y^3+z^3 :=
  ⟨13, 3, 6, by decide, by decide, by decide, by decide⟩
private theorem exists_p75 (h0 : (75 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (75 : ℤ)) (h1 : ¬ ((75 : ℤ) ≤ 5 ∧ (75 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (75 : ℤ) ∧ (75 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (75 : ℤ)+x^2=y^3+z^3 :=
  ⟨985, 1, 99, by decide, by decide, by decide, by decide⟩
private theorem exists_p76 (h0 : (76 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (76 : ℤ)) (h1 : ¬ ((76 : ℤ) ≤ 5 ∧ (76 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (76 : ℤ) ∧ (76 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (76 : ℤ)+x^2=y^3+z^3 :=
  ⟨524, 3, 65, by decide, by decide, by decide, by decide⟩
private theorem exists_p77 (h0 : (77 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (77 : ℤ)) (h1 : ¬ ((77 : ℤ) ≤ 5 ∧ (77 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (77 : ℤ) ∧ (77 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (77 : ℤ)+x^2=y^3+z^3 :=
  ⟨7, 1, 5, by decide, by decide, by decide, by decide⟩
private theorem exists_p78 (h0 : (78 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (78 : ℤ)) (h1 : ¬ ((78 : ℤ) ≤ 5 ∧ (78 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (78 : ℤ) ∧ (78 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (78 : ℤ)+x^2=y^3+z^3 :=
  ⟨173, 6, 31, by decide, by decide, by decide, by decide⟩
private theorem exists_p79 (h0 : (79 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (79 : ℤ)) (h1 : ¬ ((79 : ℤ) ≤ 5 ∧ (79 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (79 : ℤ) ∧ (79 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (79 : ℤ)+x^2=y^3+z^3 :=
  ⟨21, 2, 8, by decide, by decide, by decide, by decide⟩
private theorem exists_p80 (h0 : (80 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (80 : ℤ)) (h1 : ¬ ((80 : ℤ) ≤ 5 ∧ (80 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (80 : ℤ) ∧ (80 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (80 : ℤ)+x^2=y^3+z^3 :=
  ⟨89, 1, 20, by decide, by decide, by decide, by decide⟩
private theorem exists_p81 (h0 : (81 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (81 : ℤ)) (h1 : ¬ ((81 : ℤ) ≤ 5 ∧ (81 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (81 : ℤ) ∧ (81 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (81 : ℤ)+x^2=y^3+z^3 :=
  absurd ⟨by decide, by decide⟩ h2
private theorem exists_p82 (h0 : (82 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (82 : ℤ)) (h1 : ¬ ((82 : ℤ) ≤ 5 ∧ (82 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (82 : ℤ) ∧ (82 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (82 : ℤ)+x^2=y^3+z^3 :=
  ⟨46, 1, 13, by decide, by decide, by decide, by decide⟩
private theorem exists_p83 (h0 : (83 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (83 : ℤ)) (h1 : ¬ ((83 : ℤ) ≤ 5 ∧ (83 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (83 : ℤ) ∧ (83 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (83 : ℤ)+x^2=y^3+z^3 :=
  ⟨76, 3, 18, by decide, by decide, by decide, by decide⟩
private theorem exists_p84 (h0 : (84 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (84 : ℤ)) (h1 : ¬ ((84 : ℤ) ≤ 5 ∧ (84 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (84 : ℤ) ∧ (84 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (84 : ℤ)+x^2=y^3+z^3 :=
  ⟨140, 1, 27, by decide, by decide, by decide, by decide⟩
private theorem exists_p85 (h0 : (85 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (85 : ℤ)) (h1 : ¬ ((85 : ℤ) ≤ 5 ∧ (85 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (85 : ℤ) ∧ (85 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (85 : ℤ)+x^2=y^3+z^3 :=
  ⟨16, 5, 6, by decide, by decide, by decide, by decide⟩
private theorem exists_p86 (h0 : (86 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (86 : ℤ)) (h1 : ¬ ((86 : ℤ) ≤ 5 ∧ (86 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (86 : ℤ) ∧ (86 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (86 : ℤ)+x^2=y^3+z^3 :=
  ⟨2707, 63, 192, by decide, by decide, by decide, by decide⟩
private theorem exists_p87 (h0 : (87 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (87 : ℤ)) (h1 : ¬ ((87 : ℤ) ≤ 5 ∧ (87 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (87 : ℤ) ∧ (87 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (87 : ℤ)+x^2=y^3+z^3 :=
  ⟨89, 2, 20, by decide, by decide, by decide, by decide⟩
private theorem exists_p88 (h0 : (88 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (88 : ℤ)) (h1 : ¬ ((88 : ℤ) ≤ 5 ∧ (88 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (88 : ℤ) ∧ (88 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (88 : ℤ)+x^2=y^3+z^3 :=
  ⟨16, 1, 7, by decide, by decide, by decide, by decide⟩
private theorem exists_p89 (h0 : (89 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (89 : ℤ)) (h1 : ¬ ((89 : ℤ) ≤ 5 ∧ (89 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (89 : ℤ) ∧ (89 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (89 : ℤ)+x^2=y^3+z^3 :=
  ⟨46, 2, 13, by decide, by decide, by decide, by decide⟩
private theorem exists_p90 (h0 : (90 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (90 : ℤ)) (h1 : ¬ ((90 : ℤ) ≤ 5 ∧ (90 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (90 : ℤ) ∧ (90 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (90 : ℤ)+x^2=y^3+z^3 :=
  ⟨6, 1, 5, by decide, by decide, by decide, by decide⟩
private theorem exists_p91 (h0 : (91 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (91 : ℤ)) (h1 : ¬ ((91 : ℤ) ≤ 5 ∧ (91 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (91 : ℤ) ∧ (91 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (91 : ℤ)+x^2=y^3+z^3 :=
  ⟨140, 2, 27, by decide, by decide, by decide, by decide⟩
private theorem exists_p92 (h0 : (92 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (92 : ℤ)) (h1 : ¬ ((92 : ℤ) ≤ 5 ∧ (92 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (92 : ℤ) ∧ (92 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (92 : ℤ)+x^2=y^3+z^3 :=
  ⟨6, 4, 4, by decide, by decide, by decide, by decide⟩
private theorem exists_p93 (h0 : (93 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (93 : ℤ)) (h1 : ¬ ((93 : ℤ) ≤ 5 ∧ (93 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (93 : ℤ) ∧ (93 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (93 : ℤ)+x^2=y^3+z^3 :=
  ⟨1094, 34, 105, by decide, by decide, by decide, by decide⟩
private theorem exists_p94 (h0 : (94 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (94 : ℤ)) (h1 : ¬ ((94 : ℤ) ≤ 5 ∧ (94 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (94 : ℤ) ∧ (94 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (94 : ℤ)+x^2=y^3+z^3 :=
  ⟨110, 3, 23, by decide, by decide, by decide, by decide⟩
private theorem exists_p95 (h0 : (95 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (95 : ℤ)) (h1 : ¬ ((95 : ℤ) ≤ 5 ∧ (95 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (95 : ℤ) ∧ (95 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (95 : ℤ)+x^2=y^3+z^3 :=
  ⟨16, 2, 7, by decide, by decide, by decide, by decide⟩
private theorem exists_p96 (h0 : (96 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (96 : ℤ)) (h1 : ¬ ((96 : ℤ) ≤ 5 ∧ (96 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (96 : ℤ) ∧ (96 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (96 : ℤ)+x^2=y^3+z^3 :=
  ⟨11, 1, 6, by decide, by decide, by decide, by decide⟩
private theorem exists_p97 (h0 : (97 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (97 : ℤ)) (h1 : ¬ ((97 : ℤ) ≤ 5 ∧ (97 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (97 : ℤ) ∧ (97 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (97 : ℤ)+x^2=y^3+z^3 :=
  ⟨6, 2, 5, by decide, by decide, by decide, by decide⟩
private theorem exists_p98 (h0 : (98 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (98 : ℤ)) (h1 : ¬ ((98 : ℤ) ≤ 5 ∧ (98 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (98 : ℤ) ∧ (98 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (98 : ℤ)+x^2=y^3+z^3 :=
  ⟨21, 3, 8, by decide, by decide, by decide, by decide⟩
private theorem exists_p99 (h0 : (99 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (99 : ℤ)) (h1 : ¬ ((99 : ℤ) ≤ 5 ∧ (99 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (99 : ℤ) ∧ (99 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (99 : ℤ)+x^2=y^3+z^3 :=
  ⟨12, 3, 6, by decide, by decide, by decide, by decide⟩
private theorem exists_p100 (h0 : (100 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (100 : ℤ)) (h1 : ¬ ((100 : ℤ) ≤ 5 ∧ (100 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (100 : ℤ) ∧ (100 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (100 : ℤ)+x^2=y^3+z^3 :=
  ⟨131, 20, 21, by decide, by decide, by decide, by decide⟩
private theorem exists_p101 (h0 : (101 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (101 : ℤ)) (h1 : ¬ ((101 : ℤ) ≤ 5 ∧ (101 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (101 : ℤ) ∧ (101 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (101 : ℤ)+x^2=y^3+z^3 :=
  ⟨5, 1, 5, by decide, by decide, by decide, by decide⟩
private theorem exists_p102 (h0 : (102 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (102 : ℤ)) (h1 : ¬ ((102 : ℤ) ≤ 5 ∧ (102 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (102 : ℤ) ∧ (102 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (102 : ℤ)+x^2=y^3+z^3 :=
  ⟨4549, 199, 234, by decide, by decide, by decide, by decide⟩
private theorem exists_p103 (h0 : (103 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (103 : ℤ)) (h1 : ¬ ((103 : ℤ) ≤ 5 ∧ (103 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (103 : ℤ) ∧ (103 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (103 : ℤ)+x^2=y^3+z^3 :=
  ⟨11, 2, 6, by decide, by decide, by decide, by decide⟩
private theorem exists_p104 (h0 : (104 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (104 : ℤ)) (h1 : ¬ ((104 : ℤ) ≤ 5 ∧ (104 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (104 : ℤ) ∧ (104 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (104 : ℤ)+x^2=y^3+z^3 :=
  ⟨52, 4, 14, by decide, by decide, by decide, by decide⟩
private theorem exists_p105 (h0 : (105 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (105 : ℤ)) (h1 : ¬ ((105 : ℤ) ≤ 5 ∧ (105 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (105 : ℤ) ∧ (105 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (105 : ℤ)+x^2=y^3+z^3 :=
  ⟨25, 1, 9, by decide, by decide, by decide, by decide⟩
private theorem exists_p106 (h0 : (106 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (106 : ℤ)) (h1 : ¬ ((106 : ℤ) ≤ 5 ∧ (106 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (106 : ℤ) ∧ (106 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (106 : ℤ)+x^2=y^3+z^3 :=
  ⟨89, 3, 20, by decide, by decide, by decide, by decide⟩
private theorem exists_p107 (h0 : (107 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (107 : ℤ)) (h1 : ¬ ((107 : ℤ) ≤ 5 ∧ (107 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (107 : ℤ) ∧ (107 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (107 : ℤ)+x^2=y^3+z^3 :=
  ⟨35, 1, 11, by decide, by decide, by decide, by decide⟩
private theorem exists_p108 (h0 : (108 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (108 : ℤ)) (h1 : ¬ ((108 : ℤ) ≤ 5 ∧ (108 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (108 : ℤ) ∧ (108 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (108 : ℤ)+x^2=y^3+z^3 :=
  ⟨1710, 1, 143, by decide, by decide, by decide, by decide⟩
private theorem exists_p109 (h0 : (109 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (109 : ℤ)) (h1 : ¬ ((109 : ℤ) ≤ 5 ∧ (109 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (109 : ℤ) ∧ (109 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (109 : ℤ)+x^2=y^3+z^3 :=
  ⟨96, 4, 21, by decide, by decide, by decide, by decide⟩
private theorem exists_p110 (h0 : (110 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (110 : ℤ)) (h1 : ¬ ((110 : ℤ) ≤ 5 ∧ (110 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (110 : ℤ) ∧ (110 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (110 : ℤ)+x^2=y^3+z^3 :=
  ⟨4, 1, 5, by decide, by decide, by decide, by decide⟩
private theorem exists_p111 (h0 : (111 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (111 : ℤ)) (h1 : ¬ ((111 : ℤ) ≤ 5 ∧ (111 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (111 : ℤ) ∧ (111 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (111 : ℤ)+x^2=y^3+z^3 :=
  ⟨13, 4, 6, by decide, by decide, by decide, by decide⟩
private theorem exists_p112 (h0 : (112 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (112 : ℤ)) (h1 : ¬ ((112 : ℤ) ≤ 5 ∧ (112 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (112 : ℤ) ∧ (112 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (112 : ℤ)+x^2=y^3+z^3 :=
  ⟨25, 2, 9, by decide, by decide, by decide, by decide⟩
private theorem exists_p113 (h0 : (113 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (113 : ℤ)) (h1 : ¬ ((113 : ℤ) ≤ 5 ∧ (113 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (113 : ℤ) ∧ (113 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (113 : ℤ)+x^2=y^3+z^3 :=
  ⟨20, 1, 8, by decide, by decide, by decide, by decide⟩
private theorem exists_p114 (h0 : (114 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (114 : ℤ)) (h1 : ¬ ((114 : ℤ) ≤ 5 ∧ (114 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (114 : ℤ) ∧ (114 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (114 : ℤ)+x^2=y^3+z^3 :=
  ⟨35, 2, 11, by decide, by decide, by decide, by decide⟩
private theorem exists_p115 (h0 : (115 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (115 : ℤ)) (h1 : ¬ ((115 : ℤ) ≤ 5 ∧ (115 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (115 : ℤ) ∧ (115 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (115 : ℤ)+x^2=y^3+z^3 :=
  ⟨1710, 2, 143, by decide, by decide, by decide, by decide⟩
private theorem exists_p116 (h0 : (116 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (116 : ℤ)) (h1 : ¬ ((116 : ℤ) ≤ 5 ∧ (116 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (116 : ℤ) ∧ (116 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (116 : ℤ)+x^2=y^3+z^3 :=
  ⟨6, 3, 5, by decide, by decide, by decide, by decide⟩
private theorem exists_p117 (h0 : (117 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (117 : ℤ)) (h1 : ¬ ((117 : ℤ) ≤ 5 ∧ (117 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (117 : ℤ) ∧ (117 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (117 : ℤ)+x^2=y^3+z^3 :=
  ⟨3, 1, 5, by decide, by decide, by decide, by decide⟩
private theorem exists_p118 (h0 : (118 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (118 : ℤ)) (h1 : ¬ ((118 : ℤ) ≤ 5 ∧ (118 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (118 : ℤ) ∧ (118 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (118 : ℤ)+x^2=y^3+z^3 :=
  ⟨17, 4, 7, by decide, by decide, by decide, by decide⟩
private theorem exists_p119 (h0 : (119 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (119 : ℤ)) (h1 : ¬ ((119 : ℤ) ≤ 5 ∧ (119 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (119 : ℤ) ∧ (119 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (119 : ℤ)+x^2=y^3+z^3 :=
  ⟨15, 1, 7, by decide, by decide, by decide, by decide⟩
private theorem exists_p120 (h0 : (120 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (120 : ℤ)) (h1 : ¬ ((120 : ℤ) ≤ 5 ∧ (120 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (120 : ℤ) ∧ (120 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (120 : ℤ)+x^2=y^3+z^3 :=
  ⟨20, 2, 8, by decide, by decide, by decide, by decide⟩
private theorem exists_p121 (h0 : (121 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (121 : ℤ)) (h1 : ¬ ((121 : ℤ) ≤ 5 ∧ (121 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (121 : ℤ) ∧ (121 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (121 : ℤ)+x^2=y^3+z^3 :=
  ⟨140, 16, 25, by decide, by decide, by decide, by decide⟩
private theorem exists_p122 (h0 : (122 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (122 : ℤ)) (h1 : ¬ ((122 : ℤ) ≤ 5 ∧ (122 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (122 : ℤ) ∧ (122 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (122 : ℤ)+x^2=y^3+z^3 :=
  ⟨2, 1, 5, by decide, by decide, by decide, by decide⟩
private theorem exists_p123 (h0 : (123 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (123 : ℤ)) (h1 : ¬ ((123 : ℤ) ≤ 5 ∧ (123 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (123 : ℤ) ∧ (123 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (123 : ℤ)+x^2=y^3+z^3 :=
  ⟨208, 8, 35, by decide, by decide, by decide, by decide⟩
private theorem exists_p124 (h0 : (124 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (124 : ℤ)) (h1 : ¬ ((124 : ℤ) ≤ 5 ∧ (124 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (124 : ℤ) ∧ (124 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (124 : ℤ)+x^2=y^3+z^3 :=
  ⟨3, 2, 5, by decide, by decide, by decide, by decide⟩
private theorem exists_p125 (h0 : (125 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (125 : ℤ)) (h1 : ¬ ((125 : ℤ) ≤ 5 ∧ (125 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (125 : ℤ) ∧ (125 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (125 : ℤ)+x^2=y^3+z^3 :=
  ⟨1, 1, 5, by decide, by decide, by decide, by decide⟩
private theorem exists_p126 (h0 : (126 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (126 : ℤ)) (h1 : ¬ ((126 : ℤ) ≤ 5 ∧ (126 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (126 : ℤ) ∧ (126 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (126 : ℤ)+x^2=y^3+z^3 :=
  ⟨15, 2, 7, by decide, by decide, by decide, by decide⟩
private theorem exists_p127 (h0 : (127 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (127 : ℤ)) (h1 : ¬ ((127 : ℤ) ≤ 5 ∧ (127 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (127 : ℤ) ∧ (127 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (127 : ℤ)+x^2=y^3+z^3 :=
  ⟨57, 1, 15, by decide, by decide, by decide, by decide⟩
private theorem exists_p128 (h0 : (128 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (128 : ℤ)) (h1 : ¬ ((128 : ℤ) ≤ 5 ∧ (128 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (128 : ℤ) ∧ (128 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (128 : ℤ)+x^2=y^3+z^3 :=
  absurd (show ((2:ℕ):ℤ)^6 ∣ (128 : ℤ) by decide) (hd 2 (by decide))
private theorem exists_p129 (h0 : (129 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (129 : ℤ)) (h1 : ¬ ((129 : ℤ) ≤ 5 ∧ (129 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (129 : ℤ) ∧ (129 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (129 : ℤ)+x^2=y^3+z^3 :=
  ⟨40, 1, 12, by decide, by decide, by decide, by decide⟩
private theorem exists_p130 (h0 : (130 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (130 : ℤ)) (h1 : ¬ ((130 : ℤ) ≤ 5 ∧ (130 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (130 : ℤ) ∧ (130 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (130 : ℤ)+x^2=y^3+z^3 :=
  ⟨346, 13, 49, by decide, by decide, by decide, by decide⟩
private theorem exists_p131 (h0 : (131 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (131 : ℤ)) (h1 : ¬ ((131 : ℤ) ≤ 5 ∧ (131 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (131 : ℤ) ∧ (131 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (131 : ℤ)+x^2=y^3+z^3 :=
  ⟨25, 3, 9, by decide, by decide, by decide, by decide⟩
private theorem exists_p132 (h0 : (132 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (132 : ℤ)) (h1 : ¬ ((132 : ℤ) ≤ 5 ∧ (132 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (132 : ℤ) ∧ (132 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (132 : ℤ)+x^2=y^3+z^3 :=
  ⟨1, 2, 5, by decide, by decide, by decide, by decide⟩
private theorem exists_p133 (h0 : (133 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (133 : ℤ)) (h1 : ¬ ((133 : ℤ) ≤ 5 ∧ (133 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (133 : ℤ) ∧ (133 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (133 : ℤ)+x^2=y^3+z^3 :=
  ⟨35, 3, 11, by decide, by decide, by decide, by decide⟩
private theorem exists_p134 (h0 : (134 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (134 : ℤ)) (h1 : ¬ ((134 : ℤ) ≤ 5 ∧ (134 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (134 : ℤ) ∧ (134 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (134 : ℤ)+x^2=y^3+z^3 :=
  ⟨57, 2, 15, by decide, by decide, by decide, by decide⟩
private theorem exists_p135 (h0 : (135 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (135 : ℤ)) (h1 : ¬ ((135 : ℤ) ≤ 5 ∧ (135 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (135 : ℤ) ∧ (135 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (135 : ℤ)+x^2=y^3+z^3 :=
  absurd ⟨by decide, by decide⟩ h2
private theorem exists_p136 (h0 : (136 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (136 : ℤ)) (h1 : ¬ ((136 : ℤ) ≤ 5 ∧ (136 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (136 : ℤ) ∧ (136 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (136 : ℤ)+x^2=y^3+z^3 :=
  ⟨9, 1, 6, by decide, by decide, by decide, by decide⟩
private theorem exists_p137 (h0 : (137 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (137 : ℤ)) (h1 : ¬ ((137 : ℤ) ≤ 5 ∧ (137 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (137 : ℤ) ∧ (137 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (137 : ℤ)+x^2=y^3+z^3 :=
  ⟨302, 6, 45, by decide, by decide, by decide, by decide⟩
private theorem exists_p138 (h0 : (138 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (138 : ℤ)) (h1 : ¬ ((138 : ℤ) ≤ 5 ∧ (138 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (138 : ℤ) ∧ (138 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (138 : ℤ)+x^2=y^3+z^3 :=
  ⟨985, 4, 99, by decide, by decide, by decide, by decide⟩
private theorem exists_p139 (h0 : (139 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (139 : ℤ)) (h1 : ¬ ((139 : ℤ) ≤ 5 ∧ (139 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (139 : ℤ) ∧ (139 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (139 : ℤ)+x^2=y^3+z^3 :=
  ⟨20, 3, 8, by decide, by decide, by decide, by decide⟩
private theorem exists_p140 (h0 : (140 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (140 : ℤ)) (h1 : ¬ ((140 : ℤ) ≤ 5 ∧ (140 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (140 : ℤ) ∧ (140 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (140 : ℤ)+x^2=y^3+z^3 :=
  ⟨322, 1, 47, by decide, by decide, by decide, by decide⟩
private theorem exists_p141 (h0 : (141 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (141 : ℤ)) (h1 : ¬ ((141 : ℤ) ≤ 5 ∧ (141 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (141 : ℤ) ∧ (141 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (141 : ℤ)+x^2=y^3+z^3 :=
  ⟨106, 9, 22, by decide, by decide, by decide, by decide⟩
private theorem exists_p142 (h0 : (142 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (142 : ℤ)) (h1 : ¬ ((142 : ℤ) ≤ 5 ∧ (142 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (142 : ℤ) ∧ (142 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (142 : ℤ)+x^2=y^3+z^3 :=
  ⟨3745, 72, 239, by decide, by decide, by decide, by decide⟩
private theorem exists_p143 (h0 : (143 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (143 : ℤ)) (h1 : ¬ ((143 : ℤ) ≤ 5 ∧ (143 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (143 : ℤ) ∧ (143 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (143 : ℤ)+x^2=y^3+z^3 :=
  ⟨9, 2, 6, by decide, by decide, by decide, by decide⟩
private theorem exists_p144 (h0 : (144 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (144 : ℤ)) (h1 : ¬ ((144 : ℤ) ≤ 5 ∧ (144 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (144 : ℤ) ∧ (144 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (144 : ℤ)+x^2=y^3+z^3 :=
  ⟨51, 1, 14, by decide, by decide, by decide, by decide⟩
private theorem exists_p145 (h0 : (145 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (145 : ℤ)) (h1 : ¬ ((145 : ℤ) ≤ 5 ∧ (145 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (145 : ℤ) ∧ (145 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (145 : ℤ)+x^2=y^3+z^3 :=
  ⟨15, 3, 7, by decide, by decide, by decide, by decide⟩
private theorem exists_p146 (h0 : (146 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (146 : ℤ)) (h1 : ¬ ((146 : ℤ) ≤ 5 ∧ (146 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (146 : ℤ) ∧ (146 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (146 : ℤ)+x^2=y^3+z^3 :=
  ⟨84, 7, 19, by decide, by decide, by decide, by decide⟩
private theorem exists_p147 (h0 : (147 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (147 : ℤ)) (h1 : ¬ ((147 : ℤ) ≤ 5 ∧ (147 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (147 : ℤ) ∧ (147 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (147 : ℤ)+x^2=y^3+z^3 :=
  ⟨2723, 1, 195, by decide, by decide, by decide, by decide⟩
private theorem exists_p148 (h0 : (148 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (148 : ℤ)) (h1 : ¬ ((148 : ℤ) ≤ 5 ∧ (148 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (148 : ℤ) ∧ (148 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (148 : ℤ)+x^2=y^3+z^3 :=
  ⟨14, 1, 7, by decide, by decide, by decide, by decide⟩
private theorem exists_p149 (h0 : (149 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (149 : ℤ)) (h1 : ¬ ((149 : ℤ) ≤ 5 ∧ (149 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (149 : ℤ) ∧ (149 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (149 : ℤ)+x^2=y^3+z^3 :=
  ⟨2765, 1, 197, by decide, by decide, by decide, by decide⟩
private theorem exists_p150 (h0 : (150 : ℤ) ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ (150 : ℤ)) (h1 : ¬ ((150 : ℤ) ≤ 5 ∧ (150 : ℤ) % 42 = 5)) (h2 : ¬ (81 ≤ (150 : ℤ) ∧ (150 : ℤ) % 54 = 27)) : ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (150 : ℤ)+x^2=y^3+z^3 :=
  ⟨10, 5, 5, by decide, by decide, by decide, by decide⟩
private theorem exists_block_n150_n136 (m : ℤ) (hlo : (-150 : ℤ) ≤ m) (hhi : m ≤ (-136 : ℤ)) (h0 : m ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ m) (h1 : ¬ (m ≤ 5 ∧ m % 42 = 5)) (h2 : ¬ (81 ≤ m ∧ m % 54 = 27)) :
    ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ m+x^2=y^3+z^3 := by
  interval_cases m
  · exact exists_n150 h0 hd h1 h2
  · exact exists_n149 h0 hd h1 h2
  · exact exists_n148 h0 hd h1 h2
  · exact exists_n147 h0 hd h1 h2
  · exact exists_n146 h0 hd h1 h2
  · exact exists_n145 h0 hd h1 h2
  · exact exists_n144 h0 hd h1 h2
  · exact exists_n143 h0 hd h1 h2
  · exact exists_n142 h0 hd h1 h2
  · exact exists_n141 h0 hd h1 h2
  · exact exists_n140 h0 hd h1 h2
  · exact exists_n139 h0 hd h1 h2
  · exact exists_n138 h0 hd h1 h2
  · exact exists_n137 h0 hd h1 h2
  · exact exists_n136 h0 hd h1 h2
private theorem exists_block_n135_n121 (m : ℤ) (hlo : (-135 : ℤ) ≤ m) (hhi : m ≤ (-121 : ℤ)) (h0 : m ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ m) (h1 : ¬ (m ≤ 5 ∧ m % 42 = 5)) (h2 : ¬ (81 ≤ m ∧ m % 54 = 27)) :
    ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ m+x^2=y^3+z^3 := by
  interval_cases m
  · exact exists_n135 h0 hd h1 h2
  · exact exists_n134 h0 hd h1 h2
  · exact exists_n133 h0 hd h1 h2
  · exact exists_n132 h0 hd h1 h2
  · exact exists_n131 h0 hd h1 h2
  · exact exists_n130 h0 hd h1 h2
  · exact exists_n129 h0 hd h1 h2
  · exact exists_n128 h0 hd h1 h2
  · exact exists_n127 h0 hd h1 h2
  · exact exists_n126 h0 hd h1 h2
  · exact exists_n125 h0 hd h1 h2
  · exact exists_n124 h0 hd h1 h2
  · exact exists_n123 h0 hd h1 h2
  · exact exists_n122 h0 hd h1 h2
  · exact exists_n121 h0 hd h1 h2
private theorem exists_block_n120_n106 (m : ℤ) (hlo : (-120 : ℤ) ≤ m) (hhi : m ≤ (-106 : ℤ)) (h0 : m ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ m) (h1 : ¬ (m ≤ 5 ∧ m % 42 = 5)) (h2 : ¬ (81 ≤ m ∧ m % 54 = 27)) :
    ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ m+x^2=y^3+z^3 := by
  interval_cases m
  · exact exists_n120 h0 hd h1 h2
  · exact exists_n119 h0 hd h1 h2
  · exact exists_n118 h0 hd h1 h2
  · exact exists_n117 h0 hd h1 h2
  · exact exists_n116 h0 hd h1 h2
  · exact exists_n115 h0 hd h1 h2
  · exact exists_n114 h0 hd h1 h2
  · exact exists_n113 h0 hd h1 h2
  · exact exists_n112 h0 hd h1 h2
  · exact exists_n111 h0 hd h1 h2
  · exact exists_n110 h0 hd h1 h2
  · exact exists_n109 h0 hd h1 h2
  · exact exists_n108 h0 hd h1 h2
  · exact exists_n107 h0 hd h1 h2
  · exact exists_n106 h0 hd h1 h2
private theorem exists_block_n105_n91 (m : ℤ) (hlo : (-105 : ℤ) ≤ m) (hhi : m ≤ (-91 : ℤ)) (h0 : m ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ m) (h1 : ¬ (m ≤ 5 ∧ m % 42 = 5)) (h2 : ¬ (81 ≤ m ∧ m % 54 = 27)) :
    ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ m+x^2=y^3+z^3 := by
  interval_cases m
  · exact exists_n105 h0 hd h1 h2
  · exact exists_n104 h0 hd h1 h2
  · exact exists_n103 h0 hd h1 h2
  · exact exists_n102 h0 hd h1 h2
  · exact exists_n101 h0 hd h1 h2
  · exact exists_n100 h0 hd h1 h2
  · exact exists_n99 h0 hd h1 h2
  · exact exists_n98 h0 hd h1 h2
  · exact exists_n97 h0 hd h1 h2
  · exact exists_n96 h0 hd h1 h2
  · exact exists_n95 h0 hd h1 h2
  · exact exists_n94 h0 hd h1 h2
  · exact exists_n93 h0 hd h1 h2
  · exact exists_n92 h0 hd h1 h2
  · exact exists_n91 h0 hd h1 h2
private theorem exists_block_n90_n76 (m : ℤ) (hlo : (-90 : ℤ) ≤ m) (hhi : m ≤ (-76 : ℤ)) (h0 : m ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ m) (h1 : ¬ (m ≤ 5 ∧ m % 42 = 5)) (h2 : ¬ (81 ≤ m ∧ m % 54 = 27)) :
    ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ m+x^2=y^3+z^3 := by
  interval_cases m
  · exact exists_n90 h0 hd h1 h2
  · exact exists_n89 h0 hd h1 h2
  · exact exists_n88 h0 hd h1 h2
  · exact exists_n87 h0 hd h1 h2
  · exact exists_n86 h0 hd h1 h2
  · exact exists_n85 h0 hd h1 h2
  · exact exists_n84 h0 hd h1 h2
  · exact exists_n83 h0 hd h1 h2
  · exact exists_n82 h0 hd h1 h2
  · exact exists_n81 h0 hd h1 h2
  · exact exists_n80 h0 hd h1 h2
  · exact exists_n79 h0 hd h1 h2
  · exact exists_n78 h0 hd h1 h2
  · exact exists_n77 h0 hd h1 h2
  · exact exists_n76 h0 hd h1 h2
private theorem exists_block_n75_n61 (m : ℤ) (hlo : (-75 : ℤ) ≤ m) (hhi : m ≤ (-61 : ℤ)) (h0 : m ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ m) (h1 : ¬ (m ≤ 5 ∧ m % 42 = 5)) (h2 : ¬ (81 ≤ m ∧ m % 54 = 27)) :
    ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ m+x^2=y^3+z^3 := by
  interval_cases m
  · exact exists_n75 h0 hd h1 h2
  · exact exists_n74 h0 hd h1 h2
  · exact exists_n73 h0 hd h1 h2
  · exact exists_n72 h0 hd h1 h2
  · exact exists_n71 h0 hd h1 h2
  · exact exists_n70 h0 hd h1 h2
  · exact exists_n69 h0 hd h1 h2
  · exact exists_n68 h0 hd h1 h2
  · exact exists_n67 h0 hd h1 h2
  · exact exists_n66 h0 hd h1 h2
  · exact exists_n65 h0 hd h1 h2
  · exact exists_n64 h0 hd h1 h2
  · exact exists_n63 h0 hd h1 h2
  · exact exists_n62 h0 hd h1 h2
  · exact exists_n61 h0 hd h1 h2
private theorem exists_block_n60_n46 (m : ℤ) (hlo : (-60 : ℤ) ≤ m) (hhi : m ≤ (-46 : ℤ)) (h0 : m ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ m) (h1 : ¬ (m ≤ 5 ∧ m % 42 = 5)) (h2 : ¬ (81 ≤ m ∧ m % 54 = 27)) :
    ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ m+x^2=y^3+z^3 := by
  interval_cases m
  · exact exists_n60 h0 hd h1 h2
  · exact exists_n59 h0 hd h1 h2
  · exact exists_n58 h0 hd h1 h2
  · exact exists_n57 h0 hd h1 h2
  · exact exists_n56 h0 hd h1 h2
  · exact exists_n55 h0 hd h1 h2
  · exact exists_n54 h0 hd h1 h2
  · exact exists_n53 h0 hd h1 h2
  · exact exists_n52 h0 hd h1 h2
  · exact exists_n51 h0 hd h1 h2
  · exact exists_n50 h0 hd h1 h2
  · exact exists_n49 h0 hd h1 h2
  · exact exists_n48 h0 hd h1 h2
  · exact exists_n47 h0 hd h1 h2
  · exact exists_n46 h0 hd h1 h2
private theorem exists_block_n45_n31 (m : ℤ) (hlo : (-45 : ℤ) ≤ m) (hhi : m ≤ (-31 : ℤ)) (h0 : m ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ m) (h1 : ¬ (m ≤ 5 ∧ m % 42 = 5)) (h2 : ¬ (81 ≤ m ∧ m % 54 = 27)) :
    ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ m+x^2=y^3+z^3 := by
  interval_cases m
  · exact exists_n45 h0 hd h1 h2
  · exact exists_n44 h0 hd h1 h2
  · exact exists_n43 h0 hd h1 h2
  · exact exists_n42 h0 hd h1 h2
  · exact exists_n41 h0 hd h1 h2
  · exact exists_n40 h0 hd h1 h2
  · exact exists_n39 h0 hd h1 h2
  · exact exists_n38 h0 hd h1 h2
  · exact exists_n37 h0 hd h1 h2
  · exact exists_n36 h0 hd h1 h2
  · exact exists_n35 h0 hd h1 h2
  · exact exists_n34 h0 hd h1 h2
  · exact exists_n33 h0 hd h1 h2
  · exact exists_n32 h0 hd h1 h2
  · exact exists_n31 h0 hd h1 h2
private theorem exists_block_n30_n16 (m : ℤ) (hlo : (-30 : ℤ) ≤ m) (hhi : m ≤ (-16 : ℤ)) (h0 : m ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ m) (h1 : ¬ (m ≤ 5 ∧ m % 42 = 5)) (h2 : ¬ (81 ≤ m ∧ m % 54 = 27)) :
    ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ m+x^2=y^3+z^3 := by
  interval_cases m
  · exact exists_n30 h0 hd h1 h2
  · exact exists_n29 h0 hd h1 h2
  · exact exists_n28 h0 hd h1 h2
  · exact exists_n27 h0 hd h1 h2
  · exact exists_n26 h0 hd h1 h2
  · exact exists_n25 h0 hd h1 h2
  · exact exists_n24 h0 hd h1 h2
  · exact exists_n23 h0 hd h1 h2
  · exact exists_n22 h0 hd h1 h2
  · exact exists_n21 h0 hd h1 h2
  · exact exists_n20 h0 hd h1 h2
  · exact exists_n19 h0 hd h1 h2
  · exact exists_n18 h0 hd h1 h2
  · exact exists_n17 h0 hd h1 h2
  · exact exists_n16 h0 hd h1 h2
private theorem exists_block_n15_n1 (m : ℤ) (hlo : (-15 : ℤ) ≤ m) (hhi : m ≤ (-1 : ℤ)) (h0 : m ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ m) (h1 : ¬ (m ≤ 5 ∧ m % 42 = 5)) (h2 : ¬ (81 ≤ m ∧ m % 54 = 27)) :
    ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ m+x^2=y^3+z^3 := by
  interval_cases m
  · exact exists_n15 h0 hd h1 h2
  · exact exists_n14 h0 hd h1 h2
  · exact exists_n13 h0 hd h1 h2
  · exact exists_n12 h0 hd h1 h2
  · exact exists_n11 h0 hd h1 h2
  · exact exists_n10 h0 hd h1 h2
  · exact exists_n9 h0 hd h1 h2
  · exact exists_n8 h0 hd h1 h2
  · exact exists_n7 h0 hd h1 h2
  · exact exists_n6 h0 hd h1 h2
  · exact exists_n5 h0 hd h1 h2
  · exact exists_n4 h0 hd h1 h2
  · exact exists_n3 h0 hd h1 h2
  · exact exists_n2 h0 hd h1 h2
  · exact exists_n1 h0 hd h1 h2
private theorem exists_block_p0_p14 (m : ℤ) (hlo : (0 : ℤ) ≤ m) (hhi : m ≤ (14 : ℤ)) (h0 : m ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ m) (h1 : ¬ (m ≤ 5 ∧ m % 42 = 5)) (h2 : ¬ (81 ≤ m ∧ m % 54 = 27)) :
    ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ m+x^2=y^3+z^3 := by
  interval_cases m
  · exact exists_p0 h0 hd h1 h2
  · exact exists_p1 h0 hd h1 h2
  · exact exists_p2 h0 hd h1 h2
  · exact exists_p3 h0 hd h1 h2
  · exact exists_p4 h0 hd h1 h2
  · exact exists_p5 h0 hd h1 h2
  · exact exists_p6 h0 hd h1 h2
  · exact exists_p7 h0 hd h1 h2
  · exact exists_p8 h0 hd h1 h2
  · exact exists_p9 h0 hd h1 h2
  · exact exists_p10 h0 hd h1 h2
  · exact exists_p11 h0 hd h1 h2
  · exact exists_p12 h0 hd h1 h2
  · exact exists_p13 h0 hd h1 h2
  · exact exists_p14 h0 hd h1 h2
private theorem exists_block_p15_p29 (m : ℤ) (hlo : (15 : ℤ) ≤ m) (hhi : m ≤ (29 : ℤ)) (h0 : m ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ m) (h1 : ¬ (m ≤ 5 ∧ m % 42 = 5)) (h2 : ¬ (81 ≤ m ∧ m % 54 = 27)) :
    ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ m+x^2=y^3+z^3 := by
  interval_cases m
  · exact exists_p15 h0 hd h1 h2
  · exact exists_p16 h0 hd h1 h2
  · exact exists_p17 h0 hd h1 h2
  · exact exists_p18 h0 hd h1 h2
  · exact exists_p19 h0 hd h1 h2
  · exact exists_p20 h0 hd h1 h2
  · exact exists_p21 h0 hd h1 h2
  · exact exists_p22 h0 hd h1 h2
  · exact exists_p23 h0 hd h1 h2
  · exact exists_p24 h0 hd h1 h2
  · exact exists_p25 h0 hd h1 h2
  · exact exists_p26 h0 hd h1 h2
  · exact exists_p27 h0 hd h1 h2
  · exact exists_p28 h0 hd h1 h2
  · exact exists_p29 h0 hd h1 h2
private theorem exists_block_p30_p44 (m : ℤ) (hlo : (30 : ℤ) ≤ m) (hhi : m ≤ (44 : ℤ)) (h0 : m ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ m) (h1 : ¬ (m ≤ 5 ∧ m % 42 = 5)) (h2 : ¬ (81 ≤ m ∧ m % 54 = 27)) :
    ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ m+x^2=y^3+z^3 := by
  interval_cases m
  · exact exists_p30 h0 hd h1 h2
  · exact exists_p31 h0 hd h1 h2
  · exact exists_p32 h0 hd h1 h2
  · exact exists_p33 h0 hd h1 h2
  · exact exists_p34 h0 hd h1 h2
  · exact exists_p35 h0 hd h1 h2
  · exact exists_p36 h0 hd h1 h2
  · exact exists_p37 h0 hd h1 h2
  · exact exists_p38 h0 hd h1 h2
  · exact exists_p39 h0 hd h1 h2
  · exact exists_p40 h0 hd h1 h2
  · exact exists_p41 h0 hd h1 h2
  · exact exists_p42 h0 hd h1 h2
  · exact exists_p43 h0 hd h1 h2
  · exact exists_p44 h0 hd h1 h2
private theorem exists_block_p45_p59 (m : ℤ) (hlo : (45 : ℤ) ≤ m) (hhi : m ≤ (59 : ℤ)) (h0 : m ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ m) (h1 : ¬ (m ≤ 5 ∧ m % 42 = 5)) (h2 : ¬ (81 ≤ m ∧ m % 54 = 27)) :
    ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ m+x^2=y^3+z^3 := by
  interval_cases m
  · exact exists_p45 h0 hd h1 h2
  · exact exists_p46 h0 hd h1 h2
  · exact exists_p47 h0 hd h1 h2
  · exact exists_p48 h0 hd h1 h2
  · exact exists_p49 h0 hd h1 h2
  · exact exists_p50 h0 hd h1 h2
  · exact exists_p51 h0 hd h1 h2
  · exact exists_p52 h0 hd h1 h2
  · exact exists_p53 h0 hd h1 h2
  · exact exists_p54 h0 hd h1 h2
  · exact exists_p55 h0 hd h1 h2
  · exact exists_p56 h0 hd h1 h2
  · exact exists_p57 h0 hd h1 h2
  · exact exists_p58 h0 hd h1 h2
  · exact exists_p59 h0 hd h1 h2
private theorem exists_block_p60_p74 (m : ℤ) (hlo : (60 : ℤ) ≤ m) (hhi : m ≤ (74 : ℤ)) (h0 : m ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ m) (h1 : ¬ (m ≤ 5 ∧ m % 42 = 5)) (h2 : ¬ (81 ≤ m ∧ m % 54 = 27)) :
    ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ m+x^2=y^3+z^3 := by
  interval_cases m
  · exact exists_p60 h0 hd h1 h2
  · exact exists_p61 h0 hd h1 h2
  · exact exists_p62 h0 hd h1 h2
  · exact exists_p63 h0 hd h1 h2
  · exact exists_p64 h0 hd h1 h2
  · exact exists_p65 h0 hd h1 h2
  · exact exists_p66 h0 hd h1 h2
  · exact exists_p67 h0 hd h1 h2
  · exact exists_p68 h0 hd h1 h2
  · exact exists_p69 h0 hd h1 h2
  · exact exists_p70 h0 hd h1 h2
  · exact exists_p71 h0 hd h1 h2
  · exact exists_p72 h0 hd h1 h2
  · exact exists_p73 h0 hd h1 h2
  · exact exists_p74 h0 hd h1 h2
private theorem exists_block_p75_p89 (m : ℤ) (hlo : (75 : ℤ) ≤ m) (hhi : m ≤ (89 : ℤ)) (h0 : m ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ m) (h1 : ¬ (m ≤ 5 ∧ m % 42 = 5)) (h2 : ¬ (81 ≤ m ∧ m % 54 = 27)) :
    ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ m+x^2=y^3+z^3 := by
  interval_cases m
  · exact exists_p75 h0 hd h1 h2
  · exact exists_p76 h0 hd h1 h2
  · exact exists_p77 h0 hd h1 h2
  · exact exists_p78 h0 hd h1 h2
  · exact exists_p79 h0 hd h1 h2
  · exact exists_p80 h0 hd h1 h2
  · exact exists_p81 h0 hd h1 h2
  · exact exists_p82 h0 hd h1 h2
  · exact exists_p83 h0 hd h1 h2
  · exact exists_p84 h0 hd h1 h2
  · exact exists_p85 h0 hd h1 h2
  · exact exists_p86 h0 hd h1 h2
  · exact exists_p87 h0 hd h1 h2
  · exact exists_p88 h0 hd h1 h2
  · exact exists_p89 h0 hd h1 h2
private theorem exists_block_p90_p104 (m : ℤ) (hlo : (90 : ℤ) ≤ m) (hhi : m ≤ (104 : ℤ)) (h0 : m ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ m) (h1 : ¬ (m ≤ 5 ∧ m % 42 = 5)) (h2 : ¬ (81 ≤ m ∧ m % 54 = 27)) :
    ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ m+x^2=y^3+z^3 := by
  interval_cases m
  · exact exists_p90 h0 hd h1 h2
  · exact exists_p91 h0 hd h1 h2
  · exact exists_p92 h0 hd h1 h2
  · exact exists_p93 h0 hd h1 h2
  · exact exists_p94 h0 hd h1 h2
  · exact exists_p95 h0 hd h1 h2
  · exact exists_p96 h0 hd h1 h2
  · exact exists_p97 h0 hd h1 h2
  · exact exists_p98 h0 hd h1 h2
  · exact exists_p99 h0 hd h1 h2
  · exact exists_p100 h0 hd h1 h2
  · exact exists_p101 h0 hd h1 h2
  · exact exists_p102 h0 hd h1 h2
  · exact exists_p103 h0 hd h1 h2
  · exact exists_p104 h0 hd h1 h2
private theorem exists_block_p105_p119 (m : ℤ) (hlo : (105 : ℤ) ≤ m) (hhi : m ≤ (119 : ℤ)) (h0 : m ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ m) (h1 : ¬ (m ≤ 5 ∧ m % 42 = 5)) (h2 : ¬ (81 ≤ m ∧ m % 54 = 27)) :
    ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ m+x^2=y^3+z^3 := by
  interval_cases m
  · exact exists_p105 h0 hd h1 h2
  · exact exists_p106 h0 hd h1 h2
  · exact exists_p107 h0 hd h1 h2
  · exact exists_p108 h0 hd h1 h2
  · exact exists_p109 h0 hd h1 h2
  · exact exists_p110 h0 hd h1 h2
  · exact exists_p111 h0 hd h1 h2
  · exact exists_p112 h0 hd h1 h2
  · exact exists_p113 h0 hd h1 h2
  · exact exists_p114 h0 hd h1 h2
  · exact exists_p115 h0 hd h1 h2
  · exact exists_p116 h0 hd h1 h2
  · exact exists_p117 h0 hd h1 h2
  · exact exists_p118 h0 hd h1 h2
  · exact exists_p119 h0 hd h1 h2
private theorem exists_block_p120_p134 (m : ℤ) (hlo : (120 : ℤ) ≤ m) (hhi : m ≤ (134 : ℤ)) (h0 : m ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ m) (h1 : ¬ (m ≤ 5 ∧ m % 42 = 5)) (h2 : ¬ (81 ≤ m ∧ m % 54 = 27)) :
    ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ m+x^2=y^3+z^3 := by
  interval_cases m
  · exact exists_p120 h0 hd h1 h2
  · exact exists_p121 h0 hd h1 h2
  · exact exists_p122 h0 hd h1 h2
  · exact exists_p123 h0 hd h1 h2
  · exact exists_p124 h0 hd h1 h2
  · exact exists_p125 h0 hd h1 h2
  · exact exists_p126 h0 hd h1 h2
  · exact exists_p127 h0 hd h1 h2
  · exact exists_p128 h0 hd h1 h2
  · exact exists_p129 h0 hd h1 h2
  · exact exists_p130 h0 hd h1 h2
  · exact exists_p131 h0 hd h1 h2
  · exact exists_p132 h0 hd h1 h2
  · exact exists_p133 h0 hd h1 h2
  · exact exists_p134 h0 hd h1 h2
private theorem exists_block_p135_p149 (m : ℤ) (hlo : (135 : ℤ) ≤ m) (hhi : m ≤ (149 : ℤ)) (h0 : m ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ m) (h1 : ¬ (m ≤ 5 ∧ m % 42 = 5)) (h2 : ¬ (81 ≤ m ∧ m % 54 = 27)) :
    ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ m+x^2=y^3+z^3 := by
  interval_cases m
  · exact exists_p135 h0 hd h1 h2
  · exact exists_p136 h0 hd h1 h2
  · exact exists_p137 h0 hd h1 h2
  · exact exists_p138 h0 hd h1 h2
  · exact exists_p139 h0 hd h1 h2
  · exact exists_p140 h0 hd h1 h2
  · exact exists_p141 h0 hd h1 h2
  · exact exists_p142 h0 hd h1 h2
  · exact exists_p143 h0 hd h1 h2
  · exact exists_p144 h0 hd h1 h2
  · exact exists_p145 h0 hd h1 h2
  · exact exists_p146 h0 hd h1 h2
  · exact exists_p147 h0 hd h1 h2
  · exact exists_p148 h0 hd h1 h2
  · exact exists_p149 h0 hd h1 h2
private theorem exists_block_p150_p150 (m : ℤ) (hlo : (150 : ℤ) ≤ m) (hhi : m ≤ (150 : ℤ)) (h0 : m ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ m) (h1 : ¬ (m ≤ 5 ∧ m % 42 = 5)) (h2 : ¬ (81 ≤ m ∧ m % 54 = 27)) :
    ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ m+x^2=y^3+z^3 := by
  interval_cases m
  · exact exists_p150 h0 hd h1 h2

private theorem exists_of_range (m : ℤ) (hlo : -150 ≤ m) (hN : m ≤ 150) (h0 : m ≠ 0) (hd : ∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ m) (h1 : ¬ (m ≤ 5 ∧ m % 42 = 5)) (h2 : ¬ (81 ≤ m ∧ m % 54 = 27)) :
    ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ m+x^2=y^3+z^3 := by
  rcases lt_or_ge m (-135 : ℤ) with hn135 | hn135
  · exact exists_block_n150_n136 m hlo (by omega) h0 hd h1 h2
  rcases lt_or_ge m (-120 : ℤ) with hn120 | hn120
  · exact exists_block_n135_n121 m hn135 (by omega) h0 hd h1 h2
  rcases lt_or_ge m (-105 : ℤ) with hn105 | hn105
  · exact exists_block_n120_n106 m hn120 (by omega) h0 hd h1 h2
  rcases lt_or_ge m (-90 : ℤ) with hn90 | hn90
  · exact exists_block_n105_n91 m hn105 (by omega) h0 hd h1 h2
  rcases lt_or_ge m (-75 : ℤ) with hn75 | hn75
  · exact exists_block_n90_n76 m hn90 (by omega) h0 hd h1 h2
  rcases lt_or_ge m (-60 : ℤ) with hn60 | hn60
  · exact exists_block_n75_n61 m hn75 (by omega) h0 hd h1 h2
  rcases lt_or_ge m (-45 : ℤ) with hn45 | hn45
  · exact exists_block_n60_n46 m hn60 (by omega) h0 hd h1 h2
  rcases lt_or_ge m (-30 : ℤ) with hn30 | hn30
  · exact exists_block_n45_n31 m hn45 (by omega) h0 hd h1 h2
  rcases lt_or_ge m (-15 : ℤ) with hn15 | hn15
  · exact exists_block_n30_n16 m hn30 (by omega) h0 hd h1 h2
  rcases lt_or_ge m (0 : ℤ) with hp0 | hp0
  · exact exists_block_n15_n1 m hn15 (by omega) h0 hd h1 h2
  rcases lt_or_ge m (15 : ℤ) with hp15 | hp15
  · exact exists_block_p0_p14 m hp0 (by omega) h0 hd h1 h2
  rcases lt_or_ge m (30 : ℤ) with hp30 | hp30
  · exact exists_block_p15_p29 m hp15 (by omega) h0 hd h1 h2
  rcases lt_or_ge m (45 : ℤ) with hp45 | hp45
  · exact exists_block_p30_p44 m hp30 (by omega) h0 hd h1 h2
  rcases lt_or_ge m (60 : ℤ) with hp60 | hp60
  · exact exists_block_p45_p59 m hp45 (by omega) h0 hd h1 h2
  rcases lt_or_ge m (75 : ℤ) with hp75 | hp75
  · exact exists_block_p60_p74 m hp60 (by omega) h0 hd h1 h2
  rcases lt_or_ge m (90 : ℤ) with hp90 | hp90
  · exact exists_block_p75_p89 m hp75 (by omega) h0 hd h1 h2
  rcases lt_or_ge m (105 : ℤ) with hp105 | hp105
  · exact exists_block_p90_p104 m hp90 (by omega) h0 hd h1 h2
  rcases lt_or_ge m (120 : ℤ) with hp120 | hp120
  · exact exists_block_p105_p119 m hp105 (by omega) h0 hd h1 h2
  rcases lt_or_ge m (135 : ℤ) with hp135 | hp135
  · exact exists_block_p120_p134 m hp120 (by omega) h0 hd h1 h2
  rcases lt_or_ge m (150 : ℤ) with hp150 | hp150
  · exact exists_block_p135_p149 m hp135 (by omega) h0 hd h1 h2
  exact exists_block_p150_p150 m hp150 hN h0 hd h1 h2

def H1 : Prop :=
  ∀ m : ℤ, -150 ≤ m → m ≤ 150 → m ≠ 0 → (∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ m) → ¬ (m ≤ 5 ∧ m % 42 = 5) → ¬ (81 ≤ m ∧ m % 54 = 27) → ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ m+x^2=y^3+z^3

def H2 : Prop :=
  ∀ m : ℤ, 150 < m.natAbs → m ≠ 0 → (∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ m) → ¬ (m ≤ 5 ∧ m % 42 = 5) → ¬ (81 ≤ m ∧ m % 54 = 27) → ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ m+x^2=y^3+z^3

theorem H1_holds : H1 := by
  intro m hlo hN h0 hd h1 h2
  exact exists_of_range m hlo hN h0 hd h1 h2

theorem main : H1 → H2 → OMA.R_oeis_a266230_R1.H2 := by
  intro h1 h2 m h0 hd ha hb
  by_cases h : 150 < m.natAbs
  · exact h2 m h h0 hd ha hb
  · exact h1 m (by omega) (by omega) h0 hd ha hb

end OMA.R_oeis_a266230_R1_H2_R1
