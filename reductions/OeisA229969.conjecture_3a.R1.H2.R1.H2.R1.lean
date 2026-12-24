import OMAReductions.R_OeisA229969_conjecture_3a_R1_H2_R1
import Mathlib

/-
  Every n with 3000 < n ≤ 3150 satisfies the leftover claim H2 of OeisA229969.conjecture_3a.R1.H2.R1, by explicit witnesses.
  The leftover is every n > 3150.
-/

namespace OMA.R_OeisA229969_conjecture_3a_R1_H2_R1_H2_R1

private theorem exists_3001 (h6 : 3001 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3001 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨3, 7, 2991, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3002 (h6 : 3002 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3002 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 30, 2970, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3003 (h6 : 3003 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3003 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 31, 2970, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3004 (h6 : 3004 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3004 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨3, 49, 2952, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3005 (h6 : 3005 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3005 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 12, 2991, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3006 (h6 : 3006 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3006 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 10, 2994, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3007 (h6 : 3007 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3007 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨3, 34, 2970, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3008 (h6 : 3008 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3008 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 12, 2994, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3009 (h6 : 3009 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3009 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 30, 2977, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3010 (h6 : 3010 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3010 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨3, 30, 2977, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3011 (h6 : 3011 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3011 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 75, 2934, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3012 (h6 : 3012 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3012 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 190, 2820, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3013 (h6 : 3013 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3013 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨3, 70, 2940, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3014 (h6 : 3014 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3014 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 141, 2871, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3015 (h6 : 3015 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3015 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 87, 2926, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3016 (h6 : 3016 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3016 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨3, 22, 2991, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3017 (h6 : 3017 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3017 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 180, 2835, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3018 (h6 : 3018 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3018 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 91, 2925, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3019 (h6 : 3019 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3019 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨3, 76, 2940, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3020 (h6 : 3020 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3020 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 27, 2991, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3021 (h6 : 3021 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3021 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 4, 3015, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3022 (h6 : 3022 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3022 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨3, 42, 2977, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3023 (h6 : 3023 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3023 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 2, 3019, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3024 (h6 : 3024 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3024 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 16, 3006, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3025 (h6 : 3025 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3025 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨3, 70, 2952, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3026 (h6 : 3026 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3026 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 30, 2994, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3027 (h6 : 3027 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3027 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 3, 3022, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3028 (h6 : 3028 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3028 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨3, 21, 3004, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3029 (h6 : 3029 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3029 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 12, 3015, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3030 (h6 : 3030 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3030 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 4, 3024, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3031 (h6 : 3031 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3031 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨3, 6, 3022, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3032 (h6 : 3032 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3032 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 210, 2820, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3033 (h6 : 3033 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3033 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 9, 3022, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3034 (h6 : 3034 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3034 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨3, 4, 3027, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3035 (h6 : 3035 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3035 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 6, 3027, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3036 (h6 : 3036 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3036 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 19, 3015, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3037 (h6 : 3037 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3037 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨3, 7, 3027, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3038 (h6 : 3038 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3038 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 9, 3027, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3039 (h6 : 3039 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3039 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 96, 2941, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3040 (h6 : 3040 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3040 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨3, 10, 3027, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3041 (h6 : 3041 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3041 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 15, 3024, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3042 (h6 : 3042 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3042 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 70, 2970, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3043 (h6 : 3043 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3043 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨3, 36, 3004, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3044 (h6 : 3044 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3044 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 15, 3027, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3045 (h6 : 3045 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3045 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 3, 3040, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3046 (h6 : 3046 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3046 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨3, 6, 3037, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3047 (h6 : 3047 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3047 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 30, 3015, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3048 (h6 : 3048 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3048 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 6, 3040, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3049 (h6 : 3049 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3049 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 2, 3045, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3050 (h6 : 3050 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3050 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 84, 2964, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3051 (h6 : 3051 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3051 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 3, 3046, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3052 (h6 : 3052 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3052 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨3, 4, 3045, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3053 (h6 : 3053 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3053 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 6, 3045, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3054 (h6 : 3054 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3054 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 7, 3045, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3055 (h6 : 3055 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3055 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 2, 3051, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3056 (h6 : 3056 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3056 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 9, 3045, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3057 (h6 : 3057 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3057 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 40, 3015, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3058 (h6 : 3058 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3058 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨3, 49, 3006, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3059 (h6 : 3059 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3059 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 66, 2991, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3060 (h6 : 3060 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3060 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 7, 3051, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3061 (h6 : 3061 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3061 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨3, 12, 3046, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3062 (h6 : 3062 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3062 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 3, 3057, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3063 (h6 : 3063 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3063 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 10, 3051, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3064 (h6 : 3064 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3064 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨3, 10, 3051, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3065 (h6 : 3065 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3065 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 57, 3006, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3066 (h6 : 3066 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3066 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 19, 3045, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3067 (h6 : 3067 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3067 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨3, 7, 3057, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3068 (h6 : 3068 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3068 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 9, 3057, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3069 (h6 : 3069 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3069 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 10, 3057, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3070 (h6 : 3070 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3070 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 2, 3066, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3071 (h6 : 3071 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3071 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 3, 3066, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3072 (h6 : 3072 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3072 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 100, 2970, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3073 (h6 : 3073 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3073 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨3, 4, 3066, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3074 (h6 : 3074 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3074 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 6, 3066, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3075 (h6 : 3075 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3075 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 6, 3067, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3076 (h6 : 3076 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3076 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨3, 12, 3061, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3077 (h6 : 3077 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3077 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 420, 2655, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3078 (h6 : 3078 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3078 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 49, 3027, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3079 (h6 : 3079 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3079 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨3, 4, 3072, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3080 (h6 : 3080 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3080 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 6, 3072, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3081 (h6 : 3081 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3081 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 55, 3024, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3082 (h6 : 3082 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3082 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨3, 7, 3072, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3083 (h6 : 3083 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3083 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 15, 3066, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3084 (h6 : 3084 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3084 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 6, 3076, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3085 (h6 : 3085 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3085 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨3, 42, 3040, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3086 (h6 : 3086 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3086 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 225, 2859, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3087 (h6 : 3087 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3087 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 70, 3015, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3088 (h6 : 3088 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3088 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨3, 40, 3045, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3089 (h6 : 3089 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3089 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 42, 3045, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3090 (h6 : 3090 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3090 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 12, 3076, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3091 (h6 : 3091 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3091 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨3, 6, 3082, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3092 (h6 : 3092 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3092 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 45, 3045, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3093 (h6 : 3093 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3093 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 4, 3087, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3094 (h6 : 3094 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3094 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨3, 15, 3076, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3095 (h6 : 3095 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3095 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 27, 3066, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3096 (h6 : 3096 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3096 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 79, 3015, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3097 (h6 : 3097 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3097 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨3, 37, 3057, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3098 (h6 : 3098 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3098 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 24, 3072, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3099 (h6 : 3099 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3099 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 10, 3087, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3100 (h6 : 3100 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3100 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨3, 30, 3067, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3101 (h6 : 3101 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3101 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 54, 3045, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3102 (h6 : 3102 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3102 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 210, 2890, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3103 (h6 : 3103 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3103 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨3, 54, 3046, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3104 (h6 : 3104 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3104 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 2, 3100, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3105 (h6 : 3105 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3105 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 3, 3100, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3106 (h6 : 3106 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3106 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨3, 3, 3100, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3107 (h6 : 3107 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3107 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 3, 3102, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3108 (h6 : 3108 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3108 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 7, 3099, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3109 (h6 : 3109 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3109 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨3, 6, 3100, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3110 (h6 : 3110 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3110 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 2, 3106, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3111 (h6 : 3111 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3111 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 9, 3100, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3112 (h6 : 3112 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3112 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨3, 22, 3087, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3113 (h6 : 3113 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3113 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 96, 3015, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3114 (h6 : 3114 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3114 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 3, 3109, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3115 (h6 : 3115 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3115 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨3, 10, 3102, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3116 (h6 : 3116 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3116 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 90, 3024, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3117 (h6 : 3117 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3117 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 100, 3015, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3118 (h6 : 3118 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3118 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨3, 16, 3099, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3119 (h6 : 3119 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3119 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 2, 3115, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3120 (h6 : 3120 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3120 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 3, 3115, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3121 (h6 : 3121 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3121 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨3, 31, 3087, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3122 (h6 : 3122 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3122 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 180, 2940, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3123 (h6 : 3123 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3123 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 6, 3115, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3124 (h6 : 3124 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3124 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨3, 6, 3115, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3125 (h6 : 3125 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3125 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 24, 3099, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3126 (h6 : 3126 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3126 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 9, 3115, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3127 (h6 : 3127 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3127 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨3, 22, 3102, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3128 (h6 : 3128 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3128 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 135, 2991, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3129 (h6 : 3129 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3129 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 12, 3115, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3130 (h6 : 3130 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3130 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨3, 70, 3057, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3131 (h6 : 3131 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3131 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 159, 2970, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3132 (h6 : 3132 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3132 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 30, 3100, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3133 (h6 : 3133 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3133 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 2, 3129, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3134 (h6 : 3134 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3134 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 3, 3129, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3135 (h6 : 3135 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3135 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 169, 2964, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3136 (h6 : 3136 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3136 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨3, 22, 3111, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3137 (h6 : 3137 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3137 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 195, 2940, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3138 (h6 : 3138 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3138 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 4, 3132, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3139 (h6 : 3139 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3139 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨3, 4, 3132, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3140 (h6 : 3140 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3140 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 2, 3136, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3141 (h6 : 3141 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3141 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 4, 3135, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3142 (h6 : 3142 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3142 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨3, 4, 3135, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3143 (h6 : 3143 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3143 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 2, 3139, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3144 (h6 : 3144 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3144 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 27, 3115, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3145 (h6 : 3145 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3145 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨3, 3, 3139, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3146 (h6 : 3146 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3146 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 9, 3135, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3147 (h6 : 3147 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3147 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 10, 3135, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3148 (h6 : 3148 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3148 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨3, 9, 3136, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3149 (h6 : 3149 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3149 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 36, 3111, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3150 (h6 : 3150 > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 3150 ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime :=
  ⟨2, 24, 3124, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_3001_3020 (n : ℕ) (hlo : 3001 ≤ n) (hhi : n ≤ 3020) (h6p : n > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime := by
  interval_cases n
  · exact exists_3001 h6p
  · exact exists_3002 h6p
  · exact exists_3003 h6p
  · exact exists_3004 h6p
  · exact exists_3005 h6p
  · exact exists_3006 h6p
  · exact exists_3007 h6p
  · exact exists_3008 h6p
  · exact exists_3009 h6p
  · exact exists_3010 h6p
  · exact exists_3011 h6p
  · exact exists_3012 h6p
  · exact exists_3013 h6p
  · exact exists_3014 h6p
  · exact exists_3015 h6p
  · exact exists_3016 h6p
  · exact exists_3017 h6p
  · exact exists_3018 h6p
  · exact exists_3019 h6p
  · exact exists_3020 h6p
private theorem exists_block_3021_3040 (n : ℕ) (hlo : 3021 ≤ n) (hhi : n ≤ 3040) (h6p : n > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime := by
  interval_cases n
  · exact exists_3021 h6p
  · exact exists_3022 h6p
  · exact exists_3023 h6p
  · exact exists_3024 h6p
  · exact exists_3025 h6p
  · exact exists_3026 h6p
  · exact exists_3027 h6p
  · exact exists_3028 h6p
  · exact exists_3029 h6p
  · exact exists_3030 h6p
  · exact exists_3031 h6p
  · exact exists_3032 h6p
  · exact exists_3033 h6p
  · exact exists_3034 h6p
  · exact exists_3035 h6p
  · exact exists_3036 h6p
  · exact exists_3037 h6p
  · exact exists_3038 h6p
  · exact exists_3039 h6p
  · exact exists_3040 h6p
private theorem exists_block_3041_3060 (n : ℕ) (hlo : 3041 ≤ n) (hhi : n ≤ 3060) (h6p : n > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime := by
  interval_cases n
  · exact exists_3041 h6p
  · exact exists_3042 h6p
  · exact exists_3043 h6p
  · exact exists_3044 h6p
  · exact exists_3045 h6p
  · exact exists_3046 h6p
  · exact exists_3047 h6p
  · exact exists_3048 h6p
  · exact exists_3049 h6p
  · exact exists_3050 h6p
  · exact exists_3051 h6p
  · exact exists_3052 h6p
  · exact exists_3053 h6p
  · exact exists_3054 h6p
  · exact exists_3055 h6p
  · exact exists_3056 h6p
  · exact exists_3057 h6p
  · exact exists_3058 h6p
  · exact exists_3059 h6p
  · exact exists_3060 h6p
private theorem exists_block_3061_3080 (n : ℕ) (hlo : 3061 ≤ n) (hhi : n ≤ 3080) (h6p : n > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime := by
  interval_cases n
  · exact exists_3061 h6p
  · exact exists_3062 h6p
  · exact exists_3063 h6p
  · exact exists_3064 h6p
  · exact exists_3065 h6p
  · exact exists_3066 h6p
  · exact exists_3067 h6p
  · exact exists_3068 h6p
  · exact exists_3069 h6p
  · exact exists_3070 h6p
  · exact exists_3071 h6p
  · exact exists_3072 h6p
  · exact exists_3073 h6p
  · exact exists_3074 h6p
  · exact exists_3075 h6p
  · exact exists_3076 h6p
  · exact exists_3077 h6p
  · exact exists_3078 h6p
  · exact exists_3079 h6p
  · exact exists_3080 h6p
private theorem exists_block_3081_3100 (n : ℕ) (hlo : 3081 ≤ n) (hhi : n ≤ 3100) (h6p : n > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime := by
  interval_cases n
  · exact exists_3081 h6p
  · exact exists_3082 h6p
  · exact exists_3083 h6p
  · exact exists_3084 h6p
  · exact exists_3085 h6p
  · exact exists_3086 h6p
  · exact exists_3087 h6p
  · exact exists_3088 h6p
  · exact exists_3089 h6p
  · exact exists_3090 h6p
  · exact exists_3091 h6p
  · exact exists_3092 h6p
  · exact exists_3093 h6p
  · exact exists_3094 h6p
  · exact exists_3095 h6p
  · exact exists_3096 h6p
  · exact exists_3097 h6p
  · exact exists_3098 h6p
  · exact exists_3099 h6p
  · exact exists_3100 h6p
private theorem exists_block_3101_3120 (n : ℕ) (hlo : 3101 ≤ n) (hhi : n ≤ 3120) (h6p : n > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime := by
  interval_cases n
  · exact exists_3101 h6p
  · exact exists_3102 h6p
  · exact exists_3103 h6p
  · exact exists_3104 h6p
  · exact exists_3105 h6p
  · exact exists_3106 h6p
  · exact exists_3107 h6p
  · exact exists_3108 h6p
  · exact exists_3109 h6p
  · exact exists_3110 h6p
  · exact exists_3111 h6p
  · exact exists_3112 h6p
  · exact exists_3113 h6p
  · exact exists_3114 h6p
  · exact exists_3115 h6p
  · exact exists_3116 h6p
  · exact exists_3117 h6p
  · exact exists_3118 h6p
  · exact exists_3119 h6p
  · exact exists_3120 h6p
private theorem exists_block_3121_3140 (n : ℕ) (hlo : 3121 ≤ n) (hhi : n ≤ 3140) (h6p : n > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime := by
  interval_cases n
  · exact exists_3121 h6p
  · exact exists_3122 h6p
  · exact exists_3123 h6p
  · exact exists_3124 h6p
  · exact exists_3125 h6p
  · exact exists_3126 h6p
  · exact exists_3127 h6p
  · exact exists_3128 h6p
  · exact exists_3129 h6p
  · exact exists_3130 h6p
  · exact exists_3131 h6p
  · exact exists_3132 h6p
  · exact exists_3133 h6p
  · exact exists_3134 h6p
  · exact exists_3135 h6p
  · exact exists_3136 h6p
  · exact exists_3137 h6p
  · exact exists_3138 h6p
  · exact exists_3139 h6p
  · exact exists_3140 h6p
private theorem exists_block_3141_3150 (n : ℕ) (hlo : 3141 ≤ n) (hhi : n ≤ 3150) (h6p : n > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime := by
  interval_cases n
  · exact exists_3141 h6p
  · exact exists_3142 h6p
  · exact exists_3143 h6p
  · exact exists_3144 h6p
  · exact exists_3145 h6p
  · exact exists_3146 h6p
  · exact exists_3147 h6p
  · exact exists_3148 h6p
  · exact exists_3149 h6p
  · exact exists_3150 h6p

private theorem exists_of_range (n : ℕ) (hn : 3000 < n) (hN : n ≤ 3150) (h6p : n > 6) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime := by
  rcases Nat.lt_or_ge n 3021 with h3021 | h3021
  · exact exists_block_3001_3020 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h3021) h6p
  rcases Nat.lt_or_ge n 3041 with h3041 | h3041
  · exact exists_block_3021_3040 n h3021 (Nat.lt_succ_iff.mp h3041) h6p
  rcases Nat.lt_or_ge n 3061 with h3061 | h3061
  · exact exists_block_3041_3060 n h3041 (Nat.lt_succ_iff.mp h3061) h6p
  rcases Nat.lt_or_ge n 3081 with h3081 | h3081
  · exact exists_block_3061_3080 n h3061 (Nat.lt_succ_iff.mp h3081) h6p
  rcases Nat.lt_or_ge n 3101 with h3101 | h3101
  · exact exists_block_3081_3100 n h3081 (Nat.lt_succ_iff.mp h3101) h6p
  rcases Nat.lt_or_ge n 3121 with h3121 | h3121
  · exact exists_block_3101_3120 n h3101 (Nat.lt_succ_iff.mp h3121) h6p
  rcases Nat.lt_or_ge n 3141 with h3141 | h3141
  · exact exists_block_3121_3140 n h3121 (Nat.lt_succ_iff.mp h3141) h6p
  exact exists_block_3141_3150 n h3141 hN h6p

def H1 : Prop :=
  ∀ n : ℕ, 3000 < n → n ≤ 3150 → n > 6 →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 3150 < n → n > 6 →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime

theorem H1_holds : H1 := by
  intro n hn hN h6p
  exact exists_of_range n hn hN h6p

theorem main : H1 → H2 → OMA.R_OeisA229969_conjecture_3a_R1_H2_R1.H2 := by
  intro h1 h2 n h6p hn
  rcases Nat.lt_or_ge 3150 n with h | h
  · exact h2 n h h6p
  · exact h1 n hn h h6p

end OMA.R_OeisA229969_conjecture_3a_R1_H2_R1_H2_R1
