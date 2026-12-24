import OMAReductions.R_oeis_a282972_R1
import Mathlib

/-
  Every n with 1 ≤ n ≤ 150 satisfies the claim H1 of oeis-a282972.R1, by explicit witnesses.
  The leftover is every n > 150.
-/

namespace OMA.R_oeis_a282972_R1_H1_R1

private theorem exists_1 (hn : 0 < 1) (hc : ¬16 ∣ 1) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=1 :=
  by exact ⟨2, by decide, 0, 0, 1, by norm_num⟩
private theorem exists_2 (hn : 0 < 2) (hc : ¬16 ∣ 2) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=2 :=
  by exact ⟨2, by decide, 0, 1, 0, by norm_num⟩
private theorem exists_3 (hn : 0 < 3) (hc : ¬16 ∣ 3) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=3 :=
  by exact ⟨2, by decide, 0, 1, 1, by norm_num⟩
private theorem exists_4 (hn : 0 < 4) (hc : ¬16 ∣ 4) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=4 :=
  by exact ⟨2, by decide, 0, 0, 2, by norm_num⟩
private theorem exists_5 (hn : 0 < 5) (hc : ¬16 ∣ 5) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=5 :=
  by exact ⟨2, by decide, 1, 0, 1, by norm_num⟩
private theorem exists_6 (hn : 0 < 6) (hc : ¬16 ∣ 6) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=6 :=
  by exact ⟨2, by decide, 0, 1, 2, by norm_num⟩
private theorem exists_7 (hn : 0 < 7) (hc : ¬16 ∣ 7) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=7 :=
  by exact ⟨2, by decide, 1, 1, 1, by norm_num⟩
private theorem exists_8 (hn : 0 < 8) (hc : ¬16 ∣ 8) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=8 :=
  by exact ⟨2, by decide, 0, 2, 0, by norm_num⟩
private theorem exists_9 (hn : 0 < 9) (hc : ¬16 ∣ 9) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=9 :=
  by exact ⟨2, by decide, 0, 0, 3, by norm_num⟩
private theorem exists_10 (hn : 0 < 10) (hc : ¬16 ∣ 10) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=10 :=
  by exact ⟨2, by decide, 1, 1, 2, by norm_num⟩
private theorem exists_11 (hn : 0 < 11) (hc : ¬16 ∣ 11) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=11 :=
  by exact ⟨2, by decide, 0, 1, 3, by norm_num⟩
private theorem exists_12 (hn : 0 < 12) (hc : ¬16 ∣ 12) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=12 :=
  by exact ⟨2, by decide, 0, 2, 2, by norm_num⟩
private theorem exists_13 (hn : 0 < 13) (hc : ¬16 ∣ 13) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=13 :=
  by exact ⟨2, by decide, 1, 0, 3, by norm_num⟩
private theorem exists_14 (hn : 0 < 14) (hc : ¬16 ∣ 14) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=14 :=
  by exact ⟨5, by decide, 0, 1, 3, by norm_num⟩
private theorem exists_15 (hn : 0 < 15) (hc : ¬16 ∣ 15) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=15 :=
  by exact ⟨2, by decide, 1, 1, 3, by norm_num⟩
private theorem exists_16 (hn : 0 < 16) (hc : ¬16 ∣ 16) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=16 :=
  by exact absurd (by decide) hc
private theorem exists_17 (hn : 0 < 17) (hc : ¬16 ∣ 17) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=17 :=
  by exact ⟨2, by decide, 0, 2, 3, by norm_num⟩
private theorem exists_18 (hn : 0 < 18) (hc : ¬16 ∣ 18) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=18 :=
  by exact ⟨2, by decide, 0, 1, 4, by norm_num⟩
private theorem exists_19 (hn : 0 < 19) (hc : ¬16 ∣ 19) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=19 :=
  by exact ⟨2, by decide, 0, 3, 1, by norm_num⟩
private theorem exists_20 (hn : 0 < 20) (hc : ¬16 ∣ 20) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=20 :=
  by exact ⟨2, by decide, 1, 0, 4, by norm_num⟩
private theorem exists_21 (hn : 0 < 21) (hc : ¬16 ∣ 21) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=21 :=
  by exact ⟨2, by decide, 1, 2, 3, by norm_num⟩
private theorem exists_22 (hn : 0 < 22) (hc : ¬16 ∣ 22) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=22 :=
  by exact ⟨2, by decide, 0, 3, 2, by norm_num⟩
private theorem exists_23 (hn : 0 < 23) (hc : ¬16 ∣ 23) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=23 :=
  by exact ⟨2, by decide, 1, 3, 1, by norm_num⟩
private theorem exists_24 (hn : 0 < 24) (hc : ¬16 ∣ 24) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=24 :=
  by exact ⟨2, by decide, 0, 2, 4, by norm_num⟩
private theorem exists_25 (hn : 0 < 25) (hc : ¬16 ∣ 25) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=25 :=
  by exact ⟨2, by decide, 0, 0, 5, by norm_num⟩
private theorem exists_26 (hn : 0 < 26) (hc : ¬16 ∣ 26) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=26 :=
  by exact ⟨2, by decide, 1, 3, 2, by norm_num⟩
private theorem exists_27 (hn : 0 < 27) (hc : ¬16 ∣ 27) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=27 :=
  by exact ⟨2, by decide, 0, 1, 5, by norm_num⟩
private theorem exists_28 (hn : 0 < 28) (hc : ¬16 ∣ 28) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=28 :=
  by exact ⟨2, by decide, 1, 2, 4, by norm_num⟩
private theorem exists_29 (hn : 0 < 29) (hc : ¬16 ∣ 29) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=29 :=
  by exact ⟨2, by decide, 1, 0, 5, by norm_num⟩
private theorem exists_30 (hn : 0 < 30) (hc : ¬16 ∣ 30) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=30 :=
  by exact ⟨5, by decide, 0, 1, 5, by norm_num⟩
private theorem exists_31 (hn : 0 < 31) (hc : ¬16 ∣ 31) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=31 :=
  by exact ⟨2, by decide, 1, 1, 5, by norm_num⟩
private theorem exists_32 (hn : 0 < 32) (hc : ¬16 ∣ 32) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=32 :=
  by exact absurd (by decide) hc
private theorem exists_33 (hn : 0 < 33) (hc : ¬16 ∣ 33) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=33 :=
  by exact ⟨2, by decide, 0, 2, 5, by norm_num⟩
private theorem exists_34 (hn : 0 < 34) (hc : ¬16 ∣ 34) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=34 :=
  by exact ⟨2, by decide, 0, 3, 4, by norm_num⟩
private theorem exists_35 (hn : 0 < 35) (hc : ¬16 ∣ 35) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=35 :=
  by exact ⟨10, by decide, 0, 1, 5, by norm_num⟩
private theorem exists_36 (hn : 0 < 36) (hc : ¬16 ∣ 36) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=36 :=
  by exact ⟨2, by decide, 0, 0, 6, by norm_num⟩
private theorem exists_37 (hn : 0 < 37) (hc : ¬16 ∣ 37) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=37 :=
  by exact ⟨2, by decide, 1, 2, 5, by norm_num⟩
private theorem exists_38 (hn : 0 < 38) (hc : ¬16 ∣ 38) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=38 :=
  by exact ⟨2, by decide, 0, 1, 6, by norm_num⟩
private theorem exists_39 (hn : 0 < 39) (hc : ¬16 ∣ 39) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=39 :=
  by exact ⟨10, by decide, 1, 1, 5, by norm_num⟩
private theorem exists_40 (hn : 0 < 40) (hc : ¬16 ∣ 40) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=40 :=
  by exact ⟨2, by decide, 1, 0, 6, by norm_num⟩
private theorem exists_41 (hn : 0 < 41) (hc : ¬16 ∣ 41) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=41 :=
  by exact ⟨2, by decide, 0, 4, 3, by norm_num⟩
private theorem exists_42 (hn : 0 < 42) (hc : ¬16 ∣ 42) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=42 :=
  by exact ⟨2, by decide, 1, 1, 6, by norm_num⟩
private theorem exists_43 (hn : 0 < 43) (hc : ¬16 ∣ 43) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=43 :=
  by exact ⟨2, by decide, 0, 3, 5, by norm_num⟩
private theorem exists_44 (hn : 0 < 44) (hc : ¬16 ∣ 44) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=44 :=
  by exact ⟨2, by decide, 0, 2, 6, by norm_num⟩
private theorem exists_45 (hn : 0 < 45) (hc : ¬16 ∣ 45) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=45 :=
  by exact ⟨2, by decide, 1, 4, 3, by norm_num⟩
private theorem exists_46 (hn : 0 < 46) (hc : ¬16 ∣ 46) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=46 :=
  by exact ⟨5, by decide, 0, 3, 1, by norm_num⟩
private theorem exists_47 (hn : 0 < 47) (hc : ¬16 ∣ 47) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=47 :=
  by exact ⟨2, by decide, 1, 3, 5, by norm_num⟩
private theorem exists_48 (hn : 0 < 48) (hc : ¬16 ∣ 48) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=48 :=
  by exact absurd (by decide) hc
private theorem exists_49 (hn : 0 < 49) (hc : ¬16 ∣ 49) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=49 :=
  by exact ⟨2, by decide, 0, 0, 7, by norm_num⟩
private theorem exists_50 (hn : 0 < 50) (hc : ¬16 ∣ 50) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=50 :=
  by exact ⟨2, by decide, 0, 5, 0, by norm_num⟩
private theorem exists_51 (hn : 0 < 51) (hc : ¬16 ∣ 51) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=51 :=
  by exact ⟨2, by decide, 0, 1, 7, by norm_num⟩
private theorem exists_52 (hn : 0 < 52) (hc : ¬16 ∣ 52) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=52 :=
  by exact ⟨2, by decide, 1, 4, 4, by norm_num⟩
private theorem exists_53 (hn : 0 < 53) (hc : ¬16 ∣ 53) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=53 :=
  by exact ⟨2, by decide, 1, 0, 7, by norm_num⟩
private theorem exists_54 (hn : 0 < 54) (hc : ¬16 ∣ 54) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=54 :=
  by exact ⟨2, by decide, 0, 3, 6, by norm_num⟩
private theorem exists_55 (hn : 0 < 55) (hc : ¬16 ∣ 55) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=55 :=
  by exact ⟨2, by decide, 1, 1, 7, by norm_num⟩
private theorem exists_56 (hn : 0 < 56) (hc : ¬16 ∣ 56) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=56 :=
  by exact ⟨5, by decide, 0, 2, 6, by norm_num⟩
private theorem exists_57 (hn : 0 < 57) (hc : ¬16 ∣ 57) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=57 :=
  by exact ⟨2, by decide, 0, 2, 7, by norm_num⟩
private theorem exists_58 (hn : 0 < 58) (hc : ¬16 ∣ 58) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=58 :=
  by exact ⟨2, by decide, 1, 3, 6, by norm_num⟩
private theorem exists_59 (hn : 0 < 59) (hc : ¬16 ∣ 59) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=59 :=
  by exact ⟨2, by decide, 0, 5, 3, by norm_num⟩
private theorem exists_60 (hn : 0 < 60) (hc : ¬16 ∣ 60) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=60 :=
  by exact ⟨5, by decide, 1, 2, 6, by norm_num⟩
private theorem exists_61 (hn : 0 < 61) (hc : ¬16 ∣ 61) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=61 :=
  by exact ⟨2, by decide, 1, 2, 7, by norm_num⟩
private theorem exists_62 (hn : 0 < 62) (hc : ¬16 ∣ 62) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=62 :=
  by exact ⟨13, by decide, 0, 1, 7, by norm_num⟩
private theorem exists_63 (hn : 0 < 63) (hc : ¬16 ∣ 63) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=63 :=
  by exact ⟨2, by decide, 1, 5, 3, by norm_num⟩
private theorem exists_64 (hn : 0 < 64) (hc : ¬16 ∣ 64) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=64 :=
  by exact absurd (by decide) hc
private theorem exists_65 (hn : 0 < 65) (hc : ¬16 ∣ 65) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=65 :=
  by exact ⟨2, by decide, 2, 0, 1, by norm_num⟩
private theorem exists_66 (hn : 0 < 66) (hc : ¬16 ∣ 66) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=66 :=
  by exact ⟨2, by decide, 0, 1, 8, by norm_num⟩
private theorem exists_67 (hn : 0 < 67) (hc : ¬16 ∣ 67) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=67 :=
  by exact ⟨2, by decide, 0, 3, 7, by norm_num⟩
private theorem exists_68 (hn : 0 < 68) (hc : ¬16 ∣ 68) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=68 :=
  by exact ⟨2, by decide, 0, 4, 6, by norm_num⟩
private theorem exists_69 (hn : 0 < 69) (hc : ¬16 ∣ 69) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=69 :=
  by exact ⟨5, by decide, 0, 1, 8, by norm_num⟩
private theorem exists_70 (hn : 0 < 70) (hc : ¬16 ∣ 70) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=70 :=
  by exact ⟨2, by decide, 1, 1, 8, by norm_num⟩
private theorem exists_71 (hn : 0 < 71) (hc : ¬16 ∣ 71) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=71 :=
  by exact ⟨2, by decide, 1, 3, 7, by norm_num⟩
private theorem exists_72 (hn : 0 < 72) (hc : ¬16 ∣ 72) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=72 :=
  by exact ⟨2, by decide, 0, 2, 8, by norm_num⟩
private theorem exists_73 (hn : 0 < 73) (hc : ¬16 ∣ 73) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=73 :=
  by exact ⟨2, by decide, 0, 6, 1, by norm_num⟩
private theorem exists_74 (hn : 0 < 74) (hc : ¬16 ∣ 74) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=74 :=
  by exact ⟨5, by decide, 1, 3, 5, by norm_num⟩
private theorem exists_75 (hn : 0 < 75) (hc : ¬16 ∣ 75) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=75 :=
  by exact ⟨2, by decide, 0, 5, 5, by norm_num⟩
private theorem exists_76 (hn : 0 < 76) (hc : ¬16 ∣ 76) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=76 :=
  by exact ⟨2, by decide, 0, 6, 2, by norm_num⟩
private theorem exists_77 (hn : 0 < 77) (hc : ¬16 ∣ 77) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=77 :=
  by exact ⟨2, by decide, 1, 6, 1, by norm_num⟩
private theorem exists_78 (hn : 0 < 78) (hc : ¬16 ∣ 78) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=78 :=
  by exact ⟨5, by decide, 2, 1, 3, by norm_num⟩
private theorem exists_79 (hn : 0 < 79) (hc : ¬16 ∣ 79) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=79 :=
  by exact ⟨2, by decide, 1, 5, 5, by norm_num⟩
private theorem exists_80 (hn : 0 < 80) (hc : ¬16 ∣ 80) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=80 :=
  by exact absurd (by decide) hc
private theorem exists_81 (hn : 0 < 81) (hc : ¬16 ∣ 81) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=81 :=
  by exact ⟨2, by decide, 0, 0, 9, by norm_num⟩
private theorem exists_82 (hn : 0 < 82) (hc : ¬16 ∣ 82) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=82 :=
  by exact ⟨2, by decide, 0, 3, 8, by norm_num⟩
private theorem exists_83 (hn : 0 < 83) (hc : ¬16 ∣ 83) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=83 :=
  by exact ⟨2, by decide, 0, 1, 9, by norm_num⟩
private theorem exists_84 (hn : 0 < 84) (hc : ¬16 ∣ 84) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=84 :=
  by exact ⟨5, by decide, 0, 2, 8, by norm_num⟩
private theorem exists_85 (hn : 0 < 85) (hc : ¬16 ∣ 85) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=85 :=
  by exact ⟨2, by decide, 1, 0, 9, by norm_num⟩
private theorem exists_86 (hn : 0 < 86) (hc : ¬16 ∣ 86) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=86 :=
  by exact ⟨2, by decide, 0, 5, 6, by norm_num⟩
private theorem exists_87 (hn : 0 < 87) (hc : ¬16 ∣ 87) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=87 :=
  by exact ⟨2, by decide, 1, 1, 9, by norm_num⟩
private theorem exists_88 (hn : 0 < 88) (hc : ¬16 ∣ 88) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=88 :=
  by exact ⟨2, by decide, 0, 6, 4, by norm_num⟩
private theorem exists_89 (hn : 0 < 89) (hc : ¬16 ∣ 89) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=89 :=
  by exact ⟨2, by decide, 0, 2, 9, by norm_num⟩
private theorem exists_90 (hn : 0 < 90) (hc : ¬16 ∣ 90) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=90 :=
  by exact ⟨2, by decide, 1, 5, 6, by norm_num⟩
private theorem exists_91 (hn : 0 < 91) (hc : ¬16 ∣ 91) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=91 :=
  by exact ⟨2, by decide, 2, 1, 5, by norm_num⟩
private theorem exists_92 (hn : 0 < 92) (hc : ¬16 ∣ 92) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=92 :=
  by exact ⟨2, by decide, 1, 6, 4, by norm_num⟩
private theorem exists_93 (hn : 0 < 93) (hc : ¬16 ∣ 93) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=93 :=
  by exact ⟨2, by decide, 1, 2, 9, by norm_num⟩
private theorem exists_94 (hn : 0 < 94) (hc : ¬16 ∣ 94) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=94 :=
  by exact ⟨5, by decide, 0, 3, 7, by norm_num⟩
private theorem exists_95 (hn : 0 < 95) (hc : ¬16 ∣ 95) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=95 :=
  by exact ⟨10, by decide, 1, 1, 9, by norm_num⟩
private theorem exists_96 (hn : 0 < 96) (hc : ¬16 ∣ 96) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=96 :=
  by exact absurd (by decide) hc
private theorem exists_97 (hn : 0 < 97) (hc : ¬16 ∣ 97) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=97 :=
  by exact ⟨2, by decide, 0, 6, 5, by norm_num⟩
private theorem exists_98 (hn : 0 < 98) (hc : ¬16 ∣ 98) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=98 :=
  by exact ⟨2, by decide, 0, 7, 0, by norm_num⟩
private theorem exists_99 (hn : 0 < 99) (hc : ¬16 ∣ 99) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=99 :=
  by exact ⟨2, by decide, 0, 3, 9, by norm_num⟩
private theorem exists_100 (hn : 0 < 100) (hc : ¬16 ∣ 100) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=100 :=
  by exact ⟨2, by decide, 0, 0, 10, by norm_num⟩
private theorem exists_101 (hn : 0 < 101) (hc : ¬16 ∣ 101) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=101 :=
  by exact ⟨2, by decide, 1, 6, 5, by norm_num⟩
private theorem exists_102 (hn : 0 < 102) (hc : ¬16 ∣ 102) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=102 :=
  by exact ⟨2, by decide, 0, 1, 10, by norm_num⟩
private theorem exists_103 (hn : 0 < 103) (hc : ¬16 ∣ 103) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=103 :=
  by exact ⟨2, by decide, 1, 3, 9, by norm_num⟩
private theorem exists_104 (hn : 0 < 104) (hc : ¬16 ∣ 104) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=104 :=
  by exact ⟨2, by decide, 1, 0, 10, by norm_num⟩
private theorem exists_105 (hn : 0 < 105) (hc : ¬16 ∣ 105) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=105 :=
  by exact ⟨2, by decide, 2, 4, 3, by norm_num⟩
private theorem exists_106 (hn : 0 < 106) (hc : ¬16 ∣ 106) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=106 :=
  by exact ⟨2, by decide, 1, 1, 10, by norm_num⟩
private theorem exists_107 (hn : 0 < 107) (hc : ¬16 ∣ 107) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=107 :=
  by exact ⟨2, by decide, 0, 7, 3, by norm_num⟩
private theorem exists_108 (hn : 0 < 108) (hc : ¬16 ∣ 108) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=108 :=
  by exact ⟨2, by decide, 0, 2, 10, by norm_num⟩
private theorem exists_109 (hn : 0 < 109) (hc : ¬16 ∣ 109) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=109 :=
  by exact ⟨5, by decide, 0, 3, 8, by norm_num⟩
private theorem exists_110 (hn : 0 < 110) (hc : ¬16 ∣ 110) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=110 :=
  by exact ⟨5, by decide, 2, 3, 1, by norm_num⟩
private theorem exists_111 (hn : 0 < 111) (hc : ¬16 ∣ 111) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=111 :=
  by exact ⟨2, by decide, 1, 7, 3, by norm_num⟩
private theorem exists_112 (hn : 0 < 112) (hc : ¬16 ∣ 112) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=112 :=
  by exact absurd (by decide) hc
private theorem exists_113 (hn : 0 < 113) (hc : ¬16 ∣ 113) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=113 :=
  by exact ⟨2, by decide, 0, 4, 9, by norm_num⟩
private theorem exists_114 (hn : 0 < 114) (hc : ¬16 ∣ 114) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=114 :=
  by exact ⟨2, by decide, 0, 5, 8, by norm_num⟩
private theorem exists_115 (hn : 0 < 115) (hc : ¬16 ∣ 115) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=115 :=
  by exact ⟨2, by decide, 2, 1, 7, by norm_num⟩
private theorem exists_116 (hn : 0 < 116) (hc : ¬16 ∣ 116) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=116 :=
  by exact ⟨5, by decide, 0, 4, 6, by norm_num⟩
private theorem exists_117 (hn : 0 < 117) (hc : ¬16 ∣ 117) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=117 :=
  by exact ⟨2, by decide, 1, 4, 9, by norm_num⟩
private theorem exists_118 (hn : 0 < 118) (hc : ¬16 ∣ 118) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=118 :=
  by exact ⟨2, by decide, 0, 3, 10, by norm_num⟩
private theorem exists_119 (hn : 0 < 119) (hc : ¬16 ∣ 119) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=119 :=
  by exact ⟨10, by decide, 1, 3, 5, by norm_num⟩
private theorem exists_120 (hn : 0 < 120) (hc : ¬16 ∣ 120) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=120 :=
  by exact ⟨5, by decide, 0, 2, 10, by norm_num⟩
private theorem exists_121 (hn : 0 < 121) (hc : ¬16 ∣ 121) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=121 :=
  by exact ⟨2, by decide, 0, 0, 11, by norm_num⟩
private theorem exists_122 (hn : 0 < 122) (hc : ¬16 ∣ 122) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=122 :=
  by exact ⟨2, by decide, 1, 3, 10, by norm_num⟩
private theorem exists_123 (hn : 0 < 123) (hc : ¬16 ∣ 123) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=123 :=
  by exact ⟨2, by decide, 0, 1, 11, by norm_num⟩
private theorem exists_124 (hn : 0 < 124) (hc : ¬16 ∣ 124) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=124 :=
  by exact ⟨5, by decide, 1, 2, 10, by norm_num⟩
private theorem exists_125 (hn : 0 < 125) (hc : ¬16 ∣ 125) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=125 :=
  by exact ⟨2, by decide, 1, 0, 11, by norm_num⟩
private theorem exists_126 (hn : 0 < 126) (hc : ¬16 ∣ 126) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=126 :=
  by exact ⟨5, by decide, 0, 1, 11, by norm_num⟩
private theorem exists_127 (hn : 0 < 127) (hc : ¬16 ∣ 127) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=127 :=
  by exact ⟨2, by decide, 1, 1, 11, by norm_num⟩
private theorem exists_128 (hn : 0 < 128) (hc : ¬16 ∣ 128) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=128 :=
  by exact absurd (by decide) hc
private theorem exists_129 (hn : 0 < 129) (hc : ¬16 ∣ 129) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=129 :=
  by exact ⟨2, by decide, 0, 2, 11, by norm_num⟩
private theorem exists_130 (hn : 0 < 130) (hc : ¬16 ∣ 130) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=130 :=
  by exact ⟨2, by decide, 2, 1, 8, by norm_num⟩
private theorem exists_131 (hn : 0 < 131) (hc : ¬16 ∣ 131) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=131 :=
  by exact ⟨2, by decide, 0, 5, 9, by norm_num⟩
private theorem exists_132 (hn : 0 < 132) (hc : ¬16 ∣ 132) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=132 :=
  by exact ⟨2, by decide, 0, 4, 10, by norm_num⟩
private theorem exists_133 (hn : 0 < 133) (hc : ¬16 ∣ 133) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=133 :=
  by exact ⟨2, by decide, 1, 2, 11, by norm_num⟩
private theorem exists_134 (hn : 0 < 134) (hc : ¬16 ∣ 134) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=134 :=
  by exact ⟨2, by decide, 0, 7, 6, by norm_num⟩
private theorem exists_135 (hn : 0 < 135) (hc : ¬16 ∣ 135) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=135 :=
  by exact ⟨2, by decide, 1, 5, 9, by norm_num⟩
private theorem exists_136 (hn : 0 < 136) (hc : ¬16 ∣ 136) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=136 :=
  by exact ⟨2, by decide, 0, 6, 8, by norm_num⟩
private theorem exists_137 (hn : 0 < 137) (hc : ¬16 ∣ 137) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=137 :=
  by exact ⟨2, by decide, 0, 8, 3, by norm_num⟩
private theorem exists_138 (hn : 0 < 138) (hc : ¬16 ∣ 138) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=138 :=
  by exact ⟨2, by decide, 1, 7, 6, by norm_num⟩
private theorem exists_139 (hn : 0 < 139) (hc : ¬16 ∣ 139) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=139 :=
  by exact ⟨2, by decide, 0, 3, 11, by norm_num⟩
private theorem exists_140 (hn : 0 < 140) (hc : ¬16 ∣ 140) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=140 :=
  by exact ⟨2, by decide, 1, 6, 8, by norm_num⟩
private theorem exists_141 (hn : 0 < 141) (hc : ¬16 ∣ 141) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=141 :=
  by exact ⟨2, by decide, 1, 8, 3, by norm_num⟩
private theorem exists_142 (hn : 0 < 142) (hc : ¬16 ∣ 142) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=142 :=
  by exact ⟨13, by decide, 0, 3, 5, by norm_num⟩
private theorem exists_143 (hn : 0 < 143) (hc : ¬16 ∣ 143) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=143 :=
  by exact ⟨2, by decide, 1, 3, 11, by norm_num⟩
private theorem exists_144 (hn : 0 < 144) (hc : ¬16 ∣ 144) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=144 :=
  by exact absurd (by decide) hc
private theorem exists_145 (hn : 0 < 145) (hc : ¬16 ∣ 145) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=145 :=
  by exact ⟨2, by decide, 2, 0, 9, by norm_num⟩
private theorem exists_146 (hn : 0 < 146) (hc : ¬16 ∣ 146) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=146 :=
  by exact ⟨2, by decide, 0, 1, 12, by norm_num⟩
private theorem exists_147 (hn : 0 < 147) (hc : ¬16 ∣ 147) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=147 :=
  by exact ⟨2, by decide, 0, 7, 7, by norm_num⟩
private theorem exists_148 (hn : 0 < 148) (hc : ¬16 ∣ 148) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=148 :=
  by exact ⟨2, by decide, 1, 0, 12, by norm_num⟩
private theorem exists_149 (hn : 0 < 149) (hc : ¬16 ∣ 149) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=149 :=
  by exact ⟨5, by decide, 0, 1, 12, by norm_num⟩
private theorem exists_150 (hn : 0 < 150) (hc : ¬16 ∣ 150) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=150 :=
  by exact ⟨2, by decide, 0, 5, 10, by norm_num⟩
private theorem exists_block_1_20 (n : ℕ) (hlo : 1 ≤ n) (hhi : n ≤ 20) (hn : 0 < n) (hc : ¬16 ∣ n) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact exists_1 hn hc
  · exact exists_2 hn hc
  · exact exists_3 hn hc
  · exact exists_4 hn hc
  · exact exists_5 hn hc
  · exact exists_6 hn hc
  · exact exists_7 hn hc
  · exact exists_8 hn hc
  · exact exists_9 hn hc
  · exact exists_10 hn hc
  · exact exists_11 hn hc
  · exact exists_12 hn hc
  · exact exists_13 hn hc
  · exact exists_14 hn hc
  · exact exists_15 hn hc
  · exact exists_16 hn hc
  · exact exists_17 hn hc
  · exact exists_18 hn hc
  · exact exists_19 hn hc
  · exact exists_20 hn hc
private theorem exists_block_21_40 (n : ℕ) (hlo : 21 ≤ n) (hhi : n ≤ 40) (hn : 0 < n) (hc : ¬16 ∣ n) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact exists_21 hn hc
  · exact exists_22 hn hc
  · exact exists_23 hn hc
  · exact exists_24 hn hc
  · exact exists_25 hn hc
  · exact exists_26 hn hc
  · exact exists_27 hn hc
  · exact exists_28 hn hc
  · exact exists_29 hn hc
  · exact exists_30 hn hc
  · exact exists_31 hn hc
  · exact exists_32 hn hc
  · exact exists_33 hn hc
  · exact exists_34 hn hc
  · exact exists_35 hn hc
  · exact exists_36 hn hc
  · exact exists_37 hn hc
  · exact exists_38 hn hc
  · exact exists_39 hn hc
  · exact exists_40 hn hc
private theorem exists_block_41_60 (n : ℕ) (hlo : 41 ≤ n) (hhi : n ≤ 60) (hn : 0 < n) (hc : ¬16 ∣ n) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact exists_41 hn hc
  · exact exists_42 hn hc
  · exact exists_43 hn hc
  · exact exists_44 hn hc
  · exact exists_45 hn hc
  · exact exists_46 hn hc
  · exact exists_47 hn hc
  · exact exists_48 hn hc
  · exact exists_49 hn hc
  · exact exists_50 hn hc
  · exact exists_51 hn hc
  · exact exists_52 hn hc
  · exact exists_53 hn hc
  · exact exists_54 hn hc
  · exact exists_55 hn hc
  · exact exists_56 hn hc
  · exact exists_57 hn hc
  · exact exists_58 hn hc
  · exact exists_59 hn hc
  · exact exists_60 hn hc
private theorem exists_block_61_80 (n : ℕ) (hlo : 61 ≤ n) (hhi : n ≤ 80) (hn : 0 < n) (hc : ¬16 ∣ n) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact exists_61 hn hc
  · exact exists_62 hn hc
  · exact exists_63 hn hc
  · exact exists_64 hn hc
  · exact exists_65 hn hc
  · exact exists_66 hn hc
  · exact exists_67 hn hc
  · exact exists_68 hn hc
  · exact exists_69 hn hc
  · exact exists_70 hn hc
  · exact exists_71 hn hc
  · exact exists_72 hn hc
  · exact exists_73 hn hc
  · exact exists_74 hn hc
  · exact exists_75 hn hc
  · exact exists_76 hn hc
  · exact exists_77 hn hc
  · exact exists_78 hn hc
  · exact exists_79 hn hc
  · exact exists_80 hn hc
private theorem exists_block_81_100 (n : ℕ) (hlo : 81 ≤ n) (hhi : n ≤ 100) (hn : 0 < n) (hc : ¬16 ∣ n) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact exists_81 hn hc
  · exact exists_82 hn hc
  · exact exists_83 hn hc
  · exact exists_84 hn hc
  · exact exists_85 hn hc
  · exact exists_86 hn hc
  · exact exists_87 hn hc
  · exact exists_88 hn hc
  · exact exists_89 hn hc
  · exact exists_90 hn hc
  · exact exists_91 hn hc
  · exact exists_92 hn hc
  · exact exists_93 hn hc
  · exact exists_94 hn hc
  · exact exists_95 hn hc
  · exact exists_96 hn hc
  · exact exists_97 hn hc
  · exact exists_98 hn hc
  · exact exists_99 hn hc
  · exact exists_100 hn hc
private theorem exists_block_101_120 (n : ℕ) (hlo : 101 ≤ n) (hhi : n ≤ 120) (hn : 0 < n) (hc : ¬16 ∣ n) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact exists_101 hn hc
  · exact exists_102 hn hc
  · exact exists_103 hn hc
  · exact exists_104 hn hc
  · exact exists_105 hn hc
  · exact exists_106 hn hc
  · exact exists_107 hn hc
  · exact exists_108 hn hc
  · exact exists_109 hn hc
  · exact exists_110 hn hc
  · exact exists_111 hn hc
  · exact exists_112 hn hc
  · exact exists_113 hn hc
  · exact exists_114 hn hc
  · exact exists_115 hn hc
  · exact exists_116 hn hc
  · exact exists_117 hn hc
  · exact exists_118 hn hc
  · exact exists_119 hn hc
  · exact exists_120 hn hc
private theorem exists_block_121_140 (n : ℕ) (hlo : 121 ≤ n) (hhi : n ≤ 140) (hn : 0 < n) (hc : ¬16 ∣ n) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact exists_121 hn hc
  · exact exists_122 hn hc
  · exact exists_123 hn hc
  · exact exists_124 hn hc
  · exact exists_125 hn hc
  · exact exists_126 hn hc
  · exact exists_127 hn hc
  · exact exists_128 hn hc
  · exact exists_129 hn hc
  · exact exists_130 hn hc
  · exact exists_131 hn hc
  · exact exists_132 hn hc
  · exact exists_133 hn hc
  · exact exists_134 hn hc
  · exact exists_135 hn hc
  · exact exists_136 hn hc
  · exact exists_137 hn hc
  · exact exists_138 hn hc
  · exact exists_139 hn hc
  · exact exists_140 hn hc
private theorem exists_block_141_150 (n : ℕ) (hlo : 141 ≤ n) (hhi : n ≤ 150) (hn : 0 < n) (hc : ¬16 ∣ n) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=n := by
  interval_cases n
  · exact exists_141 hn hc
  · exact exists_142 hn hc
  · exact exists_143 hn hc
  · exact exists_144 hn hc
  · exact exists_145 hn hc
  · exact exists_146 hn hc
  · exact exists_147 hn hc
  · exact exists_148 hn hc
  · exact exists_149 hn hc
  · exact exists_150 hn hc

private theorem exists_of_range (n : ℕ) (hn : 0 < n) (hN : n ≤ 150) (hc : ¬16 ∣ n) :
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=n := by
  rcases Nat.lt_or_ge n 21 with h21 | h21
  · exact exists_block_1_20 n hn (Nat.lt_succ_iff.mp h21) hn hc
  rcases Nat.lt_or_ge n 41 with h41 | h41
  · exact exists_block_21_40 n h21 (Nat.lt_succ_iff.mp h41) hn hc
  rcases Nat.lt_or_ge n 61 with h61 | h61
  · exact exists_block_41_60 n h41 (Nat.lt_succ_iff.mp h61) hn hc
  rcases Nat.lt_or_ge n 81 with h81 | h81
  · exact exists_block_61_80 n h61 (Nat.lt_succ_iff.mp h81) hn hc
  rcases Nat.lt_or_ge n 101 with h101 | h101
  · exact exists_block_81_100 n h81 (Nat.lt_succ_iff.mp h101) hn hc
  rcases Nat.lt_or_ge n 121 with h121 | h121
  · exact exists_block_101_120 n h101 (Nat.lt_succ_iff.mp h121) hn hc
  rcases Nat.lt_or_ge n 141 with h141 | h141
  · exact exists_block_121_140 n h121 (Nat.lt_succ_iff.mp h141) hn hc
  exact exists_block_141_150 n h141 hN hn hc

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 150 → ¬16 ∣ n →
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=n

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → ¬16 ∣ n →
    ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=n

theorem H1_holds : H1 := by
  intro n hn hN hc
  exact exists_of_range n hn hN hc

theorem main : H1 → H2 → OMA.R_oeis_a282972_R1.H1 := by
  intro h1 h2 n hn hc
  rcases Nat.lt_or_ge 150 n with h | h
  · exact h2 n h hc
  · exact h1 n hn h hc

end OMA.R_oeis_a282972_R1_H1_R1
