import OMAReductions.R_oeis_a090680_R1
import Mathlib

/-
  Every n with 100 < n ≤ 250 has a prime strictly between n and n plus the least
  divisor of n that is at least the square root of n. The leftover is the same
  claim for every n > 250.
-/

namespace OMA.R_oeis_a090680_R1_H2_R1

private theorem prime_103 : Nat.Prime 103 := by norm_num
private theorem prime_107 : Nat.Prime 107 := by norm_num
private theorem prime_109 : Nat.Prime 109 := by norm_num
private theorem prime_113 : Nat.Prime 113 := by norm_num
private theorem prime_127 : Nat.Prime 127 := by norm_num
private theorem prime_131 : Nat.Prime 131 := by norm_num
private theorem prime_137 : Nat.Prime 137 := by norm_num
private theorem prime_139 : Nat.Prime 139 := by norm_num
private theorem prime_149 : Nat.Prime 149 := by norm_num
private theorem prime_151 : Nat.Prime 151 := by norm_num
private theorem prime_157 : Nat.Prime 157 := by norm_num
private theorem prime_163 : Nat.Prime 163 := by norm_num
private theorem prime_167 : Nat.Prime 167 := by norm_num
private theorem prime_173 : Nat.Prime 173 := by norm_num
private theorem prime_179 : Nat.Prime 179 := by norm_num
private theorem prime_181 : Nat.Prime 181 := by norm_num
private theorem prime_191 : Nat.Prime 191 := by norm_num
private theorem prime_193 : Nat.Prime 193 := by norm_num
private theorem prime_197 : Nat.Prime 197 := by norm_num
private theorem prime_199 : Nat.Prime 199 := by norm_num
private theorem prime_211 : Nat.Prime 211 := by norm_num
private theorem prime_223 : Nat.Prime 223 := by norm_num
private theorem prime_227 : Nat.Prime 227 := by norm_num
private theorem prime_229 : Nat.Prime 229 := by norm_num
private theorem prime_233 : Nat.Prime 233 := by norm_num
private theorem prime_239 : Nat.Prime 239 := by norm_num
private theorem prime_241 : Nat.Prime 241 := by norm_num
private theorem prime_251 : Nat.Prime 251 := by norm_num

private theorem A033677_101 : OMA.S_oeis_a090680.A033677 101 = 101 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 101 ∧ 101 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 101 ∈ s)
  · have hne : s.Nonempty := ⟨101, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 101 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 101 → (t ∣ 101 ∧ 101 ≤ t * t) → 101 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_101 :
    ∃ p : ℕ, p.Prime ∧ 101 < p ∧ p < 101 + OMA.S_oeis_a090680.A033677 101 := by
  refine ⟨103, prime_103, by decide, ?_⟩
  rw [A033677_101]
  decide
private theorem A033677_102 : OMA.S_oeis_a090680.A033677 102 = 17 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 102 ∧ 102 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 17 ∈ s)
  · have hne : s.Nonempty := ⟨17, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 102 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 102 → (t ∣ 102 ∧ 102 ≤ t * t) → 17 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_102 :
    ∃ p : ℕ, p.Prime ∧ 102 < p ∧ p < 102 + OMA.S_oeis_a090680.A033677 102 := by
  refine ⟨103, prime_103, by decide, ?_⟩
  rw [A033677_102]
  decide
private theorem A033677_103 : OMA.S_oeis_a090680.A033677 103 = 103 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 103 ∧ 103 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 103 ∈ s)
  · have hne : s.Nonempty := ⟨103, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 103 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 103 → (t ∣ 103 ∧ 103 ≤ t * t) → 103 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_103 :
    ∃ p : ℕ, p.Prime ∧ 103 < p ∧ p < 103 + OMA.S_oeis_a090680.A033677 103 := by
  refine ⟨107, prime_107, by decide, ?_⟩
  rw [A033677_103]
  decide
private theorem A033677_104 : OMA.S_oeis_a090680.A033677 104 = 13 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 104 ∧ 104 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 13 ∈ s)
  · have hne : s.Nonempty := ⟨13, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 104 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 104 → (t ∣ 104 ∧ 104 ≤ t * t) → 13 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_104 :
    ∃ p : ℕ, p.Prime ∧ 104 < p ∧ p < 104 + OMA.S_oeis_a090680.A033677 104 := by
  refine ⟨107, prime_107, by decide, ?_⟩
  rw [A033677_104]
  decide
private theorem A033677_105 : OMA.S_oeis_a090680.A033677 105 = 15 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 105 ∧ 105 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 15 ∈ s)
  · have hne : s.Nonempty := ⟨15, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 105 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 105 → (t ∣ 105 ∧ 105 ≤ t * t) → 15 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_105 :
    ∃ p : ℕ, p.Prime ∧ 105 < p ∧ p < 105 + OMA.S_oeis_a090680.A033677 105 := by
  refine ⟨107, prime_107, by decide, ?_⟩
  rw [A033677_105]
  decide
private theorem A033677_106 : OMA.S_oeis_a090680.A033677 106 = 53 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 106 ∧ 106 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 53 ∈ s)
  · have hne : s.Nonempty := ⟨53, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 106 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 106 → (t ∣ 106 ∧ 106 ≤ t * t) → 53 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_106 :
    ∃ p : ℕ, p.Prime ∧ 106 < p ∧ p < 106 + OMA.S_oeis_a090680.A033677 106 := by
  refine ⟨107, prime_107, by decide, ?_⟩
  rw [A033677_106]
  decide
private theorem A033677_107 : OMA.S_oeis_a090680.A033677 107 = 107 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 107 ∧ 107 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 107 ∈ s)
  · have hne : s.Nonempty := ⟨107, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 107 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 107 → (t ∣ 107 ∧ 107 ≤ t * t) → 107 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_107 :
    ∃ p : ℕ, p.Prime ∧ 107 < p ∧ p < 107 + OMA.S_oeis_a090680.A033677 107 := by
  refine ⟨109, prime_109, by decide, ?_⟩
  rw [A033677_107]
  decide
private theorem A033677_108 : OMA.S_oeis_a090680.A033677 108 = 12 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 108 ∧ 108 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 12 ∈ s)
  · have hne : s.Nonempty := ⟨12, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 108 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 108 → (t ∣ 108 ∧ 108 ≤ t * t) → 12 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_108 :
    ∃ p : ℕ, p.Prime ∧ 108 < p ∧ p < 108 + OMA.S_oeis_a090680.A033677 108 := by
  refine ⟨109, prime_109, by decide, ?_⟩
  rw [A033677_108]
  decide
private theorem A033677_109 : OMA.S_oeis_a090680.A033677 109 = 109 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 109 ∧ 109 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 109 ∈ s)
  · have hne : s.Nonempty := ⟨109, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 109 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 109 → (t ∣ 109 ∧ 109 ≤ t * t) → 109 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_109 :
    ∃ p : ℕ, p.Prime ∧ 109 < p ∧ p < 109 + OMA.S_oeis_a090680.A033677 109 := by
  refine ⟨113, prime_113, by decide, ?_⟩
  rw [A033677_109]
  decide
private theorem A033677_110 : OMA.S_oeis_a090680.A033677 110 = 11 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 110 ∧ 110 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 11 ∈ s)
  · have hne : s.Nonempty := ⟨11, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 110 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 110 → (t ∣ 110 ∧ 110 ≤ t * t) → 11 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_110 :
    ∃ p : ℕ, p.Prime ∧ 110 < p ∧ p < 110 + OMA.S_oeis_a090680.A033677 110 := by
  refine ⟨113, prime_113, by decide, ?_⟩
  rw [A033677_110]
  decide
private theorem A033677_111 : OMA.S_oeis_a090680.A033677 111 = 37 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 111 ∧ 111 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 37 ∈ s)
  · have hne : s.Nonempty := ⟨37, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 111 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 111 → (t ∣ 111 ∧ 111 ≤ t * t) → 37 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_111 :
    ∃ p : ℕ, p.Prime ∧ 111 < p ∧ p < 111 + OMA.S_oeis_a090680.A033677 111 := by
  refine ⟨113, prime_113, by decide, ?_⟩
  rw [A033677_111]
  decide
private theorem A033677_112 : OMA.S_oeis_a090680.A033677 112 = 14 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 112 ∧ 112 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 14 ∈ s)
  · have hne : s.Nonempty := ⟨14, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 112 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 112 → (t ∣ 112 ∧ 112 ≤ t * t) → 14 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_112 :
    ∃ p : ℕ, p.Prime ∧ 112 < p ∧ p < 112 + OMA.S_oeis_a090680.A033677 112 := by
  refine ⟨113, prime_113, by decide, ?_⟩
  rw [A033677_112]
  decide
private theorem A033677_113 : OMA.S_oeis_a090680.A033677 113 = 113 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 113 ∧ 113 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 113 ∈ s)
  · have hne : s.Nonempty := ⟨113, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 113 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 113 → (t ∣ 113 ∧ 113 ≤ t * t) → 113 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_113 :
    ∃ p : ℕ, p.Prime ∧ 113 < p ∧ p < 113 + OMA.S_oeis_a090680.A033677 113 := by
  refine ⟨127, prime_127, by decide, ?_⟩
  rw [A033677_113]
  decide
private theorem A033677_114 : OMA.S_oeis_a090680.A033677 114 = 19 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 114 ∧ 114 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 19 ∈ s)
  · have hne : s.Nonempty := ⟨19, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 114 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 114 → (t ∣ 114 ∧ 114 ≤ t * t) → 19 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_114 :
    ∃ p : ℕ, p.Prime ∧ 114 < p ∧ p < 114 + OMA.S_oeis_a090680.A033677 114 := by
  refine ⟨127, prime_127, by decide, ?_⟩
  rw [A033677_114]
  decide
private theorem A033677_115 : OMA.S_oeis_a090680.A033677 115 = 23 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 115 ∧ 115 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 23 ∈ s)
  · have hne : s.Nonempty := ⟨23, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 115 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 115 → (t ∣ 115 ∧ 115 ≤ t * t) → 23 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_115 :
    ∃ p : ℕ, p.Prime ∧ 115 < p ∧ p < 115 + OMA.S_oeis_a090680.A033677 115 := by
  refine ⟨127, prime_127, by decide, ?_⟩
  rw [A033677_115]
  decide
private theorem A033677_116 : OMA.S_oeis_a090680.A033677 116 = 29 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 116 ∧ 116 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 29 ∈ s)
  · have hne : s.Nonempty := ⟨29, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 116 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 116 → (t ∣ 116 ∧ 116 ≤ t * t) → 29 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_116 :
    ∃ p : ℕ, p.Prime ∧ 116 < p ∧ p < 116 + OMA.S_oeis_a090680.A033677 116 := by
  refine ⟨127, prime_127, by decide, ?_⟩
  rw [A033677_116]
  decide
private theorem A033677_117 : OMA.S_oeis_a090680.A033677 117 = 13 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 117 ∧ 117 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 13 ∈ s)
  · have hne : s.Nonempty := ⟨13, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 117 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 117 → (t ∣ 117 ∧ 117 ≤ t * t) → 13 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_117 :
    ∃ p : ℕ, p.Prime ∧ 117 < p ∧ p < 117 + OMA.S_oeis_a090680.A033677 117 := by
  refine ⟨127, prime_127, by decide, ?_⟩
  rw [A033677_117]
  decide
private theorem A033677_118 : OMA.S_oeis_a090680.A033677 118 = 59 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 118 ∧ 118 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 59 ∈ s)
  · have hne : s.Nonempty := ⟨59, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 118 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 118 → (t ∣ 118 ∧ 118 ≤ t * t) → 59 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_118 :
    ∃ p : ℕ, p.Prime ∧ 118 < p ∧ p < 118 + OMA.S_oeis_a090680.A033677 118 := by
  refine ⟨127, prime_127, by decide, ?_⟩
  rw [A033677_118]
  decide
private theorem A033677_119 : OMA.S_oeis_a090680.A033677 119 = 17 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 119 ∧ 119 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 17 ∈ s)
  · have hne : s.Nonempty := ⟨17, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 119 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 119 → (t ∣ 119 ∧ 119 ≤ t * t) → 17 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_119 :
    ∃ p : ℕ, p.Prime ∧ 119 < p ∧ p < 119 + OMA.S_oeis_a090680.A033677 119 := by
  refine ⟨127, prime_127, by decide, ?_⟩
  rw [A033677_119]
  decide
private theorem A033677_120 : OMA.S_oeis_a090680.A033677 120 = 12 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 120 ∧ 120 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 12 ∈ s)
  · have hne : s.Nonempty := ⟨12, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 120 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 120 → (t ∣ 120 ∧ 120 ≤ t * t) → 12 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_120 :
    ∃ p : ℕ, p.Prime ∧ 120 < p ∧ p < 120 + OMA.S_oeis_a090680.A033677 120 := by
  refine ⟨127, prime_127, by decide, ?_⟩
  rw [A033677_120]
  decide
private theorem A033677_121 : OMA.S_oeis_a090680.A033677 121 = 11 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 121 ∧ 121 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 11 ∈ s)
  · have hne : s.Nonempty := ⟨11, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 121 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 121 → (t ∣ 121 ∧ 121 ≤ t * t) → 11 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_121 :
    ∃ p : ℕ, p.Prime ∧ 121 < p ∧ p < 121 + OMA.S_oeis_a090680.A033677 121 := by
  refine ⟨127, prime_127, by decide, ?_⟩
  rw [A033677_121]
  decide
private theorem A033677_122 : OMA.S_oeis_a090680.A033677 122 = 61 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 122 ∧ 122 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 61 ∈ s)
  · have hne : s.Nonempty := ⟨61, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 122 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 122 → (t ∣ 122 ∧ 122 ≤ t * t) → 61 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_122 :
    ∃ p : ℕ, p.Prime ∧ 122 < p ∧ p < 122 + OMA.S_oeis_a090680.A033677 122 := by
  refine ⟨127, prime_127, by decide, ?_⟩
  rw [A033677_122]
  decide
private theorem A033677_123 : OMA.S_oeis_a090680.A033677 123 = 41 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 123 ∧ 123 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 41 ∈ s)
  · have hne : s.Nonempty := ⟨41, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 123 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 123 → (t ∣ 123 ∧ 123 ≤ t * t) → 41 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_123 :
    ∃ p : ℕ, p.Prime ∧ 123 < p ∧ p < 123 + OMA.S_oeis_a090680.A033677 123 := by
  refine ⟨127, prime_127, by decide, ?_⟩
  rw [A033677_123]
  decide
private theorem A033677_124 : OMA.S_oeis_a090680.A033677 124 = 31 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 124 ∧ 124 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 31 ∈ s)
  · have hne : s.Nonempty := ⟨31, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 124 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 124 → (t ∣ 124 ∧ 124 ≤ t * t) → 31 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_124 :
    ∃ p : ℕ, p.Prime ∧ 124 < p ∧ p < 124 + OMA.S_oeis_a090680.A033677 124 := by
  refine ⟨127, prime_127, by decide, ?_⟩
  rw [A033677_124]
  decide
private theorem A033677_125 : OMA.S_oeis_a090680.A033677 125 = 25 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 125 ∧ 125 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 25 ∈ s)
  · have hne : s.Nonempty := ⟨25, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 125 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 125 → (t ∣ 125 ∧ 125 ≤ t * t) → 25 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_125 :
    ∃ p : ℕ, p.Prime ∧ 125 < p ∧ p < 125 + OMA.S_oeis_a090680.A033677 125 := by
  refine ⟨127, prime_127, by decide, ?_⟩
  rw [A033677_125]
  decide
private theorem A033677_126 : OMA.S_oeis_a090680.A033677 126 = 14 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 126 ∧ 126 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 14 ∈ s)
  · have hne : s.Nonempty := ⟨14, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 126 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 126 → (t ∣ 126 ∧ 126 ≤ t * t) → 14 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_126 :
    ∃ p : ℕ, p.Prime ∧ 126 < p ∧ p < 126 + OMA.S_oeis_a090680.A033677 126 := by
  refine ⟨127, prime_127, by decide, ?_⟩
  rw [A033677_126]
  decide
private theorem A033677_127 : OMA.S_oeis_a090680.A033677 127 = 127 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 127 ∧ 127 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 127 ∈ s)
  · have hne : s.Nonempty := ⟨127, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 127 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 127 → (t ∣ 127 ∧ 127 ≤ t * t) → 127 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_127 :
    ∃ p : ℕ, p.Prime ∧ 127 < p ∧ p < 127 + OMA.S_oeis_a090680.A033677 127 := by
  refine ⟨131, prime_131, by decide, ?_⟩
  rw [A033677_127]
  decide
private theorem A033677_128 : OMA.S_oeis_a090680.A033677 128 = 16 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 128 ∧ 128 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 16 ∈ s)
  · have hne : s.Nonempty := ⟨16, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 128 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 128 → (t ∣ 128 ∧ 128 ≤ t * t) → 16 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_128 :
    ∃ p : ℕ, p.Prime ∧ 128 < p ∧ p < 128 + OMA.S_oeis_a090680.A033677 128 := by
  refine ⟨131, prime_131, by decide, ?_⟩
  rw [A033677_128]
  decide
private theorem A033677_129 : OMA.S_oeis_a090680.A033677 129 = 43 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 129 ∧ 129 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 43 ∈ s)
  · have hne : s.Nonempty := ⟨43, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 129 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 129 → (t ∣ 129 ∧ 129 ≤ t * t) → 43 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_129 :
    ∃ p : ℕ, p.Prime ∧ 129 < p ∧ p < 129 + OMA.S_oeis_a090680.A033677 129 := by
  refine ⟨131, prime_131, by decide, ?_⟩
  rw [A033677_129]
  decide
private theorem A033677_130 : OMA.S_oeis_a090680.A033677 130 = 13 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 130 ∧ 130 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 13 ∈ s)
  · have hne : s.Nonempty := ⟨13, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 130 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 130 → (t ∣ 130 ∧ 130 ≤ t * t) → 13 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_130 :
    ∃ p : ℕ, p.Prime ∧ 130 < p ∧ p < 130 + OMA.S_oeis_a090680.A033677 130 := by
  refine ⟨131, prime_131, by decide, ?_⟩
  rw [A033677_130]
  decide
private theorem A033677_131 : OMA.S_oeis_a090680.A033677 131 = 131 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 131 ∧ 131 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 131 ∈ s)
  · have hne : s.Nonempty := ⟨131, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 131 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 131 → (t ∣ 131 ∧ 131 ≤ t * t) → 131 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_131 :
    ∃ p : ℕ, p.Prime ∧ 131 < p ∧ p < 131 + OMA.S_oeis_a090680.A033677 131 := by
  refine ⟨137, prime_137, by decide, ?_⟩
  rw [A033677_131]
  decide
private theorem A033677_132 : OMA.S_oeis_a090680.A033677 132 = 12 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 132 ∧ 132 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 12 ∈ s)
  · have hne : s.Nonempty := ⟨12, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 132 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 132 → (t ∣ 132 ∧ 132 ≤ t * t) → 12 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_132 :
    ∃ p : ℕ, p.Prime ∧ 132 < p ∧ p < 132 + OMA.S_oeis_a090680.A033677 132 := by
  refine ⟨137, prime_137, by decide, ?_⟩
  rw [A033677_132]
  decide
private theorem A033677_133 : OMA.S_oeis_a090680.A033677 133 = 19 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 133 ∧ 133 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 19 ∈ s)
  · have hne : s.Nonempty := ⟨19, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 133 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 133 → (t ∣ 133 ∧ 133 ≤ t * t) → 19 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_133 :
    ∃ p : ℕ, p.Prime ∧ 133 < p ∧ p < 133 + OMA.S_oeis_a090680.A033677 133 := by
  refine ⟨137, prime_137, by decide, ?_⟩
  rw [A033677_133]
  decide
private theorem A033677_134 : OMA.S_oeis_a090680.A033677 134 = 67 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 134 ∧ 134 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 67 ∈ s)
  · have hne : s.Nonempty := ⟨67, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 134 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 134 → (t ∣ 134 ∧ 134 ≤ t * t) → 67 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_134 :
    ∃ p : ℕ, p.Prime ∧ 134 < p ∧ p < 134 + OMA.S_oeis_a090680.A033677 134 := by
  refine ⟨137, prime_137, by decide, ?_⟩
  rw [A033677_134]
  decide
private theorem A033677_135 : OMA.S_oeis_a090680.A033677 135 = 15 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 135 ∧ 135 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 15 ∈ s)
  · have hne : s.Nonempty := ⟨15, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 135 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 135 → (t ∣ 135 ∧ 135 ≤ t * t) → 15 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_135 :
    ∃ p : ℕ, p.Prime ∧ 135 < p ∧ p < 135 + OMA.S_oeis_a090680.A033677 135 := by
  refine ⟨137, prime_137, by decide, ?_⟩
  rw [A033677_135]
  decide
private theorem A033677_136 : OMA.S_oeis_a090680.A033677 136 = 17 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 136 ∧ 136 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 17 ∈ s)
  · have hne : s.Nonempty := ⟨17, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 136 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 136 → (t ∣ 136 ∧ 136 ≤ t * t) → 17 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_136 :
    ∃ p : ℕ, p.Prime ∧ 136 < p ∧ p < 136 + OMA.S_oeis_a090680.A033677 136 := by
  refine ⟨137, prime_137, by decide, ?_⟩
  rw [A033677_136]
  decide
private theorem A033677_137 : OMA.S_oeis_a090680.A033677 137 = 137 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 137 ∧ 137 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 137 ∈ s)
  · have hne : s.Nonempty := ⟨137, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 137 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 137 → (t ∣ 137 ∧ 137 ≤ t * t) → 137 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_137 :
    ∃ p : ℕ, p.Prime ∧ 137 < p ∧ p < 137 + OMA.S_oeis_a090680.A033677 137 := by
  refine ⟨139, prime_139, by decide, ?_⟩
  rw [A033677_137]
  decide
private theorem A033677_138 : OMA.S_oeis_a090680.A033677 138 = 23 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 138 ∧ 138 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 23 ∈ s)
  · have hne : s.Nonempty := ⟨23, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 138 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 138 → (t ∣ 138 ∧ 138 ≤ t * t) → 23 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_138 :
    ∃ p : ℕ, p.Prime ∧ 138 < p ∧ p < 138 + OMA.S_oeis_a090680.A033677 138 := by
  refine ⟨139, prime_139, by decide, ?_⟩
  rw [A033677_138]
  decide
private theorem A033677_139 : OMA.S_oeis_a090680.A033677 139 = 139 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 139 ∧ 139 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 139 ∈ s)
  · have hne : s.Nonempty := ⟨139, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 139 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 139 → (t ∣ 139 ∧ 139 ≤ t * t) → 139 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_139 :
    ∃ p : ℕ, p.Prime ∧ 139 < p ∧ p < 139 + OMA.S_oeis_a090680.A033677 139 := by
  refine ⟨149, prime_149, by decide, ?_⟩
  rw [A033677_139]
  decide
private theorem A033677_140 : OMA.S_oeis_a090680.A033677 140 = 14 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 140 ∧ 140 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 14 ∈ s)
  · have hne : s.Nonempty := ⟨14, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 140 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 140 → (t ∣ 140 ∧ 140 ≤ t * t) → 14 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_140 :
    ∃ p : ℕ, p.Prime ∧ 140 < p ∧ p < 140 + OMA.S_oeis_a090680.A033677 140 := by
  refine ⟨149, prime_149, by decide, ?_⟩
  rw [A033677_140]
  decide
private theorem A033677_141 : OMA.S_oeis_a090680.A033677 141 = 47 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 141 ∧ 141 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 47 ∈ s)
  · have hne : s.Nonempty := ⟨47, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 141 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 141 → (t ∣ 141 ∧ 141 ≤ t * t) → 47 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_141 :
    ∃ p : ℕ, p.Prime ∧ 141 < p ∧ p < 141 + OMA.S_oeis_a090680.A033677 141 := by
  refine ⟨149, prime_149, by decide, ?_⟩
  rw [A033677_141]
  decide
private theorem A033677_142 : OMA.S_oeis_a090680.A033677 142 = 71 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 142 ∧ 142 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 71 ∈ s)
  · have hne : s.Nonempty := ⟨71, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 142 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 142 → (t ∣ 142 ∧ 142 ≤ t * t) → 71 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_142 :
    ∃ p : ℕ, p.Prime ∧ 142 < p ∧ p < 142 + OMA.S_oeis_a090680.A033677 142 := by
  refine ⟨149, prime_149, by decide, ?_⟩
  rw [A033677_142]
  decide
private theorem A033677_143 : OMA.S_oeis_a090680.A033677 143 = 13 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 143 ∧ 143 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 13 ∈ s)
  · have hne : s.Nonempty := ⟨13, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 143 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 143 → (t ∣ 143 ∧ 143 ≤ t * t) → 13 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_143 :
    ∃ p : ℕ, p.Prime ∧ 143 < p ∧ p < 143 + OMA.S_oeis_a090680.A033677 143 := by
  refine ⟨149, prime_149, by decide, ?_⟩
  rw [A033677_143]
  decide
private theorem A033677_144 : OMA.S_oeis_a090680.A033677 144 = 12 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 144 ∧ 144 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 12 ∈ s)
  · have hne : s.Nonempty := ⟨12, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 144 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 144 → (t ∣ 144 ∧ 144 ≤ t * t) → 12 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_144 :
    ∃ p : ℕ, p.Prime ∧ 144 < p ∧ p < 144 + OMA.S_oeis_a090680.A033677 144 := by
  refine ⟨149, prime_149, by decide, ?_⟩
  rw [A033677_144]
  decide
private theorem A033677_145 : OMA.S_oeis_a090680.A033677 145 = 29 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 145 ∧ 145 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 29 ∈ s)
  · have hne : s.Nonempty := ⟨29, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 145 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 145 → (t ∣ 145 ∧ 145 ≤ t * t) → 29 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_145 :
    ∃ p : ℕ, p.Prime ∧ 145 < p ∧ p < 145 + OMA.S_oeis_a090680.A033677 145 := by
  refine ⟨149, prime_149, by decide, ?_⟩
  rw [A033677_145]
  decide
private theorem A033677_146 : OMA.S_oeis_a090680.A033677 146 = 73 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 146 ∧ 146 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 73 ∈ s)
  · have hne : s.Nonempty := ⟨73, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 146 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 146 → (t ∣ 146 ∧ 146 ≤ t * t) → 73 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_146 :
    ∃ p : ℕ, p.Prime ∧ 146 < p ∧ p < 146 + OMA.S_oeis_a090680.A033677 146 := by
  refine ⟨149, prime_149, by decide, ?_⟩
  rw [A033677_146]
  decide
private theorem A033677_147 : OMA.S_oeis_a090680.A033677 147 = 21 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 147 ∧ 147 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 21 ∈ s)
  · have hne : s.Nonempty := ⟨21, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 147 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 147 → (t ∣ 147 ∧ 147 ≤ t * t) → 21 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_147 :
    ∃ p : ℕ, p.Prime ∧ 147 < p ∧ p < 147 + OMA.S_oeis_a090680.A033677 147 := by
  refine ⟨149, prime_149, by decide, ?_⟩
  rw [A033677_147]
  decide
private theorem A033677_148 : OMA.S_oeis_a090680.A033677 148 = 37 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 148 ∧ 148 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 37 ∈ s)
  · have hne : s.Nonempty := ⟨37, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 148 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 148 → (t ∣ 148 ∧ 148 ≤ t * t) → 37 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_148 :
    ∃ p : ℕ, p.Prime ∧ 148 < p ∧ p < 148 + OMA.S_oeis_a090680.A033677 148 := by
  refine ⟨149, prime_149, by decide, ?_⟩
  rw [A033677_148]
  decide
private theorem A033677_149 : OMA.S_oeis_a090680.A033677 149 = 149 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 149 ∧ 149 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 149 ∈ s)
  · have hne : s.Nonempty := ⟨149, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 149 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 149 → (t ∣ 149 ∧ 149 ≤ t * t) → 149 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_149 :
    ∃ p : ℕ, p.Prime ∧ 149 < p ∧ p < 149 + OMA.S_oeis_a090680.A033677 149 := by
  refine ⟨151, prime_151, by decide, ?_⟩
  rw [A033677_149]
  decide
private theorem A033677_150 : OMA.S_oeis_a090680.A033677 150 = 15 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 150 ∧ 150 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 15 ∈ s)
  · have hne : s.Nonempty := ⟨15, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 150 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 150 → (t ∣ 150 ∧ 150 ≤ t * t) → 15 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_150 :
    ∃ p : ℕ, p.Prime ∧ 150 < p ∧ p < 150 + OMA.S_oeis_a090680.A033677 150 := by
  refine ⟨151, prime_151, by decide, ?_⟩
  rw [A033677_150]
  decide
private theorem A033677_151 : OMA.S_oeis_a090680.A033677 151 = 151 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 151 ∧ 151 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 151 ∈ s)
  · have hne : s.Nonempty := ⟨151, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 151 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 151 → (t ∣ 151 ∧ 151 ≤ t * t) → 151 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_151 :
    ∃ p : ℕ, p.Prime ∧ 151 < p ∧ p < 151 + OMA.S_oeis_a090680.A033677 151 := by
  refine ⟨157, prime_157, by decide, ?_⟩
  rw [A033677_151]
  decide
private theorem A033677_152 : OMA.S_oeis_a090680.A033677 152 = 19 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 152 ∧ 152 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 19 ∈ s)
  · have hne : s.Nonempty := ⟨19, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 152 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 152 → (t ∣ 152 ∧ 152 ≤ t * t) → 19 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_152 :
    ∃ p : ℕ, p.Prime ∧ 152 < p ∧ p < 152 + OMA.S_oeis_a090680.A033677 152 := by
  refine ⟨157, prime_157, by decide, ?_⟩
  rw [A033677_152]
  decide
private theorem A033677_153 : OMA.S_oeis_a090680.A033677 153 = 17 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 153 ∧ 153 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 17 ∈ s)
  · have hne : s.Nonempty := ⟨17, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 153 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 153 → (t ∣ 153 ∧ 153 ≤ t * t) → 17 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_153 :
    ∃ p : ℕ, p.Prime ∧ 153 < p ∧ p < 153 + OMA.S_oeis_a090680.A033677 153 := by
  refine ⟨157, prime_157, by decide, ?_⟩
  rw [A033677_153]
  decide
private theorem A033677_154 : OMA.S_oeis_a090680.A033677 154 = 14 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 154 ∧ 154 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 14 ∈ s)
  · have hne : s.Nonempty := ⟨14, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 154 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 154 → (t ∣ 154 ∧ 154 ≤ t * t) → 14 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_154 :
    ∃ p : ℕ, p.Prime ∧ 154 < p ∧ p < 154 + OMA.S_oeis_a090680.A033677 154 := by
  refine ⟨157, prime_157, by decide, ?_⟩
  rw [A033677_154]
  decide
private theorem A033677_155 : OMA.S_oeis_a090680.A033677 155 = 31 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 155 ∧ 155 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 31 ∈ s)
  · have hne : s.Nonempty := ⟨31, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 155 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 155 → (t ∣ 155 ∧ 155 ≤ t * t) → 31 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_155 :
    ∃ p : ℕ, p.Prime ∧ 155 < p ∧ p < 155 + OMA.S_oeis_a090680.A033677 155 := by
  refine ⟨157, prime_157, by decide, ?_⟩
  rw [A033677_155]
  decide
private theorem A033677_156 : OMA.S_oeis_a090680.A033677 156 = 13 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 156 ∧ 156 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 13 ∈ s)
  · have hne : s.Nonempty := ⟨13, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 156 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 156 → (t ∣ 156 ∧ 156 ≤ t * t) → 13 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_156 :
    ∃ p : ℕ, p.Prime ∧ 156 < p ∧ p < 156 + OMA.S_oeis_a090680.A033677 156 := by
  refine ⟨157, prime_157, by decide, ?_⟩
  rw [A033677_156]
  decide
private theorem A033677_157 : OMA.S_oeis_a090680.A033677 157 = 157 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 157 ∧ 157 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 157 ∈ s)
  · have hne : s.Nonempty := ⟨157, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 157 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 157 → (t ∣ 157 ∧ 157 ≤ t * t) → 157 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_157 :
    ∃ p : ℕ, p.Prime ∧ 157 < p ∧ p < 157 + OMA.S_oeis_a090680.A033677 157 := by
  refine ⟨163, prime_163, by decide, ?_⟩
  rw [A033677_157]
  decide
private theorem A033677_158 : OMA.S_oeis_a090680.A033677 158 = 79 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 158 ∧ 158 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 79 ∈ s)
  · have hne : s.Nonempty := ⟨79, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 158 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 158 → (t ∣ 158 ∧ 158 ≤ t * t) → 79 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_158 :
    ∃ p : ℕ, p.Prime ∧ 158 < p ∧ p < 158 + OMA.S_oeis_a090680.A033677 158 := by
  refine ⟨163, prime_163, by decide, ?_⟩
  rw [A033677_158]
  decide
private theorem A033677_159 : OMA.S_oeis_a090680.A033677 159 = 53 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 159 ∧ 159 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 53 ∈ s)
  · have hne : s.Nonempty := ⟨53, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 159 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 159 → (t ∣ 159 ∧ 159 ≤ t * t) → 53 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_159 :
    ∃ p : ℕ, p.Prime ∧ 159 < p ∧ p < 159 + OMA.S_oeis_a090680.A033677 159 := by
  refine ⟨163, prime_163, by decide, ?_⟩
  rw [A033677_159]
  decide
private theorem A033677_160 : OMA.S_oeis_a090680.A033677 160 = 16 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 160 ∧ 160 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 16 ∈ s)
  · have hne : s.Nonempty := ⟨16, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 160 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 160 → (t ∣ 160 ∧ 160 ≤ t * t) → 16 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_160 :
    ∃ p : ℕ, p.Prime ∧ 160 < p ∧ p < 160 + OMA.S_oeis_a090680.A033677 160 := by
  refine ⟨163, prime_163, by decide, ?_⟩
  rw [A033677_160]
  decide
private theorem A033677_161 : OMA.S_oeis_a090680.A033677 161 = 23 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 161 ∧ 161 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 23 ∈ s)
  · have hne : s.Nonempty := ⟨23, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 161 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 161 → (t ∣ 161 ∧ 161 ≤ t * t) → 23 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_161 :
    ∃ p : ℕ, p.Prime ∧ 161 < p ∧ p < 161 + OMA.S_oeis_a090680.A033677 161 := by
  refine ⟨163, prime_163, by decide, ?_⟩
  rw [A033677_161]
  decide
private theorem A033677_162 : OMA.S_oeis_a090680.A033677 162 = 18 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 162 ∧ 162 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 18 ∈ s)
  · have hne : s.Nonempty := ⟨18, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 162 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 162 → (t ∣ 162 ∧ 162 ≤ t * t) → 18 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_162 :
    ∃ p : ℕ, p.Prime ∧ 162 < p ∧ p < 162 + OMA.S_oeis_a090680.A033677 162 := by
  refine ⟨163, prime_163, by decide, ?_⟩
  rw [A033677_162]
  decide
private theorem A033677_163 : OMA.S_oeis_a090680.A033677 163 = 163 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 163 ∧ 163 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 163 ∈ s)
  · have hne : s.Nonempty := ⟨163, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 163 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 163 → (t ∣ 163 ∧ 163 ≤ t * t) → 163 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_163 :
    ∃ p : ℕ, p.Prime ∧ 163 < p ∧ p < 163 + OMA.S_oeis_a090680.A033677 163 := by
  refine ⟨167, prime_167, by decide, ?_⟩
  rw [A033677_163]
  decide
private theorem A033677_164 : OMA.S_oeis_a090680.A033677 164 = 41 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 164 ∧ 164 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 41 ∈ s)
  · have hne : s.Nonempty := ⟨41, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 164 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 164 → (t ∣ 164 ∧ 164 ≤ t * t) → 41 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_164 :
    ∃ p : ℕ, p.Prime ∧ 164 < p ∧ p < 164 + OMA.S_oeis_a090680.A033677 164 := by
  refine ⟨167, prime_167, by decide, ?_⟩
  rw [A033677_164]
  decide
private theorem A033677_165 : OMA.S_oeis_a090680.A033677 165 = 15 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 165 ∧ 165 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 15 ∈ s)
  · have hne : s.Nonempty := ⟨15, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 165 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 165 → (t ∣ 165 ∧ 165 ≤ t * t) → 15 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_165 :
    ∃ p : ℕ, p.Prime ∧ 165 < p ∧ p < 165 + OMA.S_oeis_a090680.A033677 165 := by
  refine ⟨167, prime_167, by decide, ?_⟩
  rw [A033677_165]
  decide
private theorem A033677_166 : OMA.S_oeis_a090680.A033677 166 = 83 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 166 ∧ 166 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 83 ∈ s)
  · have hne : s.Nonempty := ⟨83, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 166 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 166 → (t ∣ 166 ∧ 166 ≤ t * t) → 83 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_166 :
    ∃ p : ℕ, p.Prime ∧ 166 < p ∧ p < 166 + OMA.S_oeis_a090680.A033677 166 := by
  refine ⟨167, prime_167, by decide, ?_⟩
  rw [A033677_166]
  decide
private theorem A033677_167 : OMA.S_oeis_a090680.A033677 167 = 167 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 167 ∧ 167 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 167 ∈ s)
  · have hne : s.Nonempty := ⟨167, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 167 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 167 → (t ∣ 167 ∧ 167 ≤ t * t) → 167 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_167 :
    ∃ p : ℕ, p.Prime ∧ 167 < p ∧ p < 167 + OMA.S_oeis_a090680.A033677 167 := by
  refine ⟨173, prime_173, by decide, ?_⟩
  rw [A033677_167]
  decide
private theorem A033677_168 : OMA.S_oeis_a090680.A033677 168 = 14 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 168 ∧ 168 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 14 ∈ s)
  · have hne : s.Nonempty := ⟨14, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 168 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 168 → (t ∣ 168 ∧ 168 ≤ t * t) → 14 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_168 :
    ∃ p : ℕ, p.Prime ∧ 168 < p ∧ p < 168 + OMA.S_oeis_a090680.A033677 168 := by
  refine ⟨173, prime_173, by decide, ?_⟩
  rw [A033677_168]
  decide
private theorem A033677_169 : OMA.S_oeis_a090680.A033677 169 = 13 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 169 ∧ 169 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 13 ∈ s)
  · have hne : s.Nonempty := ⟨13, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 169 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 169 → (t ∣ 169 ∧ 169 ≤ t * t) → 13 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_169 :
    ∃ p : ℕ, p.Prime ∧ 169 < p ∧ p < 169 + OMA.S_oeis_a090680.A033677 169 := by
  refine ⟨173, prime_173, by decide, ?_⟩
  rw [A033677_169]
  decide
private theorem A033677_170 : OMA.S_oeis_a090680.A033677 170 = 17 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 170 ∧ 170 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 17 ∈ s)
  · have hne : s.Nonempty := ⟨17, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 170 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 170 → (t ∣ 170 ∧ 170 ≤ t * t) → 17 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_170 :
    ∃ p : ℕ, p.Prime ∧ 170 < p ∧ p < 170 + OMA.S_oeis_a090680.A033677 170 := by
  refine ⟨173, prime_173, by decide, ?_⟩
  rw [A033677_170]
  decide
private theorem A033677_171 : OMA.S_oeis_a090680.A033677 171 = 19 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 171 ∧ 171 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 19 ∈ s)
  · have hne : s.Nonempty := ⟨19, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 171 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 171 → (t ∣ 171 ∧ 171 ≤ t * t) → 19 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_171 :
    ∃ p : ℕ, p.Prime ∧ 171 < p ∧ p < 171 + OMA.S_oeis_a090680.A033677 171 := by
  refine ⟨173, prime_173, by decide, ?_⟩
  rw [A033677_171]
  decide
private theorem A033677_172 : OMA.S_oeis_a090680.A033677 172 = 43 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 172 ∧ 172 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 43 ∈ s)
  · have hne : s.Nonempty := ⟨43, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 172 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 172 → (t ∣ 172 ∧ 172 ≤ t * t) → 43 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_172 :
    ∃ p : ℕ, p.Prime ∧ 172 < p ∧ p < 172 + OMA.S_oeis_a090680.A033677 172 := by
  refine ⟨173, prime_173, by decide, ?_⟩
  rw [A033677_172]
  decide
private theorem A033677_173 : OMA.S_oeis_a090680.A033677 173 = 173 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 173 ∧ 173 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 173 ∈ s)
  · have hne : s.Nonempty := ⟨173, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 173 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 173 → (t ∣ 173 ∧ 173 ≤ t * t) → 173 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_173 :
    ∃ p : ℕ, p.Prime ∧ 173 < p ∧ p < 173 + OMA.S_oeis_a090680.A033677 173 := by
  refine ⟨179, prime_179, by decide, ?_⟩
  rw [A033677_173]
  decide
private theorem A033677_174 : OMA.S_oeis_a090680.A033677 174 = 29 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 174 ∧ 174 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 29 ∈ s)
  · have hne : s.Nonempty := ⟨29, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 174 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 174 → (t ∣ 174 ∧ 174 ≤ t * t) → 29 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_174 :
    ∃ p : ℕ, p.Prime ∧ 174 < p ∧ p < 174 + OMA.S_oeis_a090680.A033677 174 := by
  refine ⟨179, prime_179, by decide, ?_⟩
  rw [A033677_174]
  decide
private theorem A033677_175 : OMA.S_oeis_a090680.A033677 175 = 25 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 175 ∧ 175 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 25 ∈ s)
  · have hne : s.Nonempty := ⟨25, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 175 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 175 → (t ∣ 175 ∧ 175 ≤ t * t) → 25 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_175 :
    ∃ p : ℕ, p.Prime ∧ 175 < p ∧ p < 175 + OMA.S_oeis_a090680.A033677 175 := by
  refine ⟨179, prime_179, by decide, ?_⟩
  rw [A033677_175]
  decide
private theorem A033677_176 : OMA.S_oeis_a090680.A033677 176 = 16 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 176 ∧ 176 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 16 ∈ s)
  · have hne : s.Nonempty := ⟨16, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 176 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 176 → (t ∣ 176 ∧ 176 ≤ t * t) → 16 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_176 :
    ∃ p : ℕ, p.Prime ∧ 176 < p ∧ p < 176 + OMA.S_oeis_a090680.A033677 176 := by
  refine ⟨179, prime_179, by decide, ?_⟩
  rw [A033677_176]
  decide
private theorem A033677_177 : OMA.S_oeis_a090680.A033677 177 = 59 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 177 ∧ 177 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 59 ∈ s)
  · have hne : s.Nonempty := ⟨59, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 177 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 177 → (t ∣ 177 ∧ 177 ≤ t * t) → 59 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_177 :
    ∃ p : ℕ, p.Prime ∧ 177 < p ∧ p < 177 + OMA.S_oeis_a090680.A033677 177 := by
  refine ⟨179, prime_179, by decide, ?_⟩
  rw [A033677_177]
  decide
private theorem A033677_178 : OMA.S_oeis_a090680.A033677 178 = 89 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 178 ∧ 178 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 89 ∈ s)
  · have hne : s.Nonempty := ⟨89, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 178 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 178 → (t ∣ 178 ∧ 178 ≤ t * t) → 89 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_178 :
    ∃ p : ℕ, p.Prime ∧ 178 < p ∧ p < 178 + OMA.S_oeis_a090680.A033677 178 := by
  refine ⟨179, prime_179, by decide, ?_⟩
  rw [A033677_178]
  decide
private theorem A033677_179 : OMA.S_oeis_a090680.A033677 179 = 179 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 179 ∧ 179 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 179 ∈ s)
  · have hne : s.Nonempty := ⟨179, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 179 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 179 → (t ∣ 179 ∧ 179 ≤ t * t) → 179 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_179 :
    ∃ p : ℕ, p.Prime ∧ 179 < p ∧ p < 179 + OMA.S_oeis_a090680.A033677 179 := by
  refine ⟨181, prime_181, by decide, ?_⟩
  rw [A033677_179]
  decide
private theorem A033677_180 : OMA.S_oeis_a090680.A033677 180 = 15 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 180 ∧ 180 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 15 ∈ s)
  · have hne : s.Nonempty := ⟨15, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 180 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 180 → (t ∣ 180 ∧ 180 ≤ t * t) → 15 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_180 :
    ∃ p : ℕ, p.Prime ∧ 180 < p ∧ p < 180 + OMA.S_oeis_a090680.A033677 180 := by
  refine ⟨181, prime_181, by decide, ?_⟩
  rw [A033677_180]
  decide
private theorem A033677_181 : OMA.S_oeis_a090680.A033677 181 = 181 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 181 ∧ 181 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 181 ∈ s)
  · have hne : s.Nonempty := ⟨181, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 181 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 181 → (t ∣ 181 ∧ 181 ≤ t * t) → 181 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_181 :
    ∃ p : ℕ, p.Prime ∧ 181 < p ∧ p < 181 + OMA.S_oeis_a090680.A033677 181 := by
  refine ⟨191, prime_191, by decide, ?_⟩
  rw [A033677_181]
  decide
private theorem A033677_182 : OMA.S_oeis_a090680.A033677 182 = 14 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 182 ∧ 182 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 14 ∈ s)
  · have hne : s.Nonempty := ⟨14, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 182 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 182 → (t ∣ 182 ∧ 182 ≤ t * t) → 14 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_182 :
    ∃ p : ℕ, p.Prime ∧ 182 < p ∧ p < 182 + OMA.S_oeis_a090680.A033677 182 := by
  refine ⟨191, prime_191, by decide, ?_⟩
  rw [A033677_182]
  decide
private theorem A033677_183 : OMA.S_oeis_a090680.A033677 183 = 61 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 183 ∧ 183 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 61 ∈ s)
  · have hne : s.Nonempty := ⟨61, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 183 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 183 → (t ∣ 183 ∧ 183 ≤ t * t) → 61 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_183 :
    ∃ p : ℕ, p.Prime ∧ 183 < p ∧ p < 183 + OMA.S_oeis_a090680.A033677 183 := by
  refine ⟨191, prime_191, by decide, ?_⟩
  rw [A033677_183]
  decide
private theorem A033677_184 : OMA.S_oeis_a090680.A033677 184 = 23 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 184 ∧ 184 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 23 ∈ s)
  · have hne : s.Nonempty := ⟨23, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 184 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 184 → (t ∣ 184 ∧ 184 ≤ t * t) → 23 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_184 :
    ∃ p : ℕ, p.Prime ∧ 184 < p ∧ p < 184 + OMA.S_oeis_a090680.A033677 184 := by
  refine ⟨191, prime_191, by decide, ?_⟩
  rw [A033677_184]
  decide
private theorem A033677_185 : OMA.S_oeis_a090680.A033677 185 = 37 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 185 ∧ 185 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 37 ∈ s)
  · have hne : s.Nonempty := ⟨37, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 185 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 185 → (t ∣ 185 ∧ 185 ≤ t * t) → 37 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_185 :
    ∃ p : ℕ, p.Prime ∧ 185 < p ∧ p < 185 + OMA.S_oeis_a090680.A033677 185 := by
  refine ⟨191, prime_191, by decide, ?_⟩
  rw [A033677_185]
  decide
private theorem A033677_186 : OMA.S_oeis_a090680.A033677 186 = 31 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 186 ∧ 186 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 31 ∈ s)
  · have hne : s.Nonempty := ⟨31, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 186 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 186 → (t ∣ 186 ∧ 186 ≤ t * t) → 31 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_186 :
    ∃ p : ℕ, p.Prime ∧ 186 < p ∧ p < 186 + OMA.S_oeis_a090680.A033677 186 := by
  refine ⟨191, prime_191, by decide, ?_⟩
  rw [A033677_186]
  decide
private theorem A033677_187 : OMA.S_oeis_a090680.A033677 187 = 17 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 187 ∧ 187 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 17 ∈ s)
  · have hne : s.Nonempty := ⟨17, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 187 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 187 → (t ∣ 187 ∧ 187 ≤ t * t) → 17 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_187 :
    ∃ p : ℕ, p.Prime ∧ 187 < p ∧ p < 187 + OMA.S_oeis_a090680.A033677 187 := by
  refine ⟨191, prime_191, by decide, ?_⟩
  rw [A033677_187]
  decide
private theorem A033677_188 : OMA.S_oeis_a090680.A033677 188 = 47 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 188 ∧ 188 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 47 ∈ s)
  · have hne : s.Nonempty := ⟨47, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 188 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 188 → (t ∣ 188 ∧ 188 ≤ t * t) → 47 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_188 :
    ∃ p : ℕ, p.Prime ∧ 188 < p ∧ p < 188 + OMA.S_oeis_a090680.A033677 188 := by
  refine ⟨191, prime_191, by decide, ?_⟩
  rw [A033677_188]
  decide
private theorem A033677_189 : OMA.S_oeis_a090680.A033677 189 = 21 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 189 ∧ 189 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 21 ∈ s)
  · have hne : s.Nonempty := ⟨21, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 189 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 189 → (t ∣ 189 ∧ 189 ≤ t * t) → 21 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_189 :
    ∃ p : ℕ, p.Prime ∧ 189 < p ∧ p < 189 + OMA.S_oeis_a090680.A033677 189 := by
  refine ⟨191, prime_191, by decide, ?_⟩
  rw [A033677_189]
  decide
private theorem A033677_190 : OMA.S_oeis_a090680.A033677 190 = 19 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 190 ∧ 190 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 19 ∈ s)
  · have hne : s.Nonempty := ⟨19, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 190 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 190 → (t ∣ 190 ∧ 190 ≤ t * t) → 19 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_190 :
    ∃ p : ℕ, p.Prime ∧ 190 < p ∧ p < 190 + OMA.S_oeis_a090680.A033677 190 := by
  refine ⟨191, prime_191, by decide, ?_⟩
  rw [A033677_190]
  decide
private theorem A033677_191 : OMA.S_oeis_a090680.A033677 191 = 191 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 191 ∧ 191 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 191 ∈ s)
  · have hne : s.Nonempty := ⟨191, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 191 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 191 → (t ∣ 191 ∧ 191 ≤ t * t) → 191 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_191 :
    ∃ p : ℕ, p.Prime ∧ 191 < p ∧ p < 191 + OMA.S_oeis_a090680.A033677 191 := by
  refine ⟨193, prime_193, by decide, ?_⟩
  rw [A033677_191]
  decide
private theorem A033677_192 : OMA.S_oeis_a090680.A033677 192 = 16 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 192 ∧ 192 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 16 ∈ s)
  · have hne : s.Nonempty := ⟨16, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 192 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 192 → (t ∣ 192 ∧ 192 ≤ t * t) → 16 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_192 :
    ∃ p : ℕ, p.Prime ∧ 192 < p ∧ p < 192 + OMA.S_oeis_a090680.A033677 192 := by
  refine ⟨193, prime_193, by decide, ?_⟩
  rw [A033677_192]
  decide
private theorem A033677_193 : OMA.S_oeis_a090680.A033677 193 = 193 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 193 ∧ 193 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 193 ∈ s)
  · have hne : s.Nonempty := ⟨193, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 193 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 193 → (t ∣ 193 ∧ 193 ≤ t * t) → 193 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_193 :
    ∃ p : ℕ, p.Prime ∧ 193 < p ∧ p < 193 + OMA.S_oeis_a090680.A033677 193 := by
  refine ⟨197, prime_197, by decide, ?_⟩
  rw [A033677_193]
  decide
private theorem A033677_194 : OMA.S_oeis_a090680.A033677 194 = 97 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 194 ∧ 194 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 97 ∈ s)
  · have hne : s.Nonempty := ⟨97, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 194 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 194 → (t ∣ 194 ∧ 194 ≤ t * t) → 97 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_194 :
    ∃ p : ℕ, p.Prime ∧ 194 < p ∧ p < 194 + OMA.S_oeis_a090680.A033677 194 := by
  refine ⟨197, prime_197, by decide, ?_⟩
  rw [A033677_194]
  decide
private theorem A033677_195 : OMA.S_oeis_a090680.A033677 195 = 15 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 195 ∧ 195 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 15 ∈ s)
  · have hne : s.Nonempty := ⟨15, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 195 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 195 → (t ∣ 195 ∧ 195 ≤ t * t) → 15 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_195 :
    ∃ p : ℕ, p.Prime ∧ 195 < p ∧ p < 195 + OMA.S_oeis_a090680.A033677 195 := by
  refine ⟨197, prime_197, by decide, ?_⟩
  rw [A033677_195]
  decide
private theorem A033677_196 : OMA.S_oeis_a090680.A033677 196 = 14 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 196 ∧ 196 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 14 ∈ s)
  · have hne : s.Nonempty := ⟨14, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 196 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 196 → (t ∣ 196 ∧ 196 ≤ t * t) → 14 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_196 :
    ∃ p : ℕ, p.Prime ∧ 196 < p ∧ p < 196 + OMA.S_oeis_a090680.A033677 196 := by
  refine ⟨197, prime_197, by decide, ?_⟩
  rw [A033677_196]
  decide
private theorem A033677_197 : OMA.S_oeis_a090680.A033677 197 = 197 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 197 ∧ 197 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 197 ∈ s)
  · have hne : s.Nonempty := ⟨197, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 197 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 197 → (t ∣ 197 ∧ 197 ≤ t * t) → 197 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_197 :
    ∃ p : ℕ, p.Prime ∧ 197 < p ∧ p < 197 + OMA.S_oeis_a090680.A033677 197 := by
  refine ⟨199, prime_199, by decide, ?_⟩
  rw [A033677_197]
  decide
private theorem A033677_198 : OMA.S_oeis_a090680.A033677 198 = 18 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 198 ∧ 198 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 18 ∈ s)
  · have hne : s.Nonempty := ⟨18, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 198 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 198 → (t ∣ 198 ∧ 198 ≤ t * t) → 18 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_198 :
    ∃ p : ℕ, p.Prime ∧ 198 < p ∧ p < 198 + OMA.S_oeis_a090680.A033677 198 := by
  refine ⟨199, prime_199, by decide, ?_⟩
  rw [A033677_198]
  decide
private theorem A033677_199 : OMA.S_oeis_a090680.A033677 199 = 199 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 199 ∧ 199 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 199 ∈ s)
  · have hne : s.Nonempty := ⟨199, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 199 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 199 → (t ∣ 199 ∧ 199 ≤ t * t) → 199 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_199 :
    ∃ p : ℕ, p.Prime ∧ 199 < p ∧ p < 199 + OMA.S_oeis_a090680.A033677 199 := by
  refine ⟨211, prime_211, by decide, ?_⟩
  rw [A033677_199]
  decide
private theorem A033677_200 : OMA.S_oeis_a090680.A033677 200 = 20 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 200 ∧ 200 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 20 ∈ s)
  · have hne : s.Nonempty := ⟨20, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 200 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 200 → (t ∣ 200 ∧ 200 ≤ t * t) → 20 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_200 :
    ∃ p : ℕ, p.Prime ∧ 200 < p ∧ p < 200 + OMA.S_oeis_a090680.A033677 200 := by
  refine ⟨211, prime_211, by decide, ?_⟩
  rw [A033677_200]
  decide
private theorem A033677_201 : OMA.S_oeis_a090680.A033677 201 = 67 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 201 ∧ 201 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 67 ∈ s)
  · have hne : s.Nonempty := ⟨67, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 201 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 201 → (t ∣ 201 ∧ 201 ≤ t * t) → 67 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_201 :
    ∃ p : ℕ, p.Prime ∧ 201 < p ∧ p < 201 + OMA.S_oeis_a090680.A033677 201 := by
  refine ⟨211, prime_211, by decide, ?_⟩
  rw [A033677_201]
  decide
private theorem A033677_202 : OMA.S_oeis_a090680.A033677 202 = 101 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 202 ∧ 202 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 101 ∈ s)
  · have hne : s.Nonempty := ⟨101, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 202 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 202 → (t ∣ 202 ∧ 202 ≤ t * t) → 101 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_202 :
    ∃ p : ℕ, p.Prime ∧ 202 < p ∧ p < 202 + OMA.S_oeis_a090680.A033677 202 := by
  refine ⟨211, prime_211, by decide, ?_⟩
  rw [A033677_202]
  decide
private theorem A033677_203 : OMA.S_oeis_a090680.A033677 203 = 29 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 203 ∧ 203 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 29 ∈ s)
  · have hne : s.Nonempty := ⟨29, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 203 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 203 → (t ∣ 203 ∧ 203 ≤ t * t) → 29 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_203 :
    ∃ p : ℕ, p.Prime ∧ 203 < p ∧ p < 203 + OMA.S_oeis_a090680.A033677 203 := by
  refine ⟨211, prime_211, by decide, ?_⟩
  rw [A033677_203]
  decide
private theorem A033677_204 : OMA.S_oeis_a090680.A033677 204 = 17 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 204 ∧ 204 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 17 ∈ s)
  · have hne : s.Nonempty := ⟨17, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 204 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 204 → (t ∣ 204 ∧ 204 ≤ t * t) → 17 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_204 :
    ∃ p : ℕ, p.Prime ∧ 204 < p ∧ p < 204 + OMA.S_oeis_a090680.A033677 204 := by
  refine ⟨211, prime_211, by decide, ?_⟩
  rw [A033677_204]
  decide
private theorem A033677_205 : OMA.S_oeis_a090680.A033677 205 = 41 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 205 ∧ 205 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 41 ∈ s)
  · have hne : s.Nonempty := ⟨41, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 205 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 205 → (t ∣ 205 ∧ 205 ≤ t * t) → 41 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_205 :
    ∃ p : ℕ, p.Prime ∧ 205 < p ∧ p < 205 + OMA.S_oeis_a090680.A033677 205 := by
  refine ⟨211, prime_211, by decide, ?_⟩
  rw [A033677_205]
  decide
private theorem A033677_206 : OMA.S_oeis_a090680.A033677 206 = 103 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 206 ∧ 206 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 103 ∈ s)
  · have hne : s.Nonempty := ⟨103, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 206 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 206 → (t ∣ 206 ∧ 206 ≤ t * t) → 103 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_206 :
    ∃ p : ℕ, p.Prime ∧ 206 < p ∧ p < 206 + OMA.S_oeis_a090680.A033677 206 := by
  refine ⟨211, prime_211, by decide, ?_⟩
  rw [A033677_206]
  decide
private theorem A033677_207 : OMA.S_oeis_a090680.A033677 207 = 23 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 207 ∧ 207 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 23 ∈ s)
  · have hne : s.Nonempty := ⟨23, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 207 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 207 → (t ∣ 207 ∧ 207 ≤ t * t) → 23 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_207 :
    ∃ p : ℕ, p.Prime ∧ 207 < p ∧ p < 207 + OMA.S_oeis_a090680.A033677 207 := by
  refine ⟨211, prime_211, by decide, ?_⟩
  rw [A033677_207]
  decide
private theorem A033677_208 : OMA.S_oeis_a090680.A033677 208 = 16 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 208 ∧ 208 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 16 ∈ s)
  · have hne : s.Nonempty := ⟨16, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 208 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 208 → (t ∣ 208 ∧ 208 ≤ t * t) → 16 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_208 :
    ∃ p : ℕ, p.Prime ∧ 208 < p ∧ p < 208 + OMA.S_oeis_a090680.A033677 208 := by
  refine ⟨211, prime_211, by decide, ?_⟩
  rw [A033677_208]
  decide
private theorem A033677_209 : OMA.S_oeis_a090680.A033677 209 = 19 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 209 ∧ 209 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 19 ∈ s)
  · have hne : s.Nonempty := ⟨19, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 209 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 209 → (t ∣ 209 ∧ 209 ≤ t * t) → 19 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_209 :
    ∃ p : ℕ, p.Prime ∧ 209 < p ∧ p < 209 + OMA.S_oeis_a090680.A033677 209 := by
  refine ⟨211, prime_211, by decide, ?_⟩
  rw [A033677_209]
  decide
private theorem A033677_210 : OMA.S_oeis_a090680.A033677 210 = 15 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 210 ∧ 210 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 15 ∈ s)
  · have hne : s.Nonempty := ⟨15, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 210 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 210 → (t ∣ 210 ∧ 210 ≤ t * t) → 15 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_210 :
    ∃ p : ℕ, p.Prime ∧ 210 < p ∧ p < 210 + OMA.S_oeis_a090680.A033677 210 := by
  refine ⟨211, prime_211, by decide, ?_⟩
  rw [A033677_210]
  decide
private theorem A033677_211 : OMA.S_oeis_a090680.A033677 211 = 211 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 211 ∧ 211 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 211 ∈ s)
  · have hne : s.Nonempty := ⟨211, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 211 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 211 → (t ∣ 211 ∧ 211 ≤ t * t) → 211 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_211 :
    ∃ p : ℕ, p.Prime ∧ 211 < p ∧ p < 211 + OMA.S_oeis_a090680.A033677 211 := by
  refine ⟨223, prime_223, by decide, ?_⟩
  rw [A033677_211]
  decide
private theorem A033677_212 : OMA.S_oeis_a090680.A033677 212 = 53 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 212 ∧ 212 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 53 ∈ s)
  · have hne : s.Nonempty := ⟨53, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 212 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 212 → (t ∣ 212 ∧ 212 ≤ t * t) → 53 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_212 :
    ∃ p : ℕ, p.Prime ∧ 212 < p ∧ p < 212 + OMA.S_oeis_a090680.A033677 212 := by
  refine ⟨223, prime_223, by decide, ?_⟩
  rw [A033677_212]
  decide
private theorem A033677_213 : OMA.S_oeis_a090680.A033677 213 = 71 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 213 ∧ 213 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 71 ∈ s)
  · have hne : s.Nonempty := ⟨71, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 213 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 213 → (t ∣ 213 ∧ 213 ≤ t * t) → 71 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_213 :
    ∃ p : ℕ, p.Prime ∧ 213 < p ∧ p < 213 + OMA.S_oeis_a090680.A033677 213 := by
  refine ⟨223, prime_223, by decide, ?_⟩
  rw [A033677_213]
  decide
private theorem A033677_214 : OMA.S_oeis_a090680.A033677 214 = 107 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 214 ∧ 214 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 107 ∈ s)
  · have hne : s.Nonempty := ⟨107, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 214 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 214 → (t ∣ 214 ∧ 214 ≤ t * t) → 107 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_214 :
    ∃ p : ℕ, p.Prime ∧ 214 < p ∧ p < 214 + OMA.S_oeis_a090680.A033677 214 := by
  refine ⟨223, prime_223, by decide, ?_⟩
  rw [A033677_214]
  decide
private theorem A033677_215 : OMA.S_oeis_a090680.A033677 215 = 43 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 215 ∧ 215 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 43 ∈ s)
  · have hne : s.Nonempty := ⟨43, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 215 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 215 → (t ∣ 215 ∧ 215 ≤ t * t) → 43 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_215 :
    ∃ p : ℕ, p.Prime ∧ 215 < p ∧ p < 215 + OMA.S_oeis_a090680.A033677 215 := by
  refine ⟨223, prime_223, by decide, ?_⟩
  rw [A033677_215]
  decide
private theorem A033677_216 : OMA.S_oeis_a090680.A033677 216 = 18 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 216 ∧ 216 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 18 ∈ s)
  · have hne : s.Nonempty := ⟨18, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 216 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 216 → (t ∣ 216 ∧ 216 ≤ t * t) → 18 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_216 :
    ∃ p : ℕ, p.Prime ∧ 216 < p ∧ p < 216 + OMA.S_oeis_a090680.A033677 216 := by
  refine ⟨223, prime_223, by decide, ?_⟩
  rw [A033677_216]
  decide
private theorem A033677_217 : OMA.S_oeis_a090680.A033677 217 = 31 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 217 ∧ 217 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 31 ∈ s)
  · have hne : s.Nonempty := ⟨31, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 217 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 217 → (t ∣ 217 ∧ 217 ≤ t * t) → 31 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_217 :
    ∃ p : ℕ, p.Prime ∧ 217 < p ∧ p < 217 + OMA.S_oeis_a090680.A033677 217 := by
  refine ⟨223, prime_223, by decide, ?_⟩
  rw [A033677_217]
  decide
private theorem A033677_218 : OMA.S_oeis_a090680.A033677 218 = 109 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 218 ∧ 218 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 109 ∈ s)
  · have hne : s.Nonempty := ⟨109, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 218 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 218 → (t ∣ 218 ∧ 218 ≤ t * t) → 109 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_218 :
    ∃ p : ℕ, p.Prime ∧ 218 < p ∧ p < 218 + OMA.S_oeis_a090680.A033677 218 := by
  refine ⟨223, prime_223, by decide, ?_⟩
  rw [A033677_218]
  decide
private theorem A033677_219 : OMA.S_oeis_a090680.A033677 219 = 73 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 219 ∧ 219 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 73 ∈ s)
  · have hne : s.Nonempty := ⟨73, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 219 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 219 → (t ∣ 219 ∧ 219 ≤ t * t) → 73 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_219 :
    ∃ p : ℕ, p.Prime ∧ 219 < p ∧ p < 219 + OMA.S_oeis_a090680.A033677 219 := by
  refine ⟨223, prime_223, by decide, ?_⟩
  rw [A033677_219]
  decide
private theorem A033677_220 : OMA.S_oeis_a090680.A033677 220 = 20 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 220 ∧ 220 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 20 ∈ s)
  · have hne : s.Nonempty := ⟨20, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 220 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 220 → (t ∣ 220 ∧ 220 ≤ t * t) → 20 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_220 :
    ∃ p : ℕ, p.Prime ∧ 220 < p ∧ p < 220 + OMA.S_oeis_a090680.A033677 220 := by
  refine ⟨223, prime_223, by decide, ?_⟩
  rw [A033677_220]
  decide
private theorem A033677_221 : OMA.S_oeis_a090680.A033677 221 = 17 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 221 ∧ 221 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 17 ∈ s)
  · have hne : s.Nonempty := ⟨17, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 221 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 221 → (t ∣ 221 ∧ 221 ≤ t * t) → 17 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_221 :
    ∃ p : ℕ, p.Prime ∧ 221 < p ∧ p < 221 + OMA.S_oeis_a090680.A033677 221 := by
  refine ⟨223, prime_223, by decide, ?_⟩
  rw [A033677_221]
  decide
private theorem A033677_222 : OMA.S_oeis_a090680.A033677 222 = 37 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 222 ∧ 222 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 37 ∈ s)
  · have hne : s.Nonempty := ⟨37, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 222 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 222 → (t ∣ 222 ∧ 222 ≤ t * t) → 37 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_222 :
    ∃ p : ℕ, p.Prime ∧ 222 < p ∧ p < 222 + OMA.S_oeis_a090680.A033677 222 := by
  refine ⟨223, prime_223, by decide, ?_⟩
  rw [A033677_222]
  decide
private theorem A033677_223 : OMA.S_oeis_a090680.A033677 223 = 223 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 223 ∧ 223 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 223 ∈ s)
  · have hne : s.Nonempty := ⟨223, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 223 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 223 → (t ∣ 223 ∧ 223 ≤ t * t) → 223 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_223 :
    ∃ p : ℕ, p.Prime ∧ 223 < p ∧ p < 223 + OMA.S_oeis_a090680.A033677 223 := by
  refine ⟨227, prime_227, by decide, ?_⟩
  rw [A033677_223]
  decide
private theorem A033677_224 : OMA.S_oeis_a090680.A033677 224 = 16 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 224 ∧ 224 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 16 ∈ s)
  · have hne : s.Nonempty := ⟨16, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 224 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 224 → (t ∣ 224 ∧ 224 ≤ t * t) → 16 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_224 :
    ∃ p : ℕ, p.Prime ∧ 224 < p ∧ p < 224 + OMA.S_oeis_a090680.A033677 224 := by
  refine ⟨227, prime_227, by decide, ?_⟩
  rw [A033677_224]
  decide
private theorem A033677_225 : OMA.S_oeis_a090680.A033677 225 = 15 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 225 ∧ 225 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 15 ∈ s)
  · have hne : s.Nonempty := ⟨15, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 225 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 225 → (t ∣ 225 ∧ 225 ≤ t * t) → 15 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_225 :
    ∃ p : ℕ, p.Prime ∧ 225 < p ∧ p < 225 + OMA.S_oeis_a090680.A033677 225 := by
  refine ⟨227, prime_227, by decide, ?_⟩
  rw [A033677_225]
  decide
private theorem A033677_226 : OMA.S_oeis_a090680.A033677 226 = 113 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 226 ∧ 226 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 113 ∈ s)
  · have hne : s.Nonempty := ⟨113, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 226 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 226 → (t ∣ 226 ∧ 226 ≤ t * t) → 113 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_226 :
    ∃ p : ℕ, p.Prime ∧ 226 < p ∧ p < 226 + OMA.S_oeis_a090680.A033677 226 := by
  refine ⟨227, prime_227, by decide, ?_⟩
  rw [A033677_226]
  decide
private theorem A033677_227 : OMA.S_oeis_a090680.A033677 227 = 227 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 227 ∧ 227 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 227 ∈ s)
  · have hne : s.Nonempty := ⟨227, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 227 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 227 → (t ∣ 227 ∧ 227 ≤ t * t) → 227 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_227 :
    ∃ p : ℕ, p.Prime ∧ 227 < p ∧ p < 227 + OMA.S_oeis_a090680.A033677 227 := by
  refine ⟨229, prime_229, by decide, ?_⟩
  rw [A033677_227]
  decide
private theorem A033677_228 : OMA.S_oeis_a090680.A033677 228 = 19 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 228 ∧ 228 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 19 ∈ s)
  · have hne : s.Nonempty := ⟨19, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 228 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 228 → (t ∣ 228 ∧ 228 ≤ t * t) → 19 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_228 :
    ∃ p : ℕ, p.Prime ∧ 228 < p ∧ p < 228 + OMA.S_oeis_a090680.A033677 228 := by
  refine ⟨229, prime_229, by decide, ?_⟩
  rw [A033677_228]
  decide
private theorem A033677_229 : OMA.S_oeis_a090680.A033677 229 = 229 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 229 ∧ 229 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 229 ∈ s)
  · have hne : s.Nonempty := ⟨229, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 229 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 229 → (t ∣ 229 ∧ 229 ≤ t * t) → 229 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_229 :
    ∃ p : ℕ, p.Prime ∧ 229 < p ∧ p < 229 + OMA.S_oeis_a090680.A033677 229 := by
  refine ⟨233, prime_233, by decide, ?_⟩
  rw [A033677_229]
  decide
private theorem A033677_230 : OMA.S_oeis_a090680.A033677 230 = 23 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 230 ∧ 230 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 23 ∈ s)
  · have hne : s.Nonempty := ⟨23, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 230 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 230 → (t ∣ 230 ∧ 230 ≤ t * t) → 23 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_230 :
    ∃ p : ℕ, p.Prime ∧ 230 < p ∧ p < 230 + OMA.S_oeis_a090680.A033677 230 := by
  refine ⟨233, prime_233, by decide, ?_⟩
  rw [A033677_230]
  decide
private theorem A033677_231 : OMA.S_oeis_a090680.A033677 231 = 21 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 231 ∧ 231 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 21 ∈ s)
  · have hne : s.Nonempty := ⟨21, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 231 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 231 → (t ∣ 231 ∧ 231 ≤ t * t) → 21 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_231 :
    ∃ p : ℕ, p.Prime ∧ 231 < p ∧ p < 231 + OMA.S_oeis_a090680.A033677 231 := by
  refine ⟨233, prime_233, by decide, ?_⟩
  rw [A033677_231]
  decide
private theorem A033677_232 : OMA.S_oeis_a090680.A033677 232 = 29 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 232 ∧ 232 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 29 ∈ s)
  · have hne : s.Nonempty := ⟨29, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 232 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 232 → (t ∣ 232 ∧ 232 ≤ t * t) → 29 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_232 :
    ∃ p : ℕ, p.Prime ∧ 232 < p ∧ p < 232 + OMA.S_oeis_a090680.A033677 232 := by
  refine ⟨233, prime_233, by decide, ?_⟩
  rw [A033677_232]
  decide
private theorem A033677_233 : OMA.S_oeis_a090680.A033677 233 = 233 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 233 ∧ 233 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 233 ∈ s)
  · have hne : s.Nonempty := ⟨233, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 233 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 233 → (t ∣ 233 ∧ 233 ≤ t * t) → 233 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_233 :
    ∃ p : ℕ, p.Prime ∧ 233 < p ∧ p < 233 + OMA.S_oeis_a090680.A033677 233 := by
  refine ⟨239, prime_239, by decide, ?_⟩
  rw [A033677_233]
  decide
private theorem A033677_234 : OMA.S_oeis_a090680.A033677 234 = 18 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 234 ∧ 234 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 18 ∈ s)
  · have hne : s.Nonempty := ⟨18, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 234 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 234 → (t ∣ 234 ∧ 234 ≤ t * t) → 18 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_234 :
    ∃ p : ℕ, p.Prime ∧ 234 < p ∧ p < 234 + OMA.S_oeis_a090680.A033677 234 := by
  refine ⟨239, prime_239, by decide, ?_⟩
  rw [A033677_234]
  decide
private theorem A033677_235 : OMA.S_oeis_a090680.A033677 235 = 47 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 235 ∧ 235 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 47 ∈ s)
  · have hne : s.Nonempty := ⟨47, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 235 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 235 → (t ∣ 235 ∧ 235 ≤ t * t) → 47 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_235 :
    ∃ p : ℕ, p.Prime ∧ 235 < p ∧ p < 235 + OMA.S_oeis_a090680.A033677 235 := by
  refine ⟨239, prime_239, by decide, ?_⟩
  rw [A033677_235]
  decide
private theorem A033677_236 : OMA.S_oeis_a090680.A033677 236 = 59 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 236 ∧ 236 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 59 ∈ s)
  · have hne : s.Nonempty := ⟨59, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 236 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 236 → (t ∣ 236 ∧ 236 ≤ t * t) → 59 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_236 :
    ∃ p : ℕ, p.Prime ∧ 236 < p ∧ p < 236 + OMA.S_oeis_a090680.A033677 236 := by
  refine ⟨239, prime_239, by decide, ?_⟩
  rw [A033677_236]
  decide
private theorem A033677_237 : OMA.S_oeis_a090680.A033677 237 = 79 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 237 ∧ 237 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 79 ∈ s)
  · have hne : s.Nonempty := ⟨79, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 237 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 237 → (t ∣ 237 ∧ 237 ≤ t * t) → 79 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_237 :
    ∃ p : ℕ, p.Prime ∧ 237 < p ∧ p < 237 + OMA.S_oeis_a090680.A033677 237 := by
  refine ⟨239, prime_239, by decide, ?_⟩
  rw [A033677_237]
  decide
private theorem A033677_238 : OMA.S_oeis_a090680.A033677 238 = 17 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 238 ∧ 238 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 17 ∈ s)
  · have hne : s.Nonempty := ⟨17, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 238 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 238 → (t ∣ 238 ∧ 238 ≤ t * t) → 17 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_238 :
    ∃ p : ℕ, p.Prime ∧ 238 < p ∧ p < 238 + OMA.S_oeis_a090680.A033677 238 := by
  refine ⟨239, prime_239, by decide, ?_⟩
  rw [A033677_238]
  decide
private theorem A033677_239 : OMA.S_oeis_a090680.A033677 239 = 239 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 239 ∧ 239 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 239 ∈ s)
  · have hne : s.Nonempty := ⟨239, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 239 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 239 → (t ∣ 239 ∧ 239 ≤ t * t) → 239 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_239 :
    ∃ p : ℕ, p.Prime ∧ 239 < p ∧ p < 239 + OMA.S_oeis_a090680.A033677 239 := by
  refine ⟨241, prime_241, by decide, ?_⟩
  rw [A033677_239]
  decide
private theorem A033677_240 : OMA.S_oeis_a090680.A033677 240 = 16 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 240 ∧ 240 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 16 ∈ s)
  · have hne : s.Nonempty := ⟨16, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 240 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 240 → (t ∣ 240 ∧ 240 ≤ t * t) → 16 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_240 :
    ∃ p : ℕ, p.Prime ∧ 240 < p ∧ p < 240 + OMA.S_oeis_a090680.A033677 240 := by
  refine ⟨241, prime_241, by decide, ?_⟩
  rw [A033677_240]
  decide
private theorem A033677_241 : OMA.S_oeis_a090680.A033677 241 = 241 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 241 ∧ 241 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 241 ∈ s)
  · have hne : s.Nonempty := ⟨241, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 241 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 241 → (t ∣ 241 ∧ 241 ≤ t * t) → 241 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_241 :
    ∃ p : ℕ, p.Prime ∧ 241 < p ∧ p < 241 + OMA.S_oeis_a090680.A033677 241 := by
  refine ⟨251, prime_251, by decide, ?_⟩
  rw [A033677_241]
  decide
private theorem A033677_242 : OMA.S_oeis_a090680.A033677 242 = 22 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 242 ∧ 242 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 22 ∈ s)
  · have hne : s.Nonempty := ⟨22, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 242 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 242 → (t ∣ 242 ∧ 242 ≤ t * t) → 22 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_242 :
    ∃ p : ℕ, p.Prime ∧ 242 < p ∧ p < 242 + OMA.S_oeis_a090680.A033677 242 := by
  refine ⟨251, prime_251, by decide, ?_⟩
  rw [A033677_242]
  decide
private theorem A033677_243 : OMA.S_oeis_a090680.A033677 243 = 27 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 243 ∧ 243 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 27 ∈ s)
  · have hne : s.Nonempty := ⟨27, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 243 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 243 → (t ∣ 243 ∧ 243 ≤ t * t) → 27 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_243 :
    ∃ p : ℕ, p.Prime ∧ 243 < p ∧ p < 243 + OMA.S_oeis_a090680.A033677 243 := by
  refine ⟨251, prime_251, by decide, ?_⟩
  rw [A033677_243]
  decide
private theorem A033677_244 : OMA.S_oeis_a090680.A033677 244 = 61 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 244 ∧ 244 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 61 ∈ s)
  · have hne : s.Nonempty := ⟨61, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 244 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 244 → (t ∣ 244 ∧ 244 ≤ t * t) → 61 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_244 :
    ∃ p : ℕ, p.Prime ∧ 244 < p ∧ p < 244 + OMA.S_oeis_a090680.A033677 244 := by
  refine ⟨251, prime_251, by decide, ?_⟩
  rw [A033677_244]
  decide
private theorem A033677_245 : OMA.S_oeis_a090680.A033677 245 = 35 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 245 ∧ 245 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 35 ∈ s)
  · have hne : s.Nonempty := ⟨35, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 245 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 245 → (t ∣ 245 ∧ 245 ≤ t * t) → 35 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_245 :
    ∃ p : ℕ, p.Prime ∧ 245 < p ∧ p < 245 + OMA.S_oeis_a090680.A033677 245 := by
  refine ⟨251, prime_251, by decide, ?_⟩
  rw [A033677_245]
  decide
private theorem A033677_246 : OMA.S_oeis_a090680.A033677 246 = 41 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 246 ∧ 246 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 41 ∈ s)
  · have hne : s.Nonempty := ⟨41, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 246 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 246 → (t ∣ 246 ∧ 246 ≤ t * t) → 41 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_246 :
    ∃ p : ℕ, p.Prime ∧ 246 < p ∧ p < 246 + OMA.S_oeis_a090680.A033677 246 := by
  refine ⟨251, prime_251, by decide, ?_⟩
  rw [A033677_246]
  decide
private theorem A033677_247 : OMA.S_oeis_a090680.A033677 247 = 19 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 247 ∧ 247 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 19 ∈ s)
  · have hne : s.Nonempty := ⟨19, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 247 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 247 → (t ∣ 247 ∧ 247 ≤ t * t) → 19 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_247 :
    ∃ p : ℕ, p.Prime ∧ 247 < p ∧ p < 247 + OMA.S_oeis_a090680.A033677 247 := by
  refine ⟨251, prime_251, by decide, ?_⟩
  rw [A033677_247]
  decide
private theorem A033677_248 : OMA.S_oeis_a090680.A033677 248 = 31 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 248 ∧ 248 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 31 ∈ s)
  · have hne : s.Nonempty := ⟨31, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 248 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 248 → (t ∣ 248 ∧ 248 ≤ t * t) → 31 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_248 :
    ∃ p : ℕ, p.Prime ∧ 248 < p ∧ p < 248 + OMA.S_oeis_a090680.A033677 248 := by
  refine ⟨251, prime_251, by decide, ?_⟩
  rw [A033677_248]
  decide
private theorem A033677_249 : OMA.S_oeis_a090680.A033677 249 = 83 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 249 ∧ 249 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 83 ∈ s)
  · have hne : s.Nonempty := ⟨83, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 249 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 249 → (t ∣ 249 ∧ 249 ≤ t * t) → 83 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_249 :
    ∃ p : ℕ, p.Prime ∧ 249 < p ∧ p < 249 + OMA.S_oeis_a090680.A033677 249 := by
  refine ⟨251, prime_251, by decide, ?_⟩
  rw [A033677_249]
  decide
private theorem A033677_250 : OMA.S_oeis_a090680.A033677 250 = 25 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 250 ∧ 250 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 25 ∈ s)
  · have hne : s.Nonempty := ⟨25, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 250 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 250 → (t ∣ 250 ∧ 250 ≤ t * t) → 25 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm

private theorem exists_250 :
    ∃ p : ℕ, p.Prime ∧ 250 < p ∧ p < 250 + OMA.S_oeis_a090680.A033677 250 := by
  refine ⟨251, prime_251, by decide, ?_⟩
  rw [A033677_250]
  decide

private theorem exists_block_101_120 (n : ℕ) (hlo : 101 ≤ n) (hhi : n ≤ 120) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n := by
  interval_cases n
  · exact exists_101
  · exact exists_102
  · exact exists_103
  · exact exists_104
  · exact exists_105
  · exact exists_106
  · exact exists_107
  · exact exists_108
  · exact exists_109
  · exact exists_110
  · exact exists_111
  · exact exists_112
  · exact exists_113
  · exact exists_114
  · exact exists_115
  · exact exists_116
  · exact exists_117
  · exact exists_118
  · exact exists_119
  · exact exists_120
private theorem exists_block_121_140 (n : ℕ) (hlo : 121 ≤ n) (hhi : n ≤ 140) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n := by
  interval_cases n
  · exact exists_121
  · exact exists_122
  · exact exists_123
  · exact exists_124
  · exact exists_125
  · exact exists_126
  · exact exists_127
  · exact exists_128
  · exact exists_129
  · exact exists_130
  · exact exists_131
  · exact exists_132
  · exact exists_133
  · exact exists_134
  · exact exists_135
  · exact exists_136
  · exact exists_137
  · exact exists_138
  · exact exists_139
  · exact exists_140
private theorem exists_block_141_160 (n : ℕ) (hlo : 141 ≤ n) (hhi : n ≤ 160) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n := by
  interval_cases n
  · exact exists_141
  · exact exists_142
  · exact exists_143
  · exact exists_144
  · exact exists_145
  · exact exists_146
  · exact exists_147
  · exact exists_148
  · exact exists_149
  · exact exists_150
  · exact exists_151
  · exact exists_152
  · exact exists_153
  · exact exists_154
  · exact exists_155
  · exact exists_156
  · exact exists_157
  · exact exists_158
  · exact exists_159
  · exact exists_160
private theorem exists_block_161_180 (n : ℕ) (hlo : 161 ≤ n) (hhi : n ≤ 180) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n := by
  interval_cases n
  · exact exists_161
  · exact exists_162
  · exact exists_163
  · exact exists_164
  · exact exists_165
  · exact exists_166
  · exact exists_167
  · exact exists_168
  · exact exists_169
  · exact exists_170
  · exact exists_171
  · exact exists_172
  · exact exists_173
  · exact exists_174
  · exact exists_175
  · exact exists_176
  · exact exists_177
  · exact exists_178
  · exact exists_179
  · exact exists_180
private theorem exists_block_181_200 (n : ℕ) (hlo : 181 ≤ n) (hhi : n ≤ 200) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n := by
  interval_cases n
  · exact exists_181
  · exact exists_182
  · exact exists_183
  · exact exists_184
  · exact exists_185
  · exact exists_186
  · exact exists_187
  · exact exists_188
  · exact exists_189
  · exact exists_190
  · exact exists_191
  · exact exists_192
  · exact exists_193
  · exact exists_194
  · exact exists_195
  · exact exists_196
  · exact exists_197
  · exact exists_198
  · exact exists_199
  · exact exists_200
private theorem exists_block_201_220 (n : ℕ) (hlo : 201 ≤ n) (hhi : n ≤ 220) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n := by
  interval_cases n
  · exact exists_201
  · exact exists_202
  · exact exists_203
  · exact exists_204
  · exact exists_205
  · exact exists_206
  · exact exists_207
  · exact exists_208
  · exact exists_209
  · exact exists_210
  · exact exists_211
  · exact exists_212
  · exact exists_213
  · exact exists_214
  · exact exists_215
  · exact exists_216
  · exact exists_217
  · exact exists_218
  · exact exists_219
  · exact exists_220
private theorem exists_block_221_240 (n : ℕ) (hlo : 221 ≤ n) (hhi : n ≤ 240) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n := by
  interval_cases n
  · exact exists_221
  · exact exists_222
  · exact exists_223
  · exact exists_224
  · exact exists_225
  · exact exists_226
  · exact exists_227
  · exact exists_228
  · exact exists_229
  · exact exists_230
  · exact exists_231
  · exact exists_232
  · exact exists_233
  · exact exists_234
  · exact exists_235
  · exact exists_236
  · exact exists_237
  · exact exists_238
  · exact exists_239
  · exact exists_240
private theorem exists_block_241_250 (n : ℕ) (hlo : 241 ≤ n) (hhi : n ≤ 250) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n := by
  interval_cases n
  · exact exists_241
  · exact exists_242
  · exact exists_243
  · exact exists_244
  · exact exists_245
  · exact exists_246
  · exact exists_247
  · exact exists_248
  · exact exists_249
  · exact exists_250

private theorem exists_of_range (n : ℕ) (hn : 100 < n) (hN : n ≤ 250) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n := by
  have hlo : 101 ≤ n := Nat.succ_le_of_lt hn
  have hhi : n ≤ 250 := hN
  rcases Nat.lt_or_ge n 121 with hcut121 | hcut121
  · exact exists_block_101_120 n hlo (Nat.lt_succ_iff.mp hcut121)
  rcases Nat.lt_or_ge n 141 with hcut141 | hcut141
  · exact exists_block_121_140 n hcut121 (Nat.lt_succ_iff.mp hcut141)
  rcases Nat.lt_or_ge n 161 with hcut161 | hcut161
  · exact exists_block_141_160 n hcut141 (Nat.lt_succ_iff.mp hcut161)
  rcases Nat.lt_or_ge n 181 with hcut181 | hcut181
  · exact exists_block_161_180 n hcut161 (Nat.lt_succ_iff.mp hcut181)
  rcases Nat.lt_or_ge n 201 with hcut201 | hcut201
  · exact exists_block_181_200 n hcut181 (Nat.lt_succ_iff.mp hcut201)
  rcases Nat.lt_or_ge n 221 with hcut221 | hcut221
  · exact exists_block_201_220 n hcut201 (Nat.lt_succ_iff.mp hcut221)
  rcases Nat.lt_or_ge n 241 with hcut241 | hcut241
  · exact exists_block_221_240 n hcut221 (Nat.lt_succ_iff.mp hcut241)
  exact exists_block_241_250 n hcut241 hhi

def H1 : Prop :=
  ∀ n : ℕ, 100 < n → n ≤ 250 →
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n

def H2 : Prop :=
  ∀ n : ℕ, 250 < n →
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a090680_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 250 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a090680_R1_H2_R1

