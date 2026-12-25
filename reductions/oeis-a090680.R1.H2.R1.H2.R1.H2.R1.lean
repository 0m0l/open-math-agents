import OMAReductions.R_oeis_a090680_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a090680.R1.H2.R1.H2.R1 at n = 550 (cases in [401, 550]). -/

namespace OMA.R_oeis_a090680_R1_H2_R1_H2_R1_H2_R1

private theorem A033677_401 : OMA.S_oeis_a090680.A033677 401 = 401 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 401 ∧ 401 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 401 ∈ s)
  · have hne : s.Nonempty := ⟨401, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 401 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 401 → (t ∣ 401 ∧ 401 ≤ t * t) → 401 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_401 :
    ∃ p : ℕ, p.Prime ∧ 401 < p ∧ p < 401 + OMA.S_oeis_a090680.A033677 401 := by
  refine ⟨409, by norm_num, by decide, ?_⟩
  rw [A033677_401]
  decide
private theorem A033677_402 : OMA.S_oeis_a090680.A033677 402 = 67 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 402 ∧ 402 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 67 ∈ s)
  · have hne : s.Nonempty := ⟨67, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 402 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 402 → (t ∣ 402 ∧ 402 ≤ t * t) → 67 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_402 :
    ∃ p : ℕ, p.Prime ∧ 402 < p ∧ p < 402 + OMA.S_oeis_a090680.A033677 402 := by
  refine ⟨409, by norm_num, by decide, ?_⟩
  rw [A033677_402]
  decide
private theorem A033677_403 : OMA.S_oeis_a090680.A033677 403 = 31 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 403 ∧ 403 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 31 ∈ s)
  · have hne : s.Nonempty := ⟨31, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 403 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 403 → (t ∣ 403 ∧ 403 ≤ t * t) → 31 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_403 :
    ∃ p : ℕ, p.Prime ∧ 403 < p ∧ p < 403 + OMA.S_oeis_a090680.A033677 403 := by
  refine ⟨409, by norm_num, by decide, ?_⟩
  rw [A033677_403]
  decide
private theorem A033677_404 : OMA.S_oeis_a090680.A033677 404 = 101 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 404 ∧ 404 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 101 ∈ s)
  · have hne : s.Nonempty := ⟨101, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 404 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 404 → (t ∣ 404 ∧ 404 ≤ t * t) → 101 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_404 :
    ∃ p : ℕ, p.Prime ∧ 404 < p ∧ p < 404 + OMA.S_oeis_a090680.A033677 404 := by
  refine ⟨409, by norm_num, by decide, ?_⟩
  rw [A033677_404]
  decide
private theorem A033677_405 : OMA.S_oeis_a090680.A033677 405 = 27 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 405 ∧ 405 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 27 ∈ s)
  · have hne : s.Nonempty := ⟨27, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 405 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 405 → (t ∣ 405 ∧ 405 ≤ t * t) → 27 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_405 :
    ∃ p : ℕ, p.Prime ∧ 405 < p ∧ p < 405 + OMA.S_oeis_a090680.A033677 405 := by
  refine ⟨409, by norm_num, by decide, ?_⟩
  rw [A033677_405]
  decide
private theorem A033677_406 : OMA.S_oeis_a090680.A033677 406 = 29 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 406 ∧ 406 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 29 ∈ s)
  · have hne : s.Nonempty := ⟨29, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 406 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 406 → (t ∣ 406 ∧ 406 ≤ t * t) → 29 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_406 :
    ∃ p : ℕ, p.Prime ∧ 406 < p ∧ p < 406 + OMA.S_oeis_a090680.A033677 406 := by
  refine ⟨409, by norm_num, by decide, ?_⟩
  rw [A033677_406]
  decide
private theorem A033677_407 : OMA.S_oeis_a090680.A033677 407 = 37 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 407 ∧ 407 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 37 ∈ s)
  · have hne : s.Nonempty := ⟨37, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 407 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 407 → (t ∣ 407 ∧ 407 ≤ t * t) → 37 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_407 :
    ∃ p : ℕ, p.Prime ∧ 407 < p ∧ p < 407 + OMA.S_oeis_a090680.A033677 407 := by
  refine ⟨409, by norm_num, by decide, ?_⟩
  rw [A033677_407]
  decide
private theorem A033677_408 : OMA.S_oeis_a090680.A033677 408 = 24 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 408 ∧ 408 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 24 ∈ s)
  · have hne : s.Nonempty := ⟨24, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 408 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 408 → (t ∣ 408 ∧ 408 ≤ t * t) → 24 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_408 :
    ∃ p : ℕ, p.Prime ∧ 408 < p ∧ p < 408 + OMA.S_oeis_a090680.A033677 408 := by
  refine ⟨409, by norm_num, by decide, ?_⟩
  rw [A033677_408]
  decide
private theorem A033677_409 : OMA.S_oeis_a090680.A033677 409 = 409 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 409 ∧ 409 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 409 ∈ s)
  · have hne : s.Nonempty := ⟨409, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 409 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 409 → (t ∣ 409 ∧ 409 ≤ t * t) → 409 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_409 :
    ∃ p : ℕ, p.Prime ∧ 409 < p ∧ p < 409 + OMA.S_oeis_a090680.A033677 409 := by
  refine ⟨419, by norm_num, by decide, ?_⟩
  rw [A033677_409]
  decide
private theorem A033677_410 : OMA.S_oeis_a090680.A033677 410 = 41 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 410 ∧ 410 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 41 ∈ s)
  · have hne : s.Nonempty := ⟨41, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 410 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 410 → (t ∣ 410 ∧ 410 ≤ t * t) → 41 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_410 :
    ∃ p : ℕ, p.Prime ∧ 410 < p ∧ p < 410 + OMA.S_oeis_a090680.A033677 410 := by
  refine ⟨419, by norm_num, by decide, ?_⟩
  rw [A033677_410]
  decide
private theorem A033677_411 : OMA.S_oeis_a090680.A033677 411 = 137 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 411 ∧ 411 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 137 ∈ s)
  · have hne : s.Nonempty := ⟨137, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 411 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 411 → (t ∣ 411 ∧ 411 ≤ t * t) → 137 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_411 :
    ∃ p : ℕ, p.Prime ∧ 411 < p ∧ p < 411 + OMA.S_oeis_a090680.A033677 411 := by
  refine ⟨419, by norm_num, by decide, ?_⟩
  rw [A033677_411]
  decide
private theorem A033677_412 : OMA.S_oeis_a090680.A033677 412 = 103 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 412 ∧ 412 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 103 ∈ s)
  · have hne : s.Nonempty := ⟨103, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 412 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 412 → (t ∣ 412 ∧ 412 ≤ t * t) → 103 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_412 :
    ∃ p : ℕ, p.Prime ∧ 412 < p ∧ p < 412 + OMA.S_oeis_a090680.A033677 412 := by
  refine ⟨419, by norm_num, by decide, ?_⟩
  rw [A033677_412]
  decide
private theorem A033677_413 : OMA.S_oeis_a090680.A033677 413 = 59 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 413 ∧ 413 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 59 ∈ s)
  · have hne : s.Nonempty := ⟨59, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 413 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 413 → (t ∣ 413 ∧ 413 ≤ t * t) → 59 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_413 :
    ∃ p : ℕ, p.Prime ∧ 413 < p ∧ p < 413 + OMA.S_oeis_a090680.A033677 413 := by
  refine ⟨419, by norm_num, by decide, ?_⟩
  rw [A033677_413]
  decide
private theorem A033677_414 : OMA.S_oeis_a090680.A033677 414 = 23 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 414 ∧ 414 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 23 ∈ s)
  · have hne : s.Nonempty := ⟨23, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 414 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 414 → (t ∣ 414 ∧ 414 ≤ t * t) → 23 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_414 :
    ∃ p : ℕ, p.Prime ∧ 414 < p ∧ p < 414 + OMA.S_oeis_a090680.A033677 414 := by
  refine ⟨419, by norm_num, by decide, ?_⟩
  rw [A033677_414]
  decide
private theorem A033677_415 : OMA.S_oeis_a090680.A033677 415 = 83 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 415 ∧ 415 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 83 ∈ s)
  · have hne : s.Nonempty := ⟨83, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 415 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 415 → (t ∣ 415 ∧ 415 ≤ t * t) → 83 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_415 :
    ∃ p : ℕ, p.Prime ∧ 415 < p ∧ p < 415 + OMA.S_oeis_a090680.A033677 415 := by
  refine ⟨419, by norm_num, by decide, ?_⟩
  rw [A033677_415]
  decide
private theorem A033677_416 : OMA.S_oeis_a090680.A033677 416 = 26 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 416 ∧ 416 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 26 ∈ s)
  · have hne : s.Nonempty := ⟨26, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 416 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 416 → (t ∣ 416 ∧ 416 ≤ t * t) → 26 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_416 :
    ∃ p : ℕ, p.Prime ∧ 416 < p ∧ p < 416 + OMA.S_oeis_a090680.A033677 416 := by
  refine ⟨419, by norm_num, by decide, ?_⟩
  rw [A033677_416]
  decide
private theorem A033677_417 : OMA.S_oeis_a090680.A033677 417 = 139 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 417 ∧ 417 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 139 ∈ s)
  · have hne : s.Nonempty := ⟨139, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 417 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 417 → (t ∣ 417 ∧ 417 ≤ t * t) → 139 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_417 :
    ∃ p : ℕ, p.Prime ∧ 417 < p ∧ p < 417 + OMA.S_oeis_a090680.A033677 417 := by
  refine ⟨419, by norm_num, by decide, ?_⟩
  rw [A033677_417]
  decide
private theorem A033677_418 : OMA.S_oeis_a090680.A033677 418 = 22 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 418 ∧ 418 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 22 ∈ s)
  · have hne : s.Nonempty := ⟨22, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 418 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 418 → (t ∣ 418 ∧ 418 ≤ t * t) → 22 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_418 :
    ∃ p : ℕ, p.Prime ∧ 418 < p ∧ p < 418 + OMA.S_oeis_a090680.A033677 418 := by
  refine ⟨419, by norm_num, by decide, ?_⟩
  rw [A033677_418]
  decide
private theorem A033677_419 : OMA.S_oeis_a090680.A033677 419 = 419 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 419 ∧ 419 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 419 ∈ s)
  · have hne : s.Nonempty := ⟨419, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 419 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 419 → (t ∣ 419 ∧ 419 ≤ t * t) → 419 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_419 :
    ∃ p : ℕ, p.Prime ∧ 419 < p ∧ p < 419 + OMA.S_oeis_a090680.A033677 419 := by
  refine ⟨421, by norm_num, by decide, ?_⟩
  rw [A033677_419]
  decide
private theorem A033677_420 : OMA.S_oeis_a090680.A033677 420 = 21 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 420 ∧ 420 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 21 ∈ s)
  · have hne : s.Nonempty := ⟨21, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 420 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 420 → (t ∣ 420 ∧ 420 ≤ t * t) → 21 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_420 :
    ∃ p : ℕ, p.Prime ∧ 420 < p ∧ p < 420 + OMA.S_oeis_a090680.A033677 420 := by
  refine ⟨421, by norm_num, by decide, ?_⟩
  rw [A033677_420]
  decide
private theorem A033677_421 : OMA.S_oeis_a090680.A033677 421 = 421 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 421 ∧ 421 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 421 ∈ s)
  · have hne : s.Nonempty := ⟨421, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 421 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 421 → (t ∣ 421 ∧ 421 ≤ t * t) → 421 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_421 :
    ∃ p : ℕ, p.Prime ∧ 421 < p ∧ p < 421 + OMA.S_oeis_a090680.A033677 421 := by
  refine ⟨431, by norm_num, by decide, ?_⟩
  rw [A033677_421]
  decide
private theorem A033677_422 : OMA.S_oeis_a090680.A033677 422 = 211 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 422 ∧ 422 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 211 ∈ s)
  · have hne : s.Nonempty := ⟨211, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 422 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 422 → (t ∣ 422 ∧ 422 ≤ t * t) → 211 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_422 :
    ∃ p : ℕ, p.Prime ∧ 422 < p ∧ p < 422 + OMA.S_oeis_a090680.A033677 422 := by
  refine ⟨431, by norm_num, by decide, ?_⟩
  rw [A033677_422]
  decide
private theorem A033677_423 : OMA.S_oeis_a090680.A033677 423 = 47 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 423 ∧ 423 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 47 ∈ s)
  · have hne : s.Nonempty := ⟨47, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 423 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 423 → (t ∣ 423 ∧ 423 ≤ t * t) → 47 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_423 :
    ∃ p : ℕ, p.Prime ∧ 423 < p ∧ p < 423 + OMA.S_oeis_a090680.A033677 423 := by
  refine ⟨431, by norm_num, by decide, ?_⟩
  rw [A033677_423]
  decide
private theorem A033677_424 : OMA.S_oeis_a090680.A033677 424 = 53 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 424 ∧ 424 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 53 ∈ s)
  · have hne : s.Nonempty := ⟨53, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 424 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 424 → (t ∣ 424 ∧ 424 ≤ t * t) → 53 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_424 :
    ∃ p : ℕ, p.Prime ∧ 424 < p ∧ p < 424 + OMA.S_oeis_a090680.A033677 424 := by
  refine ⟨431, by norm_num, by decide, ?_⟩
  rw [A033677_424]
  decide
private theorem A033677_425 : OMA.S_oeis_a090680.A033677 425 = 25 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 425 ∧ 425 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 25 ∈ s)
  · have hne : s.Nonempty := ⟨25, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 425 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 425 → (t ∣ 425 ∧ 425 ≤ t * t) → 25 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_425 :
    ∃ p : ℕ, p.Prime ∧ 425 < p ∧ p < 425 + OMA.S_oeis_a090680.A033677 425 := by
  refine ⟨431, by norm_num, by decide, ?_⟩
  rw [A033677_425]
  decide
private theorem A033677_426 : OMA.S_oeis_a090680.A033677 426 = 71 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 426 ∧ 426 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 71 ∈ s)
  · have hne : s.Nonempty := ⟨71, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 426 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 426 → (t ∣ 426 ∧ 426 ≤ t * t) → 71 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_426 :
    ∃ p : ℕ, p.Prime ∧ 426 < p ∧ p < 426 + OMA.S_oeis_a090680.A033677 426 := by
  refine ⟨431, by norm_num, by decide, ?_⟩
  rw [A033677_426]
  decide
private theorem A033677_427 : OMA.S_oeis_a090680.A033677 427 = 61 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 427 ∧ 427 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 61 ∈ s)
  · have hne : s.Nonempty := ⟨61, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 427 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 427 → (t ∣ 427 ∧ 427 ≤ t * t) → 61 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_427 :
    ∃ p : ℕ, p.Prime ∧ 427 < p ∧ p < 427 + OMA.S_oeis_a090680.A033677 427 := by
  refine ⟨431, by norm_num, by decide, ?_⟩
  rw [A033677_427]
  decide
private theorem A033677_428 : OMA.S_oeis_a090680.A033677 428 = 107 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 428 ∧ 428 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 107 ∈ s)
  · have hne : s.Nonempty := ⟨107, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 428 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 428 → (t ∣ 428 ∧ 428 ≤ t * t) → 107 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_428 :
    ∃ p : ℕ, p.Prime ∧ 428 < p ∧ p < 428 + OMA.S_oeis_a090680.A033677 428 := by
  refine ⟨431, by norm_num, by decide, ?_⟩
  rw [A033677_428]
  decide
private theorem A033677_429 : OMA.S_oeis_a090680.A033677 429 = 33 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 429 ∧ 429 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 33 ∈ s)
  · have hne : s.Nonempty := ⟨33, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 429 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 429 → (t ∣ 429 ∧ 429 ≤ t * t) → 33 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_429 :
    ∃ p : ℕ, p.Prime ∧ 429 < p ∧ p < 429 + OMA.S_oeis_a090680.A033677 429 := by
  refine ⟨431, by norm_num, by decide, ?_⟩
  rw [A033677_429]
  decide
private theorem A033677_430 : OMA.S_oeis_a090680.A033677 430 = 43 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 430 ∧ 430 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 43 ∈ s)
  · have hne : s.Nonempty := ⟨43, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 430 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 430 → (t ∣ 430 ∧ 430 ≤ t * t) → 43 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_430 :
    ∃ p : ℕ, p.Prime ∧ 430 < p ∧ p < 430 + OMA.S_oeis_a090680.A033677 430 := by
  refine ⟨431, by norm_num, by decide, ?_⟩
  rw [A033677_430]
  decide
private theorem A033677_431 : OMA.S_oeis_a090680.A033677 431 = 431 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 431 ∧ 431 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 431 ∈ s)
  · have hne : s.Nonempty := ⟨431, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 431 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 431 → (t ∣ 431 ∧ 431 ≤ t * t) → 431 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_431 :
    ∃ p : ℕ, p.Prime ∧ 431 < p ∧ p < 431 + OMA.S_oeis_a090680.A033677 431 := by
  refine ⟨433, by norm_num, by decide, ?_⟩
  rw [A033677_431]
  decide
private theorem A033677_432 : OMA.S_oeis_a090680.A033677 432 = 24 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 432 ∧ 432 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 24 ∈ s)
  · have hne : s.Nonempty := ⟨24, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 432 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 432 → (t ∣ 432 ∧ 432 ≤ t * t) → 24 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_432 :
    ∃ p : ℕ, p.Prime ∧ 432 < p ∧ p < 432 + OMA.S_oeis_a090680.A033677 432 := by
  refine ⟨433, by norm_num, by decide, ?_⟩
  rw [A033677_432]
  decide
private theorem A033677_433 : OMA.S_oeis_a090680.A033677 433 = 433 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 433 ∧ 433 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 433 ∈ s)
  · have hne : s.Nonempty := ⟨433, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 433 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 433 → (t ∣ 433 ∧ 433 ≤ t * t) → 433 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_433 :
    ∃ p : ℕ, p.Prime ∧ 433 < p ∧ p < 433 + OMA.S_oeis_a090680.A033677 433 := by
  refine ⟨439, by norm_num, by decide, ?_⟩
  rw [A033677_433]
  decide
private theorem A033677_434 : OMA.S_oeis_a090680.A033677 434 = 31 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 434 ∧ 434 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 31 ∈ s)
  · have hne : s.Nonempty := ⟨31, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 434 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 434 → (t ∣ 434 ∧ 434 ≤ t * t) → 31 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_434 :
    ∃ p : ℕ, p.Prime ∧ 434 < p ∧ p < 434 + OMA.S_oeis_a090680.A033677 434 := by
  refine ⟨439, by norm_num, by decide, ?_⟩
  rw [A033677_434]
  decide
private theorem A033677_435 : OMA.S_oeis_a090680.A033677 435 = 29 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 435 ∧ 435 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 29 ∈ s)
  · have hne : s.Nonempty := ⟨29, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 435 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 435 → (t ∣ 435 ∧ 435 ≤ t * t) → 29 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_435 :
    ∃ p : ℕ, p.Prime ∧ 435 < p ∧ p < 435 + OMA.S_oeis_a090680.A033677 435 := by
  refine ⟨439, by norm_num, by decide, ?_⟩
  rw [A033677_435]
  decide
private theorem A033677_436 : OMA.S_oeis_a090680.A033677 436 = 109 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 436 ∧ 436 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 109 ∈ s)
  · have hne : s.Nonempty := ⟨109, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 436 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 436 → (t ∣ 436 ∧ 436 ≤ t * t) → 109 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_436 :
    ∃ p : ℕ, p.Prime ∧ 436 < p ∧ p < 436 + OMA.S_oeis_a090680.A033677 436 := by
  refine ⟨439, by norm_num, by decide, ?_⟩
  rw [A033677_436]
  decide
private theorem A033677_437 : OMA.S_oeis_a090680.A033677 437 = 23 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 437 ∧ 437 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 23 ∈ s)
  · have hne : s.Nonempty := ⟨23, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 437 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 437 → (t ∣ 437 ∧ 437 ≤ t * t) → 23 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_437 :
    ∃ p : ℕ, p.Prime ∧ 437 < p ∧ p < 437 + OMA.S_oeis_a090680.A033677 437 := by
  refine ⟨439, by norm_num, by decide, ?_⟩
  rw [A033677_437]
  decide
private theorem A033677_438 : OMA.S_oeis_a090680.A033677 438 = 73 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 438 ∧ 438 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 73 ∈ s)
  · have hne : s.Nonempty := ⟨73, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 438 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 438 → (t ∣ 438 ∧ 438 ≤ t * t) → 73 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_438 :
    ∃ p : ℕ, p.Prime ∧ 438 < p ∧ p < 438 + OMA.S_oeis_a090680.A033677 438 := by
  refine ⟨439, by norm_num, by decide, ?_⟩
  rw [A033677_438]
  decide
private theorem A033677_439 : OMA.S_oeis_a090680.A033677 439 = 439 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 439 ∧ 439 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 439 ∈ s)
  · have hne : s.Nonempty := ⟨439, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 439 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 439 → (t ∣ 439 ∧ 439 ≤ t * t) → 439 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_439 :
    ∃ p : ℕ, p.Prime ∧ 439 < p ∧ p < 439 + OMA.S_oeis_a090680.A033677 439 := by
  refine ⟨443, by norm_num, by decide, ?_⟩
  rw [A033677_439]
  decide
private theorem A033677_440 : OMA.S_oeis_a090680.A033677 440 = 22 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 440 ∧ 440 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 22 ∈ s)
  · have hne : s.Nonempty := ⟨22, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 440 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 440 → (t ∣ 440 ∧ 440 ≤ t * t) → 22 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_440 :
    ∃ p : ℕ, p.Prime ∧ 440 < p ∧ p < 440 + OMA.S_oeis_a090680.A033677 440 := by
  refine ⟨443, by norm_num, by decide, ?_⟩
  rw [A033677_440]
  decide
private theorem A033677_441 : OMA.S_oeis_a090680.A033677 441 = 21 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 441 ∧ 441 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 21 ∈ s)
  · have hne : s.Nonempty := ⟨21, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 441 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 441 → (t ∣ 441 ∧ 441 ≤ t * t) → 21 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_441 :
    ∃ p : ℕ, p.Prime ∧ 441 < p ∧ p < 441 + OMA.S_oeis_a090680.A033677 441 := by
  refine ⟨443, by norm_num, by decide, ?_⟩
  rw [A033677_441]
  decide
private theorem A033677_442 : OMA.S_oeis_a090680.A033677 442 = 26 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 442 ∧ 442 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 26 ∈ s)
  · have hne : s.Nonempty := ⟨26, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 442 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 442 → (t ∣ 442 ∧ 442 ≤ t * t) → 26 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_442 :
    ∃ p : ℕ, p.Prime ∧ 442 < p ∧ p < 442 + OMA.S_oeis_a090680.A033677 442 := by
  refine ⟨443, by norm_num, by decide, ?_⟩
  rw [A033677_442]
  decide
private theorem A033677_443 : OMA.S_oeis_a090680.A033677 443 = 443 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 443 ∧ 443 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 443 ∈ s)
  · have hne : s.Nonempty := ⟨443, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 443 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 443 → (t ∣ 443 ∧ 443 ≤ t * t) → 443 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_443 :
    ∃ p : ℕ, p.Prime ∧ 443 < p ∧ p < 443 + OMA.S_oeis_a090680.A033677 443 := by
  refine ⟨449, by norm_num, by decide, ?_⟩
  rw [A033677_443]
  decide
private theorem A033677_444 : OMA.S_oeis_a090680.A033677 444 = 37 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 444 ∧ 444 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 37 ∈ s)
  · have hne : s.Nonempty := ⟨37, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 444 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 444 → (t ∣ 444 ∧ 444 ≤ t * t) → 37 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_444 :
    ∃ p : ℕ, p.Prime ∧ 444 < p ∧ p < 444 + OMA.S_oeis_a090680.A033677 444 := by
  refine ⟨449, by norm_num, by decide, ?_⟩
  rw [A033677_444]
  decide
private theorem A033677_445 : OMA.S_oeis_a090680.A033677 445 = 89 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 445 ∧ 445 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 89 ∈ s)
  · have hne : s.Nonempty := ⟨89, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 445 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 445 → (t ∣ 445 ∧ 445 ≤ t * t) → 89 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_445 :
    ∃ p : ℕ, p.Prime ∧ 445 < p ∧ p < 445 + OMA.S_oeis_a090680.A033677 445 := by
  refine ⟨449, by norm_num, by decide, ?_⟩
  rw [A033677_445]
  decide
private theorem A033677_446 : OMA.S_oeis_a090680.A033677 446 = 223 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 446 ∧ 446 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 223 ∈ s)
  · have hne : s.Nonempty := ⟨223, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 446 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 446 → (t ∣ 446 ∧ 446 ≤ t * t) → 223 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_446 :
    ∃ p : ℕ, p.Prime ∧ 446 < p ∧ p < 446 + OMA.S_oeis_a090680.A033677 446 := by
  refine ⟨449, by norm_num, by decide, ?_⟩
  rw [A033677_446]
  decide
private theorem A033677_447 : OMA.S_oeis_a090680.A033677 447 = 149 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 447 ∧ 447 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 149 ∈ s)
  · have hne : s.Nonempty := ⟨149, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 447 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 447 → (t ∣ 447 ∧ 447 ≤ t * t) → 149 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_447 :
    ∃ p : ℕ, p.Prime ∧ 447 < p ∧ p < 447 + OMA.S_oeis_a090680.A033677 447 := by
  refine ⟨449, by norm_num, by decide, ?_⟩
  rw [A033677_447]
  decide
private theorem A033677_448 : OMA.S_oeis_a090680.A033677 448 = 28 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 448 ∧ 448 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 28 ∈ s)
  · have hne : s.Nonempty := ⟨28, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 448 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 448 → (t ∣ 448 ∧ 448 ≤ t * t) → 28 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_448 :
    ∃ p : ℕ, p.Prime ∧ 448 < p ∧ p < 448 + OMA.S_oeis_a090680.A033677 448 := by
  refine ⟨449, by norm_num, by decide, ?_⟩
  rw [A033677_448]
  decide
private theorem A033677_449 : OMA.S_oeis_a090680.A033677 449 = 449 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 449 ∧ 449 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 449 ∈ s)
  · have hne : s.Nonempty := ⟨449, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 449 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 449 → (t ∣ 449 ∧ 449 ≤ t * t) → 449 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_449 :
    ∃ p : ℕ, p.Prime ∧ 449 < p ∧ p < 449 + OMA.S_oeis_a090680.A033677 449 := by
  refine ⟨457, by norm_num, by decide, ?_⟩
  rw [A033677_449]
  decide
private theorem A033677_450 : OMA.S_oeis_a090680.A033677 450 = 25 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 450 ∧ 450 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 25 ∈ s)
  · have hne : s.Nonempty := ⟨25, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 450 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 450 → (t ∣ 450 ∧ 450 ≤ t * t) → 25 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_450 :
    ∃ p : ℕ, p.Prime ∧ 450 < p ∧ p < 450 + OMA.S_oeis_a090680.A033677 450 := by
  refine ⟨457, by norm_num, by decide, ?_⟩
  rw [A033677_450]
  decide
private theorem A033677_451 : OMA.S_oeis_a090680.A033677 451 = 41 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 451 ∧ 451 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 41 ∈ s)
  · have hne : s.Nonempty := ⟨41, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 451 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 451 → (t ∣ 451 ∧ 451 ≤ t * t) → 41 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_451 :
    ∃ p : ℕ, p.Prime ∧ 451 < p ∧ p < 451 + OMA.S_oeis_a090680.A033677 451 := by
  refine ⟨457, by norm_num, by decide, ?_⟩
  rw [A033677_451]
  decide
private theorem A033677_452 : OMA.S_oeis_a090680.A033677 452 = 113 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 452 ∧ 452 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 113 ∈ s)
  · have hne : s.Nonempty := ⟨113, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 452 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 452 → (t ∣ 452 ∧ 452 ≤ t * t) → 113 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_452 :
    ∃ p : ℕ, p.Prime ∧ 452 < p ∧ p < 452 + OMA.S_oeis_a090680.A033677 452 := by
  refine ⟨457, by norm_num, by decide, ?_⟩
  rw [A033677_452]
  decide
private theorem A033677_453 : OMA.S_oeis_a090680.A033677 453 = 151 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 453 ∧ 453 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 151 ∈ s)
  · have hne : s.Nonempty := ⟨151, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 453 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 453 → (t ∣ 453 ∧ 453 ≤ t * t) → 151 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_453 :
    ∃ p : ℕ, p.Prime ∧ 453 < p ∧ p < 453 + OMA.S_oeis_a090680.A033677 453 := by
  refine ⟨457, by norm_num, by decide, ?_⟩
  rw [A033677_453]
  decide
private theorem A033677_454 : OMA.S_oeis_a090680.A033677 454 = 227 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 454 ∧ 454 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 227 ∈ s)
  · have hne : s.Nonempty := ⟨227, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 454 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 454 → (t ∣ 454 ∧ 454 ≤ t * t) → 227 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_454 :
    ∃ p : ℕ, p.Prime ∧ 454 < p ∧ p < 454 + OMA.S_oeis_a090680.A033677 454 := by
  refine ⟨457, by norm_num, by decide, ?_⟩
  rw [A033677_454]
  decide
private theorem A033677_455 : OMA.S_oeis_a090680.A033677 455 = 35 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 455 ∧ 455 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 35 ∈ s)
  · have hne : s.Nonempty := ⟨35, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 455 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 455 → (t ∣ 455 ∧ 455 ≤ t * t) → 35 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_455 :
    ∃ p : ℕ, p.Prime ∧ 455 < p ∧ p < 455 + OMA.S_oeis_a090680.A033677 455 := by
  refine ⟨457, by norm_num, by decide, ?_⟩
  rw [A033677_455]
  decide
private theorem A033677_456 : OMA.S_oeis_a090680.A033677 456 = 24 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 456 ∧ 456 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 24 ∈ s)
  · have hne : s.Nonempty := ⟨24, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 456 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 456 → (t ∣ 456 ∧ 456 ≤ t * t) → 24 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_456 :
    ∃ p : ℕ, p.Prime ∧ 456 < p ∧ p < 456 + OMA.S_oeis_a090680.A033677 456 := by
  refine ⟨457, by norm_num, by decide, ?_⟩
  rw [A033677_456]
  decide
private theorem A033677_457 : OMA.S_oeis_a090680.A033677 457 = 457 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 457 ∧ 457 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 457 ∈ s)
  · have hne : s.Nonempty := ⟨457, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 457 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 457 → (t ∣ 457 ∧ 457 ≤ t * t) → 457 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_457 :
    ∃ p : ℕ, p.Prime ∧ 457 < p ∧ p < 457 + OMA.S_oeis_a090680.A033677 457 := by
  refine ⟨461, by norm_num, by decide, ?_⟩
  rw [A033677_457]
  decide
private theorem A033677_458 : OMA.S_oeis_a090680.A033677 458 = 229 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 458 ∧ 458 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 229 ∈ s)
  · have hne : s.Nonempty := ⟨229, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 458 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 458 → (t ∣ 458 ∧ 458 ≤ t * t) → 229 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_458 :
    ∃ p : ℕ, p.Prime ∧ 458 < p ∧ p < 458 + OMA.S_oeis_a090680.A033677 458 := by
  refine ⟨461, by norm_num, by decide, ?_⟩
  rw [A033677_458]
  decide
private theorem A033677_459 : OMA.S_oeis_a090680.A033677 459 = 27 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 459 ∧ 459 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 27 ∈ s)
  · have hne : s.Nonempty := ⟨27, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 459 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 459 → (t ∣ 459 ∧ 459 ≤ t * t) → 27 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_459 :
    ∃ p : ℕ, p.Prime ∧ 459 < p ∧ p < 459 + OMA.S_oeis_a090680.A033677 459 := by
  refine ⟨461, by norm_num, by decide, ?_⟩
  rw [A033677_459]
  decide
private theorem A033677_460 : OMA.S_oeis_a090680.A033677 460 = 23 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 460 ∧ 460 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 23 ∈ s)
  · have hne : s.Nonempty := ⟨23, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 460 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 460 → (t ∣ 460 ∧ 460 ≤ t * t) → 23 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_460 :
    ∃ p : ℕ, p.Prime ∧ 460 < p ∧ p < 460 + OMA.S_oeis_a090680.A033677 460 := by
  refine ⟨461, by norm_num, by decide, ?_⟩
  rw [A033677_460]
  decide
private theorem A033677_461 : OMA.S_oeis_a090680.A033677 461 = 461 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 461 ∧ 461 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 461 ∈ s)
  · have hne : s.Nonempty := ⟨461, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 461 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 461 → (t ∣ 461 ∧ 461 ≤ t * t) → 461 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_461 :
    ∃ p : ℕ, p.Prime ∧ 461 < p ∧ p < 461 + OMA.S_oeis_a090680.A033677 461 := by
  refine ⟨463, by norm_num, by decide, ?_⟩
  rw [A033677_461]
  decide
private theorem A033677_462 : OMA.S_oeis_a090680.A033677 462 = 22 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 462 ∧ 462 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 22 ∈ s)
  · have hne : s.Nonempty := ⟨22, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 462 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 462 → (t ∣ 462 ∧ 462 ≤ t * t) → 22 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_462 :
    ∃ p : ℕ, p.Prime ∧ 462 < p ∧ p < 462 + OMA.S_oeis_a090680.A033677 462 := by
  refine ⟨463, by norm_num, by decide, ?_⟩
  rw [A033677_462]
  decide
private theorem A033677_463 : OMA.S_oeis_a090680.A033677 463 = 463 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 463 ∧ 463 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 463 ∈ s)
  · have hne : s.Nonempty := ⟨463, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 463 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 463 → (t ∣ 463 ∧ 463 ≤ t * t) → 463 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_463 :
    ∃ p : ℕ, p.Prime ∧ 463 < p ∧ p < 463 + OMA.S_oeis_a090680.A033677 463 := by
  refine ⟨467, by norm_num, by decide, ?_⟩
  rw [A033677_463]
  decide
private theorem A033677_464 : OMA.S_oeis_a090680.A033677 464 = 29 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 464 ∧ 464 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 29 ∈ s)
  · have hne : s.Nonempty := ⟨29, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 464 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 464 → (t ∣ 464 ∧ 464 ≤ t * t) → 29 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_464 :
    ∃ p : ℕ, p.Prime ∧ 464 < p ∧ p < 464 + OMA.S_oeis_a090680.A033677 464 := by
  refine ⟨467, by norm_num, by decide, ?_⟩
  rw [A033677_464]
  decide
private theorem A033677_465 : OMA.S_oeis_a090680.A033677 465 = 31 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 465 ∧ 465 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 31 ∈ s)
  · have hne : s.Nonempty := ⟨31, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 465 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 465 → (t ∣ 465 ∧ 465 ≤ t * t) → 31 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_465 :
    ∃ p : ℕ, p.Prime ∧ 465 < p ∧ p < 465 + OMA.S_oeis_a090680.A033677 465 := by
  refine ⟨467, by norm_num, by decide, ?_⟩
  rw [A033677_465]
  decide
private theorem A033677_466 : OMA.S_oeis_a090680.A033677 466 = 233 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 466 ∧ 466 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 233 ∈ s)
  · have hne : s.Nonempty := ⟨233, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 466 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 466 → (t ∣ 466 ∧ 466 ≤ t * t) → 233 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_466 :
    ∃ p : ℕ, p.Prime ∧ 466 < p ∧ p < 466 + OMA.S_oeis_a090680.A033677 466 := by
  refine ⟨467, by norm_num, by decide, ?_⟩
  rw [A033677_466]
  decide
private theorem A033677_467 : OMA.S_oeis_a090680.A033677 467 = 467 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 467 ∧ 467 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 467 ∈ s)
  · have hne : s.Nonempty := ⟨467, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 467 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 467 → (t ∣ 467 ∧ 467 ≤ t * t) → 467 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_467 :
    ∃ p : ℕ, p.Prime ∧ 467 < p ∧ p < 467 + OMA.S_oeis_a090680.A033677 467 := by
  refine ⟨479, by norm_num, by decide, ?_⟩
  rw [A033677_467]
  decide
private theorem A033677_468 : OMA.S_oeis_a090680.A033677 468 = 26 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 468 ∧ 468 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 26 ∈ s)
  · have hne : s.Nonempty := ⟨26, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 468 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 468 → (t ∣ 468 ∧ 468 ≤ t * t) → 26 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_468 :
    ∃ p : ℕ, p.Prime ∧ 468 < p ∧ p < 468 + OMA.S_oeis_a090680.A033677 468 := by
  refine ⟨479, by norm_num, by decide, ?_⟩
  rw [A033677_468]
  decide
private theorem A033677_469 : OMA.S_oeis_a090680.A033677 469 = 67 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 469 ∧ 469 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 67 ∈ s)
  · have hne : s.Nonempty := ⟨67, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 469 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 469 → (t ∣ 469 ∧ 469 ≤ t * t) → 67 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_469 :
    ∃ p : ℕ, p.Prime ∧ 469 < p ∧ p < 469 + OMA.S_oeis_a090680.A033677 469 := by
  refine ⟨479, by norm_num, by decide, ?_⟩
  rw [A033677_469]
  decide
private theorem A033677_470 : OMA.S_oeis_a090680.A033677 470 = 47 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 470 ∧ 470 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 47 ∈ s)
  · have hne : s.Nonempty := ⟨47, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 470 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 470 → (t ∣ 470 ∧ 470 ≤ t * t) → 47 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_470 :
    ∃ p : ℕ, p.Prime ∧ 470 < p ∧ p < 470 + OMA.S_oeis_a090680.A033677 470 := by
  refine ⟨479, by norm_num, by decide, ?_⟩
  rw [A033677_470]
  decide
private theorem A033677_471 : OMA.S_oeis_a090680.A033677 471 = 157 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 471 ∧ 471 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 157 ∈ s)
  · have hne : s.Nonempty := ⟨157, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 471 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 471 → (t ∣ 471 ∧ 471 ≤ t * t) → 157 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_471 :
    ∃ p : ℕ, p.Prime ∧ 471 < p ∧ p < 471 + OMA.S_oeis_a090680.A033677 471 := by
  refine ⟨479, by norm_num, by decide, ?_⟩
  rw [A033677_471]
  decide
private theorem A033677_472 : OMA.S_oeis_a090680.A033677 472 = 59 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 472 ∧ 472 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 59 ∈ s)
  · have hne : s.Nonempty := ⟨59, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 472 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 472 → (t ∣ 472 ∧ 472 ≤ t * t) → 59 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_472 :
    ∃ p : ℕ, p.Prime ∧ 472 < p ∧ p < 472 + OMA.S_oeis_a090680.A033677 472 := by
  refine ⟨479, by norm_num, by decide, ?_⟩
  rw [A033677_472]
  decide
private theorem A033677_473 : OMA.S_oeis_a090680.A033677 473 = 43 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 473 ∧ 473 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 43 ∈ s)
  · have hne : s.Nonempty := ⟨43, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 473 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 473 → (t ∣ 473 ∧ 473 ≤ t * t) → 43 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_473 :
    ∃ p : ℕ, p.Prime ∧ 473 < p ∧ p < 473 + OMA.S_oeis_a090680.A033677 473 := by
  refine ⟨479, by norm_num, by decide, ?_⟩
  rw [A033677_473]
  decide
private theorem A033677_474 : OMA.S_oeis_a090680.A033677 474 = 79 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 474 ∧ 474 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 79 ∈ s)
  · have hne : s.Nonempty := ⟨79, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 474 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 474 → (t ∣ 474 ∧ 474 ≤ t * t) → 79 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_474 :
    ∃ p : ℕ, p.Prime ∧ 474 < p ∧ p < 474 + OMA.S_oeis_a090680.A033677 474 := by
  refine ⟨479, by norm_num, by decide, ?_⟩
  rw [A033677_474]
  decide
private theorem A033677_475 : OMA.S_oeis_a090680.A033677 475 = 25 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 475 ∧ 475 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 25 ∈ s)
  · have hne : s.Nonempty := ⟨25, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 475 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 475 → (t ∣ 475 ∧ 475 ≤ t * t) → 25 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_475 :
    ∃ p : ℕ, p.Prime ∧ 475 < p ∧ p < 475 + OMA.S_oeis_a090680.A033677 475 := by
  refine ⟨479, by norm_num, by decide, ?_⟩
  rw [A033677_475]
  decide
private theorem A033677_476 : OMA.S_oeis_a090680.A033677 476 = 28 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 476 ∧ 476 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 28 ∈ s)
  · have hne : s.Nonempty := ⟨28, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 476 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 476 → (t ∣ 476 ∧ 476 ≤ t * t) → 28 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_476 :
    ∃ p : ℕ, p.Prime ∧ 476 < p ∧ p < 476 + OMA.S_oeis_a090680.A033677 476 := by
  refine ⟨479, by norm_num, by decide, ?_⟩
  rw [A033677_476]
  decide
private theorem A033677_477 : OMA.S_oeis_a090680.A033677 477 = 53 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 477 ∧ 477 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 53 ∈ s)
  · have hne : s.Nonempty := ⟨53, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 477 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 477 → (t ∣ 477 ∧ 477 ≤ t * t) → 53 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_477 :
    ∃ p : ℕ, p.Prime ∧ 477 < p ∧ p < 477 + OMA.S_oeis_a090680.A033677 477 := by
  refine ⟨479, by norm_num, by decide, ?_⟩
  rw [A033677_477]
  decide
private theorem A033677_478 : OMA.S_oeis_a090680.A033677 478 = 239 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 478 ∧ 478 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 239 ∈ s)
  · have hne : s.Nonempty := ⟨239, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 478 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 478 → (t ∣ 478 ∧ 478 ≤ t * t) → 239 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_478 :
    ∃ p : ℕ, p.Prime ∧ 478 < p ∧ p < 478 + OMA.S_oeis_a090680.A033677 478 := by
  refine ⟨479, by norm_num, by decide, ?_⟩
  rw [A033677_478]
  decide
private theorem A033677_479 : OMA.S_oeis_a090680.A033677 479 = 479 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 479 ∧ 479 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 479 ∈ s)
  · have hne : s.Nonempty := ⟨479, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 479 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 479 → (t ∣ 479 ∧ 479 ≤ t * t) → 479 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_479 :
    ∃ p : ℕ, p.Prime ∧ 479 < p ∧ p < 479 + OMA.S_oeis_a090680.A033677 479 := by
  refine ⟨487, by norm_num, by decide, ?_⟩
  rw [A033677_479]
  decide
private theorem A033677_480 : OMA.S_oeis_a090680.A033677 480 = 24 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 480 ∧ 480 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 24 ∈ s)
  · have hne : s.Nonempty := ⟨24, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 480 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 480 → (t ∣ 480 ∧ 480 ≤ t * t) → 24 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_480 :
    ∃ p : ℕ, p.Prime ∧ 480 < p ∧ p < 480 + OMA.S_oeis_a090680.A033677 480 := by
  refine ⟨487, by norm_num, by decide, ?_⟩
  rw [A033677_480]
  decide
private theorem A033677_481 : OMA.S_oeis_a090680.A033677 481 = 37 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 481 ∧ 481 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 37 ∈ s)
  · have hne : s.Nonempty := ⟨37, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 481 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 481 → (t ∣ 481 ∧ 481 ≤ t * t) → 37 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_481 :
    ∃ p : ℕ, p.Prime ∧ 481 < p ∧ p < 481 + OMA.S_oeis_a090680.A033677 481 := by
  refine ⟨487, by norm_num, by decide, ?_⟩
  rw [A033677_481]
  decide
private theorem A033677_482 : OMA.S_oeis_a090680.A033677 482 = 241 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 482 ∧ 482 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 241 ∈ s)
  · have hne : s.Nonempty := ⟨241, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 482 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 482 → (t ∣ 482 ∧ 482 ≤ t * t) → 241 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_482 :
    ∃ p : ℕ, p.Prime ∧ 482 < p ∧ p < 482 + OMA.S_oeis_a090680.A033677 482 := by
  refine ⟨487, by norm_num, by decide, ?_⟩
  rw [A033677_482]
  decide
private theorem A033677_483 : OMA.S_oeis_a090680.A033677 483 = 23 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 483 ∧ 483 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 23 ∈ s)
  · have hne : s.Nonempty := ⟨23, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 483 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 483 → (t ∣ 483 ∧ 483 ≤ t * t) → 23 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_483 :
    ∃ p : ℕ, p.Prime ∧ 483 < p ∧ p < 483 + OMA.S_oeis_a090680.A033677 483 := by
  refine ⟨487, by norm_num, by decide, ?_⟩
  rw [A033677_483]
  decide
private theorem A033677_484 : OMA.S_oeis_a090680.A033677 484 = 22 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 484 ∧ 484 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 22 ∈ s)
  · have hne : s.Nonempty := ⟨22, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 484 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 484 → (t ∣ 484 ∧ 484 ≤ t * t) → 22 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_484 :
    ∃ p : ℕ, p.Prime ∧ 484 < p ∧ p < 484 + OMA.S_oeis_a090680.A033677 484 := by
  refine ⟨487, by norm_num, by decide, ?_⟩
  rw [A033677_484]
  decide
private theorem A033677_485 : OMA.S_oeis_a090680.A033677 485 = 97 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 485 ∧ 485 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 97 ∈ s)
  · have hne : s.Nonempty := ⟨97, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 485 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 485 → (t ∣ 485 ∧ 485 ≤ t * t) → 97 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_485 :
    ∃ p : ℕ, p.Prime ∧ 485 < p ∧ p < 485 + OMA.S_oeis_a090680.A033677 485 := by
  refine ⟨487, by norm_num, by decide, ?_⟩
  rw [A033677_485]
  decide
private theorem A033677_486 : OMA.S_oeis_a090680.A033677 486 = 27 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 486 ∧ 486 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 27 ∈ s)
  · have hne : s.Nonempty := ⟨27, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 486 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 486 → (t ∣ 486 ∧ 486 ≤ t * t) → 27 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_486 :
    ∃ p : ℕ, p.Prime ∧ 486 < p ∧ p < 486 + OMA.S_oeis_a090680.A033677 486 := by
  refine ⟨487, by norm_num, by decide, ?_⟩
  rw [A033677_486]
  decide
private theorem A033677_487 : OMA.S_oeis_a090680.A033677 487 = 487 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 487 ∧ 487 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 487 ∈ s)
  · have hne : s.Nonempty := ⟨487, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 487 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 487 → (t ∣ 487 ∧ 487 ≤ t * t) → 487 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_487 :
    ∃ p : ℕ, p.Prime ∧ 487 < p ∧ p < 487 + OMA.S_oeis_a090680.A033677 487 := by
  refine ⟨491, by norm_num, by decide, ?_⟩
  rw [A033677_487]
  decide
private theorem A033677_488 : OMA.S_oeis_a090680.A033677 488 = 61 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 488 ∧ 488 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 61 ∈ s)
  · have hne : s.Nonempty := ⟨61, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 488 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 488 → (t ∣ 488 ∧ 488 ≤ t * t) → 61 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_488 :
    ∃ p : ℕ, p.Prime ∧ 488 < p ∧ p < 488 + OMA.S_oeis_a090680.A033677 488 := by
  refine ⟨491, by norm_num, by decide, ?_⟩
  rw [A033677_488]
  decide
private theorem A033677_489 : OMA.S_oeis_a090680.A033677 489 = 163 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 489 ∧ 489 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 163 ∈ s)
  · have hne : s.Nonempty := ⟨163, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 489 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 489 → (t ∣ 489 ∧ 489 ≤ t * t) → 163 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_489 :
    ∃ p : ℕ, p.Prime ∧ 489 < p ∧ p < 489 + OMA.S_oeis_a090680.A033677 489 := by
  refine ⟨491, by norm_num, by decide, ?_⟩
  rw [A033677_489]
  decide
private theorem A033677_490 : OMA.S_oeis_a090680.A033677 490 = 35 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 490 ∧ 490 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 35 ∈ s)
  · have hne : s.Nonempty := ⟨35, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 490 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 490 → (t ∣ 490 ∧ 490 ≤ t * t) → 35 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_490 :
    ∃ p : ℕ, p.Prime ∧ 490 < p ∧ p < 490 + OMA.S_oeis_a090680.A033677 490 := by
  refine ⟨491, by norm_num, by decide, ?_⟩
  rw [A033677_490]
  decide
private theorem A033677_491 : OMA.S_oeis_a090680.A033677 491 = 491 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 491 ∧ 491 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 491 ∈ s)
  · have hne : s.Nonempty := ⟨491, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 491 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 491 → (t ∣ 491 ∧ 491 ≤ t * t) → 491 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_491 :
    ∃ p : ℕ, p.Prime ∧ 491 < p ∧ p < 491 + OMA.S_oeis_a090680.A033677 491 := by
  refine ⟨499, by norm_num, by decide, ?_⟩
  rw [A033677_491]
  decide
private theorem A033677_492 : OMA.S_oeis_a090680.A033677 492 = 41 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 492 ∧ 492 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 41 ∈ s)
  · have hne : s.Nonempty := ⟨41, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 492 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 492 → (t ∣ 492 ∧ 492 ≤ t * t) → 41 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_492 :
    ∃ p : ℕ, p.Prime ∧ 492 < p ∧ p < 492 + OMA.S_oeis_a090680.A033677 492 := by
  refine ⟨499, by norm_num, by decide, ?_⟩
  rw [A033677_492]
  decide
private theorem A033677_493 : OMA.S_oeis_a090680.A033677 493 = 29 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 493 ∧ 493 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 29 ∈ s)
  · have hne : s.Nonempty := ⟨29, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 493 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 493 → (t ∣ 493 ∧ 493 ≤ t * t) → 29 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_493 :
    ∃ p : ℕ, p.Prime ∧ 493 < p ∧ p < 493 + OMA.S_oeis_a090680.A033677 493 := by
  refine ⟨499, by norm_num, by decide, ?_⟩
  rw [A033677_493]
  decide
private theorem A033677_494 : OMA.S_oeis_a090680.A033677 494 = 26 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 494 ∧ 494 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 26 ∈ s)
  · have hne : s.Nonempty := ⟨26, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 494 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 494 → (t ∣ 494 ∧ 494 ≤ t * t) → 26 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_494 :
    ∃ p : ℕ, p.Prime ∧ 494 < p ∧ p < 494 + OMA.S_oeis_a090680.A033677 494 := by
  refine ⟨499, by norm_num, by decide, ?_⟩
  rw [A033677_494]
  decide
private theorem A033677_495 : OMA.S_oeis_a090680.A033677 495 = 33 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 495 ∧ 495 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 33 ∈ s)
  · have hne : s.Nonempty := ⟨33, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 495 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 495 → (t ∣ 495 ∧ 495 ≤ t * t) → 33 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_495 :
    ∃ p : ℕ, p.Prime ∧ 495 < p ∧ p < 495 + OMA.S_oeis_a090680.A033677 495 := by
  refine ⟨499, by norm_num, by decide, ?_⟩
  rw [A033677_495]
  decide
private theorem A033677_496 : OMA.S_oeis_a090680.A033677 496 = 31 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 496 ∧ 496 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 31 ∈ s)
  · have hne : s.Nonempty := ⟨31, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 496 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 496 → (t ∣ 496 ∧ 496 ≤ t * t) → 31 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_496 :
    ∃ p : ℕ, p.Prime ∧ 496 < p ∧ p < 496 + OMA.S_oeis_a090680.A033677 496 := by
  refine ⟨499, by norm_num, by decide, ?_⟩
  rw [A033677_496]
  decide
private theorem A033677_497 : OMA.S_oeis_a090680.A033677 497 = 71 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 497 ∧ 497 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 71 ∈ s)
  · have hne : s.Nonempty := ⟨71, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 497 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 497 → (t ∣ 497 ∧ 497 ≤ t * t) → 71 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_497 :
    ∃ p : ℕ, p.Prime ∧ 497 < p ∧ p < 497 + OMA.S_oeis_a090680.A033677 497 := by
  refine ⟨499, by norm_num, by decide, ?_⟩
  rw [A033677_497]
  decide
private theorem A033677_498 : OMA.S_oeis_a090680.A033677 498 = 83 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 498 ∧ 498 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 83 ∈ s)
  · have hne : s.Nonempty := ⟨83, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 498 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 498 → (t ∣ 498 ∧ 498 ≤ t * t) → 83 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_498 :
    ∃ p : ℕ, p.Prime ∧ 498 < p ∧ p < 498 + OMA.S_oeis_a090680.A033677 498 := by
  refine ⟨499, by norm_num, by decide, ?_⟩
  rw [A033677_498]
  decide
private theorem A033677_499 : OMA.S_oeis_a090680.A033677 499 = 499 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 499 ∧ 499 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 499 ∈ s)
  · have hne : s.Nonempty := ⟨499, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 499 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 499 → (t ∣ 499 ∧ 499 ≤ t * t) → 499 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_499 :
    ∃ p : ℕ, p.Prime ∧ 499 < p ∧ p < 499 + OMA.S_oeis_a090680.A033677 499 := by
  refine ⟨503, by norm_num, by decide, ?_⟩
  rw [A033677_499]
  decide
private theorem A033677_500 : OMA.S_oeis_a090680.A033677 500 = 25 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 500 ∧ 500 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 25 ∈ s)
  · have hne : s.Nonempty := ⟨25, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 500 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 500 → (t ∣ 500 ∧ 500 ≤ t * t) → 25 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_500 :
    ∃ p : ℕ, p.Prime ∧ 500 < p ∧ p < 500 + OMA.S_oeis_a090680.A033677 500 := by
  refine ⟨503, by norm_num, by decide, ?_⟩
  rw [A033677_500]
  decide
private theorem A033677_501 : OMA.S_oeis_a090680.A033677 501 = 167 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 501 ∧ 501 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 167 ∈ s)
  · have hne : s.Nonempty := ⟨167, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 501 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 501 → (t ∣ 501 ∧ 501 ≤ t * t) → 167 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_501 :
    ∃ p : ℕ, p.Prime ∧ 501 < p ∧ p < 501 + OMA.S_oeis_a090680.A033677 501 := by
  refine ⟨503, by norm_num, by decide, ?_⟩
  rw [A033677_501]
  decide
private theorem A033677_502 : OMA.S_oeis_a090680.A033677 502 = 251 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 502 ∧ 502 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 251 ∈ s)
  · have hne : s.Nonempty := ⟨251, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 502 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 502 → (t ∣ 502 ∧ 502 ≤ t * t) → 251 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_502 :
    ∃ p : ℕ, p.Prime ∧ 502 < p ∧ p < 502 + OMA.S_oeis_a090680.A033677 502 := by
  refine ⟨503, by norm_num, by decide, ?_⟩
  rw [A033677_502]
  decide
private theorem A033677_503 : OMA.S_oeis_a090680.A033677 503 = 503 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 503 ∧ 503 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 503 ∈ s)
  · have hne : s.Nonempty := ⟨503, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 503 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 503 → (t ∣ 503 ∧ 503 ≤ t * t) → 503 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_503 :
    ∃ p : ℕ, p.Prime ∧ 503 < p ∧ p < 503 + OMA.S_oeis_a090680.A033677 503 := by
  refine ⟨509, by norm_num, by decide, ?_⟩
  rw [A033677_503]
  decide
private theorem A033677_504 : OMA.S_oeis_a090680.A033677 504 = 24 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 504 ∧ 504 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 24 ∈ s)
  · have hne : s.Nonempty := ⟨24, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 504 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 504 → (t ∣ 504 ∧ 504 ≤ t * t) → 24 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_504 :
    ∃ p : ℕ, p.Prime ∧ 504 < p ∧ p < 504 + OMA.S_oeis_a090680.A033677 504 := by
  refine ⟨509, by norm_num, by decide, ?_⟩
  rw [A033677_504]
  decide
private theorem A033677_505 : OMA.S_oeis_a090680.A033677 505 = 101 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 505 ∧ 505 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 101 ∈ s)
  · have hne : s.Nonempty := ⟨101, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 505 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 505 → (t ∣ 505 ∧ 505 ≤ t * t) → 101 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_505 :
    ∃ p : ℕ, p.Prime ∧ 505 < p ∧ p < 505 + OMA.S_oeis_a090680.A033677 505 := by
  refine ⟨509, by norm_num, by decide, ?_⟩
  rw [A033677_505]
  decide
private theorem A033677_506 : OMA.S_oeis_a090680.A033677 506 = 23 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 506 ∧ 506 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 23 ∈ s)
  · have hne : s.Nonempty := ⟨23, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 506 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 506 → (t ∣ 506 ∧ 506 ≤ t * t) → 23 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_506 :
    ∃ p : ℕ, p.Prime ∧ 506 < p ∧ p < 506 + OMA.S_oeis_a090680.A033677 506 := by
  refine ⟨509, by norm_num, by decide, ?_⟩
  rw [A033677_506]
  decide
private theorem A033677_507 : OMA.S_oeis_a090680.A033677 507 = 39 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 507 ∧ 507 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 39 ∈ s)
  · have hne : s.Nonempty := ⟨39, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 507 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 507 → (t ∣ 507 ∧ 507 ≤ t * t) → 39 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_507 :
    ∃ p : ℕ, p.Prime ∧ 507 < p ∧ p < 507 + OMA.S_oeis_a090680.A033677 507 := by
  refine ⟨509, by norm_num, by decide, ?_⟩
  rw [A033677_507]
  decide
private theorem A033677_508 : OMA.S_oeis_a090680.A033677 508 = 127 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 508 ∧ 508 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 127 ∈ s)
  · have hne : s.Nonempty := ⟨127, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 508 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 508 → (t ∣ 508 ∧ 508 ≤ t * t) → 127 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_508 :
    ∃ p : ℕ, p.Prime ∧ 508 < p ∧ p < 508 + OMA.S_oeis_a090680.A033677 508 := by
  refine ⟨509, by norm_num, by decide, ?_⟩
  rw [A033677_508]
  decide
private theorem A033677_509 : OMA.S_oeis_a090680.A033677 509 = 509 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 509 ∧ 509 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 509 ∈ s)
  · have hne : s.Nonempty := ⟨509, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 509 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 509 → (t ∣ 509 ∧ 509 ≤ t * t) → 509 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_509 :
    ∃ p : ℕ, p.Prime ∧ 509 < p ∧ p < 509 + OMA.S_oeis_a090680.A033677 509 := by
  refine ⟨521, by norm_num, by decide, ?_⟩
  rw [A033677_509]
  decide
private theorem A033677_510 : OMA.S_oeis_a090680.A033677 510 = 30 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 510 ∧ 510 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 30 ∈ s)
  · have hne : s.Nonempty := ⟨30, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 510 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 510 → (t ∣ 510 ∧ 510 ≤ t * t) → 30 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_510 :
    ∃ p : ℕ, p.Prime ∧ 510 < p ∧ p < 510 + OMA.S_oeis_a090680.A033677 510 := by
  refine ⟨521, by norm_num, by decide, ?_⟩
  rw [A033677_510]
  decide
private theorem A033677_511 : OMA.S_oeis_a090680.A033677 511 = 73 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 511 ∧ 511 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 73 ∈ s)
  · have hne : s.Nonempty := ⟨73, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 511 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 511 → (t ∣ 511 ∧ 511 ≤ t * t) → 73 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_511 :
    ∃ p : ℕ, p.Prime ∧ 511 < p ∧ p < 511 + OMA.S_oeis_a090680.A033677 511 := by
  refine ⟨521, by norm_num, by decide, ?_⟩
  rw [A033677_511]
  decide
private theorem A033677_512 : OMA.S_oeis_a090680.A033677 512 = 32 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 512 ∧ 512 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 32 ∈ s)
  · have hne : s.Nonempty := ⟨32, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 512 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 512 → (t ∣ 512 ∧ 512 ≤ t * t) → 32 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_512 :
    ∃ p : ℕ, p.Prime ∧ 512 < p ∧ p < 512 + OMA.S_oeis_a090680.A033677 512 := by
  refine ⟨521, by norm_num, by decide, ?_⟩
  rw [A033677_512]
  decide
private theorem A033677_513 : OMA.S_oeis_a090680.A033677 513 = 27 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 513 ∧ 513 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 27 ∈ s)
  · have hne : s.Nonempty := ⟨27, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 513 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 513 → (t ∣ 513 ∧ 513 ≤ t * t) → 27 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_513 :
    ∃ p : ℕ, p.Prime ∧ 513 < p ∧ p < 513 + OMA.S_oeis_a090680.A033677 513 := by
  refine ⟨521, by norm_num, by decide, ?_⟩
  rw [A033677_513]
  decide
private theorem A033677_514 : OMA.S_oeis_a090680.A033677 514 = 257 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 514 ∧ 514 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 257 ∈ s)
  · have hne : s.Nonempty := ⟨257, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 514 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 514 → (t ∣ 514 ∧ 514 ≤ t * t) → 257 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_514 :
    ∃ p : ℕ, p.Prime ∧ 514 < p ∧ p < 514 + OMA.S_oeis_a090680.A033677 514 := by
  refine ⟨521, by norm_num, by decide, ?_⟩
  rw [A033677_514]
  decide
private theorem A033677_515 : OMA.S_oeis_a090680.A033677 515 = 103 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 515 ∧ 515 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 103 ∈ s)
  · have hne : s.Nonempty := ⟨103, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 515 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 515 → (t ∣ 515 ∧ 515 ≤ t * t) → 103 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_515 :
    ∃ p : ℕ, p.Prime ∧ 515 < p ∧ p < 515 + OMA.S_oeis_a090680.A033677 515 := by
  refine ⟨521, by norm_num, by decide, ?_⟩
  rw [A033677_515]
  decide
private theorem A033677_516 : OMA.S_oeis_a090680.A033677 516 = 43 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 516 ∧ 516 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 43 ∈ s)
  · have hne : s.Nonempty := ⟨43, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 516 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 516 → (t ∣ 516 ∧ 516 ≤ t * t) → 43 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_516 :
    ∃ p : ℕ, p.Prime ∧ 516 < p ∧ p < 516 + OMA.S_oeis_a090680.A033677 516 := by
  refine ⟨521, by norm_num, by decide, ?_⟩
  rw [A033677_516]
  decide
private theorem A033677_517 : OMA.S_oeis_a090680.A033677 517 = 47 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 517 ∧ 517 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 47 ∈ s)
  · have hne : s.Nonempty := ⟨47, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 517 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 517 → (t ∣ 517 ∧ 517 ≤ t * t) → 47 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_517 :
    ∃ p : ℕ, p.Prime ∧ 517 < p ∧ p < 517 + OMA.S_oeis_a090680.A033677 517 := by
  refine ⟨521, by norm_num, by decide, ?_⟩
  rw [A033677_517]
  decide
private theorem A033677_518 : OMA.S_oeis_a090680.A033677 518 = 37 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 518 ∧ 518 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 37 ∈ s)
  · have hne : s.Nonempty := ⟨37, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 518 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 518 → (t ∣ 518 ∧ 518 ≤ t * t) → 37 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_518 :
    ∃ p : ℕ, p.Prime ∧ 518 < p ∧ p < 518 + OMA.S_oeis_a090680.A033677 518 := by
  refine ⟨521, by norm_num, by decide, ?_⟩
  rw [A033677_518]
  decide
private theorem A033677_519 : OMA.S_oeis_a090680.A033677 519 = 173 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 519 ∧ 519 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 173 ∈ s)
  · have hne : s.Nonempty := ⟨173, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 519 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 519 → (t ∣ 519 ∧ 519 ≤ t * t) → 173 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_519 :
    ∃ p : ℕ, p.Prime ∧ 519 < p ∧ p < 519 + OMA.S_oeis_a090680.A033677 519 := by
  refine ⟨521, by norm_num, by decide, ?_⟩
  rw [A033677_519]
  decide
private theorem A033677_520 : OMA.S_oeis_a090680.A033677 520 = 26 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 520 ∧ 520 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 26 ∈ s)
  · have hne : s.Nonempty := ⟨26, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 520 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 520 → (t ∣ 520 ∧ 520 ≤ t * t) → 26 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_520 :
    ∃ p : ℕ, p.Prime ∧ 520 < p ∧ p < 520 + OMA.S_oeis_a090680.A033677 520 := by
  refine ⟨521, by norm_num, by decide, ?_⟩
  rw [A033677_520]
  decide
private theorem A033677_521 : OMA.S_oeis_a090680.A033677 521 = 521 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 521 ∧ 521 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 521 ∈ s)
  · have hne : s.Nonempty := ⟨521, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 521 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 521 → (t ∣ 521 ∧ 521 ≤ t * t) → 521 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_521 :
    ∃ p : ℕ, p.Prime ∧ 521 < p ∧ p < 521 + OMA.S_oeis_a090680.A033677 521 := by
  refine ⟨523, by norm_num, by decide, ?_⟩
  rw [A033677_521]
  decide
private theorem A033677_522 : OMA.S_oeis_a090680.A033677 522 = 29 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 522 ∧ 522 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 29 ∈ s)
  · have hne : s.Nonempty := ⟨29, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 522 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 522 → (t ∣ 522 ∧ 522 ≤ t * t) → 29 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_522 :
    ∃ p : ℕ, p.Prime ∧ 522 < p ∧ p < 522 + OMA.S_oeis_a090680.A033677 522 := by
  refine ⟨523, by norm_num, by decide, ?_⟩
  rw [A033677_522]
  decide
private theorem A033677_523 : OMA.S_oeis_a090680.A033677 523 = 523 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 523 ∧ 523 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 523 ∈ s)
  · have hne : s.Nonempty := ⟨523, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 523 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 523 → (t ∣ 523 ∧ 523 ≤ t * t) → 523 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_523 :
    ∃ p : ℕ, p.Prime ∧ 523 < p ∧ p < 523 + OMA.S_oeis_a090680.A033677 523 := by
  refine ⟨541, by norm_num, by decide, ?_⟩
  rw [A033677_523]
  decide
private theorem A033677_524 : OMA.S_oeis_a090680.A033677 524 = 131 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 524 ∧ 524 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 131 ∈ s)
  · have hne : s.Nonempty := ⟨131, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 524 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 524 → (t ∣ 524 ∧ 524 ≤ t * t) → 131 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_524 :
    ∃ p : ℕ, p.Prime ∧ 524 < p ∧ p < 524 + OMA.S_oeis_a090680.A033677 524 := by
  refine ⟨541, by norm_num, by decide, ?_⟩
  rw [A033677_524]
  decide
private theorem A033677_525 : OMA.S_oeis_a090680.A033677 525 = 25 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 525 ∧ 525 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 25 ∈ s)
  · have hne : s.Nonempty := ⟨25, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 525 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 525 → (t ∣ 525 ∧ 525 ≤ t * t) → 25 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_525 :
    ∃ p : ℕ, p.Prime ∧ 525 < p ∧ p < 525 + OMA.S_oeis_a090680.A033677 525 := by
  refine ⟨541, by norm_num, by decide, ?_⟩
  rw [A033677_525]
  decide
private theorem A033677_526 : OMA.S_oeis_a090680.A033677 526 = 263 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 526 ∧ 526 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 263 ∈ s)
  · have hne : s.Nonempty := ⟨263, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 526 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 526 → (t ∣ 526 ∧ 526 ≤ t * t) → 263 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_526 :
    ∃ p : ℕ, p.Prime ∧ 526 < p ∧ p < 526 + OMA.S_oeis_a090680.A033677 526 := by
  refine ⟨541, by norm_num, by decide, ?_⟩
  rw [A033677_526]
  decide
private theorem A033677_527 : OMA.S_oeis_a090680.A033677 527 = 31 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 527 ∧ 527 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 31 ∈ s)
  · have hne : s.Nonempty := ⟨31, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 527 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 527 → (t ∣ 527 ∧ 527 ≤ t * t) → 31 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_527 :
    ∃ p : ℕ, p.Prime ∧ 527 < p ∧ p < 527 + OMA.S_oeis_a090680.A033677 527 := by
  refine ⟨541, by norm_num, by decide, ?_⟩
  rw [A033677_527]
  decide
private theorem A033677_528 : OMA.S_oeis_a090680.A033677 528 = 24 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 528 ∧ 528 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 24 ∈ s)
  · have hne : s.Nonempty := ⟨24, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 528 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 528 → (t ∣ 528 ∧ 528 ≤ t * t) → 24 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_528 :
    ∃ p : ℕ, p.Prime ∧ 528 < p ∧ p < 528 + OMA.S_oeis_a090680.A033677 528 := by
  refine ⟨541, by norm_num, by decide, ?_⟩
  rw [A033677_528]
  decide
private theorem A033677_529 : OMA.S_oeis_a090680.A033677 529 = 23 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 529 ∧ 529 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 23 ∈ s)
  · have hne : s.Nonempty := ⟨23, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 529 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 529 → (t ∣ 529 ∧ 529 ≤ t * t) → 23 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_529 :
    ∃ p : ℕ, p.Prime ∧ 529 < p ∧ p < 529 + OMA.S_oeis_a090680.A033677 529 := by
  refine ⟨541, by norm_num, by decide, ?_⟩
  rw [A033677_529]
  decide
private theorem A033677_530 : OMA.S_oeis_a090680.A033677 530 = 53 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 530 ∧ 530 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 53 ∈ s)
  · have hne : s.Nonempty := ⟨53, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 530 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 530 → (t ∣ 530 ∧ 530 ≤ t * t) → 53 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_530 :
    ∃ p : ℕ, p.Prime ∧ 530 < p ∧ p < 530 + OMA.S_oeis_a090680.A033677 530 := by
  refine ⟨541, by norm_num, by decide, ?_⟩
  rw [A033677_530]
  decide
private theorem A033677_531 : OMA.S_oeis_a090680.A033677 531 = 59 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 531 ∧ 531 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 59 ∈ s)
  · have hne : s.Nonempty := ⟨59, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 531 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 531 → (t ∣ 531 ∧ 531 ≤ t * t) → 59 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_531 :
    ∃ p : ℕ, p.Prime ∧ 531 < p ∧ p < 531 + OMA.S_oeis_a090680.A033677 531 := by
  refine ⟨541, by norm_num, by decide, ?_⟩
  rw [A033677_531]
  decide
private theorem A033677_532 : OMA.S_oeis_a090680.A033677 532 = 28 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 532 ∧ 532 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 28 ∈ s)
  · have hne : s.Nonempty := ⟨28, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 532 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 532 → (t ∣ 532 ∧ 532 ≤ t * t) → 28 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_532 :
    ∃ p : ℕ, p.Prime ∧ 532 < p ∧ p < 532 + OMA.S_oeis_a090680.A033677 532 := by
  refine ⟨541, by norm_num, by decide, ?_⟩
  rw [A033677_532]
  decide
private theorem A033677_533 : OMA.S_oeis_a090680.A033677 533 = 41 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 533 ∧ 533 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 41 ∈ s)
  · have hne : s.Nonempty := ⟨41, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 533 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 533 → (t ∣ 533 ∧ 533 ≤ t * t) → 41 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_533 :
    ∃ p : ℕ, p.Prime ∧ 533 < p ∧ p < 533 + OMA.S_oeis_a090680.A033677 533 := by
  refine ⟨541, by norm_num, by decide, ?_⟩
  rw [A033677_533]
  decide
private theorem A033677_534 : OMA.S_oeis_a090680.A033677 534 = 89 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 534 ∧ 534 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 89 ∈ s)
  · have hne : s.Nonempty := ⟨89, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 534 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 534 → (t ∣ 534 ∧ 534 ≤ t * t) → 89 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_534 :
    ∃ p : ℕ, p.Prime ∧ 534 < p ∧ p < 534 + OMA.S_oeis_a090680.A033677 534 := by
  refine ⟨541, by norm_num, by decide, ?_⟩
  rw [A033677_534]
  decide
private theorem A033677_535 : OMA.S_oeis_a090680.A033677 535 = 107 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 535 ∧ 535 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 107 ∈ s)
  · have hne : s.Nonempty := ⟨107, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 535 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 535 → (t ∣ 535 ∧ 535 ≤ t * t) → 107 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_535 :
    ∃ p : ℕ, p.Prime ∧ 535 < p ∧ p < 535 + OMA.S_oeis_a090680.A033677 535 := by
  refine ⟨541, by norm_num, by decide, ?_⟩
  rw [A033677_535]
  decide
private theorem A033677_536 : OMA.S_oeis_a090680.A033677 536 = 67 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 536 ∧ 536 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 67 ∈ s)
  · have hne : s.Nonempty := ⟨67, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 536 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 536 → (t ∣ 536 ∧ 536 ≤ t * t) → 67 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_536 :
    ∃ p : ℕ, p.Prime ∧ 536 < p ∧ p < 536 + OMA.S_oeis_a090680.A033677 536 := by
  refine ⟨541, by norm_num, by decide, ?_⟩
  rw [A033677_536]
  decide
private theorem A033677_537 : OMA.S_oeis_a090680.A033677 537 = 179 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 537 ∧ 537 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 179 ∈ s)
  · have hne : s.Nonempty := ⟨179, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 537 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 537 → (t ∣ 537 ∧ 537 ≤ t * t) → 179 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_537 :
    ∃ p : ℕ, p.Prime ∧ 537 < p ∧ p < 537 + OMA.S_oeis_a090680.A033677 537 := by
  refine ⟨541, by norm_num, by decide, ?_⟩
  rw [A033677_537]
  decide
private theorem A033677_538 : OMA.S_oeis_a090680.A033677 538 = 269 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 538 ∧ 538 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 269 ∈ s)
  · have hne : s.Nonempty := ⟨269, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 538 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 538 → (t ∣ 538 ∧ 538 ≤ t * t) → 269 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_538 :
    ∃ p : ℕ, p.Prime ∧ 538 < p ∧ p < 538 + OMA.S_oeis_a090680.A033677 538 := by
  refine ⟨541, by norm_num, by decide, ?_⟩
  rw [A033677_538]
  decide
private theorem A033677_539 : OMA.S_oeis_a090680.A033677 539 = 49 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 539 ∧ 539 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 49 ∈ s)
  · have hne : s.Nonempty := ⟨49, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 539 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 539 → (t ∣ 539 ∧ 539 ≤ t * t) → 49 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_539 :
    ∃ p : ℕ, p.Prime ∧ 539 < p ∧ p < 539 + OMA.S_oeis_a090680.A033677 539 := by
  refine ⟨541, by norm_num, by decide, ?_⟩
  rw [A033677_539]
  decide
private theorem A033677_540 : OMA.S_oeis_a090680.A033677 540 = 27 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 540 ∧ 540 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 27 ∈ s)
  · have hne : s.Nonempty := ⟨27, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 540 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 540 → (t ∣ 540 ∧ 540 ≤ t * t) → 27 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_540 :
    ∃ p : ℕ, p.Prime ∧ 540 < p ∧ p < 540 + OMA.S_oeis_a090680.A033677 540 := by
  refine ⟨541, by norm_num, by decide, ?_⟩
  rw [A033677_540]
  decide
private theorem A033677_541 : OMA.S_oeis_a090680.A033677 541 = 541 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 541 ∧ 541 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 541 ∈ s)
  · have hne : s.Nonempty := ⟨541, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 541 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 541 → (t ∣ 541 ∧ 541 ≤ t * t) → 541 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_541 :
    ∃ p : ℕ, p.Prime ∧ 541 < p ∧ p < 541 + OMA.S_oeis_a090680.A033677 541 := by
  refine ⟨547, by norm_num, by decide, ?_⟩
  rw [A033677_541]
  decide
private theorem A033677_542 : OMA.S_oeis_a090680.A033677 542 = 271 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 542 ∧ 542 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 271 ∈ s)
  · have hne : s.Nonempty := ⟨271, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 542 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 542 → (t ∣ 542 ∧ 542 ≤ t * t) → 271 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_542 :
    ∃ p : ℕ, p.Prime ∧ 542 < p ∧ p < 542 + OMA.S_oeis_a090680.A033677 542 := by
  refine ⟨547, by norm_num, by decide, ?_⟩
  rw [A033677_542]
  decide
private theorem A033677_543 : OMA.S_oeis_a090680.A033677 543 = 181 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 543 ∧ 543 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 181 ∈ s)
  · have hne : s.Nonempty := ⟨181, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 543 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 543 → (t ∣ 543 ∧ 543 ≤ t * t) → 181 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_543 :
    ∃ p : ℕ, p.Prime ∧ 543 < p ∧ p < 543 + OMA.S_oeis_a090680.A033677 543 := by
  refine ⟨547, by norm_num, by decide, ?_⟩
  rw [A033677_543]
  decide
private theorem A033677_544 : OMA.S_oeis_a090680.A033677 544 = 32 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 544 ∧ 544 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 32 ∈ s)
  · have hne : s.Nonempty := ⟨32, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 544 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 544 → (t ∣ 544 ∧ 544 ≤ t * t) → 32 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_544 :
    ∃ p : ℕ, p.Prime ∧ 544 < p ∧ p < 544 + OMA.S_oeis_a090680.A033677 544 := by
  refine ⟨547, by norm_num, by decide, ?_⟩
  rw [A033677_544]
  decide
private theorem A033677_545 : OMA.S_oeis_a090680.A033677 545 = 109 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 545 ∧ 545 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 109 ∈ s)
  · have hne : s.Nonempty := ⟨109, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 545 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 545 → (t ∣ 545 ∧ 545 ≤ t * t) → 109 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_545 :
    ∃ p : ℕ, p.Prime ∧ 545 < p ∧ p < 545 + OMA.S_oeis_a090680.A033677 545 := by
  refine ⟨547, by norm_num, by decide, ?_⟩
  rw [A033677_545]
  decide
private theorem A033677_546 : OMA.S_oeis_a090680.A033677 546 = 26 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 546 ∧ 546 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 26 ∈ s)
  · have hne : s.Nonempty := ⟨26, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 546 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 546 → (t ∣ 546 ∧ 546 ≤ t * t) → 26 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_546 :
    ∃ p : ℕ, p.Prime ∧ 546 < p ∧ p < 546 + OMA.S_oeis_a090680.A033677 546 := by
  refine ⟨547, by norm_num, by decide, ?_⟩
  rw [A033677_546]
  decide
private theorem A033677_547 : OMA.S_oeis_a090680.A033677 547 = 547 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 547 ∧ 547 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 547 ∈ s)
  · have hne : s.Nonempty := ⟨547, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 547 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 547 → (t ∣ 547 ∧ 547 ≤ t * t) → 547 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_547 :
    ∃ p : ℕ, p.Prime ∧ 547 < p ∧ p < 547 + OMA.S_oeis_a090680.A033677 547 := by
  refine ⟨557, by norm_num, by decide, ?_⟩
  rw [A033677_547]
  decide
private theorem A033677_548 : OMA.S_oeis_a090680.A033677 548 = 137 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 548 ∧ 548 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 137 ∈ s)
  · have hne : s.Nonempty := ⟨137, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 548 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 548 → (t ∣ 548 ∧ 548 ≤ t * t) → 137 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_548 :
    ∃ p : ℕ, p.Prime ∧ 548 < p ∧ p < 548 + OMA.S_oeis_a090680.A033677 548 := by
  refine ⟨557, by norm_num, by decide, ?_⟩
  rw [A033677_548]
  decide
private theorem A033677_549 : OMA.S_oeis_a090680.A033677 549 = 61 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 549 ∧ 549 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 61 ∈ s)
  · have hne : s.Nonempty := ⟨61, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 549 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 549 → (t ∣ 549 ∧ 549 ≤ t * t) → 61 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_549 :
    ∃ p : ℕ, p.Prime ∧ 549 < p ∧ p < 549 + OMA.S_oeis_a090680.A033677 549 := by
  refine ⟨557, by norm_num, by decide, ?_⟩
  rw [A033677_549]
  decide
private theorem A033677_550 : OMA.S_oeis_a090680.A033677 550 = 25 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 550 ∧ 550 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 25 ∈ s)
  · have hne : s.Nonempty := ⟨25, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 550 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 550 → (t ∣ 550 ∧ 550 ≤ t * t) → 25 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_550 :
    ∃ p : ℕ, p.Prime ∧ 550 < p ∧ p < 550 + OMA.S_oeis_a090680.A033677 550 := by
  refine ⟨557, by norm_num, by decide, ?_⟩
  rw [A033677_550]
  decide

private theorem block_401_425 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 425) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n := by
  interval_cases n
  · exact exists_401
  · exact exists_402
  · exact exists_403
  · exact exists_404
  · exact exists_405
  · exact exists_406
  · exact exists_407
  · exact exists_408
  · exact exists_409
  · exact exists_410
  · exact exists_411
  · exact exists_412
  · exact exists_413
  · exact exists_414
  · exact exists_415
  · exact exists_416
  · exact exists_417
  · exact exists_418
  · exact exists_419
  · exact exists_420
  · exact exists_421
  · exact exists_422
  · exact exists_423
  · exact exists_424
  · exact exists_425
private theorem block_426_450 (n : ℕ) (hlo : 426 ≤ n) (hhi : n ≤ 450) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n := by
  interval_cases n
  · exact exists_426
  · exact exists_427
  · exact exists_428
  · exact exists_429
  · exact exists_430
  · exact exists_431
  · exact exists_432
  · exact exists_433
  · exact exists_434
  · exact exists_435
  · exact exists_436
  · exact exists_437
  · exact exists_438
  · exact exists_439
  · exact exists_440
  · exact exists_441
  · exact exists_442
  · exact exists_443
  · exact exists_444
  · exact exists_445
  · exact exists_446
  · exact exists_447
  · exact exists_448
  · exact exists_449
  · exact exists_450
private theorem block_451_475 (n : ℕ) (hlo : 451 ≤ n) (hhi : n ≤ 475) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n := by
  interval_cases n
  · exact exists_451
  · exact exists_452
  · exact exists_453
  · exact exists_454
  · exact exists_455
  · exact exists_456
  · exact exists_457
  · exact exists_458
  · exact exists_459
  · exact exists_460
  · exact exists_461
  · exact exists_462
  · exact exists_463
  · exact exists_464
  · exact exists_465
  · exact exists_466
  · exact exists_467
  · exact exists_468
  · exact exists_469
  · exact exists_470
  · exact exists_471
  · exact exists_472
  · exact exists_473
  · exact exists_474
  · exact exists_475
private theorem block_476_500 (n : ℕ) (hlo : 476 ≤ n) (hhi : n ≤ 500) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n := by
  interval_cases n
  · exact exists_476
  · exact exists_477
  · exact exists_478
  · exact exists_479
  · exact exists_480
  · exact exists_481
  · exact exists_482
  · exact exists_483
  · exact exists_484
  · exact exists_485
  · exact exists_486
  · exact exists_487
  · exact exists_488
  · exact exists_489
  · exact exists_490
  · exact exists_491
  · exact exists_492
  · exact exists_493
  · exact exists_494
  · exact exists_495
  · exact exists_496
  · exact exists_497
  · exact exists_498
  · exact exists_499
  · exact exists_500
private theorem block_501_525 (n : ℕ) (hlo : 501 ≤ n) (hhi : n ≤ 525) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n := by
  interval_cases n
  · exact exists_501
  · exact exists_502
  · exact exists_503
  · exact exists_504
  · exact exists_505
  · exact exists_506
  · exact exists_507
  · exact exists_508
  · exact exists_509
  · exact exists_510
  · exact exists_511
  · exact exists_512
  · exact exists_513
  · exact exists_514
  · exact exists_515
  · exact exists_516
  · exact exists_517
  · exact exists_518
  · exact exists_519
  · exact exists_520
  · exact exists_521
  · exact exists_522
  · exact exists_523
  · exact exists_524
  · exact exists_525
private theorem block_526_550 (n : ℕ) (hlo : 526 ≤ n) (hhi : n ≤ 550) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n := by
  interval_cases n
  · exact exists_526
  · exact exists_527
  · exact exists_528
  · exact exists_529
  · exact exists_530
  · exact exists_531
  · exact exists_532
  · exact exists_533
  · exact exists_534
  · exact exists_535
  · exact exists_536
  · exact exists_537
  · exact exists_538
  · exact exists_539
  · exact exists_540
  · exact exists_541
  · exact exists_542
  · exact exists_543
  · exact exists_544
  · exact exists_545
  · exact exists_546
  · exact exists_547
  · exact exists_548
  · exact exists_549
  · exact exists_550

private theorem of_range (n : ℕ) (hlo : 401 ≤ n) (hN : n ≤ 550) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n := by
  rcases Nat.lt_or_ge n 426 with h426 | h426
  · exact block_401_425 n hlo (Nat.lt_succ_iff.mp h426)
  rcases Nat.lt_or_ge n 451 with h451 | h451
  · exact block_426_450 n h426 (Nat.lt_succ_iff.mp h451)
  rcases Nat.lt_or_ge n 476 with h476 | h476
  · exact block_451_475 n h451 (Nat.lt_succ_iff.mp h476)
  rcases Nat.lt_or_ge n 501 with h501 | h501
  · exact block_476_500 n h476 (Nat.lt_succ_iff.mp h501)
  rcases Nat.lt_or_ge n 526 with h526 | h526
  · exact block_501_525 n h501 (Nat.lt_succ_iff.mp h526)
  exact block_526_550 n h526 hN

def H1 : Prop := ∀ n : ℕ, 400 < n → n ≤ 550 → ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n

def H2 : Prop := ∀ n : ℕ, 550 < n → ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 401 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a090680_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 550
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a090680_R1_H2_R1_H2_R1_H2_R1
