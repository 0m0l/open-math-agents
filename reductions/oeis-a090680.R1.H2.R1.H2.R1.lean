import OMAReductions.R_oeis_a090680_R1_H2_R1
import Mathlib

/-
  Every n with 250 < n ≤ 400 has a prime p with n < p < n + A033677(n).
  The leftover is the same claim for every n > 400.
-/

namespace OMA.R_oeis_a090680_R1_H2_R1_H2_R1

open OMA.S_oeis_a090680
private theorem A033677_251 : OMA.S_oeis_a090680.A033677 251 = 251 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 251 ∧ 251 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 251 ∈ s)
  · have hne : s.Nonempty := ⟨251, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 251 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 251 → (t ∣ 251 ∧ 251 ≤ t * t) → 251 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_251 :
    ∃ p : ℕ, p.Prime ∧ 251 < p ∧ p < 251 + OMA.S_oeis_a090680.A033677 251 := by
  refine ⟨257, by norm_num, by decide, ?_⟩
  rw [A033677_251]
  decide
private theorem A033677_252 : OMA.S_oeis_a090680.A033677 252 = 18 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 252 ∧ 252 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 18 ∈ s)
  · have hne : s.Nonempty := ⟨18, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 252 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 252 → (t ∣ 252 ∧ 252 ≤ t * t) → 18 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_252 :
    ∃ p : ℕ, p.Prime ∧ 252 < p ∧ p < 252 + OMA.S_oeis_a090680.A033677 252 := by
  refine ⟨257, by norm_num, by decide, ?_⟩
  rw [A033677_252]
  decide
private theorem A033677_253 : OMA.S_oeis_a090680.A033677 253 = 23 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 253 ∧ 253 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 23 ∈ s)
  · have hne : s.Nonempty := ⟨23, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 253 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 253 → (t ∣ 253 ∧ 253 ≤ t * t) → 23 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_253 :
    ∃ p : ℕ, p.Prime ∧ 253 < p ∧ p < 253 + OMA.S_oeis_a090680.A033677 253 := by
  refine ⟨257, by norm_num, by decide, ?_⟩
  rw [A033677_253]
  decide
private theorem A033677_254 : OMA.S_oeis_a090680.A033677 254 = 127 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 254 ∧ 254 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 127 ∈ s)
  · have hne : s.Nonempty := ⟨127, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 254 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 254 → (t ∣ 254 ∧ 254 ≤ t * t) → 127 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_254 :
    ∃ p : ℕ, p.Prime ∧ 254 < p ∧ p < 254 + OMA.S_oeis_a090680.A033677 254 := by
  refine ⟨257, by norm_num, by decide, ?_⟩
  rw [A033677_254]
  decide
private theorem A033677_255 : OMA.S_oeis_a090680.A033677 255 = 17 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 255 ∧ 255 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 17 ∈ s)
  · have hne : s.Nonempty := ⟨17, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 255 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 255 → (t ∣ 255 ∧ 255 ≤ t * t) → 17 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_255 :
    ∃ p : ℕ, p.Prime ∧ 255 < p ∧ p < 255 + OMA.S_oeis_a090680.A033677 255 := by
  refine ⟨257, by norm_num, by decide, ?_⟩
  rw [A033677_255]
  decide
private theorem A033677_256 : OMA.S_oeis_a090680.A033677 256 = 16 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 256 ∧ 256 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 16 ∈ s)
  · have hne : s.Nonempty := ⟨16, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 256 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 256 → (t ∣ 256 ∧ 256 ≤ t * t) → 16 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_256 :
    ∃ p : ℕ, p.Prime ∧ 256 < p ∧ p < 256 + OMA.S_oeis_a090680.A033677 256 := by
  refine ⟨257, by norm_num, by decide, ?_⟩
  rw [A033677_256]
  decide
private theorem A033677_257 : OMA.S_oeis_a090680.A033677 257 = 257 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 257 ∧ 257 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 257 ∈ s)
  · have hne : s.Nonempty := ⟨257, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 257 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 257 → (t ∣ 257 ∧ 257 ≤ t * t) → 257 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_257 :
    ∃ p : ℕ, p.Prime ∧ 257 < p ∧ p < 257 + OMA.S_oeis_a090680.A033677 257 := by
  refine ⟨263, by norm_num, by decide, ?_⟩
  rw [A033677_257]
  decide
private theorem A033677_258 : OMA.S_oeis_a090680.A033677 258 = 43 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 258 ∧ 258 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 43 ∈ s)
  · have hne : s.Nonempty := ⟨43, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 258 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 258 → (t ∣ 258 ∧ 258 ≤ t * t) → 43 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_258 :
    ∃ p : ℕ, p.Prime ∧ 258 < p ∧ p < 258 + OMA.S_oeis_a090680.A033677 258 := by
  refine ⟨263, by norm_num, by decide, ?_⟩
  rw [A033677_258]
  decide
private theorem A033677_259 : OMA.S_oeis_a090680.A033677 259 = 37 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 259 ∧ 259 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 37 ∈ s)
  · have hne : s.Nonempty := ⟨37, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 259 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 259 → (t ∣ 259 ∧ 259 ≤ t * t) → 37 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_259 :
    ∃ p : ℕ, p.Prime ∧ 259 < p ∧ p < 259 + OMA.S_oeis_a090680.A033677 259 := by
  refine ⟨263, by norm_num, by decide, ?_⟩
  rw [A033677_259]
  decide
private theorem A033677_260 : OMA.S_oeis_a090680.A033677 260 = 20 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 260 ∧ 260 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 20 ∈ s)
  · have hne : s.Nonempty := ⟨20, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 260 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 260 → (t ∣ 260 ∧ 260 ≤ t * t) → 20 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_260 :
    ∃ p : ℕ, p.Prime ∧ 260 < p ∧ p < 260 + OMA.S_oeis_a090680.A033677 260 := by
  refine ⟨263, by norm_num, by decide, ?_⟩
  rw [A033677_260]
  decide
private theorem A033677_261 : OMA.S_oeis_a090680.A033677 261 = 29 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 261 ∧ 261 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 29 ∈ s)
  · have hne : s.Nonempty := ⟨29, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 261 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 261 → (t ∣ 261 ∧ 261 ≤ t * t) → 29 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_261 :
    ∃ p : ℕ, p.Prime ∧ 261 < p ∧ p < 261 + OMA.S_oeis_a090680.A033677 261 := by
  refine ⟨263, by norm_num, by decide, ?_⟩
  rw [A033677_261]
  decide
private theorem A033677_262 : OMA.S_oeis_a090680.A033677 262 = 131 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 262 ∧ 262 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 131 ∈ s)
  · have hne : s.Nonempty := ⟨131, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 262 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 262 → (t ∣ 262 ∧ 262 ≤ t * t) → 131 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_262 :
    ∃ p : ℕ, p.Prime ∧ 262 < p ∧ p < 262 + OMA.S_oeis_a090680.A033677 262 := by
  refine ⟨263, by norm_num, by decide, ?_⟩
  rw [A033677_262]
  decide
private theorem A033677_263 : OMA.S_oeis_a090680.A033677 263 = 263 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 263 ∧ 263 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 263 ∈ s)
  · have hne : s.Nonempty := ⟨263, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 263 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 263 → (t ∣ 263 ∧ 263 ≤ t * t) → 263 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_263 :
    ∃ p : ℕ, p.Prime ∧ 263 < p ∧ p < 263 + OMA.S_oeis_a090680.A033677 263 := by
  refine ⟨269, by norm_num, by decide, ?_⟩
  rw [A033677_263]
  decide
private theorem A033677_264 : OMA.S_oeis_a090680.A033677 264 = 22 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 264 ∧ 264 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 22 ∈ s)
  · have hne : s.Nonempty := ⟨22, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 264 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 264 → (t ∣ 264 ∧ 264 ≤ t * t) → 22 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_264 :
    ∃ p : ℕ, p.Prime ∧ 264 < p ∧ p < 264 + OMA.S_oeis_a090680.A033677 264 := by
  refine ⟨269, by norm_num, by decide, ?_⟩
  rw [A033677_264]
  decide
private theorem A033677_265 : OMA.S_oeis_a090680.A033677 265 = 53 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 265 ∧ 265 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 53 ∈ s)
  · have hne : s.Nonempty := ⟨53, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 265 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 265 → (t ∣ 265 ∧ 265 ≤ t * t) → 53 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_265 :
    ∃ p : ℕ, p.Prime ∧ 265 < p ∧ p < 265 + OMA.S_oeis_a090680.A033677 265 := by
  refine ⟨269, by norm_num, by decide, ?_⟩
  rw [A033677_265]
  decide
private theorem A033677_266 : OMA.S_oeis_a090680.A033677 266 = 19 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 266 ∧ 266 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 19 ∈ s)
  · have hne : s.Nonempty := ⟨19, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 266 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 266 → (t ∣ 266 ∧ 266 ≤ t * t) → 19 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_266 :
    ∃ p : ℕ, p.Prime ∧ 266 < p ∧ p < 266 + OMA.S_oeis_a090680.A033677 266 := by
  refine ⟨269, by norm_num, by decide, ?_⟩
  rw [A033677_266]
  decide
private theorem A033677_267 : OMA.S_oeis_a090680.A033677 267 = 89 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 267 ∧ 267 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 89 ∈ s)
  · have hne : s.Nonempty := ⟨89, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 267 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 267 → (t ∣ 267 ∧ 267 ≤ t * t) → 89 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_267 :
    ∃ p : ℕ, p.Prime ∧ 267 < p ∧ p < 267 + OMA.S_oeis_a090680.A033677 267 := by
  refine ⟨269, by norm_num, by decide, ?_⟩
  rw [A033677_267]
  decide
private theorem A033677_268 : OMA.S_oeis_a090680.A033677 268 = 67 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 268 ∧ 268 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 67 ∈ s)
  · have hne : s.Nonempty := ⟨67, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 268 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 268 → (t ∣ 268 ∧ 268 ≤ t * t) → 67 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_268 :
    ∃ p : ℕ, p.Prime ∧ 268 < p ∧ p < 268 + OMA.S_oeis_a090680.A033677 268 := by
  refine ⟨269, by norm_num, by decide, ?_⟩
  rw [A033677_268]
  decide
private theorem A033677_269 : OMA.S_oeis_a090680.A033677 269 = 269 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 269 ∧ 269 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 269 ∈ s)
  · have hne : s.Nonempty := ⟨269, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 269 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 269 → (t ∣ 269 ∧ 269 ≤ t * t) → 269 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_269 :
    ∃ p : ℕ, p.Prime ∧ 269 < p ∧ p < 269 + OMA.S_oeis_a090680.A033677 269 := by
  refine ⟨271, by norm_num, by decide, ?_⟩
  rw [A033677_269]
  decide
private theorem A033677_270 : OMA.S_oeis_a090680.A033677 270 = 18 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 270 ∧ 270 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 18 ∈ s)
  · have hne : s.Nonempty := ⟨18, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 270 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 270 → (t ∣ 270 ∧ 270 ≤ t * t) → 18 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_270 :
    ∃ p : ℕ, p.Prime ∧ 270 < p ∧ p < 270 + OMA.S_oeis_a090680.A033677 270 := by
  refine ⟨271, by norm_num, by decide, ?_⟩
  rw [A033677_270]
  decide
private theorem A033677_271 : OMA.S_oeis_a090680.A033677 271 = 271 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 271 ∧ 271 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 271 ∈ s)
  · have hne : s.Nonempty := ⟨271, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 271 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 271 → (t ∣ 271 ∧ 271 ≤ t * t) → 271 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_271 :
    ∃ p : ℕ, p.Prime ∧ 271 < p ∧ p < 271 + OMA.S_oeis_a090680.A033677 271 := by
  refine ⟨277, by norm_num, by decide, ?_⟩
  rw [A033677_271]
  decide
private theorem A033677_272 : OMA.S_oeis_a090680.A033677 272 = 17 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 272 ∧ 272 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 17 ∈ s)
  · have hne : s.Nonempty := ⟨17, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 272 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 272 → (t ∣ 272 ∧ 272 ≤ t * t) → 17 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_272 :
    ∃ p : ℕ, p.Prime ∧ 272 < p ∧ p < 272 + OMA.S_oeis_a090680.A033677 272 := by
  refine ⟨277, by norm_num, by decide, ?_⟩
  rw [A033677_272]
  decide
private theorem A033677_273 : OMA.S_oeis_a090680.A033677 273 = 21 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 273 ∧ 273 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 21 ∈ s)
  · have hne : s.Nonempty := ⟨21, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 273 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 273 → (t ∣ 273 ∧ 273 ≤ t * t) → 21 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_273 :
    ∃ p : ℕ, p.Prime ∧ 273 < p ∧ p < 273 + OMA.S_oeis_a090680.A033677 273 := by
  refine ⟨277, by norm_num, by decide, ?_⟩
  rw [A033677_273]
  decide
private theorem A033677_274 : OMA.S_oeis_a090680.A033677 274 = 137 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 274 ∧ 274 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 137 ∈ s)
  · have hne : s.Nonempty := ⟨137, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 274 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 274 → (t ∣ 274 ∧ 274 ≤ t * t) → 137 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_274 :
    ∃ p : ℕ, p.Prime ∧ 274 < p ∧ p < 274 + OMA.S_oeis_a090680.A033677 274 := by
  refine ⟨277, by norm_num, by decide, ?_⟩
  rw [A033677_274]
  decide
private theorem A033677_275 : OMA.S_oeis_a090680.A033677 275 = 25 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 275 ∧ 275 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 25 ∈ s)
  · have hne : s.Nonempty := ⟨25, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 275 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 275 → (t ∣ 275 ∧ 275 ≤ t * t) → 25 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_275 :
    ∃ p : ℕ, p.Prime ∧ 275 < p ∧ p < 275 + OMA.S_oeis_a090680.A033677 275 := by
  refine ⟨277, by norm_num, by decide, ?_⟩
  rw [A033677_275]
  decide
private theorem A033677_276 : OMA.S_oeis_a090680.A033677 276 = 23 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 276 ∧ 276 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 23 ∈ s)
  · have hne : s.Nonempty := ⟨23, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 276 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 276 → (t ∣ 276 ∧ 276 ≤ t * t) → 23 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_276 :
    ∃ p : ℕ, p.Prime ∧ 276 < p ∧ p < 276 + OMA.S_oeis_a090680.A033677 276 := by
  refine ⟨277, by norm_num, by decide, ?_⟩
  rw [A033677_276]
  decide
private theorem A033677_277 : OMA.S_oeis_a090680.A033677 277 = 277 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 277 ∧ 277 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 277 ∈ s)
  · have hne : s.Nonempty := ⟨277, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 277 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 277 → (t ∣ 277 ∧ 277 ≤ t * t) → 277 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_277 :
    ∃ p : ℕ, p.Prime ∧ 277 < p ∧ p < 277 + OMA.S_oeis_a090680.A033677 277 := by
  refine ⟨281, by norm_num, by decide, ?_⟩
  rw [A033677_277]
  decide
private theorem A033677_278 : OMA.S_oeis_a090680.A033677 278 = 139 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 278 ∧ 278 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 139 ∈ s)
  · have hne : s.Nonempty := ⟨139, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 278 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 278 → (t ∣ 278 ∧ 278 ≤ t * t) → 139 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_278 :
    ∃ p : ℕ, p.Prime ∧ 278 < p ∧ p < 278 + OMA.S_oeis_a090680.A033677 278 := by
  refine ⟨281, by norm_num, by decide, ?_⟩
  rw [A033677_278]
  decide
private theorem A033677_279 : OMA.S_oeis_a090680.A033677 279 = 31 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 279 ∧ 279 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 31 ∈ s)
  · have hne : s.Nonempty := ⟨31, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 279 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 279 → (t ∣ 279 ∧ 279 ≤ t * t) → 31 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_279 :
    ∃ p : ℕ, p.Prime ∧ 279 < p ∧ p < 279 + OMA.S_oeis_a090680.A033677 279 := by
  refine ⟨281, by norm_num, by decide, ?_⟩
  rw [A033677_279]
  decide
private theorem A033677_280 : OMA.S_oeis_a090680.A033677 280 = 20 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 280 ∧ 280 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 20 ∈ s)
  · have hne : s.Nonempty := ⟨20, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 280 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 280 → (t ∣ 280 ∧ 280 ≤ t * t) → 20 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_280 :
    ∃ p : ℕ, p.Prime ∧ 280 < p ∧ p < 280 + OMA.S_oeis_a090680.A033677 280 := by
  refine ⟨281, by norm_num, by decide, ?_⟩
  rw [A033677_280]
  decide
private theorem A033677_281 : OMA.S_oeis_a090680.A033677 281 = 281 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 281 ∧ 281 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 281 ∈ s)
  · have hne : s.Nonempty := ⟨281, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 281 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 281 → (t ∣ 281 ∧ 281 ≤ t * t) → 281 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_281 :
    ∃ p : ℕ, p.Prime ∧ 281 < p ∧ p < 281 + OMA.S_oeis_a090680.A033677 281 := by
  refine ⟨283, by norm_num, by decide, ?_⟩
  rw [A033677_281]
  decide
private theorem A033677_282 : OMA.S_oeis_a090680.A033677 282 = 47 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 282 ∧ 282 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 47 ∈ s)
  · have hne : s.Nonempty := ⟨47, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 282 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 282 → (t ∣ 282 ∧ 282 ≤ t * t) → 47 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_282 :
    ∃ p : ℕ, p.Prime ∧ 282 < p ∧ p < 282 + OMA.S_oeis_a090680.A033677 282 := by
  refine ⟨283, by norm_num, by decide, ?_⟩
  rw [A033677_282]
  decide
private theorem A033677_283 : OMA.S_oeis_a090680.A033677 283 = 283 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 283 ∧ 283 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 283 ∈ s)
  · have hne : s.Nonempty := ⟨283, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 283 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 283 → (t ∣ 283 ∧ 283 ≤ t * t) → 283 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_283 :
    ∃ p : ℕ, p.Prime ∧ 283 < p ∧ p < 283 + OMA.S_oeis_a090680.A033677 283 := by
  refine ⟨293, by norm_num, by decide, ?_⟩
  rw [A033677_283]
  decide
private theorem A033677_284 : OMA.S_oeis_a090680.A033677 284 = 71 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 284 ∧ 284 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 71 ∈ s)
  · have hne : s.Nonempty := ⟨71, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 284 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 284 → (t ∣ 284 ∧ 284 ≤ t * t) → 71 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_284 :
    ∃ p : ℕ, p.Prime ∧ 284 < p ∧ p < 284 + OMA.S_oeis_a090680.A033677 284 := by
  refine ⟨293, by norm_num, by decide, ?_⟩
  rw [A033677_284]
  decide
private theorem A033677_285 : OMA.S_oeis_a090680.A033677 285 = 19 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 285 ∧ 285 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 19 ∈ s)
  · have hne : s.Nonempty := ⟨19, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 285 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 285 → (t ∣ 285 ∧ 285 ≤ t * t) → 19 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_285 :
    ∃ p : ℕ, p.Prime ∧ 285 < p ∧ p < 285 + OMA.S_oeis_a090680.A033677 285 := by
  refine ⟨293, by norm_num, by decide, ?_⟩
  rw [A033677_285]
  decide
private theorem A033677_286 : OMA.S_oeis_a090680.A033677 286 = 22 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 286 ∧ 286 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 22 ∈ s)
  · have hne : s.Nonempty := ⟨22, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 286 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 286 → (t ∣ 286 ∧ 286 ≤ t * t) → 22 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_286 :
    ∃ p : ℕ, p.Prime ∧ 286 < p ∧ p < 286 + OMA.S_oeis_a090680.A033677 286 := by
  refine ⟨293, by norm_num, by decide, ?_⟩
  rw [A033677_286]
  decide
private theorem A033677_287 : OMA.S_oeis_a090680.A033677 287 = 41 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 287 ∧ 287 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 41 ∈ s)
  · have hne : s.Nonempty := ⟨41, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 287 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 287 → (t ∣ 287 ∧ 287 ≤ t * t) → 41 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_287 :
    ∃ p : ℕ, p.Prime ∧ 287 < p ∧ p < 287 + OMA.S_oeis_a090680.A033677 287 := by
  refine ⟨293, by norm_num, by decide, ?_⟩
  rw [A033677_287]
  decide
private theorem A033677_288 : OMA.S_oeis_a090680.A033677 288 = 18 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 288 ∧ 288 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 18 ∈ s)
  · have hne : s.Nonempty := ⟨18, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 288 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 288 → (t ∣ 288 ∧ 288 ≤ t * t) → 18 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_288 :
    ∃ p : ℕ, p.Prime ∧ 288 < p ∧ p < 288 + OMA.S_oeis_a090680.A033677 288 := by
  refine ⟨293, by norm_num, by decide, ?_⟩
  rw [A033677_288]
  decide
private theorem A033677_289 : OMA.S_oeis_a090680.A033677 289 = 17 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 289 ∧ 289 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 17 ∈ s)
  · have hne : s.Nonempty := ⟨17, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 289 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 289 → (t ∣ 289 ∧ 289 ≤ t * t) → 17 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_289 :
    ∃ p : ℕ, p.Prime ∧ 289 < p ∧ p < 289 + OMA.S_oeis_a090680.A033677 289 := by
  refine ⟨293, by norm_num, by decide, ?_⟩
  rw [A033677_289]
  decide
private theorem A033677_290 : OMA.S_oeis_a090680.A033677 290 = 29 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 290 ∧ 290 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 29 ∈ s)
  · have hne : s.Nonempty := ⟨29, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 290 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 290 → (t ∣ 290 ∧ 290 ≤ t * t) → 29 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_290 :
    ∃ p : ℕ, p.Prime ∧ 290 < p ∧ p < 290 + OMA.S_oeis_a090680.A033677 290 := by
  refine ⟨293, by norm_num, by decide, ?_⟩
  rw [A033677_290]
  decide
private theorem A033677_291 : OMA.S_oeis_a090680.A033677 291 = 97 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 291 ∧ 291 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 97 ∈ s)
  · have hne : s.Nonempty := ⟨97, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 291 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 291 → (t ∣ 291 ∧ 291 ≤ t * t) → 97 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_291 :
    ∃ p : ℕ, p.Prime ∧ 291 < p ∧ p < 291 + OMA.S_oeis_a090680.A033677 291 := by
  refine ⟨293, by norm_num, by decide, ?_⟩
  rw [A033677_291]
  decide
private theorem A033677_292 : OMA.S_oeis_a090680.A033677 292 = 73 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 292 ∧ 292 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 73 ∈ s)
  · have hne : s.Nonempty := ⟨73, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 292 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 292 → (t ∣ 292 ∧ 292 ≤ t * t) → 73 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_292 :
    ∃ p : ℕ, p.Prime ∧ 292 < p ∧ p < 292 + OMA.S_oeis_a090680.A033677 292 := by
  refine ⟨293, by norm_num, by decide, ?_⟩
  rw [A033677_292]
  decide
private theorem A033677_293 : OMA.S_oeis_a090680.A033677 293 = 293 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 293 ∧ 293 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 293 ∈ s)
  · have hne : s.Nonempty := ⟨293, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 293 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 293 → (t ∣ 293 ∧ 293 ≤ t * t) → 293 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_293 :
    ∃ p : ℕ, p.Prime ∧ 293 < p ∧ p < 293 + OMA.S_oeis_a090680.A033677 293 := by
  refine ⟨307, by norm_num, by decide, ?_⟩
  rw [A033677_293]
  decide
private theorem A033677_294 : OMA.S_oeis_a090680.A033677 294 = 21 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 294 ∧ 294 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 21 ∈ s)
  · have hne : s.Nonempty := ⟨21, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 294 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 294 → (t ∣ 294 ∧ 294 ≤ t * t) → 21 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_294 :
    ∃ p : ℕ, p.Prime ∧ 294 < p ∧ p < 294 + OMA.S_oeis_a090680.A033677 294 := by
  refine ⟨307, by norm_num, by decide, ?_⟩
  rw [A033677_294]
  decide
private theorem A033677_295 : OMA.S_oeis_a090680.A033677 295 = 59 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 295 ∧ 295 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 59 ∈ s)
  · have hne : s.Nonempty := ⟨59, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 295 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 295 → (t ∣ 295 ∧ 295 ≤ t * t) → 59 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_295 :
    ∃ p : ℕ, p.Prime ∧ 295 < p ∧ p < 295 + OMA.S_oeis_a090680.A033677 295 := by
  refine ⟨307, by norm_num, by decide, ?_⟩
  rw [A033677_295]
  decide
private theorem A033677_296 : OMA.S_oeis_a090680.A033677 296 = 37 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 296 ∧ 296 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 37 ∈ s)
  · have hne : s.Nonempty := ⟨37, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 296 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 296 → (t ∣ 296 ∧ 296 ≤ t * t) → 37 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_296 :
    ∃ p : ℕ, p.Prime ∧ 296 < p ∧ p < 296 + OMA.S_oeis_a090680.A033677 296 := by
  refine ⟨307, by norm_num, by decide, ?_⟩
  rw [A033677_296]
  decide
private theorem A033677_297 : OMA.S_oeis_a090680.A033677 297 = 27 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 297 ∧ 297 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 27 ∈ s)
  · have hne : s.Nonempty := ⟨27, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 297 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 297 → (t ∣ 297 ∧ 297 ≤ t * t) → 27 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_297 :
    ∃ p : ℕ, p.Prime ∧ 297 < p ∧ p < 297 + OMA.S_oeis_a090680.A033677 297 := by
  refine ⟨307, by norm_num, by decide, ?_⟩
  rw [A033677_297]
  decide
private theorem A033677_298 : OMA.S_oeis_a090680.A033677 298 = 149 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 298 ∧ 298 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 149 ∈ s)
  · have hne : s.Nonempty := ⟨149, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 298 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 298 → (t ∣ 298 ∧ 298 ≤ t * t) → 149 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_298 :
    ∃ p : ℕ, p.Prime ∧ 298 < p ∧ p < 298 + OMA.S_oeis_a090680.A033677 298 := by
  refine ⟨307, by norm_num, by decide, ?_⟩
  rw [A033677_298]
  decide
private theorem A033677_299 : OMA.S_oeis_a090680.A033677 299 = 23 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 299 ∧ 299 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 23 ∈ s)
  · have hne : s.Nonempty := ⟨23, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 299 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 299 → (t ∣ 299 ∧ 299 ≤ t * t) → 23 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_299 :
    ∃ p : ℕ, p.Prime ∧ 299 < p ∧ p < 299 + OMA.S_oeis_a090680.A033677 299 := by
  refine ⟨307, by norm_num, by decide, ?_⟩
  rw [A033677_299]
  decide
private theorem A033677_300 : OMA.S_oeis_a090680.A033677 300 = 20 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 300 ∧ 300 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 20 ∈ s)
  · have hne : s.Nonempty := ⟨20, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 300 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 300 → (t ∣ 300 ∧ 300 ≤ t * t) → 20 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_300 :
    ∃ p : ℕ, p.Prime ∧ 300 < p ∧ p < 300 + OMA.S_oeis_a090680.A033677 300 := by
  refine ⟨307, by norm_num, by decide, ?_⟩
  rw [A033677_300]
  decide
private theorem A033677_301 : OMA.S_oeis_a090680.A033677 301 = 43 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 301 ∧ 301 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 43 ∈ s)
  · have hne : s.Nonempty := ⟨43, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 301 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 301 → (t ∣ 301 ∧ 301 ≤ t * t) → 43 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_301 :
    ∃ p : ℕ, p.Prime ∧ 301 < p ∧ p < 301 + OMA.S_oeis_a090680.A033677 301 := by
  refine ⟨307, by norm_num, by decide, ?_⟩
  rw [A033677_301]
  decide
private theorem A033677_302 : OMA.S_oeis_a090680.A033677 302 = 151 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 302 ∧ 302 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 151 ∈ s)
  · have hne : s.Nonempty := ⟨151, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 302 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 302 → (t ∣ 302 ∧ 302 ≤ t * t) → 151 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_302 :
    ∃ p : ℕ, p.Prime ∧ 302 < p ∧ p < 302 + OMA.S_oeis_a090680.A033677 302 := by
  refine ⟨307, by norm_num, by decide, ?_⟩
  rw [A033677_302]
  decide
private theorem A033677_303 : OMA.S_oeis_a090680.A033677 303 = 101 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 303 ∧ 303 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 101 ∈ s)
  · have hne : s.Nonempty := ⟨101, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 303 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 303 → (t ∣ 303 ∧ 303 ≤ t * t) → 101 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_303 :
    ∃ p : ℕ, p.Prime ∧ 303 < p ∧ p < 303 + OMA.S_oeis_a090680.A033677 303 := by
  refine ⟨307, by norm_num, by decide, ?_⟩
  rw [A033677_303]
  decide
private theorem A033677_304 : OMA.S_oeis_a090680.A033677 304 = 19 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 304 ∧ 304 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 19 ∈ s)
  · have hne : s.Nonempty := ⟨19, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 304 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 304 → (t ∣ 304 ∧ 304 ≤ t * t) → 19 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_304 :
    ∃ p : ℕ, p.Prime ∧ 304 < p ∧ p < 304 + OMA.S_oeis_a090680.A033677 304 := by
  refine ⟨307, by norm_num, by decide, ?_⟩
  rw [A033677_304]
  decide
private theorem A033677_305 : OMA.S_oeis_a090680.A033677 305 = 61 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 305 ∧ 305 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 61 ∈ s)
  · have hne : s.Nonempty := ⟨61, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 305 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 305 → (t ∣ 305 ∧ 305 ≤ t * t) → 61 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_305 :
    ∃ p : ℕ, p.Prime ∧ 305 < p ∧ p < 305 + OMA.S_oeis_a090680.A033677 305 := by
  refine ⟨307, by norm_num, by decide, ?_⟩
  rw [A033677_305]
  decide
private theorem A033677_306 : OMA.S_oeis_a090680.A033677 306 = 18 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 306 ∧ 306 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 18 ∈ s)
  · have hne : s.Nonempty := ⟨18, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 306 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 306 → (t ∣ 306 ∧ 306 ≤ t * t) → 18 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_306 :
    ∃ p : ℕ, p.Prime ∧ 306 < p ∧ p < 306 + OMA.S_oeis_a090680.A033677 306 := by
  refine ⟨307, by norm_num, by decide, ?_⟩
  rw [A033677_306]
  decide
private theorem A033677_307 : OMA.S_oeis_a090680.A033677 307 = 307 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 307 ∧ 307 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 307 ∈ s)
  · have hne : s.Nonempty := ⟨307, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 307 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 307 → (t ∣ 307 ∧ 307 ≤ t * t) → 307 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_307 :
    ∃ p : ℕ, p.Prime ∧ 307 < p ∧ p < 307 + OMA.S_oeis_a090680.A033677 307 := by
  refine ⟨311, by norm_num, by decide, ?_⟩
  rw [A033677_307]
  decide
private theorem A033677_308 : OMA.S_oeis_a090680.A033677 308 = 22 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 308 ∧ 308 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 22 ∈ s)
  · have hne : s.Nonempty := ⟨22, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 308 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 308 → (t ∣ 308 ∧ 308 ≤ t * t) → 22 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_308 :
    ∃ p : ℕ, p.Prime ∧ 308 < p ∧ p < 308 + OMA.S_oeis_a090680.A033677 308 := by
  refine ⟨311, by norm_num, by decide, ?_⟩
  rw [A033677_308]
  decide
private theorem A033677_309 : OMA.S_oeis_a090680.A033677 309 = 103 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 309 ∧ 309 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 103 ∈ s)
  · have hne : s.Nonempty := ⟨103, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 309 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 309 → (t ∣ 309 ∧ 309 ≤ t * t) → 103 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_309 :
    ∃ p : ℕ, p.Prime ∧ 309 < p ∧ p < 309 + OMA.S_oeis_a090680.A033677 309 := by
  refine ⟨311, by norm_num, by decide, ?_⟩
  rw [A033677_309]
  decide
private theorem A033677_310 : OMA.S_oeis_a090680.A033677 310 = 31 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 310 ∧ 310 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 31 ∈ s)
  · have hne : s.Nonempty := ⟨31, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 310 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 310 → (t ∣ 310 ∧ 310 ≤ t * t) → 31 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_310 :
    ∃ p : ℕ, p.Prime ∧ 310 < p ∧ p < 310 + OMA.S_oeis_a090680.A033677 310 := by
  refine ⟨311, by norm_num, by decide, ?_⟩
  rw [A033677_310]
  decide
private theorem A033677_311 : OMA.S_oeis_a090680.A033677 311 = 311 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 311 ∧ 311 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 311 ∈ s)
  · have hne : s.Nonempty := ⟨311, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 311 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 311 → (t ∣ 311 ∧ 311 ≤ t * t) → 311 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_311 :
    ∃ p : ℕ, p.Prime ∧ 311 < p ∧ p < 311 + OMA.S_oeis_a090680.A033677 311 := by
  refine ⟨313, by norm_num, by decide, ?_⟩
  rw [A033677_311]
  decide
private theorem A033677_312 : OMA.S_oeis_a090680.A033677 312 = 24 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 312 ∧ 312 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 24 ∈ s)
  · have hne : s.Nonempty := ⟨24, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 312 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 312 → (t ∣ 312 ∧ 312 ≤ t * t) → 24 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_312 :
    ∃ p : ℕ, p.Prime ∧ 312 < p ∧ p < 312 + OMA.S_oeis_a090680.A033677 312 := by
  refine ⟨313, by norm_num, by decide, ?_⟩
  rw [A033677_312]
  decide
private theorem A033677_313 : OMA.S_oeis_a090680.A033677 313 = 313 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 313 ∧ 313 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 313 ∈ s)
  · have hne : s.Nonempty := ⟨313, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 313 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 313 → (t ∣ 313 ∧ 313 ≤ t * t) → 313 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_313 :
    ∃ p : ℕ, p.Prime ∧ 313 < p ∧ p < 313 + OMA.S_oeis_a090680.A033677 313 := by
  refine ⟨317, by norm_num, by decide, ?_⟩
  rw [A033677_313]
  decide
private theorem A033677_314 : OMA.S_oeis_a090680.A033677 314 = 157 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 314 ∧ 314 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 157 ∈ s)
  · have hne : s.Nonempty := ⟨157, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 314 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 314 → (t ∣ 314 ∧ 314 ≤ t * t) → 157 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_314 :
    ∃ p : ℕ, p.Prime ∧ 314 < p ∧ p < 314 + OMA.S_oeis_a090680.A033677 314 := by
  refine ⟨317, by norm_num, by decide, ?_⟩
  rw [A033677_314]
  decide
private theorem A033677_315 : OMA.S_oeis_a090680.A033677 315 = 21 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 315 ∧ 315 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 21 ∈ s)
  · have hne : s.Nonempty := ⟨21, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 315 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 315 → (t ∣ 315 ∧ 315 ≤ t * t) → 21 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_315 :
    ∃ p : ℕ, p.Prime ∧ 315 < p ∧ p < 315 + OMA.S_oeis_a090680.A033677 315 := by
  refine ⟨317, by norm_num, by decide, ?_⟩
  rw [A033677_315]
  decide
private theorem A033677_316 : OMA.S_oeis_a090680.A033677 316 = 79 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 316 ∧ 316 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 79 ∈ s)
  · have hne : s.Nonempty := ⟨79, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 316 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 316 → (t ∣ 316 ∧ 316 ≤ t * t) → 79 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_316 :
    ∃ p : ℕ, p.Prime ∧ 316 < p ∧ p < 316 + OMA.S_oeis_a090680.A033677 316 := by
  refine ⟨317, by norm_num, by decide, ?_⟩
  rw [A033677_316]
  decide
private theorem A033677_317 : OMA.S_oeis_a090680.A033677 317 = 317 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 317 ∧ 317 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 317 ∈ s)
  · have hne : s.Nonempty := ⟨317, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 317 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 317 → (t ∣ 317 ∧ 317 ≤ t * t) → 317 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_317 :
    ∃ p : ℕ, p.Prime ∧ 317 < p ∧ p < 317 + OMA.S_oeis_a090680.A033677 317 := by
  refine ⟨331, by norm_num, by decide, ?_⟩
  rw [A033677_317]
  decide
private theorem A033677_318 : OMA.S_oeis_a090680.A033677 318 = 53 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 318 ∧ 318 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 53 ∈ s)
  · have hne : s.Nonempty := ⟨53, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 318 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 318 → (t ∣ 318 ∧ 318 ≤ t * t) → 53 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_318 :
    ∃ p : ℕ, p.Prime ∧ 318 < p ∧ p < 318 + OMA.S_oeis_a090680.A033677 318 := by
  refine ⟨331, by norm_num, by decide, ?_⟩
  rw [A033677_318]
  decide
private theorem A033677_319 : OMA.S_oeis_a090680.A033677 319 = 29 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 319 ∧ 319 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 29 ∈ s)
  · have hne : s.Nonempty := ⟨29, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 319 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 319 → (t ∣ 319 ∧ 319 ≤ t * t) → 29 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_319 :
    ∃ p : ℕ, p.Prime ∧ 319 < p ∧ p < 319 + OMA.S_oeis_a090680.A033677 319 := by
  refine ⟨331, by norm_num, by decide, ?_⟩
  rw [A033677_319]
  decide
private theorem A033677_320 : OMA.S_oeis_a090680.A033677 320 = 20 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 320 ∧ 320 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 20 ∈ s)
  · have hne : s.Nonempty := ⟨20, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 320 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 320 → (t ∣ 320 ∧ 320 ≤ t * t) → 20 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_320 :
    ∃ p : ℕ, p.Prime ∧ 320 < p ∧ p < 320 + OMA.S_oeis_a090680.A033677 320 := by
  refine ⟨331, by norm_num, by decide, ?_⟩
  rw [A033677_320]
  decide
private theorem A033677_321 : OMA.S_oeis_a090680.A033677 321 = 107 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 321 ∧ 321 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 107 ∈ s)
  · have hne : s.Nonempty := ⟨107, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 321 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 321 → (t ∣ 321 ∧ 321 ≤ t * t) → 107 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_321 :
    ∃ p : ℕ, p.Prime ∧ 321 < p ∧ p < 321 + OMA.S_oeis_a090680.A033677 321 := by
  refine ⟨331, by norm_num, by decide, ?_⟩
  rw [A033677_321]
  decide
private theorem A033677_322 : OMA.S_oeis_a090680.A033677 322 = 23 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 322 ∧ 322 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 23 ∈ s)
  · have hne : s.Nonempty := ⟨23, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 322 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 322 → (t ∣ 322 ∧ 322 ≤ t * t) → 23 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_322 :
    ∃ p : ℕ, p.Prime ∧ 322 < p ∧ p < 322 + OMA.S_oeis_a090680.A033677 322 := by
  refine ⟨331, by norm_num, by decide, ?_⟩
  rw [A033677_322]
  decide
private theorem A033677_323 : OMA.S_oeis_a090680.A033677 323 = 19 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 323 ∧ 323 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 19 ∈ s)
  · have hne : s.Nonempty := ⟨19, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 323 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 323 → (t ∣ 323 ∧ 323 ≤ t * t) → 19 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_323 :
    ∃ p : ℕ, p.Prime ∧ 323 < p ∧ p < 323 + OMA.S_oeis_a090680.A033677 323 := by
  refine ⟨331, by norm_num, by decide, ?_⟩
  rw [A033677_323]
  decide
private theorem A033677_324 : OMA.S_oeis_a090680.A033677 324 = 18 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 324 ∧ 324 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 18 ∈ s)
  · have hne : s.Nonempty := ⟨18, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 324 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 324 → (t ∣ 324 ∧ 324 ≤ t * t) → 18 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_324 :
    ∃ p : ℕ, p.Prime ∧ 324 < p ∧ p < 324 + OMA.S_oeis_a090680.A033677 324 := by
  refine ⟨331, by norm_num, by decide, ?_⟩
  rw [A033677_324]
  decide
private theorem A033677_325 : OMA.S_oeis_a090680.A033677 325 = 25 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 325 ∧ 325 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 25 ∈ s)
  · have hne : s.Nonempty := ⟨25, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 325 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 325 → (t ∣ 325 ∧ 325 ≤ t * t) → 25 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_325 :
    ∃ p : ℕ, p.Prime ∧ 325 < p ∧ p < 325 + OMA.S_oeis_a090680.A033677 325 := by
  refine ⟨331, by norm_num, by decide, ?_⟩
  rw [A033677_325]
  decide
private theorem A033677_326 : OMA.S_oeis_a090680.A033677 326 = 163 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 326 ∧ 326 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 163 ∈ s)
  · have hne : s.Nonempty := ⟨163, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 326 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 326 → (t ∣ 326 ∧ 326 ≤ t * t) → 163 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_326 :
    ∃ p : ℕ, p.Prime ∧ 326 < p ∧ p < 326 + OMA.S_oeis_a090680.A033677 326 := by
  refine ⟨331, by norm_num, by decide, ?_⟩
  rw [A033677_326]
  decide
private theorem A033677_327 : OMA.S_oeis_a090680.A033677 327 = 109 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 327 ∧ 327 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 109 ∈ s)
  · have hne : s.Nonempty := ⟨109, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 327 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 327 → (t ∣ 327 ∧ 327 ≤ t * t) → 109 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_327 :
    ∃ p : ℕ, p.Prime ∧ 327 < p ∧ p < 327 + OMA.S_oeis_a090680.A033677 327 := by
  refine ⟨331, by norm_num, by decide, ?_⟩
  rw [A033677_327]
  decide
private theorem A033677_328 : OMA.S_oeis_a090680.A033677 328 = 41 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 328 ∧ 328 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 41 ∈ s)
  · have hne : s.Nonempty := ⟨41, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 328 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 328 → (t ∣ 328 ∧ 328 ≤ t * t) → 41 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_328 :
    ∃ p : ℕ, p.Prime ∧ 328 < p ∧ p < 328 + OMA.S_oeis_a090680.A033677 328 := by
  refine ⟨331, by norm_num, by decide, ?_⟩
  rw [A033677_328]
  decide
private theorem A033677_329 : OMA.S_oeis_a090680.A033677 329 = 47 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 329 ∧ 329 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 47 ∈ s)
  · have hne : s.Nonempty := ⟨47, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 329 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 329 → (t ∣ 329 ∧ 329 ≤ t * t) → 47 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_329 :
    ∃ p : ℕ, p.Prime ∧ 329 < p ∧ p < 329 + OMA.S_oeis_a090680.A033677 329 := by
  refine ⟨331, by norm_num, by decide, ?_⟩
  rw [A033677_329]
  decide
private theorem A033677_330 : OMA.S_oeis_a090680.A033677 330 = 22 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 330 ∧ 330 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 22 ∈ s)
  · have hne : s.Nonempty := ⟨22, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 330 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 330 → (t ∣ 330 ∧ 330 ≤ t * t) → 22 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_330 :
    ∃ p : ℕ, p.Prime ∧ 330 < p ∧ p < 330 + OMA.S_oeis_a090680.A033677 330 := by
  refine ⟨331, by norm_num, by decide, ?_⟩
  rw [A033677_330]
  decide
private theorem A033677_331 : OMA.S_oeis_a090680.A033677 331 = 331 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 331 ∧ 331 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 331 ∈ s)
  · have hne : s.Nonempty := ⟨331, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 331 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 331 → (t ∣ 331 ∧ 331 ≤ t * t) → 331 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_331 :
    ∃ p : ℕ, p.Prime ∧ 331 < p ∧ p < 331 + OMA.S_oeis_a090680.A033677 331 := by
  refine ⟨337, by norm_num, by decide, ?_⟩
  rw [A033677_331]
  decide
private theorem A033677_332 : OMA.S_oeis_a090680.A033677 332 = 83 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 332 ∧ 332 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 83 ∈ s)
  · have hne : s.Nonempty := ⟨83, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 332 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 332 → (t ∣ 332 ∧ 332 ≤ t * t) → 83 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_332 :
    ∃ p : ℕ, p.Prime ∧ 332 < p ∧ p < 332 + OMA.S_oeis_a090680.A033677 332 := by
  refine ⟨337, by norm_num, by decide, ?_⟩
  rw [A033677_332]
  decide
private theorem A033677_333 : OMA.S_oeis_a090680.A033677 333 = 37 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 333 ∧ 333 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 37 ∈ s)
  · have hne : s.Nonempty := ⟨37, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 333 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 333 → (t ∣ 333 ∧ 333 ≤ t * t) → 37 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_333 :
    ∃ p : ℕ, p.Prime ∧ 333 < p ∧ p < 333 + OMA.S_oeis_a090680.A033677 333 := by
  refine ⟨337, by norm_num, by decide, ?_⟩
  rw [A033677_333]
  decide
private theorem A033677_334 : OMA.S_oeis_a090680.A033677 334 = 167 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 334 ∧ 334 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 167 ∈ s)
  · have hne : s.Nonempty := ⟨167, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 334 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 334 → (t ∣ 334 ∧ 334 ≤ t * t) → 167 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_334 :
    ∃ p : ℕ, p.Prime ∧ 334 < p ∧ p < 334 + OMA.S_oeis_a090680.A033677 334 := by
  refine ⟨337, by norm_num, by decide, ?_⟩
  rw [A033677_334]
  decide
private theorem A033677_335 : OMA.S_oeis_a090680.A033677 335 = 67 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 335 ∧ 335 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 67 ∈ s)
  · have hne : s.Nonempty := ⟨67, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 335 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 335 → (t ∣ 335 ∧ 335 ≤ t * t) → 67 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_335 :
    ∃ p : ℕ, p.Prime ∧ 335 < p ∧ p < 335 + OMA.S_oeis_a090680.A033677 335 := by
  refine ⟨337, by norm_num, by decide, ?_⟩
  rw [A033677_335]
  decide
private theorem A033677_336 : OMA.S_oeis_a090680.A033677 336 = 21 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 336 ∧ 336 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 21 ∈ s)
  · have hne : s.Nonempty := ⟨21, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 336 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 336 → (t ∣ 336 ∧ 336 ≤ t * t) → 21 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_336 :
    ∃ p : ℕ, p.Prime ∧ 336 < p ∧ p < 336 + OMA.S_oeis_a090680.A033677 336 := by
  refine ⟨337, by norm_num, by decide, ?_⟩
  rw [A033677_336]
  decide
private theorem A033677_337 : OMA.S_oeis_a090680.A033677 337 = 337 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 337 ∧ 337 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 337 ∈ s)
  · have hne : s.Nonempty := ⟨337, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 337 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 337 → (t ∣ 337 ∧ 337 ≤ t * t) → 337 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_337 :
    ∃ p : ℕ, p.Prime ∧ 337 < p ∧ p < 337 + OMA.S_oeis_a090680.A033677 337 := by
  refine ⟨347, by norm_num, by decide, ?_⟩
  rw [A033677_337]
  decide
private theorem A033677_338 : OMA.S_oeis_a090680.A033677 338 = 26 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 338 ∧ 338 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 26 ∈ s)
  · have hne : s.Nonempty := ⟨26, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 338 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 338 → (t ∣ 338 ∧ 338 ≤ t * t) → 26 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_338 :
    ∃ p : ℕ, p.Prime ∧ 338 < p ∧ p < 338 + OMA.S_oeis_a090680.A033677 338 := by
  refine ⟨347, by norm_num, by decide, ?_⟩
  rw [A033677_338]
  decide
private theorem A033677_339 : OMA.S_oeis_a090680.A033677 339 = 113 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 339 ∧ 339 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 113 ∈ s)
  · have hne : s.Nonempty := ⟨113, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 339 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 339 → (t ∣ 339 ∧ 339 ≤ t * t) → 113 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_339 :
    ∃ p : ℕ, p.Prime ∧ 339 < p ∧ p < 339 + OMA.S_oeis_a090680.A033677 339 := by
  refine ⟨347, by norm_num, by decide, ?_⟩
  rw [A033677_339]
  decide
private theorem A033677_340 : OMA.S_oeis_a090680.A033677 340 = 20 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 340 ∧ 340 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 20 ∈ s)
  · have hne : s.Nonempty := ⟨20, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 340 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 340 → (t ∣ 340 ∧ 340 ≤ t * t) → 20 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_340 :
    ∃ p : ℕ, p.Prime ∧ 340 < p ∧ p < 340 + OMA.S_oeis_a090680.A033677 340 := by
  refine ⟨347, by norm_num, by decide, ?_⟩
  rw [A033677_340]
  decide
private theorem A033677_341 : OMA.S_oeis_a090680.A033677 341 = 31 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 341 ∧ 341 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 31 ∈ s)
  · have hne : s.Nonempty := ⟨31, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 341 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 341 → (t ∣ 341 ∧ 341 ≤ t * t) → 31 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_341 :
    ∃ p : ℕ, p.Prime ∧ 341 < p ∧ p < 341 + OMA.S_oeis_a090680.A033677 341 := by
  refine ⟨347, by norm_num, by decide, ?_⟩
  rw [A033677_341]
  decide
private theorem A033677_342 : OMA.S_oeis_a090680.A033677 342 = 19 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 342 ∧ 342 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 19 ∈ s)
  · have hne : s.Nonempty := ⟨19, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 342 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 342 → (t ∣ 342 ∧ 342 ≤ t * t) → 19 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_342 :
    ∃ p : ℕ, p.Prime ∧ 342 < p ∧ p < 342 + OMA.S_oeis_a090680.A033677 342 := by
  refine ⟨347, by norm_num, by decide, ?_⟩
  rw [A033677_342]
  decide
private theorem A033677_343 : OMA.S_oeis_a090680.A033677 343 = 49 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 343 ∧ 343 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 49 ∈ s)
  · have hne : s.Nonempty := ⟨49, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 343 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 343 → (t ∣ 343 ∧ 343 ≤ t * t) → 49 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_343 :
    ∃ p : ℕ, p.Prime ∧ 343 < p ∧ p < 343 + OMA.S_oeis_a090680.A033677 343 := by
  refine ⟨347, by norm_num, by decide, ?_⟩
  rw [A033677_343]
  decide
private theorem A033677_344 : OMA.S_oeis_a090680.A033677 344 = 43 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 344 ∧ 344 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 43 ∈ s)
  · have hne : s.Nonempty := ⟨43, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 344 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 344 → (t ∣ 344 ∧ 344 ≤ t * t) → 43 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_344 :
    ∃ p : ℕ, p.Prime ∧ 344 < p ∧ p < 344 + OMA.S_oeis_a090680.A033677 344 := by
  refine ⟨347, by norm_num, by decide, ?_⟩
  rw [A033677_344]
  decide
private theorem A033677_345 : OMA.S_oeis_a090680.A033677 345 = 23 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 345 ∧ 345 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 23 ∈ s)
  · have hne : s.Nonempty := ⟨23, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 345 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 345 → (t ∣ 345 ∧ 345 ≤ t * t) → 23 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_345 :
    ∃ p : ℕ, p.Prime ∧ 345 < p ∧ p < 345 + OMA.S_oeis_a090680.A033677 345 := by
  refine ⟨347, by norm_num, by decide, ?_⟩
  rw [A033677_345]
  decide
private theorem A033677_346 : OMA.S_oeis_a090680.A033677 346 = 173 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 346 ∧ 346 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 173 ∈ s)
  · have hne : s.Nonempty := ⟨173, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 346 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 346 → (t ∣ 346 ∧ 346 ≤ t * t) → 173 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_346 :
    ∃ p : ℕ, p.Prime ∧ 346 < p ∧ p < 346 + OMA.S_oeis_a090680.A033677 346 := by
  refine ⟨347, by norm_num, by decide, ?_⟩
  rw [A033677_346]
  decide
private theorem A033677_347 : OMA.S_oeis_a090680.A033677 347 = 347 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 347 ∧ 347 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 347 ∈ s)
  · have hne : s.Nonempty := ⟨347, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 347 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 347 → (t ∣ 347 ∧ 347 ≤ t * t) → 347 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_347 :
    ∃ p : ℕ, p.Prime ∧ 347 < p ∧ p < 347 + OMA.S_oeis_a090680.A033677 347 := by
  refine ⟨349, by norm_num, by decide, ?_⟩
  rw [A033677_347]
  decide
private theorem A033677_348 : OMA.S_oeis_a090680.A033677 348 = 29 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 348 ∧ 348 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 29 ∈ s)
  · have hne : s.Nonempty := ⟨29, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 348 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 348 → (t ∣ 348 ∧ 348 ≤ t * t) → 29 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_348 :
    ∃ p : ℕ, p.Prime ∧ 348 < p ∧ p < 348 + OMA.S_oeis_a090680.A033677 348 := by
  refine ⟨349, by norm_num, by decide, ?_⟩
  rw [A033677_348]
  decide
private theorem A033677_349 : OMA.S_oeis_a090680.A033677 349 = 349 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 349 ∧ 349 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 349 ∈ s)
  · have hne : s.Nonempty := ⟨349, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 349 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 349 → (t ∣ 349 ∧ 349 ≤ t * t) → 349 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_349 :
    ∃ p : ℕ, p.Prime ∧ 349 < p ∧ p < 349 + OMA.S_oeis_a090680.A033677 349 := by
  refine ⟨353, by norm_num, by decide, ?_⟩
  rw [A033677_349]
  decide
private theorem A033677_350 : OMA.S_oeis_a090680.A033677 350 = 25 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 350 ∧ 350 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 25 ∈ s)
  · have hne : s.Nonempty := ⟨25, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 350 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 350 → (t ∣ 350 ∧ 350 ≤ t * t) → 25 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_350 :
    ∃ p : ℕ, p.Prime ∧ 350 < p ∧ p < 350 + OMA.S_oeis_a090680.A033677 350 := by
  refine ⟨353, by norm_num, by decide, ?_⟩
  rw [A033677_350]
  decide
private theorem A033677_351 : OMA.S_oeis_a090680.A033677 351 = 27 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 351 ∧ 351 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 27 ∈ s)
  · have hne : s.Nonempty := ⟨27, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 351 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 351 → (t ∣ 351 ∧ 351 ≤ t * t) → 27 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_351 :
    ∃ p : ℕ, p.Prime ∧ 351 < p ∧ p < 351 + OMA.S_oeis_a090680.A033677 351 := by
  refine ⟨353, by norm_num, by decide, ?_⟩
  rw [A033677_351]
  decide
private theorem A033677_352 : OMA.S_oeis_a090680.A033677 352 = 22 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 352 ∧ 352 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 22 ∈ s)
  · have hne : s.Nonempty := ⟨22, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 352 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 352 → (t ∣ 352 ∧ 352 ≤ t * t) → 22 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_352 :
    ∃ p : ℕ, p.Prime ∧ 352 < p ∧ p < 352 + OMA.S_oeis_a090680.A033677 352 := by
  refine ⟨353, by norm_num, by decide, ?_⟩
  rw [A033677_352]
  decide
private theorem A033677_353 : OMA.S_oeis_a090680.A033677 353 = 353 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 353 ∧ 353 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 353 ∈ s)
  · have hne : s.Nonempty := ⟨353, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 353 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 353 → (t ∣ 353 ∧ 353 ≤ t * t) → 353 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_353 :
    ∃ p : ℕ, p.Prime ∧ 353 < p ∧ p < 353 + OMA.S_oeis_a090680.A033677 353 := by
  refine ⟨359, by norm_num, by decide, ?_⟩
  rw [A033677_353]
  decide
private theorem A033677_354 : OMA.S_oeis_a090680.A033677 354 = 59 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 354 ∧ 354 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 59 ∈ s)
  · have hne : s.Nonempty := ⟨59, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 354 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 354 → (t ∣ 354 ∧ 354 ≤ t * t) → 59 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_354 :
    ∃ p : ℕ, p.Prime ∧ 354 < p ∧ p < 354 + OMA.S_oeis_a090680.A033677 354 := by
  refine ⟨359, by norm_num, by decide, ?_⟩
  rw [A033677_354]
  decide
private theorem A033677_355 : OMA.S_oeis_a090680.A033677 355 = 71 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 355 ∧ 355 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 71 ∈ s)
  · have hne : s.Nonempty := ⟨71, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 355 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 355 → (t ∣ 355 ∧ 355 ≤ t * t) → 71 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_355 :
    ∃ p : ℕ, p.Prime ∧ 355 < p ∧ p < 355 + OMA.S_oeis_a090680.A033677 355 := by
  refine ⟨359, by norm_num, by decide, ?_⟩
  rw [A033677_355]
  decide
private theorem A033677_356 : OMA.S_oeis_a090680.A033677 356 = 89 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 356 ∧ 356 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 89 ∈ s)
  · have hne : s.Nonempty := ⟨89, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 356 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 356 → (t ∣ 356 ∧ 356 ≤ t * t) → 89 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_356 :
    ∃ p : ℕ, p.Prime ∧ 356 < p ∧ p < 356 + OMA.S_oeis_a090680.A033677 356 := by
  refine ⟨359, by norm_num, by decide, ?_⟩
  rw [A033677_356]
  decide
private theorem A033677_357 : OMA.S_oeis_a090680.A033677 357 = 21 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 357 ∧ 357 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 21 ∈ s)
  · have hne : s.Nonempty := ⟨21, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 357 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 357 → (t ∣ 357 ∧ 357 ≤ t * t) → 21 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_357 :
    ∃ p : ℕ, p.Prime ∧ 357 < p ∧ p < 357 + OMA.S_oeis_a090680.A033677 357 := by
  refine ⟨359, by norm_num, by decide, ?_⟩
  rw [A033677_357]
  decide
private theorem A033677_358 : OMA.S_oeis_a090680.A033677 358 = 179 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 358 ∧ 358 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 179 ∈ s)
  · have hne : s.Nonempty := ⟨179, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 358 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 358 → (t ∣ 358 ∧ 358 ≤ t * t) → 179 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_358 :
    ∃ p : ℕ, p.Prime ∧ 358 < p ∧ p < 358 + OMA.S_oeis_a090680.A033677 358 := by
  refine ⟨359, by norm_num, by decide, ?_⟩
  rw [A033677_358]
  decide
private theorem A033677_359 : OMA.S_oeis_a090680.A033677 359 = 359 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 359 ∧ 359 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 359 ∈ s)
  · have hne : s.Nonempty := ⟨359, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 359 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 359 → (t ∣ 359 ∧ 359 ≤ t * t) → 359 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_359 :
    ∃ p : ℕ, p.Prime ∧ 359 < p ∧ p < 359 + OMA.S_oeis_a090680.A033677 359 := by
  refine ⟨367, by norm_num, by decide, ?_⟩
  rw [A033677_359]
  decide
private theorem A033677_360 : OMA.S_oeis_a090680.A033677 360 = 20 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 360 ∧ 360 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 20 ∈ s)
  · have hne : s.Nonempty := ⟨20, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 360 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 360 → (t ∣ 360 ∧ 360 ≤ t * t) → 20 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_360 :
    ∃ p : ℕ, p.Prime ∧ 360 < p ∧ p < 360 + OMA.S_oeis_a090680.A033677 360 := by
  refine ⟨367, by norm_num, by decide, ?_⟩
  rw [A033677_360]
  decide
private theorem A033677_361 : OMA.S_oeis_a090680.A033677 361 = 19 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 361 ∧ 361 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 19 ∈ s)
  · have hne : s.Nonempty := ⟨19, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 361 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 361 → (t ∣ 361 ∧ 361 ≤ t * t) → 19 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_361 :
    ∃ p : ℕ, p.Prime ∧ 361 < p ∧ p < 361 + OMA.S_oeis_a090680.A033677 361 := by
  refine ⟨367, by norm_num, by decide, ?_⟩
  rw [A033677_361]
  decide
private theorem A033677_362 : OMA.S_oeis_a090680.A033677 362 = 181 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 362 ∧ 362 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 181 ∈ s)
  · have hne : s.Nonempty := ⟨181, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 362 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 362 → (t ∣ 362 ∧ 362 ≤ t * t) → 181 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_362 :
    ∃ p : ℕ, p.Prime ∧ 362 < p ∧ p < 362 + OMA.S_oeis_a090680.A033677 362 := by
  refine ⟨367, by norm_num, by decide, ?_⟩
  rw [A033677_362]
  decide
private theorem A033677_363 : OMA.S_oeis_a090680.A033677 363 = 33 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 363 ∧ 363 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 33 ∈ s)
  · have hne : s.Nonempty := ⟨33, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 363 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 363 → (t ∣ 363 ∧ 363 ≤ t * t) → 33 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_363 :
    ∃ p : ℕ, p.Prime ∧ 363 < p ∧ p < 363 + OMA.S_oeis_a090680.A033677 363 := by
  refine ⟨367, by norm_num, by decide, ?_⟩
  rw [A033677_363]
  decide
private theorem A033677_364 : OMA.S_oeis_a090680.A033677 364 = 26 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 364 ∧ 364 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 26 ∈ s)
  · have hne : s.Nonempty := ⟨26, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 364 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 364 → (t ∣ 364 ∧ 364 ≤ t * t) → 26 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_364 :
    ∃ p : ℕ, p.Prime ∧ 364 < p ∧ p < 364 + OMA.S_oeis_a090680.A033677 364 := by
  refine ⟨367, by norm_num, by decide, ?_⟩
  rw [A033677_364]
  decide
private theorem A033677_365 : OMA.S_oeis_a090680.A033677 365 = 73 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 365 ∧ 365 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 73 ∈ s)
  · have hne : s.Nonempty := ⟨73, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 365 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 365 → (t ∣ 365 ∧ 365 ≤ t * t) → 73 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_365 :
    ∃ p : ℕ, p.Prime ∧ 365 < p ∧ p < 365 + OMA.S_oeis_a090680.A033677 365 := by
  refine ⟨367, by norm_num, by decide, ?_⟩
  rw [A033677_365]
  decide
private theorem A033677_366 : OMA.S_oeis_a090680.A033677 366 = 61 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 366 ∧ 366 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 61 ∈ s)
  · have hne : s.Nonempty := ⟨61, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 366 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 366 → (t ∣ 366 ∧ 366 ≤ t * t) → 61 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_366 :
    ∃ p : ℕ, p.Prime ∧ 366 < p ∧ p < 366 + OMA.S_oeis_a090680.A033677 366 := by
  refine ⟨367, by norm_num, by decide, ?_⟩
  rw [A033677_366]
  decide
private theorem A033677_367 : OMA.S_oeis_a090680.A033677 367 = 367 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 367 ∧ 367 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 367 ∈ s)
  · have hne : s.Nonempty := ⟨367, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 367 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 367 → (t ∣ 367 ∧ 367 ≤ t * t) → 367 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_367 :
    ∃ p : ℕ, p.Prime ∧ 367 < p ∧ p < 367 + OMA.S_oeis_a090680.A033677 367 := by
  refine ⟨373, by norm_num, by decide, ?_⟩
  rw [A033677_367]
  decide
private theorem A033677_368 : OMA.S_oeis_a090680.A033677 368 = 23 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 368 ∧ 368 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 23 ∈ s)
  · have hne : s.Nonempty := ⟨23, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 368 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 368 → (t ∣ 368 ∧ 368 ≤ t * t) → 23 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_368 :
    ∃ p : ℕ, p.Prime ∧ 368 < p ∧ p < 368 + OMA.S_oeis_a090680.A033677 368 := by
  refine ⟨373, by norm_num, by decide, ?_⟩
  rw [A033677_368]
  decide
private theorem A033677_369 : OMA.S_oeis_a090680.A033677 369 = 41 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 369 ∧ 369 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 41 ∈ s)
  · have hne : s.Nonempty := ⟨41, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 369 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 369 → (t ∣ 369 ∧ 369 ≤ t * t) → 41 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_369 :
    ∃ p : ℕ, p.Prime ∧ 369 < p ∧ p < 369 + OMA.S_oeis_a090680.A033677 369 := by
  refine ⟨373, by norm_num, by decide, ?_⟩
  rw [A033677_369]
  decide
private theorem A033677_370 : OMA.S_oeis_a090680.A033677 370 = 37 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 370 ∧ 370 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 37 ∈ s)
  · have hne : s.Nonempty := ⟨37, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 370 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 370 → (t ∣ 370 ∧ 370 ≤ t * t) → 37 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_370 :
    ∃ p : ℕ, p.Prime ∧ 370 < p ∧ p < 370 + OMA.S_oeis_a090680.A033677 370 := by
  refine ⟨373, by norm_num, by decide, ?_⟩
  rw [A033677_370]
  decide
private theorem A033677_371 : OMA.S_oeis_a090680.A033677 371 = 53 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 371 ∧ 371 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 53 ∈ s)
  · have hne : s.Nonempty := ⟨53, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 371 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 371 → (t ∣ 371 ∧ 371 ≤ t * t) → 53 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_371 :
    ∃ p : ℕ, p.Prime ∧ 371 < p ∧ p < 371 + OMA.S_oeis_a090680.A033677 371 := by
  refine ⟨373, by norm_num, by decide, ?_⟩
  rw [A033677_371]
  decide
private theorem A033677_372 : OMA.S_oeis_a090680.A033677 372 = 31 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 372 ∧ 372 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 31 ∈ s)
  · have hne : s.Nonempty := ⟨31, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 372 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 372 → (t ∣ 372 ∧ 372 ≤ t * t) → 31 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_372 :
    ∃ p : ℕ, p.Prime ∧ 372 < p ∧ p < 372 + OMA.S_oeis_a090680.A033677 372 := by
  refine ⟨373, by norm_num, by decide, ?_⟩
  rw [A033677_372]
  decide
private theorem A033677_373 : OMA.S_oeis_a090680.A033677 373 = 373 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 373 ∧ 373 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 373 ∈ s)
  · have hne : s.Nonempty := ⟨373, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 373 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 373 → (t ∣ 373 ∧ 373 ≤ t * t) → 373 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_373 :
    ∃ p : ℕ, p.Prime ∧ 373 < p ∧ p < 373 + OMA.S_oeis_a090680.A033677 373 := by
  refine ⟨379, by norm_num, by decide, ?_⟩
  rw [A033677_373]
  decide
private theorem A033677_374 : OMA.S_oeis_a090680.A033677 374 = 22 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 374 ∧ 374 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 22 ∈ s)
  · have hne : s.Nonempty := ⟨22, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 374 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 374 → (t ∣ 374 ∧ 374 ≤ t * t) → 22 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_374 :
    ∃ p : ℕ, p.Prime ∧ 374 < p ∧ p < 374 + OMA.S_oeis_a090680.A033677 374 := by
  refine ⟨379, by norm_num, by decide, ?_⟩
  rw [A033677_374]
  decide
private theorem A033677_375 : OMA.S_oeis_a090680.A033677 375 = 25 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 375 ∧ 375 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 25 ∈ s)
  · have hne : s.Nonempty := ⟨25, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 375 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 375 → (t ∣ 375 ∧ 375 ≤ t * t) → 25 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_375 :
    ∃ p : ℕ, p.Prime ∧ 375 < p ∧ p < 375 + OMA.S_oeis_a090680.A033677 375 := by
  refine ⟨379, by norm_num, by decide, ?_⟩
  rw [A033677_375]
  decide
private theorem A033677_376 : OMA.S_oeis_a090680.A033677 376 = 47 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 376 ∧ 376 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 47 ∈ s)
  · have hne : s.Nonempty := ⟨47, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 376 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 376 → (t ∣ 376 ∧ 376 ≤ t * t) → 47 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_376 :
    ∃ p : ℕ, p.Prime ∧ 376 < p ∧ p < 376 + OMA.S_oeis_a090680.A033677 376 := by
  refine ⟨379, by norm_num, by decide, ?_⟩
  rw [A033677_376]
  decide
private theorem A033677_377 : OMA.S_oeis_a090680.A033677 377 = 29 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 377 ∧ 377 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 29 ∈ s)
  · have hne : s.Nonempty := ⟨29, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 377 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 377 → (t ∣ 377 ∧ 377 ≤ t * t) → 29 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_377 :
    ∃ p : ℕ, p.Prime ∧ 377 < p ∧ p < 377 + OMA.S_oeis_a090680.A033677 377 := by
  refine ⟨379, by norm_num, by decide, ?_⟩
  rw [A033677_377]
  decide
private theorem A033677_378 : OMA.S_oeis_a090680.A033677 378 = 21 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 378 ∧ 378 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 21 ∈ s)
  · have hne : s.Nonempty := ⟨21, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 378 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 378 → (t ∣ 378 ∧ 378 ≤ t * t) → 21 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_378 :
    ∃ p : ℕ, p.Prime ∧ 378 < p ∧ p < 378 + OMA.S_oeis_a090680.A033677 378 := by
  refine ⟨379, by norm_num, by decide, ?_⟩
  rw [A033677_378]
  decide
private theorem A033677_379 : OMA.S_oeis_a090680.A033677 379 = 379 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 379 ∧ 379 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 379 ∈ s)
  · have hne : s.Nonempty := ⟨379, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 379 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 379 → (t ∣ 379 ∧ 379 ≤ t * t) → 379 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_379 :
    ∃ p : ℕ, p.Prime ∧ 379 < p ∧ p < 379 + OMA.S_oeis_a090680.A033677 379 := by
  refine ⟨383, by norm_num, by decide, ?_⟩
  rw [A033677_379]
  decide
private theorem A033677_380 : OMA.S_oeis_a090680.A033677 380 = 20 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 380 ∧ 380 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 20 ∈ s)
  · have hne : s.Nonempty := ⟨20, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 380 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 380 → (t ∣ 380 ∧ 380 ≤ t * t) → 20 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_380 :
    ∃ p : ℕ, p.Prime ∧ 380 < p ∧ p < 380 + OMA.S_oeis_a090680.A033677 380 := by
  refine ⟨383, by norm_num, by decide, ?_⟩
  rw [A033677_380]
  decide
private theorem A033677_381 : OMA.S_oeis_a090680.A033677 381 = 127 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 381 ∧ 381 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 127 ∈ s)
  · have hne : s.Nonempty := ⟨127, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 381 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 381 → (t ∣ 381 ∧ 381 ≤ t * t) → 127 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_381 :
    ∃ p : ℕ, p.Prime ∧ 381 < p ∧ p < 381 + OMA.S_oeis_a090680.A033677 381 := by
  refine ⟨383, by norm_num, by decide, ?_⟩
  rw [A033677_381]
  decide
private theorem A033677_382 : OMA.S_oeis_a090680.A033677 382 = 191 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 382 ∧ 382 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 191 ∈ s)
  · have hne : s.Nonempty := ⟨191, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 382 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 382 → (t ∣ 382 ∧ 382 ≤ t * t) → 191 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_382 :
    ∃ p : ℕ, p.Prime ∧ 382 < p ∧ p < 382 + OMA.S_oeis_a090680.A033677 382 := by
  refine ⟨383, by norm_num, by decide, ?_⟩
  rw [A033677_382]
  decide
private theorem A033677_383 : OMA.S_oeis_a090680.A033677 383 = 383 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 383 ∧ 383 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 383 ∈ s)
  · have hne : s.Nonempty := ⟨383, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 383 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 383 → (t ∣ 383 ∧ 383 ≤ t * t) → 383 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_383 :
    ∃ p : ℕ, p.Prime ∧ 383 < p ∧ p < 383 + OMA.S_oeis_a090680.A033677 383 := by
  refine ⟨389, by norm_num, by decide, ?_⟩
  rw [A033677_383]
  decide
private theorem A033677_384 : OMA.S_oeis_a090680.A033677 384 = 24 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 384 ∧ 384 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 24 ∈ s)
  · have hne : s.Nonempty := ⟨24, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 384 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 384 → (t ∣ 384 ∧ 384 ≤ t * t) → 24 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_384 :
    ∃ p : ℕ, p.Prime ∧ 384 < p ∧ p < 384 + OMA.S_oeis_a090680.A033677 384 := by
  refine ⟨389, by norm_num, by decide, ?_⟩
  rw [A033677_384]
  decide
private theorem A033677_385 : OMA.S_oeis_a090680.A033677 385 = 35 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 385 ∧ 385 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 35 ∈ s)
  · have hne : s.Nonempty := ⟨35, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 385 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 385 → (t ∣ 385 ∧ 385 ≤ t * t) → 35 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_385 :
    ∃ p : ℕ, p.Prime ∧ 385 < p ∧ p < 385 + OMA.S_oeis_a090680.A033677 385 := by
  refine ⟨389, by norm_num, by decide, ?_⟩
  rw [A033677_385]
  decide
private theorem A033677_386 : OMA.S_oeis_a090680.A033677 386 = 193 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 386 ∧ 386 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 193 ∈ s)
  · have hne : s.Nonempty := ⟨193, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 386 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 386 → (t ∣ 386 ∧ 386 ≤ t * t) → 193 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_386 :
    ∃ p : ℕ, p.Prime ∧ 386 < p ∧ p < 386 + OMA.S_oeis_a090680.A033677 386 := by
  refine ⟨389, by norm_num, by decide, ?_⟩
  rw [A033677_386]
  decide
private theorem A033677_387 : OMA.S_oeis_a090680.A033677 387 = 43 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 387 ∧ 387 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 43 ∈ s)
  · have hne : s.Nonempty := ⟨43, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 387 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 387 → (t ∣ 387 ∧ 387 ≤ t * t) → 43 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_387 :
    ∃ p : ℕ, p.Prime ∧ 387 < p ∧ p < 387 + OMA.S_oeis_a090680.A033677 387 := by
  refine ⟨389, by norm_num, by decide, ?_⟩
  rw [A033677_387]
  decide
private theorem A033677_388 : OMA.S_oeis_a090680.A033677 388 = 97 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 388 ∧ 388 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 97 ∈ s)
  · have hne : s.Nonempty := ⟨97, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 388 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 388 → (t ∣ 388 ∧ 388 ≤ t * t) → 97 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_388 :
    ∃ p : ℕ, p.Prime ∧ 388 < p ∧ p < 388 + OMA.S_oeis_a090680.A033677 388 := by
  refine ⟨389, by norm_num, by decide, ?_⟩
  rw [A033677_388]
  decide
private theorem A033677_389 : OMA.S_oeis_a090680.A033677 389 = 389 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 389 ∧ 389 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 389 ∈ s)
  · have hne : s.Nonempty := ⟨389, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 389 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 389 → (t ∣ 389 ∧ 389 ≤ t * t) → 389 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_389 :
    ∃ p : ℕ, p.Prime ∧ 389 < p ∧ p < 389 + OMA.S_oeis_a090680.A033677 389 := by
  refine ⟨397, by norm_num, by decide, ?_⟩
  rw [A033677_389]
  decide
private theorem A033677_390 : OMA.S_oeis_a090680.A033677 390 = 26 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 390 ∧ 390 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 26 ∈ s)
  · have hne : s.Nonempty := ⟨26, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 390 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 390 → (t ∣ 390 ∧ 390 ≤ t * t) → 26 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_390 :
    ∃ p : ℕ, p.Prime ∧ 390 < p ∧ p < 390 + OMA.S_oeis_a090680.A033677 390 := by
  refine ⟨397, by norm_num, by decide, ?_⟩
  rw [A033677_390]
  decide
private theorem A033677_391 : OMA.S_oeis_a090680.A033677 391 = 23 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 391 ∧ 391 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 23 ∈ s)
  · have hne : s.Nonempty := ⟨23, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 391 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 391 → (t ∣ 391 ∧ 391 ≤ t * t) → 23 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_391 :
    ∃ p : ℕ, p.Prime ∧ 391 < p ∧ p < 391 + OMA.S_oeis_a090680.A033677 391 := by
  refine ⟨397, by norm_num, by decide, ?_⟩
  rw [A033677_391]
  decide
private theorem A033677_392 : OMA.S_oeis_a090680.A033677 392 = 28 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 392 ∧ 392 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 28 ∈ s)
  · have hne : s.Nonempty := ⟨28, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 392 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 392 → (t ∣ 392 ∧ 392 ≤ t * t) → 28 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_392 :
    ∃ p : ℕ, p.Prime ∧ 392 < p ∧ p < 392 + OMA.S_oeis_a090680.A033677 392 := by
  refine ⟨397, by norm_num, by decide, ?_⟩
  rw [A033677_392]
  decide
private theorem A033677_393 : OMA.S_oeis_a090680.A033677 393 = 131 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 393 ∧ 393 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 131 ∈ s)
  · have hne : s.Nonempty := ⟨131, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 393 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 393 → (t ∣ 393 ∧ 393 ≤ t * t) → 131 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_393 :
    ∃ p : ℕ, p.Prime ∧ 393 < p ∧ p < 393 + OMA.S_oeis_a090680.A033677 393 := by
  refine ⟨397, by norm_num, by decide, ?_⟩
  rw [A033677_393]
  decide
private theorem A033677_394 : OMA.S_oeis_a090680.A033677 394 = 197 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 394 ∧ 394 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 197 ∈ s)
  · have hne : s.Nonempty := ⟨197, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 394 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 394 → (t ∣ 394 ∧ 394 ≤ t * t) → 197 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_394 :
    ∃ p : ℕ, p.Prime ∧ 394 < p ∧ p < 394 + OMA.S_oeis_a090680.A033677 394 := by
  refine ⟨397, by norm_num, by decide, ?_⟩
  rw [A033677_394]
  decide
private theorem A033677_395 : OMA.S_oeis_a090680.A033677 395 = 79 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 395 ∧ 395 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 79 ∈ s)
  · have hne : s.Nonempty := ⟨79, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 395 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 395 → (t ∣ 395 ∧ 395 ≤ t * t) → 79 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_395 :
    ∃ p : ℕ, p.Prime ∧ 395 < p ∧ p < 395 + OMA.S_oeis_a090680.A033677 395 := by
  refine ⟨397, by norm_num, by decide, ?_⟩
  rw [A033677_395]
  decide
private theorem A033677_396 : OMA.S_oeis_a090680.A033677 396 = 22 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 396 ∧ 396 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 22 ∈ s)
  · have hne : s.Nonempty := ⟨22, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 396 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 396 → (t ∣ 396 ∧ 396 ≤ t * t) → 22 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_396 :
    ∃ p : ℕ, p.Prime ∧ 396 < p ∧ p < 396 + OMA.S_oeis_a090680.A033677 396 := by
  refine ⟨397, by norm_num, by decide, ?_⟩
  rw [A033677_396]
  decide
private theorem A033677_397 : OMA.S_oeis_a090680.A033677 397 = 397 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 397 ∧ 397 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 397 ∈ s)
  · have hne : s.Nonempty := ⟨397, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 397 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 397 → (t ∣ 397 ∧ 397 ≤ t * t) → 397 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_397 :
    ∃ p : ℕ, p.Prime ∧ 397 < p ∧ p < 397 + OMA.S_oeis_a090680.A033677 397 := by
  refine ⟨401, by norm_num, by decide, ?_⟩
  rw [A033677_397]
  decide
private theorem A033677_398 : OMA.S_oeis_a090680.A033677 398 = 199 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 398 ∧ 398 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 199 ∈ s)
  · have hne : s.Nonempty := ⟨199, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 398 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 398 → (t ∣ 398 ∧ 398 ≤ t * t) → 199 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_398 :
    ∃ p : ℕ, p.Prime ∧ 398 < p ∧ p < 398 + OMA.S_oeis_a090680.A033677 398 := by
  refine ⟨401, by norm_num, by decide, ?_⟩
  rw [A033677_398]
  decide
private theorem A033677_399 : OMA.S_oeis_a090680.A033677 399 = 21 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 399 ∧ 399 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 21 ∈ s)
  · have hne : s.Nonempty := ⟨21, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 399 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 399 → (t ∣ 399 ∧ 399 ≤ t * t) → 21 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_399 :
    ∃ p : ℕ, p.Prime ∧ 399 < p ∧ p < 399 + OMA.S_oeis_a090680.A033677 399 := by
  refine ⟨401, by norm_num, by decide, ?_⟩
  rw [A033677_399]
  decide
private theorem A033677_400 : OMA.S_oeis_a090680.A033677 400 = 20 := by
  unfold OMA.S_oeis_a090680.A033677
  set s := {t : ℕ | t ∣ 400 ∧ 400 ≤ t * t}
  apply le_antisymm
  · exact Nat.sInf_le (by decide : 20 ∈ s)
  · have hne : s.Nonempty := ⟨20, by decide⟩
    refine le_csInf hne ?_
    intro m hm
    have hmle : m ≤ 400 := Nat.le_of_dvd (by decide) hm.1
    have hbound : ∀ t : ℕ, t ≤ 400 → (t ∣ 400 ∧ 400 ≤ t * t) → 20 ≤ t := by
      set_option maxRecDepth 1000000 in decide
    exact hbound m hmle hm
private theorem exists_400 :
    ∃ p : ℕ, p.Prime ∧ 400 < p ∧ p < 400 + OMA.S_oeis_a090680.A033677 400 := by
  refine ⟨401, by norm_num, by decide, ?_⟩
  rw [A033677_400]
  decide
private theorem exists_block_251_270 (n : ℕ) (hlo : 251 ≤ n) (hhi : n ≤ 270) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n := by
  interval_cases n
  · exact exists_251
  · exact exists_252
  · exact exists_253
  · exact exists_254
  · exact exists_255
  · exact exists_256
  · exact exists_257
  · exact exists_258
  · exact exists_259
  · exact exists_260
  · exact exists_261
  · exact exists_262
  · exact exists_263
  · exact exists_264
  · exact exists_265
  · exact exists_266
  · exact exists_267
  · exact exists_268
  · exact exists_269
  · exact exists_270
private theorem exists_block_271_290 (n : ℕ) (hlo : 271 ≤ n) (hhi : n ≤ 290) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n := by
  interval_cases n
  · exact exists_271
  · exact exists_272
  · exact exists_273
  · exact exists_274
  · exact exists_275
  · exact exists_276
  · exact exists_277
  · exact exists_278
  · exact exists_279
  · exact exists_280
  · exact exists_281
  · exact exists_282
  · exact exists_283
  · exact exists_284
  · exact exists_285
  · exact exists_286
  · exact exists_287
  · exact exists_288
  · exact exists_289
  · exact exists_290
private theorem exists_block_291_310 (n : ℕ) (hlo : 291 ≤ n) (hhi : n ≤ 310) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n := by
  interval_cases n
  · exact exists_291
  · exact exists_292
  · exact exists_293
  · exact exists_294
  · exact exists_295
  · exact exists_296
  · exact exists_297
  · exact exists_298
  · exact exists_299
  · exact exists_300
  · exact exists_301
  · exact exists_302
  · exact exists_303
  · exact exists_304
  · exact exists_305
  · exact exists_306
  · exact exists_307
  · exact exists_308
  · exact exists_309
  · exact exists_310
private theorem exists_block_311_330 (n : ℕ) (hlo : 311 ≤ n) (hhi : n ≤ 330) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n := by
  interval_cases n
  · exact exists_311
  · exact exists_312
  · exact exists_313
  · exact exists_314
  · exact exists_315
  · exact exists_316
  · exact exists_317
  · exact exists_318
  · exact exists_319
  · exact exists_320
  · exact exists_321
  · exact exists_322
  · exact exists_323
  · exact exists_324
  · exact exists_325
  · exact exists_326
  · exact exists_327
  · exact exists_328
  · exact exists_329
  · exact exists_330
private theorem exists_block_331_350 (n : ℕ) (hlo : 331 ≤ n) (hhi : n ≤ 350) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n := by
  interval_cases n
  · exact exists_331
  · exact exists_332
  · exact exists_333
  · exact exists_334
  · exact exists_335
  · exact exists_336
  · exact exists_337
  · exact exists_338
  · exact exists_339
  · exact exists_340
  · exact exists_341
  · exact exists_342
  · exact exists_343
  · exact exists_344
  · exact exists_345
  · exact exists_346
  · exact exists_347
  · exact exists_348
  · exact exists_349
  · exact exists_350
private theorem exists_block_351_370 (n : ℕ) (hlo : 351 ≤ n) (hhi : n ≤ 370) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n := by
  interval_cases n
  · exact exists_351
  · exact exists_352
  · exact exists_353
  · exact exists_354
  · exact exists_355
  · exact exists_356
  · exact exists_357
  · exact exists_358
  · exact exists_359
  · exact exists_360
  · exact exists_361
  · exact exists_362
  · exact exists_363
  · exact exists_364
  · exact exists_365
  · exact exists_366
  · exact exists_367
  · exact exists_368
  · exact exists_369
  · exact exists_370
private theorem exists_block_371_390 (n : ℕ) (hlo : 371 ≤ n) (hhi : n ≤ 390) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n := by
  interval_cases n
  · exact exists_371
  · exact exists_372
  · exact exists_373
  · exact exists_374
  · exact exists_375
  · exact exists_376
  · exact exists_377
  · exact exists_378
  · exact exists_379
  · exact exists_380
  · exact exists_381
  · exact exists_382
  · exact exists_383
  · exact exists_384
  · exact exists_385
  · exact exists_386
  · exact exists_387
  · exact exists_388
  · exact exists_389
  · exact exists_390
private theorem exists_block_391_400 (n : ℕ) (hlo : 391 ≤ n) (hhi : n ≤ 400) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n := by
  interval_cases n
  · exact exists_391
  · exact exists_392
  · exact exists_393
  · exact exists_394
  · exact exists_395
  · exact exists_396
  · exact exists_397
  · exact exists_398
  · exact exists_399
  · exact exists_400

private theorem exists_of_range (n : ℕ) (hn : 250 < n) (hN : n ≤ 400) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n := by
  rcases Nat.lt_or_ge n 271 with h271 | h271
  · exact exists_block_251_270 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h271)
  rcases Nat.lt_or_ge n 291 with h291 | h291
  · exact exists_block_271_290 n h271 (Nat.lt_succ_iff.mp h291)
  rcases Nat.lt_or_ge n 311 with h311 | h311
  · exact exists_block_291_310 n h291 (Nat.lt_succ_iff.mp h311)
  rcases Nat.lt_or_ge n 331 with h331 | h331
  · exact exists_block_311_330 n h311 (Nat.lt_succ_iff.mp h331)
  rcases Nat.lt_or_ge n 351 with h351 | h351
  · exact exists_block_331_350 n h331 (Nat.lt_succ_iff.mp h351)
  rcases Nat.lt_or_ge n 371 with h371 | h371
  · exact exists_block_351_370 n h351 (Nat.lt_succ_iff.mp h371)
  rcases Nat.lt_or_ge n 391 with h391 | h391
  · exact exists_block_371_390 n h371 (Nat.lt_succ_iff.mp h391)
  exact exists_block_391_400 n h391 hN

def H1 : Prop :=
  ∀ n : ℕ, 250 < n → n ≤ 400 →
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n

def H2 : Prop :=
  ∀ n : ℕ, 400 < n →
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a090680_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 400 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a090680_R1_H2_R1_H2_R1
