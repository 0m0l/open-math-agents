import OMAReductions.R_oeis_a037084_R1

/-!
Credit: @kimihiro64
The sixth iterate of 16t+5 is twice 27t+7. Powers-of-two multiples
of listed cycle members therefore yield explicit families for each cycle.
-/

namespace OMA.R_oeis_a037084_R1_H2_R1

open OMA.S_oeis_a037084 (step inCycle)
open OMA.R_oeis_a037084_R1 (s_even s_odd)

private theorem six_steps (t : ℕ) : (step^[6]) (16*t+5) = 2*(27*t+7) := by
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [s_odd (x := 16*t+5) (by omega), show 3*(16*t+5)-1=48*t+14 by omega]
  rw [s_even (x := 48*t+14) (by omega), show (48*t+14)/2=24*t+7 by omega]
  rw [s_odd (x := 24*t+7) (by omega), show 3*(24*t+7)-1=72*t+20 by omega]
  rw [s_even (x := 72*t+20) (by omega), show (72*t+20)/2=36*t+10 by omega]
  rw [s_even (x := 36*t+10) (by omega), show (36*t+10)/2=18*t+5 by omega]
  rw [s_odd (x := 18*t+5) (by omega)]
  omega

private theorem pow_down_mul (e y : ℕ) : (step^[e]) (2^e*y) = y := by
  induction e with
  | zero => simp
  | succ e ih =>
    have h : step (2^(e+1)*y) = 2^e*y := by
      have he : 2^(e+1)*y = 2*(2^e*y) := by rw [pow_succ', mul_assoc]
      rw [he, s_even (by omega)]
      omega
    rw [Function.iterate_succ_apply, h]
    exact ih

/-- A power-of-two multiple after the fixed initial segment reaches its odd core. -/
theorem reaches_of_scaled (t e y : ℕ) (h : 27*t+7 = 2^e*y) :
    (step^[e+1+6]) (16*t+5) = y := by
  rw [Function.iterate_add_apply, six_steps, h]
  simpa only [pow_succ', mul_assoc] using pow_down_mul (e+1) y

/-- An explicit infinite family in this branch reaching 1. -/
theorem family_one (m : ℕ) :
    (step^[18*m+16+1+6]) (16*((2^(18*m+16))/27)+5) = 1 := by
  apply reaches_of_scaled
  have h : (2^18 : ℕ) ≡ 1 [MOD 27] := by decide
  have h' : (2^16 : ℕ) ≡ 7 [MOD 27] := by decide
  have hp := (h.pow m).mul h'
  rw [← pow_mul, ← pow_add, one_pow, one_mul] at hp
  have hr : 2^(18*m+16) % 27 = 7 := hp
  omega

/-- A family reaching a specified cycle member in residue 7 modulo 27. -/
theorem family_residue (m y : ℕ) (hy : y % 27 = 7) :
    (step^[18*m+1+6]) (16*((2^(18*m)*y)/27)+5) = y := by
  apply reaches_of_scaled
  have h : (2^18 : ℕ) ≡ 1 [MOD 27] := by decide
  have hh : y ≡ 7 [MOD 27] := hy
  have hp := (h.pow m).mul hh
  rw [← pow_mul, one_pow, one_mul] at hp
  have hr : (2^(18*m)*y) % 27 = 7 := hp
  omega

/-- The same construction reaches both nontrivial listed cycles. -/
theorem families_two_three (m : ℕ) :
    (step^[18*m+1+6]) (16*((2^(18*m)*7)/27)+5) = 7 ∧
    (step^[18*m+1+6]) (16*((2^(18*m)*61)/27)+5) = 61 :=
  ⟨family_residue m 7 (by decide), family_residue m 61 (by decide)⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
/-- The first 129 starts in the branch, through 2053. -/
theorem verified_prefix (t : ℕ) (ht : t ≤ 128) :
    ∃ k : ℕ, inCycle ((step^[k]) (16*t+5)) := by
  interval_cases t
  · exact ⟨0, by unfold inCycle; decide⟩
  · exact ⟨6, by unfold inCycle; decide⟩
  · exact ⟨0, by unfold inCycle; decide⟩
  · exact ⟨15, by unfold inCycle; decide⟩
  · exact ⟨18, by unfold inCycle; decide⟩
  · exact ⟨26, by unfold inCycle; decide⟩
  · exact ⟨34, by unfold inCycle; decide⟩
  · exact ⟨18, by unfold inCycle; decide⟩
  · exact ⟨29, by unfold inCycle; decide⟩
  · exact ⟨24, by unfold inCycle; decide⟩
  · exact ⟨34, by unfold inCycle; decide⟩
  · exact ⟨14, by unfold inCycle; decide⟩
  · exact ⟨17, by unfold inCycle; decide⟩
  · exact ⟨15, by unfold inCycle; decide⟩
  · exact ⟨81, by unfold inCycle; decide⟩
  · exact ⟨25, by unfold inCycle; decide⟩
  · exact ⟨45, by unfold inCycle; decide⟩
  · exact ⟨27, by unfold inCycle; decide⟩
  · exact ⟨40, by unfold inCycle; decide⟩
  · exact ⟨46, by unfold inCycle; decide⟩
  · exact ⟨28, by unfold inCycle; decide⟩
  · exact ⟨33, by unfold inCycle; decide⟩
  · exact ⟨30, by unfold inCycle; decide⟩
  · exact ⟨23, by unfold inCycle; decide⟩
  · exact ⟨18, by unfold inCycle; decide⟩
  · exact ⟨41, by unfold inCycle; decide⟩
  · exact ⟨23, by unfold inCycle; decide⟩
  · exact ⟨13, by unfold inCycle; decide⟩
  · exact ⟨20, by unfold inCycle; decide⟩
  · exact ⟨13, by unfold inCycle; decide⟩
  · exact ⟨57, by unfold inCycle; decide⟩
  · exact ⟨26, by unfold inCycle; decide⟩
  · exact ⟨39, by unfold inCycle; decide⟩
  · exact ⟨37, by unfold inCycle; decide⟩
  · exact ⟨52, by unfold inCycle; decide⟩
  · exact ⟨44, by unfold inCycle; decide⟩
  · exact ⟨34, by unfold inCycle; decide⟩
  · exact ⟨57, by unfold inCycle; decide⟩
  · exact ⟨47, by unfold inCycle; decide⟩
  · exact ⟨39, by unfold inCycle; decide⟩
  · exact ⟨98, by unfold inCycle; decide⟩
  · exact ⟨29, by unfold inCycle; decide⟩
  · exact ⟨111, by unfold inCycle; decide⟩
  · exact ⟨18, by unfold inCycle; decide⟩
  · exact ⟨16, by unfold inCycle; decide⟩
  · exact ⟨93, by unfold inCycle; decide⟩
  · exact ⟨60, by unfold inCycle; decide⟩
  · exact ⟨22, by unfold inCycle; decide⟩
  · exact ⟨75, by unfold inCycle; decide⟩
  · exact ⟨42, by unfold inCycle; decide⟩
  · exact ⟨26, by unfold inCycle; decide⟩
  · exact ⟨50, by unfold inCycle; decide⟩
  · exact ⟨73, by unfold inCycle; decide⟩
  · exact ⟨50, by unfold inCycle; decide⟩
  · exact ⟨70, by unfold inCycle; decide⟩
  · exact ⟨32, by unfold inCycle; decide⟩
  · exact ⟨21, by unfold inCycle; decide⟩
  · exact ⟨83, by unfold inCycle; decide⟩
  · exact ⟨45, by unfold inCycle; decide⟩
  · exact ⟨12, by unfold inCycle; decide⟩
  · exact ⟨96, by unfold inCycle; decide⟩
  · exact ⟨27, by unfold inCycle; decide⟩
  · exact ⟨32, by unfold inCycle; decide⟩
  · exact ⟨16, by unfold inCycle; decide⟩
  · exact ⟨71, by unfold inCycle; decide⟩
  · exact ⟨40, by unfold inCycle; decide⟩
  · exact ⟨63, by unfold inCycle; decide⟩
  · exact ⟨40, by unfold inCycle; decide⟩
  · exact ⟨53, by unfold inCycle; decide⟩
  · exact ⟨35, by unfold inCycle; decide⟩
  · exact ⟨20, by unfold inCycle; decide⟩
  · exact ⟨104, by unfold inCycle; decide⟩
  · exact ⟨66, by unfold inCycle; decide⟩
  · exact ⟨27, by unfold inCycle; decide⟩
  · exact ⟨58, by unfold inCycle; decide⟩
  · exact ⟨35, by unfold inCycle; decide⟩
  · exact ⟨48, by unfold inCycle; decide⟩
  · exact ⟨55, by unfold inCycle; decide⟩
  · exact ⟨68, by unfold inCycle; decide⟩
  · exact ⟨37, by unfold inCycle; decide⟩
  · exact ⟨61, by unfold inCycle; decide⟩
  · exact ⟨61, by unfold inCycle; decide⟩
  · exact ⟨66, by unfold inCycle; decide⟩
  · exact ⟨35, by unfold inCycle; decide⟩
  · exact ⟨61, by unfold inCycle; decide⟩
  · exact ⟨74, by unfold inCycle; decide⟩
  · exact ⟨74, by unfold inCycle; decide⟩
  · exact ⟨25, by unfold inCycle; decide⟩
  · exact ⟨35, by unfold inCycle; decide⟩
  · exact ⟨43, by unfold inCycle; decide⟩
  · exact ⟨56, by unfold inCycle; decide⟩
  · exact ⟨25, by unfold inCycle; decide⟩
  · exact ⟨32, by unfold inCycle; decide⟩
  · exact ⟨25, by unfold inCycle; decide⟩
  · exact ⟨45, by unfold inCycle; decide⟩
  · exact ⟨30, by unfold inCycle; decide⟩
  · exact ⟨38, by unfold inCycle; decide⟩
  · exact ⟨45, by unfold inCycle; decide⟩
  · exact ⟨38, by unfold inCycle; decide⟩
  · exact ⟨30, by unfold inCycle; decide⟩
  · exact ⟨120, by unfold inCycle; decide⟩
  · exact ⟨89, by unfold inCycle; decide⟩
  · exact ⟨82, by unfold inCycle; decide⟩
  · exact ⟨51, by unfold inCycle; decide⟩
  · exact ⟨43, by unfold inCycle; decide⟩
  · exact ⟨49, by unfold inCycle; decide⟩
  · exact ⟨51, by unfold inCycle; decide⟩
  · exact ⟨25, by unfold inCycle; decide⟩
  · exact ⟨33, by unfold inCycle; decide⟩
  · exact ⟨40, by unfold inCycle; decide⟩
  · exact ⟨56, by unfold inCycle; decide⟩
  · exact ⟨33, by unfold inCycle; decide⟩
  · exact ⟨69, by unfold inCycle; decide⟩
  · exact ⟨115, by unfold inCycle; decide⟩
  · exact ⟨77, by unfold inCycle; decide⟩
  · exact ⟨28, by unfold inCycle; decide⟩
  · exact ⟨69, by unfold inCycle; decide⟩
  · exact ⟨38, by unfold inCycle; decide⟩
  · exact ⟨44, by unfold inCycle; decide⟩
  · exact ⟨35, by unfold inCycle; decide⟩
  · exact ⟨59, by unfold inCycle; decide⟩
  · exact ⟨90, by unfold inCycle; decide⟩
  · exact ⟨59, by unfold inCycle; decide⟩
  · exact ⟨20, by unfold inCycle; decide⟩
  · exact ⟨51, by unfold inCycle; decide⟩
  · exact ⟨51, by unfold inCycle; decide⟩
  · exact ⟨64, by unfold inCycle; decide⟩
  · exact ⟨33, by unfold inCycle; decide⟩
  · exact ⟨41, by unfold inCycle; decide⟩

/-- Larger even parameters without a listed-cycle multiple. -/
def H1 : Prop := ∀ t : ℕ, 128 < t → t % 2 = 0 →
    (∀ e y : ℕ, inCycle y → 27*t+7 ≠ 2^e*y) →
    ∃ k : ℕ, inCycle ((step^[k]) (16*t+5))

/-- Larger odd parameters without a listed-cycle multiple. -/
def H2 : Prop := ∀ t : ℕ, 128 < t → t % 2 = 1 →
    (∀ e y : ℕ, inCycle y → 27*t+7 ≠ 2^e*y) →
    ∃ k : ℕ, inCycle ((step^[k]) (16*t+5))

theorem main : H1 → H2 → OMA.R_oeis_a037084_R1.H2 := by
  classical
  intro h1 h2 x hx h16
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, x = 16*t+5 := ⟨x/16, by omega⟩
  by_cases ht : t ≤ 128
  · exact verified_prefix t ht
  · by_cases h : ∃ e y : ℕ, inCycle y ∧ 27*t+7 = 2^e*y
    · obtain ⟨e, y, hy, he⟩ := h
      exact ⟨e+1+6, by rw [reaches_of_scaled t e y he]; exact hy⟩
    · have hn : ∀ e y : ℕ, inCycle y → 27*t+7 ≠ 2^e*y :=
        fun e y hy he => h ⟨e, y, hy, he⟩
      rcases Nat.mod_two_eq_zero_or_one t with he | he
      · exact h1 t (by omega) he hn
      · exact h2 t (by omega) he hn

end OMA.R_oeis_a037084_R1_H2_R1
