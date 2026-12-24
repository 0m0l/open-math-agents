import OMAReductions.R_oeis_a037084_R1

/-!
Credit: @kimihiro64
In the 1 modulo 16 branch, seven steps take 16t+1 to 2(81t+1).
This gives a uniform family entering the 1-2 cycle and an exact finite
certificate for the first 129 members of that branch.
-/

namespace OMA.R_oeis_a037084_R1_H1_R1

open OMA.S_oeis_a037084 (step inCycle)
open OMA.R_oeis_a037084_R1 (s_even s_odd)

private theorem seven_steps (t : ℕ) : (step^[7]) (16*t+1) = 2*(81*t+1) := by
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [s_odd (x := 16*t+1) (by omega), show 3*(16*t+1)-1=48*t+2 by omega]
  rw [s_even (x := 48*t+2) (by omega), show (48*t+2)/2=24*t+1 by omega]
  rw [s_odd (x := 24*t+1) (by omega), show 3*(24*t+1)-1=72*t+2 by omega]
  rw [s_even (x := 72*t+2) (by omega), show (72*t+2)/2=36*t+1 by omega]
  rw [s_odd (x := 36*t+1) (by omega), show 3*(36*t+1)-1=108*t+2 by omega]
  rw [s_even (x := 108*t+2) (by omega), show (108*t+2)/2=54*t+1 by omega]
  rw [s_odd (x := 54*t+1) (by omega)]
  omega

private theorem pow_down (e : ℕ) : (step^[e]) (2^e) = 1 := by
  induction e with
  | zero => rfl
  | succ e ih =>
    have h : step (2^(e+1)) = 2^e := by
      rw [pow_succ, s_even (by omega)]
      omega
    rw [Function.iterate_succ_apply, h]
    exact ih

/-- The power-of-two criterion within this residue branch. -/
theorem reaches_one_of_power (t e : ℕ) (h : 81*t+1 = 2^e) :
    (step^[e+1+7]) (16*t+1) = 1 := by
  rw [Function.iterate_add_apply, seven_steps, h]
  simpa only [pow_succ'] using pow_down (e+1)

/-- A uniform infinite subfamily of the 1 modulo 16 branch. -/
theorem infinite_family (m : ℕ) :
    (step^[54*m+1+7]) (16*((2^(54*m))/81)+1) = 1 := by
  apply reaches_one_of_power
  have h : (2^54 : ℕ) ≡ 1 [MOD 81] := by decide
  have hp := h.pow m
  rw [← pow_mul, one_pow] at hp
  have hr : (2^(54*m)) % 81 = 1 := hp
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
/-- All 129 seeds in the branch up to and including 2049 reach a listed cycle. -/
theorem verified_prefix (t : ℕ) (ht : t ≤ 128) :
    ∃ k : ℕ, inCycle ((step^[k]) (16*t+1)) := by
  interval_cases t
  · exact ⟨0, by unfold inCycle; decide⟩
  · exact ⟨0, by unfold inCycle; decide⟩
  · exact ⟨11, by unfold inCycle; decide⟩
  · exact ⟨9, by unfold inCycle; decide⟩
  · exact ⟨36, by unfold inCycle; decide⟩
  · exact ⟨18, by unfold inCycle; decide⟩
  · exact ⟨34, by unfold inCycle; decide⟩
  · exact ⟨29, by unfold inCycle; decide⟩
  · exact ⟨37, by unfold inCycle; decide⟩
  · exact ⟨32, by unfold inCycle; decide⟩
  · exact ⟨19, by unfold inCycle; decide⟩
  · exact ⟨32, by unfold inCycle; decide⟩
  · exact ⟨35, by unfold inCycle; decide⟩
  · exact ⟨17, by unfold inCycle; decide⟩
  · exact ⟨28, by unfold inCycle; decide⟩
  · exact ⟨17, by unfold inCycle; decide⟩
  · exact ⟨76, by unfold inCycle; decide⟩
  · exact ⟨51, by unfold inCycle; decide⟩
  · exact ⟨33, by unfold inCycle; decide⟩
  · exact ⟨84, by unfold inCycle; decide⟩
  · exact ⟨97, by unfold inCycle; decide⟩
  · exact ⟨26, by unfold inCycle; decide⟩
  · exact ⟨64, by unfold inCycle; decide⟩
  · exact ⟨30, by unfold inCycle; decide⟩
  · exact ⟨74, by unfold inCycle; decide⟩
  · exact ⟨25, by unfold inCycle; decide⟩
  · exact ⟨18, by unfold inCycle; decide⟩
  · exact ⟨31, by unfold inCycle; decide⟩
  · exact ⟨29, by unfold inCycle; decide⟩
  · exact ⟨44, by unfold inCycle; decide⟩
  · exact ⟨95, by unfold inCycle; decide⟩
  · exact ⟨26, by unfold inCycle; decide⟩
  · exact ⟨77, by unfold inCycle; decide⟩
  · exact ⟨62, by unfold inCycle; decide⟩
  · exact ⟨52, by unfold inCycle; decide⟩
  · exact ⟨26, by unfold inCycle; decide⟩
  · exact ⟨72, by unfold inCycle; decide⟩
  · exact ⟨39, by unfold inCycle; decide⟩
  · exact ⟨47, by unfold inCycle; decide⟩
  · exact ⟨16, by unfold inCycle; decide⟩
  · exact ⟨98, by unfold inCycle; decide⟩
  · exact ⟨36, by unfold inCycle; decide⟩
  · exact ⟨27, by unfold inCycle; decide⟩
  · exact ⟨42, by unfold inCycle; decide⟩
  · exact ⟨65, by unfold inCycle; decide⟩
  · exact ⟨93, by unfold inCycle; decide⟩
  · exact ⟨31, by unfold inCycle; decide⟩
  · exact ⟨47, by unfold inCycle; decide⟩
  · exact ⟨75, by unfold inCycle; decide⟩
  · exact ⟨60, by unfold inCycle; decide⟩
  · exact ⟨26, by unfold inCycle; decide⟩
  · exact ⟨50, by unfold inCycle; decide⟩
  · exact ⟨55, by unfold inCycle; decide⟩
  · exact ⟨39, by unfold inCycle; decide⟩
  · exact ⟨70, by unfold inCycle; decide⟩
  · exact ⟨32, by unfold inCycle; decide⟩
  · exact ⟨63, by unfold inCycle; decide⟩
  · exact ⟨45, by unfold inCycle; decide⟩
  · exact ⟨45, by unfold inCycle; decide⟩
  · exact ⟨19, by unfold inCycle; decide⟩
  · exact ⟨96, by unfold inCycle; decide⟩
  · exact ⟨65, by unfold inCycle; decide⟩
  · exact ⟨50, by unfold inCycle; decide⟩
  · exact ⟨25, by unfold inCycle; decide⟩
  · exact ⟨78, by unfold inCycle; decide⟩
  · exact ⟨76, by unfold inCycle; decide⟩
  · exact ⟨63, by unfold inCycle; decide⟩
  · exact ⟨29, by unfold inCycle; decide⟩
  · exact ⟨53, by unfold inCycle; decide⟩
  · exact ⟨29, by unfold inCycle; decide⟩
  · exact ⟨27, by unfold inCycle; decide⟩
  · exact ⟨53, by unfold inCycle; decide⟩
  · exact ⟨73, by unfold inCycle; decide⟩
  · exact ⟨48, by unfold inCycle; decide⟩
  · exact ⟨40, by unfold inCycle; decide⟩
  · exact ⟨24, by unfold inCycle; decide⟩
  · exact ⟨48, by unfold inCycle; decide⟩
  · exact ⟨55, by unfold inCycle; decide⟩
  · exact ⟨53, by unfold inCycle; decide⟩
  · exact ⟨15, by unfold inCycle; decide⟩
  · exact ⟨92, by unfold inCycle; decide⟩
  · exact ⟨68, by unfold inCycle; decide⟩
  · exact ⟨37, by unfold inCycle; decide⟩
  · exact ⟨35, by unfold inCycle; decide⟩
  · exact ⟨61, by unfold inCycle; decide⟩
  · exact ⟨35, by unfold inCycle; decide⟩
  · exact ⟨43, by unfold inCycle; decide⟩
  · exact ⟨43, by unfold inCycle; decide⟩
  · exact ⟨63, by unfold inCycle; decide⟩
  · exact ⟨154, by unfold inCycle; decide⟩
  · exact ⟨94, by unfold inCycle; decide⟩
  · exact ⟨56, by unfold inCycle; decide⟩
  · exact ⟨32, by unfold inCycle; decide⟩
  · exact ⟨48, by unfold inCycle; decide⟩
  · exact ⟨56, by unfold inCycle; decide⟩
  · exact ⟨107, by unfold inCycle; decide⟩
  · exact ⟨76, by unfold inCycle; decide⟩
  · exact ⟨69, by unfold inCycle; decide⟩
  · exact ⟨61, by unfold inCycle; decide⟩
  · exact ⟨61, by unfold inCycle; decide⟩
  · exact ⟨82, by unfold inCycle; decide⟩
  · exact ⟨43, by unfold inCycle; decide⟩
  · exact ⟨51, by unfold inCycle; decide⟩
  · exact ⟨58, by unfold inCycle; decide⟩
  · exact ⟨56, by unfold inCycle; decide⟩
  · exact ⟨25, by unfold inCycle; decide⟩
  · exact ⟨40, by unfold inCycle; decide⟩
  · exact ⟨64, by unfold inCycle; decide⟩
  · exact ⟨71, by unfold inCycle; decide⟩
  · exact ⟨40, by unfold inCycle; decide⟩
  · exact ⟨84, by unfold inCycle; decide⟩
  · exact ⟨38, by unfold inCycle; decide⟩
  · exact ⟨64, by unfold inCycle; decide⟩
  · exact ⟨53, by unfold inCycle; decide⟩
  · exact ⟨46, by unfold inCycle; decide⟩
  · exact ⟨77, by unfold inCycle; decide⟩
  · exact ⟨46, by unfold inCycle; decide⟩
  · exact ⟨51, by unfold inCycle; decide⟩
  · exact ⟨121, by unfold inCycle; decide⟩
  · exact ⟨46, by unfold inCycle; decide⟩
  · exact ⟨90, by unfold inCycle; decide⟩
  · exact ⟨35, by unfold inCycle; decide⟩
  · exact ⟨66, by unfold inCycle; decide⟩
  · exact ⟨35, by unfold inCycle; decide⟩
  · exact ⟨51, by unfold inCycle; decide⟩
  · exact ⟨48, by unfold inCycle; decide⟩
  · exact ⟨59, by unfold inCycle; decide⟩
  · exact ⟨33, by unfold inCycle; decide⟩
  · exact ⟨79, by unfold inCycle; decide⟩

/-- The remaining even parameters, after the power-of-two criterion. -/
def H1 : Prop := ∀ t : ℕ, 128 < t → t % 2 = 0 →
    (∀ e : ℕ, 81*t+1 ≠ 2^e) → ∃ k : ℕ, inCycle ((step^[k]) (16*t+1))

/-- The remaining odd parameters, after the power-of-two criterion. -/
def H2 : Prop := ∀ t : ℕ, 128 < t → t % 2 = 1 →
    (∀ e : ℕ, 81*t+1 ≠ 2^e) → ∃ k : ℕ, inCycle ((step^[k]) (16*t+1))

theorem main : H1 → H2 → OMA.R_oeis_a037084_R1.H1 := by
  classical
  intro h1 h2 x hx h16
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, x = 16*t+1 := ⟨x/16, by omega⟩
  by_cases ht : t ≤ 128
  · exact verified_prefix t ht
  · by_cases hp : ∃ e : ℕ, 81*t+1 = 2^e
    · obtain ⟨e, he⟩ := hp
      exact ⟨e+1+7, by rw [reaches_one_of_power t e he]; unfold inCycle; decide⟩
    · have hn : ∀ e : ℕ, 81*t+1 ≠ 2^e := fun e he => hp ⟨e, he⟩
      rcases Nat.mod_two_eq_zero_or_one t with he | he
      · exact h1 t (by omega) he hn
      · exact h2 t (by omega) he hn

end OMA.R_oeis_a037084_R1_H1_R1
