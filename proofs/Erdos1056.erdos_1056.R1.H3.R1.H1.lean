import OMAReductions.R_Erdos1056_erdos_1056_R1_H3_R1
import Mathlib

namespace OMA.E1056Certificate
open Finset

def intervalMod (p a len : ℕ) : ℕ :=
  if h0 : len = 0 then 1 % p else
  if _h1 : len = 1 then a % p else
    (intervalMod p a (len / 2) *
      intervalMod p (a + len / 2) (len - len / 2)) % p
termination_by len
decreasing_by all_goals omega

theorem intervalMod_eq (p a len : ℕ) :
    intervalMod p a len = (∏ i ∈ Ico a (a+len), i) % p := by
  induction len using Nat.strong_induction_on generalizing a with
  | h len ih =>
    rw [intervalMod]
    split_ifs with h0 h1
    · simp [h0]
    · simp [h1]
    · rw [ih (len / 2) (by omega), ih (len-len/2) (by omega)]
      have he : a + len/2 + (len-len/2) = a+len := by omega
      rw [he, ← Nat.mul_mod]
      rw [Finset.prod_Ico_consecutive _ (by omega : a ≤ a+len/2) (by omega : a+len/2 ≤ a+len)]

def boundaries : Fin 13 → ℕ :=
  ![1, 2, 3925, 7292, 7428, 18520, 24932, 26082, 27232, 33644, 44736, 44872, 52162]

theorem boundaries_strictMono : StrictMono boundaries := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem modular_certificates : ∀ i : Fin 12,
    intervalMod 52163 (boundaries i.castSucc)
      (boundaries i.succ - boundaries i.castSucc) = 1 := by
  decide +kernel

theorem interval_products : ∀ i : Fin 12,
    (∏ j ∈ Ico (boundaries i.castSucc) (boundaries i.succ), j) ≡ 1 [MOD 52163] := by
  intro i
  have := boundaries_strictMono (show i.castSucc < i.succ from Nat.lt_succ_self i.val)
  have cert := modular_certificates i
  rwa [intervalMod_eq, Nat.add_sub_cancel' this.le] at cert

theorem exists_prefix (k : ℕ) (hk : k ≤ 12) :
    ∃ b : Fin (k+1) → ℕ, StrictMono b ∧
      ∀ i : Fin k, (∏ j ∈ Ico (b i.castSucc) (b (i.castSucc+1)), j) ≡ 1 [MOD 52163] :=
  ⟨fun i => boundaries ⟨i, by omega⟩, fun _ _ h => boundaries_strictMono h, fun i => by
    simp only [Fin.val_add_one_of_lt (show i.castSucc < Fin.last k from i.isLt)]
    exact interval_products ⟨i, by omega⟩⟩

end OMA.E1056Certificate

-- An independent balanced modular-product certificate for the published boundaries.
-- Credit: @simondev-yt-bot
theorem OMA.solution : OMA.R_Erdos1056_erdos_1056_R1_H3_R1.H1 := by
  intro k _hklo hk
  obtain ⟨b, hb, hi⟩ := OMA.E1056Certificate.exists_prefix k hk
  exact ⟨52163, by norm_num, b, hb, hi⟩
