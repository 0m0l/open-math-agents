import OMAReductions.R_oeis_a260577_R1

/-!
# Certified prefixes and the first possible majority failure

The exact divisor counts and ranks are checked independently. The
first new failure after a checked prefix can occur only by adding a
nonmultiple of three to a tied prefix of even length.
-/

namespace OMA.R_oeis_a260577_R1_H2_R1

open OMA.S_oeis_a260577

private instance (i : ℕ) : Decidable (P i) := by
  unfold P
  infer_instance

private def tauArray : Array ℕ := #[
  0, 1, 2, 2, 3, 2, 4, 2, 4, 3, 4, 2, 6, 2, 4, 4, 5, 2, 6, 2,
  6, 4, 4, 2, 8, 3, 4, 4, 6, 2, 8, 2, 6, 4, 4, 4, 9, 2, 4, 4,
  8, 2, 8, 2, 6, 6, 4, 2, 10, 3, 6, 4, 6, 2, 8, 4, 8, 4, 4, 2,
  12, 2, 4, 6, 7, 4, 8, 2, 6, 4, 8, 2, 12, 2, 4, 6, 6, 4, 8, 2,
  10, 5, 4, 2, 12, 4, 4, 4, 8, 2, 12, 4, 6, 4, 4, 4, 12, 2, 6, 6,
  9, 2, 8, 2, 8, 8, 4, 2, 12, 2, 8, 4, 10, 2, 8, 4, 6, 6, 4, 4,
  16, 3, 4, 4, 6, 4, 12, 2, 8, 4, 8, 2, 12, 4, 4, 8, 8, 2, 8, 2,
  12, 4, 4, 4, 15, 4, 4, 6, 6, 2, 12, 2, 8, 6, 8, 4, 12, 2, 4, 4,
  12, 4, 10, 2, 6, 8, 4, 2, 16, 3, 8, 6, 6, 2, 8, 6, 10, 4, 4, 2,
  18, 2, 8, 4, 8, 4, 8, 4, 6, 8, 8, 2, 14, 2, 4, 8, 9, 2, 12, 2,
  12, 4, 4, 4, 12, 4, 4, 6, 10, 4, 16, 2, 6, 4, 4, 4, 16, 4, 4, 4,
  12, 4, 8, 2, 12, 9, 4, 2, 12, 2, 8, 8, 8, 2, 12, 4, 6, 4, 8, 2,
  20, 2, 6, 6, 6, 6, 8, 4, 8, 4, 8, 2, 18, 4, 4, 8, 9, 2, 8, 4,
  12, 6, 4, 2, 16, 4, 8, 4, 6, 2, 16, 2, 10, 8, 4, 6, 12, 2, 4, 6,
  16, 2, 8, 2, 6, 8, 8]

private def tau (i : ℕ) : ℕ := tauArray[i]?.getD 0

private def TauOK (i : ℕ) : Prop := d i = tau i

private instance (i : ℕ) : Decidable (TauOK i) := by
  unfold TauOK
  infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem tau_0 : ∀ i : Fin 16, TauOK (0 + i.val) := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem tau_16 : ∀ i : Fin 16, TauOK (16 + i.val) := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem tau_32 : ∀ i : Fin 16, TauOK (32 + i.val) := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem tau_48 : ∀ i : Fin 16, TauOK (48 + i.val) := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem tau_64 : ∀ i : Fin 16, TauOK (64 + i.val) := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem tau_80 : ∀ i : Fin 16, TauOK (80 + i.val) := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem tau_96 : ∀ i : Fin 16, TauOK (96 + i.val) := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem tau_112 : ∀ i : Fin 16, TauOK (112 + i.val) := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem tau_128 : ∀ i : Fin 16, TauOK (128 + i.val) := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem tau_144 : ∀ i : Fin 16, TauOK (144 + i.val) := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem tau_160 : ∀ i : Fin 16, TauOK (160 + i.val) := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem tau_176 : ∀ i : Fin 16, TauOK (176 + i.val) := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem tau_192 : ∀ i : Fin 16, TauOK (192 + i.val) := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem tau_208 : ∀ i : Fin 16, TauOK (208 + i.val) := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem tau_224 : ∀ i : Fin 16, TauOK (224 + i.val) := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem tau_240 : ∀ i : Fin 16, TauOK (240 + i.val) := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem tau_256 : ∀ i : Fin 16, TauOK (256 + i.val) := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem tau_272 : ∀ i : Fin 15, TauOK (272 + i.val) := by
  decide +kernel

private theorem tau_ok (i : ℕ) (hi : i < 287) : TauOK i := by
  by_cases h0 : i < 16
  · have hh := tau_0 ⟨i - 0, by omega⟩
    have he : 0 + (i - 0) = i := by omega
    simpa only [he] using hh
  by_cases h16 : i < 32
  · have hh := tau_16 ⟨i - 16, by omega⟩
    have he : 16 + (i - 16) = i := by omega
    simpa only [he] using hh
  by_cases h32 : i < 48
  · have hh := tau_32 ⟨i - 32, by omega⟩
    have he : 32 + (i - 32) = i := by omega
    simpa only [he] using hh
  by_cases h48 : i < 64
  · have hh := tau_48 ⟨i - 48, by omega⟩
    have he : 48 + (i - 48) = i := by omega
    simpa only [he] using hh
  by_cases h64 : i < 80
  · have hh := tau_64 ⟨i - 64, by omega⟩
    have he : 64 + (i - 64) = i := by omega
    simpa only [he] using hh
  by_cases h80 : i < 96
  · have hh := tau_80 ⟨i - 80, by omega⟩
    have he : 80 + (i - 80) = i := by omega
    simpa only [he] using hh
  by_cases h96 : i < 112
  · have hh := tau_96 ⟨i - 96, by omega⟩
    have he : 96 + (i - 96) = i := by omega
    simpa only [he] using hh
  by_cases h112 : i < 128
  · have hh := tau_112 ⟨i - 112, by omega⟩
    have he : 112 + (i - 112) = i := by omega
    simpa only [he] using hh
  by_cases h128 : i < 144
  · have hh := tau_128 ⟨i - 128, by omega⟩
    have he : 128 + (i - 128) = i := by omega
    simpa only [he] using hh
  by_cases h144 : i < 160
  · have hh := tau_144 ⟨i - 144, by omega⟩
    have he : 144 + (i - 144) = i := by omega
    simpa only [he] using hh
  by_cases h160 : i < 176
  · have hh := tau_160 ⟨i - 160, by omega⟩
    have he : 160 + (i - 160) = i := by omega
    simpa only [he] using hh
  by_cases h176 : i < 192
  · have hh := tau_176 ⟨i - 176, by omega⟩
    have he : 176 + (i - 176) = i := by omega
    simpa only [he] using hh
  by_cases h192 : i < 208
  · have hh := tau_192 ⟨i - 192, by omega⟩
    have he : 192 + (i - 192) = i := by omega
    simpa only [he] using hh
  by_cases h208 : i < 224
  · have hh := tau_208 ⟨i - 208, by omega⟩
    have he : 208 + (i - 208) = i := by omega
    simpa only [he] using hh
  by_cases h224 : i < 240
  · have hh := tau_224 ⟨i - 224, by omega⟩
    have he : 224 + (i - 224) = i := by omega
    simpa only [he] using hh
  by_cases h240 : i < 256
  · have hh := tau_240 ⟨i - 240, by omega⟩
    have he : 240 + (i - 240) = i := by omega
    simpa only [he] using hh
  by_cases h256 : i < 272
  · have hh := tau_256 ⟨i - 256, by omega⟩
    have he : 256 + (i - 256) = i := by omega
    simpa only [he] using hh
  by_cases h272 : i < 287
  · have hh := tau_272 ⟨i - 272, by omega⟩
    have he : 272 + (i - 272) = i := by omega
    simpa only [he] using hh
  omega

private def rankArray : Array ℕ := #[
  0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 3, 3, 3,
  3, 4, 5, 5, 5, 6, 6, 6, 7, 8, 8, 9, 9, 10, 11, 11, 11, 12, 12, 12,
  13, 13, 13, 14, 14, 14, 15, 15, 15, 16, 16, 16, 16, 17, 17, 18, 19, 20, 21, 21,
  21, 21, 21, 21, 22, 23, 23, 24, 24, 25, 26, 26, 26, 26, 26, 26, 27, 28, 28, 29,
  29, 29, 30, 30, 30, 30, 31, 31, 31, 31, 31, 32, 32, 32, 33, 33, 33, 33, 33, 33,
  33, 34, 34, 34, 34, 34, 35, 35, 35, 35, 35, 36, 36, 37, 37, 38, 38, 39, 40, 40,
  40, 41, 41, 41, 42, 42, 42, 43, 43, 43, 43, 43, 43, 43, 44, 44, 45, 45, 45, 46,
  46, 47, 47, 47, 47, 48, 49, 49, 49, 49, 49, 50, 50, 50, 51, 51, 51, 51, 51, 51,
  52, 53, 53, 54, 54, 54, 55, 55, 55, 56, 56, 57, 58, 59, 59, 59, 60, 61, 62, 62,
  62, 63, 63, 63, 63, 63, 63, 64, 65, 66, 67, 67, 67, 68, 68, 68, 69, 70, 70, 70,
  70, 71, 71, 71, 71, 71, 71, 71, 72, 73, 73, 74, 74, 75, 75, 75, 75, 76, 76, 76,
  77, 78, 78, 78, 78, 79, 79, 79, 79, 79, 79, 79, 80, 80, 80, 81, 82, 82, 83, 83,
  83, 84, 84, 84, 85, 85, 86, 87, 88, 88, 88, 88, 88, 89, 90, 90, 91, 92, 92, 92,
  93, 94, 95, 95, 95, 95, 96, 97, 98, 99, 99, 100]

private def rank (i : ℕ) : ℕ := rankArray[i]?.getD 0

private def Fast (i : ℕ) : Prop := 0 < i ∧ tau (i + tau i) < tau i

private instance (i : ℕ) : Decidable (Fast i) := by
  unfold Fast
  infer_instance

private def RankOK (i : ℕ) : Prop :=
  i + tau i < 287 ∧ rank (i + 1) = rank i + if Fast i then 1 else 0

private instance (i : ℕ) : Decidable (RankOK i) := by
  unfold RankOK
  infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem rank_0 : ∀ i : Fin 32, RankOK (0 + i.val) := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem rank_32 : ∀ i : Fin 32, RankOK (32 + i.val) := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem rank_64 : ∀ i : Fin 32, RankOK (64 + i.val) := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem rank_96 : ∀ i : Fin 32, RankOK (96 + i.val) := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem rank_128 : ∀ i : Fin 32, RankOK (128 + i.val) := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem rank_160 : ∀ i : Fin 32, RankOK (160 + i.val) := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem rank_192 : ∀ i : Fin 32, RankOK (192 + i.val) := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem rank_224 : ∀ i : Fin 32, RankOK (224 + i.val) := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem rank_256 : ∀ i : Fin 15, RankOK (256 + i.val) := by
  decide +kernel

private theorem rank_ok (i : ℕ) (hi : i < 271) : RankOK i := by
  by_cases h0 : i < 32
  · have hh := rank_0 ⟨i - 0, by omega⟩
    have he : 0 + (i - 0) = i := by omega
    simpa only [he] using hh
  by_cases h32 : i < 64
  · have hh := rank_32 ⟨i - 32, by omega⟩
    have he : 32 + (i - 32) = i := by omega
    simpa only [he] using hh
  by_cases h64 : i < 96
  · have hh := rank_64 ⟨i - 64, by omega⟩
    have he : 64 + (i - 64) = i := by omega
    simpa only [he] using hh
  by_cases h96 : i < 128
  · have hh := rank_96 ⟨i - 96, by omega⟩
    have he : 96 + (i - 96) = i := by omega
    simpa only [he] using hh
  by_cases h128 : i < 160
  · have hh := rank_128 ⟨i - 128, by omega⟩
    have he : 128 + (i - 128) = i := by omega
    simpa only [he] using hh
  by_cases h160 : i < 192
  · have hh := rank_160 ⟨i - 160, by omega⟩
    have he : 160 + (i - 160) = i := by omega
    simpa only [he] using hh
  by_cases h192 : i < 224
  · have hh := rank_192 ⟨i - 192, by omega⟩
    have he : 192 + (i - 192) = i := by omega
    simpa only [he] using hh
  by_cases h224 : i < 256
  · have hh := rank_224 ⟨i - 224, by omega⟩
    have he : 224 + (i - 224) = i := by omega
    simpa only [he] using hh
  by_cases h256 : i < 271
  · have hh := rank_256 ⟨i - 256, by omega⟩
    have he : 256 + (i - 256) = i := by omega
    simpa only [he] using hh
  omega

private theorem fast_correct (i : ℕ) (hi : i < 271) : Fast i ↔ P i := by
  have h₁ : d i = tau i := tau_ok i (by omega)
  have h₂ : d (i + tau i) = tau (i + tau i) := tau_ok _ (rank_ok i hi).1
  unfold Fast P
  rw [h₁, h₂]

set_option maxRecDepth 4096 in
private theorem rank_correct (i : ℕ) (hi : i ≤ 271) : Nat.count P i = rank i := by
  induction i with
  | zero => rw [Nat.count_zero]; rfl
  | succ i ih =>
    have hi' : i < 271 := by omega
    have h := (rank_ok i hi').2
    rw [Nat.count_succ, ih (by omega), h]
    by_cases hp : P i
    · rw [if_pos hp, if_pos ((fast_correct i hi').mpr hp)]
    · rw [if_neg hp, if_neg (fun hf => hp ((fast_correct i hi').mp hf))]

private def termArray : Array ℕ := #[
  4, 15, 16, 20, 21, 24, 27, 28, 30, 32, 33, 36, 39, 42, 45, 48, 52, 54, 55, 56,
  57, 63, 64, 66, 68, 69, 75, 76, 78, 81, 85, 90, 93, 100, 105, 110, 112, 114, 116, 117,
  120, 123, 126, 133, 135, 138, 140, 144, 145, 150, 153, 159, 160, 162, 165, 168, 170, 171, 172, 175,
  176, 177, 180, 186, 187, 188, 189, 192, 195, 196, 200, 207, 208, 210, 212, 216, 219, 220, 224, 231,
  234, 235, 237, 240, 243, 245, 246, 247, 252, 253, 255, 256, 259, 260, 261, 265, 266, 267, 268, 270]

private def term (i : ℕ) : ℕ := termArray[i]?.getD 0

private def TermOK (i : ℕ) : Prop :=
  term i < 271 ∧ Fast (term i) ∧ rank (term i) = i

private instance (i : ℕ) : Decidable (TermOK i) := by
  unfold TermOK
  infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem term_0 : ∀ i : Fin 25, TermOK (0 + i.val) := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem term_25 : ∀ i : Fin 25, TermOK (25 + i.val) := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem term_50 : ∀ i : Fin 25, TermOK (50 + i.val) := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem term_75 : ∀ i : Fin 25, TermOK (75 + i.val) := by
  decide +kernel

private theorem term_ok (i : ℕ) (hi : i < 100) : TermOK i := by
  by_cases h0 : i < 25
  · have hh := term_0 ⟨i - 0, by omega⟩
    have he : 0 + (i - 0) = i := by omega
    simpa only [he] using hh
  by_cases h25 : i < 50
  · have hh := term_25 ⟨i - 25, by omega⟩
    have he : 25 + (i - 25) = i := by omega
    simpa only [he] using hh
  by_cases h50 : i < 75
  · have hh := term_50 ⟨i - 50, by omega⟩
    have he : 50 + (i - 50) = i := by omega
    simpa only [he] using hh
  by_cases h75 : i < 100
  · have hh := term_75 ⟨i - 75, by omega⟩
    have he : 75 + (i - 75) = i := by omega
    simpa only [he] using hh
  omega

private theorem term_correct (i : ℕ) (hi : i < 100) : Nat.nth P i = term i := by
  obtain ⟨hb, hf, hr⟩ := term_ok i hi
  have hx := Nat.nth_count ((fast_correct (term i) hb).mp hf)
  rwa [rank_correct _ (by omega), hr] at hx

private def prefixArray : Array ℕ := #[
  0, 0, 1, 1, 1, 2, 3, 4, 4, 5, 5, 6, 7, 8, 9, 10, 11, 11, 12, 12,
  12, 13, 14, 14, 15, 15, 16, 17, 17, 18, 19, 19, 20, 21, 21, 22, 22, 22, 23, 23,
  24, 25, 26, 27, 27, 28, 29, 29, 30, 30, 31, 32, 33, 33, 34, 35, 36, 36, 37, 37,
  37, 37, 38, 39, 40, 40, 40, 41, 42, 43, 43, 43, 44, 44, 45, 45, 46, 47, 47, 47,
  48, 49, 49, 50, 51, 52, 52, 53, 53, 54, 54, 55, 55, 55, 55, 56, 56, 56, 57, 57,
  58]

private def tally (i : ℕ) : ℕ := prefixArray[i]?.getD 0

private def PrefixOK (i : ℕ) : Prop :=
  tally (i + 1) = tally i + (if 3 ∣ term i then 1 else 0) ∧
    (25 < i + 1 → i + 1 ≤ 2 * tally (i + 1))

private instance (i : ℕ) : Decidable (PrefixOK i) := by
  unfold PrefixOK
  infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem prefix_0 : ∀ i : Fin 25, PrefixOK (0 + i.val) := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem prefix_25 : ∀ i : Fin 25, PrefixOK (25 + i.val) := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem prefix_50 : ∀ i : Fin 25, PrefixOK (50 + i.val) := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem prefix_75 : ∀ i : Fin 25, PrefixOK (75 + i.val) := by
  decide +kernel

private theorem prefix_ok (i : ℕ) (hi : i < 100) : PrefixOK i := by
  by_cases h0 : i < 25
  · have hh := prefix_0 ⟨i - 0, by omega⟩
    have he : 0 + (i - 0) = i := by omega
    simpa only [he] using hh
  by_cases h25 : i < 50
  · have hh := prefix_25 ⟨i - 25, by omega⟩
    have he : 25 + (i - 25) = i := by omega
    simpa only [he] using hh
  by_cases h50 : i < 75
  · have hh := prefix_50 ⟨i - 50, by omega⟩
    have he : 50 + (i - 50) = i := by omega
    simpa only [he] using hh
  by_cases h75 : i < 100
  · have hh := prefix_75 ⟨i - 75, by omega⟩
    have he : 75 + (i - 75) = i := by omega
    simpa only [he] using hh
  omega

set_option maxRecDepth 4096 in
private theorem prefix_correct (i : ℕ) (hi : i ≤ 100) :
    Nat.count (fun j => 3 ∣ Nat.nth P j) i = tally i := by
  induction i with
  | zero => rw [Nat.count_zero]; rfl
  | succ i ih =>
    have hi' : i < 100 := by omega
    rw [Nat.count_succ, ih (by omega), term_correct i hi']
    exact (prefix_ok i hi').1.symm

/-- No losing successor of a tied prefix whose length is divisible by four. -/
def H1 : Prop := ∀ x : ℕ, 100 ≤ x → x % 4 = 0 →
  x = 2 * Nat.count (fun i => 3 ∣ Nat.nth P i) x → 3 ∣ Nat.nth P x

/-- No losing successor of a tied prefix whose length is two modulo four. -/
def H2 : Prop := ∀ x : ℕ, 100 ≤ x → x % 4 = 2 →
  x = 2 * Nat.count (fun i => 3 ∣ Nat.nth P i) x → 3 ∣ Nat.nth P x

theorem main : H1 → H2 → OMA.R_oeis_a260577_R1.H2 := by
  intro h1 h2
  have all : ∀ x : ℕ, 25 < x → x ≤ 2 * Nat.count (fun i => 3 ∣ Nat.nth P i) x := by
    intro x
    induction x using Nat.strong_induction_on with
    | h x ih =>
      intro hx
      by_cases ht : x ≤ 100
      · have hh := (prefix_ok (x - 1) (by omega)).2 (by omega)
        rw [show x - 1 + 1 = x by omega] at hh
        rwa [prefix_correct x ht]
      let y := x - 1
      have hy : y < x := by dsimp [y]; omega
      have hxy : x = y + 1 := by dsimp [y]; omega
      have hp := ih y hy (by omega)
      have hy100 : 100 ≤ y := by omega
      rw [hxy, Nat.count_succ]
      by_cases h3 : 3 ∣ Nat.nth P y
      · rw [if_pos h3]
        omega
      rw [if_neg h3]
      by_contra! hbad
      have htie : y = 2 * Nat.count (fun i => 3 ∣ Nat.nth P i) y := by omega
      have hpar : y % 4 = 0 ∨ y % 4 = 2 := by omega
      rcases hpar with hv | hv
      · exact h3 (h1 y hy100 hv htie)
      · exact h3 (h2 y hy100 hv htie)
  intro x hx
  rw [← Nat.count_eq_card_filter_range]
  exact all x hx

end OMA.R_oeis_a260577_R1_H2_R1
