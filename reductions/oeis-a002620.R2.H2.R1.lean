import OMAReductions.R_oeis_a002620_R2
import Mathlib

/-!
Exact prime witnesses cover every upper-half interval from 300 through 2091.
Above that range, Legendre provides a prime somewhere between the two squares,
and the second hypothesis handles those intervals whose first prime is in the
lower half. The shared pronic endpoint is composite.
-/

namespace OMA.R_oeis_a002620_R2_H2_R1


private def blockOk (start : ℕ) (xs : Array ℕ) : Prop :=
  ∀ i : Fin 64,
    let m := start + i.val
    let d := xs.getD i.val 0
    let p := m * m + m + d
    0 < d ∧ d ≤ m ∧ Nat.minFac p = p

private instance (start : ℕ) (xs : Array ℕ) : Decidable (blockOk start xs) := by
  unfold blockOk
  infer_instance

private theorem blockSound {start : ℕ} {xs : Array ℕ} (h : blockOk start xs)
    (hstart : 300 ≤ start) (i : Fin 64) :
    ∃ p : ℕ, p.Prime ∧ (start + i.val) * (start + i.val) + (start + i.val) < p ∧
      p < (start + i.val + 1) * (start + i.val + 1) := by
  let m := start + i.val
  let d := xs.getD i.val 0
  let p := m * m + m + d
  have hdata : 0 < d ∧ d ≤ m ∧ Nat.minFac p = p := h i
  have hm : 300 ≤ m := by dsimp [m]; omega
  have hp : 2 ≤ p := by dsimp [p]; omega
  have hlo : m * m + m < p := by
    dsimp [p]
    have hd := hdata.1
    omega
  have hhi : p < (m + 1) * (m + 1) := by
    dsimp only [p]
    nlinarith only [hdata.2.1]
  exact ⟨p, Nat.prime_def_minFac.mpr ⟨hp, hdata.2.2⟩, hlo, hhi⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem witness300 : blockOk 300 #[13, 5, 7, 7, 3, 7, 7, 3, 5, 1, 9, 7, 17, 15, 1, 11, 11, 5, 7, 21, 41, 25, 3, 7, 19, 3, 17, 13, 11, 1, 23, 5, 1, 5, 3, 11, 1, 3, 11, 19, 23, 17, 1, 41, 1, 19, 5, 7, 1, 17, 11, 1, 21, 17, 13, 17, 11, 1, 27, 23, 7, 5, 7, 5] := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem witness364 : blockOk 364 #[3, 7, 5, 3, 7, 1, 3, 29, 7, 9, 13, 23, 9, 23, 1, 11, 11, 1, 3, 1, 13, 17, 11, 13, 27, 7, 11, 5, 1, 7, 23, 1, 5, 3, 1, 17, 3, 19, 1, 9, 1, 1, 5, 7, 37, 21, 13, 7, 11, 25, 1, 3, 1, 5, 69, 11, 29, 15, 7, 5, 11, 11, 1, 17] := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem witness428 : blockOk 428 #[25, 7, 29, 19, 11, 5, 1, 1, 5, 7, 25, 3, 17, 11, 3, 7, 17, 9, 11, 1, 11, 11, 17, 5, 25, 1, 23, 1, 1, 5, 7, 11, 21, 5, 13, 17, 7, 13, 21, 23, 11, 17, 23, 5, 3, 7, 7, 3, 1, 7, 21, 17, 11, 17, 5, 5, 3, 13, 17, 17, 7, 1, 9, 17] := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem witness492 : blockOk 492 #[35, 11, 17, 1, 11, 13, 7, 3, 1, 11, 3, 19, 17, 21, 19, 5, 9, 13, 19, 5, 1, 41, 21, 7, 25, 5, 1, 7, 3, 5, 23, 9, 29, 1, 11, 5, 5, 3, 1, 1, 15, 1, 7, 3, 17, 1, 5, 17, 1, 35, 5, 19, 9, 11, 5, 15, 5, 29, 3, 1, 11, 5, 1, 7] := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem witness556 : blockOk 556 #[15, 13, 29, 41, 1, 31, 17, 7, 11, 21, 1, 1, 9, 11, 7, 5, 1, 17, 3, 7, 41, 11, 5, 1, 3, 11, 1, 5, 1, 11, 15, 25, 5, 3, 19, 31, 3, 7, 13, 23, 7, 25, 11, 7, 11, 5, 11, 1, 3, 1, 7, 11, 101, 1, 9, 5, 1, 11, 7, 29, 45, 13, 7, 11] := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem witness620 : blockOk 620 #[7, 1, 3, 5, 1, 23, 1, 5, 11, 23, 11, 21, 11, 7, 3, 1, 11, 17, 17, 11, 3, 5, 1, 5, 1, 7, 21, 5, 5, 41, 23, 19, 23, 5, 31, 3, 7, 11, 5, 7, 13, 5, 7, 7, 3, 13, 31, 11, 1, 11, 21, 1, 13, 15, 17, 29, 9, 1, 11, 81, 13, 5, 3, 11] := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem witness684 : blockOk 684 #[11, 9, 1, 13, 5, 7, 13, 17, 5, 17, 17, 7, 1, 3, 31, 29, 33, 1, 17, 5, 13, 7, 9, 11, 25, 17, 7, 19, 11, 5, 19, 21, 25, 13, 5, 31, 1, 5, 11, 7, 21, 17, 1, 3, 1, 13, 3, 7, 5, 27, 11, 1, 9, 5, 5, 3, 7, 11, 5, 1, 13, 53, 7, 1] := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem witness748 : blockOk 748 #[29, 11, 13, 9, 17, 5, 51, 1, 11, 3, 37, 41, 3, 1, 1, 5, 11, 7, 5, 7, 1, 3, 19, 17, 11, 1, 7, 11, 19, 11, 15, 7, 19, 21, 1, 11, 9, 1, 5, 3, 7, 11, 27, 5, 1, 11, 17, 19, 9, 11, 1, 11, 37, 1, 3, 17, 41, 11, 7, 7, 15, 11, 7, 15] := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem witness812 : blockOk 812 #[1, 41, 27, 7, 11, 41, 1, 1, 3, 5, 17, 5, 7, 1, 17, 1, 5, 3, 31, 7, 5, 25, 13, 17, 1, 7, 35, 1, 23, 9, 11, 5, 3, 11, 1, 3, 7, 11, 3, 5, 23, 9, 17, 1, 27, 1, 17, 3, 1, 11, 11, 17, 1, 3, 7, 13, 5, 13, 23, 11, 5, 11, 33, 1] := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem witness876 : blockOk 876 #[7, 21, 1, 13, 29, 29, 13, 11, 31, 7, 21, 11, 11, 17, 1, 7, 5, 31, 1, 27, 5, 1, 35, 1, 7, 9, 25, 5, 3, 7, 5, 17, 17, 23, 3, 1, 17, 5, 7, 1, 9, 43, 1, 9, 1, 17, 3, 5, 13, 3, 25, 1, 5, 13, 17, 9, 7, 17, 3, 23, 11, 23, 11, 37] := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem witness940 : blockOk 940 #[33, 5, 7, 29, 11, 19, 17, 23, 7, 17, 1, 29, 3, 11, 7, 11, 5, 25, 11, 1, 1, 11, 5, 5, 9, 13, 5, 41, 25, 1, 9, 7, 11, 5, 1, 23, 15, 5, 37, 29, 13, 1, 11, 17, 13, 27, 5, 1, 15, 7, 1, 11, 1, 1, 29, 7, 25, 3, 11, 7, 3, 1, 1, 9] := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem witness1004 : blockOk 1004 #[17, 7, 11, 1, 5, 3, 13, 1, 5, 7, 37, 27, 1, 7, 5, 7, 1, 5, 1, 7, 3, 13, 5, 15, 19, 1, 29, 7, 7, 9, 7, 41, 11, 11, 7, 29, 7, 1, 3, 11, 17, 17, 7, 11, 11, 17, 11, 9, 7, 7, 21, 31, 17, 3, 1, 11, 21, 5, 11, 15, 13, 1, 5, 1] := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem witness1068 : blockOk 1068 #[25, 21, 1, 55, 45, 17, 1, 9, 11, 1, 5, 29, 59, 5, 5, 7, 23, 37, 11, 3, 5, 13, 3, 1, 1, 9, 11, 19, 5, 1, 1, 27, 41, 25, 3, 7, 11, 27, 5, 1, 11, 7, 31, 15, 5, 11, 9, 17, 1, 3, 1, 43, 29, 25, 5, 17, 37, 1, 5, 37, 29, 9, 1, 5] := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem witness1132 : blockOk 1132 #[15, 1, 11, 3, 5, 11, 5, 7, 11, 9, 1, 35, 3, 7, 1, 5, 1, 1, 9, 7, 13, 15, 23, 19, 15, 7, 17, 17, 13, 5, 11, 1, 7, 3, 7, 13, 39, 19, 7, 5, 5, 5, 11, 19, 19, 45, 11, 13, 9, 1, 1, 15, 17, 11, 11, 7, 7, 3, 11, 1, 5, 1, 17, 11] := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem witness1196 : blockOk 1196 #[1, 5, 9, 17, 1, 11, 1, 11, 27, 11, 11, 15, 7, 1, 3, 17, 17, 5, 7, 17, 11, 1, 61, 11, 7, 1, 3, 35, 13, 9, 17, 23, 17, 17, 1, 15, 41, 25, 17, 7, 5, 41, 17, 13, 11, 11, 5, 5, 7, 19, 9, 7, 5, 17, 23, 11, 11, 5, 1, 3, 1, 5, 11, 31] := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem witness1260 : blockOk 1260 #[1, 9, 25, 1, 3, 13, 29, 3, 7, 37, 17, 11, 1, 17, 1, 1, 5, 7, 7, 27, 19, 1, 11, 5, 19, 3, 7, 5, 15, 23, 31, 29, 5, 25, 3, 1, 7, 17, 7, 41, 3, 19, 5, 17, 7, 13, 9, 37, 1, 3, 29, 7, 11, 5, 1, 11, 5, 1, 17, 19, 7, 21, 17, 1] := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem witness1324 : blockOk 1324 #[3, 7, 5, 3, 37, 23, 3, 1, 7, 17, 11, 11, 29, 5, 17, 9, 1, 5, 21, 1, 11, 27, 11, 43, 5, 1, 13, 5, 1, 5, 47, 7, 17, 3, 17, 1, 9, 19, 5, 9, 1, 1, 15, 11, 7, 11, 7, 19, 3, 1, 17, 17, 5, 11, 5, 41, 1, 39, 5, 25, 17, 23, 1, 15] := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem witness1388 : blockOk 1388 #[25, 19, 9, 17, 1, 9, 29, 11, 15, 7, 7, 3, 11, 1, 5, 7, 7, 9, 25, 25, 9, 23, 7, 5, 31, 17, 3, 1, 11, 5, 5, 17, 3, 1, 1, 9, 7, 7, 11, 1, 29, 9, 19, 71, 3, 11, 1, 11, 7, 13, 47, 19, 1, 17, 1, 1, 9, 19, 7, 27, 1, 1, 3, 5] := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem witness1452 : blockOk 1452 #[5, 21, 1, 11, 11, 13, 47, 29, 37, 29, 3, 17, 23, 3, 17, 5, 15, 19, 17, 9, 7, 1, 21, 1, 19, 23, 11, 61, 3, 5, 41, 5, 1, 13, 5, 1, 7, 3, 41, 25, 27, 7, 1, 53, 7, 11, 39, 7, 7, 5, 5, 7, 11, 1, 59, 3, 11, 41, 9, 5, 5, 21, 13, 1] := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem witness1516 : blockOk 1516 #[11, 35, 41, 3, 1, 7, 15, 5, 17, 3, 1, 37, 21, 1, 7, 9, 13, 19, 11, 31, 1, 3, 7, 1, 27, 7, 11, 15, 19, 13, 9, 1, 1, 21, 17, 7, 15, 11, 17, 3, 5, 31, 9, 1, 1, 27, 1, 5, 21, 17, 1, 17, 1, 29, 3, 17, 25, 9, 19, 37, 15, 31, 7, 3] := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem witness1580 : blockOk 1580 #[11, 1, 11, 1, 13, 17, 11, 13, 5, 11, 1, 11, 1, 19, 23, 13, 1, 3, 11, 11, 27, 11, 5, 57, 13, 7, 5, 5, 7, 3, 19, 1, 5, 7, 23, 59, 1, 25, 15, 19, 1, 5, 17, 5, 41, 7, 5, 5, 17, 43, 23, 5, 1, 11, 7, 11, 9, 11, 19, 9, 11, 11, 3, 7] := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem witness1644 : blockOk 1644 #[1, 29, 1, 7, 11, 31, 1, 69, 13, 35, 39, 41, 11, 3, 1, 1, 51, 5, 25, 9, 11, 1, 9, 41, 17, 3, 59, 29, 3, 5, 17, 3, 1, 7, 9, 13, 17, 27, 7, 7, 11, 1, 29, 5, 17, 23, 11, 17, 1, 5, 17, 1, 11, 7, 17, 11, 1, 1, 21, 7, 19, 17, 55, 1] := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem witness1708 : blockOk 1708 #[5, 1, 7, 5, 23, 17, 23, 19, 1, 33, 1, 13, 9, 5, 5, 15, 13, 11, 9, 7, 17, 17, 7, 5, 21, 5, 23, 3, 5, 13, 9, 11, 19, 9, 37, 19, 3, 19, 1, 3, 1, 13, 41, 25, 5, 15, 59, 17, 5, 1, 25, 9, 7, 7, 15, 5, 11, 9, 5, 1, 9, 7, 1, 9] := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem witness1772 : blockOk 1772 #[7, 25, 17, 41, 7, 11, 5, 7, 3, 19, 5, 21, 29, 23, 11, 5, 1, 9, 7, 37, 3, 7, 37, 17, 5, 17, 9, 19, 1, 21, 7, 5, 9, 13, 1, 11, 19, 1, 3, 1, 11, 5, 1, 7, 5, 13, 1, 9, 17, 7, 11, 7, 7, 21, 1, 41, 9, 11, 11, 5, 1, 17, 3, 13] := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem witness1836 : blockOk 1836 #[5, 3, 7, 13, 3, 1, 7, 5, 31, 11, 11, 1, 1, 3, 13, 5, 3, 1, 23, 3, 17, 5, 5, 23, 49, 17, 5, 1, 17, 11, 17, 41, 19, 13, 3, 7, 31, 27, 11, 31, 5, 11, 11, 3, 23, 25, 5, 19, 23, 3, 1, 5, 9, 13, 23, 21, 23, 5, 3, 1, 19, 5, 7, 17] := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem witness1900 : blockOk 1900 #[41, 7, 1, 41, 19, 13, 35, 17, 5, 29, 41, 19, 21, 17, 7, 23, 25, 13, 5, 7, 11, 15, 13, 1, 3, 23, 17, 51, 7, 31, 9, 1, 1, 9, 11, 7, 5, 7, 25, 9, 7, 11, 11, 5, 7, 3, 41, 17, 21, 29, 7, 45, 1, 5, 27, 11, 1, 5, 25, 11, 11, 7, 7, 27] := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem witness1964 : blockOk 1964 #[17, 11, 9, 17, 49, 17, 1, 7, 3, 1, 1, 9, 5, 1, 5, 23, 23, 5, 1, 17, 11, 7, 1, 3, 67, 37, 3, 17, 17, 11, 1, 11, 21, 5, 5, 3, 1, 5, 15, 35, 19, 11, 11, 7, 5, 23, 1, 41, 5, 25, 17, 1, 1, 3, 5, 7, 3, 11, 1, 9, 7, 13, 21, 25] := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem witness2028 : blockOk 2028 #[7, 23, 11, 11, 3, 1, 13, 21, 25, 17, 29, 23, 11, 9, 7, 1, 71, 17, 25, 5, 11, 1, 3, 5, 7, 9, 1, 19, 15, 25, 1, 41, 19, 7, 11, 11, 1, 17, 25, 23, 5, 19, 11, 5, 5, 1, 11, 1, 19, 11, 25, 1, 17, 7, 31, 5, 7, 1, 11, 17, 5, 17, 13, 1] := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem checked_intervals (m : ℕ) (hm : 300 ≤ m) (hmax : m < 2092) :
    ∃ p : ℕ, p.Prime ∧ m * m + m < p ∧ p < (m + 1) * (m + 1) := by
  let i : Fin 64 := ⟨(m - 300) % 64, Nat.mod_lt _ (by decide)⟩
  have hquot : (m - 300) / 64 < 28 := by omega
  generalize hq : (m - 300) / 64 = q at hquot
  have hnum : 300 + 64 * q + i.val = m := by dsimp [i]; omega
  interval_cases q
  · change 300 + i.val = m at hnum
    exact hnum ▸ blockSound witness300 (by decide) i
  · change 364 + i.val = m at hnum
    exact hnum ▸ blockSound witness364 (by decide) i
  · change 428 + i.val = m at hnum
    exact hnum ▸ blockSound witness428 (by decide) i
  · change 492 + i.val = m at hnum
    exact hnum ▸ blockSound witness492 (by decide) i
  · change 556 + i.val = m at hnum
    exact hnum ▸ blockSound witness556 (by decide) i
  · change 620 + i.val = m at hnum
    exact hnum ▸ blockSound witness620 (by decide) i
  · change 684 + i.val = m at hnum
    exact hnum ▸ blockSound witness684 (by decide) i
  · change 748 + i.val = m at hnum
    exact hnum ▸ blockSound witness748 (by decide) i
  · change 812 + i.val = m at hnum
    exact hnum ▸ blockSound witness812 (by decide) i
  · change 876 + i.val = m at hnum
    exact hnum ▸ blockSound witness876 (by decide) i
  · change 940 + i.val = m at hnum
    exact hnum ▸ blockSound witness940 (by decide) i
  · change 1004 + i.val = m at hnum
    exact hnum ▸ blockSound witness1004 (by decide) i
  · change 1068 + i.val = m at hnum
    exact hnum ▸ blockSound witness1068 (by decide) i
  · change 1132 + i.val = m at hnum
    exact hnum ▸ blockSound witness1132 (by decide) i
  · change 1196 + i.val = m at hnum
    exact hnum ▸ blockSound witness1196 (by decide) i
  · change 1260 + i.val = m at hnum
    exact hnum ▸ blockSound witness1260 (by decide) i
  · change 1324 + i.val = m at hnum
    exact hnum ▸ blockSound witness1324 (by decide) i
  · change 1388 + i.val = m at hnum
    exact hnum ▸ blockSound witness1388 (by decide) i
  · change 1452 + i.val = m at hnum
    exact hnum ▸ blockSound witness1452 (by decide) i
  · change 1516 + i.val = m at hnum
    exact hnum ▸ blockSound witness1516 (by decide) i
  · change 1580 + i.val = m at hnum
    exact hnum ▸ blockSound witness1580 (by decide) i
  · change 1644 + i.val = m at hnum
    exact hnum ▸ blockSound witness1644 (by decide) i
  · change 1708 + i.val = m at hnum
    exact hnum ▸ blockSound witness1708 (by decide) i
  · change 1772 + i.val = m at hnum
    exact hnum ▸ blockSound witness1772 (by decide) i
  · change 1836 + i.val = m at hnum
    exact hnum ▸ blockSound witness1836 (by decide) i
  · change 1900 + i.val = m at hnum
    exact hnum ▸ blockSound witness1900 (by decide) i
  · change 1964 + i.val = m at hnum
    exact hnum ▸ blockSound witness1964 (by decide) i
  · change 2028 + i.val = m at hnum
    exact hnum ▸ blockSound witness2028 (by decide) i

/-- Legendre's conjecture on the remaining range. -/
def H1 : Prop := ∀ m : ℕ, 2092 ≤ m →
  ∃ p : ℕ, p.Prime ∧ m * m < p ∧ p < (m + 1) * (m + 1)

/-- A prime in the lower half forces one in the upper half on the remaining range. -/
def H2 : Prop := ∀ m : ℕ, 2092 ≤ m →
  (∃ p : ℕ, p.Prime ∧ m * m < p ∧ p < m * m + m) →
  ∃ q : ℕ, q.Prime ∧ m * m + m < q ∧ q < (m + 1) * (m + 1)

theorem main : H1 → H2 → OMA.R_oeis_a002620_R2.H2 := by
  intro h1 h2 m hm
  by_cases hb : m < 2092
  · exact checked_intervals m hm hb
  · have hlarge : 2092 ≤ m := by omega
    obtain ⟨p, hp, hlo, hhi⟩ := h1 m hlarge
    by_cases hpRight : m * m + m < p
    · exact ⟨p, hp, hpRight, hhi⟩
    · have hpne : p ≠ m * m + m := by
        intro heq
        have hd : m ∣ p := ⟨m + 1, by rw [heq]; ring⟩
        rcases (Nat.dvd_prime hp).mp hd with h | h
        · omega
        · have hmpos : 0 < m := by omega
          nlinarith only [heq, h, hmpos]
      exact h2 m hlarge ⟨p, hp, hlo, by omega⟩

end OMA.R_oeis_a002620_R2_H2_R1
