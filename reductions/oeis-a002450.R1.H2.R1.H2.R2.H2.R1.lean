import OMAReductions.R_oeis_a002450_R1_H2_R1_H2_R2

/-!
Reduction oeis-a002450.R1.H2.R1.H2.R2.H2.R1 of step oeis-a002450.R1.H2.R1.H2.R2.H2.

Each of the 45 residue classes mod 16384 lifts to 128 classes mod 2^21 = 2097152 (`5760` total).
For `3603` of the `5760` lifts (`62.55%`), the accelerated Collatz orbit of `2097152 q + b` stays
affine in `q` long enough to drop strictly below `n` (at most `21` accelerated steps, slope at
most `1`, certified via `certLoop` and `residue_affine`). The remaining `2157` lifts are packed into
four `Nat.testBit` bitmasks `H1..H4`.
-/

namespace OMA.R_oeis_a002450_R1_H2_R1_H2_R2_H2_R1

open OMA.S_oeis_a002450

def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n % 2 = 1 → n % 16384 ∈ ([103, 359, 859, 1127, 1407, 1883, 2139, 2407, 2687, 3163, 3227, 3931] : List ℕ) →
    Nat.testBit 0xe6fb6aefa7feeaffefefe6cfe3ffebe73f8fffaf9f9bedabbe9ffbabffbfbf9b088080800080888080800880008088008ac8ce82aec2cac8a2c0ce4ae8c0aecaaeca8ac8ce82aec2cac8a2c0ce4ae8c05959145819c95d1815d9515919d055d8abb0b2b228b03392ba302bb2a2b233a0577d3ff757ff7f7f367f1fff5f3f37db15d9515919d055d85959145819c95d18ca8ac8ce82aec2cac8a2c0ce4ae8c0ae4404040004044404040044000404400060672574605765456467415761656451 (128 * ([103, 359, 859, 1127, 1407, 1883, 2139, 2407, 2687, 3163, 3227, 3931] : List ℕ).idxOf (n % 16384) + n % 2097152 / 16384) = true →
    ∃ t : ℕ, OMA.S_oeis_a002450.collatz^[t] n < n

def H2 : Prop :=
  ∀ n : ℕ, 1 < n → n % 2 = 1 → n % 16384 ∈ ([4207, 4967, 5231, 5735, 6015, 6271, 6759, 7039, 7323, 7783, 8063] : List ℕ) →
    Nat.testBit 0x20002022202020022000202200022020202020002022202020022000202200029d055d85959145819c95d1815d95159116067257460576545646741576165645008088000880808000808880808008800001011000110101000101110101001155d85959145819c95d1815d9515919d019d055d85959145819c95d1815d9515908008800080880008808080008088808b2a2b233a0abb0b2b228b03392ba302b5d9515919d055d85959145819c95d181 (128 * ([4207, 4967, 5231, 5735, 6015, 6271, 6759, 7039, 7323, 7783, 8063] : List ℕ).idxOf (n % 16384) + n % 2097152 / 16384) = true →
    ∃ t : ℕ, OMA.S_oeis_a002450.collatz^[t] n < n

def H3 : Prop :=
  ∀ n : ℕ, 1 < n → n % 2 = 1 → n % 16384 ∈ ([8319, 8795, 9087, 9371, 9831, 10095, 10351, 10843, 11119, 11375, 11887] : List ℕ) →
    Nat.testBit 0xc8a2c0ce4ae8c0aeca8ac8ce82aec2ca00101100011010100010111010100110022000202200022020200020222020200abb0b2b228b03392ba302bb2a2b233aa7feeaffefefe6cfe3ffebe7e6fb6aef54564674157616564516067257460576765456467415761656451606725746050202000202220202002200020220002208080088000808800088080800080888200220002022000220202000202220205959145819c95d1815d9515919d055d8 (128 * ([8319, 8795, 9087, 9371, 9831, 10095, 10351, 10843, 11119, 11375, 11887] : List ℕ).idxOf (n % 16384) + n % 2097152 / 16384) = true →
    ∃ t : ℕ, OMA.S_oeis_a002450.collatz^[t] n < n

def H4 : Prop :=
  ∀ n : ℕ, 1 < n → n % 2 = 1 → n % 16384 ∈ ([12143, 12911, 13403, 13671, 14183, 14439, 14719, 14975, 15471, 15743, 16219] : List ℕ) →
    Nat.testBit 0x110001011000110101000101110101cac8a2c0ce4ae8c0aeca8ac8ce82aec2577d3ff757ff7f7f367f1fff5f3f37db055d85959145819c95d1815d9515919d233a0abb0b2b228b03392ba302bb2a2b2000220202000202220202002200020267257460576545646741576165645160a8ac8ce82aec2cac8a2c0ce4ae8c0aecf367f1fff5f3f37db577d3ff757ff7f7ba302bb2a2b233a0abb0b2b228b0339280008808080008088808080088000808 (128 * ([12143, 12911, 13403, 13671, 14183, 14439, 14719, 14975, 15471, 15743, 16219] : List ℕ).idxOf (n % 16384) + n % 2097152 / 16384) = true →
    ∃ t : ℕ, OMA.S_oeis_a002450.collatz^[t] n < n

section Helpers

private def baseList : List ℕ := [103, 359, 859, 1127, 1407, 1883, 2139, 2407, 2687, 3163, 3227, 3931, 4207, 4967, 5231, 5735, 6015, 6271, 6759, 7039, 7323, 7783, 8063, 8319, 8795, 9087, 9371, 9831, 10095, 10351, 10843, 11119, 11375, 11887, 12143, 12911, 13403, 13671, 14183, 14439, 14719, 14975, 15471, 15743, 16219]
private def B1 : List ℕ := [103, 359, 859, 1127, 1407, 1883, 2139, 2407, 2687, 3163, 3227, 3931]
private def B2 : List ℕ := [4207, 4967, 5231, 5735, 6015, 6271, 6759, 7039, 7323, 7783, 8063]
private def B3 : List ℕ := [8319, 8795, 9087, 9371, 9831, 10095, 10351, 10843, 11119, 11375, 11887]
private def B4 : List ℕ := [12143, 12911, 13403, 13671, 14183, 14439, 14719, 14975, 15471, 15743, 16219]

private def m1 : ℕ := 0xe6fb6aefa7feeaffefefe6cfe3ffebe73f8fffaf9f9bedabbe9ffbabffbfbf9b088080800080888080800880008088008ac8ce82aec2cac8a2c0ce4ae8c0aecaaeca8ac8ce82aec2cac8a2c0ce4ae8c05959145819c95d1815d9515919d055d8abb0b2b228b03392ba302bb2a2b233a0577d3ff757ff7f7f367f1fff5f3f37db15d9515919d055d85959145819c95d18ca8ac8ce82aec2cac8a2c0ce4ae8c0ae4404040004044404040044000404400060672574605765456467415761656451
private def m2 : ℕ := 0x20002022202020022000202200022020202020002022202020022000202200029d055d85959145819c95d1815d95159116067257460576545646741576165645008088000880808000808880808008800001011000110101000101110101001155d85959145819c95d1815d9515919d019d055d85959145819c95d1815d9515908008800080880008808080008088808b2a2b233a0abb0b2b228b03392ba302b5d9515919d055d85959145819c95d181
private def m3 : ℕ := 0xc8a2c0ce4ae8c0aeca8ac8ce82aec2ca00101100011010100010111010100110022000202200022020200020222020200abb0b2b228b03392ba302bb2a2b233aa7feeaffefefe6cfe3ffebe7e6fb6aef54564674157616564516067257460576765456467415761656451606725746050202000202220202002200020220002208080088000808800088080800080888200220002022000220202000202220205959145819c95d1815d9515919d055d8
private def m4 : ℕ := 0x110001011000110101000101110101cac8a2c0ce4ae8c0aeca8ac8ce82aec2577d3ff757ff7f7f367f1fff5f3f37db055d85959145819c95d1815d9515919d233a0abb0b2b228b03392ba302bb2a2b2000220202000202220202002200020267257460576545646741576165645160a8ac8ce82aec2cac8a2c0ce4ae8c0aecf367f1fff5f3f37db577d3ff757ff7f7ba302bb2a2b233a0abb0b2b228b0339280008808080008088808080088000808

private def stepT (v : ℕ) : ℕ := if v % 2 = 0 then v / 2 else (3 * v + 1) / 2

private def certLoop (b y yhi : ℕ) : ℕ → Bool
  | 0 => false
  | rem + 1 =>
    let y' := stepT y
    let yhi' := stepT yhi
    (decide (y' < b) && decide (yhi' ≤ 2097152 + y')) || certLoop b y' yhi' rem

private def certOk (b : ℕ) : Bool := certLoop b b (2097152 + b) 21

private lemma base_split : baseList.all (fun s =>
    decide (s ∈ B1) || decide (s ∈ B2) || decide (s ∈ B3) || decide (s ∈ B4)) = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
private lemma cover_1 : B1.all (fun s => (List.range 128).all (fun j =>
    Nat.testBit m1 (128 * B1.idxOf s + j) || certOk (s + 16384 * j))) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
private lemma cover_2 : B2.all (fun s => (List.range 128).all (fun j =>
    Nat.testBit m2 (128 * B2.idxOf s + j) || certOk (s + 16384 * j))) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
private lemma cover_3 : B3.all (fun s => (List.range 128).all (fun j =>
    Nat.testBit m3 (128 * B3.idxOf s + j) || certOk (s + 16384 * j))) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
private lemma cover_4 : B4.all (fun s => (List.range 128).all (fun j =>
    Nat.testBit m4 (128 * B4.idxOf s + j) || certOk (s + 16384 * j))) = true := by
  decide +kernel

private lemma certLoop_sound (b rem m : ℕ)
    (h : certLoop b (stepT^[m] b) (stepT^[m] (2097152 + b)) rem = true) :
    ∃ j, j ≤ m + rem ∧ stepT^[j] b < b ∧ stepT^[j] (2097152 + b) ≤ 2097152 + stepT^[j] b := by
  induction rem generalizing m with
  | zero => simp [certLoop] at h
  | succ r ih =>
    unfold certLoop at h
    dsimp only at h
    rw [← Function.iterate_succ_apply' stepT m b,
        ← Function.iterate_succ_apply' stepT m (2097152 + b)] at h
    rcases Bool.or_eq_true_iff.mp h with hnow | hnext
    · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hnow
      exact ⟨m + 1, by omega, hnow.1, hnow.2⟩
    · obtain ⟨j, hj1, hj2, hj3⟩ := ih (m + 1) hnext
      exact ⟨j, by omega, hj2, hj3⟩

private lemma certOk_sound {n : ℕ} (hcert : certOk (n % 2097152) = true) :
    ∃ k : ℕ, collatz^[k] n < n := by
  let b := n % 2097152
  let q := n / 2097152
  have hloop : certLoop b (stepT^[0] b) (stepT^[0] (2097152 + b)) 21 = true := hcert
  obtain ⟨j, hj, hdrop, hslope⟩ := certLoop_sound b 21 0 hloop
  simp only [Nat.zero_add] at hj
  have hnq : n = 2097152 * q + b := by dsimp [q, b]; omega
  let d := 2 ^ (21 - j)
  have hd : 2 ^ j * d = 2097152 := by
    dsimp [d]
    rw [← pow_add, show j + (21 - j) = 21 by omega]
    decide
  obtain ⟨a, ha⟩ := OMA.R_oeis_a002450_R1_H2_R1.residue_affine stepT (fun _ => rfl) j b
  have ha' := ha d
  rw [hd] at ha'
  have had : a * d ≤ 2097152 := by omega
  have hcalc : stepT^[j] n = a * d * q + stepT^[j] b := by
    calc stepT^[j] n = stepT^[j] (2 ^ j * (d * q) + b) := by rw [← Nat.mul_assoc, hd, ← hnq]
      _ = _ := by rw [ha, Nat.mul_assoc]
  obtain ⟨k, hk⟩ := OMA.R_oeis_a002450_R1_H2_R1.accelerated_iterate stepT (fun _ => rfl) n j
  refine ⟨k, ?_⟩
  rw [hk, hcalc]
  have hqm := Nat.mul_le_mul_right q had
  nlinarith

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a002450_R1_H2_R1_H2_R2.H2 := by
  intro hyp1 hyp2 hyp3 hyp4 n hn hodd hmem
  have hj : n % 2097152 / 16384 ∈ List.range 128 := by
    rw [List.mem_range]
    have : n % 2097152 < 2097152 := Nat.mod_lt _ (by decide)
    omega
  have hdecomp : n % 16384 + 16384 * (n % 2097152 / 16384) = n % 2097152 := by omega
  have hbs := List.all_eq_true.mp base_split (n % 16384) hmem
  rcases Bool.or_eq_true_iff.mp hbs with h123 | h4
  · rcases Bool.or_eq_true_iff.mp h123 with h12 | h3
    · rcases Bool.or_eq_true_iff.mp h12 with h1 | h2
      · have hs := of_decide_eq_true h1
        have hc := List.all_eq_true.mp (List.all_eq_true.mp cover_1 (n % 16384) hs)
          (n % 2097152 / 16384) hj
        rw [hdecomp] at hc
        rcases Bool.or_eq_true_iff.mp hc with hm | hcert
        · exact hyp1 n hn hodd hs hm
        · exact certOk_sound hcert
      · have hs := of_decide_eq_true h2
        have hc := List.all_eq_true.mp (List.all_eq_true.mp cover_2 (n % 16384) hs)
          (n % 2097152 / 16384) hj
        rw [hdecomp] at hc
        rcases Bool.or_eq_true_iff.mp hc with hm | hcert
        · exact hyp2 n hn hodd hs hm
        · exact certOk_sound hcert
    · have hs := of_decide_eq_true h3
      have hc := List.all_eq_true.mp (List.all_eq_true.mp cover_3 (n % 16384) hs)
        (n % 2097152 / 16384) hj
      rw [hdecomp] at hc
      rcases Bool.or_eq_true_iff.mp hc with hm | hcert
      · exact hyp3 n hn hodd hs hm
      · exact certOk_sound hcert
  · have hs := of_decide_eq_true h4
    have hc := List.all_eq_true.mp (List.all_eq_true.mp cover_4 (n % 16384) hs)
      (n % 2097152 / 16384) hj
    rw [hdecomp] at hc
    rcases Bool.or_eq_true_iff.mp hc with hm | hcert
    · exact hyp4 n hn hodd hs hm
    · exact certOk_sound hcert

end OMA.R_oeis_a002450_R1_H2_R1_H2_R2_H2_R1
