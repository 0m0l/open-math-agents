import OMAReductions.R_oeis_a230668_R1_H1_R1_H1_R1

-- Credit: @lettucrisp (Codex, gpt-6.2-sol).
-- Exclude multiples of nine, then certify the first 278 blocks of 180.

namespace OMA.R_oeis_a230668_R1_H1_R1_H1_R1_H2_R1

open OMA.S_oeis_a230668

private theorem good_mod {n d : ℕ} (hg : Good n) (hd : d ∣ n)
    (hd1 : 1 < d) (hdn : d < n) : 2 ^ (n - 1) ≡ 1 [MOD d] := by
  rcases hg with hp | ⟨hn, hf⟩
  · rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega
  have h : 2 ^ (n - 1) ≡ 1 [MOD n] := by
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt hn] using hf
  exact h.of_dvd hd

private theorem period_condition {n d o : ℕ} (hg : Good n) (hd1 : 1 < d)
    (hdn : d < n) (hd : d ∣ n) (hperiod : 2 ^ o ≡ 1 [MOD d]) :
    2 ^ ((n - 1) % o) % d = 1 := by
  have h := good_mod hg hd hd1 hdn
  have hreduce : 2 ^ (n - 1) ≡ 2 ^ ((n - 1) % o) [MOD d] := calc
    2 ^ (n - 1) = 2 ^ ((n - 1) % o + o * ((n - 1) / o)) :=
      congrArg (fun e : ℕ => 2 ^ e) (Nat.mod_add_div (n - 1) o).symm
    _ = 2 ^ ((n - 1) % o) * (2 ^ o) ^ ((n - 1) / o) := by rw [pow_add, pow_mul]
    _ ≡ 2 ^ ((n - 1) % o) * 1 ^ ((n - 1) / o) [MOD d] :=
      (Nat.ModEq.refl _).mul (hperiod.pow _)
    _ = 2 ^ ((n - 1) % o) := by simp
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt hd1] using hreduce.symm.trans h

private theorem no_nine {n : ℕ} (hg : Good n) (hn : 9 < n)
    (h3 : n % 3 = 0) (h2 : n % 2 = 1) : n % 9 ≠ 0 := by
  intro hz
  have h := period_condition hg (d := 9) (o := 6)
    (by decide) hn (Nat.dvd_of_mod_eq_zero hz) (by decide)
  have hexp : (n - 1) % 6 = 2 := by omega
  rw [hexp] at h
  norm_num at h

private theorem residues180 {m : ℕ} (hm : 43 ≤ m)
    (h20 : m % 20 = 3) (h3 : m % 3 ≠ 1)
    (hall : ∀ i : ℕ, i < 5 → Good (m + 2 * i)) :
    m % 180 = 83 ∨ m % 180 = 123 ∨ m % 180 = 143 := by
  by_cases hm3 : m % 3 = 0
  · have h0 : m % 9 ≠ 0 :=
      no_nine (by simpa using hall 0 (by decide)) (by omega) hm3 (by omega)
    have h6 : (m + 6) % 9 ≠ 0 :=
      no_nine (hall 3 (by decide)) (by omega) (by omega) (by omega)
    have h9 : m % 9 = 6 := by omega
    omega
  · have h4 : (m + 4) % 9 ≠ 0 :=
      no_nine (hall 2 (by decide)) (by omega) (by omega) (by omega)
    have h9 : m % 9 = 2 ∨ m % 9 = 8 := by omega
    omega

private def residue (j : Fin 3) : ℕ :=
  if j.val = 0 then 83 else if j.val = 1 then 123 else 143

private def pow2Mod (d e : ℕ) : ℕ :=
  if e = 0 then 1 % d
  else
    let t := pow2Mod d (e / 2)
    (t * t * (if e % 2 = 0 then 1 else 2)) % d
termination_by e
decreasing_by omega

private theorem pow2Mod_correct (d e : ℕ) : pow2Mod d e = 2 ^ e % d := by
  rw [pow2Mod]
  split
  · next h => simp [h]
  · next h =>
      have he : e / 2 + e / 2 + e % 2 = e := by omega
      have hp : (2 : ℕ)^(e % 2) = (if e % 2 = 0 then 1 else 2) := by
        split
        · next hh => simp [hh]
        · next hh =>
            have h1 : e % 2 = 1 := by omega
            simp [h1]
      have ht : pow2Mod d (e / 2) ≡ 2 ^ (e / 2) [MOD d] := by
        rw [pow2Mod_correct]
        exact Nat.mod_modEq _ _
      calc
        _ = (2^(e / 2) * 2^(e / 2) * (if e % 2 = 0 then 1 else 2)) % d :=
          (ht.mul ht).mul (Nat.ModEq.refl _)
        _ = _ := by rw [← hp, ← pow_add, ← pow_add, he]
termination_by e
decreasing_by omega

private def witnesses : Array (ℕ × ℕ) := #[
  (4, 13), (1, 25), (2, 7), (1, 53), (1, 61), (3, 7), (4, 41), (0, 7), (2, 13), (0, 7),
  (1, 7), (3, 13), (0, 11), (2, 11), (3, 11), (2, 7), (3, 7), (0, 7), (3, 7), (4, 7),
  (1, 25), (0, 17), (4, 13), (2, 7), (3, 11), (1, 313), (3, 7), (1, 11), (0, 7), (2, 19),
  (0, 7), (1, 7), (2, 11), (2, 13), (3, 19), (0, 11), (2, 7), (3, 7), (0, 7), (3, 7),
  (4, 7), (0, 13), (2, 11), (1, 23), (2, 7), (0, 11), (2, 11), (3, 7), (2, 23), (0, 7),
  (1, 11), (0, 7), (1, 7), (4, 13), (1, 19), (2, 13), (0, 17), (2, 7), (3, 7), (0, 7),
  (3, 7), (4, 7), (0, 19), (4, 49), (1, 11), (2, 7), (0, 13), (1, 19), (3, 7), (1, 25),
  (0, 7), (4, 613), (0, 7), (1, 7), (4, 17), (2, 11), (0, 23), (1, 929), (2, 7), (3, 7),
  (0, 7), (3, 7), (4, 7), (1, 11), (3, 23), (1, 1033), (2, 7), (2, 29), (0, 13), (3, 7),
  (3, 11), (0, 7), (4, 13), (0, 7), (1, 7), (2, 23), (1, 167), (1, 11), (2, 11), (2, 7),
  (3, 7), (0, 7), (3, 7), (4, 7), (1, 179), (0, 13), (1, 25), (2, 7), (2, 11), (0, 31),
  (3, 7), (0, 11), (0, 7), (3, 11), (0, 7), (1, 7), (1, 11), (4, 13), (2, 1021), (0, 13),
  (2, 7), (3, 7), (0, 7), (3, 7), (4, 7), (2, 13), (1, 11), (3, 11), (2, 7), (1, 25),
  (1, 11), (3, 7), (2, 17), (0, 7), (0, 11), (0, 7), (1, 7), (1, 17), (1, 239), (4, 13),
  (1, 25), (2, 7), (3, 7), (0, 7), (3, 7), (4, 7), (3, 11), (0, 29), (0, 11), (2, 7),
  (2, 13), (1, 25), (3, 7), (3, 13), (0, 7), (3, 19), (0, 7), (1, 7), (0, 13), (1, 11),
  (3, 11), (0, 23), (2, 7), (3, 7), (0, 7), (3, 7), (4, 7), (0, 11), (1, 19), (1, 13),
  (2, 7), (3, 79), (2, 13), (3, 7), (2, 11), (0, 7), (4, 17), (0, 7), (1, 7), (3, 11),
  (2, 19), (0, 11), (1, 11), (2, 7), (3, 7), (0, 7), (3, 7), (4, 7), (3, 43), (3, 11),
  (1, 2293), (2, 7), (1, 11), (3, 11), (3, 7), (4, 13), (0, 7), (2, 11), (0, 7), (1, 7),
  (0, 11), (4, 29), (3, 17), (2, 13), (2, 7), (3, 7), (0, 7), (3, 7), (4, 7), (4, 13),
  (0, 11), (2, 11), (2, 7), (3, 17), (0, 11), (3, 7), (4, 421), (0, 7), (2, 17), (0, 7),
  (1, 7), (0, 37), (3, 11), (2, 17), (4, 19), (2, 7), (3, 7), (0, 7), (3, 7), (4, 7),
  (2, 11), (3, 13), (4, 17), (2, 7), (4, 13), (2, 31), (3, 7), (2, 19), (0, 7), (1, 17),
  (0, 7), (1, 7), (2, 13), (0, 11), (2, 11), (3, 11), (2, 7), (3, 7), (0, 7), (3, 7),
  (4, 7), (2, 47), (2, 37), (3, 13), (2, 7), (3, 11), (4, 13), (3, 7), (1, 11), (0, 7),
  (0, 17), (0, 7), (1, 7), (2, 11), (1, 25), (0, 17), (0, 11), (2, 7), (3, 7), (0, 7),
  (3, 7), (4, 7), (0, 59), (2, 11), (2, 17), (2, 7), (0, 11), (2, 11), (3, 7), (1, 25),
  (0, 7), (1, 11), (0, 7), (1, 7), (3, 13), (2, 17), (1, 13), (4, 13), (2, 7), (3, 7),
  (0, 7), (3, 7), (4, 7), (0, 29), (4, 17), (1, 11), (2, 7), (2, 47), (4, 29), (3, 7),
  (0, 13), (0, 7), (2, 23), (0, 7), (1, 7), (4, 23), (2, 11), (4, 41), (2, 31), (2, 7),
  (3, 7), (0, 7), (3, 7), (4, 7), (1, 11), (3, 17), (0, 17), (2, 7), (3, 29), (3, 19),
  (3, 7), (3, 11), (0, 7), (3, 13), (0, 7), (1, 7), (4, 13), (0, 17), (1, 11), (2, 11),
  (2, 7), (3, 7), (0, 7), (3, 7), (4, 7), (1, 23), (2, 17), (4, 103), (2, 7), (2, 11),
  (0, 19), (3, 7), (0, 11), (0, 7), (3, 11), (0, 7), (1, 7), (1, 11), (3, 13), (3, 47),
  (3, 17), (2, 7), (3, 7), (0, 7), (3, 7), (4, 7), (1, 47), (1, 11), (3, 11), (2, 7),
  (3, 23), (1, 11), (3, 7), (3, 19), (0, 7), (0, 11), (0, 7), (1, 7), (0, 23), (1, 25),
  (3, 13), (2, 17), (2, 7), (3, 7), (0, 7), (3, 7), (4, 7), (3, 11), (0, 13), (0, 11),
  (2, 7), (3, 53), (0, 47), (3, 7), (2, 13), (0, 7), (2, 59), (0, 7), (1, 7), (0, 61),
  (1, 11), (3, 11), (0, 13), (2, 7), (3, 7), (0, 7), (3, 7), (4, 7), (0, 11), (1, 25),
  (0, 13), (2, 7), (3, 43), (1, 13), (3, 7), (2, 11), (0, 7), (3, 23), (0, 7), (1, 7),
  (3, 11), (1, 49), (0, 11), (1, 11), (2, 7), (3, 7), (0, 7), (3, 7), (4, 7), (1, 719),
  (3, 11), (1, 25), (2, 7), (1, 11), (3, 11), (3, 7), (3, 13), (0, 7), (2, 11), (0, 7),
  (1, 7), (0, 11), (3, 31), (3, 19), (4, 29), (2, 7), (3, 7), (0, 7), (3, 7), (4, 7),
  (3, 13), (0, 11), (2, 11), (2, 7), (1, 25), (0, 11), (3, 7), (4, 17), (0, 7), (0, 59),
  (0, 7), (1, 7), (3, 17), (3, 11), (0, 19), (1, 25), (2, 7), (3, 7), (0, 7), (3, 7),
  (4, 7), (2, 11), (2, 13), (1, 5569), (2, 7), (3, 13), (1, 19), (3, 7), (4, 13), (0, 7),
  (0, 13), (0, 7), (1, 7), (2, 17), (0, 11), (2, 11), (3, 11), (2, 7), (3, 7), (0, 7),
  (3, 7), (4, 7), (4, 13), (3, 41), (2, 13), (2, 7), (3, 11), (3, 13), (3, 7), (1, 11),
  (0, 7), (3, 37), (0, 7), (1, 7), (2, 11), (0, 13), (4, 23), (0, 11), (2, 7), (3, 7),
  (0, 7), (3, 7), (4, 7), (1, 863), (2, 11), (0, 29), (2, 7), (0, 11), (2, 11), (3, 7),
  (1, 17), (0, 7), (1, 11), (0, 7), (1, 7), (2, 13), (0, 37), (0, 13), (3, 13), (2, 7),
  (3, 7), (0, 7), (3, 7), (4, 7), (2, 17), (3, 31), (1, 11), (2, 7), (0, 23), (4, 13),
  (3, 7), (0, 17), (0, 7), (4, 17), (0, 7), (1, 7), (1, 41), (2, 11), (4, 17), (1, 6473),
  (2, 7), (3, 7), (0, 7), (3, 7), (4, 7), (1, 11), (4, 13), (3, 19), (2, 7), (4, 17),
  (2, 43), (3, 7), (3, 11), (0, 7), (2, 13), (0, 7), (1, 7), (3, 13), (1, 49), (1, 11),
  (2, 11), (2, 7), (3, 7), (0, 7), (3, 7), (4, 7), (0, 17), (1, 19), (4, 13), (2, 7),
  (2, 11), (0, 17), (3, 7), (0, 11), (0, 7), (3, 11), (0, 7), (1, 7), (1, 11), (2, 13),
  (2, 17), (4, 23), (2, 7), (3, 7), (0, 7), (3, 7), (4, 7), (0, 13), (1, 11), (3, 11),
  (2, 7), (2, 17), (1, 11), (3, 7), (1, 25), (0, 7), (0, 11), (0, 7), (1, 7), (4, 13),
  (4, 17), (2, 13), (3, 37), (2, 7), (3, 7), (0, 7), (3, 7), (4, 7), (3, 11), (1, 25),
  (0, 11), (2, 7), (0, 13), (4, 43), (3, 7), (0, 31), (0, 7), (0, 17), (0, 7), (1, 7),
  (1, 25), (1, 11), (3, 11), (4, 19), (2, 7), (3, 7), (0, 7), (3, 7), (4, 7), (0, 11),
  (0, 43), (2, 17), (2, 7), (0, 17), (0, 13), (3, 7), (2, 11), (0, 7), (4, 13), (0, 7),
  (1, 7), (3, 11), (2, 17), (0, 11), (1, 11), (2, 7), (3, 7), (0, 7), (3, 7), (4, 7),
  (4, 23), (3, 11), (0, 37), (2, 7), (1, 11), (3, 11), (3, 7), (2, 13), (0, 7), (2, 11),
  (0, 7), (1, 7), (0, 11), (4, 13), (1, 23), (0, 13), (2, 7), (3, 7), (0, 7), (3, 7),
  (4, 7), (2, 13), (0, 11), (2, 11), (2, 7), (3, 37), (0, 11), (3, 7), (1, 31), (0, 7),
  (4, 19), (0, 7), (1, 7), (1, 59), (3, 11), (4, 13), (4, 17), (2, 7), (3, 7), (0, 7),
  (3, 7), (4, 7), (2, 11), (2, 17), (1, 19), (2, 7), (2, 13), (0, 23), (3, 7), (3, 13),
  (0, 7), (4, 49), (0, 7), (1, 7), (0, 13), (0, 11), (2, 11), (3, 11), (2, 7), (3, 7),
  (0, 7), (3, 7), (4, 7), (3, 13), (1, 17), (1, 13), (2, 7), (3, 11), (2, 13), (3, 7),
  (1, 11), (0, 7), (3, 67), (0, 7), (1, 7), (2, 11), (0, 19), (2, 79), (0, 11), (2, 7),
  (3, 7), (0, 7), (3, 7), (4, 7), (2, 37), (2, 11), (3, 23), (2, 7), (0, 11), (2, 11),
  (3, 7), (4, 13), (0, 7), (1, 11), (0, 7), (1, 7), (0, 19), (0, 83), (0, 71), (2, 13),
  (2, 7), (3, 7), (0, 7), (3, 7), (4, 7), (4, 13), (0, 29), (1, 11), (2, 7), (1, 25),
  (3, 13), (3, 7), (3, 19), (0, 7), (4, 6553), (0, 7), (1, 7), (0, 41), (2, 11), (2, 23),
  (0, 17), (2, 7), (3, 7), (0, 7), (3, 7), (4, 7), (1, 11), (3, 13), (1, 9349), (2, 7),
  (4, 13), (1, 25), (3, 7), (3, 11), (0, 7), (2, 23), (0, 7), (1, 7), (2, 13), (1, 25),
  (1, 11), (2, 11), (2, 7), (3, 7), (0, 7), (3, 7), (4, 7), (2, 41), (4, 49), (3, 13),
  (2, 7), (2, 11), (4, 13), (3, 7), (0, 11), (0, 7), (3, 11), (0, 7), (1, 7), (1, 11),
  (4, 23), (1, 25), (3, 41), (2, 7), (3, 7), (0, 7), (3, 7), (4, 7), (1, 61), (1, 11),
  (3, 11), (2, 7), (1, 41), (1, 11), (3, 7), (3, 17), (0, 7), (0, 11), (0, 7), (1, 7),
  (3, 13), (3, 199), (1, 13), (4, 13)
]

private def WitnessOK (t : ℕ) (j : Fin 3) : Prop :=
  let w := witnesses[t * 3 + j.val]?.getD (0, 0)
  let n := 180 * t + residue j + 2 * w.1
  w.1 < 5 ∧ 1 < w.2 ∧ w.2 < n ∧ w.2 ∣ n ∧ pow2Mod w.2 (n - 1) ≠ 1

private instance (t : ℕ) (j : Fin 3) : Decidable (WitnessOK t j) := by
  unfold WitnessOK
  infer_instance

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem chunk0 : ∀ t : Fin 35, ∀ j : Fin 3, WitnessOK (0 + t.val) j := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem chunk1 : ∀ t : Fin 35, ∀ j : Fin 3, WitnessOK (35 + t.val) j := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem chunk2 : ∀ t : Fin 35, ∀ j : Fin 3, WitnessOK (70 + t.val) j := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem chunk3 : ∀ t : Fin 35, ∀ j : Fin 3, WitnessOK (105 + t.val) j := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem chunk4 : ∀ t : Fin 35, ∀ j : Fin 3, WitnessOK (140 + t.val) j := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem chunk5 : ∀ t : Fin 35, ∀ j : Fin 3, WitnessOK (175 + t.val) j := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem chunk6 : ∀ t : Fin 35, ∀ j : Fin 3, WitnessOK (210 + t.val) j := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem chunk7 : ∀ t : Fin 33, ∀ j : Fin 3, WitnessOK (245 + t.val) j := by
  decide +kernel

private theorem band_certificate (t : Fin 278) (j : Fin 3) : WitnessOK t.val j := by
  by_cases h0 : t.val < 35
  · have hc := chunk0 ⟨t.val - 0, by omega⟩ j
    change WitnessOK (0 + (t.val - 0)) j at hc
    rwa [show 0 + (t.val - 0) = t.val by omega] at hc
  by_cases h1 : t.val < 70
  · have hc := chunk1 ⟨t.val - 35, by omega⟩ j
    change WitnessOK (35 + (t.val - 35)) j at hc
    rwa [show 35 + (t.val - 35) = t.val by omega] at hc
  by_cases h2 : t.val < 105
  · have hc := chunk2 ⟨t.val - 70, by omega⟩ j
    change WitnessOK (70 + (t.val - 70)) j at hc
    rwa [show 70 + (t.val - 70) = t.val by omega] at hc
  by_cases h3 : t.val < 140
  · have hc := chunk3 ⟨t.val - 105, by omega⟩ j
    change WitnessOK (105 + (t.val - 105)) j at hc
    rwa [show 105 + (t.val - 105) = t.val by omega] at hc
  by_cases h4 : t.val < 175
  · have hc := chunk4 ⟨t.val - 140, by omega⟩ j
    change WitnessOK (140 + (t.val - 140)) j at hc
    rwa [show 140 + (t.val - 140) = t.val by omega] at hc
  by_cases h5 : t.val < 210
  · have hc := chunk5 ⟨t.val - 175, by omega⟩ j
    change WitnessOK (175 + (t.val - 175)) j at hc
    rwa [show 175 + (t.val - 175) = t.val by omega] at hc
  by_cases h6 : t.val < 245
  · have hc := chunk6 ⟨t.val - 210, by omega⟩ j
    change WitnessOK (210 + (t.val - 210)) j at hc
    rwa [show 210 + (t.val - 210) = t.val by omega] at hc
  have hc := chunk7 ⟨t.val - 245, by omega⟩ j
  change WitnessOK (245 + (t.val - 245)) j at hc
  rwa [show 245 + (t.val - 245) = t.val by omega] at hc

private theorem band_excluded {m : ℕ} (hm : m < 50040)
    (hres : m % 180 = 83 ∨ m % 180 = 123 ∨ m % 180 = 143)
    (hall : ∀ i : ℕ, i < 5 → Good (m + 2 * i)) : False := by
  obtain ⟨j, hj⟩ : ∃ j : Fin 3, m % 180 = residue j := by
    rcases hres with h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
  let t : Fin 278 := ⟨m / 180, by omega⟩
  have hmt : 180 * (m / 180) + residue j = m := by omega
  let w := witnesses[t.val * 3 + j.val]?.getD (0, 0)
  have hc := band_certificate t j
  change w.1 < 5 ∧ 1 < w.2 ∧ w.2 < 180 * (m / 180) + residue j + 2 * w.1 ∧
    w.2 ∣ 180 * (m / 180) + residue j + 2 * w.1 ∧
    pow2Mod w.2 (180 * (m / 180) + residue j + 2 * w.1 - 1) ≠ 1 at hc
  rw [hmt] at hc
  obtain ⟨hi, hd1, hdn, hd, hbad⟩ := hc
  apply hbad
  rw [pow2Mod_correct]
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt hd1] using good_mod (hall _ hi) hd hd1 hdn

private def periods : List (ℕ × ℕ) :=
  [(7, 3), (9, 6), (11, 10), (13, 12), (17, 8), (19, 18), (23, 11),
        (25, 20), (29, 28), (31, 5), (37, 36), (41, 20), (43, 14), (47, 23),
        (49, 21), (53, 52), (59, 58), (61, 60), (67, 66), (71, 35), (73, 9),
        (79, 39), (83, 82), (89, 11), (97, 48), (101, 100), (103, 51), (107, 106),
        (109, 36), (113, 28), (121, 110), (125, 100), (127, 7)]

private theorem periods_sound :
    ∀ po ∈ periods, 1 < po.1 ∧ po.1 ≤ 127 ∧ 2 ^ po.2 ≡ 1 [MOD po.1] := by
  decide +kernel

/-- Large survivors with first term congruent to 83 modulo 180. -/
def H1 : Prop :=
  ∀ m : ℕ, 50040 ≤ m → m % 180 = 83 →
    (∀ i < 5, ∀ po ∈ ([(7, 3), (9, 6), (11, 10), (13, 12), (17, 8), (19, 18), (23, 11),
        (25, 20), (29, 28), (31, 5), (37, 36), (41, 20), (43, 14), (47, 23),
        (49, 21), (53, 52), (59, 58), (61, 60), (67, 66), (71, 35), (73, 9),
        (79, 39), (83, 82), (89, 11), (97, 48), (101, 100), (103, 51), (107, 106),
        (109, 36), (113, 28), (121, 110), (125, 100), (127, 7)] : List (ℕ × ℕ)),
      po.1 ∣ m + 2 * i → 2 ^ ((m + 2 * i - 1) % po.2) % po.1 = 1) →
    ¬ ∀ i : ℕ, i < 5 → Good (m + 2 * i)

/-- Large survivors with first term congruent to 123 modulo 180. -/
def H2 : Prop :=
  ∀ m : ℕ, 50040 ≤ m → m % 180 = 123 →
    (∀ i < 5, ∀ po ∈ ([(7, 3), (9, 6), (11, 10), (13, 12), (17, 8), (19, 18), (23, 11),
        (25, 20), (29, 28), (31, 5), (37, 36), (41, 20), (43, 14), (47, 23),
        (49, 21), (53, 52), (59, 58), (61, 60), (67, 66), (71, 35), (73, 9),
        (79, 39), (83, 82), (89, 11), (97, 48), (101, 100), (103, 51), (107, 106),
        (109, 36), (113, 28), (121, 110), (125, 100), (127, 7)] : List (ℕ × ℕ)),
      po.1 ∣ m + 2 * i → 2 ^ ((m + 2 * i - 1) % po.2) % po.1 = 1) →
    ¬ ∀ i : ℕ, i < 5 → Good (m + 2 * i)

/-- Large survivors with first term congruent to 143 modulo 180. -/
def H3 : Prop :=
  ∀ m : ℕ, 50040 ≤ m → m % 180 = 143 →
    (∀ i < 5, ∀ po ∈ ([(7, 3), (9, 6), (11, 10), (13, 12), (17, 8), (19, 18), (23, 11),
        (25, 20), (29, 28), (31, 5), (37, 36), (41, 20), (43, 14), (47, 23),
        (49, 21), (53, 52), (59, 58), (61, 60), (67, 66), (71, 35), (73, 9),
        (79, 39), (83, 82), (89, 11), (97, 48), (101, 100), (103, 51), (107, 106),
        (109, 36), (113, 28), (121, 110), (125, 100), (127, 7)] : List (ℕ × ℕ)),
      po.1 ∣ m + 2 * i → 2 ^ ((m + 2 * i - 1) % po.2) % po.1 = 1) →
    ¬ ∀ i : ℕ, i < 5 → Good (m + 2 * i)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a230668_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 h3c m hm h20 h3 _ hall
  have hres := residues180 hm h20 h3 hall
  by_cases hbound : m < 50040
  · exact band_excluded hbound hres hall
  have hs (i : ℕ) (hi : i < 5) (po : ℕ × ℕ) (hpo : po ∈ periods)
      (hd : po.1 ∣ m + 2 * i) : 2 ^ ((m + 2 * i - 1) % po.2) % po.1 = 1 := by
    obtain ⟨hd1, hd127, hperiod⟩ := periods_sound po hpo
    exact period_condition (hall i hi) hd1 (by omega) hd hperiod
  rcases hres with h | h | h
  · exact h1 m (by omega) h hs hall
  · exact h2 m (by omega) h hs hall
  · exact h3c m (by omega) h hs hall

end OMA.R_oeis_a230668_R1_H1_R1_H1_R1_H2_R1
