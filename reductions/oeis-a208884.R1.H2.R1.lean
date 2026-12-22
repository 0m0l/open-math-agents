import OMAReductions.R_oeis_a208884_R1

/-!
Replay checked blocks of the odd-part orbit, with shared verified boundary values.
The finite certificate resolves all but seven of the odd targets from 305 through 601.
-/

namespace OMA.R_oeis_a208884_R1_H2_R1

open OMA.S_oeis_a208884

private def strip : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => if x % 2 = 0 then strip k (x / 2) else x

private theorem strip_zero (k : ℕ) : strip k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [strip] using ih

private theorem oddPart_even (x : ℕ) (hx : 0 < x) (he : x % 2 = 0) :
    oddPart (x / 2) = oddPart x := by
  let y := x / 2
  have hxy : x = 2 * y := by dsimp [y]; omega
  have hy : y ≠ 0 := by omega
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hval : padicValNat 2 x = 1 + padicValNat 2 y := by
    rw [hxy, padicValNat.mul (by decide : 2 ≠ 0) hy, padicValNat_self]
  change y / 2 ^ padicValNat 2 y = x / 2 ^ padicValNat 2 x
  rw [hval, pow_add, pow_one, hxy, Nat.mul_div_mul_left _ _ (by decide : 0 < 2)]

private theorem strip_eq (k x : ℕ) (hx : x ≤ k) : strip k x = oddPart x := by
  induction k generalizing x with
  | zero =>
    have hz : x = 0 := by omega
    subst x
    rfl
  | succ k ih =>
    by_cases hz : x = 0
    · subst x
      rw [strip_zero]
      rfl
    by_cases he : x % 2 = 0
    · rw [strip, if_pos he, ih _ (by omega), oddPart_even x (by omega) he]
    · have hnd : ¬2 ∣ x := by
        intro h
        exact he (Nat.mod_eq_zero_of_dvd h)
      simp [strip, he, oddPart, padicValNat.eq_zero_of_not_dvd hnd]

private def fastOdd (x : ℕ) : ℕ := strip x x

private theorem fastOdd_eq (x : ℕ) : fastOdd x = oddPart x := strip_eq x x le_rfl

private def run : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | k + 1, n, x => run k (n + 1) (fastOdd (x + (n + 1)))

private theorem next_a (n : ℕ) (hn : 1 ≤ n) :
    a (n + 1) = oddPart (a n + (n + 1)) := by
  cases n with
  | zero => omega
  | succ n => rfl

private theorem run_correct (k n v : ℕ) (hn : 1 ≤ n) (hv : a n = v) :
    a (n + k) = run k n v := by
  induction k generalizing n v with
  | zero => exact hv
  | succ k ih =>
    rw [show n + (k + 1) = n + 1 + k by omega]
    exact ih (n + 1) _ (by omega) (by rw [next_a n hn, hv, fastOdd_eq])


private def anchorArray : Array ℕ := #[
  1, 5, 311, 27, 209, 903, 871, 93, 1371, 855, 813, 763, 649, 141, 813, 849,
  2527, 3245, 197, 859, 2439, 9, 3645, 1467, 1685, 1403, 4909, 683, 4903, 499, 4329, 1519,
  1733, 793, 2233, 6097, 3695, 2193, 4901, 631, 4429, 3359, 7665, 4515, 5161, 6443, 6475, 6277,
  3627, 5717, 727, 9779, 5451, 3735, 5465, 2823, 7951, 1635, 4263, 619, 4315, 7607, 3355, 11395,
  3051, 10839, 6175, 293, 11297, 4645, 10147, 8035, 229, 37, 5227, 7481, 5345, 5059, 10991, 7347,
  3105, 4863, 13519, 15607, 1157, 10721, 367, 10643, 14521, 16417, 10263, 6563, 7621, 6851, 6679, 665,
  2327, 16779, 13879, 47, 5459, 19119, 10757, 3429, 8535, 11041, 10647, 18563, 1381, 5905, 7285, 1897,
  8171, 20807, 12185, 12489, 8043, 4461, 2611, 10637, 12759, 15677, 21377, 7629, 18231, 18027, 12125, 18127,
  24451, 16649, 12227, 23541, 14565, 5753, 4345, 7159, 13361, 22047, 571, 18435, 4515, 10553, 23753, 24085,
  5969, 20245, 12535, 26087, 11827, 27651, 25229, 17575, 2841, 6155, 10169, 14735, 20573, 28089, 23921, 20589,
  8167, 27067, 26097, 28231, 6983, 26453, 977, 28083, 7069, 20719, 11723, 13813, 28907, 9889, 24131, 31963,
  12753, 12899, 23541, 27735, 9211, 26133, 11437, 18147, 30043, 30107, 25645, 21277, 27707, 32365, 10327, 29941,
  1185, 2471, 7943, 18797, 11183, 4765, 35115, 32949, 1263, 1265, 36773, 14037, 30959, 10443, 10457, 6273,
  4753]

private def anchor (i : ℕ) : ℕ := anchorArray[i]?.getD 0

private def StepOK (i : ℕ) : Prop :=
  run 96 (1 + 96 * i) (anchor i) = anchor (i + 1)

private instance (i : ℕ) : Decidable (StepOK i) := by
  unfold StepOK
  infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem step_0 : ∀ j : Fin 16, StepOK (0 + j.val) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem step_16 : ∀ j : Fin 16, StepOK (16 + j.val) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem step_32 : ∀ j : Fin 16, StepOK (32 + j.val) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem step_48 : ∀ j : Fin 16, StepOK (48 + j.val) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem step_64 : ∀ j : Fin 16, StepOK (64 + j.val) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem step_80 : ∀ j : Fin 16, StepOK (80 + j.val) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem step_96 : ∀ j : Fin 16, StepOK (96 + j.val) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem step_112 : ∀ j : Fin 16, StepOK (112 + j.val) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem step_128 : ∀ j : Fin 16, StepOK (128 + j.val) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem step_144 : ∀ j : Fin 16, StepOK (144 + j.val) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem step_160 : ∀ j : Fin 16, StepOK (160 + j.val) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem step_176 : ∀ j : Fin 16, StepOK (176 + j.val) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem step_192 : ∀ j : Fin 16, StepOK (192 + j.val) := by
  decide

private theorem steps_ok (i : ℕ) (hi : i < 208) : StepOK i := by
  by_cases h0 : i < 16
  · have hh := step_0 ⟨i - 0, by omega⟩
    have he : 0 + (i - 0) = i := by omega
    simpa only [he] using hh
  by_cases h16 : i < 32
  · have hh := step_16 ⟨i - 16, by omega⟩
    have he : 16 + (i - 16) = i := by omega
    simpa only [he] using hh
  by_cases h32 : i < 48
  · have hh := step_32 ⟨i - 32, by omega⟩
    have he : 32 + (i - 32) = i := by omega
    simpa only [he] using hh
  by_cases h48 : i < 64
  · have hh := step_48 ⟨i - 48, by omega⟩
    have he : 48 + (i - 48) = i := by omega
    simpa only [he] using hh
  by_cases h64 : i < 80
  · have hh := step_64 ⟨i - 64, by omega⟩
    have he : 64 + (i - 64) = i := by omega
    simpa only [he] using hh
  by_cases h80 : i < 96
  · have hh := step_80 ⟨i - 80, by omega⟩
    have he : 80 + (i - 80) = i := by omega
    simpa only [he] using hh
  by_cases h96 : i < 112
  · have hh := step_96 ⟨i - 96, by omega⟩
    have he : 96 + (i - 96) = i := by omega
    simpa only [he] using hh
  by_cases h112 : i < 128
  · have hh := step_112 ⟨i - 112, by omega⟩
    have he : 112 + (i - 112) = i := by omega
    simpa only [he] using hh
  by_cases h128 : i < 144
  · have hh := step_128 ⟨i - 128, by omega⟩
    have he : 128 + (i - 128) = i := by omega
    simpa only [he] using hh
  by_cases h144 : i < 160
  · have hh := step_144 ⟨i - 144, by omega⟩
    have he : 144 + (i - 144) = i := by omega
    simpa only [he] using hh
  by_cases h160 : i < 176
  · have hh := step_160 ⟨i - 160, by omega⟩
    have he : 160 + (i - 160) = i := by omega
    simpa only [he] using hh
  by_cases h176 : i < 192
  · have hh := step_176 ⟨i - 176, by omega⟩
    have he : 176 + (i - 176) = i := by omega
    simpa only [he] using hh
  by_cases h192 : i < 208
  · have hh := step_192 ⟨i - 192, by omega⟩
    have he : 192 + (i - 192) = i := by omega
    simpa only [he] using hh
  omega

set_option maxRecDepth 4096 in
private theorem anchor_correct (i : ℕ) (hi : i ≤ 208) :
    a (1 + 96 * i) = anchor i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [show 1 + 96 * (i + 1) = (1 + 96 * i) + 96 by omega]
    exact (run_correct 96 (1 + 96 * i) (anchor i) (by omega) (ih (by omega))).trans
      (steps_ok i (by omega))

private def hitArray : Array ℕ := #[
  0, 381, 110, 193, 116, 2229, 200, 150, 167, 1353, 0, 138, 169, 210, 118, 124,
  415, 257, 181, 1385, 160, 1961, 4787, 252, 183, 232, 3677, 219, 185, 0, 403, 187,
  351, 196, 140, 3825, 733, 441, 234, 1177, 313, 152, 268, 6877, 176, 335, 226, 142,
  649, 15251, 254, 0, 280, 4725, 14189, 144, 581, 262, 256, 1117, 16123, 5093, 192, 905,
  246, 265, 1139, 2257, 410, 1583, 294, 370, 1327, 384, 164, 283, 312, 224, 202, 178,
  519, 379, 1473, 361, 619, 166, 3455, 7229, 296, 212, 1103, 347, 168, 387, 299, 367,
  13723, 170, 180, 244, 194, 172, 399, 0, 238, 1439, 11861, 274, 8629, 182, 358, 342,
  433, 591, 557, 7327, 184, 309, 250, 2011, 464, 186, 391, 321, 2023, 188, 667, 15331,
  907, 326, 795, 446, 0, 2013, 8007, 288, 373, 220, 360, 408, 417, 405, 575, 426,
  0, 386, 258, 270, 9815]

private def hitAt (i : ℕ) : ℕ := hitArray[i]?.getD 0

private def HitOK (i : ℕ) : Prop :=
  let t := hitAt i
  let q := (t - 1) / 96
  let u := (t - 1) % 96
  (305 + 2 * i ∈ ([305, 325, 363, 407, 511, 569, 593] : List ℕ)) ∨
    (0 < t ∧ q ≤ 208 ∧ run u (1 + 96 * q) (anchor q) = 305 + 2 * i)

private instance (i : ℕ) : Decidable (HitOK i) := by
  unfold HitOK
  infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem hit_0 : ∀ j : Fin 16, HitOK (0 + j.val) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem hit_16 : ∀ j : Fin 16, HitOK (16 + j.val) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem hit_32 : ∀ j : Fin 16, HitOK (32 + j.val) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem hit_48 : ∀ j : Fin 16, HitOK (48 + j.val) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem hit_64 : ∀ j : Fin 16, HitOK (64 + j.val) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem hit_80 : ∀ j : Fin 16, HitOK (80 + j.val) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem hit_96 : ∀ j : Fin 16, HitOK (96 + j.val) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem hit_112 : ∀ j : Fin 16, HitOK (112 + j.val) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem hit_128 : ∀ j : Fin 16, HitOK (128 + j.val) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem hit_144 : ∀ j : Fin 5, HitOK (144 + j.val) := by
  decide

private theorem hits_ok (i : ℕ) (hi : i < 149) : HitOK i := by
  by_cases h0 : i < 16
  · have hh := hit_0 ⟨i - 0, by omega⟩
    have he : 0 + (i - 0) = i := by omega
    simpa only [he] using hh
  by_cases h16 : i < 32
  · have hh := hit_16 ⟨i - 16, by omega⟩
    have he : 16 + (i - 16) = i := by omega
    simpa only [he] using hh
  by_cases h32 : i < 48
  · have hh := hit_32 ⟨i - 32, by omega⟩
    have he : 32 + (i - 32) = i := by omega
    simpa only [he] using hh
  by_cases h48 : i < 64
  · have hh := hit_48 ⟨i - 48, by omega⟩
    have he : 48 + (i - 48) = i := by omega
    simpa only [he] using hh
  by_cases h64 : i < 80
  · have hh := hit_64 ⟨i - 64, by omega⟩
    have he : 64 + (i - 64) = i := by omega
    simpa only [he] using hh
  by_cases h80 : i < 96
  · have hh := hit_80 ⟨i - 80, by omega⟩
    have he : 80 + (i - 80) = i := by omega
    simpa only [he] using hh
  by_cases h96 : i < 112
  · have hh := hit_96 ⟨i - 96, by omega⟩
    have he : 96 + (i - 96) = i := by omega
    simpa only [he] using hh
  by_cases h112 : i < 128
  · have hh := hit_112 ⟨i - 112, by omega⟩
    have he : 112 + (i - 112) = i := by omega
    simpa only [he] using hh
  by_cases h128 : i < 144
  · have hh := hit_128 ⟨i - 128, by omega⟩
    have he : 128 + (i - 128) = i := by omega
    simpa only [he] using hh
  by_cases h144 : i < 149
  · have hh := hit_144 ⟨i - 144, by omega⟩
    have he : 144 + (i - 144) = i := by omega
    simpa only [he] using hh
  omega

/-- The seven small targets not discharged by the certified orbit. -/
def H1 : Prop :=
  ∀ m ∈ ([305, 325, 363, 407, 511, 569, 593] : List ℕ), ∃ n : ℕ, 1 ≤ n ∧ a n = m

/-- All remaining odd targets above the finite window. -/
def H2 : Prop := ∀ m : ℕ, 601 < m → Odd m → ∃ n : ℕ, 1 ≤ n ∧ a n = m

theorem main : H1 → H2 → OMA.R_oeis_a208884_R1.H2 := by
  intro hm1 hm2 m hm hodd
  by_cases htop : 601 < m
  · exact hm2 m htop hodd
  obtain ⟨k, hk⟩ := hodd
  let i := k - 152
  have hi : i < 149 := by dsimp [i]; omega
  have heq : m = 305 + 2 * i := by dsimp [i]; omega
  rw [heq]
  rcases hits_ok i hi with hv | ⟨hpos, hb, hv⟩
  · exact hm1 _ hv
  · let t := hitAt i
    let q := (t - 1) / 96
    let u := (t - 1) % 96
    have ht : 1 ≤ t := hpos
    have hu : 1 + 96 * q + u = t := by
      dsimp [q, u]
      have hp := Nat.mod_add_div (t - 1) 96
      omega
    exact ⟨t, ht, by
      rw [← hu]
      exact (run_correct u (1 + 96 * q) (anchor q) (by omega) (anchor_correct q hb)).trans hv⟩

end OMA.R_oeis_a208884_R1_H2_R1
