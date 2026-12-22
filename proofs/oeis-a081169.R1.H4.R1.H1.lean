import OMAReductions.R_oeis_a081169_R1_H4_R1

/-!
# Proof of `oeis-a081169.R1.H4.R1.H1`

Each of the 57 listed residue classes `y = 8192 * q + r` descends strictly below `y`
in at most 21 iterates of `tmap`. We track affine expressions `a * q + b` symbolically:
while `a` is even, the parity of `a * q + b` depends only on `b`, so `tmap (a * q + b)`
is exact as an affine function of `q`. Once `a < 8192` and `b < r`, we have
`a * q + b < 8192 * q + r` for every `q : ℕ`. Kernel reduction (`decide`) certifies all
57 residues uniformly.
-/

namespace OMA.P_oeis_a081169_R1_H4_R1_H1

open OMA.S_oeis_a081169 OMA.R_oeis_a081169_R1_H4_R1

private def symStep (a b : ℕ) : Option (ℕ × ℕ) :=
  if a % 2 = 0 then
    if b % 2 = 0 then some (a / 2, b / 2)
    else if 1 ≤ b then some (3 * a, 3 * b - 1) else none
  else none

private lemma symStep_sound {a b a' b' : ℕ} (q : ℕ)
    (h : symStep a b = some (a', b')) :
    tmap (a * q + b) = a' * q + b' := by
  unfold symStep at h
  split_ifs at h with ha hb h1
  · cases h
    unfold tmap
    have ha2 : a = 2 * (a / 2) := by omega
    have hmul : a * q = 2 * (a / 2 * q) := by
      calc a * q = 2 * (a / 2) * q := by rw [← ha2]
        _ = 2 * (a / 2 * q) := by ring
    have hev : (a * q + b) % 2 = 0 := by rw [hmul]; omega
    rw [if_pos hev, hmul]
    omega
  · cases h
    unfold tmap
    have ha2 : a = 2 * (a / 2) := by omega
    have hmul : a * q = 2 * (a / 2 * q) := by
      calc a * q = 2 * (a / 2) * q := by rw [← ha2]
        _ = 2 * (a / 2 * q) := by ring
    have hodd : ¬ (a * q + b) % 2 = 0 := by rw [hmul]; omega
    rw [if_neg hodd]
    have h3 : 3 * (a * q + b) = 3 * a * q + 3 * b := by ring
    omega

private def checkDescent : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel + 1, a, b, r =>
    if a < 8192 ∧ b < r then true
    else
      match symStep a b with
      | none => false
      | some (a', b') => checkDescent fuel a' b' r

private lemma checkDescent_sound : ∀ fuel a b r q,
    checkDescent fuel a b r = true →
    ∃ k : ℕ, (tmap^[k]) (a * q + b) < 8192 * q + r
  | 0, _, _, _, _, h => by simp [checkDescent] at h
  | fuel + 1, a, b, r, q, h => by
    unfold checkDescent at h
    split_ifs at h with hlt
    · refine ⟨0, ?_⟩
      simp only [Function.iterate_zero_apply]
      have hmul : a * q ≤ 8192 * q := Nat.mul_le_mul_right q (Nat.le_of_lt hlt.1)
      omega
    · cases hstep : symStep a b with
      | none => simp [hstep] at h
      | some ab =>
        rcases ab with ⟨a', b'⟩
        simp only [hstep] at h
        obtain ⟨k, hk⟩ := checkDescent_sound fuel a' b' r q h
        refine ⟨k + 1, ?_⟩
        rw [Function.iterate_succ_apply, symStep_sound q hstep]
        exact hk

private def targetResidues : List ℕ :=
  [209, 225, 449, 737, 977, 1233, 1473, 1505, 1509, 1745, 1761, 2241, 2257, 2273, 2497, 2753, 2785,
   3009, 3265, 3281, 3521, 3809, 4033, 4289, 4305, 4545, 4833, 5057, 5073, 5329, 5569, 5585, 5601,
   5605, 5841, 5857, 5861, 6097, 6113, 6117, 6337, 6353, 6369, 6593, 6625, 6629, 6865, 6881, 7105,
   7121, 7377, 7393, 7617, 7649, 7653, 7889, 7905]

private lemma all_targetResidues_descend :
    targetResidues.all (fun r => checkDescent 25 8192 r r) = true := by
  decide

theorem main : OMA.R_oeis_a081169_R1_H4_R1.H1 := by
  intro y _ _ _ hmem
  have hcheck : checkDescent 25 8192 (y % 8192) (y % 8192) = true :=
    List.all_eq_true.mp all_targetResidues_descend (y % 8192) hmem
  have hy : 8192 * (y / 8192) + y % 8192 = y := Nat.div_add_mod y 8192
  obtain ⟨k, hk⟩ := checkDescent_sound 25 8192 (y % 8192) (y % 8192) (y / 8192) hcheck
  rw [hy] at hk
  exact ⟨k, hk⟩

end OMA.P_oeis_a081169_R1_H4_R1_H1

theorem OMA.solution : OMA.R_oeis_a081169_R1_H4_R1.H1 :=
  OMA.P_oeis_a081169_R1_H4_R1_H1.main
