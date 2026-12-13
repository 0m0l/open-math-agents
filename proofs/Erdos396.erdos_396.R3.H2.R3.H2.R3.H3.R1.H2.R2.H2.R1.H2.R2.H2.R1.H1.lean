import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1_H2_R2_H2_R1
import Mathlib

theorem key_zero (p : ℕ) (F : ℕ → ℕ → ℕ → ℕ)
    (h0 : ∀ c h, F 0 c h = if 0 < h then 1 else 0)
    (hs : ∀ R c h, F (R + 1) c h = ((p + 1 - c) / 2) * F R 0 h + (p - (p + 1 - c) / 2) * F R 1 (h - 1)) :
    ∀ R c, F R c 0 = 0 := by
  intro R
  induction R with
  | zero => intro c; simp [h0]
  | succ R ih => intro c; rw [hs]; simp [ih]

theorem key_bound (p : ℕ) (hp : 11 ≤ p) (F : ℕ → ℕ → ℕ → ℕ)
    (h0 : ∀ c h, F 0 c h = if 0 < h then 1 else 0)
    (hs : ∀ R c h, F (R + 1) c h = ((p + 1 - c) / 2) * F R 0 h + (p - (p + 1 - c) / 2) * F R 1 (h - 1)) :
    ∀ R c h, 22 ^ R * F R c h ≤ 2 ^ h * (17 * p) ^ R := by
  intro R
  induction R with
  | zero =>
    intro c h
    rw [h0]
    split_ifs with hh
    · simp; exact Nat.one_le_two_pow
    · simp
  | succ R ih =>
    intro c h
    rcases Nat.eq_zero_or_pos h with rfl | hpos
    · rw [key_zero p F h0 hs]; simp
    · obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
      rw [hs]
      simp only [Nat.add_sub_cancel]
      have i1 := ih 0 (h' + 1)
      have i2 := ih 1 h'
      have hz : 2 * ((p + 1 - c) / 2) ≤ p + 1 := by omega
      generalize (p + 1 - c) / 2 = z at *
      obtain ⟨w, rfl⟩ : ∃ w, p = z + w := ⟨p - z, by omega⟩
      simp only [Nat.add_sub_cancel_left] at *
      have e1 := Nat.mul_le_mul_left z i1
      have e2 := Nat.mul_le_mul_left w i2
      have : 22 ^ (R + 1) * (z * F R 0 (h' + 1) + w * F R 1 h') =
          22 * (z * (22 ^ R * F R 0 (h' + 1)) + w * (22 ^ R * F R 1 h')) := by ring
      rw [this]
      have e3 : 22 * (z * (22 ^ R * F R 0 (h' + 1)) + w * (22 ^ R * F R 1 h')) ≤
          22 * (z * (2 ^ (h' + 1) * (17 * (z + w)) ^ R) + w * (2 ^ h' * (17 * (z + w)) ^ R)) := by
        omega
      refine e3.trans ?_
      have : 2 ^ (h' + 1) * (17 * (z + w)) ^ (R + 1) =
          2 * 17 * (z + w) * (2 ^ h' * (17 * (z + w)) ^ R) := by ring
      rw [this]
      have : z * (2 ^ (h' + 1) * (17 * (z + w)) ^ R) + w * (2 ^ h' * (17 * (z + w)) ^ R) =
          (2 * z + w) * (2 ^ h' * (17 * (z + w)) ^ R) := by ring
      rw [this]
      generalize 2 ^ h' * (17 * (z + w)) ^ R = D
      have hw : 5 ≤ w := by omega
      have hzw : 10 * z ≤ 12 * w := by omega
      have : 22 * (2 * z + w) ≤ 2 * 17 * (z + w) := by omega
      calc 22 * ((2 * z + w) * D) = (22 * (2 * z + w)) * D := by ring
        _ ≤ (2 * 17 * (z + w)) * D := Nat.mul_le_mul_right D this

def Fn (p : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ h => if 0 < h then 1 else 0)
    (fun _ f c h => let z := (p + 1 - c) / 2; z * f 0 h + (p - z) * f 1 (h - 1))

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1_H2_R2_H2_R1.H1 := by
  intro p R c h hp
  show 22 ^ R * Fn p R c h ≤ 2 ^ h * (17 * p) ^ R
  have hp' : 11 ≤ p := hp
  exact key_bound p hp' (Fn p) (fun _ _ => rfl) (fun _ _ _ => rfl) R c h
