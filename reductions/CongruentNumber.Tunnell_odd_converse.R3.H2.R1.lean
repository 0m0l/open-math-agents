import OMAReductions.R_CongruentNumber_Tunnell_odd_converse_R3
import Mathlib

/-
The odd Tunnell comparison separates analytic continuation and the
negative-sign central zero from the positive-sign central-value identity.
In residues five and seven modulo eight both representation sets are empty.
The local count obstruction follows the proof in
`CongruentNumber.Tunnell_odd.R1.H3.R2`.
-/

namespace OMA.R_CongruentNumber_Tunnell_odd_converse_R3_H2_R1

open WeierstrassCurve

/-- Entire continuation with vanishing in the negative-sign residue classes. -/
def H1 : Prop :=
  ∀ n : ℕ, Squarefree n → Odd n →
    ∃ L : ℂ → ℂ, (∀ s, AnalyticAt ℂ L s) ∧
      (∀ s : ℂ, 3 / 2 < s.re → L s =
        (⟨0, 0, 0, -(n : ℚ)^2, 0⟩ : Affine ℚ).LSeries s) ∧
      ((n % 8 = 5 ∨ n % 8 = 7) → L 1 = 0)

/-- The Tunnell zero criterion in the positive-sign residue classes,
excluding primes already removed by the parent reduction. -/
def H2 : Prop :=
  ∀ n : ℕ, Squarefree n → (n % 8 = 1 ∨ n % 8 = 3) → ¬ (n.Prime ∧ n % 8 = 3) →
    ∀ L : ℂ → ℂ, (∀ s, AnalyticAt ℂ L s) →
      (∀ s : ℂ, 2 < s.re → L s =
        (⟨0, 0, 0, -(n : ℚ)^2, 0⟩ : Affine ℚ).LSeries s) →
      (L 1 = 0 ↔ 2 * (CongruentNumber.A n).ncard = (CongruentNumber.B n).ncard)

private theorem quadratic_mod_eight_ne (c x y z : ℤ) (hc : 8 ∣ c) :
    (2 * x ^ 2 + y ^ 2 + c * z ^ 2) % 8 ≠ 5 ∧
      (2 * x ^ 2 + y ^ 2 + c * z ^ 2) % 8 ≠ 7 := by
  rcases hc with ⟨k, rfl⟩
  let qx := x / 2
  let rx := x % 2
  let qy := y / 4
  let ry := y % 4
  have hx : x = 2 * qx + rx := by dsimp [qx, rx]; omega
  have hy : y = 4 * qy + ry := by dsimp [qy, ry]; omega
  have hrx : 0 ≤ rx ∧ rx < 2 := by dsimp [rx]; omega
  have hry : 0 ≤ ry ∧ ry < 4 := by dsimp [ry]; omega
  have hid : 2 * x ^ 2 + y ^ 2 + (8 * k) * z ^ 2 =
      8 * (qx * (qx + rx) + 2 * qy ^ 2 + qy * ry + k * z ^ 2) + (2 * rx ^ 2 + ry ^ 2) := by
    rw [hx, hy]
    ring
  rw [hid]
  rcases hrx with ⟨hrx0, hrx2⟩
  rcases hry with ⟨hry0, hry4⟩
  interval_cases rx <;> interval_cases ry <;> omega

private theorem no_representation {n : ℕ} (hn : n % 8 = 5 ∨ n % 8 = 7)
    (c : ℤ) (hc : 8 ∣ c) (x y z : ℤ) :
    (n : ℤ) ≠ 2 * x ^ 2 + y ^ 2 + c * z ^ 2 := by
  intro h
  have hne := quadratic_mod_eight_ne c x y z hc
  have hnZ : (n : ℤ) % 8 = 5 ∨ (n : ℤ) % 8 = 7 := by omega
  rw [h] at hnZ
  exact hnZ.elim hne.1 hne.2

private theorem counts_zero {n : ℕ} (hn : n % 8 = 5 ∨ n % 8 = 7) :
    2 * (CongruentNumber.A n).ncard = (CongruentNumber.B n).ncard := by
  have ha : CongruentNumber.A n = ∅ := by
    ext ⟨x, y, z⟩
    simp only [CongruentNumber.A, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact no_representation hn 32 ⟨4, by norm_num⟩ x y z
  have hb : CongruentNumber.B n = ∅ := by
    ext ⟨x, y, z⟩
    simp only [CongruentNumber.B, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact no_representation hn 8 ⟨1, by norm_num⟩ x y z
  simp [ha, hb]

theorem main : H1 → H2 → OMA.R_CongruentNumber_Tunnell_odd_converse_R3.H2 := by
  intro hanalytic hpositive n hsquare hodd hnonprime
  obtain ⟨L, han, hseries, hzero⟩ := hanalytic n hsquare hodd
  refine ⟨L, han, hseries, ?_⟩
  by_cases hneg : n % 8 = 5 ∨ n % 8 = 7
  · exact iff_of_true (hzero hneg) (counts_zero hneg)
  · have hpos : n % 8 = 1 ∨ n % 8 = 3 := by
      have ho := Nat.odd_iff.mp hodd
      omega
    exact hpositive n hsquare hpos hnonprime L han (fun s hs ↦ hseries s (by linarith))

end OMA.R_CongruentNumber_Tunnell_odd_converse_R3_H2_R1
