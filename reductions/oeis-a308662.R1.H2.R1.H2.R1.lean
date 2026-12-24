import OMAReductions.R_oeis_a308662_R1_H2_R1
import Mathlib

namespace A308662

private theorem square_eq_one_form {x : ℤ} (hx : x % 6 = 1 ∨ x % 6 = 5) :
    ∃ c : ℤ, x ^ 2 = (6 * c + 1) ^ 2 := by
  rcases hx with hx | hx
  · refine ⟨(x - 1) / 6, ?_⟩
    have h : x = 6 * ((x - 1) / 6) + 1 := by omega
    exact congrArg (· ^ 2) h
  · refine ⟨(-x - 1) / 6, ?_⟩
    have h : -x = 6 * ((-x - 1) / 6) + 1 := by omega
    rw [← h]
    ring

private theorem square_eq_two_form {x : ℤ} (hx : x % 6 = 2 ∨ x % 6 = 4) :
    ∃ d : ℤ, x ^ 2 = (6 * d + 2) ^ 2 := by
  rcases hx with hx | hx
  · refine ⟨(x - 2) / 6, ?_⟩
    have h : x = 6 * ((x - 2) / 6) + 2 := by omega
    exact congrArg (· ^ 2) h
  · refine ⟨(-x - 2) / 6, ?_⟩
    have h : -x = 6 * ((-x - 2) / 6) + 2 := by omega
    rw [← h]
    ring

private theorem residue_square_pair (u v : ℤ) (h : (u ^ 2 + v ^ 2) % 12 = 5) :
    ((u % 6 = 1 ∨ u % 6 = 5) ∧ (v % 6 = 2 ∨ v % 6 = 4)) ∨
    ((v % 6 = 1 ∨ v % 6 = 5) ∧ (u % 6 = 2 ∨ u % 6 = 4)) := by
  have finite : ∀ i j : Fin 12,
      (((i.val : ℤ) ^ 2 + (j.val : ℤ) ^ 2) % 12 = 5) →
      (((i.val : ℤ) % 6 = 1 ∨ (i.val : ℤ) % 6 = 5) ∧
        ((j.val : ℤ) % 6 = 2 ∨ (j.val : ℤ) % 6 = 4)) ∨
      (((j.val : ℤ) % 6 = 1 ∨ (j.val : ℤ) % 6 = 5) ∧
        ((i.val : ℤ) % 6 = 2 ∨ (i.val : ℤ) % 6 = 4)) := by decide
  let i : Fin 12 := ⟨(u % 12).toNat, by omega⟩
  let j : Fin 12 := ⟨(v % 12).toNat, by omega⟩
  have hi : (i.val : ℤ) = u % 12 := by dsimp [i]; omega
  have hj : (j.val : ℤ) = v % 12 := by dsimp [j]; omega
  have huv : (((i.val : ℤ) ^ 2 + (j.val : ℤ) ^ 2) % 12) = 5 := by
    have eu : (i.val : ℤ) ≡ u [ZMOD 12] := by simp [hi, Int.ModEq]
    have ev : (j.val : ℤ) ≡ v [ZMOD 12] := by simp [hj, Int.ModEq]
    have eq := (eu.pow 2).add (ev.pow 2)
    change (((i.val : ℤ) ^ 2 + (j.val : ℤ) ^ 2) % 12) = (u ^ 2 + v ^ 2) % 12 at eq
    exact Eq.trans eq h
  have result := finite i j huv
  rw [hi, hj, show u % 12 % 6 = u % 6 by omega, show v % 12 % 6 = v % 6 by omega] at result
  exact result

/-- Completing the two squares gives a reversible representation because their
residues modulo twelve force one odd and one even component of the right forms. -/
theorem representation_iff (n t : ℤ) :
    (∃ c d : ℤ, n = t + c * (3 * c + 1) + d * (3 * d + 2)) ↔
    ∃ u v : ℤ, u ^ 2 + v ^ 2 = 12 * (n - t) + 5 := by
  constructor
  · rintro ⟨c, d, rfl⟩
    refine ⟨6 * c + 1, 6 * d + 2, by ring⟩
  · rintro ⟨u, v, huv⟩
    have hmod : (u ^ 2 + v ^ 2) % 12 = 5 := by rw [huv]; omega
    rcases residue_square_pair u v hmod with h | h
    · obtain ⟨c, hc⟩ := square_eq_one_form h.1
      obtain ⟨d, hd⟩ := square_eq_two_form h.2
      refine ⟨c, d, ?_⟩
      rw [hc, hd] at huv
      nlinarith
    · obtain ⟨c, hc⟩ := square_eq_one_form h.1
      obtain ⟨d, hd⟩ := square_eq_two_form h.2
      refine ⟨c, d, ?_⟩
      rw [hc, hd] at huv
      nlinarith

end A308662

namespace OMA.R_oeis_a308662_R1_H2_R1_H2_R1

/-- The next finite interval of the original representation. -/
def H1 : Prop :=
  ∀ n : ℕ, 450 < n → n ≤ 5000 →
    ∃ a b : ℕ, ∃ c d : ℤ, (n : ℤ) =
      ((2 ^ a * 5 ^ b) ^ 2 : ℕ) + c * (3 * c + 1) + d * (3 * d + 2)

/-- After one smooth square is chosen, the residual integer must be a sum of two squares. -/
def H2 : Prop :=
  ∀ n : ℕ, 5000 < n →
    ∃ a b : ℕ, ∃ u v : ℤ,
      u ^ 2 + v ^ 2 = 12 * ((n : ℤ) - ((2 ^ a * 5 ^ b) ^ 2 : ℕ)) + 5

theorem main : H1 → H2 → OMA.R_oeis_a308662_R1_H2_R1.H2 := by
  intro finite tail n hn _
  rcases Nat.lt_or_ge 5000 n with big | small
  · obtain ⟨a, b, u, v, huv⟩ := tail n big
    obtain ⟨c, d, h⟩ :=
      (A308662.representation_iff n ((2 ^ a * 5 ^ b) ^ 2 : ℕ)).mpr ⟨u, v, huv⟩
    exact ⟨a, b, c, d, h⟩
  · exact finite n hn small

theorem two_square_tail (full : OMA.R_oeis_a308662_R1_H2_R1.H2) : H2 := by
  intro n hn
  obtain ⟨a, b, c, d, h⟩ := full n (by omega) (by omega)
  obtain ⟨u, v, huv⟩ :=
    (A308662.representation_iff n ((2 ^ a * 5 ^ b) ^ 2 : ℕ)).mp ⟨c, d, h⟩
  exact ⟨a, b, u, v, huv⟩

end OMA.R_oeis_a308662_R1_H2_R1_H2_R1
