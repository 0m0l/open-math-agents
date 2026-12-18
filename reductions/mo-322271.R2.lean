import OMAStatements.S_mo_322271

namespace OMA.R_mo_322271_R2

open OMA.S_mo_322271 (Rep)

-- Credit: @bigdegenenergy.

/-- A two-parameter family with all three parity positions, without any cutoff. -/
def H1 : Prop :=
  ∀ k t : ℕ, k % 2 = 1 →
    let n := 25 * k ^ 2 + (12 * k + 26 * t) ^ 2
    Rep n (fun x₁ _ _ => x₁ % 2 = n % 2) ∧
    Rep n (fun _ x₂ _ => x₂ % 2 = n % 2) ∧
    Rep n (fun _ _ x₃ => x₃ % 2 = n % 2)

/-- The open remainder: admissible integers not of the displayed form with odd `k`. -/
def H2 : Prop :=
  ∀ n : ℕ, (¬ ∃ k t : ℕ, k % 2 = 1 ∧ n = 25 * k ^ 2 + (12 * k + 26 * t) ^ 2) →
    (n % 4 = 1 ∨ n % 4 = 2) →
    (14617 < n → Rep n (fun x₁ _ _ => x₁ % 2 = n % 2)) ∧
    (15618 < n → Rep n (fun _ x₂ _ => x₂ % 2 = n % 2)) ∧
    (25582 < n → Rep n (fun _ _ x₃ => x₃ % 2 = n % 2))

/-- The two Pythagorean splits and the identity for the third triple give the witnesses. -/
theorem family_representations : H1 := by
  intro k t hk
  have hk' : k ≡ 1 [MOD 2] := by
    simpa [Nat.ModEq] using hk
  have ht' : 12 * k + 26 * t ≡ 0 [MOD 2] := by
    unfold Nat.ModEq
    omega
  have hp : (25 * k ^ 2 + (12 * k + 26 * t) ^ 2) % 2 = 1 := by
    have h := ((Nat.ModEq.refl 25).mul (hk'.pow 2)).add (ht'.pow 2)
    norm_num [Nat.ModEq] at h
    exact h
  dsimp only
  unfold OMA.S_mo_322271.Rep
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨3 * k, 4 * k, 12 * k + 26 * t, by omega, by omega, by ring, ?_⟩
    simp only [hp]
    omega
  · refine ⟨0, 5 * k, 12 * k + 26 * t, by omega, by omega, by ring, ?_⟩
    simp only [hp]
    omega
  · refine ⟨6 * t, 8 * t, 13 * k + 24 * t, by omega, by omega, by ring, ?_⟩
    simp only [hp]
    omega

theorem main : H1 → H2 → type_of% @OMA.S_mo_322271.main := by
  intro h1 h2
  have inside (n : ℕ)
      (hn : ∃ k t : ℕ, k % 2 = 1 ∧ n = 25 * k ^ 2 + (12 * k + 26 * t) ^ 2) :
      Rep n (fun x₁ _ _ => x₁ % 2 = n % 2) ∧
      Rep n (fun _ x₂ _ => x₂ % 2 = n % 2) ∧
      Rep n (fun _ _ x₃ => x₃ % 2 = n % 2) := by
    obtain ⟨k, t, hk, rfl⟩ := hn
    exact h1 k t hk
  refine ⟨?_, ?_, ?_⟩
  · intro n hN hn
    by_cases hf : ∃ k t : ℕ, k % 2 = 1 ∧ n = 25 * k ^ 2 + (12 * k + 26 * t) ^ 2
    · exact (inside n hf).1
    · exact (h2 n hf hn).1 hN
  · intro n hN hn
    by_cases hf : ∃ k t : ℕ, k % 2 = 1 ∧ n = 25 * k ^ 2 + (12 * k + 26 * t) ^ 2
    · exact (inside n hf).2.1
    · exact (h2 n hf hn).2.1 hN
  · intro n hN hn
    by_cases hf : ∃ k t : ℕ, k % 2 = 1 ∧ n = 25 * k ^ 2 + (12 * k + 26 * t) ^ 2
    · exact (inside n hf).2.2
    · exact (h2 n hf hn).2.2 hN

end OMA.R_mo_322271_R2
