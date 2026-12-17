import OMAStatements.S_mo_106206
import Mathlib

/-!
Write the fibre class as `(f₁, f₂)`. It is isotropic, so `f₁ * f₂ = 0`, and it is nonzero, so
exactly one coordinate vanishes. A class `c` orthogonal to the fibre then has a vanishing
coordinate too, hence `c` has square `0` and not `-2`. So the component clause can never apply:
every fibre has type `I₁` or `II`, with Euler numbers `1` and `2`, and the Euler identity is the
total Euler number.
-/

theorem OMA.solution : type_of% @OMA.S_mo_106206.main := by
  intro k hk B _ S
  have hk' : (k : ℤ) ≠ 0 := by exact_mod_cast hk.ne'
  have hkind : ∀ b, S.kind b = .I 0 ∨ S.kind b = .II := by
    intro b
    by_contra hb
    obtain ⟨c, hc1, hc2⟩ := S.component b (fun h => hb (Or.inl h)) (fun h => hb (Or.inr h))
    have hiso := S.isotropic
    simp only [OMA.S_mo_106206.intersection] at hc1 hc2 hiso
    have h1 : S.fiber.1 * S.fiber.2 = 0 := by
      rcases mul_eq_zero.mp hiso with h | h
      · exact absurd h hk'
      · linarith
    have h2 : S.fiber.1 * c.2 + S.fiber.2 * c.1 = 0 := by
      rcases mul_eq_zero.mp hc1 with h | h
      · exact absurd h hk'
      · exact h
    rcases mul_eq_zero.mp h1 with h | h
    · have hf2 : S.fiber.2 ≠ 0 := fun h' => S.nonzero (Prod.ext h h')
      rw [h, zero_mul, zero_add] at h2
      have hc : c.1 = 0 := (mul_eq_zero.mp h2).resolve_left hf2
      rw [hc] at hc2
      simp at hc2
    · have hf1 : S.fiber.1 ≠ 0 := fun h' => S.nonzero (Prod.ext h' h)
      rw [h, zero_mul, add_zero] at h2
      have hc : c.2 = 0 := (mul_eq_zero.mp h2).resolve_left hf1
      rw [hc] at hc2
      simp at hc2
  refine ⟨hkind, ?_⟩
  have hpt : ∀ b, (S.kind b).euler =
      (if S.kind b = .I 0 then 1 else 0) + 2 * (if S.kind b = .II then 1 else 0) := by
    intro b
    rcases hkind b with h | h <;> rw [h] <;> decide
  rw [← S.euler_total, Finset.card_filter, Finset.card_filter, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact (Finset.sum_congr rfl fun b _ => hpt b).symm
