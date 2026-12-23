import OMAStatements.S_mo_262802
import Mathlib.NumberTheory.FLT.Three
import Mathlib.NumberTheory.FLT.Four

/-!
Credit: @bigdegenenergy.

When 3 or 4 divides both exponents b and c, the first equation is a
Fermat equation, since the remaining exponent is b+c. For all other
exponent pairs, eliminate y and a by substituting x+z and b+c.
-/

namespace OMA.R_mo_262802_R3

/-- The power equation has no solution with a common exponent divisor 3 or 4.
This exclusion does not require the relation between the bases. -/
def H1 : Prop :=
  ∀ x y z b c : ℕ, 0 < x → 0 < y → 0 < z →
    ((3 ∣ b ∧ 3 ∣ c) ∨ (4 ∣ b ∧ 4 ∣ c)) → x ^ (b + c) + y ^ b ≠ z ^ c

/-- The remaining classification, in the four variables left after substitution. -/
def H2 : Prop :=
  ∀ x z b c : ℕ, 0 < x → 0 < z → 0 < b → 0 < c →
    ¬ (3 ∣ b ∧ 3 ∣ c) → ¬ (4 ∣ b ∧ 4 ∣ c) →
    x ^ (b + c) + (x + z) ^ b = z ^ c →
    (x, z, b, c) = (1, 2, 1, 2) ∨ (x, z, b, c) = (3, 6, 1, 2) ∨
      (x, z, b, c) = (3, 7, 2, 3)

private theorem no_common_power (k : ℕ) (hk : FermatLastTheoremFor k)
    {x y z b c : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hb : k ∣ b) (hc : k ∣ c) : x ^ (b + c) + y ^ b ≠ z ^ c := by
  obtain ⟨m, rfl⟩ := hb
  obtain ⟨n, rfl⟩ := hc
  rw [← Nat.mul_add k m n]
  simpa only [← pow_mul, mul_comm] using
    hk (x ^ (m + n)) (y ^ m) (z ^ n)
      (pow_ne_zero _ (Nat.ne_of_gt hx)) (pow_ne_zero _ (Nat.ne_of_gt hy))
      (pow_ne_zero _ (Nat.ne_of_gt hz))

theorem h1_proof : H1 := by
  intro x y z b c hx hy hz hd
  rcases hd with ⟨hb, hc⟩ | ⟨hb, hc⟩
  · exact no_common_power 3 fermatLastTheoremThree hx hy hz hb hc
  · exact no_common_power 4 fermatLastTheoremFour hx hy hz hb hc

theorem main : H1 → H2 → type_of% @OMA.S_mo_262802.main := by
  intro h1 h2
  ext t
  constructor
  · rcases t with ⟨x, y, z, a, b, c⟩
    intro ht
    change 0 < x ∧ 0 < y ∧ 0 < z ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧
      x ^ a + y ^ b = z ^ c ∧ x + z = y ∧ b + c = a at ht
    obtain ⟨hx, hy, hz, ha, hb, hc, hp, hs, he⟩ := ht
    subst y
    subst a
    have h3 : ¬ (3 ∣ b ∧ 3 ∣ c) := fun h => h1 x (x + z) z b c hx hy hz (Or.inl h) hp
    have h4 : ¬ (4 ∣ b ∧ 4 ∣ c) := fun h => h1 x (x + z) z b c hx hy hz (Or.inr h) hp
    rcases h2 x z b c hx hz hb hc h3 h4 hp with h | h | h
    all_goals
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      norm_num [Set.mem_insert_iff, Set.mem_singleton_iff]
  · intro ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl <;> norm_num [OMA.S_mo_262802.solutions]

end OMA.R_mo_262802_R3
