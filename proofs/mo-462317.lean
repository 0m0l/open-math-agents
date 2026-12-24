import OMAStatements.S_mo_462317
import Mathlib

-- Problem: Logical content of Gauss's Lemma (arithmetic)
-- Upstream: formal-conjectures statements/mo-462317.lean:0 (declaration OMA.S_mo_462317.main)
-- Credit: @YevhenDiachenko0 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-! Proof sketch

(1) In a distributive lattice, a = a inf (b sup c) = (a inf b) sup (a inf c) = a inf c <= c.
(2) gcd a b = 1 makes a, b coprime, so a | b c gives a | c, hence a | c | lcm b c. Conversely
lcm b c | b c (Int.lcm_dvd_mul), so a | lcm b c gives a | b c.
-/

theorem OMA.solution : type_of% @OMA.S_mo_462317.main := by
  refine ⟨fun a b c hab habc => ?_, fun a b c hg => ?_⟩
  · calc a = a ⊓ (b ⊔ c) := (inf_eq_left.mpr habc).symm
      _ = (a ⊓ b) ⊔ (a ⊓ c) := by rw [inf_sup_left]
      _ = a ⊓ c := by rw [hab, bot_sup_eq]
      _ ≤ c := inf_le_right
  · have hcop : IsCoprime a b := Int.isCoprime_iff_gcd_eq_one.mpr hg
    have h1 : a ∣ b * c → a ∣ c := fun h => hcop.dvd_of_dvd_mul_left h
    exact ⟨⟨fun h => (h1 h).trans (Int.dvd_lcm_right b c),
      fun h => h.trans (Int.lcm_dvd_mul b c)⟩, h1⟩
