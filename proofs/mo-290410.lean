import OMAStatements.S_mo_290410
import Mathlib

/-- Counterexample: 0 → ℤ --(2·)--> ℤ → ℤ/2 → 0 has torsion-free kernel and middle but torsion quotient. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_290410.main) := by
  intro h
  have key := h ℤ ℤ (ZMod 2) (AddMonoidHom.mulLeft (2:ℤ)) (Int.castAddHom (ZMod 2))
    (by intro a b hab; simpa using hab)
    (ZMod.intCast_surjective)
    (by
      intro b
      simp only [Int.coe_castAddHom, AddMonoidHom.coe_mulLeft]
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      constructor
      · rintro ⟨c, rfl⟩; exact ⟨c, rfl⟩
      · rintro ⟨a, rfl⟩; exact ⟨a, rfl⟩)
    (by intro n hn x hx; simpa [hn] using hx)
    (by intro n hn x hx; simpa [hn] using hx)
    2 (by norm_num) (1 : ZMod 2) (by decide)
  exact absurd key (by decide)
