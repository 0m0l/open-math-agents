import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R1_H1_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3
-- Credit: @theopavlove

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1

/-- Bound the Mordell–Weil quotient growth by the smaller of the two ranks.
For finitely generated points this follows from the ordinary rank inequality. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (a : ℕ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = a → 2 ≤ a →
    ∃ C : ℕ, ∀ n : ℕ,
      Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range) ≤
        C * 2 ^ (min a (Module.finrank ℤ E.Point) * n)

/-- Bound the contribution from Sha alone using the remaining exponent. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (a : ℕ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = a → 2 ≤ a →
    ∃ D : ℕ, ∀ B : ℕ, ∃ n ≥ B,
      Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0} ≤
        D * 2 ^ ((a - Module.finrank ℤ E.Point) * n)

open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1 in
lemma quotient_bound_of_rank_le {G : Type*} [AddCommGroup G] [Module.Finite ℤ G]
    {a : ℕ} (h : Module.finrank ℤ G ≤ a) (n : ℕ) :
    Nat.card (G ⧸ (nsmulAddMonoidHom (2 ^ n) : G →+ G).range) ≤
      Nat.card (Submodule.torsion ℤ G).toAddSubgroup * 2 ^ (min a (Module.finrank ℤ G) * n) := by
  rw [min_eq_right h, Nat.mul_comm (Module.finrank ℤ G) n, pow_mul]
  change (nsmulAddMonoidHom (α := G) (2 ^ n)).range.index ≤ _
  rw [index_range_nsmul_eq]
  exact Nat.mul_le_mul_right _ (relIndex_torsion_bound _).2

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro h1 h2 E _ L a hL ha ha2
  obtain ⟨C, hC⟩ := h1 E L a hL ha ha2
  obtain ⟨D, hD⟩ := h2 E L a hL ha ha2
  refine ⟨C * D, fun B => ?_⟩
  obtain ⟨n, hn, hDn⟩ := hD B
  refine ⟨n, hn, (Nat.mul_le_mul (hC n) hDn).trans_eq ?_⟩
  let r := Module.finrank ℤ E.Point
  have hexp : min a r + (a - r) = a := by
    rcases le_total r a with hr | hr
    · rw [min_eq_right hr, Nat.add_sub_of_le hr]
    · rw [min_eq_left hr, Nat.sub_eq_zero_of_le hr, add_zero]
  change (C * 2 ^ (min a r * n)) * (D * 2 ^ ((a - r) * n)) = (C * D) * 2 ^ (a * n)
  rw [mul_mul_mul_comm, ← pow_add, ← add_mul, hexp]

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
