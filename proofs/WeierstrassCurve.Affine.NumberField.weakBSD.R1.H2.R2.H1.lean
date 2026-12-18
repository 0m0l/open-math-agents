import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H2_R2

/-!
Shorter version of the accepted proof in PR #134996 (original author retains
credit). The finite 2-primary torsion subtype is equivalent to each sufficiently
large dyadic layer, giving a common positive cardinality. Same statement and
mathematical hypotheses; no finiteness of Sha is established here.

This version bounds the killing exponent directly on the finite primary torsion subtype.
-/
theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H2_R2.H1 := by
  classical
  intro hfin K _ _ _ E _
  let T := {x : E.tateShafarevich // ∃ n : ℕ, (2 ^ n : ℕ) • x = 0}
  let _ : Finite T := hfin K E
  let _ : Fintype T := Fintype.ofFinite T
  let exponent (x : T) := Nat.find x.2
  let bound := Finset.univ.sup exponent
  have hc (n : ℕ) (hn : bound ≤ n) :
      Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0} = Nat.card T := by
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro x
    refine ⟨fun h => ⟨n, h⟩, fun hx => ?_⟩
    have h : exponent ⟨x, hx⟩ ≤ bound := Finset.le_sup (Finset.mem_univ _)
    rw [← Nat.sub_add_cancel (h.trans hn), pow_add, mul_smul, Nat.find_spec hx, smul_zero]
  let _ : Nonempty T := ⟨⟨0, 0, smul_zero _⟩⟩
  refine ⟨bound, fun n hn => ⟨?_, (hc _ (by omega)).trans (hc n hn).symm⟩⟩
  change Nat.card _ ≠ 0
  rw [hc n hn]
  exact Nat.card_pos.ne'
