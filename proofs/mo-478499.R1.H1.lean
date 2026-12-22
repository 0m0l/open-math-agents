import OMAReductions.R_mo_478499_R1
import Mathlib

/-!
# Proof of `mo-478499.R1.H1`

For a `p`-group the function is `|G|` at `1` and `0` elsewhere: the character of the regular
representation. When `p` does not divide `|G|` it is constantly `1`: the trivial character.
-/

namespace MO478499

variable (G : Type) [Group G] [Fintype G]

/-- The permutation of `Fin n` induced by left multiplication by `g⁻¹`. -/
noncomputable def sig (g : G) (i : Fin (Fintype.card G)) : Fin (Fintype.card G) :=
  (Fintype.equivFin G) (g⁻¹ * (Fintype.equivFin G).symm i)

/-- The regular representation, transported to `Fin |G| → ℂ`. -/
noncomputable def reg : Representation ℂ G (Fin (Fintype.card G) → ℂ) where
  toFun g := LinearMap.funLeft ℂ ℂ (sig G g)
  map_one' := by
    ext v i
    simp [sig, LinearMap.funLeft]
  map_mul' g h := by
    ext v i
    simp [sig, LinearMap.funLeft, mul_assoc]

lemma reg_char_one : (reg G).character 1 = (Fintype.card G : ℂ) := by
  rw [Representation.char_one]
  simp

lemma reg_char_ne (g : G) (hg : g ≠ 1) : (reg G).character g = 0 := by
  unfold Representation.character
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin (Fintype.card G))),
    LinearMap.toMatrix_eq_toMatrix', Matrix.trace]
  simp only [Matrix.diag, LinearMap.toMatrix'_apply]
  apply Finset.sum_eq_zero
  intro i _
  have hne : sig G g i ≠ i := by
    intro h
    simp only [sig] at h
    have h2 := congrArg (Fintype.equivFin G).symm h
    simp only [Equiv.symm_apply_apply] at h2
    apply hg
    have h3 := congrArg (· * ((Fintype.equivFin G).symm i)⁻¹) h2
    have : g⁻¹ = 1 := by simpa [mul_assoc] using h3
    simpa using this
  simp [reg, LinearMap.funLeft, hne]

end MO478499

theorem OMA.solution : OMA.R_mo_478499_R1.H1 := by
  intro G _ _ p hp hcase
  have : Fact p.Prime := ⟨hp⟩
  rcases hcase with hpg | hnd
  · refine ⟨Fintype.card G, MO478499.reg G, fun y => ?_⟩
    unfold OMA.S_mo_478499.centralizerCount
    by_cases hy : y = 1
    · subst hy
      have hnp : ¬ p ∣ orderOf (1 : G) := by
        rw [orderOf_one]; exact hp.not_dvd_one
      rw [MO478499.reg_char_one, if_neg hnp]
      have hall : ∀ x : G, Commute x 1 ∧ ∃ k : ℕ, orderOf x = p ^ k :=
        fun x => ⟨Commute.one_right x, (IsPGroup.iff_orderOf.mp hpg) x⟩
      rw [Nat.card_congr (Equiv.subtypeUnivEquiv hall), Nat.card_eq_fintype_card]
    · rw [MO478499.reg_char_ne G y hy]
      obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.mp hpg) y
      have hk0 : k ≠ 0 := by
        rintro rfl
        rw [pow_zero, orderOf_eq_one_iff] at hk
        exact hy hk
      rw [if_pos (by rw [hk]; exact dvd_pow_self p hk0)]
  · refine ⟨1, Representation.trivial ℂ G (Fin 1 → ℂ), fun y => ?_⟩
    unfold OMA.S_mo_478499.centralizerCount
    have hny : ¬ p ∣ orderOf y := fun h => hnd (h.trans orderOf_dvd_card)
    rw [if_neg hny]
    have hone : Nat.card {x : G // Commute x y ∧ ∃ k : ℕ, orderOf x = p ^ k} = 1 := by
      rw [Nat.card_eq_one_iff_exists]
      refine ⟨⟨1, Commute.one_left y, 0, by simp⟩, fun x => ?_⟩
      obtain ⟨x, hc, k, hk⟩ := x
      apply Subtype.ext
      rcases k with _ | k
      · simpa using hk
      · exfalso
        apply hnd
        have : p ∣ orderOf x := by rw [hk]; exact dvd_pow_self p (Nat.succ_ne_zero k)
        exact this.trans orderOf_dvd_card
    rw [hone]
    unfold Representation.character
    simp [Representation.trivial]
