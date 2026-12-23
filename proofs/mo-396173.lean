import OMAStatements.S_mo_396173
import Mathlib

namespace OMA.H396173
open OMA.S_mo_396173

variable {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ℝ}

def shift (c : ℝ × ℝ) (p : Config G w) : Config G w :=
  ⟨fun i => p.val i + c, fun i j h => by
    have := p.2 i j h
    simp only [Prod.fst_add, Prod.snd_add]
    rw [← this]; ring⟩

lemma continuous_shift : Continuous (fun q : (ℝ × ℝ) × Config G w => shift q.1 q.2) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  exact ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)).add continuous_fst

theorem X : type_of% @OMA.S_mo_396173.main := by
  intro n G w _
  refine ⟨fun p X _ _ _ ⟨h⟩ => ?_, fun v => ?_⟩
  · rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      obtain ⟨x, y, hxy⟩ := exists_pair_ne X
      apply hxy
      apply h.injective
      apply Subtype.ext; apply Subtype.ext; funext i; exact Fin.elim0 i
    · let v0 : Fin n := ⟨0, hn⟩
      have hK : IsCompact (connectedComponent p) := by
        have : CompactSpace (connectedComponent p) := h.compactSpace
        exact isCompact_iff_compactSpace.2 this
      have hsub : Set.range (fun t : ℝ × ℝ => shift t p) ⊆ connectedComponent p := by
        apply (isConnected_range ?_).isPreconnected.subset_connectedComponent
        · exact ⟨0, by apply Subtype.ext; funext i; simp [shift]⟩
        · exact continuous_shift.comp (Continuous.prodMk continuous_id continuous_const)
      have hc : Continuous (fun q : Config G w => (q.val v0).1) :=
        continuous_fst.comp ((continuous_apply v0).comp continuous_subtype_val)
      obtain ⟨B, hB⟩ := (hK.image hc).bddAbove
      have := hB ⟨shift ((B - (p.val v0).1 + 1, 0)) p, hsub ⟨_, rfl⟩, rfl⟩
      simp [shift] at this
      linarith
  · refine ⟨{ toFun := fun p => (p.val v, ⟨shift (-(p.val v)) p, by simp [shift]⟩),
               invFun := fun q => shift q.1 q.2.val,
               left_inv := ?_, right_inv := ?_, continuous_toFun := ?_, continuous_invFun := ?_ }, ?_⟩
    · intro p; apply Subtype.ext; funext i; simp [shift]
    · rintro ⟨c, q⟩
      have hq := q.2
      ext1
      · simp [shift, hq]
      · apply Subtype.ext; apply Subtype.ext; funext i; simp [shift, hq]
    · apply Continuous.prodMk
      · exact (continuous_apply v).comp continuous_subtype_val
      · apply Continuous.subtype_mk
        exact continuous_shift.comp (Continuous.prodMk
          (((continuous_apply v).comp continuous_subtype_val).neg) continuous_id)
    · exact continuous_shift.comp (Continuous.prodMk continuous_fst
        (continuous_subtype_val.comp continuous_snd))
    · intro p; rfl
end OMA.H396173

theorem OMA.solution : type_of% @OMA.S_mo_396173.main := OMA.H396173.X
