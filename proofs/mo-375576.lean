import OMAStatements.S_mo_375576
import Mathlib

open OMA.S_mo_375576

private lemma nt {A : Type} [CommRing A] {u : Aˣ} (h : IsUnit ((u : A)^2 - 1)) : N A = ⊤ := by
  obtain ⟨v,hv⟩ := h
  apply top_unique
  intro x _
  apply AddSubgroup.subset_closure
  refine ⟨u, (↑v⁻¹ : A) * x, ?_⟩
  rw [← sub_one_mul ((u : A)^2), ← hv, ← mul_assoc, Units.mul_inv, one_mul]

private lemma nb {A : Type} [CommRing A] (h : ∀ u : Aˣ, (u : A)^2 = 1) : N A = ⊥ := by
  apply bot_unique
  apply (AddSubgroup.closure_le _).2
  rintro x ⟨u,a,rfl⟩
  simp [h]

theorem OMA.solution : type_of% @OMA.S_mo_375576.main := by
  classical
  refine ⟨?_, ?_, nb (by decide), nb (by decide)⟩
  · rintro A _ ⟨u,h⟩
    exact nt h
  · rintro A _ _ ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd⟩
    have hex : ∃ x : IsLocalRing.ResidueField A, x ≠ 0 ∧ x ≠ 1 ∧ x ≠ -1 := by
      by_contra! h
      have hh (x : IsLocalRing.ResidueField A) : x = 0 ∨ x = 1 ∨ x = -1 := by specialize h x; tauto
      rcases hh a with ha|ha|ha <;> rcases hh b with hb|hb|hb <;> rcases hh c with hc|hc|hc <;> rcases hh d with hd|hd|hd <;> grind
    obtain ⟨x,h0,h1,hm⟩ := hex
    obtain ⟨y,hy⟩ := IsLocalRing.residue_surjective x
    obtain ⟨u, rfl⟩ := (IsLocalRing.residue_ne_zero_iff_isUnit y).1 (hy ▸ h0)
    apply nt (u := u)
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).1
    simp [N, hy] at *; field_simp
    grind
