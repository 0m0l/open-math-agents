import OMAStatements.S_mo_295956
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_295956.main := by
  intro I L _ g
  open OMA.S_mo_295956 in
  have adj : ∀ P x, realize g P ≤ x ↔ ∀ i, P i → g i ≤ x := fun P x => iSup₂_le_iff
  have mem : ∀ (P : I → Prop) i, P i → g i ≤ OMA.S_mo_295956.realize g P :=
    fun P i h => (adj P _).1 le_rfl i h
  refine ⟨adj, ?_, ?_⟩
  · rintro ⟨dense, -, meet⟩
    have rn : ∀ x, OMA.S_mo_295956.realize g (OMA.S_mo_295956.nerve g x) = x := fun x =>
      le_antisymm ((adj _ _).2 fun i h => h) (dense x _ fun i h => mem _ i h)
    refine ⟨rn, fun x s => le_antisymm ?_ (iSup₂_le fun y hy => inf_le_inf_left x (le_sSup hy))⟩
    have hQ : sSup s ≤ OMA.S_mo_295956.realize g (fun i => ∃ y ∈ s, g i ≤ y) :=
      sSup_le fun y hy => dense y _ fun i h => mem (fun i => ∃ y ∈ s, g i ≤ y) i ⟨y, hy, h⟩
    refine le_trans (inf_le_inf (rn x).ge hQ) ?_
    rw [← meet (OMA.S_mo_295956.nerve g x) (fun i => ∃ y ∈ s, g i ≤ y)
      (fun i j h hj => le_trans h hj)
      (fun i j h ⟨y, hy, hj⟩ => ⟨y, hy, le_trans h hj⟩)]
    refine (adj _ _).2 ?_
    rintro i ⟨hx, y, hy, h⟩
    exact le_trans (le_inf hx h) (le_iSup₂ (f := fun y (_ : y ∈ s) => x ⊓ y) y hy)
  · rintro ⟨rn, frame⟩
    have dense : ∀ x y, (∀ i, OMA.S_mo_295956.nerve g x i → OMA.S_mo_295956.nerve g y i) → x ≤ y := by
      intro x y h
      rw [← rn x]
      exact (adj _ _).2 h
    refine ⟨dense, top_le_iff.1 ?_, fun P Q hP hQ => le_antisymm ?_ ?_⟩
    · rw [← rn ⊤]
      exact (adj _ _).2 fun i _ => mem (fun _ => True) i trivial
    · exact (adj _ _).2 fun i h => le_inf (mem P i h.1) (mem Q i h.2)
    · have key : ∀ (x : L) (R : I → Prop) (z : L), (∀ i, R i → x ⊓ g i ≤ z) →
          x ⊓ OMA.S_mo_295956.realize g R ≤ z := by
        intro x R z h
        have e : OMA.S_mo_295956.realize g R = sSup (g '' {i | R i}) := by
          rw [sSup_image]; rfl
        rw [e, frame]
        refine iSup₂_le ?_
        rintro _ ⟨i, hi, rfl⟩
        exact h i hi
      refine key _ Q _ fun j hj => ?_
      rw [inf_comm]
      refine key _ P _ fun i hi => ?_
      rw [← rn (g j ⊓ g i)]
      refine (adj _ _).2 fun k hk => mem (fun i => P i ∧ Q i) k ?_
      exact ⟨hP k i (le_trans hk inf_le_right) hi, hQ k j (le_trans hk inf_le_left) hj⟩
