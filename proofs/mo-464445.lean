import OMAStatements.S_mo_464445
import Mathlib

theorem OMA.mo464445_card_sd {α : Type} [DecidableEq α] (X Y : Finset α) :
    (symmDiff X Y).card + 2 * (X ∩ Y).card = X.card + Y.card := by
  have h1 : symmDiff X Y = (X \ Y) ∪ (Y \ X) := by
    ext x; simp [Finset.mem_symmDiff]
  have h2 : Disjoint (X \ Y) (Y \ X) := disjoint_sdiff_sdiff
  have h3 := Finset.card_sdiff_add_card_inter X Y
  have h4 := Finset.card_sdiff_add_card_inter Y X
  rw [h1, Finset.card_union_of_disjoint h2, Finset.inter_comm Y X] at *
  omega

theorem OMA.mo464445_deg_even {V : Type} [DecidableEq V] (A B : Finset (Sym2 V)) (v : V) :
    Even (OMA.S_mo_464445.deg (symmDiff A B) v) ↔
      (Even (OMA.S_mo_464445.deg A v) ↔ Even (OMA.S_mo_464445.deg B v)) := by
  unfold OMA.S_mo_464445.deg
  have hf : (symmDiff A B).filter (fun e => v ∈ e) =
      symmDiff (A.filter (fun e => v ∈ e)) (B.filter (fun e => v ∈ e)) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_symmDiff]; tauto
  rw [hf]
  have := OMA.mo464445_card_sd (A.filter (fun e => v ∈ e)) (B.filter (fun e => v ∈ e))
  have e2 : Even (2 * ((A.filter (fun e => v ∈ e)) ∩ (B.filter (fun e => v ∈ e))).card) :=
    even_two_mul _
  constructor
  · intro h
    have : Even ((A.filter (fun e => v ∈ e)).card + (B.filter (fun e => v ∈ e)).card) := by
      rw [← this]; exact h.add e2
    exact Nat.even_add.mp this
  · intro h
    have h' : Even ((A.filter (fun e => v ∈ e)).card + (B.filter (fun e => v ∈ e)).card) :=
      Nat.even_add.mpr h
    rw [← this] at h'
    exact (Nat.even_add.mp h').mpr e2

theorem OMA.mo464445_sub {V : Type} [DecidableEq V] {A B C : Finset (Sym2 V)}
    (hA : A ⊆ C) (hB : B ⊆ C) : symmDiff A B ⊆ C := by
  intro x hx
  rw [Finset.mem_symmDiff] at hx
  rcases hx with ⟨h, -⟩ | ⟨h, -⟩
  · exact hA h
  · exact hB h

theorem OMA.solution : type_of% @OMA.S_mo_464445.main := by
  intro V _ _ G _
  refine ⟨⟨Finset.empty_subset _, fun v => by simp [OMA.S_mo_464445.deg]⟩, ?_, ?_⟩
  · rintro A B ⟨hA1, hA2⟩ ⟨hB1, hB2⟩
    exact ⟨OMA.mo464445_sub hA1 hB1, fun v =>
      (OMA.mo464445_deg_even A B v).mpr (iff_of_true (hA2 v) (hB2 v))⟩
  · rintro O ⟨hO1, hO2⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro F ⟨hF1, hF2⟩
      refine ⟨OMA.mo464445_sub hO1 hF1, fun v => ?_⟩
      rw [← Nat.not_even_iff_odd, OMA.mo464445_deg_even]
      intro h
      exact (Nat.not_even_iff_odd.mpr (hO2 v)) (h.mpr (hF2 v))
    · intro F1 _ F2 _ h
      have := congrArg (fun X : Finset (Sym2 V) => symmDiff O X) h
      simpa only [symmDiff_symmDiff_cancel_left] using this
    · rintro F ⟨hF1, hF2⟩
      refine ⟨symmDiff O F, ⟨OMA.mo464445_sub hO1 hF1, fun v => ?_⟩, ?_⟩
      · rw [OMA.mo464445_deg_even]
        exact iff_of_false (Nat.not_even_iff_odd.mpr (hO2 v)) (Nat.not_even_iff_odd.mpr (hF2 v))
      · exact symmDiff_symmDiff_cancel_left (a := O) (b := F)
