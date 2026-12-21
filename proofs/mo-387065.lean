import OMAStatements.S_mo_387065
open Finset

open OMA.S_mo_387065

lemma complement_factor {n d : ℕ} {E F : Finset (Sym2 (Fin n))}
    (hE : IsFactor E E 3) (hF : IsFactor E F d) : IsFactor E (E \ F) (3 - d) := by
  refine ⟨sdiff_subset, fun v => ?_⟩
  have hsub : F.filter (fun e => v ∈ e) ⊆ E.filter (fun e => v ∈ e) := by
    intro e he
    obtain ⟨heF, hve⟩ := mem_filter.1 he
    exact mem_filter.2 ⟨hF.1 heF, hve⟩
  have hfilter : (E \ F).filter (fun e => v ∈ e) =
      E.filter (fun e => v ∈ e) \ F.filter (fun e => v ∈ e) := by
    ext e
    simp only [mem_filter, mem_sdiff]
    tauto
  rw [hfilter, card_sdiff_of_subset hsub, hE.2 v, hF.2 v]

lemma weight_complement {n : ℕ} {E F : Finset (Sym2 (Fin n))}
    (w : Sym2 (Fin n) → ℝ) (h : F ⊆ E) :
    edgeWeight w (E \ F) = edgeWeight w E - edgeWeight w F :=
  sum_sdiff_eq_sub h

theorem OMA.solution : type_of% @OMA.S_mo_387065.main := by
  intro n E w _ hE C hC
  constructor
  · intro hbest
    refine ⟨complement_factor hE hC, ?_, ?_⟩
    · intro M hM
      have hcover : IsFactor E (E \ M) 2 := complement_factor hE hM
      have h := hbest _ hcover
      rw [weight_complement w hM.1] at h
      rw [weight_complement w hC.1]
      linarith
    · intro D hD e he
      refine mem_sdiff.2 ⟨hC.1 he, ?_⟩
      intro heD
      exact (mem_sdiff.1 (hD heD)).2 he
  · rintro ⟨_, hbest, _⟩ C' hC'
    have hmatching : IsFactor E (E \ C') 1 := complement_factor hE hC'
    have h := hbest _ hmatching
    rw [weight_complement w hC'.1, weight_complement w hC.1] at h
    linarith
