import OMAStatements.S_mo_93972

namespace OMA.R_mo_93972_R3

-- Reduction credit: @bigdegenenergy.

/-- If each block has at most four vertices lying on edges of size at least eight,
all those edges can be put entirely in the same color. This does not require
transversality or a degree bound. -/
def H1 : Prop :=
  ∀ (ℓ r : ℕ) (S : Fin r → Finset (Fin ℓ × Fin 8)),
    (∀ j : Fin ℓ, (Finset.univ.filter (fun k : Fin 8 =>
      ∃ i, 8 ≤ (S i).card ∧ (j, k) ∈ S i)).card ≤ 4) →
    ∃ A : Finset (Fin ℓ × Fin 8),
      (∀ j, (A.filter (fun x => x.1 = j)).card = 4) ∧
      ∀ i, 8 ≤ (S i).card → S i ⊆ A

/-- The remaining case, with only the edges of size eight or nine retained in `I`:
some block has at least five vertices covered by these edges. -/
def H2 : Prop :=
  ∀ (ℓ r : ℕ) (S : Fin r → Finset (Fin ℓ × Fin 8)) (I : Finset (Fin r)),
    (∀ i ∈ I, 8 ≤ (S i).card ∧ (S i).card ≤ 9) →
    (∀ i ∈ I, ∀ x ∈ S i, ∀ y ∈ S i, x.1 = y.1 → x = y) →
    (∀ v : Fin ℓ × Fin 8, (I.filter (fun i => v ∈ S i)).card ≤ 2) →
    (∃ j : Fin ℓ, 4 < (Finset.univ.filter (fun k : Fin 8 =>
      ∃ i ∈ I, (j, k) ∈ S i)).card) →
    ∃ A : Finset (Fin ℓ × Fin 8),
      (∀ j, (A.filter (fun x => x.1 = j)).card = 4) ∧
      ∀ i ∈ I, (S i ∩ A).card ≤ 3 ∨ (S i \ A).card ≤ 3

theorem sparseHeavySupport : H1 := by
  intro ℓ r S hsparse
  let U : Fin ℓ → Finset (Fin 8) := fun j =>
    Finset.univ.filter (fun k => ∃ i, 8 ≤ (S i).card ∧ (j, k) ∈ S i)
  have hext (j : Fin ℓ) : ∃ t : Finset (Fin 8), U j ⊆ t ∧ t.card = 4 :=
    Finset.exists_superset_card_eq (hsparse j) (by simp)
  choose T hTsub hTcard using hext
  let A : Finset (Fin ℓ × Fin 8) := Finset.univ.filter (fun v => v.2 ∈ T v.1)
  refine ⟨A, ?_, ?_⟩
  · intro j
    have hfilter : A.filter (fun x => x.1 = j) = ({j} : Finset (Fin ℓ)) ×ˢ T j := by
      ext x
      rcases x with ⟨i, k⟩
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_product, Finset.mem_singleton]
      constructor
      · rintro ⟨hk, rfl⟩
        exact ⟨rfl, hk⟩
      · rintro ⟨rfl, hk⟩
        exact ⟨hk, rfl⟩
    rw [hfilter, Finset.card_product, Finset.card_singleton, one_mul, hTcard]
  · intro i hi x hx
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, hTsub x.1 ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, hi, hx⟩⟩

private theorem short_edge {α : Type*} [DecidableEq α] (s A : Finset α)
    (hs : ¬ 8 ≤ s.card) : (s ∩ A).card ≤ 3 ∨ (s \ A).card ≤ 3 := by
  have h := Finset.card_sdiff_add_card_inter s A
  omega

theorem main : H1 → H2 → type_of% @OMA.S_mo_93972.main := by
  intro h1 h2 ℓ r S hsize htrans hdeg
  let U : Fin ℓ → Finset (Fin 8) := fun j =>
    Finset.univ.filter (fun k => ∃ i, 8 ≤ (S i).card ∧ (j, k) ∈ S i)
  by_cases hsparse : ∀ j, (U j).card ≤ 4
  · obtain ⟨A, hbal, hmono⟩ := h1 ℓ r S hsparse
    refine ⟨A, hbal, ?_⟩
    intro i
    by_cases hi : 8 ≤ (S i).card
    · right
      have he : S i \ A = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr (hmono i hi)
      simp [he]
    · exact short_edge (S i) A hi
  · let I : Finset (Fin r) := Finset.univ.filter (fun i => 8 ≤ (S i).card)
    have hiI (i : Fin r) : i ∈ I ↔ 8 ≤ (S i).card := by
      simp [I]
    have hover : ∃ j : Fin ℓ, 4 < (Finset.univ.filter (fun k : Fin 8 =>
        ∃ i ∈ I, (j, k) ∈ S i)).card := by
      push Not at hsparse
      obtain ⟨j, hj⟩ := hsparse
      have hsupport : (Finset.univ.filter (fun k : Fin 8 =>
        ∃ i ∈ I, (j, k) ∈ S i)) = U j := by
        ext k
        simp [U, hiI]
      refine ⟨j, ?_⟩
      rw [hsupport]
      exact hj
    have hdegI (v : Fin ℓ × Fin 8) : (I.filter (fun i => v ∈ S i)).card ≤ 2 := by
      refine le_trans (Finset.card_le_card ?_) (hdeg v)
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
    obtain ⟨A, hbal, hgood⟩ := h2 ℓ r S I
      (fun i hi => ⟨(hiI i).mp hi, hsize i⟩) (fun i _ => htrans i) hdegI hover
    refine ⟨A, hbal, ?_⟩
    intro i
    by_cases hi : 8 ≤ (S i).card
    · exact hgood i ((hiI i).mpr hi)
    · exact short_edge (S i) A hi

end OMA.R_mo_93972_R3
