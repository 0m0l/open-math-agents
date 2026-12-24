import OMAReductions.R_Erdos560_erdos_560_variants_conlon_fox_wigderson_R1_H2_R1_H2_R1
import Mathlib

open SimpleGraph Finset

theorem OMA.solution :
    OMA.R_Erdos560_erdos_560_variants_conlon_fox_wigderson_R1_H2_R1_H2_R1.H1 := by
  classical
  intro n
  let A := 2 * n
  let B := 2 ^ A * n + 1
  refine ⟨A + B, ⊤, fun R _ => ?_⟩
  let L : Fin A → Fin (A + B) := Fin.castAdd B
  let Rt : Fin B → Fin (A + B) := Fin.natAdd A
  have hLR : ∀ (x : Fin A) (y : Fin B), L x ≠ Rt y := fun x y h => by
    have := congrArg Fin.val h
    simp only [L, Rt, Fin.coe_castAdd, Fin.coe_natAdd] at this
    omega
  have embed : ∀ {G : SimpleGraph (Fin (A + B))} (X : Finset (Fin A)) (_ : X.card = n)
      (Y : Finset (Fin B)) (_ : Y.card = n),
      (∀ x ∈ X, ∀ y ∈ Y, G.Adj (L x) (Rt y)) →
      (completeBipartiteGraph (Fin n) (Fin n)).IsContained G := by
    intro G X hX Y hY hadj
    let eX : Fin n ≃ X := (Fintype.equivFinOfCardEq (by simp [hX])).symm
    let eY : Fin n ≃ Y := (Fintype.equivFinOfCardEq (by simp [hY])).symm
    let g : Fin n ⊕ Fin n → Fin (A + B)
      | .inl i => L (eX i).1
      | .inr j => Rt (eY j).1
    have hinj : Function.Injective g := by
      rintro (i₁ | j₁) (i₂ | j₂) h
      · have : (eX i₁).1 = (eX i₂).1 := Fin.ext (by simpa [g, L] using congrArg Fin.val h)
        exact congrArg Sum.inl (eX.injective (Subtype.ext this))
      · exact absurd h (hLR _ _)
      · exact absurd h.symm (hLR _ _)
      · have : (eY j₁).1 = (eY j₂).1 := Fin.ext (by
          have hv := congrArg Fin.val h
          simp only [g, Rt, Fin.coe_natAdd] at hv
          omega)
        exact congrArg Sum.inr (eY.injective (Subtype.ext this))
    refine ⟨Copy.mk ⟨g, ?_⟩ hinj⟩
    rintro (i₁ | j₁) (i₂ | j₂) h
    · simp [completeBipartiteGraph] at h
    · exact hadj _ (eX i₁).2 _ (eY j₂).2
    · exact (hadj _ (eX i₂).2 _ (eY j₁).2).symm
    · simp [completeBipartiteGraph] at h
  let pat : Fin B → Finset (Fin A) := fun y => univ.filter fun x => R.Adj (L x) (Rt y)
  have hmul : Fintype.card (Finset (Fin A)) * n < Fintype.card (Fin B) := by
    simp only [Fintype.card_finset, Fintype.card_fin, B]
    omega
  obtain ⟨S, hS⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card pat hmul
  obtain ⟨Y, hYS, hYc⟩ := exists_subset_card_eq hS.le
  have hpat : ∀ y ∈ Y, ∀ x : Fin A, x ∈ S ↔ R.Adj (L x) (Rt y) := by
    intro y hy x
    have hy' : pat y = S := (mem_filter.1 (hYS hy)).2
    simpa [← hy', pat]
  have hsum : S.card + Sᶜ.card = 2 * n := by
    simpa [A] using card_add_card_compl S
  by_cases hnS : n ≤ S.card
  · obtain ⟨X, hXS, hXc⟩ := exists_subset_card_eq hnS
    exact Or.inl (embed X hXc Y hYc fun x hx y hy => (hpat y hy x).1 (hXS hx))
  · obtain ⟨X, hXSc, hXc⟩ := exists_subset_card_eq (show n ≤ Sᶜ.card by omega)
    refine Or.inr (embed X hXc Y hYc fun x hx y hy => ?_)
    rw [sdiff_adj, top_adj]
    exact ⟨hLR x y, fun hadj => (mem_compl.1 (hXSc hx)) ((hpat y hy x).2 hadj)⟩
