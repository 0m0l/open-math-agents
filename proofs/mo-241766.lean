import OMAStatements.S_mo_241766
import Mathlib

/-! Every base is a transversal iff Hall's condition holds for each base, which is the rank test
applied to the part of the base outside the union of the chosen sets. Uniqueness of the
representation is rigidity, since two representations of the same base differ by a
permutation of the indices. -/

namespace OMA.P241766

open OMA.S_mo_241766 Set

theorem fwd {α : Type*} (M : Matroid α) (k : ℕ)
    (hB : ∀ B, M.IsBase B → B.Finite ∧ B.ncard = k) (I : Fin k → Set α)
    (h : ∀ B, M.IsBase B → ∃ b, Represents I B b) : RankTest M I := by
  intro J A hA hAsub
  obtain ⟨B, hBb, hAB⟩ := hA.exists_isBase_superset
  obtain ⟨b, -, hbr, hbI⟩ := h B hBb
  have hsub : A ⊆ b '' (↑(Jᶜ) : Set (Fin k)) := by
    intro a ha
    have : a ∈ range b := hbr ▸ hAB ha
    obtain ⟨i, rfl⟩ := this
    refine ⟨i, ?_, rfl⟩
    simp only [Finset.coe_compl, mem_compl_iff, Finset.mem_coe]
    intro hiJ
    have := (hAsub ha).2
    exact this (mem_biUnion hiJ (hbI i))
  calc A.ncard ≤ (b '' (↑(Jᶜ) : Set (Fin k))).ncard := ncard_le_ncard hsub (toFinite _)
    _ ≤ (↑(Jᶜ) : Set (Fin k)).ncard := ncard_image_le (toFinite _)
    _ = k - J.card := by rw [ncard_coe_finset, Finset.card_compl, Fintype.card_fin]

theorem bwd {α : Type*} (M : Matroid α) (k : ℕ)
    (hB : ∀ B, M.IsBase B → B.Finite ∧ B.ncard = k) (I : Fin k → Set α)
    (h : RankTest M I) : ∀ B, M.IsBase B → ∃ b, Represents I B b := by
  classical
  intro B hBb
  obtain ⟨hBf, hBk⟩ := hB B hBb
  let t : Fin k → Finset α := fun i => hBf.toFinset.filter (· ∈ I i)
  have hall : ∀ s : Finset (Fin k), s.card ≤ (s.biUnion t).card := by
    intro s
    have hcoe : (↑(s.biUnion t) : Set α) = B ∩ ⋃ i ∈ s, I i := by
      ext x; simp [t, and_comm]
    have hA : M.Indep (B \ ⋃ i ∈ s, I i) := hBb.indep.subset diff_subset
    have hAsub : B \ ⋃ i ∈ s, I i ⊆ M.E \ ⋃ i ∈ s, I i :=
      diff_subset_diff_left hBb.subset_ground
    have h1 := h s _ hA hAsub
    have h2 := ncard_inter_add_ncard_diff_eq_ncard B (⋃ i ∈ s, I i) hBf
    have h3 : s.card ≤ k := by
      have := Finset.card_le_univ s; simpa using this
    rw [← ncard_coe_finset (s.biUnion t), hcoe]
    omega
  obtain ⟨f, hfinj, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hall
  have hfB : ∀ i, f i ∈ B ∧ f i ∈ I i := by
    intro i; have := hft i; simpa [t] using this
  refine ⟨f, hfinj, ?_, fun i => (hfB i).2⟩
  apply eq_of_subset_of_ncard_le
  · rintro _ ⟨i, rfl⟩; exact (hfB i).1
  · rw [hBk, ncard_range_of_injective hfinj, Nat.card_eq_fintype_card, Fintype.card_fin]
  · exact hBf

end OMA.P241766

open OMA.S_mo_241766 OMA.P241766 in
theorem OMA.solution : type_of% @OMA.S_mo_241766.main := by
  intro α M k hB I _
  refine ⟨⟨fwd M k hB I, bwd M k hB I⟩, ⟨?_, ?_⟩⟩
  · intro h
    refine ⟨fwd M k hB I (fun B hBb => (h B hBb).exists), ?_⟩
    intro B hBb b hb p hp
    obtain ⟨b0, -, huniq⟩ := h B hBb
    have hbp : Represents I B (b ∘ p) :=
      ⟨hb.1.comp p.injective, by rw [p.surjective.range_comp]; exact hb.2.1, hp⟩
    have e1 := huniq _ hbp
    have e2 := huniq _ hb
    have heq : b ∘ p = b := e1.trans e2.symm
    ext i
    have := congrFun heq i
    simp only [Function.comp_apply] at this
    exact congrArg Fin.val (hb.1 this)
  · rintro ⟨hR, hrig⟩ B hBb
    obtain ⟨b, hb⟩ := bwd M k hB I hR B hBb
    refine ⟨b, hb, fun b' hb' => ?_⟩
    have hmem : ∀ i, b' i ∈ Set.range b := by
      intro i; rw [hb.2.1, ← hb'.2.1]; exact ⟨i, rfl⟩
    let q : Fin k → Fin k := fun i => (Equiv.ofInjective b hb.1).symm ⟨b' i, hmem i⟩
    have hq : ∀ i, b (q i) = b' i := fun i =>
      Equiv.apply_ofInjective_symm hb.1 ⟨b' i, hmem i⟩
    have hqinj : Function.Injective q := by
      intro i j hij
      apply hb'.1
      rw [← hq i, ← hq j, hij]
    let p : Equiv.Perm (Fin k) := Equiv.ofBijective q (Finite.injective_iff_bijective.mp hqinj)
    have hp1 : p = 1 := hrig B hBb b hb p (fun i => by
      show b (q i) ∈ I i
      rw [hq i]; exact hb'.2.2 i)
    funext i
    have : q i = i := by
      have := congrArg (fun σ : Equiv.Perm (Fin k) => σ i) hp1
      simpa [p] using this
    rw [← hq i, this]
