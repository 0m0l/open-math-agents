import OMAReductions.R_opg_are_different_notions_of_the_crossing_number_the_same_R1

-- Step opg-are-different-notions-of-the-crossing-number-the-same.R1.H1: hypothesis H1 of reduction opg-are-different-notions-of-the-crossing-number-the-same.R1
-- Credit: @nnkostov

/-!
# Pach-Tóth Inequality Between Crossing Number and Pair-Crossing Number

Every admissible drawing `D` of a finite simple graph `G` in the plane maps each
crossing triple `(e₁, e₂, x)` of two distinct edges and a common interior point
onto its crossing pair `(e₁, e₂)`. Since `D.crossings` is finite for good drawings,
this projection yields `|D.crossingPairs| ≤ |D.crossings|`, hence `pcr G ≤ cr G`.
Furthermore, if `pcr G = 0`, any minimizing good drawing has an even, finite
crossing-pair set of cardinality `< 2`, forcing `D.crossingPairs = ∅`, hence
`D.crossings = ∅`, and therefore `cr G = 0`.
-/

open OMA.S_opg_are_different_notions_of_the_crossing_number_the_same

theorem OMA.solution :
    OMA.R_opg_are_different_notions_of_the_crossing_number_the_same_R1.H1 := by
  intro V _ G
  let z5 : Sym2 V × Sym2 V × P → Sym2 V × Sym2 V := fun p => (p.1, p.2.1)
  have z3 : ∀ D : Drawing G, z5 '' D.crossings = D.crossingPairs := by
    intro D
    ext ⟨e₁, e₂⟩
    simp only [Set.mem_image, Drawing.crossings, Drawing.crossingPairs, Set.mem_ofPred_eq,
      Prod.mk.injEq, Set.Nonempty, z5]
    constructor
    · rintro ⟨⟨a, b, x⟩, ⟨ha, hb, z14, hx⟩, rfl, rfl⟩
      exact ⟨ha, hb, z14, x, hx⟩
    · rintro ⟨h1, h2, z8, x, hx⟩
      exact ⟨(e₁, e₂, x), ⟨h1, h2, z8, hx⟩, rfl, rfl⟩
  by_cases hgood : ∃ D : Drawing G, D.Good
  · obtain ⟨D₀, hD₀⟩ := hgood
    have z9 : {n | ∃ D : Drawing G, D.Good ∧ n = D.crossings.ncard / 2}.Nonempty :=
      ⟨_, D₀, hD₀, rfl⟩
    have z6 : {n | ∃ D : Drawing G, D.Good ∧ n = D.crossingPairs.ncard / 2}.Nonempty :=
      ⟨_, D₀, hD₀, rfl⟩
    refine ⟨?_, ?_⟩
    · obtain ⟨D, hD, hcr⟩ := Nat.sInf_mem z9
      change cr G = D.crossings.ncard / 2 at hcr
      have z13 : pcr G ≤ D.crossingPairs.ncard / 2 := Nat.sInf_le ⟨D, hD, rfl⟩
      have z16 : D.crossingPairs.ncard ≤ D.crossings.ncard := by
        rw [← z3 D]
        exact Set.ncard_image_le hD
      omega
    · intro z10
      obtain ⟨D, hD, hpcr⟩ := Nat.sInf_mem z6
      change pcr G = D.crossingPairs.ncard / 2 at hpcr
      rw [z10] at hpcr
      have z1 : D.crossingPairs = ∅ := by
        by_contra z8
        obtain ⟨⟨e₁, e₂⟩, hmem⟩ := Set.nonempty_iff_ne_empty.mpr z8
        have z11 : (e₂, e₁) ∈ D.crossingPairs :=
          ⟨hmem.2.1, hmem.1, hmem.2.2.1.symm, by rw [Set.inter_comm]; exact hmem.2.2.2⟩
        have z4 : (e₁, e₂) ≠ (e₂, e₁) := fun h => hmem.2.2.1 (congrArg Prod.fst h)
        have z2 : D.crossingPairs.Finite := by
          rw [← z3 D]
          exact hD.image z5
        have z12 : ({(e₁, e₂), (e₂, e₁)} : Set (Sym2 V × Sym2 V)) ⊆ D.crossingPairs := by
          rintro p (rfl | rfl) <;> assumption
        have z15 : 2 ≤ D.crossingPairs.ncard := by
          rw [← Set.ncard_pair z4]
          exact Set.ncard_le_ncard z12 z2
        omega
      have z0 : D.crossings = ∅ :=
        Set.image_eq_empty.mp ((z3 D).trans z1)
      have z7 : cr G ≤ 0 :=
        Nat.sInf_le ⟨D, hD, by rw [z0, Set.ncard_empty]⟩
      exact Nat.eq_zero_of_le_zero z7
  · have h1 : {n | ∃ D : Drawing G, D.Good ∧ n = D.crossings.ncard / 2} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨D, hD, _⟩ => hgood ⟨D, hD⟩
    have h2 : {n | ∃ D : Drawing G, D.Good ∧ n = D.crossingPairs.ncard / 2} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨D, hD, _⟩ => hgood ⟨D, hD⟩
    unfold pcr cr
    rw [h1, h2, Nat.sInf_empty]
    exact ⟨le_rfl, fun _ => rfl⟩
