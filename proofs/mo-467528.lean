import OMAStatements.S_mo_467528

namespace OMA.ProjStabProof

open OMA.S_mo_467528

private theorem stab_mono {G K : Type} [Field K] {m : ℕ}
    (χ : Fin (m + 1) → G → K) {z w : Fin (m + 1) → K}
    (h : ∀ i, w i ≠ 0 → z i ≠ 0) : projStab χ z ⊆ projStab χ w := by
  intro g hg
  rcases hg with ⟨c, hc, hz⟩
  refine ⟨c, hc, fun i => ?_⟩
  by_cases hi : w i = 0
  · simp [hi]
  · rw [mul_right_cancel₀ (h i hi) (hz i)]

private theorem stab_eq {G K : Type} [Field K] {m : ℕ}
    (χ : Fin (m + 1) → G → K) (z w : Fin (m + 1) → K)
    (h : ∀ i, z i ≠ 0 ↔ w i ≠ 0) : projStab χ z = projStab χ w :=
  Set.Subset.antisymm
    (stab_mono χ fun i => (h i).mpr)
    (stab_mono χ fun i => (h i).mp)

end OMA.ProjStabProof

theorem OMA.solution : type_of% @OMA.S_mo_467528.main := by
  classical
  intro G K _ m χ
  refine ⟨OMA.ProjStabProof.stab_eq χ, ?_⟩
  intro S hS
  let U : Finset (Fin (m + 1)) := Finset.univ
  let T := U.powerset.erase ∅
  let w (A : Finset (Fin (m + 1))) (i : Fin (m + 1)) : K :=
    if i ∈ A then 1 else 0
  let f (A : Finset (Fin (m + 1))) := OMA.S_mo_467528.projStab χ (w A)
  have hsub : S ⊆ T.image f := by
    intro H hH
    obtain ⟨z, hz, rfl⟩ := hS H hH
    let A := U.filter fun i => z i ≠ 0
    have hA (i : Fin (m + 1)) : i ∈ A ↔ z i ≠ 0 := by
      simp [A, U]
    have hne : A ≠ ∅ := by
      intro he
      apply hz
      funext i
      by_contra hi
      simpa [he] using (hA i).mpr hi
    have hT : A ∈ T := by
      exact Finset.mem_erase.mpr
        ⟨hne, Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
    refine Finset.mem_image.mpr ⟨A, hT, ?_⟩
    apply OMA.ProjStabProof.stab_eq χ
    intro i
    by_cases hi : i ∈ A
    · simp [w, hi, (hA i).mp hi]
    · have hzi : z i = 0 := by
        by_contra hn
        exact hi ((hA i).mpr hn)
      simp [w, hi, hzi]
  have hTcard : T.card = 2 ^ (m + 1) - 1 := by
    have hempty : ∅ ∈ U.powerset := Finset.mem_powerset.mpr (Finset.empty_subset U)
    simp [T, U, Finset.card_erase_of_mem hempty, Finset.card_powerset]
  have hle : S.card ≤ 2 ^ (m + 1) - 1 := by
    rw [← hTcard]
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  exact ⟨hle, hle.trans_lt (Nat.sub_lt (Nat.pow_pos (by decide)) (by decide))⟩
