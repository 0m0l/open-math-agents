import OMAStatements.S_mo_90430
import Mathlib

namespace OMA.Aux90430

lemma exists_stable {n : ℕ} (f : Fin n → Fin n) :
    ∀ (m : ℕ) (T : Finset (Fin n)), T.card ≤ m → T.Nonempty →
      T.image f ⊆ T → ∃ S : Finset (Fin n), S.Nonempty ∧ S.image f = S := by
  intro m
  induction m with
  | zero =>
    intro T hT hne _
    have hpos := Finset.card_pos.mpr hne
    omega
  | succ m ih =>
    intro T hT hne hsub
    by_cases h : T.image f = T
    · exact ⟨T, hne, h⟩
    · have hss : T.image f ⊂ T := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, h⟩
      have hcard := Finset.card_lt_card hss
      exact ih (T.image f) (by omega) (hne.image f) (Finset.image_subset_image hsub)

end OMA.Aux90430

theorem OMA.solution : type_of% @OMA.S_mo_90430.main := by
  intro n L hn h01 hsum
  classical
  have hex : ∀ i, ∃ j, L i j = 1 := by
    intro i
    by_contra hcon
    push_neg at hcon
    have h0 : ∑ j, L i j = 0 :=
      Finset.sum_eq_zero fun j _ => (h01 i j).resolve_right (hcon j)
    rw [hsum i] at h0
    exact one_ne_zero h0
  choose f hf using hex
  have hf0 : ∀ i j, j ≠ f i → L i j = 0 := by
    intro i j hj
    have h1 := Finset.add_sum_erase Finset.univ (fun j => L i j) (Finset.mem_univ (f i))
    rw [hsum i] at h1
    have h1' : L i (f i) + ∑ x ∈ Finset.univ.erase (f i), L i x = 1 := h1
    rw [hf i] at h1'
    have h2 : ∑ x ∈ Finset.univ.erase (f i), L i x = 0 := by omega
    exact (Finset.sum_eq_zero_iff.mp h2) j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
  have hL : ∀ i j, L i j = if j = f i then 1 else 0 := by
    intro i j
    by_cases hj : j = f i
    · rw [if_pos hj, hj, hf i]
    · rw [if_neg hj, hf0 i j hj]
  have hchar1 : ∀ S : Finset (Fin n), OMA.S_mo_90430.IsPermMinor L S → S.image f = S := by
    rintro S ⟨σ, hσ⟩
    have hfσ : ∀ i : S, f i = σ i := by
      intro i
      have h1 := hσ i (σ i)
      rw [if_pos rfl, hL] at h1
      by_contra hne
      rw [if_neg (fun h => hne h.symm)] at h1
      exact zero_ne_one h1
    apply Finset.Subset.antisymm
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rw [hfσ ⟨x, hx⟩]
      exact (σ ⟨x, hx⟩).2
    · intro y hy
      refine Finset.mem_image.mpr ⟨(σ.symm ⟨y, hy⟩ : S), (σ.symm ⟨y, hy⟩).2, ?_⟩
      rw [hfσ (σ.symm ⟨y, hy⟩)]
      simp
  have hchar2 : ∀ S : Finset (Fin n), S.image f = S → OMA.S_mo_90430.IsPermMinor L S := by
    intro S hS
    have hmem : ∀ x : S, f x ∈ S := by
      intro x
      have h := Finset.mem_image_of_mem f x.2
      rwa [hS] at h
    let g : S → S := fun x => ⟨f x, hmem x⟩
    have hsurj : Function.Surjective g := by
      rintro ⟨y, hy⟩
      have hy' : y ∈ S.image f := by
        rw [hS]
        exact hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy'
      exact ⟨⟨x, hx⟩, rfl⟩
    have hbij : Function.Bijective g := ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
    refine ⟨Equiv.ofBijective g hbij, ?_⟩
    intro i j
    rw [hL]
    by_cases hj : (j : Fin n) = f i
    · rw [if_pos hj, if_pos (Subtype.ext hj)]
    · rw [if_neg hj, if_neg (fun h => hj (congrArg Subtype.val h))]
  have hP : ((Finset.univ.filter (fun S : Finset (Fin n) => S.image f = S)).biUnion id).image f
      = (Finset.univ.filter (fun S : Finset (Fin n) => S.image f = S)).biUnion id := by
    rw [Finset.biUnion_image]
    refine Finset.biUnion_congr rfl fun S hS => ?_
    exact (Finset.mem_filter.mp hS).2
  have hsubP : ∀ S : Finset (Fin n), S.image f = S →
      S ⊆ (Finset.univ.filter (fun S : Finset (Fin n) => S.image f = S)).biUnion id := by
    intro S hS
    exact Finset.subset_biUnion_of_mem id (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩)
  obtain ⟨S0, hS0ne, hS0⟩ := OMA.Aux90430.exists_stable f n Finset.univ (by simp)
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (Finset.subset_univ _)
  have hPne : ((Finset.univ.filter (fun S : Finset (Fin n) => S.image f = S)).biUnion id).Nonempty :=
    hS0ne.mono (hsubP S0 hS0)
  refine ⟨((Finset.univ.filter (fun S : Finset (Fin n) => S.image f = S)).biUnion id).card,
    Finset.card_pos.mpr hPne, ?_, _, ⟨rfl, hchar2 _ hP⟩, ?_⟩
  · have h := Finset.card_le_univ
      ((Finset.univ.filter (fun S : Finset (Fin n) => S.image f = S)).biUnion id)
    simpa using h
  · rintro S ⟨hcard, hperm⟩
    exact Finset.eq_of_subset_of_card_le (hsubP S (hchar1 S hperm)) (by omega)
