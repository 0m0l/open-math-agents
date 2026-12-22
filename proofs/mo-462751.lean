import OMAStatements.S_mo_462751

open OMA.S_mo_462751
open Finset

theorem OMA.solution : type_of% @OMA.S_mo_462751.main := by
  intro G inst hreg hcommon
  let v : Fin 24 := 0
  let N := G.neighborFinset
  let S := N v
  let T : Finset (Fin 24) := (insert v S)ᶜ
  have hc (x : Fin 24) : (N x).card = 12 := hreg.degree_eq x
  have hm (x y : Fin 24) : y ∈ N x ↔ G.Adj x y := G.mem_neighborFinset x y
  have hs : S.card = 12 := hc v
  have hv : v ∉ S := G.notMem_neighborFinset_self v
  have ht : T.card = 11 := by
    dsimp [T]
    rw [Finset.card_compl, Finset.card_insert_of_notMem hv, hs]
    decide
  have hT (z : Fin 24) : z ∈ T ↔ z ≠ v ∧ z ∉ S := by
    simp [T]
  have hvT : v ∉ T := by simp [T]
  have upper (x : Fin 24) (hx : x ∈ S) : (N x ∩ T).card ≤ 4 := by
    have hax : G.Adj v x := (hm v x).mp hx
    have hi : 7 ≤ (S ∩ N x).card := hcommon v x hax
    have hdiff := Finset.card_sdiff (s := S) (t := N x)
    have hsub : insert v (N x ∩ T) ⊆ N x \ S := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact Finset.mem_sdiff.mpr ⟨(hm x v).mpr hax.symm, hv⟩
      · have hz' := Finset.mem_inter.mp hz
        exact Finset.mem_sdiff.mpr ⟨hz'.1, ((hT z).mp hz'.2).2⟩
    have hb := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [hvT])] at hb
    rw [hc] at hdiff
    omega
  have lower (y : Fin 24) (hy : y ∈ T) : 5 ≤ (N y ∩ S).card := by
    have hyv : v ∉ N y := by
      intro h
      exact ((hT y).mp hy).2 ((hm v y).mpr ((hm y v).mp h).symm)
    have he : (N y ∩ S).Nonempty := by
      by_contra h
      have hsub : N y ⊆ T := by
        intro z hz
        apply (hT z).mpr
        constructor
        · intro heq
          subst z
          exact hyv hz
        · intro hzs
          exact h ⟨z, Finset.mem_inter.mpr ⟨hz, hzs⟩⟩
      have hb := Finset.card_le_card hsub
      rw [hc, ht] at hb
      omega
    obtain ⟨x, hx⟩ := he
    have hxN := (Finset.mem_inter.mp hx).1
    have hxS := (Finset.mem_inter.mp hx).2
    have hxy : G.Adj x y := ((hm y x).mp hxN).symm
    have hyN : y ∈ N x ∩ T := Finset.mem_inter.mpr ⟨(hm x y).mpr hxy, hy⟩
    have hsub : N x ∩ N y ⊆ (N y ∩ S).erase x ∪ (N x ∩ T).erase y := by
      intro z hz
      have hz' := Finset.mem_inter.mp hz
      by_cases hzs : z ∈ S
      · apply Finset.mem_union_left
        exact Finset.mem_erase.mpr ⟨by
          intro heq
          subst z
          exact G.notMem_neighborFinset_self x hz'.1,
          Finset.mem_inter.mpr ⟨hz'.2, hzs⟩⟩
      · apply Finset.mem_union_right
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_inter.mpr ⟨hz'.1, (hT z).mpr ⟨?_, hzs⟩⟩⟩
        · intro heq
          subst z
          exact G.notMem_neighborFinset_self y hz'.2
        · intro heq
          subst z
          exact hyv hz'.2
    have hb := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Finset.card_erase_of_mem hx, Finset.card_erase_of_mem hyN] at hb
    have h7 : 7 ≤ (N x ∩ N y).card := hcommon x y hxy
    have h4 := upper x hxS
    omega
  have habove (x : Fin 24) : T.bipartiteAbove G.Adj x = N x ∩ T := by
    ext z
    simp [hm, and_comm]
  have hbelow (y : Fin 24) : S.bipartiteBelow G.Adj y = N y ∩ S := by
    ext z
    simp [hm, G.adj_comm z y, and_comm]
  have hcount : T.card • (5 : ℕ) ≤ S.card • (4 : ℕ) := by
    apply Finset.card_nsmul_le_card_nsmul' G.Adj
    · intro y hy
      rw [hbelow]
      exact lower y hy
    · intro x hx
      rw [habove]
      exact upper x hx
  rw [ht, hs] at hcount
  norm_num at hcount
