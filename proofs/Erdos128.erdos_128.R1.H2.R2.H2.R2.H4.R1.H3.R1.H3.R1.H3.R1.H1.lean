import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1

/-! Maximize the total size of two disjoint independent sets and use exchanges in their complement. -/

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1.H1 := by
  classical
  intro V _ G A₀ B₀ hA₀ hB₀ hd₀ hnot4
  let P := {p : Set V × Set V | G.IsIndepSet p.1 ∧ G.IsIndepSet p.2 ∧ Disjoint p.1 p.2}
  have hbase : (A₀, B₀) ∈ P := ⟨hA₀, hB₀, hd₀⟩
  obtain ⟨⟨A, B⟩, hab, hmax⟩ := Finset.exists_max_image P.toFinset
    (fun p => p.1.ncard + p.2.ncard) ⟨(A₀, B₀), Set.mem_toFinset.mpr hbase⟩
  obtain ⟨hA, hB, hd⟩ := Set.mem_toFinset.mp hab
  have hopt (I K : Set V) (hI : G.IsIndepSet I) (hK : G.IsIndepSet K)
      (hIK : Disjoint I K) : I.ncard + K.ncard ≤ A.ncard + B.ncard := by
    exact hmax (I, K) (Set.mem_toFinset.mpr (show (I, K) ∈ P from ⟨hI, hK, hIK⟩))
  let T := (A ∪ B)ᶜ
  let N := fun (S I : Set V) => {y ∈ I | ∃ x ∈ S, G.Adj x y}
  refine ⟨A, B, hA, hB, hd, hopt A₀ B₀ hA₀ hB₀ hd₀, ?_, hopt, ?_⟩
  · intro ⟨c⟩
    apply hnot4
    have inT (x : V) (ha : x ∉ A) (hb : x ∉ B) : x ∈ T := fun hx =>
      hx.elim ha hb
    let f (x : V) : Fin 4 :=
      if ha : x ∈ A then 0 else if hb : x ∈ B then 1 else
      Fin.natAdd 2 (c ⟨x, inT x ha hb⟩)
    refine ⟨SimpleGraph.Coloring.mk f ?_⟩
    intro x y hxy heq
    have hv := congrArg Fin.val heq
    by_cases hxA : x ∈ A
    · by_cases hyA : y ∈ A
      · exact hA hxA hyA hxy.ne hxy
      · by_cases hyB : y ∈ B
        · simp [f, hxA, hyA, hyB] at hv
        · simp [f, hxA, hyA, hyB, Fin.natAdd] at hv
          omega
    · by_cases hxB : x ∈ B
      · by_cases hyA : y ∈ A
        · simp [f, hxA, hxB, hyA] at hv
        · by_cases hyB : y ∈ B
          · exact hB hxB hyB hxy.ne hxy
          · simp [f, hxA, hxB, hyA, hyB, Fin.natAdd] at hv
            omega
      · by_cases hyA : y ∈ A
        · simp [f, hxA, hxB, hyA, Fin.natAdd] at hv
        · by_cases hyB : y ∈ B
          · simp [f, hxA, hxB, hyA, hyB, Fin.natAdd] at hv
            omega
          · have he : (G.induce T).Adj ⟨x, inT x hxA hxB⟩ ⟨y, inT y hyA hyB⟩ := hxy
            apply c.valid he
            apply Fin.ext
            simp only [f, hxA, hxB, hyA, hyB, dite_false, Fin.natAdd] at hv
            omega
  · intro S hST hS
    have swap (I K : Set V) (hI : G.IsIndepSet I) (hIK : Disjoint I K)
        (hSI : Disjoint S I) (hSK : Disjoint S K)
        (hbound : ∀ L : Set V, G.IsIndepSet L → Disjoint L K → L.ncard ≤ I.ncard) :
        S.ncard ≤ (N S I).ncard := by
      let Q := N S I
      let L := (I \ Q) ∪ S
      have hQI : Q ⊆ I := fun _ h => h.1
      have hL : G.IsIndepSet L := by
        intro x hx y hy hne hxy
        rcases hx with hx | hx <;> rcases hy with hy | hy
        · exact hI hx.1 hy.1 hne hxy
        · exact hx.2 ⟨hx.1, y, hy, hxy.symm⟩
        · exact hy.2 ⟨hy.1, x, hx, hxy⟩
        · exact hS hx hy hne hxy
      have hLK : Disjoint L K := Set.disjoint_left.mpr fun x hx hk =>
        hx.elim (fun hi => Set.disjoint_left.mp hIK hi.1 hk)
          (fun hs => Set.disjoint_left.mp hSK hs hk)
      have hDS : Disjoint (I \ Q) S :=
        (hSI.symm).mono_left Set.sdiff_subset
      have hcard := Set.ncard_sdiff_add_ncard_of_subset hQI
      have hle := hbound L hL hLK
      change ((I \ Q) ∪ S).ncard ≤ I.ncard at hle
      rw [Set.ncard_union_eq hDS] at hle
      change S.ncard ≤ Q.ncard
      omega
    have hSA : Disjoint S A := Set.disjoint_left.mpr fun x hx ha => hST hx (Or.inl ha)
    have hSB : Disjoint S B := Set.disjoint_left.mpr fun x hx hb => hST hx (Or.inr hb)
    constructor
    · apply swap A B hA hd hSA hSB
      intro L hL hLB
      have := hopt L B hL hB hLB
      omega
    · apply swap B A hB hd.symm hSB hSA
      intro L hL hLA
      have := hopt A L hA hL hLA.symm
      omega
