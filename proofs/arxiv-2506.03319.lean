import OMAStatements.S_arxiv_2506_03319
import Mathlib

/-!
If k = 0 both sets are empty. Otherwise a proper c-colouring and the pigeonhole principle give a
colour class of C_1 with at least k vertices, hence an independent set J of size k inside C_1.
Every vertex of J lies outside Is ∪ It and has at most one neighbour there. Tokens are moved one
at a time from an independent set S (with S \ J inside Is) onto a vertex v of J \ S: the token
that jumps is the unique neighbour of v in S \ J if there is one, any token of S \ J otherwise.
This gives a path from Is to J, and likewise from It to J; token jumps are reversible.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_03319.main := by
  intro V _ _ G _ Is It k c hIs hIt hk1 hk2 hcol hcard
  have hsymm : ∀ S T : Finset V, OMA.S_arxiv_2506_03319.tjStep G S T →
      OMA.S_arxiv_2506_03319.tjStep G T S := by
    rintro S T ⟨hS, hT, v, hv, w, hw, rfl⟩
    refine ⟨hT, hS, w, Finset.mem_insert_self _ _, v, ?_, ?_⟩
    · intro h
      rcases Finset.mem_insert.mp h with h | h
      · exact hw (h ▸ hv)
      · exact Finset.notMem_erase v S h
    · rw [Finset.erase_insert (fun h => hw (Finset.mem_of_mem_erase h)), Finset.insert_erase hv]
  have hrev : ∀ S T : Finset V, Relation.ReflTransGen (OMA.S_arxiv_2506_03319.tjStep G) S T →
      Relation.ReflTransGen (OMA.S_arxiv_2506_03319.tjStep G) T S := by
    intro S T h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact Relation.ReflTransGen.head (hsymm _ _ hbc) ih
  have key : ∀ (I J : Finset V), G.IsIndepSet (J : Set V) →
      (∀ v ∈ J, v ∉ I ∧ (I.filter (G.Adj v)).card ≤ 1) →
      ∀ n : ℕ, ∀ S : Finset V, G.IsIndepSet (S : Set V) → S.card = J.card →
        (S \ J).card = n → S \ J ⊆ I →
        Relation.ReflTransGen (OMA.S_arxiv_2506_03319.tjStep G) S J := by
    intro I J hJ hJI n
    induction n with
    | zero =>
      intro S _ hc h0 _
      have hsub : S ⊆ J := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0)
      have e : S = J := Finset.eq_of_subset_of_card_le hsub hc.ge
      subst e
      exact Relation.ReflTransGen.refl
    | succ n ih =>
      intro S hS hc hn hSI
      have hne : ¬ J ⊆ S := by
        intro hJS
        have e : J = S := Finset.eq_of_subset_of_card_le hJS hc.le
        rw [e, Finset.sdiff_self, Finset.card_empty] at hn
        omega
      obtain ⟨v, hvJ, hvS⟩ := Finset.not_subset.mp hne
      have hu : ∃ u ∈ S \ J, ∀ w ∈ S \ J, G.Adj v w → w = u := by
        by_cases h : ∃ w ∈ S \ J, G.Adj v w
        · obtain ⟨u, hu, hadj⟩ := h
          refine ⟨u, hu, fun w hw hwadj => ?_⟩
          exact Finset.card_le_one.mp (hJI v hvJ).2 w (Finset.mem_filter.mpr ⟨hSI hw, hwadj⟩) u
            (Finset.mem_filter.mpr ⟨hSI hu, hadj⟩)
        · have hpos : 0 < (S \ J).card := by omega
          obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
          exact ⟨u, hu, fun w hw hwadj => absurd ⟨w, hw, hwadj⟩ h⟩
      obtain ⟨u, huSJ, huniq⟩ := hu
      have huS : u ∈ S := (Finset.mem_sdiff.mp huSJ).1
      have hnadj : ∀ w ∈ S.erase u, ¬ G.Adj v w := by
        intro w hw hadj
        have hwS := Finset.mem_of_mem_erase hw
        by_cases hwJ : w ∈ J
        · exact hJ hvJ hwJ (fun h => hvS (h ▸ hwS)) hadj
        · exact Finset.ne_of_mem_erase hw (huniq w (Finset.mem_sdiff.mpr ⟨hwS, hwJ⟩) hadj)
      have hT : G.IsIndepSet ((insert v (S.erase u) : Finset V) : Set V) := by
        intro x hx y hy hxy hadj
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with hx' | hx'
        · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with hy' | hy'
          · exact hxy (hx'.trans hy'.symm)
          · exact hnadj y hy' (hx' ▸ hadj)
        · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with hy' | hy'
          · exact hnadj x hx' (hy' ▸ hadj.symm)
          · exact hS (Finset.mem_coe.mpr (Finset.mem_of_mem_erase hx'))
              (Finset.mem_coe.mpr (Finset.mem_of_mem_erase hy')) hxy hadj
      have hTJ : insert v (S.erase u) \ J = (S \ J).erase u := by
        ext w
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨h0 | ⟨h1, h2⟩, h3⟩
          · exact absurd (h0 ▸ hvJ) h3
          · exact ⟨h1, h2, h3⟩
        · rintro ⟨h1, h2, h3⟩
          exact ⟨Or.inr ⟨h1, h2⟩, h3⟩
      have hTc : (insert v (S.erase u)).card = J.card := by
        have hSpos : 0 < S.card := Finset.card_pos.mpr ⟨u, huS⟩
        rw [Finset.card_insert_of_notMem (fun h => hvS (Finset.mem_of_mem_erase h)),
          Finset.card_erase_of_mem huS]
        omega
      have hTn : (insert v (S.erase u) \ J).card = n := by
        rw [hTJ, Finset.card_erase_of_mem huSJ]
        omega
      have hTI : insert v (S.erase u) \ J ⊆ I := by
        rw [hTJ]
        exact (Finset.erase_subset _ _).trans hSI
      exact Relation.ReflTransGen.head ⟨hS, hT, u, huS, v, hvS, rfl⟩ (ih _ hT hTc hTn hTI)
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · have h1 : Is = ∅ := Finset.card_eq_zero.mp (hk1.trans hk0)
    have h2 : It = ∅ := Finset.card_eq_zero.mp (hk2.trans hk0)
    rw [h1, h2]
  · obtain ⟨C⟩ := hcol
    obtain ⟨v0, _⟩ := Finset.card_pos.mp (by omega : 0 < Is.card)
    have hne : (Finset.univ : Finset (Fin c)).Nonempty := ⟨C v0, Finset.mem_univ _⟩
    obtain ⟨y, _, hy⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
      (s := OMA.S_arxiv_2506_03319.C1 G (Is ∪ It)) (t := Finset.univ) (f := fun v => C v) (n := k)
      (fun a _ => Finset.mem_univ _) hne (by rw [Finset.card_univ, Fintype.card_fin]; exact hcard)
    obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq hy
    have hJ : G.IsIndepSet (J : Set V) := by
      intro x hx z hz _ hadj
      have h1 : C x = y := (Finset.mem_filter.mp (hJsub (Finset.mem_coe.mp hx))).2
      have h2 : C z = y := (Finset.mem_filter.mp (hJsub (Finset.mem_coe.mp hz))).2
      exact C.valid hadj (h1.trans h2.symm)
    have hJX : ∀ X' : Finset V, X' ⊆ Is ∪ It →
        ∀ v ∈ J, v ∉ X' ∧ (X'.filter (G.Adj v)).card ≤ 1 := by
      intro X' hX' v hv
      have hv1 := (Finset.mem_filter.mp (hJsub hv)).1
      unfold OMA.S_arxiv_2506_03319.C1 at hv1
      obtain ⟨Y, hY, hvY⟩ := Finset.mem_biUnion.mp hv1
      have hY1 := (Finset.mem_filter.mp hY).2
      unfold OMA.S_arxiv_2506_03319.projClass at hvY
      obtain ⟨hvX, hfilt⟩ := (Finset.mem_filter.mp hvY).2
      refine ⟨fun h => hvX (hX' h), ?_⟩
      calc (X'.filter (G.Adj v)).card ≤ ((Is ∪ It).filter (G.Adj v)).card :=
            Finset.card_le_card (Finset.filter_subset_filter _ hX')
        _ ≤ 1 := by rw [hfilt]; exact hY1
    have p1 := key Is J hJ (hJX Is Finset.subset_union_left) _ Is hIs (by omega) rfl
      Finset.sdiff_subset
    have p2 := key It J hJ (hJX It Finset.subset_union_right) _ It hIt (by omega) rfl
      Finset.sdiff_subset
    exact p1.trans (hrev _ _ p2)
