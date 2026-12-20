import OMAReductions.R_SteinerSystems_large_steiner_systems_R1


open scoped BigOperators

 theorem OMA.solution : OMA.R_SteinerSystems_large_steiner_systems_R1.H2 := by
  intro t k n C htk hkn hweight hdist R hR
  let supp : (Fin n → Bool) → Finset (Fin n) :=
    fun u => Finset.univ.filter (fun i => u i = true)
  have hdiff : ∀ u v : Fin n → Bool,
      (Finset.univ.filter (fun i => u i ≠ v i)).card =
        ((supp u \ supp v).card + (supp v \ supp u).card) := by
    intro u v
    have hset : Finset.univ.filter (fun i => u i ≠ v i) =
        (supp u \ supp v) ∪ (supp v \ supp u) := by
      ext i
      simp [supp]
      cases hu : u i <;> cases hv : v i <;> simp [hu, hv]
    rw [hset]
    apply Finset.card_union_of_disjoint
    refine Finset.disjoint_left.2 ?_
    intro i hi hj
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp hj).1
  have hdiff_bound : ∀ u v : Fin n → Bool,
      (∀ i, i ∈ R → u i = true) →
      (∀ i, i ∈ R → v i = true) →
      (∀ i, u i = true → i ∈ Finset.univ) →
      (Finset.univ.filter (fun i => u i = true)).card = k →
      (Finset.univ.filter (fun i => v i = true)).card = k →
      (Finset.univ.filter (fun i => u i ≠ v i)).card ≤ 2 * (k - t) := by
    intro u v huR hvR huall huc hvc
    let S := supp u
    let T := supp v
    have hRS : R ⊆ S := by
      intro i hi
      simp [S, supp, huR i hi]
    have hRT : R ⊆ T := by
      intro i hi
      simp [T, supp, hvR i hi]
    have hint : t ≤ (S ∩ T).card := by
      have hsub : R ⊆ S ∩ T := Finset.subset_inter hRS hRT
      exact hR ▸ Finset.card_le_card hsub
    have hSc : S.card = k := by simpa [S, supp] using huc
    have hTc : T.card = k := by simpa [T, supp] using hvc
    have hcardS : (S \ T).card + (S ∩ T).card = k := by
      rw [Finset.card_sdiff_add_card_inter]
      exact hSc
    have hcardT : (T \ S).card + (S ∩ T).card = k := by
      calc
        (T \ S).card + (S ∩ T).card = T.card := by
          simpa [Finset.inter_comm] using (Finset.card_sdiff_add_card_inter T S)
        _ = k := hTc
    have heq : (Finset.univ.filter (fun i => u i ≠ v i)).card =
        (S \ T).card + (T \ S).card := by
      simpa [S, T] using hdiff u v
    rw [heq]
    omega
  apply Finset.card_le_one.mpr
  intro B hB D hD
  have hBmem : B ∈ C.image supp := (Finset.mem_filter.mp hB).1
  have hDmem : D ∈ C.image supp := (Finset.mem_filter.mp hD).1
  obtain ⟨u, huC, huB⟩ := Finset.mem_image.mp hBmem
  obtain ⟨v, hvC, hvD⟩ := Finset.mem_image.mp hDmem
  have hBR : R ⊆ B := (Finset.mem_filter.mp hB).2
  have hDR : R ⊆ D := (Finset.mem_filter.mp hD).2
  by_contra hneBD
  have huv : u ≠ v := by
    intro huv
    apply hneBD
    calc
      B = supp u := huB.symm
      _ = supp v := by rw [huv]
      _ = D := hvD
  have hdistuv := hdist u huC v hvC huv
  have huc : (supp u).card = k := by simpa [supp] using hweight u huC
  have hvc : (supp v).card = k := by simpa [supp] using hweight v hvC
  have huR : ∀ i, i ∈ R → u i = true := by
    intro i hi
    have : i ∈ supp u := by
      rw [huB]
      exact hBR hi
    simpa [supp] using this
  have hvR : ∀ i, i ∈ R → v i = true := by
    intro i hi
    have : i ∈ supp v := by
      rw [hvD]
      exact hDR hi
    simpa [supp] using this
  have hbound := hdiff_bound u v huR hvR (fun i hi => Finset.mem_univ i) huc hvc
  omega

