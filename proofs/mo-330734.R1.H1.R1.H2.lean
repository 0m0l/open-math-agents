import OMAReductions.R_mo_330734_R1_H1_R1

-- Step mo-330734.R1.H1.R1.H2: hypothesis H2 of reduction mo-330734.R1.H1.R1
-- Credit: @Faisven22

namespace OMA.P_mo_330734_R1_H1_R1_H2

open OMA.S_mo_330734 OMA.R_mo_330734_R1_H1_R1 Finset
open scoped BigOperators

/-! ## 1. Pluhár's random-ordering greedy 2-coloring for linear uniform hypergraphs -/

private lemma fact_mul_choose_split (m : ℕ) (hm : 1 ≤ m) :
    (2 * m - 1).factorial =
      ((2 * m - 1) * (2 * m - 2).choose (m - 1)) * ((m - 1).factorial * (m - 1).factorial) := by
  have h1 : 2 * m - 1 = (2 * m - 2) + 1 := by omega
  have h2 : 2 * m - 2 = (m - 1) + (m - 1) := by omega
  have hch := Nat.choose_mul_factorial_mul_factorial (show m - 1 ≤ 2 * m - 2 by omega)
  rw [show 2 * m - 2 - (m - 1) = m - 1 by omega] at hch
  rw [h1, Nat.factorial_succ, ← hch]
  ring

/-- For fixed disjoint sets `A, B` of size `m - 1` and a point `x ∉ A ∪ B` in `Fin N`,
the permutations `σ` placing `A` below `x` and `B` above `x` form an exact fraction
`1 / ((2m - 1) * choose (2m - 2) (m - 1))` of `Equiv.Perm (Fin N)`. -/
private theorem bad_perm_count {N m : ℕ} (hm : 2 ≤ m)
    (D E : Finset (Fin N)) (x : Fin N)
    (hD : D.card = m) (hE : E.card = m) (hDE : D ∩ E = {x}) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin N) =>
      (∀ y ∈ D, σ y ≤ σ x) ∧ (∀ z ∈ E, σ x ≤ σ z))).card *
      ((2 * m - 1) * (2 * m - 2).choose (m - 1)) = Fintype.card (Equiv.Perm (Fin N)) := by
  classical
  let S : Finset (Fin N) := D ∪ E
  have hxD : x ∈ D := (Finset.mem_inter.mp (by rw [hDE]; simp)).1
  have hxE : x ∈ E := (Finset.mem_inter.mp (by rw [hDE]; simp)).2
  have hScard : S.card = 2 * m - 1 := by
    have hu := Finset.card_union_add_card_inter D E
    rw [hD, hE, hDE, Finset.card_singleton] at hu
    dsimp [S]; omega
  let Bad : Finset (Equiv.Perm (Fin N)) :=
    Finset.univ.filter (fun σ => (∀ y ∈ D, σ y ≤ σ x) ∧ (∀ z ∈ E, σ x ≤ σ z))
  -- Double count pairs (σ, τ) in Equiv.Perm (Fin N) × Equiv.Perm S with σ * ofSubtype τ ∈ Bad
  let P (σ : Equiv.Perm (Fin N)) (τ : Equiv.Perm {v // v ∈ S}) : Prop :=
    σ * Equiv.Perm.ofSubtype τ ∈ Bad
  have h_lhs :
      ∑ τ : Equiv.Perm {v // v ∈ S}, (Finset.univ.filter (fun σ => P σ τ)).card =
        (2 * m - 1).factorial * Bad.card := by
    have hconst : ∀ τ : Equiv.Perm {v // v ∈ S},
        (Finset.univ.filter (fun σ => P σ τ)).card = Bad.card := by
      intro τ
      refine Finset.card_bij (fun σ _ => σ * Equiv.Perm.ofSubtype τ) ?_ ?_ ?_
      · intro σ hσ; exact (Finset.mem_filter.mp hσ).2
      · intro σ₁ _ σ₂ _ h; exact mul_right_cancel h
      · intro σ hσ
        refine ⟨σ * (Equiv.Perm.ofSubtype τ)⁻¹, ?_, by simp⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [P] using hσ⟩
    rw [Finset.sum_congr rfl (fun τ _ => hconst τ), Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_coe, hScard, smul_eq_mul]
  have h_rhs :
      ∑ σ : Equiv.Perm (Fin N), (Finset.univ.filter (fun τ => P σ τ)).card =
        Fintype.card (Equiv.Perm (Fin N)) * ((m - 1).factorial * (m - 1).factorial) := by
    have hconst : ∀ σ : Equiv.Perm (Fin N),
        (Finset.univ.filter (fun τ => P σ τ)).card = (m - 1).factorial * (m - 1).factorial := by
      intro σ
      -- Order the image S.image σ via orderEmbOfFin
      have himg_card : (S.image σ).card = 2 * m - 1 := by
        rw [Finset.card_image_of_injective S σ.injective, hScard]
      let emb : Fin (2 * m - 1) ↪o Fin N := (S.image σ).orderEmbOfFin himg_card
      let mid : Fin (2 * m - 1) := ⟨m - 1, by omega⟩
      have hmid_mem : emb mid ∈ S.image σ := Finset.orderEmbOfFin_mem (S.image σ) himg_card mid
      let x0 : {v // v ∈ S} := ⟨σ.symm (emb mid), by
        obtain ⟨u, hu, hsu⟩ := Finset.mem_image.mp hmid_mem
        have : σ.symm (emb mid) = u := by rw [← hsu]; simp
        rw [this]; exact hu⟩
      have hx0_val : σ x0.1 = emb mid := by simp [x0]
      let A : Finset {v // v ∈ S} := Finset.univ.filter (fun u => u.1 ∈ D ∧ u.1 ≠ x)
      let B : Finset {v // v ∈ S} := Finset.univ.filter (fun u => u.1 ∈ E ∧ u.1 ≠ x)
      let L : Finset {v // v ∈ S} := Finset.univ.filter (fun u => σ u.1 < emb mid)
      let R : Finset {v // v ∈ S} := Finset.univ.filter (fun u => emb mid < σ u.1)
      have hA_card : A.card = m - 1 := by
        have : A.card = (D.erase x).card := by
          refine Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_
          · intro u hu
            have hu' := (Finset.mem_filter.mp hu).2
            exact Finset.mem_erase.mpr ⟨hu'.2, hu'.1⟩
          · intro u₁ _ u₂ _ h; exact Subtype.ext h
          · intro u hu
            have hu' := Finset.mem_erase.mp hu
            exact ⟨⟨u, Finset.mem_union_left E hu'.2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu'.2, hu'.1⟩, rfl⟩
        rw [this, Finset.card_erase_of_mem hxD, hD]
      have hB_card : B.card = m - 1 := by
        have : B.card = (E.erase x).card := by
          refine Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_
          · intro u hu
            have hu' := (Finset.mem_filter.mp hu).2
            exact Finset.mem_erase.mpr ⟨hu'.2, hu'.1⟩
          · intro u₁ _ u₂ _ h; exact Subtype.ext h
          · intro u hu
            have hu' := Finset.mem_erase.mp hu
            exact ⟨⟨u, Finset.mem_union_right D hu'.2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu'.2, hu'.1⟩, rfl⟩
        rw [this, Finset.card_erase_of_mem hxE, hE]
      have hL_card : L.card = m - 1 := by
        have : L.card = (Finset.univ.filter (fun i : Fin (2 * m - 1) => i < mid)).card := by
          refine Finset.card_bij
            (fun u hu => ((S.image σ).orderIsoOfFin himg_card).symm
              ⟨σ u.1, Finset.mem_image_of_mem σ u.2⟩)
            ?_ ?_ ?_
          · intro u hu
            have hlt : σ u.1 < emb mid := (Finset.mem_filter.mp hu).2
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            by_contra! hge
            have h1 : emb mid ≤ emb (((S.image σ).orderIsoOfFin himg_card).symm
                ⟨σ u.1, Finset.mem_image_of_mem σ u.2⟩) := emb.monotone hge
            have h2 : emb (((S.image σ).orderIsoOfFin himg_card).symm
                ⟨σ u.1, Finset.mem_image_of_mem σ u.2⟩) = σ u.1 := by
              change (((S.image σ).orderIsoOfFin himg_card)
                (((S.image σ).orderIsoOfFin himg_card).symm
                  ⟨σ u.1, Finset.mem_image_of_mem σ u.2⟩)).1 = σ u.1
              simp
            rw [h2] at h1
            exact not_lt_of_ge h1 hlt
          · intro u₁ _ u₂ _ h
            have h' := congrArg (fun i => ((S.image σ).orderIsoOfFin himg_card i).1) h
            simp only [OrderIso.apply_symm_apply] at h'
            exact Subtype.ext (σ.injective h')
          · intro i hi
            have him : emb i ∈ S.image σ := Finset.orderEmbOfFin_mem (S.image σ) himg_card i
            obtain ⟨u, huS, hsu⟩ := Finset.mem_image.mp him
            refine ⟨⟨u, huS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · rw [hsu]; exact emb.strictMono (Finset.mem_filter.mp hi).2
            · apply ((S.image σ).orderIsoOfFin himg_card).injective
              apply Subtype.ext
              simp only [OrderIso.apply_symm_apply]
              exact hsu
        rw [this]
        have hfin : (Finset.univ.filter (fun i : Fin (2 * m - 1) => i < mid)).card = m - 1 := by
          have : (Finset.univ.filter (fun i : Fin (2 * m - 1) => i < mid)).card =
              (Finset.range (m - 1)).card := by
            refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
            · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
            · intro i _ j _ h; exact Fin.ext h
            · intro k hk
              have hk' := Finset.mem_range.mp hk
              exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'⟩, rfl⟩
          rw [this, Finset.card_range]
        exact hfin
      have hR_card : R.card = m - 1 := by
        have hdisjLR : Disjoint L R := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => lt_asymm h1 h2)
        have hx0_notLR : x0 ∉ L ∪ R := by
          simp [L, R, hx0_val]
        have hunion : insert x0 (L ∪ R) = Finset.univ := by
          ext u
          simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_univ, iff_true]
          rcases lt_trichotomy (σ u.1) (emb mid) with hlt | heq | hgt
          · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
          · left; exact Subtype.ext (σ.injective (heq.trans hx0_val.symm))
          · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩))
        have hc := congrArg Finset.card hunion
        rw [Finset.card_insert_of_notMem hx0_notLR, Finset.card_union_of_disjoint hdisjLR,
          Finset.card_univ, Fintype.card_coe, hScard, hL_card] at hc
        omega
      -- Characterize τ ∈ filter (P σ)
      have hchar : ∀ τ : Equiv.Perm {v // v ∈ S},
          P σ τ ↔ τ ⟨x, Finset.mem_union_left E hxD⟩ = x0 ∧
            (∀ u ∈ A, τ u ∈ L) ∧ (∀ u ∈ B, τ u ∈ R) := by
        intro τ
        have hof : ∀ u : {v // v ∈ S}, (σ * Equiv.Perm.ofSubtype τ) u.1 = σ (τ u).1 := by
          intro u
          simp [Equiv.Perm.mul_apply, Equiv.Perm.ofSubtype_apply_of_mem _ u.2]
        constructor
        · intro hP
          have hbad := (Finset.mem_filter.mp hP).2
          have hDle : ∀ u ∈ A, σ (τ u).1 < σ (τ ⟨x, Finset.mem_union_left E hxD⟩).1 := by
            intro u hu
            have hu' := (Finset.mem_filter.mp hu).2
            have hle := hbad.1 u.1 hu'.1
            rw [hof u, hof ⟨x, Finset.mem_union_left E hxD⟩] at hle
            have hne : u ≠ ⟨x, Finset.mem_union_left E hxD⟩ := fun h => hu'.2 (congrArg Subtype.val h)
            exact lt_of_le_of_ne hle (fun heq => hne (τ.injective (Subtype.ext (σ.injective heq))))
          have hEge : ∀ u ∈ B, σ (τ ⟨x, Finset.mem_union_left E hxD⟩).1 < σ (τ u).1 := by
            intro u hu
            have hu' := (Finset.mem_filter.mp hu).2
            have hle := hbad.2 u.1 hu'.1
            rw [hof u, hof ⟨x, Finset.mem_union_left E hxD⟩] at hle
            have hne : u ≠ ⟨x, Finset.mem_union_left E hxD⟩ := fun h => hu'.2 (congrArg Subtype.val h)
            exact lt_of_le_of_ne hle (fun heq => hne (τ.injective (Subtype.ext (σ.injective heq.symm))))
          -- Therefore τ x must be x0 (its rank in S.image σ is m - 1)
          set y := τ ⟨x, Finset.mem_union_left E hxD⟩ with hy
          have htx : y = x0 := by
            by_contra hne
            rcases lt_or_gt_of_ne (fun h => hne (Subtype.ext (σ.injective (h.trans hx0_val.symm)))) with hlt | hgt
            · -- σ y.1 < emb mid, so A.image τ ⊆ L.erase y, impossible by card!
              have hsub : A.image τ ⊆ L.erase y := by
                intro w hw
                obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
                have hlt1 := hDle u hu
                exact Finset.mem_erase.mpr ⟨fun h => (lt_irrefl _ (h ▸ hlt1)),
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt1.trans hlt⟩⟩
              have hyL : y ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
              have hc := Finset.card_le_card hsub
              rw [Finset.card_image_of_injective A τ.injective, hA_card,
                Finset.card_erase_of_mem hyL, hL_card] at hc
              omega
            · -- emb mid < σ y.1, so B.image τ ⊆ R.erase y, impossible by card!
              have hsub : B.image τ ⊆ R.erase y := by
                intro w hw
                obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
                have hgt1 := hEge u hu
                exact Finset.mem_erase.mpr ⟨fun h => (lt_irrefl _ (h ▸ hgt1)),
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt.trans hgt1⟩⟩
              have hyR : y ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
              have hc := Finset.card_le_card hsub
              rw [Finset.card_image_of_injective B τ.injective, hB_card,
                Finset.card_erase_of_mem hyR, hR_card] at hc
              omega
          refine ⟨htx, ?_, ?_⟩
          · intro u hu
            have hlt := hDle u hu
            rw [htx, hx0_val] at hlt
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
          · intro u hu
            have hgt := hEge u hu
            rw [htx, hx0_val] at hgt
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
        · rintro ⟨htx, hAL, hBR⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · intro y hy
            by_cases hyx : y = x
            · subst hyx; exact le_refl _
            · let u : {v // v ∈ S} := ⟨y, Finset.mem_union_left E hy⟩
              have huA : u ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy, hyx⟩
              have hlt : σ (τ u).1 < emb mid := (Finset.mem_filter.mp (hAL u huA)).2
              rw [hof u, hof ⟨x, Finset.mem_union_left E hxD⟩, htx, hx0_val]
              exact le_of_lt hlt
          · intro z hz
            by_cases hzx : z = x
            · subst hzx; exact le_refl _
            · let u : {v // v ∈ S} := ⟨z, Finset.mem_union_right D hz⟩
              have huB : u ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz, hzx⟩
              have hgt : emb mid < σ (τ u).1 := (Finset.mem_filter.mp (hBR u huB)).2
              rw [hof u, hof ⟨x, Finset.mem_union_left E hxD⟩, htx, hx0_val]
              exact le_of_lt hgt
      -- Biject good τ with (A ≃ L) × (B ≃ R)
      have hdisjAB : Disjoint A B := by
        refine Finset.disjoint_filter.mpr ?_
        intro u _ h1 h2
        have hmem : u.1 ∈ D ∩ E := Finset.mem_inter.mpr ⟨h1.1, h2.1⟩
        rw [hDE, Finset.mem_singleton] at hmem
        exact h1.2 hmem
      have hdisjLR : Disjoint L R := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => lt_asymm h1 h2)
      have hA_notx : (⟨x, Finset.mem_union_left E hxD⟩ : {v // v ∈ S}) ∉ A := by simp [A]
      have hB_notx : (⟨x, Finset.mem_union_left E hxD⟩ : {v // v ∈ S}) ∉ B := by simp [B]
      have hL_notx0 : x0 ∉ L := by simp [L, hx0_val]
      have hR_notx0 : x0 ∉ R := by simp [R, hx0_val]
      have hpartAB : ∀ u : {v // v ∈ S}, u = ⟨x, Finset.mem_union_left E hxD⟩ ∨ u ∈ A ∨ u ∈ B := by
        intro u
        by_cases hux : u.1 = x
        · left; exact Subtype.ext hux
        · rcases Finset.mem_union.mp u.2 with huD | huE
          · right; left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huD, hux⟩
          · right; right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huE, hux⟩
      have hpartLR : ∀ u : {v // v ∈ S}, u = x0 ∨ u ∈ L ∨ u ∈ R := by
        intro u
        rcases lt_trichotomy (σ u.1) (emb mid) with hlt | heq | hgt
        · right; left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        · left; exact Subtype.ext (σ.injective (heq.trans hx0_val.symm))
        · right; right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
      have hbij : (Finset.univ.filter (fun τ => P σ τ)).card =
          Fintype.card ((A ≃ L) × (B ≃ R)) := by
        rw [← Finset.card_univ]
        refine Finset.card_bij
          (fun τ hτ =>
            let h := (hchar τ).mp (Finset.mem_filter.mp hτ).2
            (Equiv.ofBijective (fun u : A => (⟨τ u.1, h.2.1 u.1 u.2⟩ : L))
              ((Fintype.bijective_iff_injective_and_card _).mpr
                ⟨fun u₁ u₂ he => Subtype.ext (τ.injective (congrArg Subtype.val he)),
                 by simp [hA_card, hL_card]⟩),
             Equiv.ofBijective (fun u : B => (⟨τ u.1, h.2.2 u.1 u.2⟩ : R))
              ((Fintype.bijective_iff_injective_and_card _).mpr
                ⟨fun u₁ u₂ he => Subtype.ext (τ.injective (congrArg Subtype.val he)),
                 by simp [hB_card, hR_card]⟩)))
          (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro τ₁ hτ₁ τ₂ hτ₂ he
          have h1 := (hchar τ₁).mp (Finset.mem_filter.mp hτ₁).2
          have h2 := (hchar τ₂).mp (Finset.mem_filter.mp hτ₂).2
          have he1 := congrArg Prod.fst he
          have he2 := congrArg Prod.snd he
          ext u
          rcases hpartAB u with rfl | huA | huB
          · rw [h1.1, h2.1]
          · have h' : τ₁ u = τ₂ u := by
              have := congrArg (fun e : A ≃ L => (e ⟨u, huA⟩).1) he1
              simpa using this
            rw [h']
          · have h' : τ₁ u = τ₂ u := by
              have := congrArg (fun e : B ≃ R => (e ⟨u, huB⟩).1) he2
              simpa using this
            rw [h']
        · rintro ⟨fA, fB⟩ _
          let toFun (u : {v // v ∈ S}) : {v // v ∈ S} :=
            if huA : u ∈ A then (fA ⟨u, huA⟩).1
            else if huB : u ∈ B then (fB ⟨u, huB⟩).1
            else x0
          let invFun (w : {v // v ∈ S}) : {v // v ∈ S} :=
            if hwL : w ∈ L then (fA.symm ⟨w, hwL⟩).1
            else if hwR : w ∈ R then (fB.symm ⟨w, hwR⟩).1
            else ⟨x, Finset.mem_union_left E hxD⟩
          have hleft : Function.LeftInverse invFun toFun := by
            intro u
            rcases hpartAB u with rfl | huA | huB
            · simp [toFun, invFun, hA_notx, hB_notx, hL_notx0, hR_notx0]
            · have hmemL : (fA ⟨u, huA⟩).1 ∈ L := (fA ⟨u, huA⟩).2
              simp [toFun, invFun, huA, hmemL]
            · have hnotA : u ∉ A := Finset.disjoint_right.mp hdisjAB huB
              have hmemR : (fB ⟨u, huB⟩).1 ∈ R := (fB ⟨u, huB⟩).2
              have hnotL : (fB ⟨u, huB⟩).1 ∉ L := Finset.disjoint_right.mp hdisjLR hmemR
              simp [toFun, invFun, hnotA, huB, hnotL, hmemR]
          have hright : Function.RightInverse invFun toFun := by
            intro w
            rcases hpartLR w with rfl | hwL | hwR
            · simp [toFun, invFun, hA_notx, hB_notx, hL_notx0, hR_notx0]
            · have hmemA : (fA.symm ⟨w, hwL⟩).1 ∈ A := (fA.symm ⟨w, hwL⟩).2
              simp [toFun, invFun, hwL, hmemA]
            · have hnotL : w ∉ L := Finset.disjoint_right.mp hdisjLR hwR
              have hmemB : (fB.symm ⟨w, hwR⟩).1 ∈ B := (fB.symm ⟨w, hwR⟩).2
              have hnotA : (fB.symm ⟨w, hwR⟩).1 ∉ A := Finset.disjoint_right.mp hdisjAB hmemB
              simp [toFun, invFun, hnotL, hwR, hnotA, hmemB]
          let τ : Equiv.Perm {v // v ∈ S} := ⟨toFun, invFun, hleft, hright⟩
          have hτP : P σ τ := by
            rw [hchar]
            refine ⟨by simp [τ, toFun, hA_notx, hB_notx], ?_, ?_⟩
            · intro u huA; simp [τ, toFun, huA]
            · intro u huB
              have hnotA : u ∉ A := Finset.disjoint_right.mp hdisjAB huB
              simp [τ, toFun, hnotA, huB]
          refine ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτP⟩, ?_⟩
          apply Prod.ext
          · ext ⟨u, huA⟩; simp [τ, toFun]
          · ext ⟨u, huB⟩
            have hnotA : u ∉ A := Finset.disjoint_right.mp hdisjAB huB
            simp [τ, toFun, hnotA]
      rw [hbij, Fintype.card_prod]
      have eAL : A ≃ L := Fintype.equivOfCardEq (by simp [hA_card, hL_card])
      have eBR : B ≃ R := Fintype.equivOfCardEq (by simp [hB_card, hR_card])
      rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl A) eAL.symm),
        Fintype.card_congr (Equiv.equivCongr (Equiv.refl B) eBR.symm),
        Fintype.card_perm, Fintype.card_perm, Fintype.card_coe, Fintype.card_coe,
        hA_card, hB_card]
    rw [Finset.sum_congr rfl (fun σ _ => hconst σ), Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hswap :
      ∑ τ : Equiv.Perm {v // v ∈ S}, (Finset.univ.filter (fun σ => P σ τ)).card =
      ∑ σ : Equiv.Perm (Fin N), (Finset.univ.filter (fun τ => P σ τ)).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  rw [h_lhs, h_rhs] at hswap
  have hfac := fact_mul_choose_split m (by omega)
  rw [hfac] at hswap
  have hpos : 0 < (m - 1).factorial * (m - 1).factorial :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have hmul : Bad.card * ((2 * m - 1) * (2 * m - 2).choose (m - 1)) *
      ((m - 1).factorial * (m - 1).factorial) =
      Fintype.card (Equiv.Perm (Fin N)) * ((m - 1).factorial * (m - 1).factorial) := by
    linarith
  exact Nat.eq_of_mul_eq_mul_right hpos hmul

/-- Pluhár's coloring criterion: if the number of ordered intersecting pairs in a linear
`m`-uniform hypergraph on `Fin N` is strictly less than `(2m - 1) * choose (2m - 2) (m - 1)`,
then the hypergraph admits a proper 2-coloring. -/
private theorem pluhar_coloring {N m : ℕ} (hm : 2 ≤ m)
    (F : Finset (Finset (Fin N)))
    (hunif : ∀ E ∈ F, E.card = m)
    (hlin : ∀ E ∈ F, ∀ D ∈ F, E ≠ D → (E ∩ D).card ≤ 1)
    (hbound : ((F ×ˢ F).filter (fun p => p.1 ≠ p.2 ∧ (p.1 ∩ p.2).Nonempty)).card <
      (2 * m - 1) * (2 * m - 2).choose (m - 1)) :
    ∃ c : Fin N → Bool, ∀ E ∈ F, ∃ x ∈ E, ∃ y ∈ E, c x ≠ c y := by
  classical
  let pairs := (F ×ˢ F).filter (fun p => p.1 ≠ p.2 ∧ (p.1 ∩ p.2).Nonempty)
  let badFor (p : Finset (Fin N) × Finset (Fin N)) : Finset (Equiv.Perm (Fin N)) :=
    Finset.univ.filter (fun σ => ∃ x ∈ p.1 ∩ p.2, (∀ y ∈ p.1, σ y ≤ σ x) ∧ (∀ z ∈ p.2, σ x ≤ σ z))
  let T : ℕ := (2 * m - 1) * (2 * m - 2).choose (m - 1)
  have hTpos : 0 < T := Nat.mul_pos (by omega) (Nat.choose_pos (by omega))
  have hbad_card : ∀ p ∈ pairs, (badFor p).card * T = Fintype.card (Equiv.Perm (Fin N)) := by
    intro p hp
    obtain ⟨hpFF, hne, hne_inter⟩ := Finset.mem_filter.mp hp
    obtain ⟨hD, hE⟩ := Finset.mem_product.mp hpFF
    have hle1 := hlin p.1 hD p.2 hE hne
    have hcard1 : (p.1 ∩ p.2).card = 1 := le_antisymm hle1 (Finset.card_pos.mpr hne_inter)
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard1
    have heq : badFor p = Finset.univ.filter (fun σ : Equiv.Perm (Fin N) =>
        (∀ y ∈ p.1, σ y ≤ σ x) ∧ (∀ z ∈ p.2, σ x ≤ σ z)) := by
      ext σ
      simp only [badFor, Finset.mem_filter, Finset.mem_univ, true_and, hx, Finset.mem_singleton,
        exists_eq_left]
    rw [heq]
    exact bad_perm_count (by omega) p.1 p.2 x (hunif p.1 hD) (hunif p.2 hE) hx
  have hsum : (pairs.biUnion badFor).card * T < Fintype.card (Equiv.Perm (Fin N)) * T := by
    have h1 : (pairs.biUnion badFor).card * T ≤ (∑ p ∈ pairs, (badFor p).card) * T :=
      Nat.mul_le_mul_right T Finset.card_biUnion_le
    have h2 : (∑ p ∈ pairs, (badFor p).card) * T = pairs.card * Fintype.card (Equiv.Perm (Fin N)) := by
      rw [Finset.sum_mul, Finset.sum_congr rfl (fun p hp => hbad_card p hp), Finset.sum_const, smul_eq_mul]
    have h3 : pairs.card * Fintype.card (Equiv.Perm (Fin N)) < T * Fintype.card (Equiv.Perm (Fin N)) :=
      Nat.mul_lt_mul_of_pos_right hbound (Fintype.card_pos)
    linarith
  have hlt : (pairs.biUnion badFor).card < (Finset.univ : Finset (Equiv.Perm (Fin N))).card := by
    rw [Finset.card_univ]
    exact Nat.lt_of_mul_lt_mul_right hsum
  obtain ⟨σ, _, hσ⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  let c : Fin N → Bool := fun v => decide (∃ D ∈ F, v ∈ D ∧ ∀ y ∈ D, σ y ≤ σ v)
  refine ⟨c, ?_⟩
  intro E hE
  have hEne : E.Nonempty := Finset.card_pos.mp (by rw [hunif E hE]; omega)
  obtain ⟨xmax, hxmaxE, hmax⟩ := Finset.exists_max_image E σ hEne
  obtain ⟨xmin, hxminE, hmin⟩ := Finset.exists_min_image E σ hEne
  have hctrue : c xmax = true := decide_eq_true ⟨E, hE, hxmaxE, hmax⟩
  have hcfalse : c xmin = false := by
    rw [Bool.eq_false_iff]
    intro ht
    obtain ⟨D, hD, hxminD, hDle⟩ := of_decide_eq_true ht
    have hDE : D ≠ E := by
      intro heq; subst D
      have hle := hDle xmax hxmaxE
      have hge := hmin xmax hxmaxE
      have hxe : xmax = xmin := σ.injective (le_antisymm hle hge)
      have hsub : E ⊆ {xmin} := by
        intro y hy
        rw [Finset.mem_singleton]
        exact σ.injective (le_antisymm (hDle y hy) (hmin y hy))
      have hc := Finset.card_le_card hsub
      rw [hunif E hE, Finset.card_singleton] at hc
      omega
    apply hσ
    refine Finset.mem_biUnion.mpr ⟨(D, E), ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hD, hE⟩, hDE,
        ⟨xmin, Finset.mem_inter.mpr ⟨hxminD, hxminE⟩⟩⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, xmin,
        Finset.mem_inter.mpr ⟨hxminD, hxminE⟩, hDle, hmin⟩
  exact ⟨xmax, hxmaxE, xmin, hxminE, by rw [hctrue, hcfalse]; decide⟩

/-! ## 2. Degree and pair-count bounds for linear `m`-uniform hypergraphs -/

private lemma deg_bound {N m : ℕ} (_hm : 2 ≤ m) (F : Finset (Finset (Fin N)))
    (hunif : ∀ E ∈ F, E.card = m)
    (hlin : ∀ E ∈ F, ∀ D ∈ F, E ≠ D → (E ∩ D).card ≤ 1) (v : Fin N) :
    (F.filter (fun E => v ∈ E)).card * (m - 1) ≤ N - 1 := by
  classical
  let Fv := F.filter (fun E => v ∈ E)
  have hdisj : (Fv : Set (Finset (Fin N))).PairwiseDisjoint (fun E => E.erase v) := by
    intro E hE D hD hne
    refine Finset.disjoint_left.mpr ?_
    intro u huE huD
    have huE' := Finset.mem_erase.mp huE
    have huD' := Finset.mem_erase.mp huD
    have hE' := Finset.mem_filter.mp hE
    have hD' := Finset.mem_filter.mp hD
    have h2 : ({u, v} : Finset (Fin N)) ⊆ E ∩ D := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨huE'.2, huD'.2⟩
      · exact Finset.mem_inter.mpr ⟨hE'.2, hD'.2⟩
    have hc := Finset.card_le_card h2
    rw [Finset.card_pair huE'.1] at hc
    have hl := hlin E hE'.1 D hD'.1 hne
    omega
  have hsub : Fv.biUnion (fun E => E.erase v) ⊆ Finset.univ.erase v := by
    intro u hu
    obtain ⟨E, _, huE⟩ := Finset.mem_biUnion.mp hu
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp huE).1, Finset.mem_univ u⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ, Fintype.card_fin] at hcard
  have hsum : ∑ E ∈ Fv, (E.erase v).card = Fv.card * (m - 1) := by
    rw [Finset.sum_congr rfl (fun E hE => by
      have hE' := Finset.mem_filter.mp hE
      rw [Finset.card_erase_of_mem hE'.2, hunif E hE'.1])]
    simp
  dsimp [Fv] at hsum hcard
  omega

private lemma pairs_card_eq_sum_deg {N : ℕ} (F : Finset (Finset (Fin N)))
    (hlin : ∀ E ∈ F, ∀ D ∈ F, E ≠ D → (E ∩ D).card ≤ 1) :
    ((F ×ˢ F).filter (fun p => p.1 ≠ p.2 ∧ (p.1 ∩ p.2).Nonempty)).card =
      ∑ v : Fin N, (F.filter (fun E => v ∈ E)).card * ((F.filter (fun E => v ∈ E)).card - 1) := by
  classical
  let pairs := (F ×ˢ F).filter (fun p => p.1 ≠ p.2 ∧ (p.1 ∩ p.2).Nonempty)
  let pv (v : Fin N) := ((F.filter (fun E => v ∈ E)) ×ˢ (F.filter (fun E => v ∈ E))).filter
    (fun p => p.1 ≠ p.2)
  have hdisj : ((Finset.univ : Finset (Fin N)) : Set (Fin N)).PairwiseDisjoint pv := by
    intro u _ v _ huv
    refine Finset.disjoint_left.mpr ?_
    intro p hpu hpv
    have hu := Finset.mem_filter.mp hpu
    have hv := Finset.mem_filter.mp hpv
    obtain ⟨hu1, hu2⟩ := Finset.mem_product.mp hu.1
    obtain ⟨hv1, hv2⟩ := Finset.mem_product.mp hv.1
    have h2 : ({u, v} : Finset (Fin N)) ⊆ p.1 ∩ p.2 := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hu1).2, (Finset.mem_filter.mp hu2).2⟩
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hv1).2, (Finset.mem_filter.mp hv2).2⟩
    have hc := Finset.card_le_card h2
    rw [Finset.card_pair huv] at hc
    have hl := hlin p.1 (Finset.mem_filter.mp hu1).1 p.2 (Finset.mem_filter.mp hu2).1 hu.2
    omega
  have hunion : pairs = Finset.univ.biUnion pv := by
    ext p
    simp only [pairs, pv, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨h1, h2⟩, hne, ⟨v, hv⟩⟩
      obtain ⟨hv1, hv2⟩ := Finset.mem_inter.mp hv
      exact ⟨v, ⟨⟨h1, hv1⟩, ⟨h2, hv2⟩⟩, hne⟩
    · rintro ⟨v, ⟨⟨h1, hv1⟩, ⟨h2, hv2⟩⟩, hne⟩
      exact ⟨⟨h1, h2⟩, hne, ⟨v, Finset.mem_inter.mpr ⟨hv1, hv2⟩⟩⟩
  change pairs.card = _
  rw [hunion, Finset.card_biUnion hdisj]
  apply Finset.sum_congr rfl
  intro v _
  dsimp [pv]
  have hdiag : ((F.filter (fun E => v ∈ E)) ×ˢ (F.filter (fun E => v ∈ E))).filter
      (fun p => p.1 ≠ p.2) = (F.filter (fun E => v ∈ E)).offDiag := by
    ext p; simp [Finset.mem_offDiag, and_assoc]
  rw [hdiag, Finset.offDiag_card]
  have h := Nat.mul_sub_left_distrib (F.filter (fun E => v ∈ E)).card
    (F.filter (fun E => v ∈ E)).card 1
  simpa using h.symm

private lemma sum_deg_eq {N m : ℕ} (F : Finset (Finset (Fin N)))
    (hunif : ∀ E ∈ F, E.card = m) :
    ∑ v : Fin N, (F.filter (fun E => v ∈ E)).card = F.card * m := by
  classical
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  have h : ∀ E ∈ F, (∑ v : Fin N, if v ∈ E then 1 else 0) = m := by
    intro E hE
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, hunif E hE]
  rw [Finset.sum_congr rfl h, Finset.sum_const, smul_eq_mul]

/-! ## 3. Good-triples bound for `m = 6`, `|E(G)| ≥ 46` on `Fin 11` -/

private lemma mem_inducedEdges {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (e : Sym2 V) :
    e ∈ inducedEdges G S ↔ e ∈ G.edgeFinset ∧ ∀ v ∈ e, v ∈ S := by
  simp [inducedEdges]

private def goodTriples (G : SimpleGraph (Fin 11)) [DecidableRel G.Adj]
    (S : Finset (Fin 11)) : Finset (Finset (Fin 11)) :=
  (S.powersetCard 3).filter (fun T => 2 ≤ (inducedEdges G T).card)

private lemma inducedEdges_compl_card (G : SimpleGraph (Fin 11)) [DecidableRel G.Adj]
    (S : Finset (Fin 11)) :
    (inducedEdges G S).card + (inducedEdges Gᶜ S).card = S.card.choose 2 := by
  classical
  have hdisj : Disjoint (inducedEdges G S) (inducedEdges Gᶜ S) := by
    refine Finset.disjoint_left.mpr ?_
    intro e h1 h2
    have h1' := SimpleGraph.mem_edgeFinset.mp ((mem_inducedEdges G S e).mp h1).1
    have h2' := SimpleGraph.mem_edgeFinset.mp ((mem_inducedEdges Gᶜ S e).mp h2).1
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeSet, SimpleGraph.compl_adj] at h1' h2'
      exact h2'.2 h1'
  have hunion : inducedEdges G S ∪ inducedEdges Gᶜ S = inducedEdges (⊤ : SimpleGraph (Fin 11)) S := by
    ext e
    simp only [Finset.mem_union, mem_inducedEdges, SimpleGraph.mem_edgeFinset]
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeSet, SimpleGraph.compl_adj, SimpleGraph.top_adj]
      by_cases huv : u = v
      · subst huv; simp
      · by_cases hadj : G.Adj u v <;> simp [huv, hadj]
  have htop : (inducedEdges (⊤ : SimpleGraph (Fin 11)) S).card = S.card.choose 2 := by
    rw [← Finset.card_powersetCard 2 S]
    refine Finset.card_bij
      (fun e _ => e.toFinset)
      ?_ ?_ ?_
    · intro e he
      have he' := (mem_inducedEdges (⊤ : SimpleGraph (Fin 11)) S e).mp he
      have htop' := SimpleGraph.mem_edgeFinset.mp he'.1
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := by simpa [SimpleGraph.top_adj] using htop'
        rw [Finset.mem_powersetCard]
        refine ⟨?_, ?_⟩
        · intro w hw
          exact he'.2 w (Sym2.mem_toFinset.mp hw)
        · rw [Sym2.toFinset_mk_eq, Finset.card_pair huv]
    · intro e₁ h₁ e₂ h₂ h
      have h₁' := SimpleGraph.mem_edgeFinset.mp ((mem_inducedEdges (⊤ : SimpleGraph (Fin 11)) S e₁).mp h₁).1
      have h₂' := SimpleGraph.mem_edgeFinset.mp ((mem_inducedEdges (⊤ : SimpleGraph (Fin 11)) S e₂).mp h₂).1
      induction e₁ using Sym2.ind with
      | _ u₁ v₁ =>
        induction e₂ using Sym2.ind with
        | _ u₂ v₂ =>
          have hne₁ : u₁ ≠ v₁ := by simpa [SimpleGraph.top_adj] using h₁'
          have hne₂ : u₂ ≠ v₂ := by simpa [SimpleGraph.top_adj] using h₂'
          simp only [Sym2.toFinset_mk_eq] at h
          have hu₁ : u₁ ∈ ({u₂, v₂} : Finset (Fin 11)) := h ▸ Finset.mem_insert_self u₁ {v₁}
          have hv₁ : v₁ ∈ ({u₂, v₂} : Finset (Fin 11)) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v₁)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu₁ hv₁
          rcases hu₁ with rfl | rfl <;> rcases hv₁ with rfl | rfl
          · exact absurd rfl hne₁
          · rfl
          · exact Sym2.eq_swap
          · exact absurd rfl hne₁
    · intro P hP
      obtain ⟨hPS, hP2⟩ := Finset.mem_powersetCard.mp hP
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hP2
      refine ⟨s(u, v), ?_, by simp [Sym2.toFinset_mk_eq]⟩
      refine (mem_inducedEdges (⊤ : SimpleGraph (Fin 11)) S s(u, v)).mpr
        ⟨SimpleGraph.mem_edgeFinset.mpr (by simpa [SimpleGraph.top_adj] using huv), ?_⟩
      intro w hw
      rcases Sym2.mem_iff.mp hw with h | h <;> rw [h]
      · exact hPS (Finset.mem_insert_self u {v})
      · exact hPS (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
  rw [← Finset.card_union_of_disjoint hdisj, hunion, htop]

private lemma badTriples_double_count (G : SimpleGraph (Fin 11)) [DecidableRel G.Adj]
    (S : Finset (Fin 11)) :
    2 * ((S.powersetCard 3).filter (fun T => (inducedEdges G T).card < 2)).card ≤
      (inducedEdges Gᶜ S).card * (S.card - 2) := by
  classical
  let B := (S.powersetCard 3).filter (fun T => (inducedEdges G T).card < 2)
  have h1 : 2 * B.card ≤ ∑ T ∈ B, (inducedEdges Gᶜ T).card := by
    calc 2 * B.card = ∑ _T ∈ B, 2 := by simp [mul_comm]
      _ ≤ ∑ T ∈ B, (inducedEdges Gᶜ T).card := by
        apply Finset.sum_le_sum
        intro T hT
        obtain ⟨hT3, hlt⟩ := Finset.mem_filter.mp hT
        have hTc := (Finset.mem_powersetCard.mp hT3).2
        have hsum := inducedEdges_compl_card G T
        rw [hTc] at hsum
        have hc3 : Nat.choose 3 2 = 3 := by decide
        omega
  have h2 : ∑ T ∈ B, (inducedEdges Gᶜ T).card =
      ∑ e ∈ inducedEdges Gᶜ S, (B.filter (fun T => e ∈ inducedEdges Gᶜ T)).card := by
    have hsub : ∀ T ∈ B, inducedEdges Gᶜ T ⊆ inducedEdges Gᶜ S := by
      intro T hT e he
      have hTS := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).1
      obtain ⟨he1, he2⟩ := (mem_inducedEdges Gᶜ T e).mp he
      exact (mem_inducedEdges Gᶜ S e).mpr ⟨he1, fun v hv => hTS (he2 v hv)⟩
    calc ∑ T ∈ B, (inducedEdges Gᶜ T).card
        = ∑ T ∈ B, ∑ e ∈ inducedEdges Gᶜ S, if e ∈ inducedEdges Gᶜ T then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro T hT
          rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hsub T hT)]
      _ = ∑ e ∈ inducedEdges Gᶜ S, ∑ T ∈ B, if e ∈ inducedEdges Gᶜ T then 1 else 0 := Finset.sum_comm
      _ = ∑ e ∈ inducedEdges Gᶜ S, (B.filter (fun T => e ∈ inducedEdges Gᶜ T)).card := by
          apply Finset.sum_congr rfl; intro e _; rw [Finset.card_filter]
  have h3 : ∀ e ∈ inducedEdges Gᶜ S,
      (B.filter (fun T => e ∈ inducedEdges Gᶜ T)).card ≤ S.card - 2 := by
    intro e he
    obtain ⟨heG, heS⟩ := (mem_inducedEdges Gᶜ S e).mp he
    have he' := SimpleGraph.mem_edgeFinset.mp heG
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := Gᶜ.ne_of_adj (by simpa [SimpleGraph.mem_edgeSet] using he')
      have huS : u ∈ S := heS u (Sym2.mem_mk_left u v)
      have hvS : v ∈ S := heS v (Sym2.mem_mk_right u v)
      let rem := (S.erase u).erase v
      have hrem_card : rem.card = S.card - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hvS⟩),
          Finset.card_erase_of_mem huS]
        omega
      rw [← hrem_card]
      have hsub : B.filter (fun T => s(u, v) ∈ inducedEdges Gᶜ T) ⊆
          rem.image (fun w => insert w {u, v}) := by
        intro T hT
        obtain ⟨hTB, heT⟩ := Finset.mem_filter.mp hT
        obtain ⟨hTS, hT3⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hTB).1
        have huT : u ∈ T := ((mem_inducedEdges Gᶜ T _).mp heT).2 u (Sym2.mem_mk_left u v)
        have hvT : v ∈ T := ((mem_inducedEdges Gᶜ T _).mp heT).2 v (Sym2.mem_mk_right u v)
        have hremT : ((T.erase u).erase v).card = 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hvT⟩),
            Finset.card_erase_of_mem huT, hT3]
        obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hremT
        have hw_mem : w ∈ (T.erase u).erase v := by rw [hw]; simp
        have hwv : w ≠ v := (Finset.mem_erase.mp hw_mem).1
        have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw_mem).2).1
        have hwT : w ∈ T := (Finset.mem_erase.mp (Finset.mem_erase.mp hw_mem).2).2
        refine Finset.mem_image.mpr ⟨w, Finset.mem_erase.mpr ⟨hwv, Finset.mem_erase.mpr ⟨hwu, hTS hwT⟩⟩, ?_⟩
        ext z
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl | rfl) <;> assumption
        · intro hzT
          by_cases hzu : z = u
          · exact Or.inr (Or.inl hzu)
          · by_cases hzv : z = v
            · exact Or.inr (Or.inr hzv)
            · left
              have : z ∈ (T.erase u).erase v := Finset.mem_erase.mpr ⟨hzv, Finset.mem_erase.mpr ⟨hzu, hzT⟩⟩
              rw [hw, Finset.mem_singleton] at this
              exact this
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
  calc 2 * B.card ≤ ∑ T ∈ B, (inducedEdges Gᶜ T).card := h1
    _ = ∑ e ∈ inducedEdges Gᶜ S, (B.filter (fun T => e ∈ inducedEdges Gᶜ T)).card := h2
    _ ≤ ∑ _e ∈ inducedEdges Gᶜ S, (S.card - 2) := Finset.sum_le_sum h3
    _ = (inducedEdges Gᶜ S).card * (S.card - 2) := by simp

private lemma goodTriples_ge_four_or_unique (G : SimpleGraph (Fin 11)) [DecidableRel G.Adj]
    (hG : 46 ≤ G.edgeFinset.card) (S : Finset (Fin 11)) (hE : 6 ≤ (inducedEdges G S).card) :
    4 ≤ (goodTriples G S).card ∨
      (2 ≤ (goodTriples G S).card ∧ S.card = 6 ∧ (inducedEdges Gᶜ S).card = 9 ∧
        (inducedEdges G S).card = 6) := by
  classical
  have hGc_all : Gᶜ.edgeFinset.card ≤ 9 := by
    have hsum := inducedEdges_compl_card G Finset.univ
    have hgu : inducedEdges G Finset.univ = G.edgeFinset := by
      ext e; simp [inducedEdges]
    have hgcu : inducedEdges Gᶜ Finset.univ = Gᶜ.edgeFinset := by
      ext e; simp [inducedEdges]
    rw [hgu, hgcu, Finset.card_univ, Fintype.card_fin] at hsum
    have hc11 : Nat.choose 11 2 = 55 := by decide
    omega
  have hGc_le : (inducedEdges Gᶜ S).card ≤ 9 := by
    have hsub : inducedEdges Gᶜ S ⊆ Gᶜ.edgeFinset := fun e he => ((mem_inducedEdges Gᶜ S e).mp he).1
    exact (Finset.card_le_card hsub).trans hGc_all
  have hScard_le : S.card ≤ 11 := by
    simpa using Finset.card_le_univ S
  have hsum_e := inducedEdges_compl_card G S
  have hS4 : 4 ≤ S.card := by
    by_contra! hlt
    have hle3 : S.card.choose 2 ≤ Nat.choose 3 2 := Nat.choose_le_choose 2 (by omega)
    have hc3 : Nat.choose 3 2 = 3 := by decide
    omega
  have hpart : (goodTriples G S).card +
      ((S.powersetCard 3).filter (fun T => (inducedEdges G T).card < 2)).card =
      S.card.choose 3 := by
    have h := Finset.card_filter_add_card_filter_not (s := S.powersetCard 3)
      (p := fun T => 2 ≤ (inducedEdges G T).card)
    simp only [not_le] at h
    rw [Finset.card_powersetCard] at h
    exact h
  have hbd := badTriples_double_count G S
  interval_cases hsc : S.card
  · have : Nat.choose 4 2 = 6 ∧ Nat.choose 4 3 = 4 := by decide
    left; omega
  · have : Nat.choose 5 2 = 10 ∧ Nat.choose 5 3 = 10 := by decide
    left; omega
  · have : Nat.choose 6 2 = 15 ∧ Nat.choose 6 3 = 20 := by decide
    by_cases h9 : (inducedEdges Gᶜ S).card = 9
    · right; exact ⟨by omega, rfl, h9, by omega⟩
    · left; omega
  · have : Nat.choose 7 3 = 35 := by decide
    left; omega
  · have : Nat.choose 8 3 = 56 := by decide
    left; omega
  · have : Nat.choose 9 3 = 84 := by decide
    left; omega
  · have : Nat.choose 10 3 = 120 := by decide
    left; omega
  · have : Nat.choose 11 3 = 165 := by decide
    left; omega

private lemma at_most_one_low_goodTriples (G : SimpleGraph (Fin 11)) [DecidableRel G.Adj]
    (hG : 46 ≤ G.edgeFinset.card) (S₁ S₂ : Finset (Fin 11))
    (h1 : S₁.card = 6 ∧ (inducedEdges Gᶜ S₁).card = 9 ∧ (inducedEdges G S₁).card = 6)
    (h2 : S₂.card = 6 ∧ (inducedEdges Gᶜ S₂).card = 9 ∧ (inducedEdges G S₂).card = 6)
    (hne : S₁ ≠ S₂) : 4 ≤ (goodTriples G S₁).card := by
  classical
  have hGc_all : Gᶜ.edgeFinset.card ≤ 9 := by
    have hsum := inducedEdges_compl_card G Finset.univ
    have hgu : inducedEdges G Finset.univ = G.edgeFinset := by ext e; simp [inducedEdges]
    have hgcu : inducedEdges Gᶜ Finset.univ = Gᶜ.edgeFinset := by ext e; simp [inducedEdges]
    rw [hgu, hgcu, Finset.card_univ, Fintype.card_fin] at hsum
    have hc11 : Nat.choose 11 2 = 55 := by decide
    omega
  have heq1 : inducedEdges Gᶜ S₁ = Gᶜ.edgeFinset :=
    Finset.eq_of_subset_of_card_le (fun e he => ((mem_inducedEdges Gᶜ S₁ e).mp he).1) (by omega)
  have heq2 : inducedEdges Gᶜ S₂ = Gᶜ.edgeFinset :=
    Finset.eq_of_subset_of_card_le (fun e he => ((mem_inducedEdges Gᶜ S₂ e).mp he).1) (by omega)
  let I := S₁ ∩ S₂
  have hIc_eq : inducedEdges Gᶜ I = Gᶜ.edgeFinset := by
    apply Finset.eq_of_subset_of_card_le (fun e he => ((mem_inducedEdges Gᶜ I e).mp he).1)
    suffices Gᶜ.edgeFinset ⊆ inducedEdges Gᶜ I by exact Finset.card_le_card this
    intro e he
    have h1m : e ∈ inducedEdges Gᶜ S₁ := heq1 ▸ he
    have h2m : e ∈ inducedEdges Gᶜ S₂ := heq2 ▸ he
    exact (mem_inducedEdges Gᶜ I e).mpr ⟨he, fun v hv =>
      Finset.mem_inter.mpr ⟨((mem_inducedEdges Gᶜ S₁ e).mp h1m).2 v hv, ((mem_inducedEdges Gᶜ S₂ e).mp h2m).2 v hv⟩⟩
  have hIcard_lt : I.card < 6 := by
    by_contra! hge
    have hsub1 : I ⊆ S₁ := Finset.inter_subset_left
    have hsub2 : I ⊆ S₂ := Finset.inter_subset_right
    have he1 := Finset.eq_of_subset_of_card_le hsub1 (by omega)
    have he2 := Finset.eq_of_subset_of_card_le hsub2 (by omega)
    exact hne (he1.symm.trans he2)
  have hIsum := inducedEdges_compl_card G I
  have hIc9 : (inducedEdges Gᶜ I).card = 9 := by rw [hIc_eq, ← heq1, h1.2.1]
  have hI5 : I.card = 5 := by
    have hge5 : 5 ≤ I.card := by
      by_contra! hlt
      have hle4 : I.card.choose 2 ≤ Nat.choose 4 2 := Nat.choose_le_choose 2 (by omega)
      have hc4 : Nat.choose 4 2 = 6 := by decide
      omega
    omega
  have hI_edges : (inducedEdges G I).card ≤ 1 := by
    rw [hI5, hIc9] at hIsum
    have hc5 : Nat.choose 5 2 = 10 := by decide
    omega
  -- Unique vertex v ∈ S₁ \ I
  have hsdiff_card : (S₁ \ I).card = 1 := by
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_left, h1.1, hI5]
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hsdiff_card
  have hvS1 : v ∈ S₁ := (Finset.mem_sdiff.mp (by rw [hv]; simp)).1
  have hvI : v ∉ I := (Finset.mem_sdiff.mp (by rw [hv]; simp)).2
  -- Every edge in inducedEdges G S₁ \ inducedEdges G I is of the form s(v, u) with u ∈ I
  have hcross : 5 ≤ (I.filter (fun u => G.Adj v u)).card := by
    have hsub : inducedEdges G S₁ \ inducedEdges G I ⊆
        (I.filter (fun u => G.Adj v u)).image (fun u => s(v, u)) := by
      intro e he
      obtain ⟨he1, he2⟩ := Finset.mem_sdiff.mp he
      obtain ⟨heG, heS1⟩ := (mem_inducedEdges G S₁ e).mp he1
      induction e using Sym2.ind with
      | _ a b =>
        have haS1 : a ∈ S₁ := heS1 a (Sym2.mem_mk_left a b)
        have hbS1 : b ∈ S₁ := heS1 b (Sym2.mem_mk_right a b)
        have hadj : G.Adj a b := SimpleGraph.mem_edgeFinset.mp heG
        have hnotboth : ¬ (a ∈ I ∧ b ∈ I) := by
          rintro ⟨haI, hbI⟩
          apply he2
          refine (mem_inducedEdges G I _).mpr ⟨heG, fun w hw => ?_⟩
          rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
        by_cases haI : a ∈ I
        · have hbnotI : b ∉ I := fun h => hnotboth ⟨haI, h⟩
          have hbv : b = v := Finset.mem_singleton.mp (hv ▸ Finset.mem_sdiff.mpr ⟨hbS1, hbnotI⟩)
          subst b
          exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨haI, hadj.symm⟩, Sym2.eq_swap⟩
        · have hav : a = v := Finset.mem_singleton.mp (hv ▸ Finset.mem_sdiff.mpr ⟨haS1, haI⟩)
          subst a
          have hbI : b ∈ I := by
            by_contra hbnotI
            have hbv : b = v := Finset.mem_singleton.mp (hv ▸ Finset.mem_sdiff.mpr ⟨hbS1, hbnotI⟩)
            exact G.loopless.irrefl v (hbv ▸ hadj)
          exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hbI, hadj⟩, rfl⟩
    have hinc : inducedEdges G I ⊆ inducedEdges G S₁ := by
      intro e he
      obtain ⟨he1, he2⟩ := (mem_inducedEdges G I e).mp he
      exact (mem_inducedEdges G S₁ e).mpr ⟨he1, fun w hw => Finset.inter_subset_left (he2 w hw)⟩
    have hc1 : (inducedEdges G S₁ \ inducedEdges G I).card =
        (inducedEdges G S₁).card - (inducedEdges G I).card := Finset.card_sdiff_of_subset hinc
    have hc2 := (Finset.card_le_card hsub).trans Finset.card_image_le
    omega
  -- Every 2-subset {u, w} of I.filter (G.Adj v) gives a good triple {v, u, w} ∈ goodTriples G S₁
  let Nv := I.filter (fun u => G.Adj v u)
  have hgood_sub : (Nv.powersetCard 2).image (fun P => insert v P) ⊆ goodTriples G S₁ := by
    intro T hT
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hT
    obtain ⟨hPN, hP2⟩ := Finset.mem_powersetCard.mp hP
    obtain ⟨u, w, huw, rfl⟩ := Finset.card_eq_two.mp hP2
    have huN : u ∈ Nv := hPN (Finset.mem_insert_self u {w})
    have hwN : w ∈ Nv := hPN (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
    have huI : u ∈ I := (Finset.mem_filter.mp huN).1
    have hwI : w ∈ I := (Finset.mem_filter.mp hwN).1
    have huv : v ≠ u := fun h => hvI (h ▸ huI)
    have hwv : v ≠ w := fun h => hvI (h ▸ hwI)
    have hvnotP : v ∉ ({u, w} : Finset (Fin 11)) := by simp [huv, hwv]
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact hvS1
      · exact Finset.inter_subset_left huI
      · exact Finset.inter_subset_left hwI
    · rw [Finset.card_insert_of_notMem hvnotP, Finset.card_pair huw]
    · have h2e : ({s(v, u), s(v, w)} : Finset (Sym2 (Fin 11))) ⊆ inducedEdges G (insert v {u, w}) := by
        intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · refine (mem_inducedEdges G _ _).mpr ⟨SimpleGraph.mem_edgeFinset.mpr (Finset.mem_filter.mp huN).2, ?_⟩
          intro z hz; rcases Sym2.mem_iff.mp hz with rfl | rfl <;> simp
        · refine (mem_inducedEdges G _ _).mpr ⟨SimpleGraph.mem_edgeFinset.mpr (Finset.mem_filter.mp hwN).2, ?_⟩
          intro z hz; rcases Sym2.mem_iff.mp hz with rfl | rfl <;> simp
      have hne_e : s(v, u) ≠ s(v, w) := by
        intro h
        rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact huw h2
        · exact hwv h1
      have hc := Finset.card_le_card h2e
      rwa [Finset.card_pair hne_e] at hc
  have hinj : Set.InjOn (fun P : Finset (Fin 11) => insert v P) (Nv.powersetCard 2 : Set _) := by
    intro P₁ hP₁ P₂ hP₂ heq
    have h1' : v ∉ P₁ := fun hv1 => hvI (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp hP₁).1 hv1)).1
    have h2' : v ∉ P₂ := fun hv2 => hvI (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp hP₂).1 hv2)).1
    have := congrArg (fun X => X.erase v) heq
    simpa [Finset.erase_insert h1', Finset.erase_insert h2'] using this
  have hcard := Finset.card_le_card hgood_sub
  rw [Finset.card_image_of_injOn hinj, Finset.card_powersetCard] at hcard
  have hc52 : 10 ≤ Nv.card.choose 2 := by
    have hNv5 : 5 ≤ Nv.card := hcross
    have := Nat.choose_le_choose 2 hNv5
    have h10 : Nat.choose 5 2 = 10 := by decide
    omega
  omega

private lemma card_F_le_41 (G : SimpleGraph (Fin 11)) [DecidableRel G.Adj]
    (hG : 46 ≤ G.edgeFinset.card)
    (F : Finset (Finset (Sym2 (Fin 11))))
    (hfamily : ∀ E ∈ F, 6 ≤ E.card ∧ ∃ S, E = inducedEdges G S)
    (hlin : ∀ E ∈ F, ∀ D ∈ F, E ≠ D → (E ∩ D).card ≤ 1) :
    F.card ≤ 41 := by
  classical
  have hchoose : ∀ E : F, ∃ S : Finset (Fin 11), E.1 = inducedEdges G S :=
    fun E => (hfamily E.1 E.2).2
  choose S hS using hchoose
  have hdisj : ((Finset.univ : Finset F) : Set F).PairwiseDisjoint (fun E => goodTriples G (S E)) := by
    intro E₁ _ E₂ _ hne
    refine Finset.disjoint_left.mpr ?_
    intro T hT1 hT2
    have hT1' := Finset.mem_filter.mp hT1
    have hT2' := Finset.mem_filter.mp hT2
    have hTS1 := (Finset.mem_powersetCard.mp hT1'.1).1
    have hTS2 := (Finset.mem_powersetCard.mp hT2'.1).1
    have hsub : inducedEdges G T ⊆ E₁.1 ∩ E₂.1 := by
      intro e he
      obtain ⟨heG, heT⟩ := (mem_inducedEdges G T e).mp he
      refine Finset.mem_inter.mpr ⟨?_, ?_⟩
      · rw [hS E₁]; exact (mem_inducedEdges G (S E₁) e).mpr ⟨heG, fun v hv => hTS1 (heT v hv)⟩
      · rw [hS E₂]; exact (mem_inducedEdges G (S E₂) e).mpr ⟨heG, fun v hv => hTS2 (heT v hv)⟩
    have hc := Finset.card_le_card hsub
    have hl := hlin E₁.1 E₁.2 E₂.1 E₂.2 (fun h => hne (Subtype.ext h))
    omega
  have htotal : (∑ E : F, (goodTriples G (S E)).card) ≤ 165 := by
    rw [← Finset.card_biUnion hdisj]
    have hsub : Finset.univ.biUnion (fun E : F => goodTriples G (S E)) ⊆
        (Finset.univ : Finset (Fin 11)).powersetCard 3 := by
      intro T hT
      obtain ⟨E, _, hTE⟩ := Finset.mem_biUnion.mp hT
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T,
        (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hTE).1).2⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hc
    have h165 : Nat.choose 11 3 = 165 := by decide
    omega
  let Low := (Finset.univ : Finset F).filter (fun E => (goodTriples G (S E)).card < 4)
  have hLow_le : Low.card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro E₁ hE₁ E₂ hE₂
    by_contra hne
    have hlt1 := (Finset.mem_filter.mp hE₁).2
    have hlt2 := (Finset.mem_filter.mp hE₂).2
    have hr1 := goodTriples_ge_four_or_unique G hG (S E₁) (hS E₁ ▸ (hfamily E₁.1 E₁.2).1)
    have hr2 := goodTriples_ge_four_or_unique G hG (S E₂) (hS E₂ ▸ (hfamily E₂.1 E₂.2).1)
    have hc1 := hr1.resolve_left (by omega)
    have hc2 := hr2.resolve_left (by omega)
    have hSne : S E₁ ≠ S E₂ := fun h => hne (Subtype.ext (by rw [hS E₁, hS E₂, h]))
    have hge4 := at_most_one_low_goodTriples G hG (S E₁) (S E₂) hc1.2 hc2.2 hSne
    omega
  have hlow_ge2 : ∀ E : F, 2 ≤ (goodTriples G (S E)).card := by
    intro E
    rcases goodTriples_ge_four_or_unique G hG (S E) (hS E ▸ (hfamily E.1 E.2).1) with h | h
    · omega
    · exact h.1
  have hsum_lb : 4 * F.card ≤ (∑ E : F, (goodTriples G (S E)).card) + 2 * Low.card := by
    have h1 : ∑ E : F, 4 ≤ ∑ E : F, ((goodTriples G (S E)).card + if E ∈ Low then 2 else 0) := by
      apply Finset.sum_le_sum
      intro E _
      by_cases hL : E ∈ Low
      · simp only [hL, if_true]; have := hlow_ge2 E; omega
      · simp only [hL, if_false, add_zero]
        have : ¬ (goodTriples G (S E)).card < 4 := fun h => hL (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        omega
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul,
      Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, smul_eq_mul] at h1
    omega
  omega

end OMA.P_mo_330734_R1_H1_R1_H2

open OMA.S_mo_330734 OMA.R_mo_330734_R1_H1_R1 OMA.P_mo_330734_R1_H1_R1_H2

theorem OMA.solution : OMA.R_mo_330734_R1_H1_R1.H2 := by
  classical
  intro m hm6 hm8 G _ _ F _ hfamily _ _ hlin _ _
  -- Re-index G.edgeFinset by Fin N
  let U := G.edgeFinset
  let N := U.card
  let eU : U ≃ Fin N := U.equivFin
  have hUle : N ≤ (2 * m - 1).choose 2 := by
    simpa [N, U] using (SimpleGraph.card_edgeFinset_le_card_choose_two (G := G))
  -- Shrink each E ∈ F to an m-subset of Fin N
  have hshrink : ∀ E : F, ∃ A : Finset (Fin N), A.card = m ∧ ∀ i ∈ A, (eU.symm i).1 ∈ E.1 := by
    intro E
    obtain ⟨hEm, S, hES⟩ := hfamily E.1 E.2
    obtain ⟨B, hBE, hBm⟩ := Finset.exists_subset_card_eq hEm
    have hBU : B ⊆ U := hBE.trans (fun e he => ((mem_inducedEdges G S e).mp (hES ▸ he)).1)
    let A : Finset (Fin N) := B.attach.image (fun x => eU ⟨x.1, hBU x.2⟩)
    refine ⟨A, ?_, ?_⟩
    · have hinj : Set.InjOn (fun x : B => eU ⟨x.1, hBU x.2⟩) (B.attach : Set B) := by
        intro x _ y _ h
        exact Subtype.ext (congrArg (Subtype.val : U → _) (eU.injective h))
      rw [Finset.card_image_of_injOn hinj, Finset.card_attach, hBm]
    · intro i hi
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hi
      simpa using hBE x.2
  choose g hg_card hg_mem using hshrink
  let F' : Finset (Finset (Fin N)) := Finset.univ.image g
  have hginj : Function.Injective g := by
    intro E₁ E₂ heq
    by_contra hne
    have hsub : (g E₁).image (fun i => (eU.symm i).1) ⊆ E₁.1 ∩ E₂.1 := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_inter.mpr ⟨hg_mem E₁ i hi, hg_mem E₂ i (heq ▸ hi)⟩
    have hinj_e : Set.InjOn (fun i : Fin N => (eU.symm i).1) (g E₁ : Set (Fin N)) :=
      fun i _ j _ h => eU.symm.injective (Subtype.ext h)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj_e, hg_card E₁] at hc
    have hl := hlin E₁.1 E₁.2 E₂.1 E₂.2 (fun h => hne (Subtype.ext h))
    omega
  have hF'_card : F'.card = F.card := by
    rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_coe]
  have hF'_unif : ∀ A ∈ F', A.card = m := by
    intro A hA
    obtain ⟨E, _, rfl⟩ := Finset.mem_image.mp hA
    exact hg_card E
  have hF'_lin : ∀ A ∈ F', ∀ B ∈ F', A ≠ B → (A ∩ B).card ≤ 1 := by
    intro A hA B hB hne
    obtain ⟨E₁, _, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨E₂, _, rfl⟩ := Finset.mem_image.mp hB
    have hne' : E₁.1 ≠ E₂.1 := fun h => hne (congrArg g (Subtype.ext h))
    have hsub : (g E₁ ∩ g E₂).image (fun i => (eU.symm i).1) ⊆ E₁.1 ∩ E₂.1 := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hi
      exact Finset.mem_inter.mpr ⟨hg_mem E₁ i h1, hg_mem E₂ i h2⟩
    have hinj_e : Set.InjOn (fun i : Fin N => (eU.symm i).1) ((g E₁ ∩ g E₂ : Finset (Fin N)) : Set (Fin N)) :=
      fun i _ j _ h => eU.symm.injective (Subtype.ext h)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj_e] at hc
    exact hc.trans (hlin E₁.1 E₁.2 E₂.1 E₂.2 hne')
  -- Bound ordered intersecting pairs of F'
  have hpairs_lt :
      ((F' ×ˢ F').filter (fun p => p.1 ≠ p.2 ∧ (p.1 ∩ p.2).Nonempty)).card <
        (2 * m - 1) * (2 * m - 2).choose (m - 1) := by
    rw [pairs_card_eq_sum_deg F' hF'_lin]
    have hdeg : ∀ v : Fin N, (F'.filter (fun A => v ∈ A)).card ≤ (N - 1) / (m - 1) := by
      intro v
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (deg_bound (by omega) F' hF'_unif hF'_lin v)
    have hm_cases : m = 6 ∨ m = 7 ∨ m = 8 := by omega
    rcases hm_cases with rfl | rfl | rfl
    · -- m = 6: threshold is 11 * choose 10 5 = 2772
      have hT : (2 * 6 - 1) * (2 * 6 - 2).choose (6 - 1) = 2772 := by decide
      rw [hT]
      by_cases hN45 : N ≤ 45
      · have hd8 : ∀ v : Fin N, (F'.filter (fun A => v ∈ A)).card ≤ 8 := fun v =>
          (hdeg v).trans (by omega)
        have hsum : ∑ v : Fin N, (F'.filter (fun A => v ∈ A)).card *
            ((F'.filter (fun A => v ∈ A)).card - 1) ≤ N * (8 * 7) := by
          calc _ ≤ ∑ _v : Fin N, (8 * 7) := Finset.sum_le_sum (fun v _ =>
                  Nat.mul_le_mul (hd8 v) (by have := hd8 v; omega))
            _ = N * (8 * 7) := by simp
        omega
      · have hN46 : 46 ≤ G.edgeFinset.card := by dsimp [N, U] at hN45; omega
        have hF41 : F'.card ≤ 41 := by
          rw [hF'_card]
          exact card_F_le_41 G hN46 F hfamily hlin
        have hN55 : N ≤ 55 := by
          have hc : (2 * 6 - 1).choose 2 = 55 := by decide
          omega
        have hd10 : ∀ v : Fin N, (F'.filter (fun A => v ∈ A)).card ≤ 10 := fun v =>
          (hdeg v).trans (by omega)
        have hsum : ∑ v : Fin N, (F'.filter (fun A => v ∈ A)).card *
            ((F'.filter (fun A => v ∈ A)).card - 1) ≤
            (∑ v : Fin N, (F'.filter (fun A => v ∈ A)).card) * 9 := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum (fun v _ => Nat.mul_le_mul_left _ (by have := hd10 v; omega))
        rw [sum_deg_eq F' hF'_unif] at hsum
        omega
    · -- m = 7: threshold is 13 * choose 12 6 = 12012
      have hT : (2 * 7 - 1) * (2 * 7 - 2).choose (7 - 1) = 12012 := by decide
      rw [hT]
      have hN78 : N ≤ 78 := by
        have hc : (2 * 7 - 1).choose 2 = 78 := by decide
        omega
      have hd12 : ∀ v : Fin N, (F'.filter (fun A => v ∈ A)).card ≤ 12 := fun v =>
        (hdeg v).trans (by omega)
      have hsum : ∑ v : Fin N, (F'.filter (fun A => v ∈ A)).card *
          ((F'.filter (fun A => v ∈ A)).card - 1) ≤ N * (12 * 11) := by
        calc _ ≤ ∑ _v : Fin N, (12 * 11) := Finset.sum_le_sum (fun v _ =>
                Nat.mul_le_mul (hd12 v) (by have := hd12 v; omega))
          _ = N * (12 * 11) := by simp
      omega
    · -- m = 8: threshold is 15 * choose 14 7 = 51480
      have hT : (2 * 8 - 1) * (2 * 8 - 2).choose (8 - 1) = 51480 := by decide
      rw [hT]
      have hN105 : N ≤ 105 := by
        have hc : (2 * 8 - 1).choose 2 = 105 := by decide
        omega
      have hd14 : ∀ v : Fin N, (F'.filter (fun A => v ∈ A)).card ≤ 14 := fun v =>
        (hdeg v).trans (by omega)
      have hsum : ∑ v : Fin N, (F'.filter (fun A => v ∈ A)).card *
          ((F'.filter (fun A => v ∈ A)).card - 1) ≤ N * (14 * 13) := by
        calc _ ≤ ∑ _v : Fin N, (14 * 13) := Finset.sum_le_sum (fun v _ =>
                Nat.mul_le_mul (hd14 v) (by have := hd14 v; omega))
          _ = N * (14 * 13) := by simp
      omega
  obtain ⟨c', hc'⟩ := pluhar_coloring (by omega) F' hF'_unif hF'_lin hpairs_lt
  refine ⟨fun e => if he : e ∈ U then c' (eU ⟨e, he⟩) else false, ?_⟩
  intro E hE
  obtain ⟨i, hi, j, hj, hne⟩ := hc' (g ⟨E, hE⟩) (Finset.mem_image_of_mem g (Finset.mem_univ _))
  let x := (eU.symm i).1
  let y := (eU.symm j).1
  have hxE : x ∈ E := hg_mem ⟨E, hE⟩ i hi
  have hyE : y ∈ E := hg_mem ⟨E, hE⟩ j hj
  have hxU : x ∈ U := (eU.symm i).2
  have hyU : y ∈ U := (eU.symm j).2
  refine ⟨x, hxE, y, hyE, ?_⟩
  simpa [x, y, hxU, hyU] using hne
