import OMAReductions.R_arxiv_2309_16252_R3_H2_R1_H3_R1_H3_R1

-- Step arxiv-2309.16252.R3.H2.R1.H3.R1.H3.R1.H1: hypothesis H1 of reduction arxiv-2309.16252.R3.H2.R1.H3.R1.H3.R1
-- Credit: @bigfish170

open scoped commutatorElement
open scoped IsMulCommutative

section Proof

private lemma mul_comm_of_isMulCommutative {G : Type} [Group G] {M : Subgroup G}
    (hM : IsMulCommutative M) {a b : G} (ha : a ∈ M) (hb : b ∈ M) : a * b = b * a :=
  congrArg Subtype.val (isMulCommutative_iff.mp hM ⟨a, ha⟩ ⟨b, hb⟩)

private lemma comm_eq_one_of_isMulCommutative {G : Type} [Group G] {M : Subgroup G}
    (hM : IsMulCommutative M) {a b : G} (ha : a ∈ M) (hb : b ∈ M) : ⁅a, b⁆ = 1 :=
  commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm_of_isMulCommutative hM ha hb)

private lemma commutator_eq_bot_of_isMulCommutative {G : Type} [Group G] {M : Subgroup G}
    (hM : IsMulCommutative M) : ⁅M, M⁆ = ⊥ :=
  Subgroup.commutator_eq_bot_iff_le_centralizer.mpr
    (Subgroup.le_centralizer_iff_isMulCommutative.mpr hM)

private lemma isMulCommutative_of_commutator_eq_bot {G : Type} [Group G] {M : Subgroup G}
    (h : ⁅M, M⁆ = ⊥) : IsMulCommutative M :=
  Subgroup.le_centralizer_iff_isMulCommutative.mp
    (Subgroup.commutator_eq_bot_iff_le_centralizer.mp h)

private lemma comm_mul_left {G : Type} [Group G] (a b c : G) :
    ⁅a * b, c⁆ = (a * ⁅b, c⁆ * a⁻¹) * ⁅a, c⁆ := by
  simp only [commutatorElement_def]
  group

private lemma comm_inv_left {G : Type} [Group G] (a c : G) :
    ⁅a⁻¹, c⁆ = ⁅a, a⁻¹ * c * a⁆⁻¹ := by
  simp only [commutatorElement_def]
  group

private lemma comm_mul_left_cancel_right {G : Type} [Group G] {M : Subgroup G}
    (hM : IsMulCommutative M) (d : G) {m₁ m₂ : G} (hm₁ : m₁ ∈ M) (hm₂ : m₂ ∈ M) :
    ⁅d * m₁, m₂⁆ = ⁅d, m₂⁆ := by
  rw [comm_mul_left, comm_eq_one_of_isMulCommutative hM hm₁ hm₂]
  group

private lemma hall_witt_abelian_normal {G : Type} [Group G] {M : Subgroup G}
    (hN : M.Normal) (hM : IsMulCommutative M) (a b : G) {m : G} (hm : m ∈ M) :
    let x := (b * a)⁻¹ * m * (b * a)
    ⁅a, ⁅b, x⁆⁆ * ⁅b, ⁅a, x⁆⁆⁻¹ = ⁅⁅a, b⁆, m⁆ := by
  intro x
  have hx : x ∈ M := by
    have := hN.conj_mem m hm (b * a)⁻¹
    simpa only [x, inv_inv] using this
  have hax : a * x * a⁻¹ ∈ M := hN.conj_mem x hx a
  have hbx : b * x * b⁻¹ ∈ M := hN.conj_mem x hx b
  have habx : a * b * x * b⁻¹ * a⁻¹ ∈ M := by
    have := hN.conj_mem (b * x * b⁻¹) hbx a
    simpa only [mul_assoc] using this
  have hbax : b * a * x * a⁻¹ * b⁻¹ ∈ M := by
    have := hN.conj_mem (a * x * a⁻¹) hax b
    simpa only [mul_assoc] using this
  have hL1 : ⁅a, ⁅b, x⁆⁆ = (a * b * x * b⁻¹ * a⁻¹) * (a * x * a⁻¹)⁻¹ * x * (b * x * b⁻¹)⁻¹ := by
    simp only [commutatorElement_def]
    group
  have hL2 : ⁅b, ⁅a, x⁆⁆ = (b * a * x * a⁻¹ * b⁻¹) * (b * x * b⁻¹)⁻¹ * x * (a * x * a⁻¹)⁻¹ := by
    simp only [commutatorElement_def]
    group
  have hR : ⁅⁅a, b⁆, m⁆ = (a * b * x * b⁻¹ * a⁻¹) * (b * a * x * a⁻¹ * b⁻¹)⁻¹ := by
    simp only [commutatorElement_def, x]
    group
  rw [hL1, hL2, hR]
  have ha1 : (a * x * a⁻¹)⁻¹ ∈ M := M.inv_mem hax
  have hb1 : (b * x * b⁻¹)⁻¹ ∈ M := M.inv_mem hbx
  have hba1 : (b * a * x * a⁻¹ * b⁻¹)⁻¹ ∈ M := M.inv_mem hbax
  have hx1 : x⁻¹ ∈ M := M.inv_mem hx
  have c1 : (a * x * a⁻¹)⁻¹ * x = x * (a * x * a⁻¹)⁻¹ := mul_comm_of_isMulCommutative hM ha1 hx
  have c2 : (b * x * b⁻¹)⁻¹ * (a * x * a⁻¹) = (a * x * a⁻¹) * (b * x * b⁻¹)⁻¹ :=
    mul_comm_of_isMulCommutative hM hb1 hax
  have c3 : (b * x * b⁻¹)⁻¹ * (b * a * x * a⁻¹ * b⁻¹)⁻¹ =
      (b * a * x * a⁻¹ * b⁻¹)⁻¹ * (b * x * b⁻¹)⁻¹ :=
    mul_comm_of_isMulCommutative hM hb1 hba1
  have c4 : x * (b * a * x * a⁻¹ * b⁻¹)⁻¹ = (b * a * x * a⁻¹ * b⁻¹)⁻¹ * x :=
    mul_comm_of_isMulCommutative hM hx hba1
  have c5 : (a * x * a⁻¹)⁻¹ * (b * a * x * a⁻¹ * b⁻¹)⁻¹ =
      (b * a * x * a⁻¹ * b⁻¹)⁻¹ * (a * x * a⁻¹)⁻¹ :=
    mul_comm_of_isMulCommutative hM ha1 hba1
  have c6 : (b * x * b⁻¹)⁻¹ * x⁻¹ = x⁻¹ * (b * x * b⁻¹)⁻¹ :=
    mul_comm_of_isMulCommutative hM hb1 hx1
  calc
    (a * b * x * b⁻¹ * a⁻¹) * (a * x * a⁻¹)⁻¹ * x * (b * x * b⁻¹)⁻¹ *
      ((b * a * x * a⁻¹ * b⁻¹) * (b * x * b⁻¹)⁻¹ * x * (a * x * a⁻¹)⁻¹)⁻¹
      = (a * b * x * b⁻¹ * a⁻¹) * ((a * x * a⁻¹)⁻¹ * (x * ((b * x * b⁻¹)⁻¹ *
          ((a * x * a⁻¹) * (x⁻¹ * ((b * x * b⁻¹) * (b * a * x * a⁻¹ * b⁻¹)⁻¹)))))) := by
        group
    _ = (a * b * x * b⁻¹ * a⁻¹) * ((a * x * a⁻¹)⁻¹ * (x * ((b * x * b⁻¹)⁻¹ *
          ((a * x * a⁻¹) * (x⁻¹ * ((b * a * x * a⁻¹ * b⁻¹)⁻¹ * (b * x * b⁻¹))))))) := by
        rw [mul_comm_of_isMulCommutative hM hbx hba1]
    _ = (a * b * x * b⁻¹ * a⁻¹) * (b * a * x * a⁻¹ * b⁻¹)⁻¹ := by
        let A := a * x * a⁻¹
        let B := b * x * b⁻¹
        let C := b * a * x * a⁻¹ * b⁻¹
        change (a * b * x * b⁻¹ * a⁻¹) * (A⁻¹ * (x * (B⁻¹ * (A * (x⁻¹ * (C⁻¹ * B)))))) =
          (a * b * x * b⁻¹ * a⁻¹) * C⁻¹
        have hA : A ∈ M := hax
        have hB : B ∈ M := hbx
        have hC : C ∈ M := hbax
        have hAi : A⁻¹ ∈ M := ha1
        have hBi : B⁻¹ ∈ M := hb1
        have hCi : C⁻¹ ∈ M := hba1
        have hprod_eq : A⁻¹ * (x * (B⁻¹ * (A * (x⁻¹ * (C⁻¹ * B))))) = C⁻¹ := by
          letI : IsMulCommutative M := hM
          let aM : M := ⟨A⁻¹, hAi⟩
          let xM : M := ⟨x, hx⟩
          let bM : M := ⟨B⁻¹, hBi⟩
          let AM : M := ⟨A, hA⟩
          let xinvM : M := ⟨x⁻¹, hx1⟩
          let cM : M := ⟨C⁻¹, hCi⟩
          let BM : M := ⟨B, hB⟩
          have hmul : aM * (xM * (bM * (AM * (xinvM * (cM * BM))))) = cM := by
            have hA' : aM * AM = 1 := Subtype.ext (inv_mul_cancel A)
            have hx' : xM * xinvM = 1 := Subtype.ext (mul_inv_cancel x)
            have hB' : bM * BM = 1 := Subtype.ext (inv_mul_cancel B)
            calc aM * (xM * (bM * (AM * (xinvM * (cM * BM)))))
                = (aM * AM) * (xM * xinvM) * (bM * BM) * cM := by ac_rfl
              _ = cM := by rw [hA', hx', hB']; simp
          have hval := congrArg Subtype.val hmul
          simpa [aM, xM, bM, AM, xinvM, cM, BM] using hval
        rw [hprod_eq]

private lemma comm_mul_inv_mem_normal {G : Type} [Group G] {M : Subgroup G}
    (hN : M.Normal) {u v a b : G} (hu : u * a⁻¹ ∈ M) (hv : v * b⁻¹ ∈ M) :
    ⁅u, v⁆ * ⁅a, b⁆⁻¹ ∈ M := by
  let q := QuotientGroup.mk' M
  have hqu : q u = q a := by
    change QuotientGroup.mk u = QuotientGroup.mk a
    rw [QuotientGroup.eq]
    have h := hN.conj_mem (u * a⁻¹)⁻¹ (M.inv_mem hu) u⁻¹
    simpa [mul_assoc] using h
  have hqv : q v = q b := by
    change QuotientGroup.mk v = QuotientGroup.mk b
    rw [QuotientGroup.eq]
    have h := hN.conj_mem (v * b⁻¹)⁻¹ (M.inv_mem hv) v⁻¹
    simpa [mul_assoc] using h
  have hq : q (⁅u, v⁆ * ⁅a, b⁆⁻¹) = 1 := by
    rw [map_mul, map_inv, map_commutatorElement, map_commutatorElement, hqu, hqv, mul_inv_cancel]
  simpa [q, QuotientGroup.mk'_apply] using (QuotientGroup.eq_one_iff _).mp hq

private lemma map_normalClosure_eq_of_surjective {G G' : Type} [Group G] [Group G']
    (f : G →* G') (hf : Function.Surjective f) (s : Set G) :
    (Subgroup.normalClosure s).map f = Subgroup.normalClosure (f '' s) := by
  apply le_antisymm
  · rw [Subgroup.map_le_iff_le_comap]
    apply Subgroup.normalClosure_le_normal
    intro x hx
    exact Subgroup.subset_normalClosure ⟨x, hx, rfl⟩
  · have hN : ((Subgroup.normalClosure s).map f).Normal :=
      Subgroup.Normal.map (Subgroup.normalClosure_normal) f hf
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, Subgroup.subset_normalClosure hx, rfl⟩

private lemma normalClosure_eq_closure_of_le_center {G : Type} [Group G] {s : Set G}
    (h : Subgroup.normalClosure s ≤ Subgroup.center G) :
    Subgroup.normalClosure s = Subgroup.closure s := by
  apply le_antisymm
  · have hN : (Subgroup.closure s).Normal := by
      constructor
      intro n hn g
      have hc : n ∈ Subgroup.center G :=
        h ((Subgroup.closure_le _).mpr Subgroup.subset_normalClosure hn)
      have he : g * n * g⁻¹ = n := by
        rw [(Subgroup.mem_center_iff.mp hc) g, mul_inv_cancel_right]
      rwa [he]
    exact Subgroup.normalClosure_le_normal Subgroup.subset_closure
  · exact (Subgroup.closure_le _).mpr Subgroup.subset_normalClosure

private lemma commutator_le_ker_of_comm {G A : Type} [Group G] [CommGroup A] (f : G →* A) :
    commutator G ≤ f.ker := by
  rw [commutator, Subgroup.commutator_le]
  intro a _ b _
  change f ⁅a, b⁆ = 1
  rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]

private lemma mem_closure_range_of_le_center {G α : Type} [Group G] [Fintype α]
    (g : α → G) (hg : ∀ a : α, g a ∈ Subgroup.center G) {z : G}
    (hz : z ∈ Subgroup.closure (Set.range g)) :
    ∃ e : α → ℤ,
      z = ((∏ a : α, (⟨g a, hg a⟩ : Subgroup.center G) ^ (e a)) : Subgroup.center G).val := by
  classical
  let gC : α → Subgroup.center G := fun a => ⟨g a, hg a⟩
  suffices h : ∀ x ∈ Subgroup.closure (Set.range g),
      ∃ e : α → ℤ, x = ((∏ a : α, (gC a) ^ (e a)) : Subgroup.center G).val by
    obtain ⟨e, he⟩ := h z hz
    exact ⟨e, by simpa only [gC] using he⟩
  intro x hx
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨a, rfl⟩
    let e₀ : α → ℤ := fun b => if b = a then 1 else 0
    refine ⟨e₀, ?_⟩
    have hprod : (∏ b : α, (gC b) ^ (e₀ b)) = gC a := by
      rw [Finset.prod_eq_single a]
      · simp [e₀]
      · intro b _ hb
        simp [e₀, hb]
      · intro ha
        exact False.elim (ha (Finset.mem_univ a))
    exact (congrArg Subtype.val hprod).symm
  · refine ⟨0, ?_⟩
    simp
  · rintro u v _ _ ⟨eu, hu⟩ ⟨ev, hv⟩
    refine ⟨eu + ev, ?_⟩
    rw [hu, hv]
    change (((∏ a : α, (gC a) ^ (eu a)) *
        (∏ a : α, (gC a) ^ (ev a)) : Subgroup.center G).val) =
      ((∏ a : α, (gC a) ^ ((eu + ev) a) : Subgroup.center G).val)
    congr 1
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun a _ => (zpow_add (gC a) (eu a) (ev a)).symm
  · rintro u _ ⟨eu, hu⟩
    refine ⟨-eu, ?_⟩
    rw [hu]
    change (((∏ a : α, (gC a) ^ (eu a))⁻¹ : Subgroup.center G).val) =
      ((∏ a : α, (gC a) ^ ((-eu) a) : Subgroup.center G).val)
    congr 1
    rw [← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun a _ => (zpow_neg (gC a) (eu a)).symm

end Proof

theorem OMA.solution : OMA.R_arxiv_2309_16252_R3_H2_R1_H3_R1_H3_R1.H1 := by
  intro G _ _ hG d
  classical
  obtain ⟨sSet, hs_cl, hs_fin⟩ := Group.fg_iff.mp (inferInstance : Group.FG G)
  let s : Finset G := hs_fin.toFinset
  have hs : Subgroup.closure (s : Set G) = ⊤ := by simpa [s] using hs_cl
  let k : ℕ := s.card
  let x : Fin k → G := fun i => (s.equivFin.symm i).1
  have hrange_x : Subgroup.closure (Set.range x) = ⊤ := by
    apply top_unique
    rw [← hs]
    apply Subgroup.closure_mono
    intro g hg
    exact ⟨s.equivFin ⟨g, hg⟩, by simp [x]⟩
  let φ₀ : FreeGroup (Fin k) →* G := FreeGroup.lift x
  have hφ₀_surj : Function.Surjective φ₀ := by
    rw [← MonoidHom.range_eq_top]
    apply top_unique
    rw [← hrange_x]
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨FreeGroup.of i, by simp [φ₀]⟩
  have hmap_comm : (commutator (FreeGroup (Fin k))).map φ₀ = ⊤ := by
    rw [commutator, Subgroup.map_commutator, Subgroup.map_top_of_surjective φ₀ hφ₀_surj]
    exact hG
  have hc_ex : ∀ i : Fin k, ∃ c : FreeGroup (Fin k),
      c ∈ commutator (FreeGroup (Fin k)) ∧ φ₀ c = x i := fun i => by
    have : x i ∈ (commutator (FreeGroup (Fin k))).map φ₀ := by rw [hmap_comm]; trivial
    exact this
  choose c hc_comm hc_eq using hc_ex
  let F : Type := FreeGroup (Fin k ⊕ Fin d)
  let inlF : FreeGroup (Fin k) →* F := FreeGroup.map Sum.inl
  let w : Fin k → F := fun i => (FreeGroup.of (Sum.inl i))⁻¹ * inlF (c i)
  let a : Fin d → F := fun t => FreeGroup.of (Sum.inr t)
  let S : Set F := Set.range w ∪ Set.range a
  let R : Subgroup F := Subgroup.normalClosure S
  haveI : R.Normal := Subgroup.normalClosure_normal
  let RR : Subgroup F := ⁅R, R⁆
  haveI : RR.Normal := Subgroup.commutator_normal R R
  let E : Type := F ⧸ RR
  let mkE : F →* E := QuotientGroup.mk' RR
  have hmkE_surj : Function.Surjective mkE := QuotientGroup.mk'_surjective RR
  let M : Subgroup E := R.map mkE
  haveI hM_normal : M.Normal := Subgroup.Normal.map inferInstance mkE hmkE_surj
  have hM_comm : IsMulCommutative M := by
    apply isMulCommutative_of_commutator_eq_bot
    change ⁅R.map mkE, R.map mkE⁆ = ⊥
    rw [← Subgroup.map_commutator]
    exact (Subgroup.map_eq_bot_iff _).mpr (by
      rw [QuotientGroup.ker_mk'])
  let δ : Fin k → E := fun i => mkE (inlF (c i))
  have hδ_comm : ∀ i : Fin k, δ i ∈ commutator E := fun i => by
    have h1 : inlF (c i) ∈ commutator F := by
      have : (commutator (FreeGroup (Fin k))).map inlF ≤ commutator F := by
        change Subgroup.map inlF ⁅(⊤ : Subgroup (FreeGroup (Fin k))), ⊤⁆ ≤ ⁅⊤, ⊤⁆
        rw [Subgroup.map_commutator]
        exact Subgroup.commutator_mono le_top le_top
      exact this ⟨c i, hc_comm i, rfl⟩
    have h2 : (commutator F).map mkE ≤ commutator E := by
      change Subgroup.map mkE ⁅(⊤ : Subgroup F), ⊤⁆ ≤ ⁅⊤, ⊤⁆
      rw [Subgroup.map_commutator]
      exact Subgroup.commutator_mono le_top le_top
    exact h2 ⟨inlF (c i), h1, rfl⟩
  have hgen_inl : ∀ i : Fin k, mkE (FreeGroup.of (Sum.inl i)) = δ i * (mkE (w i))⁻¹ := fun i => by
    have hw : mkE (w i) = (mkE (FreeGroup.of (Sum.inl i)))⁻¹ * δ i := by
      change mkE ((FreeGroup.of (Sum.inl i))⁻¹ * inlF (c i)) =
        (mkE (FreeGroup.of (Sum.inl i)))⁻¹ * mkE (inlF (c i))
      rw [map_mul, map_inv]
    rw [hw]
    group
  have hw_mem_M : ∀ i : Fin k, mkE (w i) ∈ M := fun i =>
    ⟨w i, Subgroup.subset_normalClosure (Or.inl ⟨i, rfl⟩), rfl⟩
  have ha_mem_M : ∀ t : Fin d, mkE (a t) ∈ M := fun t =>
    ⟨a t, Subgroup.subset_normalClosure (Or.inr ⟨t, rfl⟩), rfl⟩
  have hsup_top : ∀ U' : Subgroup E, (∀ i : Fin k, δ i ∈ U') → U' ⊔ M = ⊤ := fun U' hU' => by
    have hmk_le : ∀ z : F, mkE z ∈ U' ⊔ M := by
      intro z
      refine FreeGroup.induction_on z (by simp) ?_ ?_ ?_
      · intro s'
        cases s' with
        | inl i =>
          rw [hgen_inl i]
          exact (U' ⊔ M).mul_mem
            (Subgroup.mem_sup_left (hU' i)) (Subgroup.mem_sup_right (M.inv_mem (hw_mem_M i)))
        | inr t =>
          exact Subgroup.mem_sup_right (ha_mem_M t)
      · intro s' _
        rw [map_inv]
        cases s' with
        | inl i =>
          apply (U' ⊔ M).inv_mem
          rw [hgen_inl i]
          exact (U' ⊔ M).mul_mem
            (Subgroup.mem_sup_left (hU' i)) (Subgroup.mem_sup_right (M.inv_mem (hw_mem_M i)))
        | inr t =>
          exact (U' ⊔ M).inv_mem (Subgroup.mem_sup_right (ha_mem_M t))
      · intro x' y' hx' hy'
        rw [map_mul]
        exact (U' ⊔ M).mul_mem hx' hy'
    apply top_unique
    intro e _
    obtain ⟨z, rfl⟩ := hmkE_surj e
    exact hmk_le z
  have hEM_sup : commutator E ⊔ M = ⊤ := hsup_top (commutator E) hδ_comm
  -- Key Lemma 1: M ⊓ commutator E = ⁅⊤, M⁆
  have hM_inter : M ⊓ commutator E = ⁅(⊤ : Subgroup E), M⁆ := by
    apply le_antisymm
    · let C : Subgroup E := ⁅(⊤ : Subgroup E), M⁆
      haveI : C.Normal := Subgroup.commutator_normal ⊤ M
      let q : E →* E ⧸ C := QuotientGroup.mk' C
      have hq_surj : Function.Surjective q := QuotientGroup.mk'_surjective C
      have hMq_center : M.map q ≤ Subgroup.center (E ⧸ C) := by
        rintro _ ⟨m, hm, rfl⟩
        rw [Subgroup.mem_center_iff]
        intro y
        obtain ⟨e, rfl⟩ := hq_surj y
        have hcomm : ⁅e, m⁆ ∈ C := Subgroup.commutator_mem_commutator (Subgroup.mem_top e) hm
        have hq1 : q ⁅e, m⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr hcomm
        rw [map_commutatorElement] at hq1
        exact commutatorElement_eq_one_iff_mul_comm.mp hq1
      let gfn : Fin k ⊕ Fin d → E ⧸ C :=
        Sum.elim (fun i => q (mkE (w i))) (fun t => q (mkE (a t)))
      have hMq_eq : M.map q = Subgroup.closure (Set.range gfn) := by
        have hS_img : q '' (mkE '' S) = Set.range gfn := by
          ext y
          simp only [Set.mem_image, S, Set.mem_union, Set.mem_range, gfn]
          constructor
          · rintro ⟨_, ⟨_, (⟨i, rfl⟩ | ⟨t, rfl⟩), rfl⟩, rfl⟩
            · exact ⟨Sum.inl i, rfl⟩
            · exact ⟨Sum.inr t, rfl⟩
          · rintro ⟨s', rfl⟩
            cases s' with
            | inl i => exact ⟨mkE (w i), ⟨w i, Or.inl ⟨i, rfl⟩, rfl⟩, rfl⟩
            | inr t => exact ⟨mkE (a t), ⟨a t, Or.inr ⟨t, rfl⟩, rfl⟩, rfl⟩
        have h1 : M.map q = Subgroup.normalClosure (q '' (mkE '' S)) := by
          change (R.map mkE).map q = _
          rw [map_normalClosure_eq_of_surjective mkE hmkE_surj S,
            map_normalClosure_eq_of_surjective q hq_surj (mkE '' S)]
        rw [h1, hS_img]
        exact normalClosure_eq_closure_of_le_center (by rw [← hS_img, ← h1]; exact hMq_center)
      let A : Type := Multiplicative (Fin k ⊕ Fin d → ℤ)
      let π_ab : F →* A := FreeGroup.lift fun s' => Multiplicative.ofAdd (Pi.single s' (1 : ℤ))
      have hRR_ker_ab : RR ≤ π_ab.ker :=
        (Subgroup.commutator_mono le_top le_top).trans (commutator_le_ker_of_comm π_ab)
      let ab : E →* A := QuotientGroup.lift RR π_ab hRR_ker_ab
      have hC_ker_ab : C ≤ ab.ker :=
        (Subgroup.commutator_mono le_top le_top).trans (commutator_le_ker_of_comm ab)
      let ab' : E ⧸ C →* A := QuotientGroup.lift C ab hC_ker_ab
      have hgfn_center : ∀ s' : Fin k ⊕ Fin d, gfn s' ∈ Subgroup.center (E ⧸ C) := fun s' => by
        apply hMq_center
        rw [hMq_eq]
        exact Subgroup.subset_closure ⟨s', rfl⟩
      have hab_gfn : ∀ s' : Fin k ⊕ Fin d,
          ab' (gfn s') = Multiplicative.ofAdd (Sum.elim
            (fun i => -(Pi.single (Sum.inl i) (1 : ℤ) : Fin k ⊕ Fin d → ℤ))
            (fun t => (Pi.single (Sum.inr t) (1 : ℤ) : Fin k ⊕ Fin d → ℤ)) s') := fun s' => by
        cases s' with
        | inl i =>
          have h1 : ab' (gfn (Sum.inl i)) = π_ab (w i) := rfl
          have hc_one : π_ab (inlF (c i)) = 1 :=
            commutator_le_ker_of_comm (π_ab.comp inlF) (hc_comm i)
          rw [h1]
          change π_ab ((FreeGroup.of (Sum.inl i))⁻¹ * inlF (c i)) = _
          rw [map_mul, map_inv, hc_one, mul_one]
          have hlift : π_ab (FreeGroup.of (Sum.inl i)) =
              Multiplicative.ofAdd (Pi.single (Sum.inl i) (1 : ℤ)) :=
            FreeGroup.lift_apply_of (f := fun s' => Multiplicative.ofAdd (Pi.single s' (1 : ℤ)))
          rw [hlift, ← ofAdd_neg]
          rfl
        | inr t =>
          have h1 : ab' (gfn (Sum.inr t)) = π_ab (a t) := rfl
          rw [h1]
          have hlift : π_ab (FreeGroup.of (Sum.inr t)) =
              Multiplicative.ofAdd (Pi.single (Sum.inr t) (1 : ℤ)) :=
            FreeGroup.lift_apply_of (f := fun s' => Multiplicative.ofAdd (Pi.single s' (1 : ℤ)))
          exact hlift
      intro m ⟨hmM, hmComm⟩
      have hqm : q m ∈ Subgroup.closure (Set.range gfn) := hMq_eq ▸ ⟨m, hmM, rfl⟩
      obtain ⟨e, he⟩ := mem_closure_range_of_le_center gfn hgfn_center hqm
      have hab_one : ab' (q m) = 1 := commutator_le_ker_of_comm ab hmComm
      rw [he] at hab_one
      have hab_prod : ∏ s' : Fin k ⊕ Fin d, ab' (gfn s') ^ e s' = 1 := by
        have := map_prod (ab'.comp (Subgroup.center (E ⧸ C)).subtype)
          (fun s' : Fin k ⊕ Fin d => (⟨gfn s', hgfn_center s'⟩ : Subgroup.center (E ⧸ C)) ^ e s')
          Finset.univ
        simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, map_zpow] at this
        exact this.symm.trans hab_one
      have hab_one' := hab_prod
      have he_zero : ∀ s' : Fin k ⊕ Fin d, e s' = 0 := by
        have hsum : (∑ s' : Fin k ⊕ Fin d, e s' •
            Sum.elim (fun i => -(Pi.single (Sum.inl i) (1 : ℤ) : Fin k ⊕ Fin d → ℤ))
              (fun t => (Pi.single (Sum.inr t) (1 : ℤ) : Fin k ⊕ Fin d → ℤ)) s') = 0 := by
          have h0 := congrArg Multiplicative.toAdd hab_one'
          have htoAdd_prod : Multiplicative.toAdd
              (∏ s' : Fin k ⊕ Fin d,
                Multiplicative.ofAdd
                  (Sum.elim (fun i => -(Pi.single (Sum.inl i) (1 : ℤ) : Fin k ⊕ Fin d → ℤ))
                    (fun t => (Pi.single (Sum.inr t) (1 : ℤ) : Fin k ⊕ Fin d → ℤ)) s') ^ e s') =
              ∑ s' : Fin k ⊕ Fin d, e s' •
                Sum.elim (fun i => -(Pi.single (Sum.inl i) (1 : ℤ) : Fin k ⊕ Fin d → ℤ))
                  (fun t => (Pi.single (Sum.inr t) (1 : ℤ) : Fin k ⊕ Fin d → ℤ)) s' := by
            have htoAdd_gen : ∀ (S' : Finset (Fin k ⊕ Fin d)) (g : Fin k ⊕ Fin d → (Fin k ⊕ Fin d → ℤ)),
                Multiplicative.toAdd (∏ s' ∈ S', Multiplicative.ofAdd (g s') ^ e s') =
                ∑ s' ∈ S', e s' • g s' := fun S' g => by
              induction S' using Finset.induction_on with
              | empty => simp
              | insert x S' hx ih =>
                rw [Finset.prod_insert hx, Finset.sum_insert hx, toAdd_mul, toAdd_zpow, toAdd_ofAdd, ih]
            exact htoAdd_gen Finset.univ _
          simp only [hab_gfn] at h0
          exact htoAdd_prod.symm.trans h0
        intro s'
        have hs' := congrFun hsum s'
        rw [Finset.sum_apply, Finset.sum_eq_single s'] at hs'
        · cases s' with
          | inl i => simpa [zsmul_eq_mul] using hs'
          | inr t => simpa [zsmul_eq_mul] using hs'
        · intro b _ hb
          cases b with
          | inl i =>
            simp only [Sum.elim_inl, Pi.smul_apply, Pi.neg_apply, Pi.single_eq_of_ne hb.symm,
              neg_zero, smul_zero]
          | inr t =>
            simp only [Sum.elim_inr, Pi.smul_apply, Pi.single_eq_of_ne hb.symm, smul_zero]
        · intro hns
          exact False.elim (hns (Finset.mem_univ s'))
      have hqm_one : q m = 1 := by
        rw [he]
        simp [he_zero]
      exact (QuotientGroup.eq_one_iff m).mp hqm_one
    · exact le_inf (Subgroup.commutator_le_right ⊤ M) (Subgroup.commutator_mono le_top le_top)
  -- Key Lemma 3: commutator Δ = ⊤
  let Δ : Type := ↥(commutator E)
  have hDD_eq : commutator E ≤ ⁅commutator E, commutator E⁆ := by
    let D := commutator E
    haveI : D.Normal := Subgroup.commutator_normal ⊤ ⊤
    haveI : ⁅D, D⁆.Normal := Subgroup.commutator_normal D D
    have hsplit : ∀ e : E, ∃ d m, d ∈ D ∧ m ∈ M ∧ e = d * m := fun e => by
      have : e ∈ D ⊔ M := hEM_sup.symm ▸ Subgroup.mem_top e
      obtain ⟨d, hd, m, hm, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp this
      exact ⟨d, m, hd, hm, rfl⟩
    have hTM : ⁅(⊤ : Subgroup E), M⁆ ≤ ⁅D, D⁆ := by
      have hDM : ∀ d ∈ D, ∀ m ∈ M, ⁅d, m⁆ ∈ ⁅D, D⁆ := fun d hd => by
        refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hd
        · rintro _ ⟨u, _, v, _, rfl⟩ m hm
          obtain ⟨a', m₁, ha', hm₁, rfl⟩ := hsplit u
          obtain ⟨b', m₂, hb', hm₂, rfl⟩ := hsplit v
          have hdiff : ⁅a' * m₁, b' * m₂⁆ * ⁅a', b'⁆⁻¹ ∈ M :=
            comm_mul_inv_mem_normal hM_normal
              (by simpa [mul_assoc] using hM_normal.conj_mem m₁ hm₁ a')
              (by simpa [mul_assoc] using hM_normal.conj_mem m₂ hm₂ b')
          have heq : ⁅⁅a' * m₁, b' * m₂⁆, m⁆ = ⁅⁅a', b'⁆, m⁆ := by
            conv_lhs => rw [show ⁅a' * m₁, b' * m₂⁆ = ⁅a', b'⁆ * (⁅a', b'⁆⁻¹ * ⁅a' * m₁, b' * m₂⁆) from by group]
            have hdiff' : ⁅a', b'⁆⁻¹ * ⁅a' * m₁, b' * m₂⁆ ∈ M := by
              have h := hM_normal.conj_mem (⁅a' * m₁, b' * m₂⁆ * ⁅a', b'⁆⁻¹) hdiff ⁅a', b'⁆⁻¹
              have heq_conj : ⁅a', b'⁆⁻¹ * (⁅a' * m₁, b' * m₂⁆ * ⁅a', b'⁆⁻¹) * ⁅a', b'⁆⁻¹⁻¹ =
                  ⁅a', b'⁆⁻¹ * ⁅a' * m₁, b' * m₂⁆ := by group
              rwa [heq_conj] at h
            rw [comm_mul_left_cancel_right hM_comm ⁅a', b'⁆ hdiff' hm]
          rw [heq, ← hall_witt_abelian_normal hM_normal hM_comm a' b' hm]
          let x₀ := (b' * a')⁻¹ * m * (b' * a')
          have hx₀ : x₀ ∈ M := by
            have h := hM_normal.conj_mem m hm (b' * a')⁻¹
            rwa [inv_inv] at h
          have hbx : ⁅b', x₀⁆ ∈ D := Subgroup.commutator_mem_commutator (Subgroup.mem_top b') (Subgroup.mem_top x₀)
          have hax : ⁅a', x₀⁆ ∈ D := Subgroup.commutator_mem_commutator (Subgroup.mem_top a') (Subgroup.mem_top x₀)
          exact ⁅D, D⁆.mul_mem
            (Subgroup.commutator_mem_commutator ha' hbx)
            (⁅D, D⁆.inv_mem (Subgroup.commutator_mem_commutator hb' hax))
        · intro m _
          simp
        · intro d₁ d₂ _ _ ih₁ ih₂ m hm
          rw [comm_mul_left]
          exact ⁅D, D⁆.mul_mem
            ((inferInstance : ⁅D, D⁆.Normal).conj_mem _ (ih₂ m hm) d₁)
            (ih₁ m hm)
        · intro d' _ ih m hm
          rw [comm_inv_left]
          have hm' : d'⁻¹ * m * d' ∈ M := by
            have h := hM_normal.conj_mem m hm d'⁻¹
            rwa [inv_inv] at h
          exact ⁅D, D⁆.inv_mem (ih _ hm')
      rw [Subgroup.commutator_le]
      intro e _ m hm
      obtain ⟨d, m', hd, hm', rfl⟩ := hsplit e
      rw [comm_mul_left_cancel_right hM_comm d hm' hm]
      exact hDM d hd m hm
    change ⁅(⊤ : Subgroup E), ⊤⁆ ≤ ⁅D, D⁆
    rw [Subgroup.commutator_le]
    intro u _ v _
    obtain ⟨a', m₁, ha', hm₁, rfl⟩ := hsplit u
    obtain ⟨b', m₂, hb', hm₂, rfl⟩ := hsplit v
    have hdiffM : ⁅a' * m₁, b' * m₂⁆ * ⁅a', b'⁆⁻¹ ∈ M :=
      comm_mul_inv_mem_normal hM_normal
        (by simpa [mul_assoc] using hM_normal.conj_mem m₁ hm₁ a')
        (by simpa [mul_assoc] using hM_normal.conj_mem m₂ hm₂ b')
    have hdiffD : ⁅a' * m₁, b' * m₂⁆ * ⁅a', b'⁆⁻¹ ∈ D :=
      D.mul_mem
        (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
        (D.inv_mem (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)))
    have hdiff : ⁅a' * m₁, b' * m₂⁆ * ⁅a', b'⁆⁻¹ ∈ ⁅D, D⁆ :=
      hTM (hM_inter ▸ ⟨hdiffM, hdiffD⟩)
    have hab : ⁅a', b'⁆ ∈ ⁅D, D⁆ := Subgroup.commutator_mem_commutator ha' hb'
    have hprod := ⁅D, D⁆.mul_mem hdiff hab
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using hprod
  have hΔ_perf : commutator Δ = ⊤ := by
    have hmap : (commutator Δ).map (commutator E).subtype = commutator E := by
      have htop_map : Subgroup.map (commutator E).subtype (⊤ : Subgroup Δ) = commutator E := by
        rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]
      apply le_antisymm
      · change Subgroup.map (commutator E).subtype ⁅(⊤ : Subgroup Δ), ⊤⁆ ≤ commutator E
        rw [Subgroup.map_commutator, htop_map]
        exact Subgroup.commutator_le_right _ _
      · calc commutator E ≤ ⁅commutator E, commutator E⁆ := hDD_eq
          _ = ⁅Subgroup.map (commutator E).subtype (⊤ : Subgroup Δ),
               Subgroup.map (commutator E).subtype (⊤ : Subgroup Δ)⁆ := by
            rw [htop_map]
          _ = (commutator Δ).map (commutator E).subtype :=
            (Subgroup.map_commutator (⊤ : Subgroup Δ) ⊤ (commutator E).subtype).symm
    apply Subgroup.map_injective (commutator E).subtype_injective
    rw [hmap, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  -- Key Lemma 4: Group.FG Δ
  have hΔ_fg : Group.FG Δ := by
    let T1 : Finset E := Finset.univ.image δ
    let T2 : Finset E := (Finset.univ.product Finset.univ).image fun p : Fin k × Fin k => ⁅δ p.1, mkE (w p.2)⁆
    let T3 : Finset E := (Finset.univ.product Finset.univ).image fun p : Fin k × Fin d => ⁅δ p.1, mkE (a p.2)⁆
    let T : Finset E := T1 ∪ T2 ∪ T3
    have hT_sub : ∀ e ∈ T, e ∈ commutator E := fun e he => by
      have h1 : (∃ i : Fin k, δ i = e) ∨
          (∃ p : Fin k × Fin k, ⁅δ p.1, mkE (w p.2)⁆ = e) ∨
          (∃ p : Fin k × Fin d, ⁅δ p.1, mkE (a p.2)⁆ = e) := by
        simp only [T, T1, T2, T3, Finset.mem_union, Finset.mem_image, Finset.mem_product,
          Finset.mem_univ, and_self, true_and] at he
        rcases he with (⟨i, hi⟩ | ⟨p, hp⟩) | ⟨p, hp⟩
        · exact Or.inl ⟨i, hi⟩
        · exact Or.inr (Or.inl ⟨p, hp.2⟩)
        · exact Or.inr (Or.inr ⟨p, hp.2⟩)
      rcases h1 with ⟨i, hi⟩ | ⟨p, hp⟩ | ⟨p, hp⟩
      · rw [← hi]
        exact hδ_comm i
      · obtain ⟨i, j⟩ := p
        rw [← hp]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
      · obtain ⟨i, t⟩ := p
        rw [← hp]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    let U' : Subgroup E := Subgroup.closure (T : Set E)
    have hU'_le : U' ≤ commutator E := (Subgroup.closure_le _).mpr hT_sub
    have hδ_U' : ∀ i : Fin k, δ i ∈ U' := fun i =>
      Subgroup.subset_closure (by simp [T, T1])
    have hU'M_sup : U' ⊔ M = ⊤ := hsup_top U' hδ_U'
    have hsplitU : ∀ e : E, ∃ u m, u ∈ U' ∧ m ∈ M ∧ e = u * m := fun e => by
      have : e ∈ U' ⊔ M := hU'M_sup.symm ▸ Subgroup.mem_top e
      obtain ⟨u, hu, m, hm, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp this
      exact ⟨u, m, hu, hm, rfl⟩
    let K : Subgroup E := U' ⊓ M
    have hK_normal : K.Normal := by
      constructor
      intro z hz e
      obtain ⟨u, m, hu, hm, rfl⟩ := hsplitU e
      have hmz : m * z * m⁻¹ = z := by
        rw [mul_comm_of_isMulCommutative hM_comm hm hz.2, mul_inv_cancel_right]
      have hconj : u * m * z * (u * m)⁻¹ = u * z * u⁻¹ := by
        calc u * m * z * (u * m)⁻¹ = u * (m * z * m⁻¹) * u⁻¹ := by group
          _ = u * z * u⁻¹ := by rw [hmz]
      rw [hconj]
      exact ⟨U'.mul_mem (U'.mul_mem hu hz.1) (U'.inv_mem hu), hM_normal.conj_mem z hz.2 u⟩
    let qK : E →* E ⧸ K := QuotientGroup.mk' K
    have hqK_surj : Function.Surjective qK := QuotientGroup.mk'_surjective K
    have hcomm_K : ∀ s' ∈ S, ∀ i : Fin k, qK (δ i) * qK (mkE s') = qK (mkE s') * qK (δ i) := by
      intro s' hs' i
      have hmemU : ⁅δ i, mkE s'⁆ ∈ U' := by
        rcases hs' with ⟨j, rfl⟩ | ⟨t, rfl⟩
        · exact Subgroup.subset_closure (Finset.mem_coe.mpr (by
            refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
            exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩))
        · exact Subgroup.subset_closure (Finset.mem_coe.mpr (by
            refine Finset.mem_union_right _ ?_
            exact Finset.mem_image.mpr ⟨(i, t), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩))
      have hmemM : ⁅δ i, mkE s'⁆ ∈ M :=
        Subgroup.commutator_le_right ⊤ M (Subgroup.commutator_mem_commutator (Subgroup.mem_top _)
          (⟨s', Subgroup.subset_normalClosure hs', rfl⟩ : mkE s' ∈ M))
      have h1 : qK ⁅δ i, mkE s'⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨hmemU, hmemM⟩
      rw [map_commutatorElement] at h1
      exact commutatorElement_eq_one_iff_mul_comm.mp h1
    have hMqK_center : M.map qK ≤ Subgroup.center (E ⧸ K) := by
      have hS_center : ∀ s' ∈ S, qK (mkE s') ∈ Subgroup.center (E ⧸ K) := fun s' hs' => by
        rw [Subgroup.mem_center_iff]
        intro y
        obtain ⟨z, rfl⟩ := hqK_surj y
        obtain ⟨f, rfl⟩ := hmkE_surj z
        have hgen_cent : ∀ α : Fin k ⊕ Fin d,
            qK (mkE (FreeGroup.of α)) ∈ Subgroup.centralizer {qK (mkE s')} := fun α => by
          rw [Subgroup.mem_centralizer_iff]
          rintro _ rfl
          cases α with
          | inl i =>
            rw [hgen_inl i, map_mul qK, map_inv qK]
            have c1 : qK (δ i) * qK (mkE s') = qK (mkE s') * qK (δ i) := hcomm_K s' hs' i
            have c2 : qK (mkE (w i)) * qK (mkE s') = qK (mkE s') * qK (mkE (w i)) := by
              rw [← map_mul qK, ← map_mul qK, mul_comm_of_isMulCommutative hM_comm (hw_mem_M i)
                ⟨s', Subgroup.subset_normalClosure hs', rfl⟩]
            have c2' : (qK (mkE (w i)))⁻¹ * qK (mkE s') = qK (mkE s') * (qK (mkE (w i)))⁻¹ := by
              have := congrArg (fun g => (qK (mkE (w i)))⁻¹ * g * (qK (mkE (w i)))⁻¹) c2
              simpa [mul_assoc] using this.symm
            calc qK (mkE s') * (qK (δ i) * (qK (mkE (w i)))⁻¹)
                = (qK (mkE s') * qK (δ i)) * (qK (mkE (w i)))⁻¹ := by group
              _ = (qK (δ i) * qK (mkE s')) * (qK (mkE (w i)))⁻¹ := by rw [← c1]
              _ = qK (δ i) * (qK (mkE s') * (qK (mkE (w i)))⁻¹) := by group
              _ = qK (δ i) * ((qK (mkE (w i)))⁻¹ * qK (mkE s')) := by rw [← c2']
              _ = qK (δ i) * (qK (mkE (w i)))⁻¹ * qK (mkE s') := by group
          | inr t =>
            change qK (mkE s') * qK (mkE (a t)) = qK (mkE (a t)) * qK (mkE s')
            rw [← map_mul qK, ← map_mul qK, mul_comm_of_isMulCommutative hM_comm
              ⟨s', Subgroup.subset_normalClosure hs', rfl⟩ (ha_mem_M t)]
        have hmem_cent : ∀ f' : F, qK (mkE f') ∈ Subgroup.centralizer {qK (mkE s')} := fun f' => by
          refine FreeGroup.induction_on f' (by simp) hgen_cent ?_ ?_
          · intro α ih
            rw [map_inv, map_inv]
            exact (Subgroup.centralizer {qK (mkE s')}).inv_mem ih
          · intro x' y' hx' hy'
            rw [map_mul, map_mul]
            exact (Subgroup.centralizer {qK (mkE s')}).mul_mem hx' hy'
        exact ((Subgroup.mem_centralizer_iff.mp (hmem_cent f)) (qK (mkE s')) rfl).symm
      have h1 : M.map qK = Subgroup.normalClosure (qK '' (mkE '' S)) := by
        change (R.map mkE).map qK = _
        rw [map_normalClosure_eq_of_surjective mkE hmkE_surj S,
          map_normalClosure_eq_of_surjective qK hqK_surj (mkE '' S)]
      rw [h1]
      apply Subgroup.normalClosure_le_normal
      rintro _ ⟨_, ⟨s', hs', rfl⟩, rfl⟩
      exact hS_center s' hs'
    have hTM_U' : ⁅(⊤ : Subgroup E), M⁆ ≤ U' := by
      rw [Subgroup.commutator_le]
      intro e _ m hm
      have hcent : qK m ∈ Subgroup.center (E ⧸ K) := hMqK_center ⟨m, hm, rfl⟩
      have hq1 : qK ⁅e, m⁆ = 1 := by
        rw [map_commutatorElement]
        exact commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hcent (qK e))
      exact ((QuotientGroup.eq_one_iff _).mp hq1).1
    have hD_le_U' : commutator E ≤ U' := by
      change ⁅(⊤ : Subgroup E), ⊤⁆ ≤ U'
      rw [Subgroup.commutator_le]
      intro u _ v _
      obtain ⟨u₁, m₁, hu₁, hm₁, rfl⟩ := hsplitU u
      obtain ⟨v₁, m₂, hv₁, hm₂, rfl⟩ := hsplitU v
      have hdiffM : ⁅u₁ * m₁, v₁ * m₂⁆ * ⁅u₁, v₁⁆⁻¹ ∈ M :=
        comm_mul_inv_mem_normal hM_normal
          (by simpa [mul_assoc] using hM_normal.conj_mem m₁ hm₁ u₁)
          (by simpa [mul_assoc] using hM_normal.conj_mem m₂ hm₂ v₁)
      have hdiffD : ⁅u₁ * m₁, v₁ * m₂⁆ * ⁅u₁, v₁⁆⁻¹ ∈ commutator E :=
        (commutator E).mul_mem
          (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
          ((commutator E).inv_mem
            (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)))
      have hdiff : ⁅u₁ * m₁, v₁ * m₂⁆ * ⁅u₁, v₁⁆⁻¹ ∈ U' :=
        hTM_U' (hM_inter ▸ ⟨hdiffM, hdiffD⟩)
      have hcommU : ⁅u₁, v₁⁆ ∈ U' := by
        rw [commutatorElement_def]
        exact U'.mul_mem (U'.mul_mem (U'.mul_mem hu₁ hv₁) (U'.inv_mem hu₁)) (U'.inv_mem hv₁)
      have hprod := U'.mul_mem hdiff hcommU
      simpa only [mul_assoc, inv_mul_cancel, mul_one] using hprod
    have hU'_eq : U' = commutator E := le_antisymm hU'_le hD_le_U'
    let Dsub1 : Finset Δ := Finset.univ.image fun i : Fin k => (⟨δ i, hδ_comm i⟩ : Δ)
    let Dsub2 : Finset Δ := (Finset.univ.product Finset.univ).image fun p : Fin k × Fin k =>
      (⟨⁅δ p.1, mkE (w p.2)⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)⟩ : Δ)
    let Dsub3 : Finset Δ := (Finset.univ.product Finset.univ).image fun p : Fin k × Fin d =>
      (⟨⁅δ p.1, mkE (a p.2)⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)⟩ : Δ)
    let Tsub : Finset Δ := Dsub1 ∪ Dsub2 ∪ Dsub3
    refine Group.fg_iff.mpr ⟨(Tsub : Set Δ), ?_, Tsub.finite_toSet⟩
    apply top_unique
    intro z _
    have hz : z.1 ∈ U' := hU'_eq.symm ▸ z.2
    have hsub : ∀ e ∈ U', ∀ he : e ∈ commutator E,
        (⟨e, he⟩ : Δ) ∈ Subgroup.closure (Tsub : Set Δ) := fun e heU => by
      refine Subgroup.closure_induction ?_ ?_ ?_ ?_ heU
      · intro t ht _
        apply Subgroup.subset_closure
        have ht' : (∃ i : Fin k, δ i = t) ∨
            (∃ p : Fin k × Fin k, ⁅δ p.1, mkE (w p.2)⁆ = t) ∨
            (∃ p : Fin k × Fin d, ⁅δ p.1, mkE (a p.2)⁆ = t) := by
          simp only [T, T1, T2, T3, Finset.mem_coe, Finset.mem_union, Finset.mem_image,
            Finset.mem_product, Finset.mem_univ, and_self, true_and] at ht
          rcases ht with (⟨i, hi⟩ | ⟨p, hp⟩) | ⟨p, hp⟩
          · exact Or.inl ⟨i, hi⟩
          · exact Or.inr (Or.inl ⟨p, hp.2⟩)
          · exact Or.inr (Or.inr ⟨p, hp.2⟩)
        rcases ht' with ⟨i, rfl⟩ | ⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, t'⟩, rfl⟩
        · exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)))
        · exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨(i, j), Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩, rfl⟩)))
        · exact Finset.mem_coe.mpr (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨(i, t'), Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ t'⟩, rfl⟩))
      · intro _; exact (Subgroup.closure (Tsub : Set Δ)).one_mem
      · intro x' y' hx' hy' ihx ihy _
        exact (Subgroup.closure (Tsub : Set Δ)).mul_mem
          (ihx (hU'_le hx')) (ihy (hU'_le hy'))
      · intro x' hx' ihx _
        exact (Subgroup.closure (Tsub : Set Δ)).inv_mem (ihx (hU'_le hx'))
    exact hsub z.1 hz z.2
  -- Assemble Δ and prove universal surjection
  refine ⟨Δ, inferInstance, hΔ_fg, hΔ_perf, ?_⟩
  intro H Q _ _ hH ⟨g, hg⟩ π hπ_surj hπ_comm ψ hψ_surj
  have hy_ex : ∀ i : Fin k, ∃ y : H, π y = ψ (x i) := fun i => hπ_surj (ψ (x i))
  choose y hy using hy_ex
  let θ₀ : FreeGroup (Fin k) →* H := FreeGroup.lift y
  have hcomp : π.comp θ₀ = ψ.comp φ₀ := by
    apply FreeGroup.ext_hom
    intro i
    simp [θ₀, φ₀, hy i]
  have hψφ_surj : Function.Surjective (ψ.comp φ₀) := hψ_surj.comp hφ₀_surj
  have hW_ex : ∀ t : Fin d, ∃ W : FreeGroup (Fin k), ψ (φ₀ W) = π (g t) := fun t => hψφ_surj (π (g t))
  choose W hW using hW_ex
  let b : Fin d → H := fun t => g t * (θ₀ (W t))⁻¹
  have hb_ker : ∀ t : Fin d, π (b t) = 1 := fun t => by
    simp only [b, map_mul, map_inv]
    have : π (θ₀ (W t)) = ψ (φ₀ (W t)) := congrFun (congrArg DFunLike.coe hcomp) (W t)
    rw [this, hW t, mul_inv_cancel]
  let θ : F →* H := FreeGroup.lift (Sum.elim y b)
  have hθ_inl : ∀ z : FreeGroup (Fin k), θ (inlF z) = θ₀ z := by
    have : θ.comp inlF = θ₀ := by
      apply FreeGroup.ext_hom
      intro i
      change θ (FreeGroup.of (Sum.inl i)) = θ₀ (FreeGroup.of i)
      exact (FreeGroup.lift_apply_of (f := Sum.elim y b) (x := Sum.inl i)).trans
        (FreeGroup.lift_apply_of (f := y) (x := i)).symm
    exact fun z => congrFun (congrArg DFunLike.coe this) z
  have hθ_surj : Function.Surjective θ := by
    rw [← MonoidHom.range_eq_top]
    apply top_unique
    rw [← hg]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨t, rfl⟩
    refine ⟨a t * inlF (W t), ?_⟩
    rw [map_mul, hθ_inl]
    have hbt : θ (a t) = b t := FreeGroup.lift_apply_of (f := Sum.elim y b) (x := Sum.inr t)
    rw [hbt]
    simp only [b]
    group
  have hR_le : R ≤ (π.comp θ).ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ (⟨i, rfl⟩ | ⟨t, rfl⟩)
    · change π (θ (w i)) = 1
      change π (θ ((FreeGroup.of (Sum.inl i))⁻¹ * inlF (c i))) = 1
      rw [map_mul, map_inv, hθ_inl]
      have hyi : θ (FreeGroup.of (Sum.inl i)) = y i :=
        FreeGroup.lift_apply_of (f := Sum.elim y b) (x := Sum.inl i)
      rw [hyi, map_mul, map_inv]
      have hci : π (θ₀ (c i)) = ψ (φ₀ (c i)) := congrFun (congrArg DFunLike.coe hcomp) (c i)
      rw [hci, hc_eq i, hy i, inv_mul_cancel]
    · change π (θ (a t)) = 1
      have hbt : θ (a t) = b t := FreeGroup.lift_apply_of (f := Sum.elim y b) (x := Sum.inr t)
      rw [hbt]
      exact hb_ker t
  have hR_map_le : R.map θ ≤ π.ker := by
    rintro _ ⟨r, hr, rfl⟩
    exact hR_le hr
  have hRR_ker : RR ≤ θ.ker := by
    rw [← Subgroup.map_eq_bot_iff]
    change ⁅R, R⁆.map θ = ⊥
    rw [Subgroup.map_commutator]
    exact le_bot_iff.mp ((Subgroup.commutator_mono hR_map_le hR_map_le).trans
      (le_of_eq (commutator_eq_bot_of_isMulCommutative hπ_comm)))
  let θbar : E →* H := QuotientGroup.lift RR θ hRR_ker
  have hθbar_surj : Function.Surjective θbar :=
    QuotientGroup.lift_surjective_of_surjective RR θ hθ_surj hRR_ker
  refine ⟨θbar.comp (commutator E).subtype, ?_⟩
  rw [← MonoidHom.range_eq_top, MonoidHom.range_comp, Subgroup.range_subtype]
  change Subgroup.map θbar ⁅(⊤ : Subgroup E), ⊤⁆ = ⊤
  rw [Subgroup.map_commutator, Subgroup.map_top_of_surjective θbar hθbar_surj]
  exact hH
