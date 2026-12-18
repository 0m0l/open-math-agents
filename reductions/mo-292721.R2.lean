import OMAStatements.S_mo_292721

/-! Reduction credited to @bigdegenenergy. -/

namespace OMA.R_mo_292721_R2

open OMA.S_mo_292721 (DoubleCosetCond)
open scoped Pointwise

/-- With only normal coatoms, every relative generator works, without the double-coset hypothesis. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G),
    (∀ M : Subgroup G, IsCoatom M → H ≤ M → M.Normal) →
    ∀ x : G, H ⊔ Subgroup.zpowers x = ⊤ →
      ∀ g : G, H ⊔ Subgroup.zpowers (g * x * g⁻¹) = ⊤

/-- In the core-free case with a nonnormal coatom, find a common derangement
for the left coset actions of all coatoms above `H`. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G),
    H ≠ ⊤ → H.normalCore = ⊥ →
    (∃ M : Subgroup G, IsCoatom M ∧ H ≤ M ∧ ¬ M.Normal) →
    (∃ x : G, H ⊔ Subgroup.zpowers x = ⊤) → DoubleCosetCond H →
    ∃ x : G, ∀ M : Subgroup G, IsCoatom M → H ≤ M → ∀ p : G ⧸ M, x • p ≠ p

theorem normal_coatoms_case : H1 := by
  intro G _ _ H hnormal x hx g
  rcases IsCoatomic.eq_top_or_exists_le_coatom (H ⊔ Subgroup.zpowers (g * x * g⁻¹)) with
    h | ⟨M, hM, hle⟩
  · exact h
  · have hHM : H ≤ M := le_sup_left.trans hle
    have hconj : g * x * g⁻¹ ∈ M := Subgroup.zpowers_le.mp (le_sup_right.trans hle)
    have hxM : x ∈ M := by
      have h := (hnormal M hM hHM).conj_mem' _ hconj g
      simpa [← mul_assoc] using h
    have htop : (⊤ : Subgroup G) ≤ M := hx ▸ sup_le hHM (Subgroup.zpowers_le.mpr hxM)
    exact (hM.ne_top (top_le_iff.mp htop)).elim

private theorem doubleCosetCond_map {G Q : Type} [Group G] [Group Q]
    {H : Subgroup G} (f : G →* Q) (hf : Function.Surjective f) (h : DoubleCosetCond H) :
    DoubleCosetCond (H.map f) := by
  intro K hK q
  obtain ⟨g, rfl⟩ := hf q
  have heq := congrArg (fun s : Set G => f '' s) (h (K.comap f) (Subgroup.map_le_iff_le_comap.mp hK) g)
  simpa only [Set.image_mul, Set.image_singleton, ← Subgroup.coe_map,
    Subgroup.map_comap_eq_self_of_surjective hf] using heq

private theorem coatom_map_quotient {G : Type} [Group G] {N M : Subgroup G} [N.Normal]
    (hNM : N ≤ M) (hM : IsCoatom M) : IsCoatom (M.map (QuotientGroup.mk' N)) := by
  let f := QuotientGroup.mk' N
  have hf : Function.Surjective f := QuotientGroup.mk'_surjective N
  have hback : (M.map f).comap f = M := by
    change (M.map (QuotientGroup.mk' N)).comap (QuotientGroup.mk' N) = M
    rw [QuotientGroup.comap_map_mk', sup_eq_right.mpr hNM]
  apply isCoatom_iff_ge_of_le.mpr
  constructor
  · intro ht
    change M.map f = ⊤ at ht
    rw [ht, Subgroup.comap_top] at hback
    exact hM.ne_top hback.symm
  · intro K hK hle
    have hproper : K.comap f ≠ ⊤ := by
      intro ht
      have he := congrArg (Subgroup.map f) ht
      rw [Subgroup.map_comap_eq_self_of_surjective hf, Subgroup.map_top_of_surjective f hf] at he
      exact hK he
    have hle' : M ≤ K.comap f := Subgroup.map_le_iff_le_comap.mp hle
    have hKM : K.comap f ≤ M := (isCoatom_iff_ge_of_le.mp hM).2 _ hproper hle'
    simpa only [Subgroup.map_comap_eq_self_of_surjective hf] using Subgroup.map_mono (f := f) hKM

private theorem fixed_coset_of_mem_conj {G : Type} [Group G] (M : Subgroup G) {x g : G}
    (h : g * x * g⁻¹ ∈ M) : x • (QuotientGroup.mk g⁻¹ : G ⧸ M) = QuotientGroup.mk g⁻¹ := by
  symm
  change (QuotientGroup.mk g⁻¹ : G ⧸ M) = QuotientGroup.mk (x * g⁻¹)
  apply Quotient.sound
  change QuotientGroup.leftRel M g⁻¹ (x * g⁻¹)
  apply QuotientGroup.leftRel_apply.mpr
  simpa only [inv_inv, mul_assoc] using h

theorem main : H1 → H2 → type_of% @OMA.S_mo_292721.main := by
  classical
  intro h1 h2 G _ _ H hH hgen hdouble
  by_cases hnorm : ∀ M : Subgroup G, IsCoatom M → H ≤ M → M.Normal
  · obtain ⟨x, hx⟩ := hgen
    exact ⟨x, h1 G H hnorm x hx⟩
  · push Not at hnorm
    let N := H.normalCore
    letI : N.Normal := H.normalCore_normal
    let f := QuotientGroup.mk' N
    let L := H.map f
    have hf : Function.Surjective f := QuotientGroup.mk'_surjective N
    have hNH : N ≤ H := H.normalCore_le
    have hback (M : Subgroup G) (hNM : N ≤ M) : (M.map f).comap f = M := by
      change (M.map (QuotientGroup.mk' N)).comap (QuotientGroup.mk' N) = M
      rw [QuotientGroup.comap_map_mk', sup_eq_right.mpr hNM]
    have hLback : L.comap f = H := hback H hNH
    have hL : L ≠ ⊤ := by
      intro ht
      apply hH
      simpa [ht] using hLback.symm
    have hcore : L.normalCore = ⊥ := by
      have hle : L.normalCore.comap f ≤ H :=
        (Subgroup.comap_mono L.normalCore_le).trans_eq hLback
      have hle' : L.normalCore.comap f ≤ N := Subgroup.normal_le_normalCore.mpr hle
      have heq : L.normalCore.comap f = f.ker := by
        change L.normalCore.comap f = (QuotientGroup.mk' N).ker
        rw [QuotientGroup.ker_mk']
        exact le_antisymm hle' (QuotientGroup.le_comap_mk' N L.normalCore)
      exact (Subgroup.comap_eq_ker_of_surjective hf).mp heq
    have hbad : ∃ M : Subgroup (G ⧸ N), IsCoatom M ∧ L ≤ M ∧ ¬ M.Normal := by
      obtain ⟨M, hM, hHM, hnM⟩ := hnorm
      have hNM := hNH.trans hHM
      refine ⟨M.map f, coatom_map_quotient hNM hM, Subgroup.map_mono hHM, ?_⟩
      intro hn
      letI : (M.map f).Normal := hn
      exact hnM (hback M hNM ▸ (inferInstance : ((M.map f).comap f).Normal))
    have hLgen : ∃ y : G ⧸ N, L ⊔ Subgroup.zpowers y = ⊤ := by
      obtain ⟨x, hx⟩ := hgen
      refine ⟨f x, ?_⟩
      have he := congrArg (Subgroup.map f) hx
      simpa only [Subgroup.map_sup, MonoidHom.map_zpowers, Subgroup.map_top_of_surjective f hf] using he
    obtain ⟨y, hy⟩ := h2 (G ⧸ N) L hL hcore hbad hLgen (doubleCosetCond_map f hf hdouble)
    obtain ⟨x, rfl⟩ := hf y
    refine ⟨x, fun g => ?_⟩
    rcases IsCoatomic.eq_top_or_exists_le_coatom (H ⊔ Subgroup.zpowers (g * x * g⁻¹)) with
      h | ⟨M, hM, hle⟩
    · exact h
    · have hHM : H ≤ M := le_sup_left.trans hle
      have hconj : g * x * g⁻¹ ∈ M := Subgroup.zpowers_le.mp (le_sup_right.trans hle)
      have hconj' : f g * f x * (f g)⁻¹ ∈ M.map f := by
        simpa only [map_mul, map_inv] using (Subgroup.mem_map_of_mem f hconj)
      exact (hy (M.map f) (coatom_map_quotient (hNH.trans hHM) hM)
        (Subgroup.map_mono hHM) _ (fixed_coset_of_mem_conj _ hconj')).elim

end OMA.R_mo_292721_R2
