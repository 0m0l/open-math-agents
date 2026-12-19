import OMAReductions.R_wp_mckay_conjecture_R1

/-!
# Bridge from permutation subgroups to all finite groups (McKay reduction, step H1)

Assuming the McKay count identity for every subgroup `H` of `Equiv.Perm (Fin n)` with `3 ≤ n`,
`p ∣ |H|` and a non-normal Sylow `p`-subgroup, we prove it for every finite group.

* `p'Count` is invariant under group isomorphism: restriction along a `MulEquiv` is an
  equivalence of `FDRep` categories, so it preserves simple objects, dimensions and composes
  characters with the isomorphism.
* If the Sylow subgroup `P` is normal, its normaliser is `⊤ ≅ G`.
* Otherwise `G` embeds into `Equiv.Perm (Fin |G|)` by Cayley's theorem; the image of `P` is a
  non-normal Sylow subgroup of the image, its normaliser is the image of the normaliser,
  `p ∣ |G|` (else `P` is trivial), and `|G| ≥ 3` (groups of order at most 2 have only normal
  subgroups).
-/

namespace McKayH1Bridge

open CategoryTheory OMA.S_wp_mckay_conjecture

lemma res_simple {G K : Type} [Group G] [Group K] (e : G ≃* K) (W : FDRep ℂ K) [Simple W] :
    Simple ((Action.resEquiv (FGModuleCat ℂ) e).functor.obj W) :=
  simple_obj _ W

lemma res_character {G K : Type} [Group G] [Group K] (e : G ≃* K) (W : FDRep ℂ K) :
    FDRep.character ((Action.resEquiv (FGModuleCat ℂ) e).functor.obj W) = W.character ∘ e := rfl

lemma res_finrank {G K : Type} [Group G] [Group K] (e : G ≃* K) (W : FDRep ℂ K) :
    Module.finrank ℂ ((Action.resEquiv (FGModuleCat ℂ) e).functor.obj W) =
      Module.finrank ℂ W := rfl

lemma p'Count_congr {G K : Type} [Group G] [Group K] (e : G ≃* K) (p : ℕ) :
    p'Count G p = p'Count K p := by
  unfold p'Count
  have hS : {χ : G → ℂ | ∃ V : FDRep ℂ G, Simple V ∧ V.character = χ ∧
      ¬ p ∣ Module.finrank ℂ V} =
      (fun ψ : K → ℂ => ψ ∘ e) '' {χ : K → ℂ | ∃ V : FDRep ℂ K, Simple V ∧ V.character = χ ∧
      ¬ p ∣ Module.finrank ℂ V} := by
    ext χ
    constructor
    · rintro ⟨V, hV, rfl, hp⟩
      refine ⟨V.character ∘ e.symm, ⟨(Action.resEquiv (FGModuleCat ℂ) e.symm).functor.obj V,
        res_simple e.symm V, res_character e.symm V, by rwa [res_finrank]⟩, ?_⟩
      funext g
      simp
    · rintro ⟨ψ, ⟨W, hW, rfl, hp⟩, rfl⟩
      exact ⟨(Action.resEquiv (FGModuleCat ℂ) e).functor.obj W, res_simple e W,
        res_character e W, by rwa [res_finrank]⟩
  rw [hS, Set.ncard_image_of_injective _ e.surjective.injective_comp_right]
lemma normal_of_card_le_two {G : Type} [Group G] [Finite G] (h : Nat.card G ≤ 2)
    (K : Subgroup G) : K.Normal := by
  have hpos : 0 < Nat.card G := Nat.card_pos
  have hd : Nat.card K ∣ Nat.card G := K.card_subgroup_dvd_card
  have hKpos : 0 < Nat.card K := Nat.card_pos
  have hle : Nat.card K ≤ Nat.card G := Nat.le_of_dvd hpos hd
  rcases (show Nat.card K = 1 ∨ Nat.card K = Nat.card G by
    interval_cases hG : Nat.card G <;> interval_cases Nat.card K <;> simp_all) with h1 | h1
  · rw [Subgroup.card_eq_one.mp h1]; infer_instance
  · rw [(Subgroup.card_eq_iff_eq_top K).mp h1]; infer_instance

lemma dvd_of_not_normal {G : Type} [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (P : Sylow p G)
    (hN : ¬ (P : Subgroup G).Normal) : p ∣ Nat.card G := by
  by_contra hp
  apply hN
  have h1 : Nat.card (P : Subgroup G) = 1 := by
    rw [P.card_eq_multiplicity, Nat.factorization_eq_zero_of_not_dvd hp, pow_zero]
  rw [Subgroup.card_eq_one.mp h1]
  infer_instance

theorem bridge : OMA.R_wp_mckay_conjecture_R1.H1 := by
  intro h G _ _ p _ P
  by_cases hN : (P : Subgroup G).Normal
  · have htop : Subgroup.normalizer (P : Set G) = ⊤ := Subgroup.normalizer_eq_top_iff.mpr hN
    exact p'Count_congr (Subgroup.topEquiv.symm.trans (MulEquiv.subgroupCongr htop.symm)) p
  · set n := Nat.card G
    let σ : G ≃ Fin n := Finite.equivFin G
    let ι : G →* Equiv.Perm (Fin n) :=
      (Equiv.permCongrHom σ).toMonoidHom.comp (MulAction.toPermHom G G)
    have hι : Function.Injective ι := by
      intro a b hab
      have h2 : MulAction.toPerm (α := G) a = MulAction.toPerm b :=
        (Equiv.permCongrHom σ).injective hab
      exact MulAction.toPerm_injective h2
    let e : G ≃* ι.range := MonoidHom.ofInjective hι
    let P' : Sylow p ι.range := Sylow.mapSurjective (f := e.toMonoidHom) e.surjective P
    have hP' : (P' : Subgroup ι.range) = (P : Subgroup G).map e.toMonoidHom := rfl
    have hcard : Nat.card ι.range = n := Nat.card_congr e.toEquiv.symm
    have h3 : 3 ≤ n := by
      by_contra h3
      exact hN (normal_of_card_le_two (by omega) _)
    have hdvd : p ∣ Nat.card ι.range := by rw [hcard]; exact dvd_of_not_normal p P hN
    have hN' : ¬ (P' : Subgroup ι.range).Normal := by
      intro hn
      apply hN
      have := hn.comap e.toMonoidHom
      rwa [hP', Subgroup.comap_map_eq_self_of_injective (f := e.toMonoidHom) e.injective] at this
    have hnorm : Subgroup.normalizer (P' : Set ι.range) =
        (Subgroup.normalizer (P : Set G)).map e.toMonoidHom := by
      show Subgroup.normalizer (((P' : Subgroup ι.range)) : Set ι.range) = _
      rw [hP']
      exact (Subgroup.map_equiv_normalizer_eq (P : Subgroup G) e).symm
    rw [p'Count_congr e p, h n ι.range p P' h3 hdvd hN']
    exact (p'Count_congr (((Subgroup.normalizer (P : Set G)).equivMapOfInjective
      e.toMonoidHom e.injective).trans (MulEquiv.subgroupCongr hnorm.symm)) p).symm
end McKayH1Bridge

theorem OMA.solution : OMA.R_wp_mckay_conjecture_R1.H1 := McKayH1Bridge.bridge
