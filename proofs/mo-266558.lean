import OMAStatements.S_mo_266558

namespace OMA.P_mo_266558

open CategoryTheory OMA.S_mo_266558
open scoped BigOperators Classical

lemma hmap_id_apply {G : Type} [Group G] (x : H4 G) :
    hmap (MonoidHom.id G) x = x := by
  have h : hmap (MonoidHom.id G) = 𝟙 (H4 G) := groupHomology.map_id 4
  rw [h]
  rfl

lemma hmap_comp_apply {H K G : Type} [Group H] [Group K] [Group G]
    (f : H →* K) (g : K →* G) (x : H4 H) :
    hmap (g.comp f) x = hmap g (hmap f x) := by
  have h : hmap (g.comp f) = hmap f ≫ hmap g := by
    let AH := Rep.trivial ℤ H ℤ
    let AK := Rep.trivial ℤ K ℤ
    let AG := Rep.trivial ℤ G ℤ
    let φ : AH ⟶ Rep.res f AK := 𝟙 AH
    let ψ : AK ⟶ Rep.res g AG := 𝟙 AK
    calc
      hmap (g.comp f) =
          groupHomology.map (g.comp f) (φ ≫ (Rep.resFunctor f).map ψ) 4 := by
        exact groupHomology.map_congr rfl (by rfl) 4
      _ = hmap f ≫ hmap g := groupHomology.map_comp f g φ ψ 4
  rw [h]
  rfl

lemma quotient_sum_zero {G : Type} [Group G] [Finite G]
    (w u : Character G)
    (heq : ∀ (H : Type) (_ : Group H) (_ : Finite H) (x : H4 H),
      stateSum w x = stateSum u x)
    (x : H4 G) (N : Subgroup G) [N.Normal] :
    let := homFintype G G
    ∑ f ∈ Finset.univ.filter (fun f : G →* G => N ≤ f.ker),
      ((w (Multiplicative.ofAdd (hmap f x)) : ℂ) -
        (u (Multiplicative.ofAdd (hmap f x)) : ℂ)) = 0 := by
  classical
  let := homFintype G G
  let := homFintype (G ⧸ N) G
  let q := QuotientGroup.mk' N
  let y := hmap q x
  have hz := sub_eq_zero.mpr (heq (G ⧸ N) inferInstance inferInstance y)
  unfold stateSum at hz
  rw [← Finset.sum_sub_distrib] at hz
  refine Eq.trans ?_ hz
  symm
  apply Finset.sum_bij (fun (f : G ⧸ N →* G) _ => f.comp q)
  · intro f _
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro a ha
    have hqa : q a = 1 := by
      apply MonoidHom.mem_ker.mp
      change a ∈ (QuotientGroup.mk' N).ker
      simpa only [QuotientGroup.ker_mk'] using ha
    change f (q a) = 1
    rw [hqa, map_one]
  · intro f _ g _ hfg
    apply MonoidHom.ext
    intro b
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective N b
    exact DFunLike.congr_fun hfg a
  · intro f hf
    have hN := (Finset.mem_filter.mp hf).2
    exact ⟨QuotientGroup.lift N f hN, Finset.mem_univ _, QuotientGroup.lift_comp_mk' N f hN⟩
  · intro f _
    rw [hmap_comp_apply]

lemma automorphism_sum_eq {G : Type} [Group G] [Finite G]
    (w u : Character G)
    (heq : ∀ (H : Type) (_ : Group H) (_ : Finite H) (x : H4 H),
      stateSum w x = stateSum u x)
    (x : H4 G) :
    let := homFintype G G
    ∑ f ∈ Finset.univ.filter (fun f : G →* G => f.ker = ⊥),
      (w (Multiplicative.ofAdd (hmap f x)) : ℂ) =
    ∑ f ∈ Finset.univ.filter (fun f : G →* G => f.ker = ⊥),
      (u (Multiplicative.ofAdd (hmap f x)) : ℂ) := by
  classical
  let := homFintype G G
  let := Fintype.ofFinite (Subgroup G)
  let d (f : G →* G) : ℂ :=
    (w (Multiplicative.ofAdd (hmap f x)) : ℂ) -
      (u (Multiplicative.ofAdd (hmap f x)) : ℂ)
  let fiber (N : Subgroup G) : ℂ :=
    ∑ f ∈ Finset.univ.filter (fun f : G →* G => f.ker = N), d f
  suffices hz : ∀ N, fiber N = 0 by
    apply sub_eq_zero.mp
    rw [← Finset.sum_sub_distrib]
    exact hz ⊥
  intro N
  by_contra hN
  obtain ⟨K, hK⟩ := (Set.toFinite {K : Subgroup G | fiber K ≠ 0}).exists_maximal ⟨N, hN⟩
  have hKne : fiber K ≠ 0 := hK.1
  have hnormal : K.Normal := by
    have hnonempty : (Finset.univ.filter (fun f : G →* G => f.ker = K)).Nonempty := by
      by_contra hn
      rw [Finset.not_nonempty_iff_eq_empty] at hn
      exact hKne (by simp [fiber, hn])
    obtain ⟨f, hf⟩ := hnonempty
    rw [← (Finset.mem_filter.mp hf).2]
    infer_instance
  let := hnormal
  have htotal : ∑ L ∈ Finset.univ.filter (fun L : Subgroup G => K ≤ L), fiber L = 0 := by
    unfold fiber
    rw [Finset.sum_fiberwise_eq_sum_filter Finset.univ
      (Finset.univ.filter (fun L : Subgroup G => K ≤ L)) (fun f : G →* G => f.ker) d]
    have hfilter :
        (Finset.univ.filter (fun f : G →* G =>
          f.ker ∈ Finset.univ.filter (fun L : Subgroup G => K ≤ L))) =
        Finset.univ.filter (fun f : G →* G => K ≤ f.ker) := by
      ext f
      simp
    rw [hfilter]
    exact quotient_sum_zero w u heq x K
  have hone : ∑ L ∈ Finset.univ.filter (fun L : Subgroup G => K ≤ L), fiber L = fiber K := by
    apply Finset.sum_eq_single K
    · intro L hL hLK
      by_contra hn
      exact hLK (le_antisymm (hK.2 (show L ∈ {L | fiber L ≠ 0} from hn)
        (Finset.mem_filter.mp hL).2) (Finset.mem_filter.mp hL).2)
    · simp
  exact hKne (hone.symm.trans htotal)

noncomputable def complexPull {G : Type} [Group G] (w : Character G) (f : G →* G) :
    Multiplicative (H4 G) →* ℂ where
  toFun z := w (Multiplicative.ofAdd (hmap f z.toAdd))
  map_one' := by
    change (w (Multiplicative.ofAdd (hmap f (0 : H4 G))) : ℂ) = 1
    rw [show hmap f (0 : H4 G) = 0 from (hmap f).hom.map_zero]
    exact (Circle.coeHom.comp w).map_one
  map_mul' a b := by
    change (w (Multiplicative.ofAdd (hmap f (a.toAdd + b.toAdd))) : ℂ) =
      (w (Multiplicative.ofAdd (hmap f a.toAdd)) : ℂ) *
      (w (Multiplicative.ofAdd (hmap f b.toAdd)) : ℂ)
    rw [show hmap f (a.toAdd + b.toAdd) = hmap f a.toAdd + hmap f b.toAdd
      from (hmap f).hom.map_add _ _]
    exact (Circle.coeHom.comp w).map_mul _ _

lemma same_orbit {G : Type} [Group G] [Finite G]
    (w u : Character G)
    (heq : ∀ (H : Type) (_ : Group H) (_ : Finite H) (x : H4 H),
      stateSum w x = stateSum u x) :
    ∃ a : G ≃* G, ∀ x : H4 G,
      w (Multiplicative.ofAdd (hmap a.toMonoidHom x)) = u (Multiplicative.ofAdd x) := by
  classical
  let := homFintype G G
  let := Fintype.ofFinite G
  let A := Finset.univ.filter (fun f : G →* G => f.ker = ⊥)
  let C := Multiplicative (H4 G) →* ℂ
  let coeff (v : Character G) : C →₀ ℂ :=
    ∑ f ∈ A, Finsupp.single (complexPull v f) 1
  have hcoeff : coeff w = coeff u := by
    apply (linearIndependent_monoidHom (Multiplicative (H4 G)) ℂ).finsuppLinearCombination_injective
    funext z
    simpa only [coeff, map_sum, Finsupp.linearCombination_single, one_smul,
      Finset.sum_apply, complexPull, MonoidHom.coe_mk, OneHom.coe_mk] using
      automorphism_sum_eq w u heq z.toAdd
  let target := complexPull u (MonoidHom.id G)
  have hcount (v : Character G) :
      coeff v target = ((A.filter (fun f => complexPull v f = target)).card : ℂ) := by
    simp only [coeff, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.card_eq_sum_ones,
      Nat.cast_sum, Finset.sum_filter, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have hpos : 0 < (A.filter (fun f => complexPull u f = target)).card := by
    apply Finset.card_pos.mpr
    refine ⟨MonoidHom.id G, ?_⟩
    simp [A, target]
  have hcards : (A.filter (fun f => complexPull w f = target)).card =
      (A.filter (fun f => complexPull u f = target)).card := by
    exact_mod_cast (hcount w).symm.trans ((congrArg (fun v : C →₀ ℂ => v target) hcoeff).trans
      (hcount u))
  obtain ⟨f, hf⟩ := Finset.card_pos.mp (hcards.symm ▸ hpos)
  have hfker : f.ker = ⊥ := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
  have hinj := f.ker_eq_bot_iff.mp hfker
  let a := MulEquiv.ofBijective f ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  refine ⟨a, fun x => Circle.coe_injective ?_⟩
  have hv := DFunLike.congr_fun (Finset.mem_filter.mp hf).2 (Multiplicative.ofAdd x)
  change (w (Multiplicative.ofAdd (hmap f x)) : ℂ) =
    (u (Multiplicative.ofAdd (hmap (MonoidHom.id G) x)) : ℂ) at hv
  rwa [hmap_id_apply] at hv

end OMA.P_mo_266558

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_266558.main) := by
  rintro ⟨G, instGroup, instFinite, w, u, hdistinct, heq⟩
  obtain ⟨a, ha⟩ := OMA.P_mo_266558.same_orbit w u heq
  obtain ⟨x, hx⟩ := hdistinct a
  exact hx (ha x)
