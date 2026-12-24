import OMAStatements.S_mo_376772

namespace OMA.R_mo_376772_R1

universe u

-- Credit: @bigdegenenergy.

/-- The finite-group case, in every dimension, with no restriction on the finite group. -/
def H1 : Prop :=
  ∀ (Q : Type) [Group Q] [Finite Q] (n : ℕ),
    ∃ s : Finset {ρ : Representation ℂ Q (Fin n → ℂ) // ρ.IsIrreducible},
      ∀ ρ : {ρ : Representation ℂ Q (Fin n → ℂ) // ρ.IsIrreducible},
        ∃ σ ∈ s, Nonempty (Representation.Equiv ρ.val σ.val)

/-- An infinite, residually finite, finitely presented group with the FAb property. -/
def H2 : Prop :=
  ∃ (G : Type) (_ : Group G),
    Infinite G ∧ Group.ResiduallyFinite G ∧ Group.IsFinitelyPresented G ∧
      ∀ K : Subgroup G, K.FiniteIndex → Finite (Abelianization K)

/-- Jordan's theorem for finite subgroups of the group of invertible endomorphisms. -/
def H3 : Prop :=
  ∀ n : ℕ, 0 < n → ∃ b : ℕ,
    ∀ F : Subgroup (Module.End ℂ (Fin n → ℂ))ˣ, Finite F →
      ∃ A : Subgroup F, A.Normal ∧ IsMulCommutative A ∧ A.index ≤ b

section

private theorem finite_homs (G : Type u) [Group G] [Group.FG G]
    (P : Type*) [Monoid P] [Finite P] : Finite (G →* P) := by
  obtain ⟨s, hs⟩ := Group.FG.out (G := G)
  exact Finite.of_injective (fun (f : G →* P) (x : ↥s) => f x) (by
    intro f g h
    apply MonoidHom.eq_of_eqOn_dense hs
    intro x hx
    exact congrFun h ⟨x, hx⟩)

/-- A common finite-index normal subgroup inside all normal subgroups of index at most `b`.
Use the finite set of permutation actions on at most `b` letters. -/
private theorem common_subgroup (G : Type u) [Group G] [Group.FG G] (b : ℕ) :
    ∃ K : Subgroup G, K.Normal ∧ K.FiniteIndex ∧
      ∀ L : Subgroup G, L.Normal → L.FiniteIndex → L.index ≤ b → K ≤ L := by
  let I := Σ m : Fin (b + 1), G →* Equiv.Perm (Fin m.val)
  letI (m : Fin (b + 1)) : Finite (G →* Equiv.Perm (Fin m.val)) := finite_homs G _
  let f : I → Subgroup G := fun i => i.2.ker
  let K : Subgroup G := ⨅ i, f i
  have hK : K.FiniteIndex := Subgroup.finiteIndex_iInf (fun i => by
    change i.2.ker.FiniteIndex
    infer_instance)
  refine ⟨K, Subgroup.normal_iInf_normal (fun i => i.2.normal_ker), hK, ?_⟩
  intro L hN hF hL
  letI : L.Normal := hN
  letI : L.FiniteIndex := hF
  let m : Fin (b + 1) := ⟨L.index, Nat.lt_succ_of_le hL⟩
  let e : (G ⧸ L) ≃ Fin m.val := Finite.equivFinOfCardEq rfl
  let act : (G ⧸ L) →* Equiv.Perm (Fin m.val) :=
    e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom (G ⧸ L) (G ⧸ L))
  have ha : Function.Injective act :=
    e.permCongrHom.injective.comp MulAction.toPerm_injective
  have hker : (act.comp (QuotientGroup.mk' L)).ker = L := by
    ext x
    have hx : x ∈ (QuotientGroup.mk' L).ker ↔ x ∈ L := by rw [QuotientGroup.ker_mk']
    rw [← hx]
    change act (QuotientGroup.mk' L x) = 1 ↔ QuotientGroup.mk' L x = 1
    rw [← map_one act, ha.eq_iff]
  rw [← hker]
  exact iInf_le f (⟨m, act.comp (QuotientGroup.mk' L)⟩ : I)

/-- The Jordan bound and FAb produce one finite quotient for the whole dimension. -/
private theorem common_kernel (G : Type u) [Group G] [Group.FG G]
    (hAb : ∀ K : Subgroup G, K.FiniteIndex → Finite (Abelianization K))
    (n : ℕ) (hn : 0 < n) (hj : H3) :
    ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧
      ∀ ρ : Representation ℂ G (Fin n → ℂ), (Set.range fun g => ρ g).Finite → N ≤ ρ.ker := by
  obtain ⟨b, hb⟩ := hj n hn
  obtain ⟨K, hKn, hKi, hK⟩ := common_subgroup G b
  letI : K.Normal := hKn
  letI : K.FiniteIndex := hKi
  let N : Subgroup G := ⁅K, K⁆
  have hN : N.FiniteIndex := by
    haveI : Finite (K ⧸ commutator K) := hAb K hKi
    have hc : (commutator K).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    refine ⟨?_⟩
    change ⁅K, K⁆.index ≠ 0
    rw [← Subgroup.map_subtype_commutator, Subgroup.index_map_subtype]
    exact mul_ne_zero hc.index_ne_zero hKi.index_ne_zero
  refine ⟨N, inferInstanceAs (⁅K, K⁆.Normal), hN, ?_⟩
  intro ρ hρ
  let f := ρ.toHomUnits
  let F := f.range
  haveI : Finite (Set.range fun g => ρ g) := hρ
  have hF : Finite F := Finite.of_injective
    (fun x : F => (⟨(x.val : Module.End ℂ (Fin n → ℂ)), by
      obtain ⟨g, hg⟩ := x.property
      exact ⟨g, congrArg Units.val hg⟩⟩ : (Set.range fun g => ρ g)))
    (fun _ _ h => Subtype.ext (Units.ext (congrArg Subtype.val h)))
  obtain ⟨A, hAn, hAa, hAi⟩ := hb F hF
  letI : Finite F := hF
  letI : A.Normal := hAn
  have hAF : A.FiniteIndex := Subgroup.finiteIndex_of_finite
  let L := A.comap f.rangeRestrict
  have he : L.index = A.index := Subgroup.index_comap_of_surjective A f.rangeRestrict_surjective
  have hLF : L.FiniteIndex := ⟨he ▸ hAF.index_ne_zero⟩
  have hL : K ≤ L := hK L inferInstance hLF (he ▸ hAi)
  have hm : K.map f.rangeRestrict ≤ A := Subgroup.map_le_iff_le_comap.mpr hL
  rw [← MonoidHom.ker_toHomUnits]
  change N ≤ f.ker
  have hp : N ≤ f.rangeRestrict.ker := by
    rw [← MonoidHom.comap_bot f.rangeRestrict, ← Subgroup.map_le_iff_le_comap]
    change (⁅K, K⁆ : Subgroup G).map f.rangeRestrict ≤ ⊥
    rw [Subgroup.map_commutator]
    exact (Subgroup.commutator_mono hm hm).trans_eq
      (Subgroup.commutator_self_eq_bot_iff.mpr hAa)
  intro x hx
  exact congrArg Subtype.val (hp hx : f.rangeRestrict x = 1)

private theorem irreducible_comp_iff {G : Type u} {Q : Type} [Group G] [Group Q]
    (q : G →* Q) (hq : Function.Surjective q) {n : ℕ}
    (ρ : Representation ℂ Q (Fin n → ℂ)) :
    Representation.IsIrreducible (ρ.comp q) ↔ ρ.IsIrreducible := by
  let e : Subrepresentation (ρ.comp q) ≃o Subrepresentation ρ :=
    { toFun := fun S => ⟨S.toSubmodule, by
        intro x v hv
        obtain ⟨g, rfl⟩ := hq x
        exact S.apply_mem_toSubmodule g hv⟩
      invFun := fun S => ⟨S.toSubmodule, by
        intro g v hv
        exact S.apply_mem_toSubmodule (q g) hv⟩
      left_inv := fun _ => Subrepresentation.ext rfl
      right_inv := fun _ => Subrepresentation.ext rfl
      map_rel_iff' := Iff.rfl }
  exact e.isSimpleOrder_iff

set_option maxHeartbeats 1000000 in
private theorem finite_quotient_representatives (h : H1)
    {G : Type u} [Group G] {Q : Type} [Group Q] [Finite Q]
    (q : G →* Q) (hq : Function.Surjective q) (n : ℕ)
    (hf : ∀ ρ : OMA.S_mo_376772.FiniteImageIrreducible G n, q.ker ≤ ρ.val.ker) :
    ∃ reps : Finset (OMA.S_mo_376772.FiniteImageIrreducible G n),
      ∀ ρ : OMA.S_mo_376772.FiniteImageIrreducible G n,
        ∃ σ ∈ reps, Nonempty (Representation.Equiv ρ.val σ.val) := by
  classical
  obtain ⟨s, hs⟩ := h Q n
  let pull : {ρ : Representation ℂ Q (Fin n → ℂ) // ρ.IsIrreducible} →
      OMA.S_mo_376772.FiniteImageIrreducible G n := fun σ =>
    ⟨σ.val.comp q, (Set.finite_range σ.val).subset (by
      rintro _ ⟨x, rfl⟩
      exact ⟨q x, rfl⟩), (irreducible_comp_iff q hq _).mpr σ.property⟩
  refine ⟨s.image pull, ?_⟩
  intro ρ
  let E : (G ⧸ q.ker) ≃* Q := QuotientGroup.liftEquiv q.ker hq rfl
  let desc : Representation ℂ Q (Fin n → ℂ) :=
    (QuotientGroup.lift q.ker ρ.val (hf ρ)).comp E.symm.toMonoidHom
  have hd : desc.comp q = ρ.val := by
    ext g : 1
    change QuotientGroup.lift q.ker ρ.val (hf ρ) (E.symm (q g)) = ρ.val g
    have he : E (QuotientGroup.mk' q.ker g) = q g :=
      QuotientGroup.liftEquiv_mk q.ker hq rfl g
    rw [← he, E.symm_apply_apply]
    exact QuotientGroup.lift_mk' q.ker (hf ρ) g
  have hi : desc.IsIrreducible := (irreducible_comp_iff q hq _).mp (hd.symm ▸ ρ.property.2)
  obtain ⟨σ, hσ, ⟨e⟩⟩ := hs ⟨desc, hi⟩
  refine ⟨pull σ, Finset.mem_image.mpr ⟨σ, hσ, rfl⟩, ?_⟩
  change Nonempty (Representation.Equiv ρ.val (σ.val.comp q))
  rw [← hd]
  refine ⟨Representation.Equiv.mk e.toLinearEquiv (fun g => ?_)⟩
  exact e.toIntertwiningMap.isIntertwining' (q g)

private theorem residuallyFinite_of_equiv {G : Type} [Group G] {B : Type u} [Group B]
    (e : B ≃* G) (h : Group.ResiduallyFinite G) : Group.ResiduallyFinite B := by
  apply Group.residuallyFinite_iff_exists_finiteIndexNormalSubgroup.mpr
  intro x hx
  have hne : e x ≠ 1 := fun he => hx (e.injective (he.trans e.map_one.symm))
  obtain ⟨L, hL⟩ := Group.residuallyFinite_iff_exists_finiteIndexNormalSubgroup.mp h (e x) hne
  exact ⟨L.comap e.toMonoidHom, hL⟩

private theorem reps_of_common_kernel (h1 : H1) {G : Type} [Group G] {B : Type u} [Group B]
    (e : B ≃* G) (n : ℕ) (N : Subgroup G) [N.Normal] [N.FiniteIndex]
    (hN : ∀ ρ : Representation ℂ G (Fin n → ℂ), (Set.range fun g => ρ g).Finite → N ≤ ρ.ker) :
    ∃ reps : Finset (OMA.S_mo_376772.FiniteImageIrreducible B n),
      ∀ ρ : OMA.S_mo_376772.FiniteImageIrreducible B n,
        ∃ σ ∈ reps, Nonempty (Representation.Equiv ρ.val σ.val) := by
  let q := (QuotientGroup.mk' N).comp e.toMonoidHom
  have hq : Function.Surjective q := (QuotientGroup.mk'_surjective N).comp e.surjective
  apply finite_quotient_representatives h1 q hq n
  intro ρ x hx
  have hx' : e x ∈ N := by
    rw [← QuotientGroup.ker_mk' N]
    exact hx
  let τ : Representation ℂ G (Fin n → ℂ) := ρ.val.comp e.symm.toMonoidHom
  have hτ : (Set.range fun g => τ g).Finite := ρ.property.1.subset (by
    rintro _ ⟨g, rfl⟩
    exact ⟨e.symm g, rfl⟩)
  have hh : ρ.val (e.symm (e x)) = 1 := hN τ hτ hx'
  exact MonoidHom.mem_ker.mpr (by simpa only [e.symm_apply_apply] using hh)

end

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_376772.main := by
  intro h1 h2 h3
  obtain ⟨G, hG, hInf, hRF, hFP, hAb⟩ := h2
  letI : Group G := hG
  haveI : Group.IsFinitelyPresented G := hFP
  obtain ⟨_, φ, hφ, _⟩ := Group.IsFinitelyPresented.out (G := G)
  haveI : Group.FG G := Group.fg_of_surjective hφ
  refine ⟨ULift G, inferInstance, Infinite.of_injective ULift.up ULift.up_injective,
    residuallyFinite_of_equiv MulEquiv.ulift hRF,
    Group.IsFinitelyPresented.equiv MulEquiv.ulift.symm, ?_⟩
  intro n hn
  obtain ⟨N, hNn, hNi, hN⟩ := common_kernel G hAb n hn h3
  haveI : N.Normal := hNn
  haveI : N.FiniteIndex := hNi
  exact reps_of_common_kernel h1 MulEquiv.ulift n N hN

open scoped BigOperators

/-- Distinct irreducible classes give a linearly independent family of characters in `ℂ^Q`. -/
private theorem finite_group_case : H1 := by
  classical
  intro Q _ _ n
  letI : Fintype Q := Fintype.ofFinite Q
  let R := {ρ : Representation ℂ Q (Fin n → ℂ) // ρ.IsIrreducible}
  let S : Setoid R :=
    { r := fun a b => Nonempty (Representation.Equiv a.val b.val)
      iseqv := ⟨fun a => ⟨Representation.Equiv.refl a.val⟩,
        fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩ }
  let I := Quotient S
  let rep : I → R := Quotient.out
  let χ : I → Q → ℂ := fun i => (rep i).val.character
  let test : I → Module.Dual ℂ (Q → ℂ) := fun i =>
    { toFun := fun a => (Nat.card Q : ℂ)⁻¹ * ∑ g : Q, a g * χ i g⁻¹
      map_add' := by
        intro a b
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
      map_smul' := by
        intro c a
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
        rw [mul_left_comm] }
  have orth (i j : I) : test i (χ j) =
      if Nonempty (Representation.Equiv (rep i).val (rep j).val) then 1 else 0 := by
    have : (rep i).val.IsIrreducible := (rep i).property
    have : (rep j).val.IsIrreducible := (rep j).property
    exact Representation.char_orthonormal (rep j).val (rep i).val
  have independent : LinearIndependent ℂ χ :=
    LinearIndependent.of_pairwise_dual_eq_zero_one χ test (by
      intro i j hij
      rw [orth, if_neg]
      intro h
      apply hij
      have h' : Quotient.mk S (rep i) = Quotient.mk S (rep j) := Quotient.sound h
      simpa only [rep, Quotient.out_eq] using h') (by
      intro i
      rw [orth, if_pos ⟨Representation.Equiv.refl (rep i).val⟩])
  have : Finite I := independent.finite
  letI : Fintype I := Fintype.ofFinite I
  refine ⟨Finset.univ.image rep, ?_⟩
  intro ρ
  let i : I := Quotient.mk S ρ
  refine ⟨rep i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, ?_⟩
  exact Quotient.exact (Quotient.out_eq i).symm

end OMA.R_mo_376772_R1
