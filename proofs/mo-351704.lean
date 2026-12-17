import OMAStatements.S_mo_351704
import Mathlib

namespace OMA.P351704

theorem fmap (G : Type) [Group G] (α : MulAut G) :
    (frattini G).map (α : G →* G) = frattini G :=
  Subgroup.characteristic_iff_map_eq.mp inferInstance α

noncomputable def rho (G : Type) [Group G] : MulAut G →* MulAut (G ⧸ frattini G) where
  toFun α := QuotientGroup.congr (frattini G) (frattini G) α (fmap G α)
  map_one' := by
    ext x
    refine QuotientGroup.induction_on x fun y => ?_
    rfl
  map_mul' a b := by
    ext x
    refine QuotientGroup.induction_on x fun y => ?_
    rfl

theorem rho_mk (G : Type) [Group G] (α : MulAut G) (x : G) :
    rho G α (QuotientGroup.mk x) = QuotientGroup.mk (α x) := rfl

theorem gen_eq_one {G : Type} [Group G] [Finite G] (a : MulAut G) (f : G → G)
    (hf : ∀ g, (QuotientGroup.mk (f g) : G ⧸ frattini G) = QuotientGroup.mk g)
    (ha : ∀ g, a (f g) = f g) : a = 1 := by
  have hcl : Subgroup.closure (Set.range f) = ⊤ := by
    apply frattini_nongenerating
    rw [eq_top_iff]
    intro g _
    have h1 : (f g)⁻¹ * g ∈ frattini G := QuotientGroup.eq.mp (hf g)
    have : g = f g * ((f g)⁻¹ * g) := by group
    rw [this]
    exact Subgroup.mul_mem_sup (Subgroup.subset_closure ⟨g, rfl⟩) h1
  have : (a : G →* G) = MonoidHom.id G :=
    MonoidHom.eq_of_eqOn_dense hcl (by rintro _ ⟨g, rfl⟩; exact ha g)
  ext x
  exact DFunLike.congr_fun this x

theorem ker_pgroup (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Finite G] (hG : IsPGroup p G) :
    IsPGroup p (rho G).ker := by
  classical
  let X := {f : G → G // ∀ g, (QuotientGroup.mk (f g) : G ⧸ frattini G) = QuotientGroup.mk g}
  have hmem : ∀ a : (rho G).ker, ∀ x : G,
      (QuotientGroup.mk (a.1 x) : G ⧸ frattini G) = QuotientGroup.mk x := by
    intro a x
    have h := a.2
    rw [MonoidHom.mem_ker] at h
    have := congrArg (fun e : MulAut (G ⧸ frattini G) => e (QuotientGroup.mk x)) h
    simpa [rho_mk] using this
  letI : MulAction (rho G).ker X :=
    { smul := fun a f => ⟨fun g => a.1 (f.1 g), fun g => (hmem a (f.1 g)).trans (f.2 g)⟩
      one_smul := fun f => rfl
      mul_smul := fun a b f => rfl }
  have e : X ≃ (G → frattini G) :=
    { toFun := fun f g => ⟨(f.1 g)⁻¹ * g, QuotientGroup.eq.mp (f.2 g)⟩
      invFun := fun φ => ⟨fun g => g * (φ g : G)⁻¹, fun g => by
        apply QuotientGroup.eq.mpr
        simp⟩
      left_inv := fun f => Subtype.ext (funext fun g => by simp)
      right_inv := fun φ => funext fun g => Subtype.ext (by simp) }
  obtain ⟨k, hk⟩ := (hG.to_subgroup (frattini G)).exists_card_eq
  have hX : Nat.card X = p ^ (k * Nat.card G) := by
    rw [Nat.card_congr e, Nat.card_fun, hk, pow_mul]
  have hdvd : Nat.card (rho G).ker ∣ Nat.card X := by
    haveI : Fintype (rho G).ker := Fintype.ofFinite _
    haveI : Fintype X := Fintype.ofFinite _
    haveI : Fintype (Quotient (MulAction.orbitRel (rho G).ker X)) := Fintype.ofFinite _
    haveI : ∀ b : X, Fintype (MulAction.stabilizer (rho G).ker b) := fun b => Fintype.ofFinite _
    have hst : ∀ b : X, Fintype.card (MulAction.stabilizer (rho G).ker b) = 1 := by
      intro b
      rw [Fintype.card_eq_one_iff]
      refine ⟨1, fun y => ?_⟩
      have hy := y.2
      rw [MulAction.mem_stabilizer_iff] at hy
      have h1 : y.1.1 = 1 :=
        gen_eq_one y.1.1 b.1 b.2 (fun g => congrFun (congrArg Subtype.val hy) g)
      exact Subtype.ext (Subtype.ext h1)
    have hc := MulAction.card_eq_sum_card_group_div_card_stabilizer (rho G).ker X
    simp only [hst, Nat.div_one, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hc
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hc]
    exact Dvd.intro_left _ rfl
  exact IsPGroup.of_card_dvd_pow (hX ▸ hdvd)

end OMA.P351704

theorem OMA.solution : type_of% @OMA.S_mo_351704.main := by
  intro p hp G _ _ hG
  haveI := Fact.mk hp
  refine ⟨OMA.P351704.rho G, fun α x => OMA.P351704.rho_mk G α x,
    OMA.P351704.ker_pgroup p G hG, ?_⟩
  constructor
  · intro h
    exact Group.isSolvable_of_surjective (OMA.P351704.rho G).rangeRestrict_surjective
  · intro h
    haveI : Group.IsNilpotent (OMA.P351704.rho G).ker :=
      (OMA.P351704.ker_pgroup p G hG).isNilpotent
    exact Group.isSolvable_of_ker_le_range (OMA.P351704.rho G).ker.subtype
      (OMA.P351704.rho G).rangeRestrict
      (by rw [MonoidHom.ker_rangeRestrict, Subgroup.range_subtype])
