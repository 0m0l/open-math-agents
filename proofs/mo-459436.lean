import OMAStatements.S_mo_459436
import Mathlib

-- Problem: mo-459436
-- Upstream: https://mathoverflow.net/questions/459436
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_459436 LinearMap Submodule.Quotient

namespace OMA.Aux_mo_459436

theorem criteria :
    ∀ {R V1 V0 W1 W0 : Type*} [Ring R]
        [AddCommGroup V1] [Module R V1]
        [AddCommGroup V0] [Module R V0]
        [AddCommGroup W1] [Module R W1]
        [AddCommGroup W0] [Module R W0]
        (dX : V1 →ₗ[R] V0) (dY : W1 →ₗ[R] W0)
        (f1 : V1 →ₗ[R] W1) (f0 : V0 →ₗ[R] W0)
        (hcomm : f0.comp dX = dY.comp f1),
        (fiberMap0 dY f0).comp (fiberMap1 dX f1) = 0 ∧
        (LinearMap.ker (fiberMap1 dX f1) = ⊥ ↔
          Function.Injective (hNeg1Map dX dY f1 f0 hcomm)) ∧
        (LinearMap.ker (fiberMap0 dY f0) = LinearMap.range (fiberMap1 dX f1) ↔
          (Function.Surjective (hNeg1Map dX dY f1 f0 hcomm) ∧
            Function.Injective (hZeroMap dX dY f1 f0 hcomm))) ∧
        ((LinearMap.ker (fiberMap1 dX f1) = ⊥ ∧
            LinearMap.ker (fiberMap0 dY f0) = LinearMap.range (fiberMap1 dX f1)) ↔
          (Function.Bijective (hNeg1Map dX dY f1 f0 hcomm) ∧
            Function.Injective (hZeroMap dX dY f1 f0 hcomm))) ∧
        ((LinearMap.ker (fiberMap1 dX f1) = ⊥ ∧
            LinearMap.ker (fiberMap0 dY f0) = LinearMap.range (fiberMap1 dX f1) ∧
            LinearMap.range (fiberMap0 dY f0) = ⊤) ↔
          (Function.Bijective (hNeg1Map dX dY f1 f0 hcomm) ∧
            Function.Bijective (hZeroMap dX dY f1 f0 hcomm))) := by
  intro R V1 V0 W1 W0 _ _ _ _ _ _ _ _ _ dX dY f1 f0 hc
  let a := fiberMap1 dX f1
  let b := fiberMap0 dY f0
  let g := hNeg1Map dX dY f1 f0 hc
  let k := hZeroMap dX dY f1 f0 hc
  have comm (v : V1) : f0 (dX v) = dY (f1 v) := LinearMap.congr_fun hc v
  have comp0 : b.comp a = 0 := by
    apply LinearMap.ext
    intro v
    exact sub_eq_zero.mpr (comm v)
  have i : ker a = ⊥ ↔ Function.Injective g := by
    rw [← ker_eq_bot, ker_eq_bot', ker_eq_bot']
    constructor
    · intro h v e
      exact Subtype.ext (h v.val (Prod.ext v.property (congrArg Subtype.val e)))
    · intro h v e
      exact congrArg Subtype.val (h ⟨v, congrArg Prod.fst e⟩
        (Subtype.ext (congrArg Prod.snd e)))
  have j : ker b = range a ↔ Function.Surjective g ∧ Function.Injective k := by
    rw [← ker_eq_bot, ker_eq_bot']
    constructor
    · intro h
      constructor
      · intro w
        have hw : (0, w.val) ∈ ker b := sub_eq_zero.mpr ((map_zero f0).trans w.property.symm)
        rw [h] at hw
        obtain ⟨v, hv⟩ := hw
        exact ⟨⟨v, congrArg Prod.fst hv⟩, Subtype.ext (congrArg Prod.snd hv)⟩
      · intro q
        refine Submodule.Quotient.induction_on _ q ?_
        intro u hu
        change (mk (f0 u) : W0 ⧸ range dY) = 0 at hu
        obtain ⟨w, hw⟩ := (mk_eq_zero _).mp hu
        have hp : (u, w) ∈ ker b := sub_eq_zero.mpr hw.symm
        rw [h] at hp
        obtain ⟨v, hv⟩ := hp
        exact (mk_eq_zero _).mpr ⟨v, congrArg Prod.fst hv⟩
    · rintro ⟨hs, hi⟩
      apply le_antisymm
      · rintro ⟨u, w⟩ hp
        change f0 u - dY w = 0 at hp
        have hu : (mk u : V0 ⧸ range dX) = 0 :=
          hi _ (show (mk (f0 u) : W0 ⧸ range dY) = 0 from
            (mk_eq_zero _).mpr ⟨w, (sub_eq_zero.mp hp).symm⟩)
        obtain ⟨v, rfl⟩ := (mk_eq_zero _).mp hu
        have hw : dY (w - f1 v) = 0 := by
          rw [map_sub, ← comm, sub_eq_zero, sub_eq_zero.mp hp]
        obtain ⟨t, ht⟩ := hs ⟨w - f1 v, hw⟩
        have et : f1 t.val = w - f1 v := congrArg Subtype.val ht
        refine ⟨t.val + v, Prod.ext ?_ ?_⟩
        · change dX (t.val + v) = dX v
          rw [map_add, show dX t.val = 0 from t.property, zero_add]
        · change f1 (t.val + v) = w
          rw [map_add, et, sub_add_cancel]
      · rintro _ ⟨v, rfl⟩
        exact LinearMap.congr_fun comp0 v
  have s : range b = ⊤ ↔ Function.Surjective k := by
    rw [range_eq_top]
    constructor
    · intro h q
      refine Submodule.Quotient.induction_on _ q ?_
      intro y
      obtain ⟨⟨u,w⟩, rfl⟩ := h y
      refine ⟨mk u, (Submodule.Quotient.eq _).mpr ⟨w, ?_⟩⟩
      change dY w = f0 u - (f0 u - dY w)
      abel
    · intro h y
      obtain ⟨q, hq⟩ := h (mk y)
      obtain ⟨u, rfl⟩ := (range dX).mkQ_surjective q
      change (mk (f0 u) : W0 ⧸ range dY) = Submodule.Quotient.mk y at hq
      obtain ⟨w, hw⟩ := (Submodule.Quotient.eq _).mp hq
      refine ⟨(u,w), ?_⟩
      change f0 u - dY w = y
      rw [hw, sub_sub_cancel]
  refine ⟨comp0, i, j, ?_, ?_⟩
  · exact (and_congr i j).trans and_assoc.symm
  · exact (and_congr i (and_congr j s)).trans
      ((and_congr_right fun _ => and_assoc).trans and_assoc.symm)

end OMA.Aux_mo_459436

open OMA.Aux_mo_459436

theorem OMA.solution : type_of% @OMA.S_mo_459436.main := by
  refine ⟨criteria, ?_, ?_, ?_⟩
  · intro R _ _ dX dY f1 f0 hc
    have ns : ¬ Function.Surjective (hNeg1Map dX dY f1 f0 hc) := by
      intro h
      obtain ⟨v, hv⟩ := h ⟨1, rfl⟩
      exact zero_ne_one (congrArg Subtype.val hv : (0 : R) = 1)
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _, ns,
      fun h => ns (((criteria dX dY f1 f0 hc).2.2.1.mp h).1)⟩
  · intro R _ _ dX dY f1 f0 hc
    have ni : ¬ Function.Injective (hNeg1Map dX dY f1 f0 hc) := by
      intro h
      have e := h (a₁ := ⟨1, rfl⟩) (a₂ := 0) rfl
      exact one_ne_zero (congrArg Subtype.val e : (1 : R) = 0)
    exact ⟨fun _ => ⟨0, Subsingleton.elim _ _⟩, fun _ _ _ => Subsingleton.elim _ _, ni,
      fun h => ni ((criteria dX dY f1 f0 hc).2.1.mp h)⟩
  · intro R _ _ dX dY f1 f0 hc
    have ni : ¬ Function.Injective (hZeroMap dX dY f1 f0 hc) := by
      intro h
      have e : (mk (1 : R) : R ⧸ range dX) = 0 := h (Subsingleton.elim _ _)
      obtain ⟨v, hv⟩ := (mk_eq_zero _).mp e
      exact zero_ne_one (hv : (0 : R) = 1)
    exact ⟨⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩, ni,
      fun h => ni (((criteria dX dY f1 f0 hc).2.2.1.mp h).2)⟩
