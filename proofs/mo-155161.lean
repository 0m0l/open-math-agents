import OMAStatements.S_mo_155161
import Mathlib.Algebra.Group.Units.Equiv

open OMA.S_mo_155161

namespace Averaging

variable {k G : Type} [Field k] [Group G] [Fintype G]

lemma shift (f : G → M) [AddCommMonoid M] (g : G) :
    ∑ i, f (g * i) = ∑ i, f i :=
  Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun _ => rfl)

lemma fixed (M : GModule k G) (x : M.carrier) (g : G) :
    M.act g (reynolds M x) = reynolds M x := by
  change M.act g ((Fintype.card G : k)⁻¹ • ∑ i, M.act i x) = _
  rw [map_smul, map_sum]
  simp only [← M.act_mul]
  exact congrArg (fun y => (Fintype.card G : k)⁻¹ • y) (shift (fun i => M.act i x) g)

lemma retract (h : (Fintype.card G : k) ≠ 0) (M : GModule k G) (x : M.carrier)
    (hx : ∀ g, M.act g x = x) : reynolds M x = x := by
  change (Fintype.card G : k)⁻¹ • (∑ i, M.act i x) = x
  simp only [hx, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k]
  exact inv_smul_smul₀ h x

lemma natural (M N : GModule k G) (f : GLinearMap M N) (x : M.carrier) :
    f.toLinearMap (reynolds M x) = reynolds N (f.toLinearMap x) := by
  change f.toLinearMap ((Fintype.card G : k)⁻¹ • ∑ i, M.act i x) = _
  rw [map_smul, map_sum]
  simp only [f.map_act]
  rfl

lemma liftFixed (h : (Fintype.card G : k) ≠ 0) {M N : GModule k G}
    (f : GLinearMap M N) (y : invSubmodule N) (hy : ∃ x, f.toLinearMap x = y.val) :
    ∃ x, invMap f x = y := by
  obtain ⟨x, hx⟩ := hy
  refine ⟨⟨reynolds M x, fixed M x⟩, Subtype.ext ?_⟩
  change f.toLinearMap (reynolds M x) = y.val
  rw [natural, hx, retract h N _ y.property]

lemma vanish (h : (Fintype.card G : k) ≠ 0) (M : GModule k G)
    (c : G → M.carrier) (hc : IsOneCocycle M c) : IsOneCoboundary M c := by
  refine ⟨-((Fintype.card G : k)⁻¹ • ∑ i, c i), fun g => ?_⟩
  have e := shift c g
  simp only [show ∀ i, c (g * i) = c g + M.act g (c i) from hc g, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul k, ← map_sum] at e
  rw [map_neg, map_smul, sub_neg_eq_add, add_comm, ← sub_eq_add_neg, ← smul_sub,
    ← eq_sub_iff_add_eq.mpr e, inv_smul_smul₀ h]

def cycles (C : GComplex k G) (n : ℤ) : GModule k G where
  carrier := cocycles C n
  act := cocyclesAct C n
  act_one z := Subtype.ext ((C.obj (n + 1)).act_one z.val)
  act_mul a b z := Subtype.ext ((C.obj (n + 1)).act_mul a b z.val)

def proj (C : GComplex k G) (n : ℤ) : GLinearMap (cycles C n) (cohomGModule C n) where
  toLinearMap := (coboundaries C n).mkQ
  map_act _ _ := rfl

lemma compareBij (h : (Fintype.card G : k) ≠ 0) (C : GComplex k G) (n : ℤ) :
    Function.Bijective (cohomComparison C n) := by
  constructor
  · suffices hz : ∀ x, cohomComparison C n x = 0 → x = 0 by
      intro x y he
      apply sub_eq_zero.mp
      apply hz
      rw [map_sub, he, sub_self]
    intro x
    obtain ⟨z, rfl⟩ := (invCoboundaries C n).mkQ_surjective x
    intro he
    have e : (coboundaries C n).mkQ (invCocyclesToCocycles C n z) = 0 :=
      congrArg Subtype.val he
    change (Submodule.Quotient.mk (invCocyclesToCocycles C n z) : Cohom C n) = 0 at e
    rw [Submodule.Quotient.mk_eq_zero] at e
    obtain ⟨u, hu⟩ := e
    obtain ⟨v, hv⟩ := liftFixed h (C.d n) z.val ⟨u, congrArg Subtype.val hu⟩
    change (Submodule.Quotient.mk z : CohomInv C n) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨v, Subtype.ext hv⟩
  · intro y
    obtain ⟨z, hz⟩ := liftFixed h (proj C n) y ((coboundaries C n).mkQ_surjective y.val)
    let w : cocycles C n := z.val
    let u : invSubmodule (C.obj (n + 1)) :=
      ⟨w.val, fun g => congrArg Subtype.val (z.property g)⟩
    let v : invCocycles C n := ⟨u, Subtype.ext w.property⟩
    exact ⟨(invCoboundaries C n).mkQ v, Subtype.ext (congrArg Subtype.val hz)⟩

lemma transfer (h : (Fintype.card G : k) ≠ 0) {C D : GComplex k G}
    (φ : GComplexMap C D) (n : ℤ) (hf : Function.Bijective (inducedCohomMap φ n)) :
    Function.Bijective (inducedCohomInvMap φ n) := by
  let f : GLinearMap (cohomGModule C n) (cohomGModule D n) :=
    { toLinearMap := inducedCohomMap φ n
      map_act := fun g q => by
        obtain ⟨z, rfl⟩ := (coboundaries C n).mkQ_surjective q
        apply congrArg (coboundaries D n).mkQ
        apply Subtype.ext
        exact (φ.f (n + 1)).map_act g z.val }
  have bij : Function.Bijective (invMap f) := by
    constructor
    · exact fun _ _ e => Subtype.ext (hf.1 (congrArg Subtype.val e))
    · exact fun y => liftFixed h f y (hf.2 y.val)
  have square : cohomComparison D n ∘ inducedCohomInvMap φ n =
      invMap f ∘ cohomComparison C n := by
    funext x
    obtain ⟨z, rfl⟩ := (invCoboundaries C n).mkQ_surjective x
    rfl
  have b := bij.comp (compareBij h C n)
  rw [← square] at b
  constructor
  · exact fun _ _ e => b.1 (congrArg (cohomComparison D n) e)
  · intro y
    obtain ⟨x, hx⟩ := b.2 (cohomComparison D n y)
    exact ⟨x, (compareBij h D n).1 hx⟩

lemma ordinaryZero (k : Type) [Field k] (p : ℕ) (hp : 2 ≤ p)
    (x : invSubmodule (cohomGModule (augComplex k p hp) 0)) : x = 0 := by
  let C := augComplex k p hp
  apply Subtype.ext
  change (x.val : Cohom C 0) = 0
  obtain ⟨z, hz⟩ := (coboundaries C 0).mkQ_surjective x.val
  rw [← hz]
  change (Submodule.Quotient.mk z : Cohom C 0) = 0
  rw [Submodule.Quotient.mk_eq_zero]
  let j : Fin p := ⟨0, by omega⟩
  let a : k := z.val
  refine ⟨(fun i : Fin p => if i = j then a else 0 : Fin p → k), Subtype.ext ?_⟩
  change (∑ i : Fin p, if i = j then a else 0) = a
  simp

lemma nonzeroClass (k : Type) [Field k] (p : ℕ) (hp : 2 ≤ p) (h : (p : k) = 0) :
    ∃ y : CohomInv (augComplex k p hp) 0, y ≠ 0 := by
  let C := augComplex k p hp
  let z : invCocycles C 0 := ⟨⟨(1 : k), fun _ => rfl⟩, Subtype.ext rfl⟩
  refine ⟨(invCoboundaries C 0).mkQ z, ?_⟩
  change (Submodule.Quotient.mk z : CohomInv C 0) ≠ 0
  rw [Ne, Submodule.Quotient.mk_eq_zero]
  rintro ⟨x, hx⟩
  let v : Fin p → k := x.val
  let j : Fin p := ⟨0, by omega⟩
  have const : ∀ i, v i = v j := by
    intro i
    have e := congrFun (x.property ⟨i⟩) j
    change v ⟨(0 + i.val) % p, _⟩ = v j at e
    simpa [Nat.mod_eq_of_lt i.isLt] using e
  have e : (∑ i, v i) = 1 :=
    congrArg (fun t : invCocycles C 0 => t.val.val) hx
  simp only [const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, h, zero_mul] at e
  exact zero_ne_one e

end Averaging

open Averaging

theorem OMA.solution : type_of% @OMA.S_mo_155161.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k G _ _ _ h
    refine ⟨fixed, retract h, natural, ?_, ?_, vanish h⟩
    · intro A B C f g he
      apply SetLike.ext
      intro y
      constructor
      · rintro ⟨x, rfl⟩
        have e : f.toLinearMap x.val ∈ LinearMap.ker g.toLinearMap := by
          rw [← he]
          exact ⟨x.val, rfl⟩
        exact Subtype.ext (LinearMap.mem_ker.mp e)
      · intro hy
        apply liftFixed h f y
        change y.val ∈ LinearMap.range f.toLinearMap
        rw [he, LinearMap.mem_ker]
        exact congrArg Subtype.val (LinearMap.mem_ker.mp hy)
    · exact fun _ _ f hf y => liftFixed h f y (hf y.val)
  · intro k G _ _ _ h
    exact compareBij h
  · intro k G _ _ _ h C D φ hf n
    exact transfer h φ n (hf n)
  · intro k _ p hp h
    obtain ⟨y, hy⟩ := nonzeroClass k p hp h
    refine ⟨ordinaryZero k p hp, ⟨y, hy⟩, ⟨fun e => hy (e.injective ?_)⟩⟩
    rw [map_zero]
    exact ordinaryZero k p hp _
