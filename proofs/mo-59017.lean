import OMAStatements.S_mo_59017
import Mathlib

-- Problem: mo-59017
-- Upstream: https://mathoverflow.net/questions/59017
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_59017
namespace OMA.Aux_mo_59017

variable {G V W U : Type} [Group G] [AddCommGroup V] [DistribMulAction G V]
  [AddCommGroup W] [DistribMulAction G W] [AddCommGroup U] [DistribMulAction G U]

lemma coc {u : G → V} (h : IsZ1 u) (a b : G) : u (a * b) = a • u b + u a := by
  have e := h a b
  unfold d1 at e
  linear_combination (norm := abel) -e

lemma leftSub (B : EquivPairing G V W U) (v t : V) (w : W) :
    B.toFun (v - t) w = B.toFun v w - B.toFun t w := by
  rw [eq_sub_iff_add_eq, ← B.map_add_left, sub_add_cancel]

lemma rightSub (B : EquivPairing G V W U) (v : V) (w t : W) :
    B.toFun v (w - t) = B.toFun v w - B.toFun v t := by
  rw [eq_sub_iff_add_eq, ← B.map_add_right, sub_add_cancel]

end OMA.Aux_mo_59017
open OMA.Aux_mo_59017

theorem OMA.solution : type_of% @OMA.S_mo_59017.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro G _ J P V _ _
    have h0 (v : V) (g h : G) : d1 (d0 v) g h = 0 := by
      simp only [d1, d0, smul_sub, mul_smul]
      abel
    have h1 (u : G → V) (g h k : G) : d2 (d1 u) g h k = 0 := by
      simp only [d2, d1, smul_add, smul_sub, mul_smul, mul_assoc]
      abel
    refine ⟨h0, h1, fun v => ⟨h0 v, ?_⟩, fun x => ⟨h1 x.1, ?_⟩⟩
    · simp [d1c, d0c, d0]
    · intro j p q
      simp only [d2c, d1c, d1, Subgroup.coe_mul, smul_sub, mul_smul]
      abel
  · intro G _ J P V _ _ c hc
    constructor
    · simp [IsZ1c, d1c, d1, hc]
    · simp [IsB1c, d0c, d0, eq_comm (a := (0 : V)), sub_eq_zero]
  · intro G _ J P V _ _ x hx
    constructor
    · rintro ⟨v, hv⟩
      refine ⟨fun j => x.2 j - v, ?_, v, hv, fun j => sub_sub_cancel _ _⟩
      intro j p
      have e := hx.2 j p
      simp only [d1c, hv, d0, sub_eq_zero] at e
      change p.val • (x.2 j - v) = x.2 j - v
      rw [smul_sub]
      linear_combination (norm := abel) -e
    · rintro ⟨c, _, v, h, _⟩
      exact ⟨v, h⟩
  · intro G _ J P V _ _ u hu
    constructor
    · rintro ⟨v, hv⟩
      exact ⟨hu, fun j => ⟨v j, fun p => sub_eq_zero.mp (hv.2 j p)⟩⟩
    · intro h
      choose v hv using h.2
      exact ⟨v, hu, fun j p => sub_eq_zero.mpr (hv j p)⟩
  · intro G _ J P V _ _
    constructor
    · intro a ha
      refine ⟨?_, ?_⟩
      · simp [IsZ2c, d2c, d2, ha]
      constructor
      · rintro ⟨x, h, e⟩
        refine ⟨x.1, fun g k => (h g k).symm, fun j => ⟨x.2 j, fun p => ?_⟩⟩
        simp only [d1c] at e
        rw [e]
        exact sub_sub_cancel _ _
      · rintro ⟨u, hu, h⟩
        choose v hv using h
        refine ⟨(u, v), fun g k => (hu g k).symm, fun j p => ?_⟩
        simp only [d1c, ← hv j p, sub_sub_cancel]
    · intro y hy
      constructor
      · rintro ⟨u, hu⟩
        refine ⟨fun j p => y.2 j p - u p.val, ?_, (u, fun _ => 0), hu, ?_⟩
        · intro j p q
          have e := hy.2 j p q
          simp only [d2c, hu, d1, sub_eq_zero] at e
          simp only [smul_sub, Subgroup.coe_mul]
          linear_combination (norm := abel) -e
        · simp [d1c]
      · rintro ⟨a, _, x, h, _⟩
        exact ⟨x.1, h⟩
  · intro G _ J _ i k hik P V _ _ v hv ht
    refine ⟨(fun _ => 0, fun j => if j = i then v else 0), ?_, ?_, 0, ?_⟩
    · simp [IsZ1c, d1c, d1, ht]
    · rintro ⟨w, _, h⟩
      have e := (h i).trans (h k).symm
      simp [Ne.symm hik, hv] at e
    · simp [d0]
  · intro G _ J P V _ _ W _ _ U _ _ B x u
    have cup (hx : IsZ1 x.1) (hu : IsZ1 u) : IsZ2 (cup1 B x.1 u) := by
      intro g h k
      simp only [d2, cup1, coc hx g h, coc hu h k, smul_add, mul_smul,
        B.map_add_left, B.map_add_right, B.map_smul]
      abel
    refine ⟨cup, ?_, ?_, ?_⟩
    · intro hx hu
      refine ⟨cup hx.1 hu, ?_⟩
      intro j p q
      have e : x.1 p.val = p.val • x.2 j - x.2 j := sub_eq_zero.mp (hx.2 j p)
      simp only [d2c, cup1c, cup1, Subgroup.coe_mul, e, coc hu, leftSub,
        B.map_smul, B.map_add_right]
      abel
    · rintro ⟨v, h, k⟩ hu
      simp only [d0c, d0] at h k
      refine ⟨(fun g => B.toFun v (u g), fun _ => 0), ?_, ?_⟩
      · intro g t
        simp only [cup1c, cup1, d1c, d1, h, coc hu, leftSub, B.map_smul, B.map_add_right]
        abel
      · simp [cup1c, d1c, k]
    · rintro hx ⟨w, hw⟩
      have hz : IsZ1 x.1 := hx.1
      refine ⟨(fun g => -B.toFun (x.1 g) (g • w), fun j => -B.toFun (x.2 j) w), ?_, ?_⟩
      · intro g t
        simp only [cup1c, cup1, d1c, d1, hw, d0, smul_sub, rightSub,
          coc hz, mul_smul, B.map_add_left, B.map_smul, smul_neg]
        abel
      · intro j p
        have e : x.1 p.val = p.val • x.2 j - x.2 j := sub_eq_zero.mp (hx.2 j p)
        simp only [cup1c, d1c, hw, d0, e, rightSub, leftSub, B.map_smul, smul_neg]
        abel
