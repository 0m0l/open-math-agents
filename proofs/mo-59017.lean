import OMAStatements.S_mo_59017
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Tactic.Abel

open OMA.S_mo_59017

namespace OMA.P_mo_59017

variable {Γ V W U : Type} [Group Γ]
  [AddCommGroup V] [DistribMulAction Γ V]
  [AddCommGroup W] [DistribMulAction Γ W]
  [AddCommGroup U] [DistribMulAction Γ U]

theorem cocycle_add {u : Γ → V} (hu : IsZ1 u) (g h : Γ) :
    u (g * h) = g • u h + u g := by
  have e := hu g h
  unfold d1 at e
  rw [← sub_eq_zero]
  rw [show u (g * h) - (g • u h + u g) = -(g • u h - u (g * h) + u g) by abel, e, neg_zero]

theorem pairing_sub_left (B : EquivPairing Γ V W U) (a b : V) (w : W) :
    B.toFun (a - b) w = B.toFun a w - B.toFun b w := by
  apply eq_sub_of_add_eq
  rw [← B.map_add_left, sub_add_cancel]

theorem pairing_sub_right (B : EquivPairing Γ V W U) (v : V) (a b : W) :
    B.toFun v (a - b) = B.toFun v a - B.toFun v b := by
  apply eq_sub_of_add_eq
  rw [← B.map_add_right, sub_add_cancel]

end OMA.P_mo_59017

open OMA.P_mo_59017

theorem OMA.solution : type_of% @OMA.S_mo_59017.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Γ _ J P V _ _
    have h₀ (v : V) (g h : Γ) : d1 (d0 v) g h = 0 := by
      simp only [d1, d0, smul_sub, mul_smul]
      abel
    have h₁ (u : Γ → V) (g h k : Γ) : d2 (d1 u) g h k = 0 := by
      simp only [d2, d1, smul_sub, smul_add, mul_smul, mul_assoc]
      abel
    refine ⟨h₀, h₁, fun v => ⟨h₀ v, ?_⟩, fun x => ⟨h₁ x.1, ?_⟩⟩
    · intro j p
      exact sub_self _
    · intro j p q
      simp only [d2c, d1c, d1, Subgroup.coe_mul, smul_sub, mul_smul]
      abel
  · intro Γ _ J P V _ _ c hc
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp [d1c, d1]
    · intro j p
      simp [d1c, hc j p]
    · constructor
      · rintro ⟨v, hv, hj⟩
        refine ⟨v, fun g => sub_eq_zero.mp (hv g).symm, hj⟩
      · rintro ⟨v, hv, hj⟩
        exact ⟨v, fun g => (sub_eq_zero.mpr (hv g)).symm, hj⟩
  · intro Γ _ J P V _ _ x hx
    constructor
    · rintro ⟨v, hv⟩
      refine ⟨fun j => x.2 j - v, ?_, v, hv, ?_⟩
      · intro j p
        have e : x.1 p.1 = p.1 • x.2 j - x.2 j := sub_eq_zero.mp (hx.2 j p)
        rw [hv] at e
        simp only [d0] at e
        rw [smul_sub]
        rw [show p.1 • x.2 j - p.1 • v = (p.1 • x.2 j - x.2 j) -
          (p.1 • v - v) + (x.2 j - v) by abel, ← e]
        abel
      · intro j
        change x.2 j - (x.2 j - v) = v
        abel
    · rintro ⟨c, _, v, hv, _⟩
      exact ⟨v, hv⟩
  · intro Γ _ J P V _ _ u hu
    constructor
    · rintro ⟨v, hv⟩
      exact ⟨hu, fun j => ⟨v j, fun p => sub_eq_zero.mp (hv.2 j p)⟩⟩
    · rintro ⟨_, hv⟩
      choose v hv using hv
      exact ⟨v, hu, fun j p => sub_eq_zero.mpr (hv j p)⟩
  · intro Γ _ J P V _ _
    constructor
    · intro α hα
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · simp [d2c, d2]
      · intro j p q
        change (0 : V) - (p.1 • α j q - α j (p * q) + α j p) = 0
        rw [hα j p q, sub_self]
      · constructor
        · rintro ⟨x, hx, hr⟩
          refine ⟨x.1, fun g h => (hx g h).symm, fun j => ⟨x.2 j, ?_⟩⟩
          intro p
          have e : α j p = x.1 p.1 - (p.1 • x.2 j - x.2 j) := hr j p
          rw [e]
          abel
        · rintro ⟨u, hu, hv⟩
          choose v hv using hv
          refine ⟨(u, v), fun g h => (hu g h).symm, ?_⟩
          intro j p
          change α j p = u p.1 - (p.1 • v j - v j)
          rw [← hv j p]
          abel
    · intro y hy
      constructor
      · rintro ⟨u, hu⟩
        refine ⟨fun j p => y.2 j p - u p.1, ?_, (u, fun _ => 0), hu, ?_⟩
        · intro j p q
          have e : y.1 p.1 q.1 = p.1 • y.2 j q - y.2 j (p * q) + y.2 j p :=
            sub_eq_zero.mp (hy.2 j p q)
          rw [hu] at e
          simp only [d1] at e
          simp only [smul_sub, Subgroup.coe_mul]
          rw [show (p.1 • y.2 j q - p.1 • u q.1) - (y.2 j (p * q) - u (p.1 * q.1)) +
            (y.2 j p - u p.1) = (p.1 • y.2 j q - y.2 j (p * q) + y.2 j p) -
            (p.1 • u q.1 - u (p.1 * q.1) + u p.1) by abel, ← e, sub_self]
        · intro j p
          simp [d1c]
      · rintro ⟨α, _, x, hx, _⟩
        exact ⟨x.1, hx⟩
  · intro Γ _ J _ j₁ j₂ hj P V _ _ v₀ hv htriv
    let c (j : J) : V := if j = j₁ then v₀ else 0
    refine ⟨((fun _ => 0), c), ⟨?_, ?_⟩, ?_, 0, ?_⟩
    · simp [d1c, d1]
    · simp [d1c, htriv]
    · rintro ⟨v, _, h⟩
      have h₁ : c j₁ = v := h j₁
      have h₂ : c j₂ = v := h j₂
      exact hv (by simpa [c, Ne.symm hj] using h₁.trans h₂.symm)
    · simp [d0]
  · intro Γ _ J P V _ _ W _ _ U _ _ B x u
    have hc (hx : IsZ1 x.1) (hu : IsZ1 u) : IsZ2 (cup1 B x.1 u) := by
      intro g h k
      simp only [d2, cup1, ← B.map_smul, cocycle_add hx g h, cocycle_add hu h k,
        mul_smul, smul_add, B.map_add_left, B.map_add_right]
      abel
    refine ⟨hc, ?_, ?_, ?_⟩
    · intro hx hu
      refine ⟨hc hx.1 hu, ?_⟩
      intro j p q
      have e : x.1 p.1 = p.1 • x.2 j - x.2 j := sub_eq_zero.mp (hx.2 j p)
      simp only [d2c, cup1c, cup1, e, ← B.map_smul, Subgroup.coe_mul,
        cocycle_add hu p.1 q.1, B.map_add_right, pairing_sub_left]
      abel
    · rintro ⟨v, hv, hj⟩ hu
      refine ⟨(fun g => B.toFun v (u g), fun _ => 0), ?_, ?_⟩
      · intro g h
        simp only [cup1c, cup1, hv, d0c, d0, d1c, d1, ← B.map_smul,
          cocycle_add hu g h, B.map_add_right, pairing_sub_left]
        abel
      · intro j p
        simp [cup1c, hj, d0c, d1c]
    · rintro hx ⟨w, hw⟩
      refine ⟨(fun g => -B.toFun (x.1 g) (g • w), fun j => -B.toFun (x.2 j) w), ?_, ?_⟩
      · intro g h
        simp only [cup1c, cup1, hw, d0, smul_sub, d1c, d1, smul_neg,
          ← B.map_smul, cocycle_add (show IsZ1 x.1 from hx.1) g h, mul_smul,
          B.map_add_left, pairing_sub_right]
        abel
      · intro j p
        have e : x.1 p.1 = p.1 • x.2 j - x.2 j := sub_eq_zero.mp (hx.2 j p)
        simp only [cup1c, hw, d0, d1c, smul_neg, ← B.map_smul, e,
          pairing_sub_left, pairing_sub_right]
        abel
