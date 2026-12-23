import OMAStatements.S_mo_229455
import Mathlib
-- Credit: @pankajarm
namespace OMA.X210w5A
open OMA.S_mo_229455

instance instCC (C : CochainComplex) (n : ℕ) : AddCommGroup (C.obj n) := C.inst n
instance instBC (K : Bicomplex) (p q : ℕ) : AddCommGroup (K.obj p q) := K.inst p q

theorem cc_dcomp (C : CochainComplex) (n : ℕ) (x : C.obj n) : C.d (n + 1) (C.d n x) = 0 :=
  C.d_comp n x

theorem u_inj' (E : FourTermExact) (n : ℕ) (a b : E.X.obj n) (h : E.u.f n a = E.u.f n b) :
    a = b := by
  have h1 : E.u.f n (a - b) = 0 := by rw [map_sub, h, sub_self]
  have := E.u_inj n (a - b) h1
  exact sub_eq_zero.mp this

theorem part1 (E : FourTermExact) (w : E.W.obj 0) (hw : E.W.d 0 w = (E.W.inst 1).zero) :
    ∃ z y x, IsYonedaLift E w z y x ∧ E.X.d 2 x = (E.X.inst 3).zero := by
  obtain ⟨z, hz⟩ := E.delta_surj 0 w
  have h1 : E.delta.f 1 (E.Z.d 0 z) = 0 := by rw [E.delta.comm, hz]; exact hw
  obtain ⟨y, hy⟩ := E.exact_Z 1 _ h1
  have h2 : E.v.f 2 (E.Y.d 1 y) = 0 := by rw [E.v.comm, hy]; exact cc_dcomp _ _ _
  obtain ⟨x, hx⟩ := E.exact_Y 2 _ h2
  refine ⟨z, y, x, ⟨hz, hy, hx⟩, ?_⟩
  have h3 : E.u.f 3 (E.X.d 2 x) = 0 := by rw [E.u.comm, hx]; exact cc_dcomp _ _ _
  exact E.u_inj 3 _ h3

theorem part2 (E : FourTermExact) (w : E.W.obj 0) (z₁ : E.Z.obj 0) (y₁ : E.Y.obj 1)
    (x₁ : E.X.obj 2) (z₂ : E.Z.obj 0) (y₂ : E.Y.obj 1) (x₂ : E.X.obj 2)
    (h1 : IsYonedaLift E w z₁ y₁ x₁) (h2 : IsYonedaLift E w z₂ y₂ x₂) :
    InH2Eq E.X x₁ x₂ := by
  obtain ⟨a1, b1, c1⟩ := h1
  obtain ⟨a2, b2, c2⟩ := h2
  have e1 : E.delta.f 0 (z₁ - z₂) = 0 := by rw [map_sub, a1, a2, sub_self]
  obtain ⟨y', hy'⟩ := E.exact_Z 0 _ e1
  have e2 : E.v.f 1 (y₁ - y₂ - E.Y.d 0 y') = 0 := by
    rw [map_sub, map_sub, b1, b2, E.v.comm, hy', map_sub, sub_self]
  obtain ⟨x', hx'⟩ := E.exact_Y 1 _ e2
  refine ⟨x', ?_⟩
  apply u_inj'
  have e3 : E.u.f 2 (E.X.d 1 x') = E.Y.d 1 (y₁ - y₂) := by
    rw [E.u.comm, hx', map_sub, map_sub (E.Y.d 1), cc_dcomp, sub_zero]
  show E.u.f 2 (x₁ - x₂) = E.u.f 2 (E.X.d 1 x')
  rw [e3, map_sub, map_sub, c1, c2]

theorem part3 (K : Bicomplex) (k01 : K.obj 0 1) (k10 : K.obj 1 0) (k01' : K.obj 0 1)
    (k10' : K.obj 1 0) (h1 : IsTransgressionLift K k01 k10)
    (h2 : IsTransgressionLift K k01' k10') (h3 : InE2_01_Eq K k01 k01') :
    K.dv 2 0 (K.dh 1 0 k10) = (K.inst 2 1).zero ∧
    K.dh 2 0 (K.dh 1 0 k10) = (K.inst 3 0).zero ∧
    InE2_20_Eq K (K.dh 1 0 k10) (K.dh 1 0 k10') := by
  obtain ⟨a1, b1⟩ := h1
  obtain ⟨a2, b2⟩ := h2
  obtain ⟨s, hs⟩ := h3
  refine ⟨?_, K.dh_sq 1 0 k10, ?_⟩
  · show K.dv 2 0 (K.dh 1 0 k10) = 0
    rw [K.comm]
    have : K.dv 1 0 k10 = -(K.dh 0 1 k01) := b1
    rw [this, map_neg]
    have := K.dh_sq 0 1 k01
    exact neg_eq_zero.mpr this
  · refine ⟨k10 - k10' + K.dh 0 0 s, ?_, ?_⟩
    · have b1' : K.dv 1 0 k10 = -(K.dh 0 1 k01) := b1
      have b2' : K.dv 1 0 k10' = -(K.dh 0 1 k01') := b2
      have hs' : k01 - k01' = K.dv 0 0 s := hs
      show K.dv 1 0 (k10 - k10' + K.dh 0 0 s) = 0
      rw [map_add, map_sub, b1', b2', K.comm, ← hs', map_sub]
      abel
    · show K.dh 1 0 k10 - K.dh 1 0 k10' = K.dh 1 0 (k10 - k10' + K.dh 0 0 s)
      rw [map_add, map_sub]
      have : K.dh 1 0 (K.dh 0 0 s) = 0 := K.dh_sq 0 0 s
      rw [this, add_zero]

theorem part4 (E : FourTermExact) (K : Bicomplex) (L : GrothendieckLift E K)
    (w : E.W.obj 0) (z : E.Z.obj 0) (y : E.Y.obj 1) (x : E.X.obj 2)
    (h : IsYonedaLift E w z y x) :
    IsTransgressionLift K (L.b 0 z) (-(L.a 1 y)) ∧
    K.dh 1 0 (-(L.a 1 y)) = -(L.iota 2 x) ∧
    ∀ k01 k10, IsTransgressionLift K k01 k10 →
      InE2_01_Eq K k01 (L.b 0 z) →
      InE2_20_Eq K (K.dh 1 0 k10) (-(L.iota 2 x)) := by
  obtain ⟨_, b1, c1⟩ := h
  have T : IsTransgressionLift K (L.b 0 z) (-(L.a 1 y)) := by
    refine ⟨L.b_dv 0 z, ?_⟩
    show K.dv 1 0 (-(L.a 1 y)) = -(K.dh 0 1 (L.b 0 z))
    rw [map_neg, L.dv_a, b1, L.b_dh]
  have D : K.dh 1 0 (-(L.a 1 y)) = -(L.iota 2 x) := by
    rw [map_neg, ← L.a_dh, ← c1, L.a_u]
  refine ⟨T, D, ?_⟩
  intro k01 k10 hk he
  have := (part3 K k01 k10 _ _ hk T he).2.2
  rw [D] at this
  exact this

theorem sol : type_of% @OMA.S_mo_229455.main := by
  intro E K L
  exact ⟨part1 E, part2 E, part3 K, part4 E K L⟩

end OMA.X210w5A

theorem OMA.solution : type_of% @OMA.S_mo_229455.main := OMA.X210w5A.sol
